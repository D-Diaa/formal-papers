module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Rényi's Pseudodistance Divergence: Nonnegativity, Definiteness, and KL Limit

Measure-theoretic divergence theory for Rényi's pseudodistance (RPD) $R_\alpha(f, g)$ across all
real orders `α : ℝ`:
* `ProbabilityTheory.renyiPseudodistance` (power-integral form for `0 < α`, Kullback–Leibler
  divergence `∫ g log(g / f)` at `α = 0`, and `0` for `α < 0`);
* diagonal vanishing (`ProbabilityTheory.renyiPseudodistance_self`);
* nonnegativity via Young's inequality on normalized densities
  (`ProbabilityTheory.renyiPseudodistance_nonneg`);
* almost-everywhere definiteness for probability densities
  (`ProbabilityTheory.renyiPseudodistance_eq_zero_iff`);
* right-hand order limit `α ↘ 0` to Kullback–Leibler divergence
  (`ProbabilityTheory.tendsto_renyiPseudodistance_nhdsGT_zero`);
* active Gaussian non-vacuity, KL limit, and unit-mass sharpness witnesses
  (`ProbabilityTheory.exists_renyiPseudodistance_gaussian_witnesses`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace ProbabilityTheory

/-! ### 1. Rényi's Pseudodistance Divergence -/

section RenyiPseudodistance

variable {χ : Type*} [MeasurableSpace χ]

/-- **Rényi's pseudodistance** $R_\alpha(f, g)$ of order `α` between densities `f, g` w.r.t. `μ`:
power-integral combination for `0 < α`, Kullback–Leibler divergence `∫ g log(g / f)` for `α = 0`,
and `0` for `α < 0`. -/
noncomputable def renyiPseudodistance (μ : Measure χ) (α : ℝ) (f g : χ → ℝ) : ℝ :=
  if 0 < α then
    (α + 1)⁻¹ * Real.log (∫ x, f x ^ (α + 1) ∂μ) +
      (α * (α + 1))⁻¹ * Real.log (∫ x, g x ^ (α + 1) ∂μ) -
      α⁻¹ * Real.log (∫ x, f x ^ α * g x ∂μ)
  else if α = 0 then ∫ x, g x * Real.log (g x / f x) ∂μ else 0

theorem renyiPseudodistance_def (μ : Measure χ) (α : ℝ) (f g : χ → ℝ) :
    renyiPseudodistance μ α f g =
      if 0 < α then
        (α + 1)⁻¹ * Real.log (∫ x, f x ^ (α + 1) ∂μ) +
          (α * (α + 1))⁻¹ * Real.log (∫ x, g x ^ (α + 1) ∂μ) -
          α⁻¹ * Real.log (∫ x, f x ^ α * g x ∂μ)
      else if α = 0 then ∫ x, g x * Real.log (g x / f x) ∂μ else 0 := by
  rw [renyiPseudodistance]

@[simp, grind =]
theorem renyiPseudodistance_of_pos {μ : Measure χ} {α : ℝ} (hα : 0 < α) (f g : χ → ℝ) :
    renyiPseudodistance μ α f g =
      (α + 1)⁻¹ * Real.log (∫ x, f x ^ (α + 1) ∂μ) +
        (α * (α + 1))⁻¹ * Real.log (∫ x, g x ^ (α + 1) ∂μ) -
        α⁻¹ * Real.log (∫ x, f x ^ α * g x ∂μ) := by rw [renyiPseudodistance_def, ite_eq_left hα]

@[simp, grind =]
theorem renyiPseudodistance_zero (μ : Measure χ) (f g : χ → ℝ) :
    renyiPseudodistance μ 0 f g = ∫ x, g x * Real.log (g x / f x) ∂μ := by
  rw [renyiPseudodistance_def, ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left rfl]

@[simp, grind =]
theorem renyiPseudodistance_of_neg {μ : Measure χ} {α : ℝ} (hα : α < 0) (f g : χ → ℝ) :
    renyiPseudodistance μ α f g = 0 := by
  rw [renyiPseudodistance_def, ite_eq_right hα.not_gt, ite_eq_right hα.ne]

private lemma rpow_mul_self_eq_rpow_add_one {x α : ℝ} (hα : 0 < α) : x ^ α * x = x ^ (α + 1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.rpow_def_of_neg hx, Real.rpow_def_of_neg hx, add_mul, one_mul, Real.cos_add_pi,
      mul_add, mul_one, Real.exp_add, ← Real.log_neg_eq_log, Real.exp_log (neg_pos.mpr hx)]; ring
  · rw [Real.zero_rpow hα.ne', zero_mul, Real.zero_rpow (by positivity)]
  · rw [Real.rpow_add hx, Real.rpow_one]

/-- Diagonal vanishing of Rényi's pseudodistance: `renyiPseudodistance μ α f f = 0`. -/
@[simp, grind =]
theorem renyiPseudodistance_self (μ : Measure χ) (α : ℝ) (f : χ → ℝ) :
    renyiPseudodistance μ α f f = 0 := by
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · exact renyiPseudodistance_of_neg hα f f
  · rw [renyiPseudodistance_zero, show (fun x ↦ f x * Real.log (f x / f x)) = fun _ ↦ (0 : ℝ) from
      funext fun x ↦ by by_cases hx : f x = 0 <;> simp [hx], integral_zero]
  · rw [renyiPseudodistance_of_pos hα, show ∫ x, f x ^ α * f x ∂μ = ∫ x, f x ^ (α + 1) ∂μ from
      integral_congr_ae (ae_of_all _ fun x ↦ rpow_mul_self_eq_rpow_add_one hα)]
    have hc : (α + 1)⁻¹ + (α * (α + 1))⁻¹ - α⁻¹ = 0 := by
      field_simp [hα.ne', (by positivity : α + 1 ≠ 0)]; ring
    linear_combination hc * Real.log (∫ x, f x ^ (α + 1) ∂μ)

private lemma integral_rpow_add_one_pos_of_pos {μ : Measure χ} {α : ℝ} {f g : χ → ℝ}
    (hα : 0 < α) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_int : Integrable (fun x ↦ f x ^ (α + 1)) μ)
    (hg_int : Integrable (fun x ↦ g x ^ (α + 1)) μ)
    (hfg_pos : 0 < ∫ x, f x ^ α * g x ∂μ) :
    0 < ∫ x, f x ^ (α + 1) ∂μ ∧ 0 < ∫ x, g x ^ (α + 1) ∂μ := by
  have hfn : 0 ≤ ∫ x, f x ^ (α + 1) ∂μ :=
    integral_nonneg_of_ae (hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx (α + 1))
  have hgn : 0 ≤ ∫ x, g x ^ (α + 1) ∂μ :=
    integral_nonneg_of_ae (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx (α + 1))
  refine ⟨hfn.lt_of_ne' fun hf0 ↦ ?_, hgn.lt_of_ne' fun hg0 ↦ ?_⟩
  · have hae := (integral_eq_zero_iff_of_nonneg_ae
      (hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) hf_int).mp hf0
    have h0 : (fun x ↦ f x ^ α * g x) =ᵐ[μ] fun _ ↦ 0 :=
      hae.mp (hf_nn.mono fun _ hnn hx ↦ by
        simp [(Real.rpow_eq_zero hnn (by positivity)).mp hx, hα.ne'])
    rw [integral_congr_ae h0, integral_zero] at hfg_pos; exact lt_irrefl 0 hfg_pos
  · have hae := (integral_eq_zero_iff_of_nonneg_ae
      (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) hg_int).mp hg0
    have h0 : (fun x ↦ f x ^ α * g x) =ᵐ[μ] fun _ ↦ 0 :=
      hae.mp (hg_nn.mono fun _ hnn hx ↦ by simp [(Real.rpow_eq_zero hnn (by positivity)).mp hx])
    rw [integral_congr_ae h0, integral_zero] at hfg_pos; exact lt_irrefl 0 hfg_pos

private lemma rpd_young_ae_pointwise {α If Ig A B fx gx : ℝ} (hα : 0 < α)
    (hIf : 0 < If) (hIg : 0 < Ig) (hA : A = If ^ (α + 1)⁻¹) (hB : B = Ig ^ (α + 1)⁻¹)
    (hfx : 0 ≤ fx) (hgx : 0 ≤ gx) :
    (fx ^ α * gx) / (A ^ α * B) ≤
      (α / (α + 1)) * (fx ^ (α + 1) / If) + (1 / (α + 1)) * (gx ^ (α + 1) / Ig) ∧
    ((fx ^ α * gx) / (A ^ α * B) =
      (α / (α + 1)) * (fx ^ (α + 1) / If) + (1 / (α + 1)) * (gx ^ (α + 1) / Ig) ↔
      fx ^ (α + 1) / If = gx ^ (α + 1) / Ig) := by
  have hα1 : 0 < α + 1 := by positivity
  have hAp_pos : 0 < A := hA ▸ Real.rpow_pos_of_pos hIf _
  have hBp_pos : 0 < B := hB ▸ Real.rpow_pos_of_pos hIg _
  have hAp : A ^ (α + 1) = If := by
    rw [hA, ← Real.rpow_mul hIf.le, inv_mul_cancel₀ hα1.ne', Real.rpow_one]
  have hBp : B ^ (α + 1) = Ig := by
    rw [hB, ← Real.rpow_mul hIg.le, inv_mul_cancel₀ hα1.ne', Real.rpow_one]
  have hpq : Real.HolderConjugate ((α + 1) / α) (α + 1) :=
    ⟨by field_simp [hα.ne', hα1.ne'], div_pos hα1 hα, hα1⟩
  set a : ℝ := (fx / A) ^ α; set b : ℝ := gx / B
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (div_nonneg hfx hAp_pos.le) α
  have hb_nn : 0 ≤ b := div_nonneg hgx hBp_pos.le
  have hab : a * b = (fx ^ α * gx) / (A ^ α * B) := by
    dsimp [a, b]; rw [Real.div_rpow hfx hAp_pos.le]; ring
  have hap : a ^ ((α + 1) / α) = fx ^ (α + 1) / If := by
    dsimp [a]; rw [← Real.rpow_mul (div_nonneg hfx hAp_pos.le), mul_div_cancel₀ _ hα.ne',
      Real.div_rpow hfx hAp_pos.le, hAp]
  have hbq : b ^ (α + 1) = gx ^ (α + 1) / Ig := by dsimp [b]; rw [Real.div_rpow hgx hBp_pos.le, hBp]
  have hrhs : a ^ ((α + 1) / α) / ((α + 1) / α) + b ^ (α + 1) / (α + 1) =
      (α / (α + 1)) * (fx ^ (α + 1) / If) + (1 / (α + 1)) * (gx ^ (α + 1) / Ig) := by
    rw [hap, hbq]; field_simp [hα.ne', hα1.ne']
  have hy := Real.young_inequality_of_nonneg ha_nn hb_nn hpq
  have hyeq := Real.young_inequality_eq_iff_of_nonneg ha_nn hb_nn hpq
  rw [hab, hrhs] at hy hyeq; rw [hap, hbq] at hyeq; exact ⟨hy, hyeq⟩

private lemma rpd_integral_young_rhs {μ : Measure χ} {α If Ig : ℝ} {f g : χ → ℝ} (hα : 0 < α)
    (hIf : If = ∫ x, f x ^ (α + 1) ∂μ) (hIg : Ig = ∫ x, g x ^ (α + 1) ∂μ)
    (hf_pos : 0 < If) (hg_pos : 0 < Ig)
    (hf_int : Integrable (fun x ↦ f x ^ (α + 1)) μ)
    (hg_int : Integrable (fun x ↦ g x ^ (α + 1)) μ) :
    ∫ x, ((α / (α + 1)) * (f x ^ (α + 1) / If) + (1 / (α + 1)) * (g x ^ (α + 1) / Ig)) ∂μ = 1 := by
  rw [integral_add ((hf_int.div_const _).const_mul _) ((hg_int.div_const _).const_mul _),
    integral_const_mul, integral_const_mul, integral_div, integral_div, ← hIf, ← hIg,
    div_self hf_pos.ne', div_self hg_pos.ne']
  field_simp [(by positivity : α + 1 ≠ 0)]

/-- **Nonnegativity of Rényi's pseudodistance** for `0 < α` via Young's inequality on normalized
densities. -/
theorem renyiPseudodistance_nonneg {μ : Measure χ} {α : ℝ} {f g : χ → ℝ} (hα : 0 < α)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_int : Integrable (fun x ↦ f x ^ (α + 1)) μ)
    (hg_int : Integrable (fun x ↦ g x ^ (α + 1)) μ)
    (hfg_int : Integrable (fun x ↦ f x ^ α * g x) μ) (hfg_pos : 0 < ∫ x, f x ^ α * g x ∂μ) :
    0 ≤ renyiPseudodistance μ α f g := by
  obtain ⟨hf_pos, hg_pos⟩ := integral_rpow_add_one_pos_of_pos hα hf_nn hg_nn hf_int hg_int hfg_pos
  set If : ℝ := ∫ x, f x ^ (α + 1) ∂μ; set Ig : ℝ := ∫ x, g x ^ (α + 1) ∂μ
  set A : ℝ := If ^ (α + 1)⁻¹; set B : ℝ := Ig ^ (α + 1)⁻¹
  have hAB_pos : 0 < A ^ α * B :=
    mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hf_pos _) _)
      (Real.rpow_pos_of_pos hg_pos _)
  have hrhs_int : Integrable (fun x ↦
      (α / (α + 1)) * (f x ^ (α + 1) / If) + (1 / (α + 1)) * (g x ^ (α + 1) / Ig)) μ :=
    ((hf_int.div_const _).const_mul _).add ((hg_int.div_const _).const_mul _)
  have hint_le := integral_mono_ae (hfg_int.div_const _) hrhs_int
    (hf_nn.mp (hg_nn.mono fun _ hgx hfx ↦
      (rpd_young_ae_pointwise hα hf_pos hg_pos rfl rfl hfx hgx).1))
  rw [rpd_integral_young_rhs hα rfl rfl hf_pos hg_pos hf_int hg_int, integral_div,
    div_le_one hAB_pos] at hint_le
  have hAα : A ^ α * B = If ^ (α / (α + 1)) * Ig ^ (α + 1)⁻¹ := by
    dsimp [A, B]; rw [← Real.rpow_mul hf_pos.le, inv_mul_eq_div]
  have hlog := Real.log_le_log hfg_pos (hAα ▸ hint_le)
  rw [Real.log_mul (Real.rpow_pos_of_pos hf_pos _).ne' (Real.rpow_pos_of_pos hg_pos _).ne',
    Real.log_rpow hf_pos, Real.log_rpow hg_pos] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_pos.mpr hα).le
  have hrearr : α⁻¹ * (α / (α + 1) * Real.log If + (α + 1)⁻¹ * Real.log Ig) =
      (α + 1)⁻¹ * Real.log If + (α * (α + 1))⁻¹ * Real.log Ig := by
    field_simp [hα.ne', (by positivity : α + 1 ≠ 0)]
  rw [renyiPseudodistance_of_pos hα]; linarith

/-- **Positive definiteness of Rényi's pseudodistance** for `0 < α` on probability densities. -/
theorem renyiPseudodistance_eq_zero_iff {μ : Measure χ} {α : ℝ} {f g : χ → ℝ} (hα : 0 < α)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_mass : ∫ x, f x ∂μ = 1) (hg_mass : ∫ x, g x ∂μ = 1)
    (hf_int : Integrable (fun x ↦ f x ^ (α + 1)) μ)
    (hg_int : Integrable (fun x ↦ g x ^ (α + 1)) μ)
    (hfg_int : Integrable (fun x ↦ f x ^ α * g x) μ)
    (hf_pos : 0 < ∫ x, f x ^ (α + 1) ∂μ) (hg_pos : 0 < ∫ x, g x ^ (α + 1) ∂μ)
    (hfg_pos : 0 < ∫ x, f x ^ α * g x ∂μ) : renyiPseudodistance μ α f g = 0 ↔ f =ᵐ[μ] g := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · set If : ℝ := ∫ x, f x ^ (α + 1) ∂μ; set Ig : ℝ := ∫ x, g x ^ (α + 1) ∂μ
    set Ifg : ℝ := ∫ x, f x ^ α * g x ∂μ; set A : ℝ := If ^ (α + 1)⁻¹; set B : ℝ := Ig ^ (α + 1)⁻¹
    have hα1 : 0 < α + 1 := by positivity
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hf_pos _
    have hB_pos : 0 < B := Real.rpow_pos_of_pos hg_pos _
    have hAB_pos : 0 < A ^ α * B := mul_pos (Real.rpow_pos_of_pos hA_pos _) hB_pos
    rw [renyiPseudodistance_of_pos hα] at h0
    have hlog_eq : Real.log Ifg = Real.log (A ^ α * B) := by
      have hmul : α⁻¹ * Real.log Ifg = (α + 1)⁻¹ * Real.log If + (α * (α + 1))⁻¹ * Real.log Ig :=
        by linarith
      have hlog_rhs : Real.log (A ^ α * B) =
          (α / (α + 1)) * Real.log If + (α + 1)⁻¹ * Real.log Ig := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hA_pos _).ne' hB_pos.ne',
          Real.log_rpow hA_pos, Real.log_rpow hf_pos, Real.log_rpow hg_pos]; field_simp [hα1.ne']
      rw [← mul_inv_cancel_left₀ hα.ne' (Real.log Ifg), hmul, hlog_rhs]
      field_simp [hα.ne', hα1.ne']
    have hrhs_int : Integrable (fun x ↦
        (α / (α + 1)) * (f x ^ (α + 1) / If) + (1 / (α + 1)) * (g x ^ (α + 1) / Ig)) μ :=
      ((hf_int.div_const _).const_mul _).add ((hg_int.div_const _).const_mul _)
    have hdiff_zero : ∫ x,
        (((α / (α + 1)) * (f x ^ (α + 1) / If) + (1 / (α + 1)) * (g x ^ (α + 1) / Ig)) -
          (f x ^ α * g x) / (A ^ α * B)) ∂μ = 0 := by
      have h2 : ∫ x, (f x ^ α * g x) / (A ^ α * B) ∂μ = 1 := by
        rw [integral_div]
        exact (div_eq_one_iff_eq hAB_pos.ne').mpr (Real.log_injOn_pos hfg_pos hAB_pos hlog_eq)
      rw [integral_sub hrhs_int (hfg_int.div_const _),
        rpd_integral_young_rhs hα rfl rfl hf_pos hg_pos hf_int hg_int, h2, sub_self]
    have hae_eq := (integral_eq_zero_iff_of_nonneg_ae
      (hf_nn.mp (hg_nn.mono fun _ hgx hfx ↦
        sub_nonneg.mpr (rpd_young_ae_pointwise hα hf_pos hg_pos rfl rfl hfx hgx).1))
      (hrhs_int.sub (hfg_int.div_const _))).mp hdiff_zero
    have hf_scale : f =ᵐ[μ] fun x ↦ (A / B) * g x := by
      filter_upwards [hae_eq, hf_nn, hg_nn] with x hx hfx hgx
      have hpow_eq := ((rpd_young_ae_pointwise hα hf_pos hg_pos rfl rfl hfx hgx).2).mp
        (sub_eq_zero.mp hx).symm
      have hAp : A ^ (α + 1) = If := by
        dsimp [A]; rw [← Real.rpow_mul hf_pos.le, inv_mul_cancel₀ hα1.ne', Real.rpow_one]
      have hBp : B ^ (α + 1) = Ig := by
        dsimp [B]; rw [← Real.rpow_mul hg_pos.le, inv_mul_cancel₀ hα1.ne', Real.rpow_one]
      have hdiv_pow : (f x / A) ^ (α + 1) = (g x / B) ^ (α + 1) := by
        rw [Real.div_rpow hfx hA_pos.le, Real.div_rpow hgx hB_pos.le, hAp, hBp, hpow_eq]
      have hback := congrArg (fun t : ℝ ↦ t ^ (α + 1)⁻¹) hdiv_pow
      rw [← Real.rpow_mul (div_nonneg hfx hA_pos.le), mul_inv_cancel₀ hα1.ne', Real.rpow_one,
        ← Real.rpow_mul (div_nonneg hgx hB_pos.le), mul_inv_cancel₀ hα1.ne',
        Real.rpow_one] at hback
      field_simp [hA_pos.ne', hB_pos.ne'] at hback ⊢; linarith
    have hAB1 : A / B = 1 := by
      have hm := integral_congr_ae hf_scale
      rw [hf_mass, integral_const_mul, hg_mass, mul_one] at hm; exact hm.symm
    filter_upwards [hf_scale] with x hx; rw [hx, hAB1, one_mul]
  · have h1 : ∫ x, f x ^ (α + 1) ∂μ = ∫ x, g x ^ (α + 1) ∂μ :=
      integral_congr_ae (hae.mono fun _ hx ↦ by dsimp only; rw [hx])
    have h2 : ∫ x, f x ^ α * g x ∂μ = ∫ x, f x ^ α * f x ∂μ :=
      integral_congr_ae (hae.mono fun _ hx ↦ by dsimp only; rw [hx])
    have h3 : ∫ x, f x ^ α * f x ∂μ = ∫ x, f x ^ (α + 1) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ rpow_mul_self_eq_rpow_add_one hα)
    rw [renyiPseudodistance_of_pos hα, ← h1, h2, h3]
    have hc : (α + 1)⁻¹ + (α * (α + 1))⁻¹ - α⁻¹ = 0 := by
      field_simp [hα.ne', (by positivity : α + 1 ≠ 0)]; ring
    linear_combination hc * Real.log (∫ x, f x ^ (α + 1) ∂μ)

/-- **Right-hand order limit to Kullback–Leibler divergence**:
`lim_{α ↘ 0} R_α(f, g) = ∫ g log(g / f) dμ`. -/
theorem tendsto_renyiPseudodistance_nhdsGT_zero {μ : Measure χ} {f g : χ → ℝ}
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hf_mass : ∫ x, f x ∂μ = 1) (hg_mass : ∫ x, g x ∂μ = 1)
    (hglogg : Integrable (fun x ↦ g x * Real.log (g x)) μ)
    (hglogf : Integrable (fun x ↦ g x * Real.log (f x)) μ)
    (hI1 : ContinuousAt (fun α : ℝ ↦ ∫ x, f x ^ (α + 1) ∂μ) 0)
    (hI2 : HasDerivAt (fun α : ℝ ↦ ∫ x, g x ^ (α + 1) ∂μ) (∫ x, g x * Real.log (g x) ∂μ) 0)
    (hI3 : HasDerivAt (fun α : ℝ ↦ ∫ x, f x ^ α * g x ∂μ) (∫ x, g x * Real.log (f x) ∂μ) 0) :
    Tendsto (fun α ↦ renyiPseudodistance μ α f g) (𝓝[>] 0)
      (𝓝 (renyiPseudodistance μ 0 f g)) := by
  have hI1_0 : ∫ x, f x ^ ((0 : ℝ) + 1) ∂μ = 1 := by simp [hf_mass]
  have hI2_0 : (fun α : ℝ ↦ ∫ x, g x ^ (α + 1) ∂μ) 0 = 1 := by simp [hg_mass]
  have hI3_0 : (fun α : ℝ ↦ ∫ x, f x ^ α * g x ∂μ) 0 = 1 := by simp [hg_mass]
  have hinv_t : Tendsto (fun α : ℝ ↦ (α + 1)⁻¹) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun α : ℝ ↦ (α + 1)⁻¹) 0 :=
      (continuousAt_id.add continuousAt_const).inv₀ (by norm_num)
    simpa using hc.tendsto
  have ht1 : Tendsto (fun α : ℝ ↦ (α + 1)⁻¹ * Real.log (∫ x, f x ^ (α + 1) ∂μ))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun α : ℝ ↦ Real.log (∫ x, f x ^ (α + 1) ∂μ)) 0 :=
      (Real.continuousAt_log (by rw [hI1_0]; exact one_ne_zero)).comp hI1
    have ht_log : Tendsto (fun α : ℝ ↦ Real.log (∫ x, f x ^ (α + 1) ∂μ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hct := hc.tendsto
      simp only [hI1_0, Real.log_one] at hct
      exact hct
    simpa using (hinv_t.mul ht_log).mono_left nhdsWithin_le_nhds
  have hlog_deriv : ∀ {F : ℝ → ℝ} {d : ℝ}, F 0 = 1 → HasDerivAt F d 0 →
      Tendsto (fun α : ℝ ↦ α⁻¹ * Real.log (F α)) (𝓝[>] 0) (𝓝 d) := fun {F d} hF0 hF ↦ by
    have hcomp : HasDerivAt (fun α : ℝ ↦ Real.log (F α)) d 0 := by
      simpa [Function.comp_def, hF0] using
        (Real.hasDerivAt_log (by rw [hF0]; exact one_ne_zero)).comp (0 : ℝ) hF
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := ({0} : Set ℝ)ᶜ) fun _ hx ↦ ne_of_gt hx)
    refine hslope.congr' (eventually_nhdsWithin_of_forall fun α _ ↦ ?_)
    simp [slope_def_field, hF0, div_eq_inv_mul]
  have ht2 : Tendsto (fun α : ℝ ↦ (α * (α + 1))⁻¹ * Real.log (∫ x, g x ^ (α + 1) ∂μ))
      (𝓝[>] 0) (𝓝 (∫ x, g x * Real.log (g x) ∂μ)) := by
    have hm := (hinv_t.mono_left nhdsWithin_le_nhds).mul (hlog_deriv hI2_0 hI2)
    rw [one_mul] at hm
    refine hm.congr' (eventually_nhdsWithin_of_forall fun α _ ↦ ?_)
    dsimp only; rw [mul_inv]; ring
  have hkl_eq : (∫ x, g x * Real.log (g x) ∂μ) - (∫ x, g x * Real.log (f x) ∂μ) =
      renyiPseudodistance μ 0 f g := by
    rw [← integral_sub hglogg hglogf, renyiPseudodistance_zero]
    refine integral_congr_ae (hf_pos.mono fun x hfx ↦ ?_)
    by_cases hgx : g x = 0 <;> simp [hgx, Real.log_div, hfx.ne']; ring
  have hsum := (ht1.add ht2).sub (hlog_deriv hI3_0 hI3)
  rw [zero_add, hkl_eq] at hsum
  exact hsum.congr' (eventually_nhdsWithin_of_forall fun α hα ↦
    (renyiPseudodistance_of_pos hα f g).symm)

end RenyiPseudodistance

/-! ### 2. Gaussian Divergence and Sharpness Witnesses -/

section DivergenceWitnesses

private lemma integral_gaussianPDFReal_rpow_mul (m₁ m₂ : ℝ) {α : ℝ} (hα : -1 < α) :
    ∫ x : ℝ, gaussianPDFReal m₁ 1 x ^ α * gaussianPDFReal m₂ 1 x =
      (2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((α / (2 * (α + 1))) * (m₁ - m₂) ^ 2)) := by
  have hα1 : 0 < α + 1 := by linarith
  have h2π : 0 < 2 * Real.pi := by positivity
  let c : ℝ := (α * m₁ + m₂) / (α + 1)
  have hint : (fun x : ℝ ↦ gaussianPDFReal m₁ 1 x ^ α * gaussianPDFReal m₂ 1 x) =
      fun x : ℝ ↦ (2 * Real.pi) ^ (-(α + 1) / 2) *
        Real.exp (-((α / (2 * (α + 1))) * (m₁ - m₂) ^ 2)) *
        Real.exp (-((α + 1) / 2) * (x - c) ^ 2) := by
    ext x; simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le,
      ← Real.exp_mul, mul_comm (-(x - m₁) ^ 2 / 2) α, Real.inv_rpow (Real.sqrt_nonneg _),
      ← Real.rpow_neg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul h2π.le]
    have hpre : (2 * Real.pi) ^ (1 / 2 * -α) * ((2 * Real.pi) ^ (1 / 2 : ℝ))⁻¹ =
        (2 * Real.pi) ^ (-(α + 1) / 2) := by
      rw [← Real.rpow_neg h2π.le, ← Real.rpow_add h2π]; congr 1; ring
    have hexp : Real.exp (α * (-(x - m₁) ^ 2 / 2)) * Real.exp (-(x - m₂) ^ 2 / 2) =
        Real.exp (-((α / (2 * (α + 1))) * (m₁ - m₂) ^ 2)) *
          Real.exp (-((α + 1) / 2) * (x - c) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [c]; field_simp [hα1.ne']; ring
    calc
      (2 * Real.pi) ^ (1 / 2 * -α) * Real.exp (α * (-(x - m₁) ^ 2 / 2)) *
          (((2 * Real.pi) ^ (1 / 2 : ℝ))⁻¹ * Real.exp (-(x - m₂) ^ 2 / 2))
          = ((2 * Real.pi) ^ (1 / 2 * -α) * ((2 * Real.pi) ^ (1 / 2 : ℝ))⁻¹) *
              (Real.exp (α * (-(x - m₁) ^ 2 / 2)) * Real.exp (-(x - m₂) ^ 2 / 2)) := by ring
      _ = _ := by rw [hpre, hexp]; ring
  rw [hint, integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-((α + 1) / 2) * y ^ 2)) c,
    integral_gaussian, show Real.pi / ((α + 1) / 2) = (2 * Real.pi) * (α + 1)⁻¹ by
      field_simp [hα1.ne'], Real.sqrt_mul h2π.le, Real.sqrt_inv, Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_neg hα1.le]
  have hcomb : (2 * Real.pi) ^ (-(α + 1) / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ) =
      (2 * Real.pi) ^ (-α / 2) := by rw [← Real.rpow_add h2π]; ring_nf
  calc
    (2 * Real.pi) ^ (-(α + 1) / 2) * Real.exp (-(α / (2 * (α + 1)) * (m₁ - m₂) ^ 2)) *
        ((2 * Real.pi) ^ (1 / 2 : ℝ) * (α + 1) ^ (-(1 / 2 : ℝ)))
        = ((2 * Real.pi) ^ (-(α + 1) / 2) * (2 * Real.pi) ^ (1 / 2 : ℝ)) *
            (α + 1) ^ (-(1 / 2 : ℝ)) * Real.exp (-(α / (2 * (α + 1)) * (m₁ - m₂) ^ 2)) := by
          ring
    _ = _ := by rw [hcomb]

/-- Active Gaussian divergence, `α ↘ 0` limit, and unit-mass normalization sharpness witnesses. -/
theorem exists_renyiPseudodistance_gaussian_witnesses :
    Nontrivial ℝ ∧
      ∃ f g f₂ : ℝ → ℝ,
        f = gaussianPDFReal 0 1 ∧
        g = gaussianPDFReal 1 1 ∧
        f₂ = (fun x ↦ 2 * f x) ∧
        (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧ (∀ x, 0 < f₂ x) ∧
        (∫ x, f x = 1) ∧ (∫ x, g x = 1) ∧ (∫ x, f₂ x = 2) ∧
        (∀ α : ℝ, 0 < α → renyiPseudodistance volume α f g = (2 * (α + 1))⁻¹ ∧
          0 < renyiPseudodistance volume α f g) ∧
        renyiPseudodistance volume 0 f g = 1 / 2 ∧
        Tendsto (fun α ↦ renyiPseudodistance volume α f g) (𝓝[>] 0)
          (𝓝 (renyiPseudodistance volume 0 f g)) ∧
        renyiPseudodistance volume (-1) f g = 0 ∧
        renyiPseudodistance volume 1 f₂ f = 0 ∧ ¬ (f₂ =ᵐ[volume] f) := by
  let f : ℝ → ℝ := gaussianPDFReal 0 1
  let g : ℝ → ℝ := gaussianPDFReal 1 1
  let f₂ : ℝ → ℝ := fun x ↦ 2 * f x
  have hf_pos : ∀ x, 0 < f x := fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero
  have hg_pos : ∀ x, 0 < g x := fun x ↦ gaussianPDFReal_pos 1 1 x one_ne_zero
  have hf2_pos : ∀ x, 0 < f₂ x := fun x ↦ mul_pos two_pos (hf_pos x)
  have hf_mass : ∫ x, f x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hg_mass : ∫ x, g x = 1 := integral_gaussianPDFReal_eq_one 1 one_ne_zero
  have hf2_mass : ∫ x, f₂ x = 2 := by
    rw [show (fun x ↦ f₂ x) = fun x ↦ 2 * f x from rfl, integral_const_mul, hf_mass, mul_one]
  have hrpow : ∀ (m α : ℝ), -1 < α →
      ∫ x : ℝ, gaussianPDFReal m 1 x ^ (α + 1) =
        (2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ)) := fun m α hα ↦ by
    have h := integral_gaussianPDFReal_rpow_mul m m hα
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      neg_zero, Real.exp_zero, mul_one] at h
    rw [← h]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact Real.rpow_add_one (gaussianPDFReal_pos m 1 x one_ne_zero).ne' α
  have hrpd_pos : ∀ α : ℝ, 0 < α →
      renyiPseudodistance volume α f g = (2 * (α + 1))⁻¹ ∧
        0 < renyiPseudodistance volume α f g := fun α hα ↦ by
    have h1 := hrpow 0 α (by linarith)
    have h2 := hrpow 1 α (by linarith)
    have h3 : ∫ x, f x ^ α * g x = (2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(α / (2 * (α + 1)))) := by
      simpa [f, g] using integral_gaussianPDFReal_rpow_mul 0 1 (by linarith : -1 < α)
    have hIp : 0 < (2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ)) := by positivity
    rw [renyiPseudodistance_of_pos hα, show ∫ x, f x ^ (α + 1) = _ from h1,
      show ∫ x, g x ^ (α + 1) = _ from h2, h3,
      Real.log_mul hIp.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hcoef : (α + 1)⁻¹ * Real.log ((2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ))) +
        (α * (α + 1))⁻¹ * Real.log ((2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ))) -
        α⁻¹ * (Real.log ((2 * Real.pi) ^ (-α / 2) * (α + 1) ^ (-(1 / 2 : ℝ))) +
          -(α / (2 * (α + 1)))) = (2 * (α + 1))⁻¹ := by
      field_simp [hα.ne', (by positivity : α + 1 ≠ 0)]; ring
    exact ⟨hcoef, hcoef ▸ by positivity⟩
  have hrpd_zero : renyiPseudodistance volume 0 f g = 1 / 2 := by
    rw [renyiPseudodistance_zero]
    have hlog_eq : ∀ x : ℝ, g x * Real.log (g x / f x) = g x * (x - 1 / 2) := fun x ↦ by
      have hsq : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hr : g x / f x = Real.exp (x - 1 / 2) := by
        simp only [f, g, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
        rw [mul_div_mul_left _ _ (inv_ne_zero hsq), ← Real.exp_sub]; congr 1; ring
      rw [hr, Real.log_exp]
    have hmean : ∫ x : ℝ, g x * (x - 1) = 0 := by
      have h0 : ∫ x : ℝ, (x - 1) ∂gaussianReal 1 1 = 0 := by
        simpa [centralMoment] using
          TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 1 1 0
      simpa [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul, g] using h0
    have hg_x1 : Integrable (fun x : ℝ ↦ g x * (x - 1)) volume := by
      have hp : Integrable (fun x : ℝ ↦
          (Polynomial.X - Polynomial.C (1 : ℝ)).eval x *
            Real.exp (-(x - 1) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))) volume :=
        TauCeti.integrable_eval_mul_gaussianEnvelope 1 _ one_ne_zero
      refine (hp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr (ae_of_all _ fun x ↦ ?_)
      simp [g, gaussianPDFReal]; ring
    simp_rw [hlog_eq]
    rw [show (fun x : ℝ ↦ g x * (x - 1 / 2)) = fun x ↦ g x * (x - 1) + (1 / 2) * g x from
        funext fun x ↦ by ring,
      integral_add hg_x1 ((integrable_gaussianPDFReal 1 1).const_mul _),
      integral_const_mul, hmean, hg_mass]; norm_num
  have htend : Tendsto (fun α ↦ renyiPseudodistance volume α f g) (𝓝[>] 0)
      (𝓝 (renyiPseudodistance volume 0 f g)) := by
    have hc : ContinuousAt (fun α : ℝ ↦ (2 * (α + 1))⁻¹) 0 :=
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const)).inv₀ (by norm_num)
    have ht0 : Tendsto (fun α : ℝ ↦ (2 * (α + 1))⁻¹) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
      have h1 : (2 * ((0 : ℝ) + 1))⁻¹ = 1 / 2 := by norm_num
      exact h1 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [hrpd_zero]
    refine ht0.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ (hrpd_pos α hα).1.symm)
  have hrpd_scale : renyiPseudodistance volume 1 f₂ f = 0 := by
    have h1 : ∫ x, f₂ x ^ ((1 : ℝ) + 1) = 4 * ∫ x, f x ^ ((1 : ℝ) + 1) := by
      have heq : (fun x : ℝ ↦ f₂ x ^ ((1 : ℝ) + 1)) = fun x ↦ 4 * f x ^ ((1 : ℝ) + 1) := by
        ext x; dsimp [f₂, f]
        rw [Real.mul_rpow zero_le_two (gaussianPDFReal_nonneg 0 1 x)]; norm_num
      rw [heq, integral_const_mul]
    have h3 : ∫ x, f₂ x ^ (1 : ℝ) * f x = 2 * ∫ x, f x ^ ((1 : ℝ) + 1) := by
      have heq : (fun x : ℝ ↦ f₂ x ^ (1 : ℝ) * f x) = fun x ↦ 2 * f x ^ ((1 : ℝ) + 1) := by
        ext x; dsimp [f₂]
        rw [Real.rpow_one, mul_assoc,
          show f x * f x = f x ^ (1 : ℝ) * f x by rw [Real.rpow_one],
          rpow_mul_self_eq_rpow_add_one one_pos]
      rw [heq, integral_const_mul]
    have hIp : 0 < ∫ x, f x ^ ((1 : ℝ) + 1) := by
      dsimp [f]; rw [hrpow 0 1 (by norm_num)]; positivity
    rw [renyiPseudodistance_of_pos one_pos, h1, h3, Real.log_mul (by norm_num) hIp.ne',
      Real.log_mul (by norm_num) hIp.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hne : ¬ (f₂ =ᵐ[volume] f) := fun hae ↦ by
    have hm := integral_congr_ae hae
    rw [hf2_mass, hf_mass] at hm
    norm_num at hm
  exact ⟨inferInstance, f, g, f₂, rfl, rfl, rfl, hf_pos, hg_pos, hf2_pos, hf_mass, hg_mass,
    hf2_mass, hrpd_pos, hrpd_zero, htend, renyiPseudodistance_of_neg (by norm_num) f g,
    hrpd_scale, hne⟩

end DivergenceWitnesses

end ProbabilityTheory

end
