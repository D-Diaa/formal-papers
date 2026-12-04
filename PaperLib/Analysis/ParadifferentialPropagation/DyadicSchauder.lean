module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dyadic Heat-Kernel Grönwall / Schauder Besov Smoothing and Absorption

Abstract dyadic heat-kernel Duhamel–Grönwall smoothing estimate and small-perturbation absorption
inequalities on inhomogeneous Besov scales `L^∞_t B^s_{p, 1} ∩ L^1_t B^{s + 2}_{p, 1}`.

## Main declarations

* `TauCeti.BesovSpace.dyadicHeatRate`, `TauCeti.BesovSpace.dyadicHeatRate_def`,
  `TauCeti.BesovSpace.dyadicHeatRate_zero`, `TauCeti.BesovSpace.dyadicHeatRate_succ`,
  `TauCeti.BesovSpace.dyadicHeatRate_nonneg`: dyadic parabolic dissipation rate and `@[simp]` API.
* `TauCeti.BesovSpace.schauderDyadicConstant`, `TauCeti.BesovSpace.schauderDyadicConstant_def`,
  `TauCeti.BesovSpace.schauderDyadicConstant_pos`,
  `TauCeti.BesovSpace.schauderDyadicConstant_nonneg`: explicit Schauder smoothing constant.
* `TauCeti.BesovSpace.schauder_dyadic_smoothing`,
  `TauCeti.BesovSpace.schauder_dyadic_smoothing_absorption`,
  `TauCeti.BesovSpace.schauder_dyadic_smoothing_absorption_half`: dyadic Schauder smoothing and
  absorption inequalities.
* `TauCeti.BesovSpace.exists_pos_schauder_dyadic_smoothing_witness`,
  `TauCeti.BesovSpace.not_uniform_smoothing_without_dissipation`: active witness and `c = 0`
  sharpness counterexample.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti.BesovSpace

/-! ### 1. Dyadic Heat Dissipation Rate and Explicit Schauder Constant -/

/-- Dyadic parabolic dissipation rate: `0` at `j = 0`, `c * 2 ^ (2 * j)` at `j ≥ 1`. -/
def dyadicHeatRate (c : ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else c * (2 : ℝ) ^ (2 * j)

/-- Explicit definition of `TauCeti.BesovSpace.dyadicHeatRate`. -/
theorem dyadicHeatRate_def (c : ℝ) (j : ℕ) :
    dyadicHeatRate c j = if j = 0 then 0 else c * (2 : ℝ) ^ (2 * j) := by rfl

/-- Zero-block dissipation rate vanishes. -/
@[simp]
theorem dyadicHeatRate_zero (c : ℝ) : dyadicHeatRate c 0 = 0 := by simp [dyadicHeatRate]

/-- Annular-block dissipation rate at `j + 1`. -/
@[simp]
theorem dyadicHeatRate_succ (c : ℝ) (j : ℕ) :
    dyadicHeatRate c (j + 1) = c * (2 : ℝ) ^ (2 * (j + 1)) := by simp [dyadicHeatRate]

/-- Zero diffusivity gives zero dissipation rate on every block. -/
@[simp]
theorem dyadicHeatRate_zero_left (j : ℕ) : dyadicHeatRate 0 j = 0 := by simp [dyadicHeatRate]

/-- Nonnegativity of `dyadicHeatRate c j` for `0 ≤ c`. -/
theorem dyadicHeatRate_nonneg {c : ℝ} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ dyadicHeatRate c j := by
  rcases j with _ | j; · simp
  rw [dyadicHeatRate_succ]; positivity

/-- Strict positivity of `dyadicHeatRate c (j + 1)` for `0 < c`. -/
theorem dyadicHeatRate_succ_pos {c : ℝ} (hc : 0 < c) (j : ℕ) :
    0 < dyadicHeatRate c (j + 1) := by rw [dyadicHeatRate_succ]; positivity

/-- Explicit constant `exp(M * (t₂ - t₁)) * (1 + max (t₂ - t₁) c⁻¹)` governing the joint
`L^∞_t B^s` + `L^1_t B^{s + 2}` dyadic Schauder estimate on `[t₁, t₂]`. -/
def schauderDyadicConstant (c M t₁ t₂ : ℝ) : ℝ :=
  Real.exp (M * (t₂ - t₁)) * (1 + max (t₂ - t₁) c⁻¹)

/-- Explicit definition of `TauCeti.BesovSpace.schauderDyadicConstant`. -/
theorem schauderDyadicConstant_def (c M t₁ t₂ : ℝ) :
    schauderDyadicConstant c M t₁ t₂ =
      Real.exp (M * (t₂ - t₁)) * (1 + max (t₂ - t₁) c⁻¹) := by rfl

/-- Evaluation of `schauderDyadicConstant` on a degenerate interval `[t, t]`. -/
@[simp]
theorem schauderDyadicConstant_self (c M t : ℝ) :
    schauderDyadicConstant c M t t = 1 + max 0 c⁻¹ := by simp [schauderDyadicConstant]

/-- Strict positivity of `schauderDyadicConstant c M t₁ t₂` whenever `t₁ ≤ t₂`. -/
theorem schauderDyadicConstant_pos {c M t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    0 < schauderDyadicConstant c M t₁ t₂ := by
  rw [schauderDyadicConstant_def]
  have hmax : 0 ≤ max (t₂ - t₁) c⁻¹ := le_max_of_le_left (sub_nonneg.2 ht)
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- Nonnegativity of `schauderDyadicConstant c M t₁ t₂` whenever `t₁ ≤ t₂`. -/
theorem schauderDyadicConstant_nonneg {c M t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    0 ≤ schauderDyadicConstant c M t₁ t₂ := (schauderDyadicConstant_pos ht).le

/-! ### 2. Exponential Kernel Integral Bounds and Volterra Fubini Swap -/

/-- Upper bound for `∫ t in a..b, exp (-r * (t - a))`: `b - a` if `r = 0`, else `r⁻¹`. -/
private theorem intervalIntegral_exp_neg_mul_sub_le {r a b : ℝ} (hr : 0 ≤ r) :
    (∫ t in a..b, Real.exp (-r * (t - a))) ≤ if r = 0 then b - a else r⁻¹ := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  simp only [hr0, ↓reduceIte]
  have hderiv (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ -r⁻¹ * Real.exp (-r * (s - a))) (Real.exp (-r * (t - a))) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -r * (x - a)) (-r) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul (-r)
    exact (h1.exp.const_mul (-r⁻¹)).congr_deriv (by field_simp [hr_pos.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-r * (t - a))).intervalIntegrable a b),
    sub_self, mul_zero, Real.exp_zero, mul_one]
  nlinarith [Real.exp_pos (-r * (b - a)), inv_nonneg.2 hr]

/-- Dyadic weight scaling of the exponential damping factor. -/
private theorem rpow_mul_rate_bound_le {s c Δ : ℝ} (hc : 0 < c) (j : ℕ) :
    (2 : ℝ) ^ ((s + 2) * j) *
        (if dyadicHeatRate c j = 0 then Δ else (dyadicHeatRate c j)⁻¹) ≤
      max Δ c⁻¹ * (2 : ℝ) ^ (s * j) := by
  rcases j with _ | j; · simp
  simp only [(dyadicHeatRate_succ_pos hc j).ne', ↓reduceIte]
  have hpow : (2 : ℝ) ^ ((s + 2) * ((j + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (2 * (j + 1)))⁻¹ =
      (2 : ℝ) ^ (s * ((j + 1 : ℕ) : ℝ)) := by
    rw [show (s + 2) * ((j + 1 : ℕ) : ℝ) =
          s * ((j + 1 : ℕ) : ℝ) + ((2 * (j + 1) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_natCast, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
  calc (2 : ℝ) ^ ((s + 2) * ((j + 1 : ℕ) : ℝ)) * (dyadicHeatRate c (j + 1))⁻¹
      = c⁻¹ * ((2 : ℝ) ^ ((s + 2) * ((j + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (2 * (j + 1)))⁻¹) := by
        rw [dyadicHeatRate_succ, mul_inv]; ring
    _ = c⁻¹ * (2 : ℝ) ^ (s * ((j + 1 : ℕ) : ℝ)) := by rw [hpow]
    _ ≤ max Δ c⁻¹ * (2 : ℝ) ^ (s * ((j + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Joint integrability and Fubini swap bound for the triangular Volterra integral. -/
private theorem volterra_exp_integrable_and_le {r t₁ t₂ : ℝ} (hr : 0 ≤ r) (ht : t₁ ≤ t₂)
    {f : ℝ → ℝ} (hf_nn : ∀ τ ∈ Icc t₁ t₂, 0 ≤ f τ) (hf_int : IntervalIntegrable f volume t₁ t₂) :
    IntervalIntegrable (fun t : ℝ ↦ ∫ τ in t₁..t, Real.exp (-r * (t - τ)) * f τ) volume t₁ t₂ ∧
      (∫ t in t₁..t₂, ∫ τ in t₁..t, Real.exp (-r * (t - τ)) * f τ) ≤
        (if r = 0 then t₂ - t₁ else r⁻¹) * ∫ τ in t₁..t₂, f τ := by
  have hf_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hf_int
  let μ : Measure ℝ := volume.restrict (Ioc t₁ t₂)
  let Φ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then Real.exp (-r * (p.1 - p.2)) * f p.2 else 0
  have hcont : Continuous fun p : ℝ × ℝ ↦ Real.exp (-r * (p.1 - p.2)) := by fun_prop
  have hΦ_meas : AEStronglyMeasurable Φ (μ.prod μ) :=
    ((hcont.aestronglyMeasurable.mul hf_on.aestronglyMeasurable.comp_snd).indicator
      (measurableSet_le measurable_snd measurable_fst)).congr (.of_forall fun p ↦ by
      simp [Φ, Set.indicator])
  have hΦ_int : Integrable Φ (μ.prod μ) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖f p.2‖) (μ.prod μ) := by
      simpa [one_mul] using (integrable_const (1 : ℝ) (μ := μ)).mul_prod hf_on.norm
    refine hdom.mono' hΦ_meas (.of_forall fun p ↦ ?_)
    dsimp only [Φ]; split_ifs with hle
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.2 (by nlinarith [sub_nonneg.2 hle]))
        (norm_nonneg _)).trans_eq (one_mul _)
    · simp
  have hslice (t : ℝ) (ht_mem : t ∈ Ioc t₁ t₂) :
      (∫ τ in t₁..t, Real.exp (-r * (t - τ)) * f τ) = ∫ τ, Φ (t, τ) ∂μ := by
    rw [intervalIntegral.integral_of_le ht_mem.1.le,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    have hsub : Ioc t₁ t ⊆ Ioc t₁ t₂ := Ioc_subset_Ioc_right ht_mem.2
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    by_cases hτ2 : τ ∈ Ioc t₁ t₂
    · by_cases hτt : τ ≤ t
      · simp [Φ, hτ2, hτt, show τ ∈ Ioc t₁ t from ⟨hτ2.1, hτt⟩]
      · simp [Φ, hτ2, hτt, show τ ∉ Ioc t₁ t from fun h ↦ hτt h.2]
    · simp [Φ, hτ2, show τ ∉ Ioc t₁ t from fun h ↦ hτ2 (hsub h)]
  have hint_t : IntervalIntegrable
      (fun t : ℝ ↦ ∫ τ in t₁..t, Real.exp (-r * (t - τ)) * f τ) volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine hΦ_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht_mem; exact (hslice t ht_mem).symm
  refine ⟨hint_t, ?_⟩
  have hlhs : (∫ t in t₁..t₂, ∫ τ in t₁..t, Real.exp (-r * (t - τ)) * f τ) =
      ∫ t, (∫ τ, Φ (t, τ) ∂μ) ∂μ := by
    rw [intervalIntegral.integral_of_le ht]; exact setIntegral_congr_fun measurableSet_Ioc hslice
  rw [hlhs, MeasureTheory.integral_integral_swap (μ := μ) (ν := μ) (f := fun t τ ↦ Φ (t, τ)) hΦ_int,
    intervalIntegral.integral_of_le ht, ← integral_const_mul]
  refine setIntegral_mono_on hΦ_int.integral_prod_right (hf_on.const_mul _) measurableSet_Ioc
    fun τ hτ_mem ↦ ?_
  have hinner : (∫ t, Φ (t, τ) ∂μ) = (∫ t in τ..t₂, Real.exp (-r * (t - τ))) * f τ := by
    rw [intervalIntegral.integral_of_le hτ_mem.2, ← integral_mul_const,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    have hsub : Ioc τ t₂ ⊆ Ioc t₁ t₂ := Ioc_subset_Ioc_left hτ_mem.1.le
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton τ)] with t ht_ne
    by_cases ht2 : t ∈ Ioc t₁ t₂
    · by_cases hτt : τ < t
      · simp [Φ, ht2, hτt.le, show t ∈ Ioc τ t₂ from ⟨hτt, ht2.2⟩]
      · have hnotle : ¬ τ ≤ t := fun h ↦ hτt (lt_of_le_of_ne h (Ne.symm ht_ne))
        simp [Φ, ht2, hnotle, show t ∉ Ioc τ t₂ from fun h ↦ hτt h.1]
    · simp [Φ, ht2, show t ∉ Ioc τ t₂ from fun h ↦ ht2 (hsub h)]
  rw [hinner]
  have hmono : (if r = 0 then t₂ - τ else r⁻¹) ≤ if r = 0 then t₂ - t₁ else r⁻¹ := by
    split_ifs <;> linarith [hτ_mem.1]
  exact mul_le_mul_of_nonneg_right
    ((intervalIntegral_exp_neg_mul_sub_le hr).trans hmono) (hf_nn τ ⟨hτ_mem.1.le, hτ_mem.2⟩)

/-! ### 3. Joint Dyadic Schauder Smoothing and Absorption Theorems -/

section Smoothing

variable {E : ℕ → ℝ → ℝ} {E₀ : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {t₁ t₂ s c M : ℝ}

/-- **Dyadic heat-kernel Grönwall / Schauder Besov smoothing estimate.**
For nonnegative dyadic energy families `E`, `E₀`, `F` on `[t₁, t₂]` (`t₁ ≤ t₂`), `s : ℝ`, `c > 0`,
and `M ≥ 0` obeying the exponential heat Duhamel inequality with rate `dyadicHeatRate c j`, proves
simultaneous `L^∞_t B^s` control, two-derivative-gain `L^1_t B^{s + 2}` control, and their combined
sum bound with explicit constant `schauderDyadicConstant c M t₁ t₂`. -/
theorem schauder_dyadic_smoothing (ht : t₁ ≤ t₂) (hc : 0 < c) (hM : 0 ≤ M)
    (hE_nn : ∀ j, ∀ t ∈ Icc t₁ t₂, 0 ≤ E j t) (hE₀_nn : ∀ j, 0 ≤ E₀ j)
    (hF_nn : ∀ j, ∀ t ∈ Icc t₁ t₂, 0 ≤ F j t)
    (hE_int : ∀ j, IntervalIntegrable (E j) volume t₁ t₂)
    (hF_int : ∀ j, IntervalIntegrable (F j) volume t₁ t₂)
    (hE₀_sum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * E₀ j))
    (hF_sum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ∫ t in t₁..t₂, F j t))
    (hduhamel : ∀ j, ∀ t ∈ Icc t₁ t₂,
      E j t ≤ Real.exp (M * (t - t₁)) *
        (Real.exp (-(dyadicHeatRate c j) * (t - t₁)) * E₀ j +
          ∫ τ in t₁..t, Real.exp (-(dyadicHeatRate c j) * (t - τ)) * F j τ)) :
    (∀ t ∈ Icc t₁ t₂,
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * E j t) ∧
      (∑' j : ℕ, (2 : ℝ) ^ (s * j) * E j t) ≤
        Real.exp (M * (t₂ - t₁)) *
          ((∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j) +
            ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F j τ)) ∧
    (Summable (fun j : ℕ ↦ (2 : ℝ) ^ ((s + 2) * j) * ∫ t in t₁..t₂, E j t) ∧
      (∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ t in t₁..t₂, E j t) ≤
        Real.exp (M * (t₂ - t₁)) * max (t₂ - t₁) c⁻¹ *
          ((∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j) +
            ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F j τ)) ∧
    (∀ t ∈ Icc t₁ t₂,
      (∑' j : ℕ, (2 : ℝ) ^ (s * j) * E j t) +
        (∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ τ in t₁..t₂, E j τ) ≤
        schauderDyadicConstant c M t₁ t₂ *
          ((∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j) +
            ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F j τ)) := by
  have hsum_rhs := hE₀_sum.add hF_sum
  have hLinf : ∀ t ∈ Icc t₁ t₂,
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * E j t) ∧
      (∑' j : ℕ, (2 : ℝ) ^ (s * j) * E j t) ≤
        Real.exp (M * (t₂ - t₁)) *
          ((∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j) +
            ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F j τ) := by
    intro t ht_mem
    have hpt (j : ℕ) : (2 : ℝ) ^ (s * j) * E j t ≤
        Real.exp (M * (t₂ - t₁)) *
          ((2 : ℝ) ^ (s * j) * E₀ j + (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F j τ) := by
      have hF_t := (hF_int j).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht_mem.1 ht_mem.2))
      have hker := hF_t.continuousOn_mul (by fun_prop : Continuous fun τ : ℝ ↦
        Real.exp (-(dyadicHeatRate c j) * (t - τ))).continuousOn
      have hint_le : (∫ τ in t₁..t, Real.exp (-(dyadicHeatRate c j) * (t - τ)) * F j τ) ≤
          ∫ τ in t₁..t₂, F j τ := by
        have h1 := intervalIntegral.integral_mono_on ht_mem.1 hker hF_t fun τ hτ ↦
          (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by
            nlinarith [dyadicHeatRate_nonneg hc.le j, sub_nonneg.2 hτ.2]))
            (hF_nn j τ ⟨hτ.1, hτ.2.trans ht_mem.2⟩)).trans_eq (one_mul _)
        have hF_t2 := (hF_int j).mono_set
          (uIcc_subset_uIcc (mem_uIcc_of_le ht_mem.1 ht_mem.2) right_mem_uIcc)
        have hadd := intervalIntegral.integral_add_adjacent_intervals hF_t hF_t2
        have hrem : 0 ≤ ∫ τ in t..t₂, F j τ :=
          intervalIntegral.integral_nonneg ht_mem.2 fun τ hτ ↦ hF_nn j τ ⟨ht_mem.1.trans hτ.1, hτ.2⟩
        linarith
      have hEj : E j t ≤ Real.exp (M * (t₂ - t₁)) * (E₀ j + ∫ τ in t₁..t₂, F j τ) :=
        (hduhamel j t ht_mem).trans ((mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right ht_mem.2 t₁) hM))
          (add_nonneg (mul_nonneg (Real.exp_pos _).le (hE₀_nn j))
            (intervalIntegral.integral_nonneg ht_mem.1 fun τ hτ ↦
              mul_nonneg (Real.exp_pos _).le (hF_nn j τ ⟨hτ.1, hτ.2.trans ht_mem.2⟩)))).trans
          (mul_le_mul_of_nonneg_left
            (add_le_add ((mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by
              nlinarith [dyadicHeatRate_nonneg hc.le j, sub_nonneg.2 ht_mem.1]))
              (hE₀_nn j)).trans_eq (one_mul _)) hint_le) (Real.exp_pos _).le))
      exact (mul_le_mul_of_nonneg_left hEj (by positivity)).trans_eq (by ring)
    have hsum_t := (hsum_rhs.mul_left _).of_nonneg_of_le
      (fun j ↦ mul_nonneg (by positivity) (hE_nn j t ht_mem)) hpt
    refine ⟨hsum_t, (hsum_t.tsum_le_tsum hpt (hsum_rhs.mul_left _)).trans_eq ?_⟩
    rw [tsum_mul_left, hE₀_sum.tsum_add hF_sum]
  have hL1 : Summable (fun j : ℕ ↦ (2 : ℝ) ^ ((s + 2) * j) * ∫ t in t₁..t₂, E j t) ∧
      (∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ t in t₁..t₂, E j t) ≤
        Real.exp (M * (t₂ - t₁)) * max (t₂ - t₁) c⁻¹ *
          ((∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j) +
            ∑' j : ℕ, (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F j τ) := by
    have hpt (j : ℕ) : (2 : ℝ) ^ ((s + 2) * j) * (∫ t in t₁..t₂, E j t) ≤
        Real.exp (M * (t₂ - t₁)) * max (t₂ - t₁) c⁻¹ *
          ((2 : ℝ) ^ (s * j) * E₀ j + (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F j τ) := by
      let r : ℝ := dyadicHeatRate c j
      have hr : 0 ≤ r := dyadicHeatRate_nonneg hc.le j
      have hterm1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-r * (t - t₁)) * E₀ j) volume t₁ t₂ :=
        (Continuous.mul (by fun_prop) continuous_const).intervalIntegrable t₁ t₂
      obtain ⟨hterm2, hvolt⟩ := volterra_exp_integrable_and_le hr ht (hF_nn j) (hF_int j)
      have hstep := intervalIntegral.integral_mono_on ht (hE_int j)
        ((hterm1.add hterm2).const_mul _) fun t ht_mem ↦ (hduhamel j t ht_mem).trans
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right ht_mem.2 t₁) hM))
            (add_nonneg (mul_nonneg (Real.exp_pos _).le (hE₀_nn j))
              (intervalIntegral.integral_nonneg ht_mem.1 fun τ hτ ↦
                mul_nonneg (Real.exp_pos _).le (hF_nn j τ ⟨hτ.1, hτ.2.trans ht_mem.2⟩))))
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hterm1 hterm2,
        intervalIntegral.integral_mul_const] at hstep
      have hE_le : (∫ t in t₁..t₂, E j t) ≤
          Real.exp (M * (t₂ - t₁)) *
            ((if r = 0 then t₂ - t₁ else r⁻¹) * (E₀ j + ∫ τ in t₁..t₂, F j τ)) :=
        hstep.trans (mul_le_mul_of_nonneg_left (by
          rw [mul_add]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (intervalIntegral_exp_neg_mul_sub_le hr) (hE₀_nn j)) hvolt)
          (Real.exp_pos _).le)
      have hdata_nn : 0 ≤ E₀ j + ∫ τ in t₁..t₂, F j τ :=
        add_nonneg (hE₀_nn j) (intervalIntegral.integral_nonneg ht fun τ hτ ↦ hF_nn j τ hτ)
      calc (2 : ℝ) ^ ((s + 2) * j) * (∫ t in t₁..t₂, E j t)
          ≤ Real.exp (M * (t₂ - t₁)) *
              (((2 : ℝ) ^ ((s + 2) * j) * (if r = 0 then t₂ - t₁ else r⁻¹)) *
                (E₀ j + ∫ τ in t₁..t₂, F j τ)) :=
            (mul_le_mul_of_nonneg_left hE_le (by positivity)).trans_eq (by ring)
        _ ≤ Real.exp (M * (t₂ - t₁)) * max (t₂ - t₁) c⁻¹ *
              ((2 : ℝ) ^ (s * j) * E₀ j + (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F j τ) :=
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (rpow_mul_rate_bound_le hc j) hdata_nn)
              (Real.exp_pos _).le).trans_eq (by ring)
    have hsum_L1 := (hsum_rhs.mul_left _).of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg ht fun t ht_mem ↦ hE_nn j t ht_mem)) hpt
    refine ⟨hsum_L1, (hsum_L1.tsum_le_tsum hpt (hsum_rhs.mul_left _)).trans_eq ?_⟩
    rw [tsum_mul_left, hE₀_sum.tsum_add hF_sum]
  refine ⟨hLinf, hL1, fun t ht_mem ↦ (add_le_add (hLinf t ht_mem).2 hL1.2).trans_eq ?_⟩
  rw [schauderDyadicConstant_def]; ring

/-- **Small-perturbation absorption for `schauder_dyadic_smoothing`.**
Absorbs `η * (∑' j, 2 ^ ((s + 2) * j) * ∫ E j)` whenever `schauderDyadicConstant c M t₁ t₂ * η < 1`,
yielding the absorbed constant `C / (1 - C * η)`. -/
theorem schauder_dyadic_smoothing_absorption {G η : ℝ} (ht : t₁ ≤ t₂) (hc : 0 < c) (hM : 0 ≤ M)
    (hη : 0 ≤ η) (hsmall : schauderDyadicConstant c M t₁ t₂ * η < 1)
    (hE_nn : ∀ j, ∀ t ∈ Icc t₁ t₂, 0 ≤ E j t) (hE₀_nn : ∀ j, 0 ≤ E₀ j)
    (hF_nn : ∀ j, ∀ t ∈ Icc t₁ t₂, 0 ≤ F j t) (hE_int : ∀ j, IntervalIntegrable (E j) volume t₁ t₂)
    (hF_int : ∀ j, IntervalIntegrable (F j) volume t₁ t₂)
    (hE₀_sum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * E₀ j))
    (hF_sum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ∫ t in t₁..t₂, F j t))
    (hduhamel : ∀ j, ∀ t ∈ Icc t₁ t₂, E j t ≤ Real.exp (M * (t - t₁)) *
      (Real.exp (-(dyadicHeatRate c j) * (t - t₁)) * E₀ j +
        ∫ τ in t₁..t, Real.exp (-(dyadicHeatRate c j) * (t - τ)) * F j τ))
    (hF_absorb : (∑' j : ℕ, (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F j τ) ≤
      G + η * ∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ τ in t₁..t₂, E j τ) :
    ∀ t ∈ Icc t₁ t₂, (∑' j : ℕ, (2 : ℝ) ^ (s * j) * E j t) +
      (∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ τ in t₁..t₂, E j τ) ≤
        schauderDyadicConstant c M t₁ t₂ / (1 - schauderDyadicConstant c M t₁ t₂ * η) *
          ((∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j) + G) := by
  have hsm := schauder_dyadic_smoothing ht hc hM hE_nn hE₀_nn hF_nn hE_int hF_int hE₀_sum hF_sum
    hduhamel
  set C : ℝ := schauderDyadicConstant c M t₁ t₂
  have hC_pos : 0 < C := schauderDyadicConstant_pos ht
  have hden_pos : 0 < 1 - C * η := sub_pos.2 hsmall
  have hCη_nn : 0 ≤ C * η := mul_nonneg hC_pos.le hη
  intro t ht_mem
  set S : ℝ := ∑' j : ℕ, (2 : ℝ) ^ (s * j) * E j t
  set X : ℝ := ∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ τ in t₁..t₂, E j τ
  set I₀ : ℝ := ∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j
  have hS_nn : 0 ≤ S := tsum_nonneg fun j ↦ mul_nonneg (by positivity) (hE_nn j t ht_mem)
  have hcomb : S + X ≤ C * (I₀ + (G + η * X)) :=
    (hsm.2.2 t ht_mem).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hF_absorb) hC_pos.le)
  have hmul : (1 - C * η) * (S + X) ≤ C * (I₀ + G) := by nlinarith
  exact ((le_div_iff₀' hden_pos).2 (by simpa only [mul_assoc] using hmul)).trans_eq (by ring)

/-- **Half-threshold absorption corollary (`C * η ≤ 1 / 2`) for `schauder_dyadic_smoothing`.** -/
theorem schauder_dyadic_smoothing_absorption_half {G η : ℝ} (ht : t₁ ≤ t₂) (hc : 0 < c) (hM : 0 ≤ M)
    (hη : 0 ≤ η) (hhalf : schauderDyadicConstant c M t₁ t₂ * η ≤ 1 / 2) (hG_nn : 0 ≤ G)
    (hE_nn : ∀ j, ∀ t ∈ Icc t₁ t₂, 0 ≤ E j t) (hE₀_nn : ∀ j, 0 ≤ E₀ j)
    (hF_nn : ∀ j, ∀ t ∈ Icc t₁ t₂, 0 ≤ F j t) (hE_int : ∀ j, IntervalIntegrable (E j) volume t₁ t₂)
    (hF_int : ∀ j, IntervalIntegrable (F j) volume t₁ t₂)
    (hE₀_sum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * E₀ j))
    (hF_sum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ∫ t in t₁..t₂, F j t))
    (hduhamel : ∀ j, ∀ t ∈ Icc t₁ t₂, E j t ≤ Real.exp (M * (t - t₁)) *
      (Real.exp (-(dyadicHeatRate c j) * (t - t₁)) * E₀ j +
        ∫ τ in t₁..t, Real.exp (-(dyadicHeatRate c j) * (t - τ)) * F j τ))
    (hF_absorb : (∑' j : ℕ, (2 : ℝ) ^ (s * j) * ∫ τ in t₁..t₂, F j τ) ≤
      G + η * ∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ τ in t₁..t₂, E j τ) :
    ∀ t ∈ Icc t₁ t₂, (∑' j : ℕ, (2 : ℝ) ^ (s * j) * E j t) +
      (∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ τ in t₁..t₂, E j τ) ≤
        2 * schauderDyadicConstant c M t₁ t₂ * ((∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j) + G) := by
  have habs := schauder_dyadic_smoothing_absorption ht hc hM hη (by linarith) hE_nn hE₀_nn hF_nn
    hE_int hF_int hE₀_sum hF_sum hduhamel hF_absorb
  set C : ℝ := schauderDyadicConstant c M t₁ t₂
  have hC_pos : 0 < C := schauderDyadicConstant_pos ht
  have hfrac : C / (1 - C * η) ≤ 2 * C := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - C * η)]; nlinarith
  have hI₀G_nn : 0 ≤ (∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j) + G :=
    add_nonneg (tsum_nonneg fun j ↦ mul_nonneg (by positivity) (hE₀_nn j)) hG_nn
  exact fun t ht_mem ↦ (habs t ht_mem).trans (mul_le_mul_of_nonneg_right hfrac hI₀G_nn)

end Smoothing

/-! ### 4. Active Positive Witness and Zero-Dissipation Sharpness -/

/-- **Active positive witness for `schauder_dyadic_smoothing`.**
Single-mode decaying heat profile on block `j = 1` with strictly positive `L^∞_t B^s` and
`L^1_t B^{s + 2}` norms. -/
theorem exists_pos_schauder_dyadic_smoothing_witness {t₁ t₂ s c M : ℝ} (ht : t₁ < t₂)
    (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ (E : ℕ → ℝ → ℝ) (E₀ : ℕ → ℝ) (F : ℕ → ℝ → ℝ),
      0 < dyadicHeatRate c 1 ∧ (∀ j, ∀ t ∈ Icc t₁ t₂, 0 ≤ E j t) ∧ (∀ j, 0 ≤ E₀ j) ∧
      (∀ j, ∀ t ∈ Icc t₁ t₂, 0 ≤ F j t) ∧ (∀ j, IntervalIntegrable (E j) volume t₁ t₂) ∧
      (∀ j, IntervalIntegrable (F j) volume t₁ t₂) ∧
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * E₀ j) ∧
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * ∫ t in t₁..t₂, F j t) ∧
      (∀ j, ∀ t ∈ Icc t₁ t₂, E j t ≤ Real.exp (M * (t - t₁)) *
        (Real.exp (-(dyadicHeatRate c j) * (t - t₁)) * E₀ j +
          ∫ τ in t₁..t, Real.exp (-(dyadicHeatRate c j) * (t - τ)) * F j τ)) ∧
      (∀ t ∈ Icc t₁ t₂, 0 < ∑' j : ℕ, (2 : ℝ) ^ (s * j) * E j t) ∧
      (0 < ∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ t in t₁..t₂, E j t) := by
  let E : ℕ → ℝ → ℝ := fun j t ↦ if j = 1 then Real.exp (-(dyadicHeatRate c 1) * (t - t₁)) else 0
  let E₀ : ℕ → ℝ := fun j ↦ if j = 1 then 1 else 0
  have hcont : Continuous fun t : ℝ ↦ Real.exp (-(dyadicHeatRate c 1) * (t - t₁)) := by fun_prop
  refine ⟨E, E₀, fun _ _ ↦ 0, dyadicHeatRate_succ_pos hc 0,
    fun j _ _ ↦ by dsimp only [E]; split_ifs <;> positivity,
    fun j ↦ by dsimp only [E₀]; split_ifs <;> positivity, fun _ _ _ ↦ le_rfl,
    fun j ↦ by
      dsimp only [E]; split_ifs
      exacts [hcont.intervalIntegrable t₁ t₂, intervalIntegrable_const],
    fun _ ↦ intervalIntegrable_const,
    summable_of_ne_finset_zero (s := {1}) fun j hj ↦ by simp [E₀, Finset.mem_singleton.not.1 hj],
    by simp, ?_, ?_, ?_⟩
  · intro j t ht_mem
    dsimp only [E, E₀]; simp only [mul_zero, intervalIntegral.integral_zero, add_zero]
    split_ifs with hj
    · subst hj
      simpa using mul_le_mul_of_nonneg_right
        (Real.one_le_exp (mul_nonneg hM (sub_nonneg.2 ht_mem.1))) (Real.exp_pos _).le
    · simp
  · intro t _; rw [tsum_eq_single 1 (fun j hj ↦ by simp [E, hj])]
    simp only [E, ↓reduceIte]; positivity
  · rw [tsum_eq_single 1 (fun j hj ↦ by simp [E, hj])]; simp only [E, ↓reduceIte]
    have hint_pos := intervalIntegral.integral_pos ht hcont.continuousOn
      (fun t _ ↦ (Real.exp_pos _).le) ⟨t₁, left_mem_Icc.2 ht.le, Real.exp_pos _⟩
    positivity

/-- **Zero-dissipation sharpness counterexample (`c = 0`).**
Without parabolic dissipation (`c = 0`), no uniform constant bounds `L^1_t B^{s + 2}` by `B^s`
initial data on any nondegenerate interval `t₁ < t₂`. -/
theorem not_uniform_smoothing_without_dissipation {t₁ t₂ s M : ℝ} (ht : t₁ < t₂) (hM : 0 ≤ M) :
    ¬ ∃ K : ℝ, ∀ (E : ℕ → ℝ → ℝ) (E₀ : ℕ → ℝ),
      (∀ j, ∀ t ∈ Icc t₁ t₂, 0 ≤ E j t) → (∀ j, 0 ≤ E₀ j) →
      (∀ j, IntervalIntegrable (E j) volume t₁ t₂) →
      Summable (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * E₀ j) →
      (∀ j, ∀ t ∈ Icc t₁ t₂,
        E j t ≤ Real.exp (M * (t - t₁)) *
          (Real.exp (-(dyadicHeatRate 0 j) * (t - t₁)) * E₀ j)) →
      (∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ t in t₁..t₂, E j t) ≤
        K * ∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j := by
  rintro ⟨K, hK⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (K / (t₂ - t₁))
  let E₀ : ℕ → ℝ := fun j ↦ if j = N then (2 : ℝ) ^ (-s * N) else 0
  have hE₀_nn (j : ℕ) : 0 ≤ E₀ j := by dsimp only [E₀]; split_ifs <;> positivity
  have hbound := hK (fun j _ ↦ E₀ j) E₀ (fun j _ _ ↦ hE₀_nn j) hE₀_nn
    (fun _ ↦ intervalIntegrable_const)
    (summable_of_ne_finset_zero (s := {N}) fun j hj ↦ by simp [E₀, Finset.mem_singleton.not.1 hj])
    fun j t ht_mem ↦ by
      simp only [dyadicHeatRate_zero_left, neg_zero, zero_mul, Real.exp_zero, one_mul]
      simpa using mul_le_mul_of_nonneg_right
        (Real.one_le_exp (mul_nonneg hM (sub_nonneg.2 ht_mem.1))) (hE₀_nn j)
  have hI₀ : (∑' j : ℕ, (2 : ℝ) ^ (s * j) * E₀ j) = 1 := by
    rw [tsum_eq_single N (fun j hj ↦ by simp [E₀, hj])]
    simp only [E₀, ↓reduceIte, ← Real.rpow_add two_pos]
    rw [show s * (N : ℝ) + -s * (N : ℝ) = 0 by ring, Real.rpow_zero]
  have hL1 : (∑' j : ℕ, (2 : ℝ) ^ ((s + 2) * j) * ∫ _t in t₁..t₂, E₀ j) =
      (2 : ℝ) ^ (2 * N) * (t₂ - t₁) := by
    rw [tsum_eq_single N (fun j hj ↦ by simp [E₀, hj])]
    simp only [E₀, ↓reduceIte, intervalIntegral.integral_const, smul_eq_mul]
    rw [← mul_assoc, mul_right_comm ((2 : ℝ) ^ _), ← Real.rpow_add two_pos,
      show (s + 2) * (N : ℝ) + -s * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hI₀, hL1, mul_one] at hbound
  have hpow_ge : (N : ℝ) < (2 : ℝ) ^ (2 * N) :=
    (by exact_mod_cast Nat.lt_two_pow_self (n := N) : (N : ℝ) < (2 : ℝ) ^ N).trans_le
      (pow_le_pow_right₀ one_le_two (by omega))
  linarith [(div_lt_iff₀ (sub_pos.2 ht)).1 (hN.trans hpow_ge)]
end TauCeti.BesovSpace
end
