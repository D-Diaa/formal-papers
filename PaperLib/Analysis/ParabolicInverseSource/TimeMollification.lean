module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Temporal Reflection, Smooth Mollification, and $L^2$ Convolution Convergence

This module provides reusable 1D temporal mollification and even-reflection primitives on finite
time intervals $[a, b]$ ($a < b$):

1. **Standard even smooth mollifier (`exists_even_smooth_mollifier`, `scaledMollifier`)**:
   constructs $\rho \in C^\infty(\mathbb{R})$ with $\rho \ge 0$, $\rho(-t) = \rho(t)$,
   $\mathrm{supp}(\rho) \subseteq [-1, 1]$, and $\int_{-1}^1 \rho(t)\,dt = 1$, together with
   rescalings $\rho_\varepsilon(t) = \varepsilon^{-1} \rho(t / \varepsilon)$.
2. **Even endpoint time reflection (`foldTime`, `foldTimeDeriv`)**: maps
   $[a - \frac{b-a}{2}, b + \frac{b-a}{2}]$ continuously and two-to-one onto $[a, b]$, preserving
   interval integrability, Lebesgue null sets, and absolute continuity (fundamental theorem of
   calculus primitives).
3. **$L^2$ temporal convolution convergence (`tendsto_timeConv_L2`,
   `tendsto_timeConv_euclidean_L2`)**: for any finite measure space $(X, \mu)$ and any scalar or
   Euclidean-valued $F \in L^2(\mu \otimes \mathrm{Leb}|_{[a - \varepsilon_0, b + \varepsilon_0]})$,
   the temporal mollifications $\rho_{\varepsilon_k} *_t F$ converge to $F$ in
   $L^2(\mu \otimes \mathrm{Leb}|_{[a, b]})$.

## Main declarations

* `ParabolicInverseSource.exists_even_smooth_mollifier`
* `ParabolicInverseSource.scaledMollifier`, `ParabolicInverseSource.scaledMollifier_def`,
  `ParabolicInverseSource.scaledMollifier_apply`
* `ParabolicInverseSource.foldTime`, `ParabolicInverseSource.foldTime_def`,
  `ParabolicInverseSource.foldTime_apply`
* `ParabolicInverseSource.foldTimeDeriv`, `ParabolicInverseSource.foldTimeDeriv_def`,
  `ParabolicInverseSource.foldTimeDeriv_apply`
* `ParabolicInverseSource.tendsto_timeConv_L2`
* `ParabolicInverseSource.tendsto_timeConv_euclidean_L2`
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace ParabolicInverseSource

/-! ### Standard Smooth Even Mollifier and Scaled Rescalings -/

section SmoothMollifier

/-- Existence of a standard smooth nonnegative even mollifier $\rho \in C^\infty(\mathbb{R})$
vanishing outside $(-1, 1)$ with unit integral $\int_{-1}^1 \rho(t)\,dt = 1$. -/
theorem exists_even_smooth_mollifier :
    ∃ ρ : ℝ → ℝ,
      ContDiff ℝ ∞ ρ ∧
      (∀ t : ℝ, 0 ≤ ρ t) ∧
      (∀ t : ℝ, ρ (-t) = ρ t) ∧
      (∀ t : ℝ, 1 ≤ |t| → ρ t = 0) ∧
      (∫ t in (-1 : ℝ)..1, ρ t) = 1 := by
  let φ₀ : ℝ → ℝ := fun t ↦ Real.smoothTransition (1 - t ^ 2)
  have hφ₀_cd : ContDiff ℝ ∞ φ₀ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hφ₀_nn : ∀ t : ℝ, 0 ≤ φ₀ t := fun t ↦ Real.smoothTransition.nonneg _
  have hφ₀_even : ∀ t : ℝ, φ₀ (-t) = φ₀ t := fun t ↦ by simp only [φ₀, neg_sq]
  have hφ₀_supp : ∀ t : ℝ, 1 ≤ |t| → φ₀ t = 0 := fun t ht ↦ by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have hsq : 1 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    linarith
  let c₀ : ℝ := Real.smoothTransition (3 / 4 : ℝ)
  have hc₀_pos : 0 < c₀ := Real.smoothTransition.pos_of_pos (by norm_num)
  have hφ₀_mid : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), c₀ ≤ φ₀ t := fun t ht ↦ by
    refine Real.smoothTransition.monotone ?_
    have ht1 : -(1 / 2 : ℝ) ≤ t := by linarith [ht.1]
    have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨ht1, ht.2⟩
    have hsq : t ^ 2 ≤ 1 / 4 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    linarith
  let I₀ : ℝ := ∫ t in (-1 : ℝ)..1, φ₀ t
  have hI₀_pos : 0 < I₀ := by
    have h1 : (∫ _ in (-1 / 2 : ℝ)..(1 / 2), c₀) ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2), φ₀ t :=
      intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hφ₀_cd.continuous.intervalIntegrable _ _) hφ₀_mid
    have hc_val : (∫ _ in (-1 / 2 : ℝ)..(1 / 2), c₀) = c₀ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have h2 : (∫ t in (-1 / 2 : ℝ)..(1 / 2), φ₀ t) ≤ ∫ t in (-1 : ℝ)..1, φ₀ t := by
      have h_left : 0 ≤ ∫ t in (-1 : ℝ)..(-1 / 2 : ℝ), φ₀ t :=
        intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ hφ₀_nn t
      have h_right : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, φ₀ t :=
        intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ hφ₀_nn t
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hφ₀_cd.continuous.intervalIntegrable (μ := volume) (-1 : ℝ) (-1 / 2 : ℝ))
        (hφ₀_cd.continuous.intervalIntegrable (μ := volume) (-1 / 2 : ℝ) (1 / 2 : ℝ))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hφ₀_cd.continuous.intervalIntegrable (μ := volume) (-1 : ℝ) (1 / 2 : ℝ))
        (hφ₀_cd.continuous.intervalIntegrable (μ := volume) (1 / 2 : ℝ) 1)
      linarith
    exact hc₀_pos.trans_le ((hc_val.symm.trans_le h1).trans h2)
  refine ⟨fun t ↦ I₀⁻¹ * φ₀ t, contDiff_const.mul hφ₀_cd,
    fun t ↦ mul_nonneg (inv_nonneg.mpr hI₀_pos.le) (hφ₀_nn t),
    fun t ↦ by dsimp only; rw [hφ₀_even], fun t ht ↦ by dsimp only; rw [hφ₀_supp t ht, mul_zero],
    ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ hI₀_pos.ne'

/-- Rescaled 1D mollifier kernel $\rho_\varepsilon(t) = \varepsilon^{-1} \rho(t / \varepsilon)$. -/
@[expose]
def scaledMollifier (ρ : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  ε⁻¹ * ρ (t / ε)

theorem scaledMollifier_def (ρ : ℝ → ℝ) (ε : ℝ) :
    scaledMollifier ρ ε = fun t ↦ ε⁻¹ * ρ (t / ε) := rfl

@[simp]
theorem scaledMollifier_apply (ρ : ℝ → ℝ) (ε t : ℝ) :
    scaledMollifier ρ ε t = ε⁻¹ * ρ (t / ε) := rfl

theorem contDiff_scaledMollifier {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (ε : ℝ) :
    ContDiff ℝ ∞ (scaledMollifier ρ ε) := by
  simpa only [scaledMollifier_def, Function.comp_def, id_eq] using
    contDiff_const.mul (hρ.comp ((contDiff_id : ContDiff ℝ ∞ fun t : ℝ ↦ t).div_const ε))

theorem continuous_scaledMollifier {ρ : ℝ → ℝ} (hρ : Continuous ρ) (ε : ℝ) :
    Continuous (scaledMollifier ρ ε) :=
  continuous_const.mul (hρ.comp (continuous_id.div_const ε))

theorem scaledMollifier_nonneg {ρ : ℝ → ℝ} {ε : ℝ} (hρ_nn : ∀ t, 0 ≤ ρ t) (hε : 0 < ε)
    (t : ℝ) : 0 ≤ scaledMollifier ρ ε t :=
  mul_nonneg (inv_nonneg.mpr hε.le) (hρ_nn _)

theorem scaledMollifier_eq_zero_of_le_abs {ρ : ℝ → ℝ} {ε : ℝ}
    (hρ_supp : ∀ t, 1 ≤ |t| → ρ t = 0) (hε : 0 < ε) {t : ℝ} (ht : ε ≤ |t|) :
    scaledMollifier ρ ε t = 0 := by
  rw [scaledMollifier_apply, hρ_supp (t / ε) ?_, mul_zero]
  rw [abs_div, abs_of_pos hε]
  exact (one_le_div hε).mpr ht

theorem intervalIntegral_scaledMollifier_eq_one {ρ : ℝ → ℝ} {ε : ℝ}
    (hρ_int : (∫ t in (-1 : ℝ)..1, ρ t) = 1) (hε : 0 < ε) :
    (∫ t in (-ε)..ε, scaledMollifier ρ ε t) = 1 := by
  simp_rw [scaledMollifier_apply]
  have hcomp := intervalIntegral.integral_comp_div (f := ρ) (a := -ε) (b := ε) hε.ne'
  rw [intervalIntegral.integral_const_mul, hcomp, smul_eq_mul, neg_div, div_self hε.ne',
    ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  exact hρ_int

theorem intervalIntegral_scaledMollifier_shift_eq_one {ρ : ℝ → ℝ} {a b ε t : ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : ∀ r, 1 ≤ |r| → ρ r = 0)
    (hρ_int : (∫ r in (-1 : ℝ)..1, ρ r) = 1)
    (hε : 0 < ε) (hε_le : ε ≤ (b - a) / 2) (ht : t ∈ Set.Icc a b) :
    (∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2), scaledMollifier ρ ε (t - τ)) = 1 := by
  rw [intervalIntegral.integral_comp_sub_left (fun s ↦ scaledMollifier ρ ε s) t]
  have hle_left : t - (b + (b - a) / 2) ≤ -ε := by linarith [ht.2, hε_le]
  have hle_right : ε ≤ t - (a - (b - a) / 2) := by linarith [ht.1, hε_le]
  have hzero_left : (∫ s in (t - (b + (b - a) / 2))..(-ε), scaledMollifier ρ ε s) = 0 := by
    have hz : (∫ s in (t - (b + (b - a) / 2))..(-ε), scaledMollifier ρ ε s) =
        ∫ _ in (t - (b + (b - a) / 2))..(-ε), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦
        scaledMollifier_eq_zero_of_le_abs hρ_supp hε ?_
      rw [Set.uIcc_of_le hle_left] at hs
      rw [abs_of_nonpos (hs.2.trans (neg_nonpos.mpr hε.le))]; linarith [hs.2]
    rw [hz, intervalIntegral.integral_zero]
  have hzero_right : (∫ s in ε..(t - (a - (b - a) / 2)), scaledMollifier ρ ε s) = 0 := by
    have hz : (∫ s in ε..(t - (a - (b - a) / 2)), scaledMollifier ρ ε s) =
        ∫ _ in ε..(t - (a - (b - a) / 2)), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦
        scaledMollifier_eq_zero_of_le_abs hρ_supp hε ?_
      rw [Set.uIcc_of_le hle_right] at hs
      rw [abs_of_nonneg (hε.le.trans hs.1)]; exact hs.1
    rw [hz, intervalIntegral.integral_zero]
  have hcont : Continuous (scaledMollifier ρ ε) := continuous_scaledMollifier hρ_cont ε
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (t - (b + (b - a) / 2)) (-ε))
    (hcont.intervalIntegrable (μ := volume) (-ε) ε)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (t - (b + (b - a) / 2)) ε)
    (hcont.intervalIntegrable (μ := volume) ε (t - (a - (b - a) / 2)))
  rw [hzero_left, zero_add] at hsp1
  rw [← hsp2, ← hsp1, hzero_right, add_zero]
  exact intervalIntegral_scaledMollifier_eq_one hρ_int hε

end SmoothMollifier

/-! ### Even Endpoint Time Reflection -/

section FoldTime

/-- Even reflection of time across the endpoints $a$ and $b$, mapping
$[a - \frac{b-a}{2}, b + \frac{b-a}{2}]$ continuously onto $[a, b]$. -/
@[expose]
def foldTime (a b t : ℝ) : ℝ :=
  if t < a then 2 * a - t else if t ≤ b then t else 2 * b - t

theorem foldTime_def (a b : ℝ) :
    foldTime a b = fun t ↦ if t < a then 2 * a - t else if t ≤ b then t else 2 * b - t := rfl

@[simp]
theorem foldTime_apply (a b t : ℝ) :
    foldTime a b t = if t < a then 2 * a - t else if t ≤ b then t else 2 * b - t := rfl

/-- Piecewise sign derivative of `foldTime a b`: $+1$ inside $[a, b]$ and $-1$ on the reflected
wings outside $[a, b]$. -/
@[expose]
def foldTimeDeriv (a b t : ℝ) : ℝ :=
  if t < a then -1 else if t ≤ b then 1 else -1

theorem foldTimeDeriv_def (a b : ℝ) :
    foldTimeDeriv a b = fun t ↦ if t < a then -1 else if t ≤ b then 1 else -1 := rfl

@[simp]
theorem foldTimeDeriv_apply (a b t : ℝ) :
    foldTimeDeriv a b t = if t < a then -1 else if t ≤ b then 1 else -1 := rfl

theorem continuous_foldTime {a b : ℝ} (hab : a < b) : Continuous (foldTime a b) := by
  let f₁ : ℝ → ℝ := fun t ↦ if t ≤ a then 2 * a - t else t
  have hf₁ : Continuous f₁ :=
    Continuous.if_le (continuous_const.sub continuous_id) continuous_id continuous_id
      continuous_const fun t ht ↦ by linarith
  have hf₂ : Continuous (fun t ↦ if t ≤ b then f₁ t else 2 * b - t) :=
    Continuous.if_le hf₁ (continuous_const.sub continuous_id) continuous_id continuous_const
      fun t ht ↦ by rw [ht]; simp [f₁, hab.not_ge]; ring
  refine hf₂.congr fun t ↦ ?_
  dsimp only [foldTime, f₁]
  split_ifs <;> linarith

theorem measurable_foldTimeDeriv (a b : ℝ) : Measurable (foldTimeDeriv a b) :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)

theorem foldTime_eq_self {a b t : ℝ} (ht : t ∈ Set.Icc a b) : foldTime a b t = t := by
  simp [foldTime_apply, not_lt.mpr ht.1, ht.2]

theorem foldTime_mem_Icc {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2)) :
    foldTime a b t ∈ Set.Icc a b := by
  dsimp only [foldTime]
  split_ifs with hlt hle
  · exact ⟨by linarith, by linarith [ht.1]⟩
  · exact ⟨not_lt.mp hlt, hle⟩
  · exact ⟨by linarith [ht.2], by linarith [not_le.mp hle]⟩

private lemma uIcc_subset_uIcc_of_le (u v x y : ℝ) (huv : u ≤ v) (hxy : x ≤ y)
    (hux : x ≤ u) (hvy : v ≤ y) : Set.uIcc u v ⊆ Set.uIcc x y := by
  rw [Set.uIcc_of_le huv, Set.uIcc_of_le hxy]
  exact Set.Icc_subset_Icc hux hvy

theorem intervalIntegral_foldTime_comp_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf_int : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun τ ↦ f (foldTime a b τ)) volume
        (a - (b - a) / 2) (b + (b - a) / 2) ∧
      (∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2), f (foldTime a b τ)) ≤
        2 * (∫ τ in a..b, f τ) := by
  have hε₀ : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have hI₁ : IntervalIntegrable (fun τ ↦ f (2 * a - τ)) volume (a - (b - a) / 2) a := by
    have hsub := (hf_int.mono_set (uIcc_subset_uIcc_of_le a (a + (b - a) / 2) a b
      (by linarith) hab.le le_rfl (by linarith))).comp_sub_left (2 * a)
    simpa [show 2 * a - (a + (b - a) / 2) = a - (b - a) / 2 by ring,
      show 2 * a - a = a by ring] using hsub.symm
  have hI₃ : IntervalIntegrable (fun τ ↦ f (2 * b - τ)) volume b (b + (b - a) / 2) := by
    have hsub := (hf_int.mono_set (uIcc_subset_uIcc_of_le (b - (b - a) / 2) b a b
      (by linarith) hab.le (by linarith) le_rfl)).comp_sub_left (2 * b)
    simpa [show 2 * b - (b - (b - a) / 2) = b + (b - a) / 2 by ring,
      show 2 * b - b = b by ring] using hsub.symm
  have hJ₁ : IntervalIntegrable (fun τ ↦ f (foldTime a b τ)) volume (a - (b - a) / 2) a := by
    refine hI₁.congr_uIoo fun τ hτ ↦ ?_
    rw [Set.uIoo_of_le (by linarith)] at hτ
    simp [foldTime_apply, hτ.2]
  have hJ₂ : IntervalIntegrable (fun τ ↦ f (foldTime a b τ)) volume a b := by
    refine hf_int.congr_uIoo fun τ hτ ↦ ?_
    rw [Set.uIoo_of_le hab.le] at hτ
    simp [foldTime_apply, not_lt.mpr hτ.1.le, hτ.2.le]
  have hJ₃ : IntervalIntegrable (fun τ ↦ f (foldTime a b τ)) volume b (b + (b - a) / 2) := by
    refine hI₃.congr_uIoo fun τ hτ ↦ ?_
    rw [Set.uIoo_of_le (by linarith)] at hτ
    have hlt : ¬ (τ < a) := not_lt.mpr (hab.le.trans hτ.1.le)
    have hle : ¬ (τ ≤ b) := not_le.mpr hτ.1
    simp [foldTime_apply, hlt, hle]
  refine ⟨(hJ₁.trans hJ₂).trans hJ₃, ?_⟩
  have heq₁ : (∫ τ in (a - (b - a) / 2)..a, f (foldTime a b τ)) =
      ∫ u in a..(a + (b - a) / 2), f u := by
    have hae : (∫ τ in (a - (b - a) / 2)..a, f (foldTime a b τ)) =
        ∫ τ in (a - (b - a) / 2)..a, f (2 * a - τ) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      simp [foldTime_apply, hτ.2]
    rw [hae, intervalIntegral.integral_comp_sub_left f (2 * a)]
    simp [show 2 * a - (a - (b - a) / 2) = a + (b - a) / 2 by ring, show 2 * a - a = a by ring]
  have heq₂ : (∫ τ in a..b, f (foldTime a b τ)) = ∫ τ in a..b, f τ := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [Set.uIoc_of_le hab.le] at hτ
    simp [foldTime_apply, not_lt.mpr hτ.1.le, hτ.2]
  have heq₃ : (∫ τ in b..(b + (b - a) / 2), f (foldTime a b τ)) =
      ∫ u in (b - (b - a) / 2)..b, f u := by
    have hae : (∫ τ in b..(b + (b - a) / 2), f (foldTime a b τ)) =
        ∫ τ in b..(b + (b - a) / 2), f (2 * b - τ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
      rw [Set.uIoc_of_le (by linarith)] at hτ
      have hlt : ¬ (τ < a) := not_lt.mpr (hab.le.trans hτ.1.le)
      have hle : ¬ (τ ≤ b) := not_le.mpr hτ.1
      simp [foldTime_apply, hlt, hle]
    rw [hae, intervalIntegral.integral_comp_sub_left f (2 * b)]
    simp [show 2 * b - (b + (b - a) / 2) = b - (b - a) / 2 by ring, show 2 * b - b = b by ring]
  have hsp_full := intervalIntegral.integral_add_adjacent_intervals (hJ₁.trans hJ₂) hJ₃
  have h12 := intervalIntegral.integral_add_adjacent_intervals hJ₁ hJ₂
  have hsum_ab : (∫ u in a..(a + (b - a) / 2), f u) + (∫ u in (b - (b - a) / 2)..b, f u) =
      ∫ u in a..b, f u := by
    have hmid : a + (b - a) / 2 = b - (b - a) / 2 := by ring
    rw [hmid]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (uIcc_subset_uIcc_of_le a (b - (b - a) / 2) a b
        (by linarith) hab.le le_rfl (by linarith)))
      (hf_int.mono_set (uIcc_subset_uIcc_of_le (b - (b - a) / 2) b a b
        (by linarith) hab.le (by linarith) le_rfl))
  have hnonneg : 0 ≤ ∫ τ in a..b, f τ :=
    intervalIntegral.integral_nonneg hab.le fun τ _ ↦ hf_nn τ
  linarith

private lemma volume_preimage_sub_left_eq_zero {c : ℝ} {N : Set ℝ} (hN : volume N = 0) :
    volume ((fun τ : ℝ ↦ c - τ) ⁻¹' N) = 0 := by
  have hqmp : QuasiMeasurePreserving (fun τ : ℝ ↦ c - τ) (volume : Measure ℝ) volume := by
    have h1 := (measurePreserving_add_left (volume : Measure ℝ) c).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (r := (-1 : ℝ)) (by norm_num))
    convert h1 using 1
    ext τ; simp [sub_eq_add_neg]
  exact hqmp.preimage_null hN

theorem ae_foldTime_mem_of_ae {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP : ∀ᵐ τ ∂(volume.restrict (Set.Icc a b)), P τ) :
    ∀ᵐ τ ∂(volume.restrict (Set.Icc (a - (b - a) / 2) (b + (b - a) / 2))),
      P (foldTime a b τ) := by
  let N : Set ℝ := {τ | τ ∈ Set.Icc a b ∧ ¬ P τ}
  have hN_null : volume N = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hP
    convert hP using 2
    ext τ; simp only [N, Set.mem_ofPred_eq]; tauto
  have hN₁ : volume ((fun τ ↦ 2 * a - τ) ⁻¹' N) = 0 := volume_preimage_sub_left_eq_zero hN_null
  have hN₃ : volume ((fun τ ↦ 2 * b - τ) ⁻¹' N) = 0 := volume_preimage_sub_left_eq_zero hN_null
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  refine measure_mono_null (fun τ hτ ↦ ?_)
    (measure_union_null (measure_union_null hN_null hN₁) hN₃)
  simp only [Set.mem_ofPred_eq, not_imp] at hτ
  have hmem : foldTime a b τ ∈ N := ⟨foldTime_mem_Icc hab hτ.1, hτ.2⟩
  rcases lt_trichotomy τ a with hlt | rfl | hgt
  · exact Or.inl (Or.inr (by simpa [foldTime_apply, hlt] using hmem))
  · exact Or.inl (Or.inl (by simpa [foldTime_apply, hab.le] using hmem))
  · by_cases hle : τ ≤ b
    · exact Or.inl (Or.inl (by simpa [foldTime_apply, hgt.not_gt, hle] using hmem))
    · exact Or.inr (by simpa [foldTime_apply, hgt.not_gt, hle] using hmem)

theorem intervalIntegral_foldTime_ftc {a b : ℝ} (hab : a < b) {f df : ℝ → ℝ}
    (hdf : IntervalIntegrable df volume a b)
    (hftc : ∀ τ ∈ Set.Icc a b, f τ - f a = ∫ s in a..τ, df s) :
    IntervalIntegrable (fun τ ↦ foldTimeDeriv a b τ * df (foldTime a b τ)) volume
        (a - (b - a) / 2) (b + (b - a) / 2) ∧
      ∀ s₁ ∈ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2),
        ∀ s₂ ∈ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2),
        f (foldTime a b s₂) - f (foldTime a b s₁) =
          ∫ τ in s₁..s₂, foldTimeDeriv a b τ * df (foldTime a b τ) := by
  have hε₀ : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  let g : ℝ → ℝ := fun τ ↦ foldTimeDeriv a b τ * df (foldTime a b τ)
  have hg₁ : IntervalIntegrable g volume (a - (b - a) / 2) a := by
    have hsub := (hdf.mono_set (uIcc_subset_uIcc_of_le a (a + (b - a) / 2) a b
      (by linarith) hab.le le_rfl (by linarith))).comp_sub_left (2 * a)
    have hbase : IntervalIntegrable (fun τ ↦ (-1 : ℝ) * df (2 * a - τ)) volume
        (a - (b - a) / 2) a := by
      refine IntervalIntegrable.const_mul ?_ (-1 : ℝ)
      simpa [show 2 * a - (a + (b - a) / 2) = a - (b - a) / 2 by ring,
        show 2 * a - a = a by ring] using hsub.symm
    refine hbase.congr_uIoo fun τ hτ ↦ ?_
    rw [Set.uIoo_of_le (by linarith)] at hτ
    simp [g, foldTimeDeriv_apply, foldTime_apply, hτ.2]
  have hg₂ : IntervalIntegrable g volume a b := by
    refine hdf.congr_uIoo fun τ hτ ↦ ?_
    rw [Set.uIoo_of_le hab.le] at hτ
    simp [g, foldTimeDeriv_apply, foldTime_apply, not_lt.mpr hτ.1.le, hτ.2.le]
  have hg₃ : IntervalIntegrable g volume b (b + (b - a) / 2) := by
    have hsub := (hdf.mono_set (uIcc_subset_uIcc_of_le (b - (b - a) / 2) b a b
      (by linarith) hab.le (by linarith) le_rfl)).comp_sub_left (2 * b)
    have hbase : IntervalIntegrable (fun τ ↦ (-1 : ℝ) * df (2 * b - τ)) volume
        b (b + (b - a) / 2) := by
      refine IntervalIntegrable.const_mul ?_ (-1 : ℝ)
      simpa [show 2 * b - (b - (b - a) / 2) = b + (b - a) / 2 by ring,
        show 2 * b - b = b by ring] using hsub.symm
    refine hbase.congr_uIoo fun τ hτ ↦ ?_
    rw [Set.uIoo_of_le (by linarith)] at hτ
    have hlt : ¬ (τ < a) := not_lt.mpr (hab.le.trans hτ.1.le)
    have hle : ¬ (τ ≤ b) := not_le.mpr hτ.1
    simp [g, foldTimeDeriv_apply, foldTime_apply, hlt, hle]
  have hg_full : IntervalIntegrable g volume (a - (b - a) / 2) (b + (b - a) / 2) :=
    (hg₁.trans hg₂).trans hg₃
  have hbase_a : ∀ s ∈ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2),
      f (foldTime a b s) - f a = ∫ τ in a..s, g τ := fun s hs ↦ by
    rcases le_or_gt s a with hsa | has
    · rw [intervalIntegral.integral_symm]
      have hcongr : (∫ τ in s..a, g τ) = ∫ τ in s..a, (-1 : ℝ) * df (2 * a - τ) := by
        rw [intervalIntegral.integral_of_le hsa, intervalIntegral.integral_of_le hsa,
          Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        simp [g, foldTimeDeriv_apply, foldTime_apply, hτ.2]
      rw [hcongr, intervalIntegral.integral_const_mul, neg_one_mul,
        intervalIntegral.integral_comp_sub_left df (2 * a)]
      have h2a_mem : 2 * a - s ∈ Set.Icc a b := ⟨by linarith, by linarith [hs.1]⟩
      have hfs := hftc (2 * a - s) h2a_mem
      have hfold_s : foldTime a b s = 2 * a - s := by
        rcases hsa.lt_or_eq with hlt | rfl
        · simp [foldTime_apply, hlt]
        · simp [foldTime_apply, hab.le]; ring
      rw [hfold_s, hfs, show 2 * a - a = a by ring]
      ring
    · rcases le_or_gt s b with hsb | hbs
      · have hfold_s : foldTime a b s = s := foldTime_eq_self ⟨has.le, hsb⟩
        have hcongr : (∫ τ in a..s, g τ) = ∫ τ in a..s, df τ := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
          rw [Set.uIoc_of_le has.le] at hτ
          simp [g, foldTimeDeriv_apply, foldTime_apply, not_lt.mpr hτ.1.le, hτ.2.trans hsb]
        rw [hfold_s, hcongr]
        exact hftc s ⟨has.le, hsb⟩
      · have hIab : IntervalIntegrable g volume a b := hg₂
        have hIbs : IntervalIntegrable g volume b s :=
          hg₃.mono_set (uIcc_subset_uIcc_of_le b s b (b + (b - a) / 2)
            hbs.le (by linarith) le_rfl hs.2)
        have hsp := (intervalIntegral.integral_add_adjacent_intervals hIab hIbs).symm
        have h1 : (∫ τ in a..b, g τ) = f b - f a := by
          have hcongr : (∫ τ in a..b, g τ) = ∫ τ in a..b, df τ := by
            refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
            rw [Set.uIoc_of_le hab.le] at hτ
            simp [g, foldTimeDeriv_apply, foldTime_apply, not_lt.mpr hτ.1.le, hτ.2]
          rw [hcongr]
          exact (hftc b ⟨hab.le, le_rfl⟩).symm
        have h2 : (∫ τ in b..s, g τ) = f (2 * b - s) - f b := by
          have hcongr : (∫ τ in b..s, g τ) = ∫ τ in b..s, (-1 : ℝ) * df (2 * b - τ) := by
            refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
            rw [Set.uIoc_of_le hbs.le] at hτ
            have hlt : ¬ (τ < a) := not_lt.mpr (hab.le.trans hτ.1.le)
            have hle : ¬ (τ ≤ b) := not_le.mpr hτ.1
            simp [g, foldTimeDeriv_apply, foldTime_apply, hlt, hle]
          rw [hcongr, intervalIntegral.integral_const_mul, neg_one_mul,
            intervalIntegral.integral_comp_sub_left df (2 * b),
            show 2 * b - b = b by ring]
          have h2b_mem : 2 * b - s ∈ Set.Icc a b := ⟨by linarith [hs.2], by linarith⟩
          have hftc_b := hftc b ⟨hab.le, le_rfl⟩
          have hftc_s := hftc (2 * b - s) h2b_mem
          have hsub_ab : (∫ u in (2 * b - s)..b, df u) =
              (∫ u in a..b, df u) - ∫ u in a..(2 * b - s), df u := by
            have hsp_u := intervalIntegral.integral_add_adjacent_intervals
              (hdf.mono_set (uIcc_subset_uIcc_of_le a (2 * b - s) a b
                h2b_mem.1 hab.le le_rfl h2b_mem.2))
              (hdf.mono_set (uIcc_subset_uIcc_of_le (2 * b - s) b a b
                h2b_mem.2 hab.le h2b_mem.1 le_rfl))
            linarith
          rw [hsub_ab]
          linarith
        have hfold_s : foldTime a b s = 2 * b - s := by
          have hlt : ¬ (s < a) := not_lt.mpr (hab.le.trans hbs.le)
          have hle : ¬ (s ≤ b) := not_le.mpr hbs
          simp [foldTime_apply, hlt, hle]
        rw [hfold_s, hsp, h1, h2]
        ring
  refine ⟨hg_full, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have h1 := hbase_a s₁ hs₁
  have h2 := hbase_a s₂ hs₂
  have ha_mem : a ∈ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2) :=
    ⟨by linarith, by linarith⟩
  have hI₁ : IntervalIntegrable g volume a s₁ :=
    hg_full.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ha_mem))
      (Set.mem_uIcc.mpr (Or.inl hs₁)))
  have hI₂ : IntervalIntegrable g volume s₁ s₂ :=
    hg_full.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl hs₁))
      (Set.mem_uIcc.mpr (Or.inl hs₂)))
  have hsp := intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂
  linarith

end FoldTime

/-! ### $L^2$ Convergence of Temporal Mollification -/

section L2Convergence

private def subTimeEquiv {X : Type*} [MeasurableSpace X] (s : ℝ) : X × ℝ ≃ᵐ X × ℝ where
  toFun p := (p.1, p.2 - s)
  invFun p := (p.1, p.2 + s)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub_const s)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add_const s)

private def rectListEval {X : Type*} (L : List (ℝ × Set X × Set ℝ)) (p : X × ℝ) : ℝ :=
  (L.map fun q ↦ q.1 * (q.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 *
    q.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)).sum

private lemma rectListEval_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (L : List (ℝ × Set X × Set ℝ))
    (hL : ∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2 ∧ Bornology.IsBounded t.2.2) :
    MemLp (rectListEval L) 2 (μ.prod volume) := by
  induction L with
  | nil =>
    rw [show rectListEval ([] : List (ℝ × Set X × Set ℝ)) = 0 from rfl]
    exact MemLp.zero
  | cons q rest ih =>
    have hq : MeasurableSet q.2.1 ∧ MeasurableSet q.2.2 ∧ Bornology.IsBounded q.2.2 :=
      hL q List.mem_cons_self
    have hrest : ∀ t ∈ rest,
        MeasurableSet t.2.1 ∧ MeasurableSet t.2.2 ∧ Bornology.IsBounded t.2.2 :=
      fun t ht ↦ hL t (List.mem_cons_of_mem q ht)
    have hq_memLp : MemLp (fun p : X × ℝ ↦ q.1 * (q.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 *
        q.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)) 2 (μ.prod volume) := by
      have hmeas : Measurable (fun p : X × ℝ ↦ q.1 * (q.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          q.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)) :=
        measurable_const.mul
          (((measurable_const.indicator hq.1).comp measurable_fst).mul
            ((measurable_const.indicator hq.2.1).comp measurable_snd))
      rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
      have hsq : (fun p : X × ℝ ↦ (q.1 * (q.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 *
            q.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)) ^ 2) =
          fun p : X × ℝ ↦ (q.1 ^ 2 * q.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1) *
            q.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2 := by
        ext p; by_cases hx : p.1 ∈ q.2.1 <;> by_cases ht : p.2 ∈ q.2.2 <;> simp [hx, ht]
      rw [hsq]
      exact (Integrable.const_mul
        ((integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator hq.1)
          (q.1 ^ 2)).mul_prod
        ((integrableOn_const (hs := hq.2.2.measure_lt_top.ne)).integrable_indicator hq.2.1)
    have heq : rectListEval (q :: rest) =
        (fun p : X × ℝ ↦ q.1 * (q.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          q.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)) + rectListEval rest := rfl
    rw [heq]
    exact hq_memLp.add (ih hrest)

private lemma rectListEval_translate_tendsto {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (L : List (ℝ × Set X × Set ℝ))
    (hL : ∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2 ∧ Bornology.IsBounded t.2.2) :
    Tendsto (fun s : ℝ ↦
        ∫ p : X × ℝ, (rectListEval L (p.1, p.2 - s) - rectListEval L p) ^ 2 ∂(μ.prod volume))
      (𝓝 0) (𝓝 0) := by
  induction L with
  | nil => simp [rectListEval]
  | cons q rest ih =>
    rcases q with ⟨c, A, B⟩
    have hq : MeasurableSet A ∧ MeasurableSet B ∧ Bornology.IsBounded B :=
      hL (c, A, B) List.mem_cons_self
    have hrest : ∀ t ∈ rest,
        MeasurableSet t.2.1 ∧ MeasurableSet t.2.2 ∧ Bornology.IsBounded t.2.2 :=
      fun t ht ↦ hL t (List.mem_cons_of_mem _ ht)
    have hB_memLp : MemLp (fun t ↦ B.indicator (fun _ ↦ (1 : ℝ)) t) 2 volume :=
      (Lp.memLp (indicatorConstLp 2 hq.2.1 hq.2.2.measure_lt_top.ne (1 : ℝ))).ae_eq
        indicatorConstLp_coeFn
    have hB_lim : Tendsto (fun s : ℝ ↦
        ∫ t : ℝ, (B.indicator (fun _ ↦ (1 : ℝ)) (t - s) -
          B.indicator (fun _ ↦ (1 : ℝ)) t) ^ 2) (𝓝 0) (𝓝 0) := by
      have hneg : Tendsto (fun s : ℝ ↦ -s) (𝓝 0) (𝓝 0) := by
        simpa using continuous_neg.tendsto (0 : ℝ)
      have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (hB_memLp.tendsto_eLpNorm_comp_add_sub one_le_two (by norm_num))).comp hneg
      have h2 := ((continuous_pow 2).tendsto (0 : ℝ)).comp h1
      simp only [Function.comp_def, zero_pow two_ne_zero] at h2
      refine h2.congr fun s ↦ ?_
      have hdiff : MemLp (fun t : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ)) (t + -s) -
          B.indicator (fun _ ↦ (1 : ℝ)) t) 2 volume :=
        (hB_memLp.comp_measurePreserving (measurePreserving_add_right volume (-s))).sub hB_memLp
      rw [← Lp.norm_toLp (f := fun t : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ)) (t + -s) -
          B.indicator (fun _ ↦ (1 : ℝ)) t) hdiff,
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdiff.coeFn_toLp] with t ht
      rw [ht, RCLike.inner_apply, conj_trivial, ← sq, ← sub_eq_add_neg t s]
    let f_q : X × ℝ → ℝ := fun p ↦
      c * (A.indicator (fun _ ↦ (1 : ℝ)) p.1 * B.indicator (fun _ ↦ (1 : ℝ)) p.2)
    have hfq_lim : Tendsto (fun s : ℝ ↦
        ∫ p : X × ℝ, (f_q (p.1, p.2 - s) - f_q p) ^ 2 ∂(μ.prod volume)) (𝓝 0) (𝓝 0) := by
      have hmul_lim := hB_lim.const_mul (∫ x : X, c ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ)
      rw [mul_zero] at hmul_lim
      refine hmul_lim.congr fun s ↦ ?_
      rw [← MeasureTheory.integral_prod_mul (μ := μ) (ν := volume)]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [f_q]
      by_cases hx : p.1 ∈ A <;> simp [hx]; ring
    have hfq_memLp : MemLp f_q 2 (μ.prod volume) := by
      have h1 : MemLp (rectListEval [(c, A, B)]) 2 (μ.prod volume) :=
        rectListEval_memLp (μ := μ) [(c, A, B)] fun t ht ↦ by
          simp only [List.mem_singleton] at ht; rw [ht]; exact hq
      refine h1.ae_eq (Eventually.of_forall fun p ↦ ?_)
      simp [rectListEval, f_q]
    have hrest_memLp : MemLp (rectListEval rest) 2 (μ.prod volume) :=
      rectListEval_memLp (μ := μ) rest hrest
    have hsum_lim := (hfq_lim.const_mul 2).add ((ih hrest).const_mul 2)
    rw [mul_zero, add_zero] at hsum_lim
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun s ↦ ?_) hsum_lim
    have hmp : MeasurePreserving (fun p : X × ℝ ↦ (p.1, p.2 - s)) (μ.prod volume) (μ.prod volume) :=
      (MeasurePreserving.id μ).prod (measurePreserving_sub_right volume s)
    have hfq_d := (hfq_memLp.comp_measurePreserving hmp).sub hfq_memLp
    have hrest_d := (hrest_memLp.comp_measurePreserving hmp).sub hrest_memLp
    have htot_d := hfq_d.add hrest_d
    have hfq_sq : Integrable (fun p : X × ℝ ↦ (f_q (p.1, p.2 - s) - f_q p) ^ 2)
        (μ.prod volume) :=
      (memLp_two_iff_integrable_sq hfq_d.aestronglyMeasurable).mp hfq_d
    have hrest_sq : Integrable (fun p : X × ℝ ↦
        (rectListEval rest (p.1, p.2 - s) - rectListEval rest p) ^ 2) (μ.prod volume) :=
      (memLp_two_iff_integrable_sq hrest_d.aestronglyMeasurable).mp hrest_d
    have htot_sq : Integrable (fun p : X × ℝ ↦
        ((f_q (p.1, p.2 - s) - f_q p) +
          (rectListEval rest (p.1, p.2 - s) - rectListEval rest p)) ^ 2) (μ.prod volume) :=
      (memLp_two_iff_integrable_sq htot_d.aestronglyMeasurable).mp htot_d
    have htot_eq : (fun p : X × ℝ ↦ (rectListEval ((c, A, B) :: rest) (p.1, p.2 - s) -
          rectListEval ((c, A, B) :: rest) p) ^ 2) =
        fun p : X × ℝ ↦ ((f_q (p.1, p.2 - s) - f_q p) +
          (rectListEval rest (p.1, p.2 - s) - rectListEval rest p)) ^ 2 := by
      ext p; simp [rectListEval, f_q]; ring
    rw [htot_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hfq_sq.const_mul 2) (hrest_sq.const_mul 2)]
    refine integral_mono htot_sq ((hfq_sq.const_mul 2).add (hrest_sq.const_mul 2)) fun p ↦ ?_
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((f_q (p.1, p.2 - s) - f_q p) -
      (rectListEval rest (p.1, p.2 - s) - rectListEval rest p))]

private lemma cauchy_integral_sq_le {a b : ℝ} (hab : a ≤ b) {w f : ℝ → ℝ}
    (hw_nn : ∀ s, 0 ≤ w s) (hw_int : (∫ s in a..b, w s) = 1)
    (hwf_ii : IntervalIntegrable (fun s ↦ w s * f s) volume a b)
    (hwf2_ii : IntervalIntegrable (fun s ↦ w s * f s ^ 2) volume a b)
    (hw_ii : IntervalIntegrable w volume a b) :
    (∫ s in a..b, w s * f s) ^ 2 ≤ ∫ s in a..b, w s * f s ^ 2 := by
  let m : ℝ := ∫ s in a..b, w s * f s
  have hid : (fun s ↦ w s * (f s - m) ^ 2) =
      fun s ↦ w s * f s ^ 2 - 2 * m * (w s * f s) + m ^ 2 * w s := funext fun s ↦ by ring
  have h1 : 0 ≤ ∫ s in a..b, w s * (f s - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun s _ ↦ mul_nonneg (hw_nn s) (sq_nonneg (f s - m))
  have hii1 : IntervalIntegrable (fun s ↦ w s * f s ^ 2 - 2 * m * (w s * f s)) volume a b :=
    hwf2_ii.sub (hwf_ii.const_mul _)
  rw [hid, intervalIntegral.integral_add hii1 (hw_ii.const_mul _),
    intervalIntegral.integral_sub hwf2_ii (hwf_ii.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hw_int, mul_one] at h1
  dsimp only [m] at h1 ⊢
  linarith

private lemma timeConv_diff_sq_integrable_and_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_nn : ∀ t, 0 ≤ K t)
    (hK_supp : ∀ t, 1 ≤ |t| → K t = 0) (hK_int : (∫ t in (-1 : ℝ)..1, K t) = 1)
    {F : X × ℝ → ℝ} (hF_meas : Measurable F)
    (hF_int : IntegrableOn (fun p : X × ℝ ↦ F p ^ 2)
      (Set.univ ×ˢ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2)) (μ.prod volume))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < (b - a) / 2) :
    let a' := a - (b - a) / 2
    let b' := b + (b - a) / 2
    let G : X × ℝ → ℝ := fun p ↦ if p.2 ∈ Set.Icc a' b' then F p else 0
    let u : X × ℝ → ℝ := fun p ↦ ∫ τ in a'..b', scaledMollifier K ε (p.2 - τ) * F (p.1, τ)
    Integrable (fun p : ℝ × X ↦ (u (p.2, p.1) - F (p.2, p.1)) ^ 2)
      ((volume.restrict (Set.Ioc a b)).prod μ) ∧
      (∫ t in a..b, ∫ x, (u (x, t) - F (x, t)) ^ 2 ∂μ) ≤
        ∫ s in (-ε)..ε, scaledMollifier K ε s *
          ∫ p : X × ℝ, (G (p.1, p.2 - s) - G p) ^ 2 ∂(μ.prod volume) := by
  intro a' b' G u
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  have hG_meas : Measurable G := hF_meas.ite (measurable_snd measurableSet_Icc) measurable_const
  have hG_sq_int : Integrable (fun p : X × ℝ ↦ G p ^ 2) (μ.prod volume) := by
    have heq : (fun p : X × ℝ ↦ G p ^ 2) =
        (Set.univ ×ˢ Set.Icc a' b').indicator (fun q ↦ F q ^ 2) := by
      ext p; by_cases hp : p.2 ∈ Set.Icc a' b' <;>
        simp only [G, Set.indicator_apply, Set.mem_prod, Set.mem_univ, true_and, hp, ↓reduceIte,
          zero_pow two_ne_zero]
    rw [heq, integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)]
    exact hF_int
  have hx_ae_int : ∀ᵐ x ∂μ, Integrable (fun τ : ℝ ↦ G (x, τ) ^ 2) volume ∧
      IntegrableOn (fun τ : ℝ ↦ F (x, τ)) (Set.Icc a' b') volume := by
    filter_upwards [hG_sq_int.prod_right_ae] with x hx
    refine ⟨hx, ?_⟩
    have hx_sub : IntegrableOn (fun τ : ℝ ↦ F (x, τ) ^ 2) (Set.Icc a' b') volume := by
      have heq : (Set.Icc a' b').indicator (fun τ ↦ F (x, τ) ^ 2) = fun τ ↦ G (x, τ) ^ 2 := by
        ext τ; by_cases h : τ ∈ Set.Icc a' b' <;>
          simp only [G, Set.indicator_apply, h, ↓reduceIte, zero_pow two_ne_zero]
      exact (integrable_indicator_iff measurableSet_Icc).mp (heq ▸ hx)
    have hF_meas_x : AEStronglyMeasurable (fun τ : ℝ ↦ F (x, τ))
        (volume.restrict (Set.Icc a' b')) :=
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have : IsFiniteMeasure (volume.restrict (Set.Icc a' b')) := ⟨by simp⟩
    exact ((memLp_two_iff_integrable_sq hF_meas_x).mpr hx_sub).integrable one_le_two
  obtain ⟨M_K, _, hMK_bd⟩ : ∃ M_K ≥ 0, ∀ r ∈ Set.Icc (-1 : ℝ) 1, K r ≤ M_K := by
    obtain ⟨r₀, _, hr₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, by norm_num, by norm_num⟩ hK_cont.continuousOn
    exact ⟨max 0 (K r₀), le_max_left _ _, fun r hr ↦ (hr₀ hr).trans (le_max_right _ _)⟩
  have hK_le : ∀ r : ℝ, K r ≤ M_K := fun r ↦ by
    by_cases hr : r ∈ Set.Icc (-1 : ℝ) 1
    · exact hMK_bd r hr
    · have habs : 1 ≤ |r| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
        rcases hr with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      rw [hK_supp r habs]
      linarith
  have hu_meas : Measurable u := by
    have heq : u = fun p : X × ℝ ↦ ∫ τ in Set.Ioc a' b',
        scaledMollifier K ε (p.2 - τ) * F (p.1, τ) :=
      funext fun _ ↦ intervalIntegral.integral_of_le ha'b'
    rw [heq]
    have hsm : StronglyMeasurable (fun q : (X × ℝ) × ℝ ↦
        scaledMollifier K ε (q.1.2 - q.2) * F (q.1.1, q.2)) :=
      (((continuous_scaledMollifier hK_cont ε).measurable.comp
        ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
        (hF_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
        |>.stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  have hpt_bound : ∀ᵐ x ∂μ, ∀ t ∈ Set.Icc a b,
      (u (x, t) - F (x, t)) ^ 2 ≤ ∫ s in (-ε)..ε,
        scaledMollifier K ε s * (G (x, t - s) - G (x, t)) ^ 2 := by
    filter_upwards [hx_ae_int] with x ⟨hx_G2, hx_F1⟩ t ht
    have hK_c : Continuous (scaledMollifier K ε) := continuous_scaledMollifier hK_cont ε
    have hG_ab_int : Integrable (fun τ : ℝ ↦ G (x, τ)) (volume.restrict (Set.Icc a' b')) := by
      refine hx_F1.congr_fun (fun τ hτ ↦ ?_) measurableSet_Icc
      simp only [G, hτ, ↓reduceIte]
    have hconv_eq : u (x, t) = ∫ s in (-ε)..ε, scaledMollifier K ε s * G (x, t - s) := by
      have h1 : u (x, t) = ∫ τ in a'..b', scaledMollifier K ε (t - τ) * G (x, τ) := by
        dsimp only [u]
        rw [intervalIntegral.integral_of_le ha'b', intervalIntegral.integral_of_le ha'b']
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        have hτ_icc : τ ∈ Set.Icc a' b' := ⟨hτ.1.le, hτ.2⟩
        simp only [G, hτ_icc, ↓reduceIte]
      have hsub_rw : (fun τ ↦ scaledMollifier K ε (t - τ) * G (x, τ)) =
          fun τ ↦ scaledMollifier K ε (t - τ) * G (x, t - (t - τ)) :=
        funext fun τ ↦ by rw [sub_sub_cancel]
      rw [h1, hsub_rw, intervalIntegral.integral_comp_sub_left
        (fun s ↦ scaledMollifier K ε s * G (x, t - s)) t]
      have hle_left : t - b' ≤ -ε := by dsimp only [b']; linarith [ht.2, hε_lt]
      have hle_right : ε ≤ t - a' := by dsimp only [a']; linarith [ht.1, hε_lt]
      have hsupp_zero : ∀ s, ε ≤ |s| →
          scaledMollifier K ε s * G (x, t - s) = 0 := fun s hs ↦ by
        rw [scaledMollifier_eq_zero_of_le_abs hK_supp hε_pos hs, zero_mul]
      have hG_ii : IntervalIntegrable (fun s ↦ scaledMollifier K ε s * G (x, t - s))
          volume (t - b') (t - a') := by
        have hsub : IntervalIntegrable (fun s ↦ G (x, t - s)) volume (t - b') (t - a') := by
          have ha'b'_ii : IntervalIntegrable (fun τ ↦ G (x, τ)) volume a' b' :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mpr
              (hG_ab_int.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
          simpa using (ha'b'_ii.comp_sub_left t).symm
        exact hsub.continuousOn_mul hK_c.continuousOn
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hG_ii.mono_set (uIcc_subset_uIcc_of_le (t - b') (-ε) (t - b') (t - a')
          hle_left (by linarith) le_rfl (by linarith)))
        (hG_ii.mono_set (uIcc_subset_uIcc_of_le (-ε) ε (t - b') (t - a')
          (by linarith) (by linarith) hle_left (by linarith)))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hG_ii.mono_set (uIcc_subset_uIcc_of_le (t - b') ε (t - b') (t - a')
          (by linarith) (by linarith) le_rfl hle_right))
        (hG_ii.mono_set (uIcc_subset_uIcc_of_le ε (t - a') (t - b') (t - a')
          hle_right (by linarith) (by linarith) le_rfl))
      have hz1 : (∫ s in (t - b')..(-ε), scaledMollifier K ε s * G (x, t - s)) = 0 := by
        have hz : (∫ s in (t - b')..(-ε), scaledMollifier K ε s * G (x, t - s)) =
            ∫ _ in (t - b')..(-ε), (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ hsupp_zero s ?_
          rw [Set.uIcc_of_le hle_left] at hs
          rw [abs_of_nonpos (hs.2.trans (neg_nonpos.mpr hε_pos.le))]; linarith [hs.2]
        rw [hz, intervalIntegral.integral_zero]
      have hz2 : (∫ s in ε..(t - a'), scaledMollifier K ε s * G (x, t - s)) = 0 := by
        have hz : (∫ s in ε..(t - a'), scaledMollifier K ε s * G (x, t - s)) =
            ∫ _ in ε..(t - a'), (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ hsupp_zero s ?_
          rw [Set.uIcc_of_le hle_right] at hs
          rw [abs_of_nonneg (hε_pos.le.trans hs.1)]; exact hs.1
        rw [hz, intervalIntegral.integral_zero]
      rw [hz1, zero_add] at hsp1
      rw [← hsp2, hsp1, hz2, add_zero]
    have ht_Icc : t ∈ Set.Icc a' b' :=
      ⟨by dsimp only [a']; linarith [ht.1], by dsimp only [b']; linarith [ht.2]⟩
    have hGt_eq : G (x, t) = F (x, t) := by simp only [G, ht_Icc, ↓reduceIte]
    have hint1 : (∫ s in (-ε)..ε, scaledMollifier K ε s) = 1 :=
      intervalIntegral_scaledMollifier_eq_one hK_int hε_pos
    have hG_s_ii : IntervalIntegrable (fun s ↦ G (x, t - s)) volume (-ε) ε := by
      have hsub : Set.Ioc (t - ε) (t + ε) ⊆ Set.Icc a' b' :=
        Set.Ioc_subset_Icc_self.trans fun τ hτ ↦
          ⟨by dsimp only [a']; linarith [ht.1, hτ.1],
           by dsimp only [b']; linarith [ht.2, hτ.2]⟩
      have hsub_ii : IntervalIntegrable (fun τ ↦ G (x, τ)) volume (t - ε) (t + ε) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hε_pos])).mpr
          (hG_ab_int.mono_measure (Measure.restrict_mono hsub le_rfl))
      simpa [show t - (t + ε) = -ε by ring, show t - (t - ε) = ε by ring] using
        (hsub_ii.comp_sub_left t).symm
    have hG_s2_ii : IntervalIntegrable (fun s ↦ (G (x, t - s) - G (x, t)) ^ 2) volume (-ε) ε := by
      have hG2_s : IntervalIntegrable (fun s ↦ G (x, t - s) ^ 2) volume (-ε) ε := by
        have hsub2 := hx_G2.intervalIntegrable (a := t - ε) (b := t + ε)
        simpa [show t - (t + ε) = -ε by ring, show t - (t - ε) = ε by ring] using
          (hsub2.comp_sub_left t).symm
      have h1 : IntervalIntegrable (fun s ↦ 2 * G (x, t - s) ^ 2 + 2 * G (x, t) ^ 2)
          volume (-ε) ε := (hG2_s.const_mul 2).add intervalIntegrable_const
      refine h1.mono_fun' (Measurable.aestronglyMeasurable ?_) (Eventually.of_forall fun s ↦ ?_)
      · exact ((hG_meas.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
          measurable_const).pow_const 2
      · dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (G (x, t - s) + G (x, t))]
    have hdiff_eq : u (x, t) - F (x, t) = ∫ s in (-ε)..ε,
        scaledMollifier K ε s * (G (x, t - s) - G (x, t)) := by
      rw [hconv_eq, ← hGt_eq]
      have hsub_ii : IntervalIntegrable (fun s ↦ scaledMollifier K ε s * G (x, t - s))
          volume (-ε) ε := hG_s_ii.continuousOn_mul hK_c.continuousOn
      have hsub2_ii : IntervalIntegrable (fun s ↦ scaledMollifier K ε s * G (x, t))
          volume (-ε) ε := (hK_c.intervalIntegrable _ _).mul_const _
      have heq_f : (fun s ↦ scaledMollifier K ε s * (G (x, t - s) - G (x, t))) =
          fun s ↦ scaledMollifier K ε s * G (x, t - s) - scaledMollifier K ε s * G (x, t) :=
        funext fun s ↦ by ring
      rw [heq_f, intervalIntegral.integral_sub hsub_ii hsub2_ii,
        intervalIntegral.integral_mul_const, hint1, one_mul]
    rw [hdiff_eq]
    have hcs_ii1 : IntervalIntegrable (fun s ↦ scaledMollifier K ε s * (G (x, t - s) - G (x, t)))
        volume (-ε) ε := (hG_s_ii.sub intervalIntegrable_const).continuousOn_mul hK_c.continuousOn
    have hcs_ii2 : IntervalIntegrable (fun s ↦ scaledMollifier K ε s *
        (G (x, t - s) - G (x, t)) ^ 2) volume (-ε) ε :=
      hG_s2_ii.continuousOn_mul hK_c.continuousOn
    exact cauchy_integral_sq_le (by linarith)
      (scaledMollifier_nonneg hK_nn hε_pos) hint1 hcs_ii1 hcs_ii2 (hK_c.intervalIntegrable _ _)
  let μ_I := volume.restrict (Set.Ioc a b)
  let μ_s := volume.restrict (Set.Ioc (-ε) ε)
  have hμI_fin : IsFiniteMeasure μ_I := ⟨by simp [μ_I]⟩
  have hμs_fin : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
  let H_fn : (ℝ × X) × ℝ → ℝ := fun q ↦
    scaledMollifier K ε q.2 * (G (q.1.2, q.1.1 - q.2) - G (q.1.2, q.1.1)) ^ 2
  have hH_meas : Measurable H_fn :=
    ((continuous_scaledMollifier hK_cont ε).measurable.comp measurable_snd).mul
      (((hG_meas.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).sub measurable_snd))).sub
        (hG_meas.comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_fst)))).pow_const 2)
  have hH_prod : Integrable H_fn ((μ_I.prod μ).prod μ_s) := by
    let M_s : ℝ := ε⁻¹ * M_K
    have hM_s : ∀ s : ℝ, scaledMollifier K ε s ≤ M_s := fun s ↦
      mul_le_mul_of_nonneg_left (hK_le (s / ε)) (inv_nonneg.mpr hε_pos.le)
    have hG2_sub : Integrable (fun q : (ℝ × X) × ℝ ↦ G (q.1.2, q.1.1 - q.2) ^ 2)
        ((μ_I.prod μ).prod μ_s) := by
      have hG2_swap : Integrable (fun q : ℝ × (X × ℝ) ↦ G (q.2.1, q.2.2 - q.1) ^ 2)
          (μ_s.prod (μ.prod volume)) := by
        have hdom_x : ∀ s : ℝ, ∫ p : X × ℝ, G (p.1, p.2 - s) ^ 2 ∂(μ.prod volume) =
            ∫ p : X × ℝ, G p ^ 2 ∂(μ.prod volume) := fun s ↦ by
          have hmp : MeasurePreserving (subTimeEquiv (X := X) s)
              (μ.prod volume) (μ.prod volume) :=
            (MeasurePreserving.id μ).prod (measurePreserving_sub_right volume s)
          exact hmp.integral_comp' (g := fun p ↦ G p ^ 2)
        have hmeas_sw : Measurable (fun q : ℝ × (X × ℝ) ↦ G (q.2.1, q.2.2 - q.1) ^ 2) :=
          (hG_meas.comp ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_snd).sub measurable_fst))).pow_const 2
        rw [integrable_prod_iff hmeas_sw.aestronglyMeasurable]
        refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
        · have hmp : MeasurePreserving (subTimeEquiv (X := X) s)
              (μ.prod volume) (μ.prod volume) :=
            (MeasurePreserving.id μ).prod (measurePreserving_sub_right volume s)
          exact (hmp.integrable_comp_emb (subTimeEquiv (X := X) s).measurableEmbedding).mpr
            hG_sq_int
        · refine (integrable_const (∫ p : X × ℝ, G p ^ 2 ∂(μ.prod volume))).congr
            (Eventually.of_forall fun s ↦ ?_)
          simp_rw [Real.norm_of_nonneg (sq_nonneg _), hdom_x s]
      have hmap : Measure.map (fun q : (ℝ × X) × ℝ ↦ (q.2, (q.1.2, q.1.1)))
          ((μ_I.prod μ).prod μ_s) ≤ μ_s.prod (μ.prod volume) := by
        have hmp1 : Measure.map (fun q : (ℝ × X) × ℝ ↦ (q.2, (q.1.2, q.1.1)))
            (((volume : Measure ℝ).prod μ).prod μ_s) = μ_s.prod (μ.prod volume) := by
          have hsw1 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ).prod μ) (ν := μ_s)
          have hsw2 := (MeasurePreserving.id μ_s).prod
            (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := μ))
          exact (hsw2.comp hsw1).map_eq
        exact (Measure.map_mono (Measure.prod_mono
          (Measure.prod_mono Measure.restrict_le_self le_rfl) le_rfl)
          (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_fst)))).trans hmp1.le
      exact (hG2_swap.mono_measure hmap).comp_measurable (measurable_snd.prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)))
    have hG2_id : Integrable (fun q : (ℝ × X) × ℝ ↦ G (q.1.2, q.1.1) ^ 2)
        ((μ_I.prod μ).prod μ_s) := by
      have hG_sw : Integrable (fun p : ℝ × X ↦ G (p.2, p.1) ^ 2) (μ_I.prod μ) :=
        hG_sq_int.swap.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
      exact (hG_sw.mul_prod (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun _ ↦ by ring)
    refine ((hG2_sub.const_mul (2 * M_s)).add (hG2_id.const_mul (2 * M_s))).mono'
      hH_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    have hw_nn := scaledMollifier_nonneg hK_nn hε_pos q.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn (sq_nonneg _))]
    have hsq2 : (G (q.1.2, q.1.1 - q.2) - G (q.1.2, q.1.1)) ^ 2 ≤
        2 * G (q.1.2, q.1.1 - q.2) ^ 2 + 2 * G (q.1.2, q.1.1) ^ 2 := by
      nlinarith [sq_nonneg (G (q.1.2, q.1.1 - q.2) + G (q.1.2, q.1.1))]
    calc scaledMollifier K ε q.2 * (G (q.1.2, q.1.1 - q.2) - G (q.1.2, q.1.1)) ^ 2
        ≤ M_s * (2 * G (q.1.2, q.1.1 - q.2) ^ 2 + 2 * G (q.1.2, q.1.1) ^ 2) :=
          mul_le_mul (hM_s q.2) hsq2 (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hε_pos.le)
            (by linarith [hK_le 0]))
      _ = 2 * M_s * G (q.1.2, q.1.1 - q.2) ^ 2 + 2 * M_s * G (q.1.2, q.1.1) ^ 2 := by ring
  have hRHS_eq : (fun p : ℝ × X ↦ ∫ s, H_fn (p, s) ∂μ_s) =
      fun p : ℝ × X ↦ ∫ s in (-ε)..ε, scaledMollifier K ε s *
        (G (p.2, p.1 - s) - G (p.2, p.1)) ^ 2 :=
    funext fun _ ↦ (intervalIntegral.integral_of_le (by linarith)).symm
  have hae_le : ∀ᵐ p : ℝ × X ∂(μ_I.prod μ),
      (u (p.2, p.1) - F (p.2, p.1)) ^ 2 ≤ ∫ s, H_fn (p, s) ∂μ_s := by
    have hmeasL : Measurable (fun q : X × ℝ ↦ (u q - F q) ^ 2) :=
      (hu_meas.sub hF_meas).pow_const 2
    have hmeasR : Measurable (fun q : X × ℝ ↦ ∫ s, H_fn (q.swap, s) ∂μ_s) :=
      (hH_meas.stronglyMeasurable.integral_prod_right'.measurable).comp measurable_swap
    have hset : MeasurableSet {q : X × ℝ | (u q - F q) ^ 2 ≤ ∫ s, H_fn (q.swap, s) ∂μ_s} :=
      measurableSet_le hmeasL hmeasR
    have hae_sw : ∀ᵐ q : X × ℝ ∂(μ.prod μ_I),
        (u q - F q) ^ 2 ≤ ∫ s, H_fn (q.swap, s) ∂μ_s := by
      rw [Measure.ae_prod_iff_ae_ae hset]
      filter_upwards [hpt_bound] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hpt := hx t (Set.Ioc_subset_Icc_self ht)
      rwa [show (∫ s, H_fn ((x, t).swap, s) ∂μ_s) = ∫ s in (-ε)..ε, scaledMollifier K ε s *
        (G (x, t - s) - G (x, t)) ^ 2 from congrFun hRHS_eq (t, x)]
    exact (Measure.measurePreserving_swap (μ := μ_I) (ν := μ)).quasiMeasurePreserving.ae hae_sw
  have hL2_prod : Integrable (fun p : ℝ × X ↦ (u (p.2, p.1) - F (p.2, p.1)) ^ 2)
      (μ_I.prod μ) := by
    have hmeas : Measurable (fun p : ℝ × X ↦ (u (p.2, p.1) - F (p.2, p.1)) ^ 2) :=
      ((hu_meas.comp measurable_swap).sub (hF_meas.comp measurable_swap)).pow_const 2
    refine hH_prod.integral_prod_left.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hae_le] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp
  refine ⟨hL2_prod, ?_⟩
  calc ∫ t in a..b, ∫ x, (u (x, t) - F (x, t)) ^ 2 ∂μ
      = ∫ p : ℝ × X, (u (p.2, p.1) - F (p.2, p.1)) ^ 2 ∂(μ_I.prod μ) := by
        rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.integral_prod _ hL2_prod]
    _ ≤ ∫ p : ℝ × X, (∫ s, H_fn (p, s) ∂μ_s) ∂(μ_I.prod μ) :=
        integral_mono_ae hL2_prod hH_prod.integral_prod_left hae_le
    _ = ∫ s, (∫ p : ℝ × X, H_fn (p, s) ∂(μ_I.prod μ)) ∂μ_s := by
        rw [← MeasureTheory.integral_prod H_fn hH_prod,
          MeasureTheory.integral_prod_symm H_fn hH_prod]
    _ ≤ ∫ s in (-ε)..ε, scaledMollifier K ε s *
          ∫ p : X × ℝ, (G (p.1, p.2 - s) - G p) ^ 2 ∂(μ.prod volume) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hRHS_int : Integrable (fun s : ℝ ↦ scaledMollifier K ε s *
            ∫ p : X × ℝ, (G (p.1, p.2 - s) - G p) ^ 2 ∂(μ.prod volume)) μ_s := by
          have hnorm_G : ∀ s : ℝ, ∫ p : X × ℝ, (G (p.1, p.2 - s) - G p) ^ 2 ∂(μ.prod volume) ≤
              4 * ∫ p : X × ℝ, G p ^ 2 ∂(μ.prod volume) := by
            intro s
            have hmp : MeasurePreserving (subTimeEquiv (X := X) s)
                (μ.prod volume) (μ.prod volume) :=
              (MeasurePreserving.id μ).prod (measurePreserving_sub_right volume s)
            have hmem1 : MemLp (fun p : X × ℝ ↦ G (p.1, p.2 - s)) 2 (μ.prod volume) :=
              ((memLp_two_iff_integrable_sq hG_meas.aestronglyMeasurable).mpr hG_sq_int)
                |>.comp_measurePreserving hmp
            have hmem2 : MemLp G 2 (μ.prod volume) :=
              (memLp_two_iff_integrable_sq hG_meas.aestronglyMeasurable).mpr hG_sq_int
            have hdiff := hmem1.sub hmem2
            have h1_sq : Integrable (fun p : X × ℝ ↦ G (p.1, p.2 - s) ^ 2) (μ.prod volume) :=
              (memLp_two_iff_integrable_sq hmem1.aestronglyMeasurable).mp hmem1
            have hdiff_sq : Integrable (fun p : X × ℝ ↦ (G (p.1, p.2 - s) - G p) ^ 2)
                (μ.prod volume) :=
              (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).mp hdiff
            calc ∫ p : X × ℝ, (G (p.1, p.2 - s) - G p) ^ 2 ∂(μ.prod volume)
                ≤ ∫ p : X × ℝ, 2 * G (p.1, p.2 - s) ^ 2 + 2 * G p ^ 2 ∂(μ.prod volume) := by
                  refine integral_mono hdiff_sq ((h1_sq.const_mul 2).add (hG_sq_int.const_mul 2))
                    fun p ↦ ?_
                  nlinarith [sq_nonneg (G (p.1, p.2 - s) + G p)]
              _ = 2 * ∫ p : X × ℝ, G (p.1, p.2 - s) ^ 2 ∂(μ.prod volume) +
                  2 * ∫ p : X × ℝ, G p ^ 2 ∂(μ.prod volume) := by
                  rw [integral_add (h1_sq.const_mul 2) (hG_sq_int.const_mul 2),
                    integral_const_mul, integral_const_mul]
              _ = 4 * ∫ p : X × ℝ, G p ^ 2 ∂(μ.prod volume) := by
                  have hcomp := hmp.integral_comp' (g := fun p ↦ G p ^ 2)
                  change (∫ p : X × ℝ, G (p.1, p.2 - s) ^ 2 ∂(μ.prod volume)) =
                    ∫ y : X × ℝ, G y ^ 2 ∂(μ.prod volume) at hcomp
                  rw [hcomp]; ring
          let C₀ := 4 * ∫ p : X × ℝ, G p ^ 2 ∂(μ.prod volume)
          have hmeas_int : Measurable (fun s : ℝ ↦ scaledMollifier K ε s *
              ∫ p : X × ℝ, (G (p.1, p.2 - s) - G p) ^ 2 ∂(μ.prod volume)) := by
            refine (continuous_scaledMollifier hK_cont ε).measurable.mul ?_
            have hm2 : StronglyMeasurable (fun q : ℝ × (X × ℝ) ↦
                (G (q.2.1, q.2.2 - q.1) - G q.2) ^ 2) :=
              (((hG_meas.comp ((measurable_fst.comp measurable_snd).prodMk
                  ((measurable_snd.comp measurable_snd).sub measurable_fst))).sub
                (hG_meas.comp measurable_snd)).pow_const 2).stronglyMeasurable
            exact hm2.integral_prod_right'.measurable
          refine (integrable_const ((ε⁻¹ * M_K) * C₀)).mono' hmeas_int.aestronglyMeasurable
            (Eventually.of_forall fun s ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (scaledMollifier_nonneg hK_nn hε_pos s)
            (integral_nonneg fun _ ↦ sq_nonneg _)), scaledMollifier_apply]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hK_le (s / ε)) (inv_nonneg.mpr hε_pos.le))
            (hnorm_G s) (integral_nonneg fun _ ↦ sq_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hε_pos.le) (by linarith [hK_le 0]))
        refine integral_mono hH_prod.integral_prod_right hRHS_int fun s ↦ ?_
        dsimp only [H_fn]
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (scaledMollifier_nonneg hK_nn hε_pos s)
        have hsw : (∫ p : X × ℝ, (G (p.1, p.2 - s) - G p) ^ 2 ∂(μ.prod volume)) =
            ∫ p : ℝ × X, (G (p.2, p.1 - s) - G (p.2, p.1)) ^ 2 ∂(volume.prod μ) :=
          (MeasureTheory.integral_prod_swap (fun p : X × ℝ ↦
            (G (p.1, p.2 - s) - G p) ^ 2)).symm
        rw [hsw]
        have hmp := (MeasurePreserving.id μ).prod (measurePreserving_sub_right volume s)
        have hG_memLp : MemLp G 2 (μ.prod volume) :=
          (memLp_two_iff_integrable_sq hG_meas.aestronglyMeasurable).mpr hG_sq_int
        have hdiff_memLp := (hG_memLp.comp_measurePreserving hmp).sub hG_memLp
        have hdiff_sq : Integrable (fun p : ℝ × X ↦ (G (p.2, p.1 - s) - G (p.2, p.1)) ^ 2)
            (volume.prod μ) :=
          ((memLp_two_iff_integrable_sq hdiff_memLp.aestronglyMeasurable).mp hdiff_memLp).swap
        exact integral_mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
          (Eventually.of_forall fun _ ↦ sq_nonneg _) hdiff_sq

private lemma tendsto_timeConv_Φ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) {F : X × ℝ → ℝ} (hF_meas : Measurable F)
    (hF_int : IntegrableOn (fun p : X × ℝ ↦ F p ^ 2)
      (Set.univ ×ˢ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2)) (μ.prod volume)) :
    let G : X × ℝ → ℝ := fun p ↦
      if p.2 ∈ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2) then F p else 0
    Tendsto (fun s : ℝ ↦ ∫ p : X × ℝ, (G (p.1, p.2 - s) - G p) ^ 2 ∂(μ.prod volume))
      (𝓝 0) (𝓝 0) := by
  intro G
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  have hG_meas : Measurable G := hF_meas.ite (measurable_snd measurableSet_Icc) measurable_const
  have hG_sq_int : Integrable (fun p : X × ℝ ↦ G p ^ 2) (μ.prod volume) := by
    have heq : (fun p : X × ℝ ↦ G p ^ 2) =
        (Set.univ ×ˢ Set.Icc a' b').indicator (fun q ↦ F q ^ 2) := by
      ext p
      by_cases hp : p.2 ∈ Set.Icc a' b' <;>
        simp only [G, a', b', Set.indicator_apply, Set.mem_prod, Set.mem_univ, true_and,
          hp, ↓reduceIte, zero_pow two_ne_zero]
    rw [heq, integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)]
    exact hF_int
  have hG_memLp : MemLp G 2 (μ.prod volume) :=
    (memLp_two_iff_integrable_sq hG_meas.aestronglyMeasurable).mpr hG_sq_int
  let μ_sub : Measure (X × ℝ) := μ.prod (volume.restrict (Set.Icc a' b'))
  have hμsub_fin : IsFiniteMeasure μ_sub := inferInstance
  have hG_sub_memLp : MemLp G 2 μ_sub :=
    hG_memLp.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hS_gen : (Prod.instMeasurableSpace : MeasurableSpace (X × ℝ)) =
      MeasurableSpace.generateFrom
        (Set.image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} {B : Set ℝ | MeasurableSet B}) :=
    generateFrom_prod.symm
  have hS_pi : IsPiSystem
      (Set.image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} {B : Set ℝ | MeasurableSet B}) :=
    isPiSystem_prod
  have hS_cover : IsCountablySpanning
      (Set.image2 (· ×ˢ ·) {A : Set X | MeasurableSet A} {B : Set ℝ | MeasurableSet B}) :=
    ⟨fun _ ↦ Set.univ ×ˢ Set.univ,
      fun _ ↦ ⟨Set.univ, by simp, Set.univ, by simp, rfl⟩,
      (Set.iUnion_const (Set.univ ×ˢ Set.univ)).trans Set.univ_prod_univ⟩
  have hdense := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    (μ := μ_sub) hS_gen hS_pi hS_cover fun s _ ↦ measure_ne_top μ_sub s
  let indSet : Set (Lp ℝ 2 μ_sub) :=
    {g : Lp ℝ 2 μ_sub | ∃ s, ∃ (hs : s ∈ Set.image2 (· ×ˢ ·)
      {A : Set X | MeasurableSet A} {B : Set ℝ | MeasurableSet B}),
      g = indicatorConstLp 2 (hS_gen ▸ MeasurableSpace.measurableSet_generateFrom hs)
        (measure_ne_top μ_sub s) 1}
  have hspan_rep : ∀ h_lp : Lp ℝ 2 μ_sub, h_lp ∈ Submodule.span ℝ indSet →
      ∃ L : List (ℝ × Set X × Set ℝ),
        (∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2 ∧ t.2.2 ⊆ Set.Icc a' b') ∧
        (h_lp : X × ℝ → ℝ) =ᵐ[μ_sub] rectListEval L := by
    intro h_lp hh_mem
    refine Submodule.span_induction (p := fun (u : Lp ℝ 2 μ_sub) _ ↦
      ∃ L : List (ℝ × Set X × Set ℝ),
        (∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2 ∧ t.2.2 ⊆ Set.Icc a' b') ∧
        (u : X × ℝ → ℝ) =ᵐ[μ_sub] rectListEval L) ?_ ?_ ?_ ?_ hh_mem
    · rintro g ⟨s, ⟨A, hA, B, hB, rfl⟩, rfl⟩
      refine ⟨[(1, A, B ∩ Set.Icc a' b')], fun t ht ↦ ?_, ?_⟩
      · simp only [List.mem_singleton] at ht; rw [ht]
        exact ⟨hA, hB.inter measurableSet_Icc, Set.inter_subset_right⟩
      · have hprod_ae : ∀ᵐ p ∂μ_sub, p.2 ∈ Set.Icc a' b' := by
          have h1 : μ_sub (Set.univ ×ˢ (Set.Icc a' b')ᶜ) = 0 := by simp [μ_sub, Measure.prod_prod]
          rw [ae_iff]
          exact measure_mono_null
            (fun p (hp : ¬p.2 ∈ Set.Icc a' b') ↦ show p ∈ Set.univ ×ˢ (Set.Icc a' b')ᶜ from
              ⟨Set.mem_univ p.1, hp⟩) h1
        filter_upwards [indicatorConstLp_coeFn (c := (1 : ℝ)), hprod_ae] with p hp_ind hp_Icc
        rw [hp_ind]
        by_cases hx : p.1 ∈ A <;> by_cases ht : p.2 ∈ B <;> simp [rectListEval, hx, ht, hp_Icc]
    · exact ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, by
        filter_upwards [Lp.coeFn_zero ℝ 2 μ_sub] with p hp
        simp only [hp, Pi.zero_apply, rectListEval, List.map_nil, List.sum_nil]⟩
    · rintro u v _ _ ⟨L₁, hL₁, hu⟩ ⟨L₂, hL₂, hv⟩
      refine ⟨L₁ ++ L₂, fun t ht ↦ ?_, ?_⟩
      · rcases List.mem_append.mp ht with h1 | h2
        · exact hL₁ t h1
        · exact hL₂ t h2
      · filter_upwards [Lp.coeFn_add u v, hu, hv] with p hp hpu hpv
        simp only [Pi.add_apply, hp, hpu, hpv, rectListEval, List.map_append, List.sum_append]
    · rintro r u _ ⟨L, hL, hu⟩
      refine ⟨L.map (fun q ↦ (r * q.1, q.2.1, q.2.2)), fun t ht ↦ ?_, ?_⟩
      · rcases List.mem_map.mp ht with ⟨q, hq, rfl⟩
        exact hL q hq
      · filter_upwards [Lp.coeFn_smul r u, hu] with p hp hpu
        rw [hp, Pi.smul_apply, smul_eq_mul, hpu]
        dsimp only [rectListEval]
        rw [List.map_map]
        have hcomp : (fun x : ℝ × Set X × Set ℝ ↦ (r * x.1) *
              (x.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 * x.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)) =
            fun x ↦ r * (x.1 * (x.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 *
              x.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)) := funext fun x ↦ by ring
        rw [Function.comp_def]
        simp_rw [hcomp, ← List.sum_map_mul_left]
  rw [Metric.tendsto_nhds]
  intro η hη
  let δ₁ : ℝ := Real.sqrt (η / 12)
  have hδ₁ : 0 < δ₁ := Real.sqrt_pos.mpr (by positivity)
  have hmem_cl : hG_sub_memLp.toLp G ∈ closure ((Submodule.span ℝ indSet :
      Submodule ℝ (Lp ℝ 2 μ_sub)) : Set (Lp ℝ 2 μ_sub)) := by
    rw [← Submodule.topologicalClosure_coe, hdense]; trivial
  obtain ⟨h_lp, hh_span, hh_dist⟩ := Metric.mem_closure_iff.mp hmem_cl δ₁ hδ₁
  obtain ⟨L, hL_props, hL_ae⟩ := hspan_rep h_lp hh_span
  have hL_bdd : ∀ t ∈ L, MeasurableSet t.2.1 ∧ MeasurableSet t.2.2 ∧ Bornology.IsBounded t.2.2 :=
    fun t ht ↦ ⟨(hL_props t ht).1, (hL_props t ht).2.1,
      isCompact_Icc.isBounded.subset (hL_props t ht).2.2⟩
  have hL_supp : ∀ p : X × ℝ, p.2 ∉ Set.Icc a' b' → rectListEval L p = 0 := by
    intro p hp
    dsimp only [rectListEval]
    suffices ∀ M : List (ℝ × Set X × Set ℝ), (∀ t ∈ M, t.2.2 ⊆ Set.Icc a' b') →
        (M.map fun q ↦ q.1 * (q.2.1.indicator (fun _ ↦ (1 : ℝ)) p.1 *
          q.2.2.indicator (fun _ ↦ (1 : ℝ)) p.2)).sum = 0 from
      this L fun t ht ↦ (hL_props t ht).2.2
    intro M hM
    induction M with
    | nil => simp
    | cons q rest ihM =>
      have hnot : p.2 ∉ q.2.2 := fun hm ↦ hp (hM q List.mem_cons_self hm)
      simp [hnot, ihM fun t ht ↦ hM t (List.mem_cons_of_mem _ ht)]
  have hGH_eq : (∫ p : X × ℝ, (G p - rectListEval L p) ^ 2 ∂(μ.prod volume)) =
      ‖hG_sub_memLp.toLp G - h_lp‖ ^ 2 := by
    have hsub_eq : (∫ p : X × ℝ, (G p - rectListEval L p) ^ 2 ∂(μ.prod volume)) =
        ∫ p : X × ℝ, (G p - rectListEval L p) ^ 2 ∂μ_sub := by
      have hμs : μ_sub = (μ.prod volume).restrict (Set.univ ×ˢ Set.Icc a' b') := by
        dsimp only [μ_sub]
        conv_lhs => rw [← Measure.restrict_univ (μ := μ)]
        rw [Measure.prod_restrict]
      rw [hμs, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro p hp
      have hp' : p.2 ∉ Set.Icc a' b' := fun h ↦ hp ⟨Set.mem_univ _, h⟩
      have hG0 : G p = 0 := by
        simp only [G, a', b', hp', ↓reduceIte]
      rw [hG0, hL_supp p hp', sub_zero, zero_pow two_ne_zero]
    rw [hsub_eq, ← real_inner_self_eq_norm_sq (hG_sub_memLp.toLp G - h_lp), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hG_sub_memLp.toLp G) h_lp, hG_sub_memLp.coeFn_toLp,
      hL_ae] with p hp1 hp2 hp3
    rw [hp1, Pi.sub_apply, hp2, hp3, RCLike.inner_apply, conj_trivial, ← sq]
  have hGH_small : 6 * (∫ p : X × ℝ, (G p - rectListEval L p) ^ 2 ∂(μ.prod volume)) < η / 2 := by
    rw [hGH_eq]
    have hdist_norm : ‖hG_sub_memLp.toLp G - h_lp‖ < δ₁ := by
      rw [← dist_eq_norm]; exact hh_dist
    have hsq : ‖hG_sub_memLp.toLp G - h_lp‖ ^ 2 < η / 12 := by
      calc ‖hG_sub_memLp.toLp G - h_lp‖ ^ 2 < δ₁ ^ 2 :=
            pow_lt_pow_left₀ hdist_norm (norm_nonneg _) (by norm_num)
        _ = η / 12 := Real.sq_sqrt (by positivity)
    linarith
  have hL_tend := (rectListEval_translate_tendsto (μ := μ) L hL_bdd).const_mul 3
  rw [mul_zero] at hL_tend
  refine ((Metric.tendsto_nhds.mp hL_tend) (η / 2) (half_pos hη)).mono fun s hs ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg zero_le_three (integral_nonneg fun _ ↦ sq_nonneg _))] at hs
  have hH_memLp := rectListEval_memLp (μ := μ) L hL_bdd
  have hmp : MeasurePreserving (subTimeEquiv (X := X) s) (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (measurePreserving_sub_right volume s)
  have h1_memLp := (hG_memLp.sub hH_memLp).comp_measurePreserving hmp
  have h2_memLp := (hH_memLp.comp_measurePreserving hmp).sub hH_memLp
  have h3_memLp := hH_memLp.sub hG_memLp
  have h1_sq : Integrable (fun p : X × ℝ ↦ (G (p.1, p.2 - s) - rectListEval L (p.1, p.2 - s)) ^ 2)
      (μ.prod volume) :=
    (memLp_two_iff_integrable_sq h1_memLp.aestronglyMeasurable).mp h1_memLp
  have h2_sq : Integrable (fun p : X × ℝ ↦ (rectListEval L (p.1, p.2 - s) - rectListEval L p) ^ 2)
      (μ.prod volume) :=
    (memLp_two_iff_integrable_sq h2_memLp.aestronglyMeasurable).mp h2_memLp
  have h3_sq : Integrable (fun p : X × ℝ ↦ (rectListEval L p - G p) ^ 2) (μ.prod volume) :=
    (memLp_two_iff_integrable_sq h3_memLp.aestronglyMeasurable).mp h3_memLp
  have hG_diff := (hG_memLp.comp_measurePreserving hmp).sub hG_memLp
  have hG_diff_sq : Integrable (fun p : X × ℝ ↦ (G (p.1, p.2 - s) - G p) ^ 2) (μ.prod volume) :=
    (memLp_two_iff_integrable_sq hG_diff.aestronglyMeasurable).mp hG_diff
  have hI1_eq : (∫ p : X × ℝ, (G (p.1, p.2 - s) - rectListEval L (p.1, p.2 - s)) ^ 2
        ∂(μ.prod volume)) =
      ∫ p : X × ℝ, (G p - rectListEval L p) ^ 2 ∂(μ.prod volume) := by
    have hcomp := hmp.integral_comp' (g := fun p ↦ (G p - rectListEval L p) ^ 2)
    change (∫ p : X × ℝ, (G (p.1, p.2 - s) - rectListEval L (p.1, p.2 - s)) ^ 2
        ∂(μ.prod volume)) =
      ∫ p : X × ℝ, (G p - rectListEval L p) ^ 2 ∂(μ.prod volume) at hcomp
    exact hcomp
  have hI3_eq : (∫ p : X × ℝ, (rectListEval L p - G p) ^ 2 ∂(μ.prod volume)) =
      ∫ p : X × ℝ, (G p - rectListEval L p) ^ 2 ∂(μ.prod volume) :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  have h12_sq : Integrable (fun p : X × ℝ ↦
      3 * (G (p.1, p.2 - s) - rectListEval L (p.1, p.2 - s)) ^ 2 +
        3 * (rectListEval L (p.1, p.2 - s) - rectListEval L p) ^ 2) (μ.prod volume) :=
    (h1_sq.const_mul 3).add (h2_sq.const_mul 3)
  have h123_sq : Integrable (fun p : X × ℝ ↦
      (3 * (G (p.1, p.2 - s) - rectListEval L (p.1, p.2 - s)) ^ 2 +
        3 * (rectListEval L (p.1, p.2 - s) - rectListEval L p) ^ 2) +
        3 * (rectListEval L p - G p) ^ 2) (μ.prod volume) :=
    h12_sq.add (h3_sq.const_mul 3)
  have hmono : (∫ p : X × ℝ, (G (p.1, p.2 - s) - G p) ^ 2 ∂(μ.prod volume)) ≤
      3 * (∫ p : X × ℝ, (G (p.1, p.2 - s) - rectListEval L (p.1, p.2 - s)) ^ 2 ∂(μ.prod volume)) +
      3 * (∫ p : X × ℝ, (rectListEval L (p.1, p.2 - s) - rectListEval L p) ^ 2 ∂(μ.prod volume)) +
      3 * (∫ p : X × ℝ, (rectListEval L p - G p) ^ 2 ∂(μ.prod volume)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1_sq.const_mul 3) (h2_sq.const_mul 3),
      ← integral_add h12_sq (h3_sq.const_mul 3)]
    refine integral_mono hG_diff_sq h123_sq fun p ↦ ?_
    dsimp only
    nlinarith [sq_nonneg ((G (p.1, p.2 - s) - rectListEval L (p.1, p.2 - s)) -
        (rectListEval L (p.1, p.2 - s) - rectListEval L p)),
      sq_nonneg ((G (p.1, p.2 - s) - rectListEval L (p.1, p.2 - s)) -
        (rectListEval L p - G p)),
      sq_nonneg ((rectListEval L (p.1, p.2 - s) - rectListEval L p) -
        (rectListEval L p - G p))]
  rw [hI1_eq, hI3_eq] at hmono
  linarith

/-- **Global $L^2$ convergence of temporal mollification on product spaces.** -/
theorem tendsto_timeConv_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_nn : ∀ t, 0 ≤ K t)
    (hK_supp : ∀ t, 1 ≤ |t| → K t = 0) (hK_int : (∫ t in (-1 : ℝ)..1, K t) = 1)
    {F : X × ℝ → ℝ} (hF_meas : Measurable F)
    (hF_int : IntegrableOn (fun p : X × ℝ ↦ F p ^ 2)
      (Set.univ ×ˢ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2)) (μ.prod volume))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < (b - a) / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ t in a..b,
        ∫ x, ((∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
          scaledMollifier K (ε k) (t - τ) * F (x, τ)) - F (x, t)) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hΦ_lim := tendsto_timeConv_Φ hab hF_meas hF_int
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ_φ, hδ_φ_pos, hδ_φ⟩ := Metric.tendsto_nhds_nhds.mp hΦ_lim (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_lim δ_φ hδ_φ_pos
  refine ⟨N, fun k hk ↦ ?_⟩
  have hεk_pos : 0 < ε k := hε_pos k
  have hεk_small : ε k < δ_φ := by
    simpa [Real.dist_eq, abs_of_pos hεk_pos] using hN k hk
  obtain ⟨_, hbd⟩ := timeConv_diff_sq_integrable_and_le hab hK_cont hK_nn hK_supp hK_int
    hF_meas hF_int hεk_pos (hε_lt k)
  let G : X × ℝ → ℝ := fun p ↦
    if p.2 ∈ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2) then F p else 0
  let Φ : ℝ → ℝ := fun s ↦ ∫ p : X × ℝ, (G (p.1, p.2 - s) - G p) ^ 2 ∂(μ.prod volume)
  have hΦ_bd : ∀ s ∈ Set.Icc (-ε k) (ε k), Φ s ≤ η / 2 := fun s hs ↦ by
    have hdist : dist s 0 < δ_φ := by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr ⟨hs.1, hs.2⟩).trans_lt hεk_small
    have hlt := hδ_φ hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
    exact hlt.le
  have hint_nn : 0 ≤ ∫ t in a..b, ∫ x,
      ((∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
        scaledMollifier K (ε k) (t - τ) * F (x, τ)) - F (x, t)) ^ 2 ∂μ :=
    intervalIntegral.integral_nonneg hab.le fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]
  have hK_c := continuous_scaledMollifier hK_cont (ε k)
  have hint_top : (∫ s in (-ε k)..(ε k), scaledMollifier K (ε k) s * Φ s) ≤ η / 2 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← mul_one (η / 2), ← intervalIntegral_scaledMollifier_eq_one hK_int hεk_pos,
      intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    have hi1 : IntegrableOn (fun s ↦ scaledMollifier K (ε k) s * Φ s)
        (Set.Ioc (-ε k) (ε k)) volume := by
      have hG_meas : Measurable G := hF_meas.ite (measurable_snd measurableSet_Icc) measurable_const
      have hΦ_meas : Measurable Φ := by
        have hm2 : StronglyMeasurable (fun q : ℝ × (X × ℝ) ↦
            (G (q.2.1, q.2.2 - q.1) - G q.2) ^ 2) :=
          (((hG_meas.comp ((measurable_fst.comp measurable_snd).prodMk
              ((measurable_snd.comp measurable_snd).sub measurable_fst))).sub
            (hG_meas.comp measurable_snd)).pow_const 2).stronglyMeasurable
        exact hm2.integral_prod_right'.measurable
      refine ((hK_c.intervalIntegrable (-ε k) (ε k)).1.mul_const (η / 2)).mono'
        (hK_c.measurable.mul hΦ_meas).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      have hs_nn : 0 ≤ scaledMollifier K (ε k) s := scaledMollifier_nonneg hK_nn hεk_pos s
      have hΦ_nn : 0 ≤ Φ s := integral_nonneg fun _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg hs_nn hΦ_nn)]
      exact mul_le_mul_of_nonneg_left (hΦ_bd s (Set.Ioc_subset_Icc_self hs)) hs_nn
    have hmono : (∫ s in Set.Ioc (-ε k) (ε k), scaledMollifier K (ε k) s * Φ s) ≤
        ∫ s in Set.Ioc (-ε k) (ε k), scaledMollifier K (ε k) s * (η / 2) := by
      refine setIntegral_mono_on hi1
        ((hK_c.intervalIntegrable _ _).mul_const (η / 2)).1 measurableSet_Ioc fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_left (hΦ_bd s (Set.Ioc_subset_Icc_self hs))
        (scaledMollifier_nonneg hK_nn hεk_pos s)
    refine hmono.trans_eq (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)
    ring
  linarith [hbd, hint_top, half_pos hη]

/-- **Euclidean-valued $L^2$ convergence of temporal mollification.** -/
theorem tendsto_timeConv_euclidean_L2 {n : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_nn : ∀ t, 0 ≤ K t)
    (hK_supp : ∀ t, 1 ≤ |t| → K t = 0) (hK_int : (∫ t in (-1 : ℝ)..1, K t) = 1)
    {F : X × ℝ → EuclideanSpace ℝ (Fin n)} (hF_meas : Measurable F)
    (hF_int : IntegrableOn (fun p : X × ℝ ↦ ‖F p‖ ^ 2)
      (Set.univ ×ˢ Set.Icc (a - (b - a) / 2) (b + (b - a) / 2)) (μ.prod volume))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < (b - a) / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ t in a..b,
        ∫ x, ‖(∫ τ in (a - (b - a) / 2)..(b + (b - a) / 2),
          scaledMollifier K (ε k) (t - τ) • F (x, τ)) - F (x, t)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let a' := a - (b - a) / 2
  let b' := b + (b - a) / 2
  have ha'b' : a' ≤ b' := by dsimp only [a', b']; linarith
  have hcoord_meas : ∀ i : Fin n, Measurable (fun p : X × ℝ ↦ F p i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hF_meas
  have hcoord_int : ∀ i : Fin n, IntegrableOn (fun p : X × ℝ ↦ (F p i) ^ 2)
      (Set.univ ×ˢ Set.Icc a' b') (μ.prod volume) := fun i ↦ by
    refine hF_int.mono' ((hcoord_meas i).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
    have hle : ‖F p i‖ ^ 2 ≤ ∑ j : Fin n, ‖F p j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖F p j‖)) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs, sq_abs] using hle
  have hF_norm_prod : ∀ᵐ x ∂μ,
      IntegrableOn (fun τ : ℝ ↦ ‖F (x, τ)‖ ^ 2) (Set.Icc a' b') volume := by
    have h1 : Integrable (fun p : X × ℝ ↦
        (Set.univ ×ˢ Set.Icc a' b').indicator (fun q ↦ ‖F q‖ ^ 2) p) (μ.prod volume) :=
      (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).mpr hF_int
    filter_upwards [h1.prod_right_ae] with x hx
    have heq : (Set.Icc a' b').indicator (fun τ ↦ ‖F (x, τ)‖ ^ 2) =
        fun τ ↦ (Set.univ ×ˢ Set.Icc a' b').indicator (fun q ↦ ‖F q‖ ^ 2) (x, τ) := by
      ext τ; by_cases h : τ ∈ Set.Icc a' b' <;>
        simp only [Set.indicator_apply, Set.mem_prod, Set.mem_univ, true_and, h, ↓reduceIte]
    rw [← integrable_indicator_iff measurableSet_Icc, heq]
    exact hx
  have hF_x_ii : ∀ᵐ x ∂μ, IntervalIntegrable (fun τ : ℝ ↦ F (x, τ)) volume a' b' := by
    filter_upwards [hF_norm_prod] with x hx
    have hF_meas_x : AEStronglyMeasurable (fun τ : ℝ ↦ F (x, τ))
        (volume.restrict (Set.Icc a' b')) :=
      (hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a' b')) := ⟨by simp⟩
    have hi : Integrable (fun τ ↦ F (x, τ)) (volume.restrict (Set.Icc a' b')) :=
      (integrable_norm_iff hF_meas_x).mp
        (((memLp_two_iff_integrable_sq hF_meas_x.norm).mpr hx).integrable one_le_two)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha'b').mpr
      (hi.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
  have hcoord_lim : ∀ i : Fin n, Tendsto (fun k ↦ ∫ t in a..b,
      ∫ x, ((∫ τ in a'..b', scaledMollifier K (ε k) (t - τ) * F (x, τ) i) -
        F (x, t) i) ^ 2 ∂μ) atTop (𝓝 0) := fun i ↦
    tendsto_timeConv_L2 hab hK_cont hK_nn hK_supp hK_int (hcoord_meas i) (hcoord_int i)
      hε_pos hε_lt hε_lim
  have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin n, ∫ t in a..b,
      ∫ x, ((∫ τ in a'..b', scaledMollifier K (ε k) (t - τ) * F (x, τ) i) -
        F (x, t) i) ^ 2 ∂μ) atTop (𝓝 0) := by
    suffices ∀ s : Finset (Fin n), Tendsto (fun k ↦ ∑ i ∈ s, ∫ t in a..b,
        ∫ x, ((∫ τ in a'..b', scaledMollifier K (ε k) (t - τ) * F (x, τ) i) -
          F (x, t) i) ^ 2 ∂μ) atTop (𝓝 0) from this Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simp_rw [Finset.sum_insert his]
      simpa using (hcoord_lim i).add ih
  refine hsum_lim.congr fun k ↦ ?_
  have hprod_i : ∀ i : Fin n, Integrable (fun p : ℝ × X ↦
      ((∫ τ in a'..b', scaledMollifier K (ε k) (p.1 - τ) * F (p.2, τ) i) - F (p.2, p.1) i) ^ 2)
      ((volume.restrict (Set.Ioc a b)).prod μ) := fun i ↦
    (timeConv_diff_sq_integrable_and_le hab hK_cont hK_nn hK_supp hK_int
      (hcoord_meas i) (hcoord_int i) (hε_pos k) (hε_lt k)).1
  have ht_int_i : ∀ i : Fin n, ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
      Integrable (fun x : X ↦
        ((∫ τ in a'..b', scaledMollifier K (ε k) (t - τ) * F (x, τ) i) - F (x, t) i) ^ 2) μ :=
    fun i ↦ (hprod_i i).prod_right_ae
  have ht_int_all : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), ∀ i : Fin n,
      Integrable (fun x : X ↦
        ((∫ τ in a'..b', scaledMollifier K (ε k) (t - τ) * F (x, τ) i) - F (x, t) i) ^ 2) μ :=
    ae_all_iff.mpr ht_int_i
  have hslice_ii : ∀ i : Fin n, IntervalIntegrable (fun t : ℝ ↦ ∫ x,
      ((∫ τ in a'..b', scaledMollifier K (ε k) (t - τ) * F (x, τ) i) - F (x, t) i) ^ 2 ∂μ)
      volume a b := fun i ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hprod_i i).integral_prod_left
  rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ hslice_ii i),
    intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
  refine integral_congr_ae ?_
  filter_upwards [ht_int_all] with t ht_all
  rw [← integral_finsetSum Finset.univ fun i _ ↦ ht_all i]
  refine integral_congr_ae ?_
  filter_upwards [hF_x_ii] with x hx_ii
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hker_cont : Continuous (fun τ : ℝ ↦ scaledMollifier K (ε k) (t - τ)) :=
    (continuous_scaledMollifier hK_cont (ε k)).comp (continuous_const.sub continuous_id)
  have hsm_ii : IntervalIntegrable (fun τ : ℝ ↦ scaledMollifier K (ε k) (t - τ) • F (x, τ))
      volume a' b' := hx_ii.continuousOn_smul hker_cont.continuousOn
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hsm_ii
  have hval : ((∫ τ in a'..b', scaledMollifier K (ε k) (t - τ) • F (x, τ)) - F (x, t)) i =
      (∫ τ in a'..b', scaledMollifier K (ε k) (t - τ) * F (x, τ) i) - F (x, t) i := by
    have hp1 : ((∫ τ in a'..b', scaledMollifier K (ε k) (t - τ) • F (x, τ)) - F (x, t)) i =
        (EuclideanSpace.proj (𝕜 := ℝ) i)
          (∫ τ in a'..b', scaledMollifier K (ε k) (t - τ) • F (x, τ)) - F (x, t) i := rfl
    rw [hp1, ← hproj]
    rfl
  rw [Real.norm_eq_abs, sq_abs, hval]

end L2Convergence

end ParabolicInverseSource

end
