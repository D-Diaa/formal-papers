/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.NilfactorGowers.ContPolyFourier

import PaperLib.Dynamics.NilfactorGowers.AnisoGaussVariation
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Marcinkiewicz Interpolation and Anisotropic Gaussian $L^p$ Bounds

This module proves reusable Marcinkiewicz interpolation inequalities for subadditive operators on
$L^{p_0} + L^{p_1}$ and $L^2 + L^\infty$, together with unconditional $L^p(\mathbb{R}^d)$
($1 < p < \infty$) anisotropic Gaussian difference square-function, Littlewood–Paley, and maximal
bounds deduced from the unconditional oscillation and $\lambda$-jump estimates of
`AnisoGaussVariation`. All results are proved unconditionally under standard Lean axioms.

## Main results

* `lintegral_rpow_le_interp_weak_type`: distributional Marcinkiewicz interpolation on
  $L^{p_0} + L^{p_1}$ from weak-type $(p_0, p_0)$ and $(p_1, p_1)$ bounds ($0 < p_0 < p < p_1$).
* `eLpNorm_le_interp_strong_type`: geometric-mean Marcinkiewicz interpolation from strong-type
  $(p_0, p_0)$ and $(p_1, p_1)$ bounds ($0 < p_0 < p < p_1$).
* `eLpNorm_le_interp_two_top`: $L^2$–$L^\infty$ Marcinkiewicz interpolation on nonnegative
  extended-real functions for all $2 < p < \infty$.
* `exists_anisoGaussAvg_diff_sq_le_memLp`, `exists_anisoGaussAvg_diff_sq_le`: uniform $L^p$
  square-function bounds for consecutive dyadic differences of `anisoGaussAvg` and
  `anisoGaussMult`.
* `exists_gaussDiff_sq_le`: $\mathbb{Z}$-indexed anisotropic Gaussian Littlewood–Paley
  square-function inequality on any finite index set $S \subset \mathbb{Z}$.
* `exists_anisoGaussMaximal_le`: uniform $L^p$ bound for the dyadic anisotropic Gaussian maximal
  operator `anisoGaussMaximal`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Mathematical Series 43, Princeton University Press, 1993.
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  New York, 2014, doi:10.1007/978-1-4939-1194-3.
* R. A. Hunt, *An extension of the Marcinkiewicz interpolation theorem to Lorentz spaces*,
  Bull. Amer. Math. Soc. (1964), doi:10.1090/s0002-9904-1964-11242-8.
* R. L. Jones, A. Seeger, and J. Wright, *Strong variational and jump inequalities in harmonic
  analysis*, Trans. Amer. Math. Soc. (2008), doi:10.1090/s0002-9947-08-04538-8.
* M. Mirek, E. M. Stein, and B. Trojan, *$\ell^p(\mathbb{Z}^d)$-estimates for discrete operators of
  Radon type: Variational estimates*, Invent. Math. (2017), doi:10.1007/s00222-017-0718-4.
-/

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

open MeasureTheory.ContinuousPolyVar MeasureTheory.IonescuWainger
  MeasureTheory.VariationalTransfer MeasureTheory.LatticeTransference

namespace PaperLib.Dynamics.NilfactorGowers

public section

/-! ### 1. Marcinkiewicz Interpolation Helpers on $L^{p_0} + L^{p_1}$ -/

/-- Distributional Marcinkiewicz interpolation for a subadditive operator on $L^{p_0} + L^{p_1}$
with weak-type $(p_0, p_0)$ and $(p_1, p_1)$ bounds at $0 < p_0 < p < p_1$. -/
theorem lintegral_rpow_le_interp_weak_type {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p₀ p p₁ c : ℝ} (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁) (hc : 0 < c)
    {A₀ A₁ : ℝ≥0∞} (T : (α → ℂ) → α → ℝ≥0∞)
    (hmeas : ∀ g : α → ℂ, Measurable g → Measurable (T g))
    (hadd : ∀ g₁ g₂ : α → ℂ, Measurable g₁ → Measurable g₂ →
      MemLp g₁ (ENNReal.ofReal p₀) μ → MemLp g₂ (ENNReal.ofReal p₁) μ →
      T (g₁ + g₂) ≤ᵐ[μ] T g₁ + T g₂)
    (hweak₀ : ∀ g : α → ℂ, Measurable g → MemLp g (ENNReal.ofReal p₀) μ → ∀ s : ℝ≥0∞,
      s ^ p₀ * μ {x | s < T g x} ≤ A₀ * ∫⁻ x, ‖g x‖ₑ ^ p₀ ∂μ)
    (hweak₁ : ∀ g : α → ℂ, Measurable g → MemLp g (ENNReal.ofReal p₁) μ → ∀ s : ℝ≥0∞,
      s ^ p₁ * μ {x | s < T g x} ≤ A₁ * ∫⁻ x, ‖g x‖ₑ ^ p₁ ∂μ)
    {v : α → ℂ} (hv : Measurable v) (hvLp : MemLp v (ENNReal.ofReal p) μ) :
    ∫⁻ x, T v x ^ p ∂μ ≤
      (ENNReal.ofReal (p * c ^ (p₀ - p) / (p - p₀)) * (ENNReal.ofReal ((2 : ℝ) ^ p₀) * A₀) +
        ENNReal.ofReal (p * c ^ (p₁ - p) / (p₁ - p)) * (ENNReal.ofReal ((2 : ℝ) ^ p₁) * A₁)) *
        ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  have hp : 0 < p := hp₀.trans hlt₀
  have hp₁ : 0 < p₁ := hp.trans hlt₁
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hv_fin : ∫⁻ x, ‖v x‖ₑ ^ p ∂μ < ⊤ := by
    have hlt := hvLp.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hv.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)).mp hlt
  refine TauCeti.lintegral_rpow_le_of_meas_ofReal_lt_le hv.eNorm.aemeasurable
    (hmeas v hv).aemeasurable hp₀ hlt₀ hlt₁ hc fun t ht ↦ ?_
  set S : Set α := {x | ENNReal.ofReal (c * t) < ‖v x‖ₑ}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hv.eNorm
  set g₁ : α → ℂ := S.indicator v
  set g₂ : α → ℂ := Sᶜ.indicator v
  have hg₁_m : Measurable g₁ := hv.indicator hS
  have hg₂_m : Measurable g₂ := hv.indicator hS.compl
  have hct : 0 < c * t := mul_pos hc ht
  have hg₁_Lp : MemLp g₁ (ENNReal.ofReal p₀) μ := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
      hg₁_m.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp₀.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (lt_top_iff_ne_top.mp ?_)
    have hpt : ∀ x, ‖g₁ x‖ₑ ^ p₀ ≤ ENNReal.ofReal ((c * t) ^ (p₀ - p)) * ‖v x‖ₑ ^ p := fun x ↦ by
      by_cases hx : x ∈ S
      · simp only [g₁, Set.indicator_of_mem hx]
        have hgt : ENNReal.ofReal (c * t) < ‖v x‖ₑ := hx
        have h1 : ENNReal.ofReal ((c * t) ^ (p - p₀)) ≤ ‖v x‖ₑ ^ (p - p₀) := by
          rw [← ENNReal.ofReal_rpow_of_pos hct]
          exact ENNReal.rpow_le_rpow hgt.le (by linarith)
        have hmul : ENNReal.ofReal ((c * t) ^ (p₀ - p)) * ENNReal.ofReal ((c * t) ^ (p - p₀)) =
            1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hct,
            show p₀ - p + (p - p₀) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
        calc ‖v x‖ₑ ^ p₀
            = ‖v x‖ₑ ^ p₀ * (ENNReal.ofReal ((c * t) ^ (p₀ - p)) *
                ENNReal.ofReal ((c * t) ^ (p - p₀))) := by rw [hmul, mul_one]
          _ ≤ ‖v x‖ₑ ^ p₀ * (ENNReal.ofReal ((c * t) ^ (p₀ - p)) * ‖v x‖ₑ ^ (p - p₀)) := by gcongr
          _ = ENNReal.ofReal ((c * t) ^ (p₀ - p)) * (‖v x‖ₑ ^ p₀ * ‖v x‖ₑ ^ (p - p₀)) := by ring
          _ = ENNReal.ofReal ((c * t) ^ (p₀ - p)) * ‖v x‖ₑ ^ p := by
              rw [← ENNReal.rpow_add_of_nonneg p₀ (p - p₀) hp₀.le (by linarith), add_sub_cancel]
      · simp [g₁, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp₀]
    calc ∫⁻ x, ‖g₁ x‖ₑ ^ p₀ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal ((c * t) ^ (p₀ - p)) * ‖v x‖ₑ ^ p ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal ((c * t) ^ (p₀ - p)) * ∫⁻ x, ‖v x‖ₑ ^ p ∂μ :=
          lintegral_const_mul _ (hv.eNorm.pow_const p)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_fin
  have hg₂_Lp : MemLp g₂ (ENNReal.ofReal p₁) μ := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp₁).ne' ENNReal.ofReal_ne_top
      hg₂_m.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp₁.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (lt_top_iff_ne_top.mp ?_)
    have hpt : ∀ x, ‖g₂ x‖ₑ ^ p₁ ≤ ENNReal.ofReal ((c * t) ^ (p₁ - p)) * ‖v x‖ₑ ^ p := fun x ↦ by
      by_cases hx : x ∈ Sᶜ
      · simp only [g₂, Set.indicator_of_mem hx]
        have hle : ‖v x‖ₑ ≤ ENNReal.ofReal (c * t) := not_lt.mp hx
        have h1 : ‖v x‖ₑ ^ (p₁ - p) ≤ ENNReal.ofReal ((c * t) ^ (p₁ - p)) := by
          rw [← ENNReal.ofReal_rpow_of_pos hct]
          exact ENNReal.rpow_le_rpow hle (by linarith)
        calc ‖v x‖ₑ ^ p₁
            = ‖v x‖ₑ ^ (p₁ - p) * ‖v x‖ₑ ^ p := by
              rw [← ENNReal.rpow_add_of_nonneg (p₁ - p) p (by linarith) hp.le, sub_add_cancel]
          _ ≤ ENNReal.ofReal ((c * t) ^ (p₁ - p)) * ‖v x‖ₑ ^ p := by gcongr
      · simp [g₂, Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp₁]
    calc ∫⁻ x, ‖g₂ x‖ₑ ^ p₁ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal ((c * t) ^ (p₁ - p)) * ‖v x‖ₑ ^ p ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal ((c * t) ^ (p₁ - p)) * ∫⁻ x, ‖v x‖ₑ ^ p ∂μ :=
          lintegral_const_mul _ (hv.eNorm.pow_const p)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_fin
  have hsplit : g₁ + g₂ = v := Set.indicator_self_add_compl S v
  have hsub : {x | ENNReal.ofReal t < T v x} ≤ᵐ[μ]
      {x | ENNReal.ofReal (t / 2) < T g₁ x} ∪ {x | ENNReal.ofReal (t / 2) < T g₂ x} := by
    have hTv := hadd g₁ g₂ hg₁_m hg₂_m hg₁_Lp hg₂_Lp
    rw [hsplit] at hTv
    filter_upwards [hTv] with x hx hgt
    change ENNReal.ofReal t < T v x at hgt
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    have hsum : T g₁ x + T g₂ x ≤ ENNReal.ofReal t := by
      calc T g₁ x + T g₂ x ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) :=
            add_le_add hnot.1 hnot.2
        _ = ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact (hgt.trans_le (hx.trans hsum)).false
  have hterm : ∀ {q : ℝ} (hq : 0 < q) (A : ℝ≥0∞) (g : α → ℂ),
      (ENNReal.ofReal (t / 2) ^ q * μ {x | ENNReal.ofReal (t / 2) < T g x} ≤
        A * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ) →
      μ {x | ENNReal.ofReal (t / 2) < T g x} ≤
        ENNReal.ofReal ((2 : ℝ) ^ q) * A * ENNReal.ofReal (t ^ (-q)) *
          ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := fun {q} hq A g hw ↦ by
    have hinv : ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (t ^ (-q)) *
        ENNReal.ofReal (t / 2) ^ q = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      have h1 : (2 : ℝ) ^ q * t ^ (-q) * (t / 2) ^ q = 1 := by
        rw [div_eq_mul_inv, Real.mul_rpow ht.le (by positivity), Real.inv_rpow (by positivity)]
        calc (2 : ℝ) ^ q * t ^ (-q) * (t ^ q * ((2 : ℝ) ^ q)⁻¹)
            = ((2 : ℝ) ^ q * ((2 : ℝ) ^ q)⁻¹) * (t ^ (-q) * t ^ q) := by ring
          _ = 1 := by
              rw [mul_inv_cancel₀ (by positivity), ← Real.rpow_add ht, neg_add_cancel,
                Real.rpow_zero, mul_one]
      rw [h1, ENNReal.ofReal_one]
    calc μ {x | ENNReal.ofReal (t / 2) < T g x}
        = (ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (t ^ (-q))) *
            (ENNReal.ofReal (t / 2) ^ q * μ {x | ENNReal.ofReal (t / 2) < T g x}) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal (t ^ (-q))) *
            (A * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ q) * A * ENNReal.ofReal (t ^ (-q)) *
            ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by ring
  have hg₁_int : ∫⁻ x, ‖g₁ x‖ₑ ^ p₀ ∂μ = ∫⁻ x in S, ‖v x‖ₑ ^ p₀ ∂μ := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S <;> simp [g₁, hx, ENNReal.zero_rpow_of_pos hp₀]
  have hg₂_int : ∫⁻ x, ‖g₂ x‖ₑ ^ p₁ ∂μ =
      ∫⁻ x in {x | ‖v x‖ₑ ≤ ENNReal.ofReal (c * t)}, ‖v x‖ₑ ^ p₁ ∂μ := by
    have hSc : Sᶜ = {x | ‖v x‖ₑ ≤ ENNReal.ofReal (c * t)} := by ext x; simp [S]
    rw [← hSc, ← lintegral_indicator hS.compl]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Sᶜ <;> simp [g₂, hx, ENNReal.zero_rpow_of_pos hp₁]
  calc μ {x | ENNReal.ofReal t < T v x}
      ≤ μ {x | ENNReal.ofReal (t / 2) < T g₁ x} + μ {x | ENNReal.ofReal (t / 2) < T g₂ x} :=
        (measure_mono_ae hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p₀) * A₀ * ENNReal.ofReal (t ^ (-p₀)) *
          ∫⁻ x, ‖g₁ x‖ₑ ^ p₀ ∂μ +
        ENNReal.ofReal ((2 : ℝ) ^ p₁) * A₁ * ENNReal.ofReal (t ^ (-p₁)) *
          ∫⁻ x, ‖g₂ x‖ₑ ^ p₁ ∂μ :=
        add_le_add (hterm hp₀ A₀ g₁ (hweak₀ g₁ hg₁_m hg₁_Lp (ENNReal.ofReal (t / 2))))
          (hterm hp₁ A₁ g₂ (hweak₁ g₂ hg₂_m hg₂_Lp (ENNReal.ofReal (t / 2))))
    _ = ENNReal.ofReal ((2 : ℝ) ^ p₀) * A₀ * ENNReal.ofReal (t ^ (-p₀)) *
          ∫⁻ x in S, ‖v x‖ₑ ^ p₀ ∂μ +
        ENNReal.ofReal ((2 : ℝ) ^ p₁) * A₁ * ENNReal.ofReal (t ^ (-p₁)) *
          ∫⁻ x in {x | ‖v x‖ₑ ≤ ENNReal.ofReal (c * t)}, ‖v x‖ₑ ^ p₁ ∂μ := by
        rw [hg₁_int, hg₂_int]

/-- Geometric-mean Marcinkiewicz interpolation from strong-type $(p_0, p_0)$ and $(p_1, p_1)$
bounds ($0 < p_0 < p < p_1$, $M_0, M_1 > 0$) for a subadditive operator on $L^{p_0} + L^{p_1}$. -/
theorem eLpNorm_le_interp_strong_type {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p₀ p p₁ M₀ M₁ : ℝ} (hp₀ : 0 < p₀) (hlt₀ : p₀ < p) (hlt₁ : p < p₁)
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (T : (α → ℂ) → α → ℝ≥0∞)
    (hmeas : ∀ g : α → ℂ, Measurable g → Measurable (T g))
    (hadd : ∀ g₁ g₂ : α → ℂ, Measurable g₁ → Measurable g₂ →
      MemLp g₁ (ENNReal.ofReal p₀) μ → MemLp g₂ (ENNReal.ofReal p₁) μ →
      T (g₁ + g₂) ≤ᵐ[μ] T g₁ + T g₂)
    (hstrong₀ : ∀ g : α → ℂ, Measurable g → MemLp g (ENNReal.ofReal p₀) μ →
      eLpNorm (T g) (ENNReal.ofReal p₀) μ ≤ ENNReal.ofReal M₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hstrong₁ : ∀ g : α → ℂ, Measurable g → MemLp g (ENNReal.ofReal p₁) μ →
      eLpNorm (T g) (ENNReal.ofReal p₁) μ ≤ ENNReal.ofReal M₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {v : α → ℂ} (hv : Measurable v) :
    eLpNorm (T v) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((p * (2 : ℝ) ^ p₀ / (p - p₀) + p * (2 : ℝ) ^ p₁ / (p₁ - p)) ^ (1 / p) *
        M₀ ^ (p₀ * (p₁ - p) / (p * (p₁ - p₀))) * M₁ ^ (p₁ * (p - p₀) / (p * (p₁ - p₀)))) *
        eLpNorm v (ENNReal.ofReal p) μ := by
  have hp : 0 < p := hp₀.trans hlt₀
  have hp₁ : 0 < p₁ := hp.trans hlt₁
  have hKpos : 0 < (p * (2 : ℝ) ^ p₀ / (p - p₀) + p * (2 : ℝ) ^ p₁ / (p₁ - p)) ^ (1 / p) *
      M₀ ^ (p₀ * (p₁ - p) / (p * (p₁ - p₀))) * M₁ ^ (p₁ * (p - p₀) / (p * (p₁ - p₀))) := by
    have h1 : 0 < p - p₀ := sub_pos.mpr hlt₀
    have h2 : 0 < p₁ - p := sub_pos.mpr hlt₁
    positivity
  rcases eq_or_ne (eLpNorm v (ENNReal.ofReal p) μ) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hKpos).ne']; exact le_top
  have hvLp : MemLp v (ENNReal.ofReal p) μ := memLp_iff.mpr (lt_top_iff_ne_top.mpr hfin)
  have hweak_of : ∀ {q M : ℝ} (hq : 0 < q) (hM : 0 < M),
      (∀ g : α → ℂ, Measurable g → MemLp g (ENNReal.ofReal q) μ →
        eLpNorm (T g) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal M * eLpNorm g (ENNReal.ofReal q) μ) →
      ∀ g : α → ℂ, Measurable g → MemLp g (ENNReal.ofReal q) μ → ∀ s : ℝ≥0∞,
        s ^ q * μ {x | s < T g x} ≤ ENNReal.ofReal (M ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
    intro q M hq hM hstr g hg hgLp s
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    have h1 := hstr g hg hgLp
    rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top (hmeas g hg).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq.le] at h1
    simp only [eNorm_eq_self] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hq.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_pos hM,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at h2
    calc s ^ q * μ {x | s < T g x}
        ≤ s ^ q * μ {x | s ^ q ≤ T g x ^ q} :=
          mul_le_mul_right (measure_mono fun x hx ↦ ENNReal.rpow_le_rpow (le_of_lt hx) hq.le) _
      _ ≤ ∫⁻ x, T g x ^ q ∂μ :=
          mul_meas_ge_le_lintegral₀ ((hmeas g hg).pow_const q).aemeasurable _
      _ ≤ ENNReal.ofReal (M ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := h2
  set c : ℝ := (M₀ ^ p₀ / M₁ ^ p₁) ^ (1 / (p₁ - p₀))
  have hc : 0 < c := by positivity
  have hlint := lintegral_rpow_le_interp_weak_type hp₀ hlt₀ hlt₁ hc T hmeas hadd
    (hweak_of hp₀ hM₀ hstrong₀) (hweak_of hp₁ hM₁ hstrong₁) hv hvLp
  have hcoeff0 : c ^ (p₀ - p) * M₀ ^ p₀ =
      M₀ ^ (p₀ * (p₁ - p) / (p₁ - p₀)) * M₁ ^ (p₁ * (p - p₀) / (p₁ - p₀)) := by
    have hdiff : p₁ - p₀ ≠ 0 := by linarith
    dsimp only [c]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hM₀.le, ← Real.rpow_mul hM₀.le,
      ← Real.rpow_mul hM₁.le, ← Real.rpow_mul hM₁.le,
      div_eq_mul_inv, ← Real.rpow_neg hM₁.le, mul_right_comm, ← Real.rpow_add hM₀]
    congr 1 <;> congr 1 <;> field_simp [hdiff] <;> ring
  have hcoeff1 : c ^ (p₁ - p) * M₁ ^ p₁ =
      M₀ ^ (p₀ * (p₁ - p) / (p₁ - p₀)) * M₁ ^ (p₁ * (p - p₀) / (p₁ - p₀)) := by
    have hdiff : p₁ - p₀ ≠ 0 := by linarith
    dsimp only [c]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hM₀.le, ← Real.rpow_mul hM₀.le,
      ← Real.rpow_mul hM₁.le, ← Real.rpow_mul hM₁.le,
      div_eq_mul_inv, ← Real.rpow_neg hM₁.le, mul_assoc, ← Real.rpow_add hM₁]
    congr 1 <;> congr 1
    · field_simp [hdiff]
    · field_simp [hdiff]; ring
  have hconst_eq :
      ENNReal.ofReal (p * c ^ (p₀ - p) / (p - p₀)) *
          (ENNReal.ofReal ((2 : ℝ) ^ p₀) * ENNReal.ofReal (M₀ ^ p₀)) +
        ENNReal.ofReal (p * c ^ (p₁ - p) / (p₁ - p)) *
          (ENNReal.ofReal ((2 : ℝ) ^ p₁) * ENNReal.ofReal (M₁ ^ p₁)) =
      ENNReal.ofReal ((p * (2 : ℝ) ^ p₀ / (p - p₀) + p * (2 : ℝ) ^ p₁ / (p₁ - p)) *
        (M₀ ^ (p₀ * (p₁ - p) / (p₁ - p₀)) * M₁ ^ (p₁ * (p - p₀) / (p₁ - p₀)))) := by
    have h1 : 0 < p - p₀ := sub_pos.mpr hlt₀
    have h2 : 0 < p₁ - p := sub_pos.mpr hlt₁
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    calc p * c ^ (p₀ - p) / (p - p₀) * ((2 : ℝ) ^ p₀ * M₀ ^ p₀) +
          p * c ^ (p₁ - p) / (p₁ - p) * ((2 : ℝ) ^ p₁ * M₁ ^ p₁)
        = (p * (2 : ℝ) ^ p₀ / (p - p₀)) * (c ^ (p₀ - p) * M₀ ^ p₀) +
          (p * (2 : ℝ) ^ p₁ / (p₁ - p)) * (c ^ (p₁ - p) * M₁ ^ p₁) := by ring
      _ = _ := by rw [hcoeff0, hcoeff1, ← add_mul]
  rw [hconst_eq] at hlint
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top (hmeas v hv).aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp_ne0 ENNReal.ofReal_ne_top hv.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, T v x ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal ((p * (2 : ℝ) ^ p₀ / (p - p₀) + p * (2 : ℝ) ^ p₁ / (p₁ - p)) *
          (M₀ ^ (p₀ * (p₁ - p) / (p₁ - p₀)) * M₁ ^ (p₁ * (p - p₀) / (p₁ - p₀)))) *
          ∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ENNReal.ofReal ((p * (2 : ℝ) ^ p₀ / (p - p₀) + p * (2 : ℝ) ^ p₁ / (p₁ - p)) ^ (1 / p) *
          M₀ ^ (p₀ * (p₁ - p) / (p * (p₁ - p₀))) * M₁ ^ (p₁ * (p - p₀) / (p * (p₁ - p₀)))) *
          (∫⁻ x, ‖v x‖ₑ ^ p ∂μ) ^ (1 / p) := by
        have h1 : 0 < p - p₀ := sub_pos.mpr hlt₀
        have h2 : 0 < p₁ - p := sub_pos.mpr hlt₁
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity)]
        congr 2
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hM₀.le, ← Real.rpow_mul hM₁.le, ← mul_assoc]
        have hdiff : p₁ - p₀ ≠ 0 := by linarith
        congr 1
        · congr 1; congr 1; field_simp [hp.ne', hdiff]
        · congr 1; field_simp [hp.ne', hdiff]

/-- $L^2$–$L^\infty$ Marcinkiewicz interpolation for a subadditive nonnegative operator $T$
with $L^\infty$ norm $\le 1$ and $L^2$ norm $\le M_2$, yielding strong type $(p, p)$ for all
$2 < p < \infty$. -/
theorem eLpNorm_le_interp_two_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p M₂ : ℝ} (hp : 2 < p) (hM₂ : 0 < M₂) (T : (α → ℝ≥0∞) → α → ℝ≥0∞)
    (hmeas : ∀ w : α → ℝ≥0∞, Measurable w → Measurable (T w))
    (hadd : ∀ w₁ w₂ : α → ℝ≥0∞, Measurable w₁ → Measurable w₂ →
      T (w₁ + w₂) ≤ᵐ[μ] T w₁ + T w₂)
    (hstrong₂ : ∀ w : α → ℝ≥0∞, Measurable w →
      eLpNorm (T w) 2 μ ≤ ENNReal.ofReal M₂ * eLpNorm w 2 μ)
    (htop : ∀ w : α → ℝ≥0∞, Measurable w → ∀ c : ℝ≥0∞, (∀ x, w x ≤ c) → ∀ x, T w x ≤ c)
    {w : α → ℝ≥0∞} (hw : Measurable w) :
    eLpNorm (T w) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (((p / 2) * (1 / 4 : ℝ) ^ (1 - p / 2) / (p / 2 - 1) * (4 * M₂ ^ 2)) ^
        (1 / p)) * eLpNorm w (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hp2 : 1 < p / 2 := by linarith
  have hlint : ∫⁻ x, (T w x ^ (2 : ℝ)) ^ (p / 2) ∂μ ≤
      ENNReal.ofReal ((p / 2) * (1 / 4 : ℝ) ^ (1 - p / 2) / (p / 2 - 1)) *
        ENNReal.ofReal (4 * M₂ ^ 2) * ∫⁻ x, (w x ^ (2 : ℝ)) ^ (p / 2) ∂μ := by
    refine TauCeti.lintegral_rpow_le_of_mul_meas_ofReal_lt_le
      (hw.pow_const 2).aemeasurable ((hmeas w hw).pow_const 2).aemeasurable hp2
      (by norm_num : (0 : ℝ) < 1 / 4) fun s hs ↦ ?_
    set t : ℝ := Real.sqrt s
    have ht : 0 < t := Real.sqrt_pos.mpr hs
    have htsq : t ^ 2 = s := Real.sq_sqrt hs.le
    set S : Set α := {x | ENNReal.ofReal (t / 2) < w x}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hw
    set w₁ : α → ℝ≥0∞ := S.indicator w
    set w₂ : α → ℝ≥0∞ := Sᶜ.indicator w
    have hw₁_m : Measurable w₁ := hw.indicator hS
    have hw₂_m : Measurable w₂ := hw.indicator hS.compl
    have hsplit : w₁ + w₂ = w := Set.indicator_self_add_compl S w
    have hw₂_le : ∀ x, w₂ x ≤ ENNReal.ofReal (t / 2) := fun x ↦ by
      by_cases hx : x ∈ Sᶜ
      · simp only [w₂, Set.indicator_of_mem hx]; exact not_lt.mp hx
      · simp only [w₂, Set.indicator_of_notMem hx]; exact zero_le
    have hTw₂ : ∀ x, T w₂ x ≤ ENNReal.ofReal (t / 2) := htop w₂ hw₂_m _ hw₂_le
    have hsub : {x | ENNReal.ofReal s < T w x ^ (2 : ℝ)} ≤ᵐ[μ]
        {x | ENNReal.ofReal (t / 2) < T w₁ x} := by
      have hTw := hadd w₁ w₂ hw₁_m hw₂_m
      rw [hsplit] at hTw
      filter_upwards [hTw] with x hx hgt
      change ENNReal.ofReal s < T w x ^ (2 : ℝ) at hgt
      have hgt_t : ENNReal.ofReal t < T w x := by
        by_contra hle
        have hsq := ENNReal.rpow_le_rpow (not_lt.mp hle) (by norm_num : (0 : ℝ) ≤ 2)
        rw [ENNReal.ofReal_rpow_of_pos ht, Real.rpow_two, htsq] at hsq
        exact (hgt.trans_le hsq).false
      by_contra hle1
      have hsum : T w x ≤ ENNReal.ofReal t := by
        calc T w x ≤ T w₁ x + T w₂ x := hx
          _ ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) :=
              add_le_add (not_lt.mp hle1) (hTw₂ x)
          _ = ENNReal.ofReal t := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact (hgt_t.trans_le hsum).false
    have hL2 : ∫⁻ x, T w₁ x ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal (M₂ ^ 2) * ∫⁻ x, w₁ x ^ (2 : ℝ) ∂μ := by
      have h := hstrong₂ w₁ hw₁_m
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
          (hmeas w₁ hw₁_m).aestronglyMeasurable,
        eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hw₁_m.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat] at h
      simp only [eNorm_eq_self] at h
      have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_pos hM₂,
        Real.rpow_two, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at h2
      exact h2
    have hcheb : ENNReal.ofReal (s / 4) * μ {x | ENNReal.ofReal (t / 2) < T w₁ x} ≤
        ∫⁻ x, T w₁ x ^ (2 : ℝ) ∂μ := by
      have hsq : ENNReal.ofReal (s / 4) = ENNReal.ofReal (t / 2) ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.rpow_two, div_pow, htsq]; norm_num
      rw [hsq]
      calc ENNReal.ofReal (t / 2) ^ (2 : ℝ) * μ {x | ENNReal.ofReal (t / 2) < T w₁ x}
          ≤ ENNReal.ofReal (t / 2) ^ (2 : ℝ) *
              μ {x | ENNReal.ofReal (t / 2) ^ (2 : ℝ) ≤ T w₁ x ^ (2 : ℝ)} :=
            mul_le_mul_right
              (measure_mono fun x hx ↦ ENNReal.rpow_le_rpow (le_of_lt hx) (by norm_num)) _
        _ ≤ ∫⁻ x, T w₁ x ^ (2 : ℝ) ∂μ :=
            mul_meas_ge_le_lintegral₀ ((hmeas w₁ hw₁_m).pow_const 2).aemeasurable _
    have hset_eq : S = {x | ENNReal.ofReal (1 / 4 * s) < w x ^ (2 : ℝ)} := by
      ext x; simp only [S, mem_ofPred_eq]
      constructor
      · intro hx
        have h1 : ENNReal.ofReal (t / 2) ^ (2 : ℝ) < w x ^ (2 : ℝ) :=
          ENNReal.rpow_lt_rpow hx (by norm_num)
        rwa [ENNReal.ofReal_rpow_of_pos (by positivity), Real.rpow_two, div_pow, htsq,
          show s / 2 ^ 2 = 1 / 4 * s by ring] at h1
      · intro hx
        by_contra hle
        have h1 := ENNReal.rpow_le_rpow (not_lt.mp hle) (by norm_num : (0 : ℝ) ≤ 2)
        rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.rpow_two, div_pow, htsq,
          show s / 2 ^ 2 = 1 / 4 * s by ring] at h1
        exact (hx.trans_le h1).false
    have hw₁_int : ∫⁻ x, w₁ x ^ (2 : ℝ) ∂μ =
        ∫⁻ x in {x | ENNReal.ofReal (1 / 4 * s) < w x ^ (2 : ℝ)}, w x ^ (2 : ℝ) ∂μ := by
      rw [← hset_eq, ← lintegral_indicator hS]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S <;> simp [w₁, hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc ENNReal.ofReal s * μ {x | ENNReal.ofReal s < T w x ^ (2 : ℝ)}
        ≤ ENNReal.ofReal s * μ {x | ENNReal.ofReal (t / 2) < T w₁ x} :=
          mul_le_mul_right (measure_mono_ae hsub) _
      _ = ENNReal.ofReal 4 * (ENNReal.ofReal (s / 4) *
            μ {x | ENNReal.ofReal (t / 2) < T w₁ x}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), show (4 : ℝ) * (s / 4) = s by ring]
      _ ≤ ENNReal.ofReal 4 * (ENNReal.ofReal (M₂ ^ 2) * ∫⁻ x, w₁ x ^ (2 : ℝ) ∂μ) :=
          mul_le_mul_right (hcheb.trans hL2) _
      _ = ENNReal.ofReal (4 * M₂ ^ 2) *
            ∫⁻ x in {x | ENNReal.ofReal (1 / 4 * s) < w x ^ (2 : ℝ)}, w x ^ (2 : ℝ) ∂μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), hw₁_int]
  have hpow_simp : ∀ a : ℝ≥0∞, (a ^ (2 : ℝ)) ^ (p / 2) = a ^ p := fun a ↦ by
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
  simp_rw [hpow_simp] at hlint
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      (hmeas w hw).aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hw.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  have hpos_coeff : 0 < p / 2 * (1 / 4 : ℝ) ^ (1 - p / 2) / (p / 2 - 1) :=
    div_pos (mul_pos (by positivity) (by positivity)) (by linarith)
  calc (∫⁻ x, T w x ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal ((p / 2) * (1 / 4 : ℝ) ^ (1 - p / 2) / (p / 2 - 1) * (4 * M₂ ^ 2)) *
          ∫⁻ x, w x ^ p ∂μ) ^ (1 / p) := by
        rw [← ENNReal.ofReal_mul hpos_coeff.le] at hlint
        exact ENNReal.rpow_le_rpow hlint (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_pos (mul_pos hpos_coeff (by positivity))]

/-! ### 2. Gaussian Square-Function, $\mathbb{Z}$-LP, and Maximal Bounds -/

/-- Spatial $L^p$ square-function bound for consecutive differences of `anisoGaussAvg` along any
strictly increasing dyadic subsequence, for all $F \in L^p(\mathbb{R}^d)$ ($1 < p < \infty$). -/
theorem exists_anisoGaussAvg_diff_sq_le_memLp {d : ℕ}
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (M : ℕ) (ks : Fin (M + 1) → ℕ), StrictMono ks →
      ∀ F : (Fin d → ℝ) → ℂ, MemLp F p volume →
        eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M,
          ‖anisoGaussAvg d (ks m.succ) F x - anisoGaussAvg d (ks m.castSucc) F x‖ ^ 2))
          p volume ≤ (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨B, hB⟩ := exists_anisoGaussAvg_oscillation_jump_le d hp hpt
  refine ⟨2 * B, fun M ks hks F hFLp ↦ ?_⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hosc := (hB F hFLp).1
  set Fe : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦
    (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 % 2 = 0),
      ENNReal.ofReal ‖anisoGaussAvg d (ks m.succ) F x -
        anisoGaussAvg d (ks m.castSucc) F x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  set Fo : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦
    (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 % 2 = 1),
      ENNReal.ofReal ‖anisoGaussAvg d (ks m.succ) F x -
        anisoGaussAvg d (ks m.castSucc) F x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  have hmeas_g : ∀ k : ℕ, AEStronglyMeasurable (anisoGaussAvg d k F) volume := fun k ↦ by
    have hF_mk := hFLp.aestronglyMeasurable
    have hEq : anisoGaussAvg d k F =ᵐ[volume] anisoGaussAvg d k (hF_mk.mk F) := by
      have h1 : ∀ᵐ x : Fin d → ℝ ∂volume,
          anisoGaussAvgZ d (k : ℤ) F x = anisoGaussAvgZ d (k : ℤ) (hF_mk.mk F) x := by
        have hzero : volume {y : Fin d → ℝ | F y ≠ hF_mk.mk F y} = 0 := hF_mk.ae_eq_mk
        have hforall : ∀ x : Fin d → ℝ,
            (fun y : Fin d → ℝ ↦ F (x + y)) =ᵐ[volume] fun y ↦ hF_mk.mk F (x + y) := fun x ↦ by
          change volume {y : Fin d → ℝ | F (x + y) ≠ hF_mk.mk F (x + y)} = 0
          exact (measurePreserving_add_left volume x).quasiMeasurePreserving.preimage_null hzero
        filter_upwards with x
        change ∫ y : Fin d → ℝ, (anisoGaussKernelZ d (k : ℤ) y : ℂ) * F (x + y) =
          ∫ y : Fin d → ℝ, (anisoGaussKernelZ d (k : ℤ) y : ℂ) * hF_mk.mk F (x + y)
        refine integral_congr_ae ?_
        filter_upwards [hforall x] with y hy; rw [hy]
      filter_upwards [h1] with x hx
      rw [anisoGaussAvg_eq_anisoGaussAvgZ, anisoGaussAvg_eq_anisoGaussAvgZ, hx]
    exact (measurable_anisoGaussAvg d k hF_mk.stronglyMeasurable_mk.measurable).aestronglyMeasurable
      |>.congr hEq.symm
  have hFe_m : AEStronglyMeasurable Fe volume := by
    refine (Finset.aemeasurable_fun_sum _ fun m _ ↦ ?_).pow_const _ |>.aestronglyMeasurable
    exact (((hmeas_g (ks m.succ)).sub (hmeas_g (ks m.castSucc))).norm.aemeasurable.ennreal_ofReal)
      |>.pow_const _
  have hFo_m : AEStronglyMeasurable Fo volume := by
    refine (Finset.aemeasurable_fun_sum _ fun m _ ↦ ?_).pow_const _ |>.aestronglyMeasurable
    exact (((hmeas_g (ks m.succ)).sub (hmeas_g (ks m.castSucc))).norm.aemeasurable.ennreal_ofReal)
      |>.pow_const _
  have hFe_le : eLpNorm Fe p volume ≤ (B : ℝ≥0∞) * eLpNorm F p volume := by
    set Je : ℕ := (M + 1) / 2
    let seq : Fin (Je + 1) → ℕ := fun j ↦
      if hj : j.1 < Je then ks ⟨2 * j.1, by omega⟩ else ks (Fin.last M) + 1
    have hseq : StrictMono seq := fun i j hij ↦ by
      dsimp only [seq]
      by_cases hj : j.1 < Je
      · have hi : i.1 < Je := lt_trans hij hj
        simp only [hi, hj, ↓reduceDIte]
        exact hks (Fin.mk_lt_mk.mpr (by omega))
      · have hi : i.1 < Je := by omega
        simp only [hi, hj, ↓reduceDIte]
        exact Nat.lt_succ_of_le (hks.monotone (Fin.mk_le_mk.mpr (by omega)))
    have hpt : ∀ x : Fin d → ℝ,
        Fe x ≤ oscillationFunctional Set.univ Je seq (fun k ↦ anisoGaussAvg d k F) x := fun x ↦ by
      rw [oscillationFunctional_apply, oscillationOperator_def]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      let e : Fin Je → Fin M := fun j ↦ ⟨2 * j.1, by omega⟩
      have he_inj : Function.Injective e := fun a b h ↦ by
        have hv := congrArg Fin.val h; dsimp only [e] at hv; ext; omega
      have himg : Finset.univ.image e = Finset.univ.filter (fun m : Fin M ↦ m.1 % 2 = 0) := by
        ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩; simp [e]
        · intro hm; refine ⟨⟨m.1 / 2, by omega⟩, ?_⟩; ext; dsimp only [e]; omega
      rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ he_inj h)]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcast : seq j.castSucc = ks (e j).castSucc := by
        dsimp only [seq, e]; simp [j.2]
      have hlt_left : seq j.castSucc ≤ ks (e j).succ := by
        rw [hcast]; exact (hks (Fin.castSucc_lt_succ)).le
      have hlt_right : ks (e j).succ < seq j.succ := by
        dsimp only [seq, e]
        by_cases hj1 : j.1 + 1 < Je
        · simp only [Fin.val_succ, hj1, ↓reduceDIte]
          exact hks (Fin.mk_lt_mk.mpr (by omega))
        · simp only [Fin.val_succ, hj1, ↓reduceDIte]
          exact Nat.lt_succ_of_le (hks.monotone (Fin.mk_le_mk.mpr (by omega)))
      rw [← hcast]
      exact le_iSup_of_le (ks (e j).succ) <|
        le_iSup_of_le ⟨hlt_left, hlt_right, Set.mem_univ _⟩ le_rfl
    exact (eLpNorm_mono_eNorm hFe_m (fun x ↦ by simpa using hpt x)).trans (hosc Je seq hseq)
  have hFo_le : eLpNorm Fo p volume ≤ (B : ℝ≥0∞) * eLpNorm F p volume := by
    rcases Nat.eq_zero_or_pos (M / 2) with h0 | hJo
    · have hempty : Finset.univ.filter (fun m : Fin M ↦ m.1 % 2 = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro m _; omega
      have hFo0 : Fo = 0 := by
        ext x; simp [Fo, hempty]
      rw [hFo0, eLpNorm_zero]; exact zero_le
    · set Jo : ℕ := M / 2
      let seq : Fin (Jo + 1) → ℕ := fun j ↦
        if hj : j.1 < Jo then ks ⟨2 * j.1 + 1, by omega⟩ else ks (Fin.last M) + 1
      have hseq : StrictMono seq := fun i j hij ↦ by
        dsimp only [seq]
        by_cases hj : j.1 < Jo
        · have hi : i.1 < Jo := lt_trans hij hj
          simp only [hi, hj, ↓reduceDIte]
          exact hks (Fin.mk_lt_mk.mpr (by omega))
        · have hi : i.1 < Jo := by omega
          simp only [hi, hj, ↓reduceDIte]
          exact Nat.lt_succ_of_le (hks.monotone (Fin.mk_le_mk.mpr (by omega)))
      have hpt : ∀ x : Fin d → ℝ,
          Fo x ≤ oscillationFunctional Set.univ Jo seq (fun k ↦ anisoGaussAvg d k F) x := fun x ↦ by
        rw [oscillationFunctional_apply, oscillationOperator_def]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        let e : Fin Jo → Fin M := fun j ↦ ⟨2 * j.1 + 1, by omega⟩
        have he_inj : Function.Injective e := fun a b h ↦ by
          have hv := congrArg Fin.val h; dsimp only [e] at hv; ext; omega
        have himg : Finset.univ.image e = Finset.univ.filter (fun m : Fin M ↦ m.1 % 2 = 1) := by
          ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨j, rfl⟩; simp [e]
          · intro hm; refine ⟨⟨m.1 / 2, by omega⟩, ?_⟩; ext; dsimp only [e]; omega
        rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ he_inj h)]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hcast : seq j.castSucc = ks (e j).castSucc := by
          dsimp only [seq, e]; simp [j.2]
        have hlt_left : seq j.castSucc ≤ ks (e j).succ := by
          rw [hcast]; exact (hks (Fin.castSucc_lt_succ)).le
        have hlt_right : ks (e j).succ < seq j.succ := by
          dsimp only [seq, e]
          by_cases hj1 : j.1 + 1 < Jo
          · simp only [Fin.val_succ, hj1, ↓reduceDIte]
            exact hks (Fin.mk_lt_mk.mpr (by omega))
          · simp only [Fin.val_succ, hj1, ↓reduceDIte]
            exact Nat.lt_succ_of_le (hks.monotone (Fin.mk_le_mk.mpr (by omega)))
        rw [← hcast]
        exact le_iSup_of_le (ks (e j).succ) <|
          le_iSup_of_le ⟨hlt_left, hlt_right, Set.mem_univ _⟩ le_rfl
      exact (eLpNorm_mono_eNorm hFo_m (fun x ↦ by simpa using hpt x)).trans (hosc Jo seq hseq)
  have hsplit_pt : ∀ x : Fin d → ℝ,
      ‖Real.sqrt (∑ m : Fin M,
        ‖anisoGaussAvg d (ks m.succ) F x - anisoGaussAvg d (ks m.castSucc) F x‖ ^ 2)‖ₑ ≤
      Fe x + Fo x := fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    have hterm : ∀ m : Fin M,
        ENNReal.ofReal (‖anisoGaussAvg d (ks m.succ) F x -
            anisoGaussAvg d (ks m.castSucc) F x‖ ^ 2) =
          ENNReal.ofReal ‖anisoGaussAvg d (ks m.succ) F x -
            anisoGaussAvg d (ks m.castSucc) F x‖ ^ (2 : ℝ) := fun m ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
    simp_rw [hterm]
    have hpart : (∑ m : Fin M, ENNReal.ofReal ‖anisoGaussAvg d (ks m.succ) F x -
          anisoGaussAvg d (ks m.castSucc) F x‖ ^ (2 : ℝ)) =
        (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 % 2 = 0),
          ENNReal.ofReal ‖anisoGaussAvg d (ks m.succ) F x -
            anisoGaussAvg d (ks m.castSucc) F x‖ ^ (2 : ℝ)) +
        (∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 % 2 = 1),
          ENNReal.ofReal ‖anisoGaussAvg d (ks m.succ) F x -
            anisoGaussAvg d (ks m.castSucc) F x‖ ^ (2 : ℝ)) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun m : Fin M ↦ m.1 % 2 = 0)
        (fun m : Fin M ↦ ENNReal.ofReal ‖anisoGaussAvg d (ks m.succ) F x -
          anisoGaussAvg d (ks m.castSucc) F x‖ ^ (2 : ℝ))).symm
      rw [h1]; congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hpart]
    exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
  have hlhs_m : AEStronglyMeasurable (fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
      ‖anisoGaussAvg d (ks m.succ) F x - anisoGaussAvg d (ks m.castSucc) F x‖ ^ 2)) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun (m : Fin M) _ ↦
        ((hmeas_g (ks m.succ)).sub (hmeas_g (ks m.castSucc))).norm.pow 2)
  calc eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M,
          ‖anisoGaussAvg d (ks m.succ) F x - anisoGaussAvg d (ks m.castSucc) F x‖ ^ 2)) p volume
      ≤ eLpNorm (Fe + Fo) p volume :=
        eLpNorm_mono_eNorm hlhs_m (fun x ↦ by simpa using hsplit_pt x)
    _ ≤ eLpNorm Fe p volume + eLpNorm Fo p volume := eLpNorm_add_le hp.le
    _ ≤ (B : ℝ≥0∞) * eLpNorm F p volume + (B : ℝ≥0∞) * eLpNorm F p volume :=
        add_le_add hFe_le hFo_le
    _ = ((2 * B : ℝ≥0) : ℝ≥0∞) * eLpNorm F p volume := by
        push_cast; ring

/-- Uniform $L^p$ square-function bound for consecutive differences of
anisotropic Gaussian multipliers `anisoGaussMult d k` along any strictly increasing dyadic
subsequence, for all $1 < p < \infty$. -/
theorem exists_anisoGaussAvg_diff_sq_le {d : ℕ}
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (M : ℕ) (ks : Fin (M + 1) → ℕ), StrictMono ks →
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
        eLpNorm (fun x ↦ Real.sqrt (∑ m : Fin M,
          ‖contMult (fun ξ ↦ anisoGaussMult d (ks m.succ) ξ -
            anisoGaussMult d (ks m.castSucc) ξ) F x‖ ^ 2)) p volume ≤
          (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨C, hC⟩ := exists_anisoGaussAvg_diff_sq_le_memLp hp hpt
  refine ⟨C, fun M ks hks F hF_cont hF_int hF_four ↦ ?_⟩
  have hFLp : MemLp F p volume :=
    memLp_of_continuous_integrable_fourier hF_cont hF_int hF_four hp.le
  have hEq : (fun x : Fin d → ℝ ↦ Real.sqrt (∑ m : Fin M,
      ‖contMult (fun ξ ↦ anisoGaussMult d (ks m.succ) ξ -
        anisoGaussMult d (ks m.castSucc) ξ) F x‖ ^ 2)) =
      fun x ↦ Real.sqrt (∑ m : Fin M,
        ‖anisoGaussAvg d (ks m.succ) F x - anisoGaussAvg d (ks m.castSucc) F x‖ ^ 2) := by
    ext x
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_sub : contMult (fun ξ ↦ anisoGaussMult d (ks m.succ) ξ -
        anisoGaussMult d (ks m.castSucc) ξ) F x =
        contMult (anisoGaussMult d (ks m.succ)) F x -
          contMult (anisoGaussMult d (ks m.castSucc)) F x := by
      have hint_k : ∀ k : ℕ, Integrable (fun ξ : Fin d → ℝ ↦
          anisoGaussMult d k ξ * contFourier F ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)))
          volume := fun k ↦ by
        refine hF_four.norm.mono ?_ (ae_of_all _ fun ξ ↦ ?_)
        · have hmk : Continuous (anisoGaussMult d k) := by
            have heq : anisoGaussMult d k = anisoGaussMultZ d (k : ℤ) := by
              ext η; exact anisoGaussMult_eq_anisoGaussMultZ d k η
            rw [heq]
            change Continuous fun η : Fin d → ℝ ↦
              (Real.exp (-Real.pi * ∑ j : Fin d, (anisoScaleZ j (k : ℤ) * η j) ^ 2) : ℂ)
            fun_prop
          exact ((hmk.mul (continuous_contFourier hF_int)).mul (by fun_prop)).aestronglyMeasurable
        · rw [norm_mul, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
            norm_exp_pi_I_sum 2 x ξ, mul_one, Real.norm_of_nonneg (norm_nonneg _)]
          refine mul_le_of_le_one_left (norm_nonneg _) ?_
          rw [anisoGaussMult_eq_anisoGaussMultZ]
          change ‖(Real.exp (-Real.pi * ∑ j : Fin d, (anisoScaleZ j (k : ℤ) * ξ j) ^ 2) : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          have : 0 ≤ Real.pi * ∑ j : Fin d, (anisoScaleZ j (k : ℤ) * ξ j) ^ 2 :=
            mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          linarith
      change ∫ ξ : Fin d → ℝ, (anisoGaussMult d (ks m.succ) ξ -
          anisoGaussMult d (ks m.castSucc) ξ) * contFourier F ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) = _
      have hrew : (fun ξ : Fin d → ℝ ↦ (anisoGaussMult d (ks m.succ) ξ -
            anisoGaussMult d (ks m.castSucc) ξ) * contFourier F ξ *
            Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ))) =
          fun ξ ↦ anisoGaussMult d (ks m.succ) ξ * contFourier F ξ *
              Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) -
            anisoGaussMult d (ks m.castSucc) ξ * contFourier F ξ *
              Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) := by
        ext ξ; ring
      rw [hrew, integral_sub (hint_k _) (hint_k _)]; rfl
    rw [hm_sub, contMult_anisoGaussMult_eq_anisoGaussAvg hF_int,
      contMult_anisoGaussMult_eq_anisoGaussAvg hF_int]
  rw [hEq]
  exact hC M ks hks F hFLp

/-- $\mathbb{Z}$-indexed anisotropic Gaussian Littlewood–Paley square-function bound for any
finite index set $S \subset \mathbb{Z}$, valid for all $1 < p < \infty$ and all $F \in L^p$. -/
theorem exists_gaussDiff_sq_le {d : ℕ}
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (S : Finset ℤ) (F : (Fin d → ℝ) → ℂ), Measurable F → MemLp F p volume →
      eLpNorm (fun x ↦ Real.sqrt (∑ j ∈ S, ‖gaussDiff d j F x‖ ^ 2)) p volume ≤
        (C : ℝ≥0∞) * eLpNorm F p volume := by
  obtain ⟨C, hC⟩ := exists_anisoGaussAvg_diff_sq_le_memLp hp hpt
  refine ⟨C, fun S F hF hFLp ↦ ?_⟩
  set R : ℕ := S.sup (fun j ↦ j.natAbs)
  set r : ℤ := -((R + 1 : ℕ) : ℤ)
  set M : ℕ := 2 * R + 1
  let G : (Fin d → ℝ) → ℂ := fun u ↦ F (anisoDil d r u)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hdil_meas : Measurable (anisoDil d r) :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j)
  have hG_m : Measurable G := hF.comp hdil_meas
  have hscale_eq : ∀ {g : (Fin d → ℝ) → ℝ≥0∞}, Measurable g →
      (∫⁻ x : Fin d → ℝ, g (anisoDil d r x) ^ p.toReal) ^ (1 / p.toReal) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(r * (anisoDim d : ℤ)))) ^ (1 / p.toReal) *
          (∫⁻ y : Fin d → ℝ, g y ^ p.toReal) ^ (1 / p.toReal) := fun {g} hg ↦ by
    rw [lintegral_comp_anisoDil d r (hg.pow_const p.toReal),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hGLp : MemLp G p volume := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' hp0 hpt hG_m.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    change (∫⁻ x : Fin d → ℝ, ‖F (anisoDil d r x)‖ₑ ^ p.toReal) ^ (1 / p.toReal) < ⊤
    rw [hscale_eq hF.eNorm]
    have hlt := hFLp.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hF.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm] at hlt
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) hlt
  let ks : Fin (M + 1) → ℕ := fun i ↦ i.1
  have hks : StrictMono ks := fun _ _ h ↦ h
  have hbound_G := hC M ks hks G hGLp
  have hpt_u : ∀ u : Fin d → ℝ,
      Real.sqrt (∑ j ∈ S, ‖gaussDiff d j F (anisoDil d r u)‖ ^ 2) ≤
        Real.sqrt (∑ m : Fin M,
          ‖anisoGaussAvg d (ks m.succ) G u - anisoGaussAvg d (ks m.castSucc) G u‖ ^ 2) := by
    intro u
    refine Real.sqrt_le_sqrt ?_
    let φ : ℤ → Fin M := fun j ↦
      if hj : j ∈ S then ⟨(j + (R : ℤ)).toNat, by
        have hle : j.natAbs ≤ R := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hj
        omega⟩ else ⟨0, by omega⟩
    have hφ_inj : Set.InjOn φ S := fun a ha b hb hab ↦ by
      have ha' : a ∈ S := ha
      have hb' : b ∈ S := hb
      have haR : a.natAbs ≤ R := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) ha'
      have hbR : b.natAbs ≤ R := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hb'
      have hval := congrArg Fin.val hab
      simp only [φ, ha', hb', ↓reduceDIte] at hval
      omega
    calc ∑ j ∈ S, ‖gaussDiff d j F (anisoDil d r u)‖ ^ 2
        = ∑ j ∈ S, ‖anisoGaussAvg d (ks (φ j).succ) G u -
            anisoGaussAvg d (ks (φ j).castSucc) G u‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjR : j.natAbs ≤ R := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hj
          have h0 : ((ks (φ j).castSucc : ℕ) : ℤ) + r = j - 1 := by
            simp only [ks, φ, hj, ↓reduceDIte, Fin.val_castSucc, r]; omega
          have h1 : ((ks (φ j).succ : ℕ) : ℤ) + r = j := by
            simp only [ks, φ, hj, ↓reduceDIte, Fin.val_succ, r]; omega
          rw [gaussDiff_apply, anisoGaussAvg_eq_anisoGaussAvgZ, anisoGaussAvg_eq_anisoGaussAvgZ,
            ← anisoGaussAvgZ_comp_anisoDil d _ r F u, ← anisoGaussAvgZ_comp_anisoDil d _ r F u,
            h0, h1, norm_sub_rev]
      _ = ∑ m ∈ S.image φ,
            ‖anisoGaussAvg d (ks m.succ) G u - anisoGaussAvg d (ks m.castSucc) G u‖ ^ 2 :=
          (Finset.sum_image (f := fun m : Fin M ↦
            ‖anisoGaussAvg d (ks m.succ) G u - anisoGaussAvg d (ks m.castSucc) G u‖ ^ 2)
            hφ_inj).symm
      _ ≤ ∑ m : Fin M,
            ‖anisoGaussAvg d (ks m.succ) G u - anisoGaussAvg d (ks m.castSucc) G u‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hmeas_S : Measurable fun x : Fin d → ℝ ↦ Real.sqrt (∑ j ∈ S, ‖gaussDiff d j F x‖ ^ 2) := by
    simp_rw [gaussDiff_apply]
    refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ ↦ ?_)
    exact (((measurable_anisoGaussAvgZ d (j - 1) hF).sub
      (measurable_anisoGaussAvgZ d j hF)).norm).pow_const 2
  have hm_comp : Measurable fun u : Fin d → ℝ ↦
      Real.sqrt (∑ j ∈ S, ‖gaussDiff d j F (anisoDil d r u)‖ ^ 2) := hmeas_S.comp hdil_meas
  have hG_lhs : eLpNorm (fun u ↦ Real.sqrt (∑ j ∈ S, ‖gaussDiff d j F (anisoDil d r u)‖ ^ 2))
      p volume ≤ (C : ℝ≥0∞) * eLpNorm G p volume := by
    refine (eLpNorm_mono_eNorm hm_comp.aestronglyMeasurable fun u ↦ ?_).trans hbound_G
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hpt_u u)
  rw [eLpNorm_eq_eLpNorm' hp0 hpt hm_comp.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp0 hpt hG_m.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm] at hG_lhs
  change (∫⁻ u, ‖Real.sqrt (∑ j ∈ S, ‖gaussDiff d j F (anisoDil d r u)‖ ^ 2)‖ₑ ^ p.toReal) ^
      (1 / p.toReal) ≤
    (C : ℝ≥0∞) * (∫⁻ u, ‖F (anisoDil d r u)‖ₑ ^ p.toReal) ^ (1 / p.toReal) at hG_lhs
  rw [hscale_eq hmeas_S.eNorm, hscale_eq hF.eNorm] at hG_lhs
  set sc : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(r * (anisoDim d : ℤ)))) ^ (1 / p.toReal)
  have hsc0 : sc ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
    ENNReal.ofReal_ne_top).ne'
  have hsc_top : sc ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  rw [mul_left_comm] at hG_lhs
  have hcancel := (ENNReal.mul_le_mul_iff_right hsc0 hsc_top).mp hG_lhs
  rw [eLpNorm_eq_eLpNorm' hp0 hpt hmeas_S.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp0 hpt hF.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
  exact hcancel

/-- Uniform $L^p$ bound for the anisotropic Gaussian maximal operator `anisoGaussMaximal d`
for every $1 < p < \infty$, deduced via weak-type $r$-variation ($r = 3$) and Marcinkiewicz
interpolation from `exists_anisoGaussAvg_oscillation_jump_le`. -/
theorem exists_anisoGaussMaximal_le {d : ℕ}
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ w : (Fin d → ℝ) → ℝ≥0∞, Measurable w →
      eLpNorm (anisoGaussMaximal d w) p volume ≤ (C : ℝ≥0∞) * eLpNorm w p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp
  have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpt).symm
  set p₀ : ℝ := (1 + p.toReal) / 2
  set p₁ : ℝ := p.toReal + 1
  have hp₀_gt1 : 1 < p₀ := by dsimp only [p₀]; linarith
  have hlt₀ : p₀ < p.toReal := by dsimp only [p₀]; linarith
  have hlt₁ : p.toReal < p₁ := by dsimp only [p₁]; linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hp₁_pos : 0 < p₁ := by linarith
  obtain ⟨B₀, hB₀⟩ := exists_anisoGaussAvg_oscillation_jump_le d
    (ENNReal.one_lt_ofReal.mpr hp₀_gt1) ENNReal.ofReal_ne_top
  obtain ⟨B₁, hB₁⟩ := exists_anisoGaussAvg_oscillation_jump_le d
    (ENNReal.one_lt_ofReal.mpr (by linarith : 1 < p₁)) ENNReal.ofReal_ne_top
  let V : ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℝ≥0∞ :=
    fun f ↦ rVariationFunctional Set.univ 3 (fun k ↦ anisoGaussAvg d k f)
  have hV_meas : ∀ g : (Fin d → ℝ) → ℂ, Measurable g → Measurable (V g) := fun g hg ↦
    measurable_rVariationFunctional Set.univ 3 fun k _ ↦ measurable_anisoGaussAvg d k hg
  have hV_add : ∀ g₁ g₂ : (Fin d → ℝ) → ℂ, Measurable g₁ → Measurable g₂ →
      MemLp g₁ (ENNReal.ofReal p₀) volume → MemLp g₂ (ENNReal.ofReal p₁) volume →
      V (g₁ + g₂) ≤ᵐ[volume] V g₁ + V g₂ := fun g₁ g₂ hg₁ hg₂ hg₁Lp hg₂Lp ↦ by
    have hae : ∀ k : ℕ, anisoGaussAvg d k (g₁ + g₂) =ᵐ[volume]
        anisoGaussAvg d k g₁ + anisoGaussAvg d k g₂ := fun k ↦ by
      have h := anisoGaussAvgZ_add_ae_of_memLp d (k : ℤ)
        (ENNReal.one_lt_ofReal.mpr hp₀_gt1).le ENNReal.ofReal_ne_top
        (ENNReal.one_lt_ofReal.mpr (by linarith : 1 < p₁)).le ENNReal.ofReal_ne_top
        hg₁ hg₂ hg₁Lp hg₂Lp
      filter_upwards [h] with x hx
      simpa only [anisoGaussAvg_eq_anisoGaussAvgZ, Pi.add_apply] using hx
    filter_upwards [ae_all_iff.mpr hae] with x hx
    have hfun : (fun k ↦ anisoGaussAvg d k (g₁ + g₂) x) =
        (fun k ↦ anisoGaussAvg d k g₁ x) + (fun k ↦ anisoGaussAvg d k g₂ x) := by
      ext k; exact hx k
    change rVariationSeminorm Set.univ 3 (fun k ↦ anisoGaussAvg d k (g₁ + g₂) x) ≤
      rVariationSeminorm Set.univ 3 (fun k ↦ anisoGaussAvg d k g₁ x) +
        rVariationSeminorm Set.univ 3 (fun k ↦ anisoGaussAvg d k g₂ x)
    rw [hfun]
    exact rVariationSeminorm_add_le Set.univ (by norm_num) _ _
  have hweak_of : ∀ {q : ℝ} (hq : 0 < q) (B : ℝ≥0),
      (∀ g : (Fin d → ℝ) → ℂ, MemLp g (ENNReal.ofReal q) volume → ∀ lam : ℝ, 0 < lam →
        eLpNorm (fun x ↦ ENNReal.ofReal lam *
          ((jumpCountingFunctional Set.univ lam (fun k ↦ anisoGaussAvg d k g) x).toENNReal) ^
            (1 / 2 : ℝ)) (ENNReal.ofReal q) volume ≤
          (B : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) volume) →
      ∀ g : (Fin d → ℝ) → ℂ, Measurable g → MemLp g (ENNReal.ofReal q) volume → ∀ s : ℝ≥0∞,
        s ^ q * volume {x | s < V g x} ≤
          weakTypeJumpConst q 3 * ((B : ℝ≥0∞) ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q := by
    intro q hq B hj g hg hgLp s
    have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
    refine weak_type_rVariation_of_jump_bound Set.univ hq (by norm_num : (2 : ℝ) < 3)
      (fun k ↦ anisoGaussAvg d k g) (fun k _ ↦ measurable_anisoGaussAvg d k hg)
      (fun lam hlam ↦ ?_) s
    have h1 := hj g hgLp lam hlam
    have hjm : Measurable fun x ↦ ENNReal.ofReal lam *
        ((jumpCountingFunctional Set.univ lam (fun k ↦ anisoGaussAvg d k g) x).toENNReal) ^
          (1 / 2 : ℝ) :=
      measurable_const.mul (((measurable_of_countable ENat.toENNReal).comp
        (measurable_jumpCountingFunctional Set.univ lam fun k _ ↦
          measurable_anisoGaussAvg d k hg)).pow_const _)
    rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hjm.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq.le] at h1
    simp only [eNorm_eq_self] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hq.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at h2
  set M_tot : ℝ≥0∞ :=
    ENNReal.ofReal (p.toReal * (1 : ℝ) ^ (p₀ - p.toReal) / (p.toReal - p₀)) *
      (ENNReal.ofReal ((2 : ℝ) ^ p₀) * (weakTypeJumpConst p₀ 3 * ((B₀ : ℝ≥0∞) ^ p₀))) +
    ENNReal.ofReal (p.toReal * (1 : ℝ) ^ (p₁ - p.toReal) / (p₁ - p.toReal)) *
      (ENNReal.ofReal ((2 : ℝ) ^ p₁) * (weakTypeJumpConst p₁ 3 * ((B₁ : ℝ≥0∞) ^ p₁)))
  have hM_ne : M_tot ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (weakTypeJumpConst_ne_top p₀ 3)
        (ENNReal.rpow_ne_top_of_nonneg hp₀_pos.le ENNReal.coe_ne_top))),
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (weakTypeJumpConst_ne_top p₁ 3)
        (ENNReal.rpow_ne_top_of_nonneg hp₁_pos.le ENNReal.coe_ne_top)))⟩
  set C_var : ℝ≥0 := (M_tot ^ (1 / p.toReal)).toNNReal
  have hC_var_eq : (C_var : ℝ≥0∞) = M_tot ^ (1 / p.toReal) :=
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity) hM_ne)
  refine ⟨1 + C_var, fun w hw ↦ ?_⟩
  rcases eq_or_ne (eLpNorm w p volume) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (by simp)]; exact le_top
  let f : (Fin d → ℝ) → ℂ := fun x ↦ ((w x).toReal : ℂ)
  have hf_m : Measurable f := Complex.continuous_ofReal.measurable.comp hw.ennreal_toReal
  have hwf_ae : ∀ᵐ x : Fin d → ℝ ∂volume, w x ≠ ⊤ := by
    have hlt : ∫⁻ x : Fin d → ℝ, w x ^ p.toReal < ⊤ := by
      have h1 : eLpNorm w p volume < ⊤ := lt_top_iff_ne_top.mpr hfin
      rw [eLpNorm_eq_eLpNorm' hp0 hpt hw.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm] at h1
      simpa only [eNorm_eq_self] using (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp h1
    filter_upwards [ae_lt_top (hw.pow_const p.toReal) hlt.ne] with x hx
    intro hxt
    rw [hxt, ENNReal.top_rpow_of_pos (by linarith)] at hx
    exact lt_irrefl ⊤ hx
  have hf_norm_ae : ∀ᵐ x : Fin d → ℝ ∂volume, ‖f x‖ₑ = w x := by
    filter_upwards [hwf_ae] with x hx
    simp [f, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx]
  have hf_eLp : eLpNorm f p volume = eLpNorm w p volume := by
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hf_m.aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' hp0 hpt hw.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hf_norm_ae] with x hx; simp [hx]
  have hf_Lp : MemLp f (ENNReal.ofReal p.toReal) volume := by
    rw [← hp_eq, memLp_iff, hf_eLp]; exact lt_top_iff_ne_top.mpr hfin
  have hV_bd : eLpNorm (V f) p volume ≤ (C_var : ℝ≥0∞) * eLpNorm f p volume := by
    have hlint := lintegral_rpow_le_interp_weak_type hp₀_pos hlt₀ hlt₁ one_pos V hV_meas hV_add
      (hweak_of hp₀_pos B₀ fun g hg ↦ (hB₀ g hg).2.1)
      (hweak_of hp₁_pos B₁ fun g hg ↦ (hB₁ g hg).2.1) hf_m hf_Lp
    rw [eLpNorm_eq_eLpNorm' hp0 hpt (hV_meas f hf_m).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' hp0 hpt hf_m.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, hC_var_eq]
    simp only [eNorm_eq_self]
    calc (∫⁻ x, V f x ^ p.toReal) ^ (1 / p.toReal)
        ≤ (M_tot * ∫⁻ x, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = M_tot ^ (1 / p.toReal) * (∫⁻ x, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  have hmax_ae : anisoGaussMaximal d w ≤ᵐ[volume] maximalSupFunctional Set.univ
      (fun k ↦ anisoGaussAvg d k f) := by
    have hk_ae : ∀ k : ℕ, ∀ᵐ x : Fin d → ℝ ∂volume,
        ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernel d k y) * w (x + y) =
          ENNReal.ofReal ‖anisoGaussAvg d k f x‖ := fun k ↦ by
      have hint := integrable_anisoGaussKernelZ_mul_shift_ae d (k : ℤ) hp.le hpt hf_m
        (hp_eq ▸ hf_Lp)
      filter_upwards [hint] with x hx
      have hsh_ae : ∀ᵐ y : Fin d → ℝ ∂volume, w (x + y) ≠ ⊤ := by
        have hzero : volume {u : Fin d → ℝ | ¬ w u ≠ ⊤} = 0 := hwf_ae
        change volume {y : Fin d → ℝ | ¬ w (x + y) ≠ ⊤} = 0
        exact (measurePreserving_add_left volume x).quasiMeasurePreserving.preimage_null hzero
      have hnonneg : ∀ y : Fin d → ℝ,
          0 ≤ anisoGaussKernelZ d (k : ℤ) y * (w (x + y)).toReal := fun y ↦
        mul_nonneg (anisoGaussKernelZ_nonneg d (k : ℤ) y) ENNReal.toReal_nonneg
      have hint_real : Integrable (fun y : Fin d → ℝ ↦
          anisoGaussKernelZ d (k : ℤ) y * (w (x + y)).toReal) volume := by
        have hre := hx.re
        refine hre.congr (ae_of_all _ fun y ↦ ?_)
        simp [f, ← Complex.ofReal_mul]
      rw [anisoGaussAvg_eq_anisoGaussAvgZ]
      have hAvg_real : anisoGaussAvgZ d (k : ℤ) f x =
          ((∫ y : Fin d → ℝ, anisoGaussKernelZ d (k : ℤ) y * (w (x + y)).toReal : ℝ) : ℂ) := by
        change ∫ y : Fin d → ℝ, (anisoGaussKernelZ d (k : ℤ) y : ℂ) * ((w (x + y)).toReal : ℂ) = _
        simp_rw [← Complex.ofReal_mul]
        exact integral_ofReal
      rw [hAvg_real, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hnonneg),
        ofReal_integral_eq_lintegral_ofReal hint_real (ae_of_all _ hnonneg)]
      refine lintegral_congr_ae ?_
      filter_upwards [hsh_ae] with y hy
      rw [anisoGaussKernel_eq_anisoGaussKernelZ,
        ENNReal.ofReal_mul (anisoGaussKernelZ_nonneg d (k : ℤ) y), ENNReal.ofReal_toReal hy]
    filter_upwards [ae_all_iff.mpr hk_ae] with x hx
    rw [anisoGaussMaximal_apply, maximalSupFunctional_apply, maximalSupSeminorm_def]
    refine iSup_le fun k ↦ ?_
    rw [hx k]
    exact le_iSup_of_le k <| le_iSup_of_le (Set.mem_univ k) le_rfl
  have hmax_le : eLpNorm (maximalSupFunctional Set.univ (fun k ↦ anisoGaussAvg d k f)) p volume ≤
      eLpNorm (anisoGaussAvg d 0 f) p volume + eLpNorm (V f) p volume := by
    have h := eLpNorm_maximalSupFunctional_le volume Set.univ (by linarith : 0 < p.toReal)
      (by norm_num : (1 : ℝ) ≤ 3) (fun k _ ↦ measurable_anisoGaussAvg d k hf_m) (Set.mem_univ 0)
    rw [← hp_eq] at h
    have hmax0 : max (0 : ℝ) (1 / p.toReal - 1) = 0 :=
      max_eq_left (by linarith [div_le_one_of_le₀ hpr.le (by linarith : 0 ≤ p.toReal)])
    rwa [hmax0, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
  have h0_le : eLpNorm (anisoGaussAvg d 0 f) p volume ≤ eLpNorm f p volume := by
    have hEq : anisoGaussAvg d 0 f = anisoGaussAvgZ d 0 f := by
      ext x; exact anisoGaussAvg_eq_anisoGaussAvgZ d 0 f x
    rw [hEq]; exact eLpNorm_anisoGaussAvgZ_le d 0 hp.le hpt hf_m
  calc eLpNorm (anisoGaussMaximal d w) p volume
      ≤ eLpNorm (maximalSupFunctional Set.univ (fun k ↦ anisoGaussAvg d k f)) p volume :=
        eLpNorm_mono_eNorm_ae (measurable_anisoGaussMaximal d hw).aestronglyMeasurable
          (hmax_ae.mono fun x hx ↦ by simpa using hx)
    _ ≤ eLpNorm (anisoGaussAvg d 0 f) p volume + eLpNorm (V f) p volume := hmax_le
    _ ≤ eLpNorm f p volume + (C_var : ℝ≥0∞) * eLpNorm f p volume := add_le_add h0_le hV_bd
    _ = ((1 + C_var : ℝ≥0) : ℝ≥0∞) * eLpNorm w p volume := by
        rw [hf_eLp]; push_cast; ring

end

end PaperLib.Dynamics.NilfactorGowers
