/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejGPT

import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Kołodziej $L^p$–$L^\infty$ Reduction from Smooth Yau Existence

This module proves Kołodziej's $L^p$–$L^\infty$ existence, uniqueness, and uniform oscillation
theorem conditional on Yau's smooth Calabi–Yau existence (`SmoothYauHyp`):

* `TauCeti.SmoothTwoForm.IsKahler.exists_smooth_pos_approx_of_memLp`: approximation of a
  normalized nonnegative `L^p` density (`1 < p < ∞`) by strictly positive smooth normalized
  densities in `L^p`.
* `TauCeti.SmoothTwoForm.IsKahler.continuous_fullMass_unique`: uniqueness of normalized
  continuous full-mass Monge–Ampère solutions via Dini's theorem, Błocki $L^2$ stability, and
  full support of `kahlerVolMeasure`.
* `TauCeti.SmoothTwoForm.IsKahler.kolodziej_lp_linfty_of_smooth_yau`: complete reduction of
  Kołodziej's $L^p$–$L^\infty$ existence, uniqueness, and oscillation estimate to `SmoothYauHyp`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothTwoForm.IsKahler

section ReductionHelpers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Unfolded decreasing-smooth-approximation predicate for a continuous potential `u : C(M, ℝ)`
and a Borel measure `ν` on `M` (matching `IsFullMassMASolution` without importing
`GuedjZeriahi`). -/
def IsContinuousFullMassSolution [LindelofSpace M] (hσ : σ.IsKahler E)
    (u : C(M, ℝ)) (ν : Measure M) : Prop :=
  ν Set.univ = hσ.kahlerVolMeasure Set.univ ∧
    ∃ (φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hφ : ∀ k, (σ.perturbedForm (φ k)).IsKahler E),
      (∀ k x, φ (k + 1) x ≤ φ k x) ∧
      (∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x : EReal))) ∧
      ∀ h : C(M, ℝ),
        Tendsto (fun k ↦ ∫ x, h x ∂(hφ k).kahlerVolMeasure) atTop (𝓝 (∫ x, h x ∂ν))

/-- `L¹` control by `L^p` on a finite measure space for `1 ≤ p`. -/
private theorem integral_abs_le_of_eLpNorm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp1 : 1 ≤ p) {h : X → ℝ} (hh : Integrable h μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnorm : eLpNorm h p μ ≤ ENNReal.ofReal δ) :
    ∫ x, |h x| ∂μ ≤ δ * (μ Set.univ).toReal ^ (1 - 1 / p.toReal) := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hh.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hh] at h1
  have h1' : (1 : ℝ≥0∞).toReal = 1 := by simp
  rw [h1', div_one] at h1
  have h2 : ENNReal.ofReal (∫ x, ‖h x‖ ∂μ) ≤
      ENNReal.ofReal δ * μ Set.univ ^ (1 - 1 / p.toReal) :=
    h1.trans (mul_le_mul_left hnorm _)
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
    by_cases htop : p = ⊤
    · subst htop; simp
    · have hp1' : 1 ≤ p.toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).mpr hp1
      have hle : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1' (by linarith)
      linarith
  have h3 : μ Set.univ ^ (1 - 1 / p.toReal) =
      ENNReal.ofReal ((μ Set.univ).toReal ^ (1 - 1 / p.toReal)) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hexp_nn]
  rw [h3, ← ENNReal.ofReal_mul hδ] at h2
  have h4 := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hδ (Real.rpow_nonneg ENNReal.toReal_nonneg _))).mp h2
  simpa only [Real.norm_eq_abs] using h4

/-- Approximation of a normalized nonnegative `L^p` density (`1 < p < ∞`) on a compact Hausdorff
nonempty Kähler manifold by strictly positive smooth densities of the same total integral. -/
theorem exists_smooth_pos_approx_of_memLp [BorelSpace M] [T2Space M] [CompactSpace M]
    [Nonempty M] (hσ : σ.IsKahler E) {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {f : M → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_lp : MemLp f p hσ.kahlerVolMeasure)
    (hf_mass : ∫⁻ x, ENNReal.ofReal (f x) ∂hσ.kahlerVolMeasure = hσ.kahlerVolMeasure Set.univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, 0 < g x) ∧
      (∫ x, g x ∂hσ.kahlerVolMeasure = (hσ.kahlerVolMeasure Set.univ).toReal) ∧
      eLpNorm (fun x ↦ g x - f x) p hσ.kahlerVolMeasure ≤ ENNReal.ofReal δ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  set μ := hσ.kahlerVolMeasure
  have _ : IsFiniteMeasure μ := hσ.isFiniteMeasure_kahlerVolMeasure
  let _ : μ.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
  set V : ℝ := (μ Set.univ).toReal
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos hσ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μ Set.univ)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set pr : ℝ := p.toReal
  have hpr1 : 1 < pr := by
    simpa [pr] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hpr_pos : 0 < pr := zero_lt_one.trans hpr1
  have hf_int : Integrable f μ := hf_lp.integrable hp1.le
  have hf_int_eq : ∫ x, f x ∂μ = V := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)
    rw [hf_mass] at h1
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (integral_nonneg hf_nn)] at h2
  set Bf : ℝ := (eLpNorm f p μ).toReal
  have hBf_nn : 0 ≤ Bf := ENNReal.toReal_nonneg
  have hBf_eq : eLpNorm f p μ = ENNReal.ofReal Bf :=
    (ENNReal.ofReal_toReal hf_lp.eLpNorm_lt_top.ne).symm
  -- Choose `η > 0` small enough for the renormalization error budget.
  set K : ℝ := 4 * V ^ (-(1 / pr)) * (Bf + 1) + 2
  have hK_pos : 0 < K := by positivity
  set η : ℝ := min (min (1 / 2) (V / (4 * V ^ (1 - 1 / pr)))) (δ / K)
  have hη_pos : 0 < η := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hη_le_half : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_V : η ≤ V / (4 * V ^ (1 - 1 / pr)) := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_δ : η ≤ δ / K := min_le_right _ _
  -- Step 1: Approximate `f` by a bounded continuous function `h`, then clamp `h₊ = max h 0`.
  obtain ⟨h, hh_norm, _⟩ :=
    hf_lp.exists_boundedContinuous_eLpNorm_sub_le hptop (ENNReal.ofReal_pos.mpr hη_pos).ne'
  let hpos : M → ℝ := fun x ↦ max (h x) 0
  have hhpos_cont : Continuous hpos := h.continuous.max continuous_const
  have hhpos_nn : ∀ x, 0 ≤ hpos x := fun x ↦ le_max_right (h x) 0
  have hhpos_norm : eLpNorm (fun x ↦ hpos x - f x) p μ ≤ ENNReal.ofReal η := by
    have hpt : ∀ x, ‖hpos x - f x‖ ≤ ‖(f - (h : M → ℝ)) x‖ := fun x ↦ by
      simp only [Real.norm_eq_abs, Pi.sub_apply, hpos]
      by_cases hx : 0 ≤ h x
      · rw [max_eq_left hx, abs_sub_comm]
      · push Not at hx
        rw [max_eq_right hx.le, zero_sub, abs_neg, abs_of_nonneg (hf_nn x),
          abs_of_nonneg (by linarith [hf_nn x])]
        linarith
    exact (eLpNorm_mono (hhpos_cont.measurable.sub hf_meas).aestronglyMeasurable hpt).trans hh_norm
  -- Step 2: Smoothly approximate `h₊ + 2ε₀` within `ε₀` so `g₀ > ε₀ > 0`.
  set ε₀ : ℝ := η / (3 * V ^ (1 / pr))
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨g₀, hg₀_dist, _⟩ :=
    (hhpos_cont.add (continuous_const : Continuous (fun _ : M ↦ 2 * ε₀))).exists_contMDiff_approx
      𝓘(ℝ, E) (⊤ : ℕ∞) (continuous_const : Continuous (fun _ : M ↦ ε₀)) (fun _ ↦ hε₀_pos)
  have hg₀_pos : ∀ x, ε₀ < g₀ x := fun x ↦ by
    have hd : |g₀ x - (hpos x + 2 * ε₀)| < ε₀ := by
      simpa only [Real.dist_eq, Pi.add_apply] using hg₀_dist x
    rw [abs_lt] at hd
    linarith [hhpos_nn x]
  have hg₀_sub_hpos : eLpNorm (fun x ↦ g₀ x - hpos x) p μ ≤ ENNReal.ofReal η := by
    have hpt : ∀ x, ‖g₀ x - hpos x‖ ≤ ‖(3 * ε₀ : ℝ)‖ := fun x ↦ by
      have hd : |g₀ x - (hpos x + 2 * ε₀)| < ε₀ := by
        simpa only [Real.dist_eq, Pi.add_apply] using hg₀_dist x
      rw [abs_lt] at hd
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 3 * ε₀), abs_le]
      constructor <;> linarith
    have hconst : eLpNorm (fun _ : M ↦ (3 * ε₀ : ℝ)) p μ = ENNReal.ofReal η := by
      rw [eLpNorm_const' (3 * ε₀) hp0 hptop, Real.eNorm_eq_ofReal (by positivity),
        ← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : V ^ (1 / pr) ≠ 0 := (Real.rpow_pos_of_pos hV_pos _).ne'
      change 3 * (η / (3 * V ^ (1 / pr))) * V ^ (1 / pr) = η
      field_simp [hpow]
    exact (eLpNorm_mono (g₀.contMDiff.continuous.sub hhpos_cont).aestronglyMeasurable hpt).trans
      hconst.le
  have hg₀_sub_f : eLpNorm (fun x ↦ g₀ x - f x) p μ ≤ ENNReal.ofReal (2 * η) := by
    have hsplit : (fun x ↦ g₀ x - f x) =
        (fun x ↦ g₀ x - hpos x) + (fun x ↦ hpos x - f x) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [hsplit]
    have h1 := eLpNorm_add_le (f := fun x ↦ g₀ x - hpos x) (g := fun x ↦ hpos x - f x) (μ := μ)
      hp1.le
    calc eLpNorm ((fun x ↦ g₀ x - hpos x) + (fun x ↦ hpos x - f x)) p μ
        ≤ eLpNorm (fun x ↦ g₀ x - hpos x) p μ + eLpNorm (fun x ↦ hpos x - f x) p μ := h1
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add hg₀_sub_hpos hhpos_norm
      _ = ENNReal.ofReal (2 * η) := by rw [← ENNReal.ofReal_add hη_pos.le hη_pos.le]; ring_nf
  -- Step 3: Renormalize `g := (V / ∫ g₀) • g₀` and control `eLpNorm (g - f) p μ ≤ δ`.
  have hg₀_int : Integrable (fun x ↦ g₀ x) μ :=
    g₀.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set I₀ : ℝ := ∫ x, g₀ x ∂μ
  have hI₀_diff : |I₀ - V| ≤ 2 * η * V ^ (1 - 1 / pr) := by
    have hsub : I₀ - V = ∫ x, (g₀ x - f x) ∂μ := by
      rw [integral_sub hg₀_int hf_int, hf_int_eq]
    rw [hsub]
    calc |∫ x, (g₀ x - f x) ∂μ|
        ≤ ∫ x, |g₀ x - f x| ∂μ := abs_integral_le_integral_abs
      _ ≤ (2 * η) * V ^ (1 - 1 / pr) :=
          integral_abs_le_of_eLpNorm_le hp1.le (hg₀_int.sub hf_int) (by positivity) hg₀_sub_f
  have hI₀_ge : V / 2 ≤ I₀ := by
    have h1 : 2 * η * V ^ (1 - 1 / pr) ≤ V / 2 := by
      have hpos_pow : 0 < V ^ (1 - 1 / pr) := Real.rpow_pos_of_pos hV_pos _
      calc 2 * η * V ^ (1 - 1 / pr)
          ≤ 2 * (V / (4 * V ^ (1 - 1 / pr))) * V ^ (1 - 1 / pr) := by
            gcongr
        _ = V / 2 := by field_simp [hpos_pow.ne']; norm_num
    linarith [(abs_le.mp hI₀_diff).1]
  have hI₀_pos : 0 < I₀ := by linarith
  set c : ℝ := V / I₀
  have hc_pos : 0 < c := div_pos hV_pos hI₀_pos
  let g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := c • g₀
  refine ⟨g, fun x ↦ mul_pos hc_pos (hε₀_pos.trans (hg₀_pos x)), ?_, ?_⟩
  · change ∫ x, c * g₀ x ∂μ = V
    rw [integral_const_mul]
    exact div_mul_cancel₀ V hI₀_pos.ne'
  · have hc_sub : |c - 1| ≤ 4 * η * V ^ (-(1 / pr)) := by
      have hceq : c - 1 = (V - I₀) / I₀ := by
        dsimp only [c]; field_simp [hI₀_pos.ne']
      rw [hceq, abs_div, abs_of_pos hI₀_pos, abs_sub_comm]
      have hpow_eq : V ^ (1 - 1 / pr) / V = V ^ (-(1 / pr)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one V, ← Real.rpow_add hV_pos]
        congr 1; ring
      calc |I₀ - V| / I₀
          ≤ (2 * η * V ^ (1 - 1 / pr)) / (V / 2) :=
            div_le_div₀ (by positivity) hI₀_diff (by positivity) hI₀_ge
        _ = 4 * η * (V ^ (1 - 1 / pr) / V) := by ring
        _ = 4 * η * V ^ (-(1 / pr)) := by rw [hpow_eq]
    have hg₀_norm : eLpNorm (fun x ↦ g₀ x) p μ ≤ ENNReal.ofReal (Bf + 1) := by
      have hsplit : (fun x ↦ g₀ x) = f + (fun x ↦ g₀ x - f x) := by
        funext x; simp only [Pi.add_apply]; ring
      rw [hsplit]
      have h1 := eLpNorm_add_le (f := f) (g := fun x ↦ g₀ x - f x) (μ := μ) hp1.le
      calc eLpNorm (f + (fun x ↦ g₀ x - f x)) p μ
          ≤ eLpNorm f p μ + eLpNorm (fun x ↦ g₀ x - f x) p μ := h1
        _ ≤ ENNReal.ofReal Bf + ENNReal.ofReal (2 * η) := by
            rw [← hBf_eq]; exact add_le_add le_rfl hg₀_sub_f
        _ = ENNReal.ofReal (Bf + 2 * η) := (ENNReal.ofReal_add hBf_nn (by positivity)).symm
        _ ≤ ENNReal.ofReal (Bf + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    have hsplit : (fun x ↦ g x - f x) =
        ((c - 1) • fun x ↦ g₀ x) + (fun x ↦ g₀ x - f x) := by
      funext x; change c * g₀ x - f x = (c - 1) * g₀ x + (g₀ x - f x); ring
    rw [hsplit]
    have htri := eLpNorm_add_le (f := (c - 1) • fun x ↦ g₀ x) (g := fun x ↦ g₀ x - f x)
      (μ := μ) hp1.le
    have hsm : eLpNorm ((c - 1) • fun x ↦ g₀ x) p μ ≤
        ENNReal.ofReal (4 * η * V ^ (-(1 / pr)) * (Bf + 1)) := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
      calc ENNReal.ofReal |c - 1| * eLpNorm (fun x ↦ g₀ x) p μ
          ≤ ENNReal.ofReal (4 * η * V ^ (-(1 / pr))) * ENNReal.ofReal (Bf + 1) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hc_sub) hg₀_norm
        _ = ENNReal.ofReal (4 * η * V ^ (-(1 / pr)) * (Bf + 1)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    calc eLpNorm (((c - 1) • fun x ↦ g₀ x) + (fun x ↦ g₀ x - f x)) p μ
        ≤ eLpNorm ((c - 1) • fun x ↦ g₀ x) p μ + eLpNorm (fun x ↦ g₀ x - f x) p μ := htri
      _ ≤ ENNReal.ofReal (4 * η * V ^ (-(1 / pr)) * (Bf + 1)) + ENNReal.ofReal (2 * η) :=
          add_le_add hsm hg₀_sub_f
      _ = ENNReal.ofReal (η * K) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [K]; ring
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hK_pos).mp hη_le_δ)

/-- **Uniqueness of normalized continuous full-mass Monge–Ampère solutions** on a compact
connected Hausdorff Kähler manifold of positive complex dimension, proved via Dini's theorem,
Błocki's $L^2$ stability estimate, and full support of `kahlerVolMeasure`. -/
theorem continuous_fullMass_unique [BorelSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {ν : Measure M} {u₁ u₂ : C(M, ℝ)}
    (hsup₁ : sSup (Set.range u₁) = 0) (hsup₂ : sSup (Set.range u₂) = 0)
    (hsol₁ : hσ.IsContinuousFullMassSolution u₁ ν)
    (hsol₂ : hσ.IsContinuousFullMassSolution u₂ ν) : u₁ = u₂ := by
  set μ := hσ.kahlerVolMeasure
  have _ : IsFiniteMeasure μ := hσ.isFiniteMeasure_kahlerVolMeasure
  have _ : Measure.IsOpenPosMeasure μ := hσ.isOpenPosMeasure_kahlerVolMeasure
  have _ : IsFiniteMeasure ν := ⟨by rw [hsol₁.1]; exact measure_lt_top μ Set.univ⟩
  obtain ⟨hmass, φ₁, hφ₁, hmono₁, hlim₁, hweak₁⟩ := hsol₁
  obtain ⟨_, φ₂, hφ₂, hmono₂, hlim₂, hweak₂⟩ := hsol₂
  let φ₁C : ℕ → C(M, ℝ) := fun k ↦ ⟨φ₁ k, (φ₁ k).contMDiff.continuous⟩
  let φ₂C : ℕ → C(M, ℝ) := fun k ↦ ⟨φ₂ k, (φ₂ k).contMDiff.continuous⟩
  have hunif₁ : TendstoUniformly (fun k x ↦ φ₁C k x) u₁ atTop :=
    tendstoUniformly_of_antitone_compact hmono₁ fun x ↦ EReal.tendsto_coe.mp (hlim₁ x)
  have hunif₂ : TendstoUniformly (fun k x ↦ φ₂C k x) u₂ atTop :=
    tendstoUniformly_of_antitone_compact hmono₂ fun x ↦ EReal.tendsto_coe.mp (hlim₂ x)
  -- Uniform `C⁰` bound `M₀` for both sequences `φ₁ k` and `φ₂ k`.
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn u₁.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn u₂.continuous.continuousOn
  obtain ⟨D₁, hD₁⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (φ₁ 0).contMDiff.continuous.continuousOn
  obtain ⟨D₂, hD₂⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (φ₂ 0).contMDiff.continuous.continuousOn
  set M₀ : ℝ := max 0 (max (max C₁ C₂) (max D₁ D₂))
  have hM₀_nn : 0 ≤ M₀ := le_max_left _ _
  have hanti₁ : ∀ x, Antitone (fun k ↦ φ₁ k x) := fun x ↦ antitone_nat_of_succ_le fun k ↦ hmono₁ k x
  have hanti₂ : ∀ x, Antitone (fun k ↦ φ₂ k x) := fun x ↦ antitone_nat_of_succ_le fun k ↦ hmono₂ k x
  have hbd₁ : ∀ k x, |φ₁ k x| ≤ M₀ := fun k x ↦ by
    have hge : u₁ x ≤ φ₁ k x :=
      le_of_tendsto (EReal.tendsto_coe.mp (hlim₁ x))
        (eventually_atTop.mpr ⟨k, fun m hm ↦ hanti₁ x hm⟩)
    have hle : φ₁ k x ≤ φ₁ 0 x := hanti₁ x (Nat.zero_le k)
    have hu_bd : |u₁ x| ≤ C₁ := by simpa [Real.norm_eq_abs] using hC₁ x (mem_univ x)
    have h0_bd : |φ₁ 0 x| ≤ D₁ := by simpa [Real.norm_eq_abs] using hD₁ x (mem_univ x)
    have hC₁_le : C₁ ≤ M₀ :=
      ((le_max_left C₁ C₂).trans (le_max_left _ _)).trans (le_max_right 0 _)
    have hD₁_le : D₁ ≤ M₀ :=
      ((le_max_left D₁ D₂).trans (le_max_right _ _)).trans (le_max_right 0 _)
    rw [abs_le]
    exact ⟨by linarith [(abs_le.mp hu_bd).1], by linarith [(abs_le.mp h0_bd).2]⟩
  have hbd₂ : ∀ k x, |φ₂ k x| ≤ M₀ := fun k x ↦ by
    have hge : u₂ x ≤ φ₂ k x :=
      le_of_tendsto (EReal.tendsto_coe.mp (hlim₂ x))
        (eventually_atTop.mpr ⟨k, fun m hm ↦ hanti₂ x hm⟩)
    have hle : φ₂ k x ≤ φ₂ 0 x := hanti₂ x (Nat.zero_le k)
    have hu_bd : |u₂ x| ≤ C₂ := by simpa [Real.norm_eq_abs] using hC₂ x (mem_univ x)
    have h0_bd : |φ₂ 0 x| ≤ D₂ := by simpa [Real.norm_eq_abs] using hD₂ x (mem_univ x)
    have hC₂_le : C₂ ≤ M₀ :=
      ((le_max_right C₁ C₂).trans (le_max_left _ _)).trans (le_max_right 0 _)
    have hD₂_le : D₂ ≤ M₀ :=
      ((le_max_right D₁ D₂).trans (le_max_right _ _)).trans (le_max_right 0 _)
    rw [abs_le]
    exact ⟨by linarith [(abs_le.mp hu_bd).1], by linarith [(abs_le.mp h0_bd).2]⟩
  -- Apply Błocki's `L²` stability estimate to each `(φ₁ k, φ₂ k)`.
  obtain ⟨Cbl, hCbl_nn, hbl⟩ := blocki_l2_stability hσ hn hn0 hM₀_nn
  set γ : ℝ := 1 / (2 : ℝ) ^ (n - 1)
  have hγ_pos : 0 < γ := by positivity
  let diffC : ℕ → C(M, ℝ) := fun k ↦ φ₁C k - φ₂C k
  let uDiff : C(M, ℝ) := u₁ - u₂
  have hunif_diff : TendstoUniformly (fun k x ↦ diffC k x) uDiff atTop :=
    hunif₁.sub hunif₂
  have hmass_k : ∀ k, (hφ₁ k).kahlerVolMeasure Set.univ = ν Set.univ := fun k ↦ by
    have hm := hσ.kahlerVolMeasure_perturbed_univ hn hn0
      ((hσ.isKahler_perturbedForm_iff _).mp (hφ₁ k))
    exact hm.trans hmass.symm
  have hmass_k₂ : ∀ k, (hφ₂ k).kahlerVolMeasure Set.univ = ν Set.univ := fun k ↦ by
    have hm := hσ.kahlerVolMeasure_perturbed_univ hn hn0
      ((hσ.isKahler_perturbedForm_iff _).mp (hφ₂ k))
    exact hm.trans hmass.symm
  let I : ℕ → ℝ := fun k ↦
    ∫ x, diffC k x ∂(hφ₂ k).kahlerVolMeasure - ∫ x, diffC k x ∂(hφ₁ k).kahlerVolMeasure
  have hI_lim : Tendsto I atTop (𝓝 0) := by
    have ht₂ := tendsto_integral_of_tendstoUniformly_of_weak hmass_k₂ hweak₂ hunif_diff
    have ht₁ := tendsto_integral_of_tendstoUniformly_of_weak hmass_k hweak₁ hunif_diff
    simpa [I, sub_self] using ht₂.sub ht₁
  have hRHS_lim : Tendsto (fun k ↦ Cbl * max (I k) ((I k) ^ γ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k ↦ (I k) ^ γ) atTop (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r ^ γ) := Real.continuous_rpow_const hγ_pos.le
      simpa [Function.comp_def, Real.zero_rpow hγ_pos.ne'] using (hc.tendsto 0).comp hI_lim
    simpa using tendsto_const_nhds.mul (hI_lim.max hpow)
  -- Show the LHS converges to `∫ (u₁ - u₂ - c₀)^2 dμ`.
  let c : ℕ → ℝ := fun k ↦ ⨍ y, diffC k y ∂μ
  set c₀ : ℝ := ⨍ y, (u₁ y - u₂ y) ∂μ
  have havg_lim : Tendsto c atTop (𝓝 c₀) := by
    have hint : Tendsto (fun k ↦ ∫ y, diffC k y ∂μ) atTop (𝓝 (∫ y, uDiff y ∂μ)) :=
      tendsto_integral_of_tendstoUniformly_of_weak (fun _ ↦ rfl)
        (fun _ ↦ tendsto_const_nhds) hunif_diff
    simpa only [c, c₀, uDiff, ContinuousMap.sub_apply, average_eq, smul_eq_mul] using
      tendsto_const_nhds.mul hint
  have hunif_sq : TendstoUniformly (fun k x ↦ (diffC k x - c k) ^ 2)
      (fun x ↦ (u₁ x - u₂ x - c₀) ^ 2) atTop := by
    have hunif_c : TendstoUniformly (fun k (_ : M) ↦ c k) (fun _ ↦ c₀) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp havg_lim) ε hε)] with k hk _
        using by rw [dist_comm]; exact hk
    have hsub : TendstoUniformly (fun k x ↦ diffC k x - c k) (fun x ↦ u₁ x - u₂ x - c₀) atTop :=
      hunif_diff.sub hunif_c
    rw [Metric.tendstoUniformly_iff] at hsub ⊢
    intro ε hε
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((u₁.continuous.sub u₂.continuous).sub continuous_const).continuousOn
    set B' : ℝ := max B 0 + 1
    have hB'_pos : 0 < B' := by positivity
    set δ : ℝ := min 1 (ε / (2 * B' + 1))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    filter_upwards [hsub δ hδ_pos] with k hk x
    have hx := hk x
    rw [Real.dist_eq] at hx ⊢
    have hu : |u₁ x - u₂ x - c₀| ≤ B' := by
      have h1 : |u₁ x - u₂ x - c₀| ≤ B := by simpa [Real.norm_eq_abs] using hB x (mem_univ x)
      linarith [le_max_left B 0]
    have hsum : |(u₁ x - u₂ x - c₀) + (diffC k x - c k)| ≤ 2 * B' + 1 := by
      have h1 : |diffC k x - c k| ≤ B' + 1 := by
        have hlt : |(u₁ x - u₂ x - c₀) - (diffC k x - c k)| < 1 := hx.trans_le (min_le_left _ _)
        have htri := abs_sub_abs_le_abs_sub (diffC k x - c k) (u₁ x - u₂ x - c₀)
        rw [abs_sub_comm (diffC k x - c k) (u₁ x - u₂ x - c₀)] at htri
        linarith
      calc |(u₁ x - u₂ x - c₀) + (diffC k x - c k)|
          ≤ |u₁ x - u₂ x - c₀| + |diffC k x - c k| := abs_add_le _ _
        _ ≤ B' + (B' + 1) := add_le_add hu h1
        _ = 2 * B' + 1 := by ring
    have hdiff_sq : (u₁ x - u₂ x - c₀) ^ 2 - (diffC k x - c k) ^ 2 =
        ((u₁ x - u₂ x - c₀) - (diffC k x - c k)) * ((u₁ x - u₂ x - c₀) + (diffC k x - c k)) := by
      ring
    rw [hdiff_sq, abs_mul]
    calc |(u₁ x - u₂ x - c₀) - (diffC k x - c k)| * |(u₁ x - u₂ x - c₀) + (diffC k x - c k)|
        < δ * (2 * B' + 1) :=
          mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hx hsum (abs_nonneg _) (by positivity)
      _ ≤ (ε / (2 * B' + 1)) * (2 * B' + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hLHS_lim : Tendsto (fun k ↦ ∫ x, (diffC k x - c k) ^ 2 ∂μ) atTop
      (𝓝 (∫ x, (u₁ x - u₂ x - c₀) ^ 2 ∂μ)) := by
    let sqk : ℕ → C(M, ℝ) := fun k ↦
      ⟨fun x ↦ (diffC k x - c k) ^ 2, ((diffC k).continuous.sub continuous_const).pow 2⟩
    let sq0 : C(M, ℝ) :=
      ⟨fun x ↦ (u₁ x - u₂ x - c₀) ^ 2,
        ((u₁.continuous.sub u₂.continuous).sub continuous_const).pow 2⟩
    exact tendsto_integral_of_tendstoUniformly_of_weak (f := sqk) (g := sq0)
      (fun _ ↦ rfl) (fun _ ↦ tendsto_const_nhds) hunif_sq
  have hint_le : ∫ x, (u₁ x - u₂ x - c₀) ^ 2 ∂μ ≤ 0 := by
    refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall fun k ↦ ?_)
    have hres := hbl (φ₁ k) (φ₂ k) ((hσ.isKahler_perturbedForm_iff _).mp (hφ₁ k))
      ((hσ.isKahler_perturbedForm_iff _).mp (hφ₂ k)) (hbd₁ k) (hbd₂ k)
    exact hres.2
  have hconst_diff : ∀ x, u₁ x - u₂ x = c₀ := fun x ↦ by
    by_contra hne
    have hpos : 0 < (u₁ x - u₂ x - c₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hcont : Continuous (fun y ↦ (u₁ y - u₂ y - c₀) ^ 2) :=
      ((u₁.continuous.sub u₂.continuous).sub continuous_const).pow 2
    have hint_pos : 0 < ∫ y, (u₁ y - u₂ y - c₀) ^ 2 ∂μ :=
      integral_pos_of_integrable_nonneg_ne_zero hcont
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun y ↦ sq_nonneg _) hpos.ne'
    linarith
  -- Kill `c₀` via `sSup (Set.range u₁) = sSup (Set.range u₂) = 0`.
  have hbdd₁ : BddAbove (Set.range u₁) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image u₁.continuous).bddAbove
  have hbdd₂ : BddAbove (Set.range u₂) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image u₂.continuous).bddAbove
  have hle₁ : ∀ x, u₁ x ≤ 0 := fun x ↦ hsup₁ ▸ le_csSup hbdd₁ ⟨x, rfl⟩
  have hle₂ : ∀ x, u₂ x ≤ 0 := fun x ↦ hsup₂ ▸ le_csSup hbdd₂ ⟨x, rfl⟩
  have hc₀_ge : 0 ≤ c₀ := by
    have h1 : ∀ x, u₁ x ≤ c₀ := fun x ↦ by linarith [hconst_diff x, hle₂ x]
    have h2 : sSup (Set.range u₁) ≤ c₀ :=
      csSup_le (range_nonempty u₁) (by rintro _ ⟨x, rfl⟩; exact h1 x)
    linarith [hsup₁]
  have hc₀_le : c₀ ≤ 0 := by
    have h1 : ∀ x, u₂ x ≤ -c₀ := fun x ↦ by linarith [hconst_diff x, hle₁ x]
    have h2 : sSup (Set.range u₂) ≤ -c₀ :=
      csSup_le (range_nonempty u₂) (by rintro _ ⟨x, rfl⟩; exact h1 x)
    linarith [hsup₂]
  ext x
  linarith [hconst_diff x]

/-- **Kołodziej's $L^p$–$L^\infty$ existence, uniqueness, and oscillation theorem** (conditional
on Yau's smooth existence theorem `SmoothYauHyp`). -/
theorem kolodziej_lp_linfty_of_smooth_yau [BorelSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (hYau : SmoothYauHyp hσ hn) {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    (∀ f : M → ℝ, Measurable f → (∀ x, 0 ≤ f x) → MemLp f p hσ.kahlerVolMeasure →
        (∫⁻ x, ENNReal.ofReal (f x) ∂hσ.kahlerVolMeasure = hσ.kahlerVolMeasure Set.univ) →
        ∃! u : C(M, ℝ), sSup (Set.range u) = 0 ∧
          hσ.IsContinuousFullMassSolution u
            (hσ.kahlerVolMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x)))) ∧
      ∀ B : ℝ≥0∞, B ≠ ⊤ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ f : M → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
          eLpNorm f p hσ.kahlerVolMeasure ≤ B →
          (∫⁻ x, ENNReal.ofReal (f x) ∂hσ.kahlerVolMeasure = hσ.kahlerVolMeasure Set.univ) →
          ∀ u : C(M, ℝ), sSup (Set.range u) = 0 →
            hσ.IsContinuousFullMassSolution u
              (hσ.kahlerVolMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))) →
            ∀ x : M, -C ≤ u x ∧ u x ≤ 0 := by
  set μ := hσ.kahlerVolMeasure
  have _ : IsFiniteMeasure μ := hσ.isFiniteMeasure_kahlerVolMeasure
  set V : ℝ := (μ Set.univ).toReal
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos hσ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μ Set.univ)
  -- Core builder: given `f ∈ L^p` with `eLpNorm f p μ ≤ B < ⊤`, constructs a normalized
  -- continuous solution `u` that ALSO satisfies the smooth-Yau `C⁰` bound for `B + 1`.
  have hbuild : ∀ (B : ℝ≥0∞) (hB : B ≠ ⊤), ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : M → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
        eLpNorm f p μ ≤ B →
        (∫⁻ x, ENNReal.ofReal (f x) ∂μ = μ Set.univ) →
        ∃ u : C(M, ℝ), sSup (Set.range u) = 0 ∧
          hσ.IsContinuousFullMassSolution u (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ∧
          ∀ x : M, -C ≤ u x ∧ u x ≤ 0 := by
    intro B hB
    have hB1 : B + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hB, ENNReal.one_ne_top⟩
    obtain ⟨C, hC_nn, hC⟩ := exists_gpt_osc_bound_of_smooth_yau hσ hn hn0 hYau hp1 hptop hB1
    -- For each `k : ℕ`, choose `δ k > 0` for `C⁰` stability tolerance `(1/2)^(k+3)` on ball `B+1`.
    have hstab : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
        ∀ (φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
          φ₁ ∈ σ.kahlerPotentials → φ₂ ∈ σ.kahlerPotentials →
          sSup (Set.range φ₁) = 0 → sSup (Set.range φ₂) = 0 →
          eLpNorm (maRatio hσ (σ.perturbedForm φ₁) hn) p μ ≤ B + 1 →
          eLpNorm (maRatio hσ (σ.perturbedForm φ₂) hn) p μ ≤ B + 1 →
          eLpNorm (fun x ↦ maRatio hσ (σ.perturbedForm φ₁) hn x -
              maRatio hσ (σ.perturbedForm φ₂) hn x) p μ ≤ ENNReal.ofReal δ →
          ∀ x : M, |φ₁ x - φ₂ x| ≤ (1 / 2 : ℝ) ^ (k + 3) := fun k ↦
      exists_gpt_stability_of_smooth_yau hσ hn hn0 hYau hp1 hptop hB1 (by positivity)
    choose δ hδ_pos hδ_stab using hstab
    -- Decreasing approximation radii `ρ k ≤ min (1, δ k / 2, 1 / (k + 1))`.
    let ρ : ℕ → ℝ := Nat.rec (min 1 (δ 0 / 2)) fun k rk ↦
      min rk (min (δ (k + 1) / 2) (1 / ((k : ℝ) + 2)))
    have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ by
      induction k with
      | zero => exact lt_min one_pos (half_pos (hδ_pos 0))
      | succ k ih => exact lt_min ih (lt_min (half_pos (hδ_pos (k + 1))) (by positivity))
    have hρ_anti : Antitone ρ := antitone_nat_of_succ_le fun k ↦ min_le_left _ _
    have hρ_le_one : ∀ k, ρ k ≤ 1 := fun k ↦ (hρ_anti (Nat.zero_le k)).trans (min_le_left _ _)
    have hρ_le_δ : ∀ k, ρ k ≤ δ k / 2 := fun k ↦ by
      cases k with
      | zero => exact min_le_right _ _
      | succ k => exact (min_le_right _ _).trans (min_le_left _ _)
    have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hρ_pos k).le) (f := ρ)
        (g := fun k ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      cases k with
      | zero => simp only [Nat.cast_zero, zero_add, div_one]; exact hρ_le_one 0
      | succ k =>
        have h1 : ρ (k + 1) ≤ 1 / ((k : ℝ) + 2) := (min_le_right _ _).trans (min_le_right _ _)
        have hden : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rwa [hden]
    refine ⟨C, hC_nn, fun f hf_meas hf_nn hf_norm hf_mass ↦ ?_⟩
    have hf_lp : MemLp f p μ := lt_of_le_of_lt hf_norm hB.lt_top
    have hf_int : Integrable f μ := hf_lp.integrable hp1.le
    -- Approximate `f` by smooth positive normalized densities `g k` and solve smooth Yau for `ψ k`.
    have happrox : ∀ k : ℕ, ∃ g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        (∀ x, 0 < g x) ∧ (∫ x, g x ∂μ = V) ∧
        eLpNorm (fun x ↦ g x - f x) p μ ≤ ENNReal.ofReal (ρ k) := fun k ↦
      exists_smooth_pos_approx_of_memLp hσ hp1 hptop hf_meas hf_nn hf_lp hf_mass (hρ_pos k)
    choose g hg_pos hg_int hg_err using happrox
    have hsolve : ∀ k : ℕ, ∃ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        ψ ∈ σ.kahlerPotentials ∧ sSup (Set.range ψ) = 0 ∧
        ∀ x, maRatio hσ (σ.perturbedForm ψ) hn x = g k x := fun k ↦
      hYau (g k) (hg_pos k) (hg_int k)
    choose ψ hψ_mem hψ_sup hψ_ma using hsolve
    have hg_norm : ∀ k, eLpNorm (maRatio hσ (σ.perturbedForm (ψ k)) hn) p μ ≤ B + 1 := fun k ↦ by
      have heq : maRatio hσ (σ.perturbedForm (ψ k)) hn = f + (fun x ↦ g k x - f x) := by
        funext x; simp only [Pi.add_apply, hψ_ma k x]; ring
      rw [heq]
      have h1 := eLpNorm_add_le (f := f) (g := fun x ↦ g k x - f x) (μ := μ) hp1.le
      calc eLpNorm (f + (fun x ↦ g k x - f x)) p μ
          ≤ eLpNorm f p μ + eLpNorm (fun x ↦ g k x - f x) p μ := h1
        _ ≤ B + ENNReal.ofReal (ρ k) := add_le_add hf_norm (hg_err k)
        _ ≤ B + 1 := add_le_add le_rfl ((ENNReal.ofReal_le_ofReal (hρ_le_one k)).trans (by simp))
    -- Uniform Cauchy estimate `|ψ m x - ψ k x| ≤ (1/2)^(k+3)` for `k ≤ m`.
    have hcauchy : ∀ {k m : ℕ}, k ≤ m → ∀ x : M, |ψ m x - ψ k x| ≤ (1 / 2 : ℝ) ^ (k + 3) := by
      intro k m hkm
      have hdiff_lp : eLpNorm (fun x ↦ maRatio hσ (σ.perturbedForm (ψ m)) hn x -
            maRatio hσ (σ.perturbedForm (ψ k)) hn x) p μ ≤ ENNReal.ofReal (δ k) := by
        have hsplit : (fun x ↦ maRatio hσ (σ.perturbedForm (ψ m)) hn x -
              maRatio hσ (σ.perturbedForm (ψ k)) hn x) =
            (fun x ↦ g m x - f x) + (fun x ↦ -(g k x - f x)) := by
          funext x; simp only [Pi.add_apply, hψ_ma m x, hψ_ma k x]; ring
        rw [hsplit]
        have h1 := eLpNorm_add_le (f := fun x ↦ g m x - f x) (g := fun x ↦ -(g k x - f x))
          (μ := μ) hp1.le
        have hneg : eLpNorm (fun x ↦ -(g k x - f x)) p μ = eLpNorm (fun x ↦ g k x - f x) p μ :=
          eLpNorm_neg _ _ _
        calc eLpNorm ((fun x ↦ g m x - f x) + (fun x ↦ -(g k x - f x))) p μ
            ≤ eLpNorm (fun x ↦ g m x - f x) p μ + eLpNorm (fun x ↦ g k x - f x) p μ := by
              rwa [hneg] at h1
          _ ≤ ENNReal.ofReal (ρ m) + ENNReal.ofReal (ρ k) := add_le_add (hg_err m) (hg_err k)
          _ = ENNReal.ofReal (ρ m + ρ k) :=
              (ENNReal.ofReal_add (hρ_pos m).le (hρ_pos k).le).symm
          _ ≤ ENNReal.ofReal (δ k) :=
              ENNReal.ofReal_le_ofReal (by linarith [hρ_anti hkm, hρ_le_δ k])
      exact hδ_stab k (ψ m) (ψ k) (hψ_mem m) (hψ_mem k) (hψ_sup m) (hψ_sup k)
        (hg_norm m) (hg_norm k) hdiff_lp
    -- Pointwise limit `u_raw x` and uniform convergence `|u_raw x - ψ k x| ≤ (1/2)^(k+3)`.
    have hpt_lim : ∀ x : M, ∃ y : ℝ, Tendsto (fun k ↦ ψ k x) atTop (𝓝 y) := fun x ↦ by
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
      have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 3)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeom) (ε / 2) (half_pos hε)
      refine ⟨N, fun m hm j hj ↦ ?_⟩
      have h1 : |ψ m x - ψ N x| ≤ (1 / 2 : ℝ) ^ (N + 3) := hcauchy hm x
      have h2 : |ψ j x - ψ N x| ≤ (1 / 2 : ℝ) ^ (N + 3) := hcauchy hj x
      have h3 : (1 / 2 : ℝ) ^ (N + 3) < ε / 2 := by
        have := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
      rw [Real.dist_eq]
      calc |ψ m x - ψ j x| = |(ψ m x - ψ N x) - (ψ j x - ψ N x)| := by ring_nf
        _ ≤ |ψ m x - ψ N x| + |ψ j x - ψ N x| := abs_sub _ _
        _ ≤ (1 / 2 : ℝ) ^ (N + 3) + (1 / 2 : ℝ) ^ (N + 3) := add_le_add h1 h2
        _ < ε := by linarith
    choose u_raw hu_lim using hpt_lim
    have hu_err : ∀ k x, |u_raw x - ψ k x| ≤ (1 / 2 : ℝ) ^ (k + 3) := fun k x ↦ by
      have ht : Tendsto (fun m ↦ |ψ m x - ψ k x|) atTop (𝓝 |u_raw x - ψ k x|) :=
        ((hu_lim x).sub tendsto_const_nhds).abs
      exact le_of_tendsto ht (eventually_atTop.mpr ⟨k, fun m hm ↦ hcauchy hm x⟩)
    have hunif_u : TendstoUniformly (fun k x ↦ ψ k x) u_raw atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 3)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
      refine eventually_atTop.mpr ⟨N, fun k hk x ↦ ?_⟩
      have h1 : (1 / 2 : ℝ) ^ (k + 3) < ε := by
        have := hN k hk
        rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
      rw [Real.dist_eq]
      exact (hu_err k x).trans_lt h1
    have hu_cont : Continuous u_raw :=
      hunif_u.continuous (Frequently.of_forall fun k ↦ (ψ k).contMDiff.continuous)
    let u : C(M, ℝ) := ⟨u_raw, hu_cont⟩
    -- Check `sSup (Set.range u) = 0` and `-C ≤ u x ≤ 0`.
    have hu_bd : ∀ x, -C ≤ u x ∧ u x ≤ 0 := fun x ↦ by
      have h1 : ∀ k, -C ≤ ψ k x ∧ ψ k x ≤ 0 := fun k ↦
        hC (ψ k) (hψ_mem k) (hψ_sup k) (hg_norm k) x
      exact ⟨ge_of_tendsto (hu_lim x) (Eventually.of_forall fun k ↦ (h1 k).1),
        le_of_tendsto (hu_lim x) (Eventually.of_forall fun k ↦ (h1 k).2)⟩
    have hu_sup : sSup (Set.range u) = 0 := by
      have hle0 : sSup (Set.range u) ≤ 0 :=
        csSup_le (range_nonempty u) (by rintro _ ⟨x, rfl⟩; exact (hu_bd x).2)
      have hge0 : 0 ≤ sSup (Set.range u) := by
        have hbdd : BddAbove (Set.range u) := by
          rw [← Set.image_univ]; exact (isCompact_univ.image u.continuous).bddAbove
        have hstep : ∀ k, -((1 / 2 : ℝ) ^ (k + 3)) ≤ sSup (Set.range u) := fun k ↦ by
          have h1 : ∀ x, ψ k x ≤ sSup (Set.range u) + (1 / 2 : ℝ) ^ (k + 3) := fun x ↦ by
            have hle : u_raw x ≤ sSup (Set.range u) := le_csSup hbdd ⟨x, rfl⟩
            linarith [(abs_le.mp (hu_err k x)).1]
          have h2 : sSup (Set.range (ψ k)) ≤ sSup (Set.range u) + (1 / 2 : ℝ) ^ (k + 3) :=
            csSup_le (range_nonempty (ψ k)) (by rintro _ ⟨x, rfl⟩; exact h1 x)
          linarith [hψ_sup k]
        have hgeom : Tendsto (fun k : ℕ ↦ -((1 / 2 : ℝ) ^ (k + 3))) atTop (𝓝 0) := by
          simpa [Function.comp_def] using
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 3)).neg
        exact le_of_tendsto_of_tendsto hgeom tendsto_const_nhds (Eventually.of_forall hstep)
      linarith
    -- Construct the monotone decreasing smooth approximating sequence `φ k := ψ k + (1/2)^(k+1)`.
    let φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      fun k ↦ ψ k + ContMDiffMap.const ((1 / 2 : ℝ) ^ (k + 1))
    have hφ_kahler : ∀ k, (σ.perturbedForm (φ k)).IsKahler E := fun k ↦ by
      rw [SmoothTwoForm.perturbedForm_add_const]
      exact hσ.isKahler_perturbedForm_of_mem (hψ_mem k)
    have hφ_mono : ∀ k x, φ (k + 1) x ≤ φ k x := fun k x ↦ by
      change ψ (k + 1) x + (1 / 2 : ℝ) ^ (k + 2) ≤ ψ k x + (1 / 2 : ℝ) ^ (k + 1)
      have h1 := (abs_le.mp (hcauchy (Nat.le_succ k) x)).2
      have hpow1 : (1 / 2 : ℝ) ^ (k + 1) = 4 * (1 / 2 : ℝ) ^ (k + 3) := by ring
      have hpow2 : (1 / 2 : ℝ) ^ (k + 2) = 2 * (1 / 2 : ℝ) ^ (k + 3) := by ring
      have hpow_pos : 0 ≤ (1 / 2 : ℝ) ^ (k + 3) := by positivity
      linarith
    have hφ_lim : ∀ x, Tendsto (fun k ↦ (φ k x : EReal)) atTop (𝓝 (u x : EReal)) := fun x ↦ by
      refine EReal.tendsto_coe.mpr ?_
      have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
      have hsum : Tendsto (fun k ↦ ψ k x + (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 (u_raw x + 0)) :=
        (hu_lim x).add hgeom
      rw [add_zero] at hsum
      exact hsum
    have hν_mass : (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) Set.univ = μ Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hf_mass]
    have hφ_weak : ∀ h : C(M, ℝ),
        Tendsto (fun k ↦ ∫ x, h x ∂(hφ_kahler k).kahlerVolMeasure) atTop
          (𝓝 (∫ x, h x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))))) := fun h ↦ by
      obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
      set Mh' : ℝ := max Mh 0
      have hMh'_nn : 0 ≤ Mh' := le_max_right _ _
      have hh_bd : ∀ x, |h x| ≤ Mh' := fun x ↦
        (by simpa [Real.norm_eq_abs] using hMh x (mem_univ x) : |h x| ≤ Mh).trans (le_max_left _ _)
      have hlim_eq : ∫ x, h x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
          ∫ x, h x * f x ∂μ := by
        rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hf_nn x), smul_eq_mul, mul_comm]
      have hk_eq : ∀ k, ∫ x, h x ∂(hφ_kahler k).kahlerVolMeasure = ∫ x, h x * g k x ∂μ := fun k ↦ by
        have hwd := hσ.kahlerVolMeasure_eq_withDensity_maRatio (hφ_kahler k) hn
        rw [hwd, integral_withDensity_eq_integral_toReal_smul
          ((contMDiff_maRatio hσ (σ.perturbedForm (φ k)) hn).continuous.measurable.ennreal_ofReal)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hma : maRatio hσ (σ.perturbedForm (φ k)) hn x = g k x := by
          have hform : σ.perturbedForm (φ k) = σ.perturbedForm (ψ k) :=
            SmoothTwoForm.perturbedForm_add_const σ (ψ k) ((1 / 2 : ℝ) ^ (k + 1))
          rw [hform]; exact hψ_ma k x
        dsimp only
        rw [hma, ENNReal.toReal_ofReal (hg_pos k x).le, smul_eq_mul, mul_comm]
      simp_rw [hk_eq, hlim_eq]
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hscale_lim : Tendsto (fun k ↦ Mh' * (ρ k * V ^ (1 - 1 / p.toReal))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (hρ_tendsto.mul tendsto_const_nhds)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hscale_lim) ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hhg_int : Integrable (fun x ↦ h x * g k x) μ :=
        (h.continuous.mul (g k).contMDiff.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hhf_int : Integrable (fun x ↦ h x * f x) μ := by
        refine (hf_int.norm.const_mul Mh').mono'
          (h.continuous.measurable.mul hf_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hh_bd x) (abs_nonneg _)
      have hdist_le : dist (∫ x, h x * g k x ∂μ) (∫ x, h x * f x ∂μ) ≤
          Mh' * (ρ k * V ^ (1 - 1 / p.toReal)) := by
        rw [Real.dist_eq, ← integral_sub hhg_int hhf_int]
        have hsub_eq : (fun x ↦ h x * g k x - h x * f x) = fun x ↦ h x * (g k x - f x) := by
          funext x; ring
        rw [hsub_eq]
        have hgf_int : Integrable (fun x ↦ g k x - f x) μ :=
          ((g k).contMDiff.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).sub hf_int
        calc |∫ x, h x * (g k x - f x) ∂μ|
            ≤ ∫ x, |h x * (g k x - f x)| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ x, Mh' * |g k x - f x| ∂μ := by
              refine integral_mono
                ((hhg_int.sub hhf_int).abs.congr (ae_of_all _ fun x ↦ by
                  dsimp only [Pi.sub_apply]; congr 1; ring))
                (hgf_int.abs.const_mul Mh') fun x ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hh_bd x) (abs_nonneg _)
          _ = Mh' * ∫ x, |g k x - f x| ∂μ := integral_const_mul _ _
          _ ≤ Mh' * (ρ k * V ^ (1 - 1 / p.toReal)) :=
              mul_le_mul_of_nonneg_left
                (integral_abs_le_of_eLpNorm_le hp1.le hgf_int (hρ_pos k).le (hg_err k)) hMh'_nn
      have hlt : Mh' * (ρ k * V ^ (1 - 1 / p.toReal)) < ε := by
        have hnn : 0 ≤ Mh' * (ρ k * V ^ (1 - 1 / p.toReal)) :=
          mul_nonneg hMh'_nn (mul_nonneg (hρ_pos k).le (Real.rpow_nonneg hV_pos.le _))
        have := hN k hk
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
      exact hdist_le.trans_lt hlt
    exact ⟨u, hu_sup, ⟨hν_mass, φ, hφ_kahler, hφ_mono, hφ_lim, hφ_weak⟩, hu_bd⟩
  -- Assemble Part 1 (existence + uniqueness) and Part 2 (uniform `L^∞` oscillation bound).
  refine ⟨fun f hf_meas hf_nn hf_lp hf_mass ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨_, _, hEx⟩ := hbuild (eLpNorm f p μ) hf_lp.eLpNorm_lt_top.ne
    obtain ⟨u, hu_sup, hu_sol, _⟩ := hEx f hf_meas hf_nn le_rfl hf_mass
    exact ⟨u, ⟨hu_sup, hu_sol⟩, fun v ⟨hv_sup, hv_sol⟩ ↦
      hσ.continuous_fullMass_unique hn hn0 hv_sup hu_sup hv_sol hu_sol⟩
  · obtain ⟨C, hC_nn, hEx⟩ := hbuild B hB
    refine ⟨C, hC_nn, fun f hf_meas hf_nn hf_norm hf_mass u hu_sup hu_sol x ↦ ?_⟩
    obtain ⟨u', hu'_sup, hu'_sol, hu'_bd⟩ := hEx f hf_meas hf_nn hf_norm hf_mass
    have heq : u = u' := hσ.continuous_fullMass_unique hn hn0 hu_sup hu'_sup hu_sol hu'_sol
    rw [heq]
    exact hu'_bd x

end ReductionHelpers

end SmoothTwoForm.IsKahler

end TauCeti
end
