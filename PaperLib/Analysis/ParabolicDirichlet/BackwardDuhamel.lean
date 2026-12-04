module

public import PaperLib.Analysis.ParabolicDirichlet.LeviSeed
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Backward Duhamel Potential and Classical `C^{1, 2}` Backward Heat Equation

Backward Duhamel volume potential `backwardDuhamel` on `Ioo t u` and its classical `C^{1, 2}`
regularity, spatial derivative representation, and backward heat equation
`∂_t W + (1 / 2) Δ_x W = -Ψ` via splitting into a near-time `TauCeti.heatDuhamelPotential`
term and a far-time heat-convolution term.

## Main declarations

* `TauCeti.PDE.backwardDuhamel`, `TauCeti.PDE.backwardDuhamel_def`,
  `TauCeti.PDE.backwardDuhamel_of_le`, `TauCeti.PDE.backwardDuhamel_of_lt`.
* `TauCeti.PDE.hasDerivAt_and_contDiffAt_backwardDuhamel`.
-/

@[expose] public section

noncomputable section

open Bornology ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Module
  Real Set Topology
open scoped Convolution ContDiff ENNReal NNReal Interval

namespace TauCeti.PDE

/-- Backward Duhamel volume potential on `Ioo t u`:
`backwardDuhamel Ψ t x u = ∫ s in Ioo t u, ∫ z, heatKernel ((s - t) / 2) (z - x) * Ψ s z` for
`t < u`, and `0` for `u ≤ t`. -/
def backwardDuhamel {ι : Type*} [Fintype ι]
    (Ψ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) : ℝ :=
  if t < u then
    ∫ s in Ioo t u, ∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * Ψ s z
  else 0

/-- Definitional unfolding of `backwardDuhamel`. -/
theorem backwardDuhamel_def {ι : Type*} [Fintype ι]
    (Ψ : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) :
    backwardDuhamel Ψ t x u =
      if t < u then
        ∫ s in Ioo t u, ∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * Ψ s z
      else 0 :=
  rfl

/-- `backwardDuhamel` vanishes whenever `u ≤ t`. -/
@[simp]
theorem backwardDuhamel_of_le {ι : Type*} [Fintype ι]
    {Ψ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t u : ℝ} {x : EuclideanSpace ℝ ι} (hut : u ≤ t) :
    backwardDuhamel Ψ t x u = 0 := by
  simp [backwardDuhamel_def, not_lt.mpr hut]

/-- Unfolding of `backwardDuhamel` for `t < u`. -/
theorem backwardDuhamel_of_lt {ι : Type*} [Fintype ι]
    {Ψ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t u : ℝ} {x : EuclideanSpace ℝ ι} (htu : t < u) :
    backwardDuhamel Ψ t x u =
      ∫ s in Ioo t u, ∫ z, TauCeti.heatKernel ((s - t) / 2) (z - x) * Ψ s z := by
  simp [backwardDuhamel_def, htu]

private theorem fderiv_heatKernel_add_eq_integral_mul {ι : Type*} [Fintype ι]
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (x z v : EuclideanSpace ℝ ι) :
    fderiv ℝ (TauCeti.heatKernel (τ₁ + τ₂) : EuclideanSpace ℝ ι → ℝ) (x - z) v =
      ∫ w : EuclideanSpace ℝ ι,
        fderiv ℝ (TauCeti.heatKernel τ₁ : EuclideanSpace ℝ ι → ℝ) (x - w) v *
          TauCeti.heatKernel τ₂ (z - w) := by
  have hg_meas : AEStronglyMeasurable (TauCeti.heatKernel τ₂ : EuclideanSpace ℝ ι → ℝ) :=
    (TauCeti.contDiff_heatKernel τ₂ (k := ⊤)).continuous.aestronglyMeasurable
  have hg_bd : ∀ᵐ y : EuclideanSpace ℝ ι,
      ‖TauCeti.heatKernel τ₂ y‖ ≤
        (4 * π * τ₂) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2) :=
    ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hτ₂ y).le]
      exact TauCeti.heatKernel_le hτ₂ y
  have hconv := TauCeti.iteratedFDeriv_heatKernel_convolution hτ₁ hg_meas hg_bd 1 (x - z)
  rw [TauCeti.heatKernel_convolution_heatKernel hτ₁ hτ₂] at hconv
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ ![v]
  have hint_smul : Integrable (fun y : EuclideanSpace ℝ ι ↦
      (iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ₁) y).smulRight
        (TauCeti.heatKernel τ₂ (x - z - y))) := by
    simpa only [MeasureTheory.ConvolutionExistsAt, ContinuousMultilinearMap.smulRightL_apply] using
      MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ)
        (TauCeti.integrable_iteratedFDeriv_heatKernel hτ₁ 1) hg_meas hg_bd (x - z)
  have hev := congrArg ev hconv
  rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply, Matrix.cons_val_zero,
    ← ev.integral_comp_comm hint_smul] at hev
  rw [hev, ← integral_sub_left_eq_self (fun y : EuclideanSpace ℝ ι ↦
    ev ((iteratedFDeriv ℝ 1 (TauCeti.heatKernel τ₁) y).smulRight
      (TauCeti.heatKernel τ₂ (x - z - y)))) volume x]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only [ev]
  rw [ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smulRight_apply,
    iteratedFDeriv_one_apply, Matrix.cons_val_zero, smul_eq_mul,
    show x - z - (x - w) = w - z by abel, ← TauCeti.heatKernel_neg τ₂ (w - z), neg_sub]

/-- Classical `C^{1, 2}` regularity, spatial derivative formula, and backward heat equation
`∂_t W + (1 / 2) Δ_x W = -Ψ` for `backwardDuhamel Ψ` at `(t, x)` with `t < u`. -/
theorem hasDerivAt_and_contDiffAt_backwardDuhamel {ι : Type*} [Fintype ι]
    {Ψ : ℝ → EuclideanSpace ℝ ι → ℝ} {t u : ℝ} (htu : t < u)
    (x : EuclideanSpace ℝ ι)
    (hΨ_meas : Measurable (Function.uncurry Ψ))
    (hΨ_cont_t : ContinuousAt (fun s ↦ Ψ s x) t)
    (hΨ_near : ∃ (B : ℝ) (H : ℝ≥0), 0 ≤ B ∧
      (∀ s ∈ Icc (t - 1) ((t + u) / 2), ∀ z, |Ψ s z| ≤ B) ∧
      (∀ s ∈ Icc (t - 1) ((t + u) / 2), HolderWith H (1 / 2 : ℝ≥0) (Ψ s)))
    (hΨ_tail : ∀ ⦃δ : ℝ⦄, 0 < δ → ∃ C_δ ≥ 0, ∀ ⦃s : ℝ⦄, s ∈ Ioo ((t + u) / 2) u →
      ∀ ⦃σ : ℝ⦄, δ ≤ σ → ∀ w : EuclideanSpace ℝ ι,
        Integrable (fun z ↦ TauCeti.heatKernel σ (z - w) * |Ψ s z|) ∧
          (∫ z, TauCeti.heatKernel σ (z - w) * |Ψ s z|) ≤ C_δ * ((u - s) ^ (-1 / 2 : ℝ) + 1)) :
    ContDiff ℝ 2 (fun z' ↦ backwardDuhamel Ψ t z' u) ∧
      HasDerivAt (fun s' ↦ backwardDuhamel Ψ s' x u)
        (-(1 / 2 : ℝ) * Δ (fun z' ↦ backwardDuhamel Ψ t z' u) x - Ψ t x) t ∧
      (∀ v : EuclideanSpace ℝ ι,
        fderiv ℝ (fun z' ↦ backwardDuhamel Ψ t z' u) x v =
          ∫ s in Ioo t u,
            ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x v * Ψ s z) ∧
      (∀ v : EuclideanSpace ℝ ι,
        IntegrableOn
          (fun s ↦ ∫ z,
            fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x v * Ψ s z)
          (Ioo t u)) := by
  obtain ⟨B, H, hB_nn, hΨ_bd, hΨ_hol⟩ := hΨ_near
  set t₀ : ℝ := t - 1
  set t₁ : ℝ := (t + u) / 2
  set t_m : ℝ := (t + t₁) / 2
  have ht₀t : t₀ < t := by
    simp only [t₀]
    linarith
  have htt_m : t < t_m := by
    simp only [t_m, t₁]
    linarith
  have ht_mt₁ : t_m < t₁ := by
    simp only [t_m, t₁]
    linarith
  have ht₁u : t₁ < u := by
    simp only [t₁]
    linarith
  set δ_m : ℝ := (t₁ - t_m) / 2
  have hδ_m : 0 < δ_m := half_pos (sub_pos.mpr ht_mt₁)
  obtain ⟨C_m, hCm_nn, htail_m⟩ := hΨ_tail hδ_m
  -- Measurability of `(s, z) ↦ heatKernel p.1 p.2`
  have hm_K : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ TauCeti.heatKernel p.1 p.2) := by
    simp only [TauCeti.heatKernel_apply]
    fun_prop
  have hslice_int_near : ∀ ⦃s' : ℝ⦄, s' ∈ Ioo t₀ t_m → ∀ x' : EuclideanSpace ℝ ι,
      IntegrableOn (fun s ↦ ∫ z, TauCeti.heatKernel ((s - s') / 2) (z - x') * Ψ s z)
        (Ioo s' t₁) := by
    intro s' hs' x'
    have hsm : StronglyMeasurable (fun s : ℝ ↦
        ∫ z, TauCeti.heatKernel ((s - s') / 2) (z - x') * Ψ s z) := by
      have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ ((p.1 - s') / 2, p.2 - x')) :=
        ((measurable_fst.sub measurable_const).div_const 2).prodMk
          (measurable_snd.sub measurable_const)
      exact ((hm_K.comp hm1).mul hΨ_meas).stronglyMeasurable.integral_prod_right'
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := B)).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hss'_pos : 0 < (s - s') / 2 := half_pos (sub_pos.mpr hs.1)
    have hs_Icc : s ∈ Icc t₀ t₁ := ⟨(hs'.1.trans hs.1).le, hs.2.le⟩
    have hz_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι) hss'_pos)
      |>.comp_sub_right x').const_mul B
    refine (norm_integral_le_of_norm_le hz_dom (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hss'_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hΨ_bd s hs_Icc z) (TauCeti.heatKernel_pos hss'_pos _).le
    · rw [integral_const_mul, integral_sub_right_eq_self _ x',
        TauCeti.integral_heatKernel hss'_pos, mul_one]
  have hslice_int_far : ∀ ⦃s' : ℝ⦄, s' ≤ t_m → ∀ x' : EuclideanSpace ℝ ι,
      (∀ ⦃s : ℝ⦄, s ∈ Ioo t₁ u →
        Integrable (fun z ↦ TauCeti.heatKernel ((s - s') / 2) (z - x') * Ψ s z) ∧
        ‖∫ z, TauCeti.heatKernel ((s - s') / 2) (z - x') * Ψ s z‖ ≤
          C_m * ((u - s) ^ (-1 / 2 : ℝ) + 1)) ∧
      IntegrableOn (fun s ↦ ∫ z, TauCeti.heatKernel ((s - s') / 2) (z - x') * Ψ s z)
        (Ioo t₁ u) := by
    intro s' hs' x'
    have hinner : ∀ ⦃s : ℝ⦄, s ∈ Ioo t₁ u →
        Integrable (fun z ↦ TauCeti.heatKernel ((s - s') / 2) (z - x') * Ψ s z) ∧
        ‖∫ z, TauCeti.heatKernel ((s - s') / 2) (z - x') * Ψ s z‖ ≤
          C_m * ((u - s) ^ (-1 / 2 : ℝ) + 1) := by
      intro s hs
      have hσ_ge : δ_m ≤ (s - s') / 2 := by
        simp only [δ_m]
        linarith [hs.1]
      obtain ⟨hz_abs, hz_bd⟩ := htail_m hs hσ_ge x'
      have hm1 : Measurable (fun z : EuclideanSpace ℝ ι ↦ ((s - s') / 2, z - x')) :=
        measurable_const.prodMk (measurable_id.sub measurable_const)
      have hm2 : Measurable (fun z : EuclideanSpace ℝ ι ↦ (s, z)) :=
        measurable_const.prodMk measurable_id
      have hz_int : Integrable (fun z ↦ TauCeti.heatKernel ((s - s') / 2) (z - x') * Ψ s z) :=
        hz_abs.mono' ((hm_K.comp hm1).mul (hΨ_meas.comp hm2)).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_pos (TauCeti.heatKernel_pos (hδ_m.trans_le hσ_ge) _)])
      refine ⟨hz_int, (norm_integral_le_of_norm_le hz_abs (ae_of_all _ fun z ↦ ?_)).trans hz_bd⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos (hδ_m.trans_le hσ_ge) _)]
    refine ⟨hinner, ?_⟩
    have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦ ((p.1 - s') / 2, p.2 - x')) :=
      ((measurable_fst.sub measurable_const).div_const 2).prodMk
        (measurable_snd.sub measurable_const)
    have hsm := ((hm_K.comp hm1).mul hΨ_meas).stronglyMeasurable.integral_prod_right' (ν := volume)
    have hdom_u := ((integral_Ioo_sub_rpow_neg_half ht₁u).1.add
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))).const_mul C_m
    exact hdom_u.mono' hsm.aestronglyMeasurable
      (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ (hinner hs).2)
  -- Split `backwardDuhamel = W_near + W_far` on `s' ∈ Ioo t₀ t_m`
  let W_near : ℝ → EuclideanSpace ℝ ι → ℝ := fun s' x' ↦
    ∫ s in Ioo s' t₁, ∫ z, TauCeti.heatKernel ((s - s') / 2) (z - x') * Ψ s z
  let W_far : ℝ → EuclideanSpace ℝ ι → ℝ := fun s' x' ↦
    ∫ s in Ioo t₁ u, ∫ z, TauCeti.heatKernel ((s - s') / 2) (z - x') * Ψ s z
  have hsplit : ∀ ⦃s' : ℝ⦄, s' ∈ Ioo t₀ t_m → ∀ x' : EuclideanSpace ℝ ι,
      backwardDuhamel Ψ s' x' u = W_near s' x' + W_far s' x' := by
    intro s' hs' x'
    have hs't₁ : s' < t₁ := hs'.2.trans ht_mt₁
    have hs'u : s' < u := hs't₁.trans ht₁u
    rw [backwardDuhamel_of_lt hs'u]
    dsimp only [W_near, W_far]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs'u.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs't₁.le,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₁u.le]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs't₁.le).mpr (hslice_int_near hs' x'))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁u.le).mpr
        (hslice_int_far hs'.2.le x').2)).symm
  -- Step 1: Identify `W_near` with `2 • TauCeti.heatDuhamelPotential f ((t₁ - s') / 2)`
  set T_f : ℝ := (t₁ - t₀) / 2
  have hTf_pos : 0 < T_f := half_pos (sub_pos.mpr (ht₀t.trans (htt_m.trans ht_mt₁)))
  let f : ℝ → EuclideanSpace ℝ ι → ℝ := fun σ z ↦
    if σ ∈ Icc 0 T_f then Ψ (t₁ - 2 * σ) z else 0
  have hf_meas : StronglyMeasurable (Function.uncurry f) := by
    have heq_ind : Function.uncurry f =
        (Icc 0 T_f ×ˢ (univ : Set (EuclideanSpace ℝ ι))).indicator
          (fun p : ℝ × EuclideanSpace ℝ ι ↦ Ψ (t₁ - 2 * p.1) p.2) := by
      ext ⟨σ, z⟩
      by_cases hσ : σ ∈ Icc 0 T_f
      · have hprod : (σ, z) ∈ Icc 0 T_f ×ˢ (univ : Set (EuclideanSpace ℝ ι)) := ⟨hσ, trivial⟩
        rw [Set.indicator_of_mem hprod]
        simp only [Function.uncurry_apply_pair, f, hσ, ↓reduceIte]
      · have hprod : (σ, z) ∉ Icc 0 T_f ×ˢ (univ : Set (EuclideanSpace ℝ ι)) :=
          fun h ↦ hσ h.1
        rw [Set.indicator_of_notMem hprod]
        simp only [Function.uncurry_apply_pair, f, hσ, ↓reduceIte]
    rw [heq_ind]
    exact ((hΨ_meas.comp ((measurable_const.sub (measurable_const.mul measurable_fst)).prodMk
      measurable_snd)).indicator (measurableSet_Icc.prod MeasurableSet.univ)).stronglyMeasurable
  have hf_bd : ∀ σ z, ‖f σ z‖ ≤ B := by
    intro σ z
    dsimp only [f]
    split_ifs with hσ
    · rw [Real.norm_eq_abs]
      have hlo : t₀ ≤ t₁ - 2 * σ := by
        have h2 := hσ.2
        simp only [T_f] at h2
        linarith
      exact hΨ_bd (t₁ - 2 * σ) ⟨hlo, by linarith [hσ.1]⟩ z
    · rw [norm_zero]
      exact hB_nn
  have hf_hol : ∀ σ, HolderWith H (1 / 2 : ℝ≥0) (f σ) := by
    intro σ
    by_cases hσ : σ ∈ Icc 0 T_f
    · have hfeq : f σ = Ψ (t₁ - 2 * σ) := funext fun z ↦ by
        simp only [f, hσ, ↓reduceIte]
      rw [hfeq]
      have hlo : t₀ ≤ t₁ - 2 * σ := by
        have h2 := hσ.2
        simp only [T_f] at h2
        linarith
      exact hΨ_hol (t₁ - 2 * σ) ⟨hlo, by linarith [hσ.1]⟩
    · have hfeq : f σ = 0 := funext fun z ↦ by
        simp only [f, hσ, ↓reduceIte]
        rfl
      rw [hfeq]
      exact HolderWith.zero
  have hW_near_eq : ∀ ⦃s' : ℝ⦄, s' ∈ Ioo t₀ t_m → ∀ x' : EuclideanSpace ℝ ι,
      W_near s' x' = 2 * TauCeti.heatDuhamelPotential f ((t₁ - s') / 2) x' := by
    intro s' hs' x'
    set τ : ℝ := (t₁ - s') / 2
    have hs't₁ : s' < t₁ := hs'.2.trans ht_mt₁
    rw [TauCeti.heatDuhamelPotential_def]
    have hmul2 := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := τ)
      (f := fun r ↦ (TauCeti.heatKernel (τ - r / 2) ⋆ f (r / 2)) x') 2 0
    simp only [zero_add, mul_zero, smul_eq_mul] at hmul2
    have hcongr1 : 2 * (∫ σ in (0 : ℝ)..τ, (TauCeti.heatKernel (τ - σ) ⋆ f σ) x') =
        2 * ∫ σ in (0 : ℝ)..τ, (TauCeti.heatKernel (τ - (2 * σ) / 2) ⋆ f ((2 * σ) / 2)) x' := by
      congr 1
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun σ _ ↦ ?_)
      rw [show (2 * σ) / 2 = σ by ring]
    rw [hcongr1, hmul2]
    have hsub_t₁ := intervalIntegral.integral_comp_sub_left
      (fun s ↦ (TauCeti.heatKernel ((s - s') / 2) ⋆ f ((t₁ - s) / 2)) x')
      (a := (0 : ℝ)) (b := 2 * τ) t₁
    have h2τ : t₁ - 2 * τ = s' := by
      simp only [τ]
      ring
    rw [h2τ, sub_zero] at hsub_t₁
    have hcongr2 : (∫ r in (0 : ℝ)..2 * τ, (TauCeti.heatKernel (τ - r / 2) ⋆ f (r / 2)) x') =
        ∫ r in (0 : ℝ)..2 * τ,
          (TauCeti.heatKernel (((t₁ - r) - s') / 2) ⋆ f ((t₁ - (t₁ - r)) / 2)) x' := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r _ ↦ ?_)
      have harg1 : τ - r / 2 = ((t₁ - r) - s') / 2 := by
        simp only [τ]
        ring
      rw [harg1, show t₁ - (t₁ - r) = r by ring]
    rw [hcongr2, hsub_t₁, intervalIntegral.integral_of_le hs't₁.le, integral_Ioc_eq_integral_Ioo]
    symm
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hσ_hi : (t₁ - s) / 2 ≤ T_f := by
      simp only [T_f]
      linarith [hs'.1, hs.1]
    have hσ_in : (t₁ - s) / 2 ∈ Icc 0 T_f := ⟨by linarith [hs.2], hσ_hi⟩
    have hf_s : f ((t₁ - s) / 2) = Ψ s := funext fun z ↦ by
      simp only [f, hσ_in, ↓reduceIte]
      rw [show t₁ - 2 * ((t₁ - s) / 2) = s by ring]
    rw [hf_s, heatKernel_convolution_eq_integral_sub]
  set τ_t : ℝ := (t₁ - t) / 2
  have hτt_pos : 0 < τ_t := half_pos (sub_pos.mpr (htt_m.trans ht_mt₁))
  have hτt_lt : τ_t < T_f := by
    simp only [τ_t, T_f]
    linarith [ht₀t]
  have ht_mem : t ∈ Ioo t₀ t_m := ⟨ht₀t, htt_m⟩
  have hW_near_t : W_near t = (2 : ℝ) • TauCeti.heatDuhamelPotential f τ_t :=
    funext fun x' ↦ by
      rw [Pi.smul_apply, smul_eq_mul]
      exact hW_near_eq ht_mem x'
  have hcd_duhamel : ContDiff ℝ 2 (TauCeti.heatDuhamelPotential f τ_t) :=
    TauCeti.contDiff_heatDuhamelPotential_of_holderWith hf_meas
      (ae_of_all _ fun σ ↦ ae_of_all _ fun z ↦ hf_bd σ z)
      (ae_of_all _ fun σ ↦ hf_hol σ) (by norm_num : (0 : ℝ≥0) < 1 / 2) hτt_pos
  have hcd_near : ContDiff ℝ 2 (W_near t) := by
    rw [hW_near_t]
    exact hcd_duhamel.const_smul (2 : ℝ)
  have hf_cont_τt : ContinuousAt (fun σ ↦ f σ x) τ_t := by
    have hca : ContinuousAt (fun σ : ℝ ↦ Ψ (t₁ - 2 * σ) x) τ_t := by
      have harg : t₁ - 2 * τ_t = t := by
        simp only [τ_t]
        ring
      have hc_lin : Continuous (fun σ : ℝ ↦ t₁ - 2 * σ) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      exact ContinuousAt.comp (g := fun s ↦ Ψ s x) (f := fun σ ↦ t₁ - 2 * σ)
        (by rwa [harg]) hc_lin.continuousAt
    refine hca.congr (Filter.eventually_of_mem (Ioo_mem_nhds hτt_pos hτt_lt) fun σ hσ ↦ ?_)
    have hmem : σ ∈ Icc 0 T_f := ⟨hσ.1.le, hσ.2.le⟩
    simp only [f, hmem, ↓reduceIte]
  have hd_duhamel : HasDerivAt (fun τ ↦ TauCeti.heatDuhamelPotential f τ x)
      (Δ (TauCeti.heatDuhamelPotential f τ_t) x + f τ_t x) τ_t :=
    TauCeti.hasDerivAt_heatDuhamelPotential hf_meas
      (ae_of_all _ fun σ ↦ ae_of_all _ fun z ↦ hf_bd σ z)
      (ae_of_all _ fun σ ↦ hf_hol σ) (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ≥0) < 2) ⟨hτt_pos, hτt_lt⟩ hf_cont_τt
  have hd_near : HasDerivAt (fun s' ↦ W_near s' x)
      (-(1 / 2 : ℝ) * Δ (W_near t) x - Ψ t x) t := by
    have hlin : HasDerivAt (fun s' : ℝ ↦ (t₁ - s') / 2) (-1 / 2 : ℝ) t := by
      refine (((hasDerivAt_const t t₁).sub (hasDerivAt_id t)).div_const 2).congr_deriv ?_
      ring
    have hcomp := (hd_duhamel.comp t hlin).const_mul 2
    have h2τt_eq : t₁ - 2 * τ_t = t := by
      simp only [τ_t]
      ring
    have hτ_mem : τ_t ∈ Icc 0 T_f := ⟨hτt_pos.le, hτt_lt.le⟩
    have hft : f τ_t x = Ψ t x := by
      simp only [f, hτ_mem, ↓reduceIte, h2τt_eq]
    have hlap : Δ (W_near t) x = 2 * Δ (TauCeti.heatDuhamelPotential f τ_t) x := by
      rw [hW_near_t, InnerProductSpace.laplacian_smul (2 : ℝ) hcd_duhamel.contDiffAt, smul_eq_mul]
    refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hft, hlap]
      ring
    · filter_upwards [Ioo_mem_nhds ht₀t htt_m] with s' hs'
      exact hW_near_eq hs' x
  -- Gradient of `W_near t`
  have hfderiv_near : ∀ v : EuclideanSpace ℝ ι,
      fderiv ℝ (W_near t) x v =
        ∫ s in Ioo t t₁,
          ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x v * Ψ s z := by
    intro v
    rw [hW_near_t, fderiv_const_smul (hcd_duhamel.differentiable (by norm_num) x),
      smul_apply, smul_eq_mul]
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ ![v]
    have hit1 := congrFun (TauCeti.iteratedFDeriv_heatDuhamelPotential hf_meas
      (ae_of_all _ fun σ ↦ ae_of_all _ fun z ↦ hf_bd σ z) hτt_pos (k := 1) le_rfl) x
    have hint_iv := TauCeti.intervalIntegrable_iteratedFDeriv_heatKernel_convolution hf_meas
      (ae_of_all _ fun σ ↦ ae_of_all _ fun z ↦ hf_bd σ z) hτt_pos (k := 1) le_rfl x
    have hev := congrArg ev hit1
    rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply, Matrix.cons_val_zero,
      ← ev.intervalIntegral_comp_comm hint_iv] at hev
    rw [hev]
    have hcongr_σ : (∫ σ in (0 : ℝ)..τ_t,
        ev (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (τ_t - σ) ⋆ f σ) x)) =
        ∫ σ in (0 : ℝ)..τ_t,
          ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel (τ_t - σ) (z - z')) x v * f σ z := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le hτt_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
      have hτσ : 0 < τ_t - σ := sub_pos.mpr hσ.2
      have hfσ_meas : AEStronglyMeasurable (f σ) :=
        (hf_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have hfσ_bd : ∀ᵐ z, ‖f σ z‖ ≤ B := ae_of_all _ fun z ↦ hf_bd σ z
      have hint_sm : Integrable (fun y : EuclideanSpace ℝ ι ↦
          (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (τ_t - σ)) y).smulRight (f σ (x - y))) := by
        simpa only [MeasureTheory.ConvolutionExistsAt,
          ContinuousMultilinearMap.smulRightL_apply] using
          MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
            (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ)
            (TauCeti.integrable_iteratedFDeriv_heatKernel hτσ 1) hfσ_meas hfσ_bd x
      rw [TauCeti.iteratedFDeriv_heatKernel_convolution hτσ hfσ_meas hfσ_bd 1 x,
        ← ev.integral_comp_comm hint_sm,
        ← integral_sub_left_eq_self (fun y : EuclideanSpace ℝ ι ↦
          ev ((iteratedFDeriv ℝ 1 (TauCeti.heatKernel (τ_t - σ)) y).smulRight
            (f σ (x - y)))) volume x]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only [ev]
      rw [ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smulRight_apply,
        iteratedFDeriv_one_apply, Matrix.cons_val_zero, smul_eq_mul, sub_sub_cancel,
        fderiv_heatKernel_sub_eq]
    rw [hcongr_σ]
    have hmul2 := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := τ_t)
      (f := fun r ↦ ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel (τ_t - r / 2) (z - z')) x v *
        f (r / 2) z) 2 0
    simp only [zero_add, mul_zero, smul_eq_mul] at hmul2
    have hc1 : 2 * (∫ σ in (0 : ℝ)..τ_t,
        ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel (τ_t - σ) (z - z')) x v * f σ z) =
        2 * ∫ σ in (0 : ℝ)..τ_t,
          ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel (τ_t - (2 * σ) / 2) (z - z')) x v *
            f ((2 * σ) / 2) z := by
      congr 1
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun σ _ ↦ ?_)
      rw [show (2 * σ) / 2 = σ by ring]
    rw [hc1, hmul2]
    have hsub_t₁ := intervalIntegral.integral_comp_sub_left
      (fun s ↦ ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x v *
        f ((t₁ - s) / 2) z) (a := (0 : ℝ)) (b := 2 * τ_t) t₁
    have h2τt : t₁ - 2 * τ_t = t := by
      simp only [τ_t]
      ring
    rw [h2τt, sub_zero] at hsub_t₁
    have hc2 : (∫ r in (0 : ℝ)..2 * τ_t,
        ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel (τ_t - r / 2) (z - z')) x v *
          f (r / 2) z) =
        ∫ r in (0 : ℝ)..2 * τ_t,
          ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel (((t₁ - r) - t) / 2) (z - z')) x v *
            f ((t₁ - (t₁ - r)) / 2) z := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r _ ↦ ?_)
      have harg1 : τ_t - r / 2 = ((t₁ - r) - t) / 2 := by
        simp only [τ_t]
        ring
      rw [harg1, show t₁ - (t₁ - r) = r by ring]
    rw [hc2, hsub_t₁, intervalIntegral.integral_of_le (htt_m.trans ht_mt₁).le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hσ_hi : (t₁ - s) / 2 ≤ T_f := by
      simp only [T_f]
      linarith [ht₀t, hs.1]
    have hσ_in : (t₁ - s) / 2 ∈ Icc 0 T_f := ⟨by linarith [hs.2], hσ_hi⟩
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [f, hσ_in, ↓reduceIte]
    rw [show t₁ - 2 * ((t₁ - s) / 2) = s by ring]
  -- Step 2: Identify `W_far s' x'` with `(TauCeti.heatKernel ((t_m - s') / 2) ⋆ g_mid) x'`
  let g_mid : EuclideanSpace ℝ ι → ℝ := fun w ↦
    ∫ s in Ioo t₁ u, ∫ z, TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z
  have hg_mid_meas : AEStronglyMeasurable g_mid := by
    have hm_inner : StronglyMeasurable (fun p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
        TauCeti.heatKernel ((p.1.2 - t_m) / 2) (p.2 - p.1.1) * Ψ p.1.2 p.2) := by
      have hm1 : Measurable (fun p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
          ((p.1.2 - t_m) / 2, p.2 - p.1.1)) :=
        ((measurable_fst.snd.sub measurable_const).div_const 2).prodMk
          (measurable_snd.sub measurable_fst.fst)
      have hm2 : Measurable (fun p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
          (p.1.2, p.2)) := measurable_fst.snd.prodMk measurable_snd
      exact ((hm_K.comp hm1).mul (hΨ_meas.comp hm2)).stronglyMeasurable
    exact hm_inner.integral_prod_right'.integral_prod_right'.aestronglyMeasurable
  set M_mid : ℝ := C_m * (2 * √(u - t₁) + (u - t₁))
  have hg_mid_bd : ∀ w, ‖g_mid w‖ ≤ M_mid := by
    intro w
    have hfar_m := hslice_int_far le_rfl w
    have hint1 : Integrable (fun s : ℝ ↦ (u - s) ^ (-1 / 2 : ℝ)) (volume.restrict (Ioo t₁ u)) :=
      (integral_Ioo_sub_rpow_neg_half ht₁u).1
    have hint2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo t₁ u)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))
    have hdom_u : Integrable (fun s : ℝ ↦ C_m * ((u - s) ^ (-1 / 2 : ℝ) + 1))
        (volume.restrict (Ioo t₁ u)) :=
      (Integrable.add hint1 hint2).const_mul C_m
    refine (norm_integral_le_of_norm_le hdom_u ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hfar_m.1 hs).2
    · rw [integral_const_mul,
        integral_add (f := fun s : ℝ ↦ (u - s) ^ (-1 / 2 : ℝ)) (g := fun _ : ℝ ↦ (1 : ℝ))
          hint1 hint2,
        (integral_Ioo_sub_rpow_neg_half ht₁u).2]
      simp [M_mid, ht₁u.le]
  -- Fubini lemma swapping `∫ w, φ w * g_mid w` with `(s, z)` integration
  have hswap_far : ∀ {φ : EuclideanSpace ℝ ι → ℝ} (hφ_int : Integrable φ),
      (∫ w, φ w * g_mid w) =
        ∫ s in Ioo t₁ u, ∫ z,
          (∫ w, φ w * TauCeti.heatKernel ((s - t_m) / 2) (z - w)) * Ψ s z := by
    intro φ hφ_int
    have hsw1 : (∫ w, φ w * g_mid w) =
        ∫ s in Ioo t₁ u, ∫ w, φ w * ∫ z, TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z := by
      have heq_in : (fun w ↦ φ w * g_mid w) =
          fun w ↦ ∫ s in Ioo t₁ u,
            φ w * ∫ z, TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z :=
        funext fun w ↦ (integral_const_mul (φ w) _).symm
      rw [heq_in]
      refine MeasureTheory.integral_integral_swap ?_
      have hm_in : StronglyMeasurable (fun p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
          TauCeti.heatKernel ((p.1.2 - t_m) / 2) (p.2 - p.1.1) * Ψ p.1.2 p.2) := by
        have hm1 : Measurable (fun p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
            ((p.1.2 - t_m) / 2, p.2 - p.1.1)) :=
          ((measurable_fst.snd.sub measurable_const).div_const 2).prodMk
            (measurable_snd.sub measurable_fst.fst)
        have hm2 : Measurable (fun p : (EuclideanSpace ℝ ι × ℝ) × EuclideanSpace ℝ ι ↦
            (p.1.2, p.2)) := measurable_fst.snd.prodMk measurable_snd
        exact ((hm_K.comp hm1).mul (hΨ_meas.comp hm2)).stronglyMeasurable
      have haesm : AEStronglyMeasurable
          (Function.uncurry fun w s ↦
            φ w * ∫ z, TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z)
          (volume.prod (volume.restrict (Ioo t₁ u))) :=
        (hφ_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
          |>.mul hm_in.integral_prod_right'.aestronglyMeasurable
      refine (integrable_prod_iff haesm).mpr ⟨?_, ?_⟩
      · exact ae_of_all _ fun w ↦ ((hslice_int_far le_rfl w).2).const_mul (φ w)
      · have hsm1 := (hm_in.integral_prod_right' (ν := volume)).norm
        refine (hφ_int.norm.mul_const M_mid).mono'
          ((hφ_int.norm.aestronglyMeasurable.mul
            (hsm1.integral_prod_right' (ν := volume.restrict (Ioo t₁ u))).aestronglyMeasurable)
            |>.congr (ae_of_all _ fun w ↦ by
              dsimp only [Pi.mul_apply, Function.uncurry_apply_pair]
              simp_rw [norm_mul]
              exact (integral_const_mul ‖φ w‖ _).symm))
          (ae_of_all _ fun w ↦ ?_)
        have hint1 : Integrable (fun s : ℝ ↦ (u - s) ^ (-1 / 2 : ℝ))
            (volume.restrict (Ioo t₁ u)) := (integral_Ioo_sub_rpow_neg_half ht₁u).1
        have hint2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo t₁ u)) :=
          integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))
        have hdom_u : Integrable (fun s : ℝ ↦ C_m * ((u - s) ^ (-1 / 2 : ℝ) + 1))
            (volume.restrict (Ioo t₁ u)) :=
          (Integrable.add hint1 hint2).const_mul C_m
        have hint_ws : Integrable
            (fun s : ℝ ↦ ‖∫ z, TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z‖)
            (volume.restrict (Ioo t₁ u)) :=
          (hslice_int_far le_rfl w).2.norm
        have hbd_ws : (∫ s in Ioo t₁ u,
            ‖∫ z, TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z‖) ≤ M_mid := by
          refine (integral_mono_ae hint_ws hdom_u ?_).trans_eq ?_
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact ((hslice_int_far le_rfl w).1 hs).2
          · rw [integral_const_mul,
              integral_add (f := fun s : ℝ ↦ (u - s) ^ (-1 / 2 : ℝ)) (g := fun _ : ℝ ↦ (1 : ℝ))
                hint1 hint2,
              (integral_Ioo_sub_rpow_neg_half ht₁u).2]
            simp [M_mid, ht₁u.le]
        have heq_w : (∫ s in Ioo t₁ u,
            ‖φ w * ∫ z, TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z‖) =
            ‖φ w‖ * ∫ s in Ioo t₁ u,
              ‖∫ z, TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z‖ := by
          simp_rw [norm_mul]
          exact integral_const_mul ‖φ w‖ _
        dsimp only [Function.uncurry_apply_pair]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_w]
        exact mul_le_mul_of_nonneg_left hbd_ws (norm_nonneg _)
    rw [hsw1]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hσ_ge : δ_m ≤ (s - t_m) / 2 := by
      simp only [δ_m]
      linarith [hs.1]
    have heq_in2 : (fun w ↦ φ w * ∫ z, TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z) =
        fun w ↦ ∫ z, φ w * (TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z) :=
      funext fun w ↦ (integral_const_mul (φ w) _).symm
    rw [heq_in2, MeasureTheory.integral_integral_swap]
    · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      have hpull : (fun w ↦ φ w * (TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z)) =
          fun w ↦ (φ w * TauCeti.heatKernel ((s - t_m) / 2) (z - w)) * Ψ s z :=
        funext fun w ↦ by ring
      rw [hpull, integral_mul_const]
    · have hm_wz : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          TauCeti.heatKernel ((s - t_m) / 2) (p.2 - p.1) * Ψ s p.2) :=
        (hm_K.comp (measurable_const.prodMk (measurable_snd.sub measurable_fst))).mul
          (hΨ_meas.comp (measurable_const.prodMk measurable_snd))
      have haesm2 : AEStronglyMeasurable
          (Function.uncurry fun w z ↦ φ w * (TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z))
          (volume.prod volume) :=
        (hφ_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
          |>.mul hm_wz.aestronglyMeasurable
      refine (integrable_prod_iff haesm2).mpr ⟨?_, ?_⟩
      · refine ae_of_all _ fun w ↦ ?_
        exact ((hslice_int_far le_rfl w).1 hs).1.const_mul (φ w)
      · refine (hφ_int.norm.mul_const (C_m * ((u - s) ^ (-1 / 2 : ℝ) + 1))).mono'
          (by
            have hsm2 := hm_wz.norm.stronglyMeasurable.integral_prod_right' (ν := volume)
            exact (hφ_int.norm.aestronglyMeasurable.mul hsm2.aestronglyMeasurable).congr
              (ae_of_all _ fun w ↦ by
                dsimp only [Pi.mul_apply, Function.uncurry_apply_pair]
                simp_rw [norm_mul]
                exact (integral_const_mul ‖φ w‖ _).symm))
          (ae_of_all _ fun w ↦ ?_)
        obtain ⟨hz_abs, hz_bd⟩ := htail_m hs hσ_ge w
        dsimp only [Function.uncurry_apply_pair]
        have heq_n : (∫ z, ‖φ w * (TauCeti.heatKernel ((s - t_m) / 2) (z - w) * Ψ s z)‖) =
            ‖φ w‖ * ∫ z, TauCeti.heatKernel ((s - t_m) / 2) (z - w) * |Ψ s z| := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [norm_mul]
          congr 1
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (TauCeti.heatKernel_pos (hδ_m.trans_le hσ_ge) _)]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_n]
        exact mul_le_mul_of_nonneg_left hz_bd (norm_nonneg _)
  have hW_far_eq : ∀ ⦃s' : ℝ⦄, s' < t_m → ∀ x' : EuclideanSpace ℝ ι,
      W_far s' x' = (TauCeti.heatKernel ((t_m - s') / 2) ⋆ g_mid) x' := by
    intro s' hs' x'
    have hτ₁_pos : 0 < (t_m - s') / 2 := half_pos (sub_pos.mpr hs')
    rw [heatKernel_convolution_eq_integral_sub,
      hswap_far ((TauCeti.integrable_heatKernel hτ₁_pos).comp_sub_right x')]
    symm
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hτ₂_pos : 0 < (s - t_m) / 2 := half_pos (sub_pos.mpr (ht_mt₁.trans hs.1))
    dsimp only
    rw [integral_heatKernel_mul_heatKernel hτ₁_pos hτ₂_pos x' z,
      show (t_m - s') / 2 + (s - t_m) / 2 = (s - s') / 2 by ring]
  have hτ_mt : 0 < (t_m - t) / 2 := half_pos (sub_pos.mpr htt_m)
  have hW_far_t : W_far t = TauCeti.heatKernel ((t_m - t) / 2) ⋆ g_mid :=
    funext fun x' ↦ hW_far_eq htt_m x'
  have hcd_far : ContDiff ℝ 2 (W_far t) := by
    rw [hW_far_t]
    exact (TauCeti.contDiff_heatKernel_convolution hτ_mt
      (ae_of_all _ hg_mid_bd)).of_le (by simp)
  have hd_far : HasDerivAt (fun s' ↦ W_far s' x) (-(1 / 2 : ℝ) * Δ (W_far t) x) t := by
    have hlin : HasDerivAt (fun s' : ℝ ↦ (t_m - s') / 2) (-1 / 2 : ℝ) t := by
      refine (((hasDerivAt_const t t_m).sub (hasDerivAt_id t)).div_const 2).congr_deriv ?_
      ring
    have hconv_d := (TauCeti.hasDerivAt_heatKernel_convolution hτ_mt
      (ae_of_all _ hg_mid_bd) x).comp t hlin
    refine (hconv_d.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hW_far_t]
      ring
    · filter_upwards [Iio_mem_nhds htt_m] with s' hs'
      exact hW_far_eq hs' x
  have hfderiv_far : ∀ v : EuclideanSpace ℝ ι,
      fderiv ℝ (W_far t) x v =
        ∫ s in Ioo t₁ u,
          ∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x v * Ψ s z := by
    intro v
    rw [hW_far_t]
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ ![v]
    have hconv := TauCeti.iteratedFDeriv_heatKernel_convolution hτ_mt hg_mid_meas
      (ae_of_all _ hg_mid_bd) 1 x
    have hint_sm : Integrable (fun y : EuclideanSpace ℝ ι ↦
        (iteratedFDeriv ℝ 1 (TauCeti.heatKernel ((t_m - t) / 2)) y).smulRight
          (g_mid (x - y))) := by
      simpa only [MeasureTheory.ConvolutionExistsAt,
        ContinuousMultilinearMap.smulRightL_apply] using
        MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
          (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ ι) ℝ)
          (TauCeti.integrable_iteratedFDeriv_heatKernel hτ_mt 1) hg_mid_meas
          (ae_of_all _ hg_mid_bd) x
    have hev := congrArg ev hconv
    rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply, Matrix.cons_val_zero,
      ← ev.integral_comp_comm hint_sm,
      ← integral_sub_left_eq_self (fun y : EuclideanSpace ℝ ι ↦
        ev ((iteratedFDeriv ℝ 1 (TauCeti.heatKernel ((t_m - t) / 2)) y).smulRight
          (g_mid (x - y)))) volume x] at hev
    have hev' : fderiv ℝ (TauCeti.heatKernel ((t_m - t) / 2) ⋆ g_mid) x v =
        ∫ w, fderiv ℝ (TauCeti.heatKernel ((t_m - t) / 2)) (x - w) v * g_mid w := by
      rw [hev]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [ev]
      rw [ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smulRight_apply,
        iteratedFDeriv_one_apply, Matrix.cons_val_zero, smul_eq_mul, sub_sub_cancel]
    have hφ_int : Integrable (fun w : EuclideanSpace ℝ ι ↦
        fderiv ℝ (TauCeti.heatKernel ((t_m - t) / 2)) (x - w) v) := by
      have hd1 := ev.integrable_comp (TauCeti.integrable_iteratedFDeriv_heatKernel
        (E := EuclideanSpace ℝ ι) hτ_mt 1)
      have hd_eq : (fun y : EuclideanSpace ℝ ι ↦
          fderiv ℝ (TauCeti.heatKernel ((t_m - t) / 2)) y v) =
          ev ∘ iteratedFDeriv ℝ 1 (TauCeti.heatKernel ((t_m - t) / 2)) :=
        funext fun y ↦ by
          dsimp only [ev, Function.comp_apply]
          rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply, Matrix.cons_val_zero]
      have hd2 : Integrable (fun y : EuclideanSpace ℝ ι ↦
          fderiv ℝ (TauCeti.heatKernel ((t_m - t) / 2)) y v) := by
        rwa [hd_eq]
      exact hd2.comp_sub_left x
    rw [hev', hswap_far hφ_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hτ₂_pos : 0 < (s - t_m) / 2 := half_pos (sub_pos.mpr (ht_mt₁.trans hs.1))
    dsimp only
    rw [← fderiv_heatKernel_add_eq_integral_mul hτ_mt hτ₂_pos x z v,
      show (t_m - t) / 2 + (s - t_m) / 2 = (s - t) / 2 by ring,
      fderiv_heatKernel_sub_eq]
  -- Step 3: Integrability of the gradient integrand on `Ioo t t₁` and `Ioo t₁ u`, and assembly
  have hW_eq_t : (fun z' ↦ backwardDuhamel Ψ t z' u) = W_near t + W_far t :=
    funext fun z' ↦ hsplit ht_mem z'
  have hcd_total : ContDiff ℝ 2 (fun z' ↦ backwardDuhamel Ψ t z' u) := by
    rw [hW_eq_t]
    exact hcd_near.add hcd_far
  have hd_total : HasDerivAt (fun s' ↦ backwardDuhamel Ψ s' x u)
      (-(1 / 2 : ℝ) * Δ (fun z' ↦ backwardDuhamel Ψ t z' u) x - Ψ t x) t := by
    have hlap_add : Δ (fun z' ↦ backwardDuhamel Ψ t z' u) x = Δ (W_near t) x + Δ (W_far t) x := by
      rw [hW_eq_t]
      exact hcd_near.contDiffAt.laplacian_add hcd_far.contDiffAt
    refine ((hd_near.add hd_far).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hlap_add]
      ring
    · filter_upwards [Ioo_mem_nhds ht₀t htt_m] with s' hs'
      exact hsplit hs' x
  have htt₁ : t < t₁ := htt_m.trans ht_mt₁
  have hint_grad : ∀ v : EuclideanSpace ℝ ι,
      IntegrableOn (fun s ↦ ∫ z,
        fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x v * Ψ s z) (Ioo t t₁) ∧
      IntegrableOn (fun s ↦ ∫ z,
        fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x v * Ψ s z) (Ioo t₁ u) := by
    intro v
    obtain ⟨A_v, hAv_pos, hAv_bd⟩ := exists_abs_leviSeed_zero_le ι ‖v‖ (norm_nonneg v)
    have hbd_v : ∀ ⦃s : ℝ⦄, t < s → ∀ z : EuclideanSpace ℝ ι,
        |leviSeed (fun _ _ ↦ v) 0 t x s z| ≤
          A_v * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) :=
      fun s hts z ↦ hAv_bd (fun _ _ ↦ le_rfl) hts x z
    have hm_Kv : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦
        leviSeed (fun _ _ ↦ v) 0 t x p.1 p.2) :=
      (measurable_leviSeed (b := fun _ _ ↦ v) (V := 0) continuous_const continuous_const).comp
        ((measurable_const (a := (t, x))).prodMk measurable_id)
    have hsm_Kv : StronglyMeasurable (fun s : ℝ ↦
        ∫ z, leviSeed (fun _ _ ↦ v) 0 t x s z * Ψ s z) :=
      (hm_Kv.mul hΨ_meas).stronglyMeasurable.integral_prod_right'
    have heq_fderiv : ∀ ⦃s : ℝ⦄, t < s →
        (∫ z, fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x v * Ψ s z) =
          ∫ z, leviSeed (fun _ _ ↦ v) 0 t x s z * Ψ s z := fun s hts ↦
      integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only
        simp [leviSeed_of_lt hts])
    refine ⟨?_, ?_⟩
    · refine IntegrableOn.congr_fun (((integrableOn_Ioo_sub_rpow_mul_sub_rpow htt₁
        (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one).const_mul (A_v * B)).mono'
        hsm_Kv.aestronglyMeasurable ?_)
        (fun s hs ↦ (heq_fderiv hs.1).symm) measurableSet_Ioo
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts_pos : 0 < s - t := sub_pos.mpr hs.1
      have hs_Icc : s ∈ Icc t₀ t₁ := ⟨(ht₀t.trans hs.1).le, hs.2.le⟩
      have hz_dom := ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ ι) hts_pos)
        |>.comp_sub_right x).const_mul (A_v * B * (s - t) ^ (-1 / 2 : ℝ))
      refine (norm_integral_le_of_norm_le hz_dom (ae_of_all _ fun z ↦ ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs, abs_mul]
        have hKz : 0 ≤ TauCeti.heatKernel (s - t) (z - x) := (TauCeti.heatKernel_pos hts_pos _).le
        refine (mul_le_mul (hbd_v hs.1 z) (hΨ_bd s hs_Icc z) (abs_nonneg _)
          (by positivity)).trans_eq ?_
        ring
      · rw [integral_const_mul, integral_sub_right_eq_self _ x,
          TauCeti.integral_heatKernel hts_pos, mul_one, sub_self, rpow_zero, mul_one,
          show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num]
    · set c_far : ℝ := A_v * (t₁ - t) ^ (-1 / 2 : ℝ) * C_m
      have hdom_far := ((integral_Ioo_sub_rpow_neg_half ht₁u).1.add
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))).const_mul c_far
      refine IntegrableOn.congr_fun (hdom_far.mono' hsm_Kv.aestronglyMeasurable ?_)
        (fun s hs ↦ (heq_fderiv (htt₁.trans hs.1)).symm) measurableSet_Ioo
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : t < s := htt₁.trans hs.1
      have hts_pos : 0 < s - t := sub_pos.mpr hts
      have hσ_ge : δ_m ≤ s - t := by
        simp only [δ_m, t_m]
        linarith [hs.1, htt_m, ht_mt₁]
      obtain ⟨hz_abs, hz_bd⟩ := htail_m hs hσ_ge x
      have hrp_le : (s - t) ^ (-1 / 2 : ℝ) ≤ (t₁ - t) ^ (-1 / 2 : ℝ) :=
        rpow_le_rpow_of_nonpos (sub_pos.mpr htt₁) (by linarith [hs.1]) (by norm_num)
      have hz_dom := hz_abs.const_mul (A_v * (t₁ - t) ^ (-1 / 2 : ℝ))
      refine (norm_integral_le_of_norm_le hz_dom (ae_of_all _ fun z ↦ ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_mul]
        have hseed_le : |leviSeed (fun _ _ ↦ v) 0 t x s z| ≤
            A_v * (t₁ - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) :=
          (hbd_v hts z).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrp_le hAv_pos.le) (TauCeti.heatKernel_pos hts_pos _).le)
        refine (mul_le_mul_of_nonneg_right hseed_le (abs_nonneg _)).trans_eq ?_
        ring
      · rw [integral_const_mul]
        refine (mul_le_mul_of_nonneg_left hz_bd (by positivity)).trans_eq ?_
        simp only [c_far, Pi.add_apply]
        ring
  have hint_total : ∀ v : EuclideanSpace ℝ ι,
      IntegrableOn
        (fun s ↦ ∫ z,
          fderiv ℝ (fun z' ↦ TauCeti.heatKernel ((s - t) / 2) (z - z')) x v * Ψ s z)
        (Ioo t u) := fun v ↦ by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le htu.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le htt₁.le).mpr (hint_grad v).1).trans
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁u.le).mpr (hint_grad v).2)
  refine ⟨hcd_total, hd_total, fun v ↦ ?_, hint_total⟩
  rw [hW_eq_t, fderiv_add (hcd_near.differentiable (by norm_num) x)
    (hcd_far.differentiable (by norm_num) x), add_apply,
    hfderiv_near v, hfderiv_far v,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htt₁.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₁u.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htu.le]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le htt₁.le).mpr (hint_grad v).1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁u.le).mpr (hint_grad v).2)

end TauCeti.PDE
