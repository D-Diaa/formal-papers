/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interpolation.MixedLp

import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-!
# Benedek–Panzone Mixed-Norm Riesz–Thorin Interpolation

This module proves the **Benedek–Panzone mixed-norm Riesz–Thorin interpolation theorem** for
operators from `L^p(μ)` into mixed-norm spaces `L^q(ν₁; L^r(ν₂))` (defined in
`PaperLib.Analysis.Interpolation.MixedLp`), together with corollaries for positive monotone
linear operators on `ℝ≥0∞`-valued measurable functions and dominated real operators, as well as
witnesses showing order sensitivity of `eProdLpNorm` and constant sharpness on `Fin 2`.

## Main declarations

- `MeasureTheory.eProdLpNorm_le_rpow_mul_rpow_mul_eLpNorm`: Benedek–Panzone mixed-norm
  Riesz–Thorin interpolation for complex linear operators on simple functions.
- `MeasureTheory.eProdLpNorm_ennreal_le_rpow_mul_rpow_mul_eLpNorm`: Benedek–Panzone mixed-norm
  interpolation for positive monotone linear operators on measurable `ℝ≥0∞`-valued functions.
- `MeasureTheory.eProdLpNorm_real_le_rpow_mul_rpow_mul_eLpNorm`: Benedek–Panzone mixed-norm
  interpolation for real-valued outputs dominated by a positive monotone linear operator.
- `MeasureTheory.exists_eProdLpNorm_swap_ne`: witness that `L^∞(L^1)` and `L^1(L^∞)` differ.
- `MeasureTheory.exists_mixedRieszThorin_sharp_fin2`: constant-sharpness witness on `Fin 2`.
-/

@[expose] public section

open Filter Complex Set Function
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Analytic Family and Product-Partition Helpers -/

section MixedRieszThorinHelpers

variable {α β₁ β₂ γ : Type*} [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂]
  [MeasurableSpace γ]

private noncomputable def bpPowSign (w c : ℂ) : ℂ :=
  c / (‖c‖ : ℂ) * exp (w * (Real.log ‖c‖ : ℂ))

private theorem bpPowSign_one (c : ℂ) : bpPowSign 1 c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [bpPowSign]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [bpPowSign, one_mul, ← ofReal_exp, Real.exp_log hpos,
      div_mul_cancel₀ _ (ofReal_ne_zero.2 hpos.ne')]

private theorem bpPowSign_zero_right (w : ℂ) : bpPowSign w 0 = 0 := by simp [bpPowSign]

private theorem norm_bpPowSign_le (w c : ℂ) : ‖bpPowSign w c‖ ≤ ‖c‖ ^ w.re := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [bpPowSign_zero_right, Real.rpow_nonneg]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [bpPowSign, norm_mul, norm_div, norm_exp, norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne', one_mul, Real.rpow_def_of_pos hpos]
    simp [mul_comm]

private theorem norm_bpPowSign_le_exp (w c : ℂ) :
    ‖bpPowSign w c‖ ≤ Real.exp (|w.re| * |Real.log ‖c‖|) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [bpPowSign_zero_right]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [bpPowSign, norm_mul, norm_div, norm_exp, norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne', one_mul]
    gcongr
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans (abs_mul _ _).le

private noncomputable def bpSlope (a₀ a₁ θ : ℝ) : ℝ :=
  (a₁ - a₀) / ((1 - θ) * a₀ + θ * a₁)

private noncomputable def bpExpo (a₀ a₁ θ : ℝ) (z : ℂ) : ℂ :=
  1 + (z - θ) * (bpSlope a₀ a₁ θ : ℂ)

private theorem re_bpExpo (a₀ a₁ θ : ℝ) (z : ℂ) :
    (bpExpo a₀ a₁ θ z).re = 1 + (z.re - θ) * bpSlope a₀ a₁ θ := by
  simp [bpExpo]

private theorem bpExpo_self (a₀ a₁ θ : ℝ) : bpExpo a₀ a₁ θ θ = 1 := by simp [bpExpo]

private theorem re_bpExpo_mul {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (z : ℂ) :
    (bpExpo a₀ a₁ θ z).re * ((1 - θ) * a₀ + θ * a₁) = (1 - z.re) * a₀ + z.re * a₁ := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  rw [re_bpExpo, bpSlope]
  rcases eq_or_ne ((1 - θ) * a₀ + θ * a₁) 0 with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp
  · rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha]; ring

private theorem re_bpExpo_nonneg {a₀ a₁ θ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ} (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (bpExpo a₀ a₁ θ z).re := by
  have h := re_bpExpo_mul ha₀ ha₁ hθ z
  obtain ⟨hθ0, hθ1⟩ := hθ
  have ha : 0 ≤ (1 - θ) * a₀ + θ * a₁ := by have := sub_pos.2 hθ1; positivity
  rcases ha.eq_or_lt with ha | ha
  · obtain ⟨rfl, rfl⟩ : a₀ = 0 ∧ a₁ = 0 := by
      constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
    simp [re_bpExpo, bpSlope]
  · have : 0 ≤ (1 - z.re) * a₀ + z.re * a₁ := by
      have := hz.1; have := sub_nonneg.2 hz.2; positivity
    nlinarith

private theorem abs_re_bpExpo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) : |(bpExpo a₀ a₁ θ z).re| ≤ 1 + |bpSlope a₀ a₁ θ| := by
  rw [re_bpExpo]
  have h1 : |z.re - θ| ≤ 1 := abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
  calc _ ≤ |(1 : ℝ)| + |(z.re - θ) * bpSlope a₀ a₁ θ| := abs_add_le _ _
    _ ≤ 1 + 1 * |bpSlope a₀ a₁ θ| := by rw [abs_one, abs_mul]; gcongr
    _ = _ := by ring

private theorem norm_bpPowSign_bpExpo_le {a₀ a₁ θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) :
    ‖bpPowSign (bpExpo a₀ a₁ θ z) c‖ ≤ Real.exp ((1 + |bpSlope a₀ a₁ θ|) * |Real.log ‖c‖|) :=
  (norm_bpPowSign_le_exp _ _).trans (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (abs_re_bpExpo_le hθ hz) (abs_nonneg _)))

private theorem ofReal_re_bpExpo_mul_inv {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (bpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z).re * s⁻¹ =
      ENNReal.ofReal (1 - z.re) * s₀⁻¹ + ENNReal.ofReal z.re * s₁⁻¹ := by
  have h₀ : s₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₀
  have h₁ : s₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₁
  have hz1 : 0 ≤ 1 - z.re := sub_nonneg.2 hz.2
  have hre := re_bpExpo_mul (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ z
  have hnn := re_bpExpo_nonneg (ENNReal.toReal_nonneg (a := s₀⁻¹))
    (ENNReal.toReal_nonneg (a := s₁⁻¹)) hθ hz
  have h0 : (0 : ℝ) ≤ (s₀⁻¹).toReal := ENNReal.toReal_nonneg
  have h1 : (0 : ℝ) ≤ (s₁⁻¹).toReal := ENNReal.toReal_nonneg
  rw [TauCeti.inv_eq_ofReal_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs,
    ← ENNReal.ofReal_mul hnn, hre,
    ENNReal.ofReal_add (mul_nonneg hz1 h0) (mul_nonneg hz.1 h1),
    ENNReal.ofReal_mul hz1, ENNReal.ofReal_mul hz.1,
    ENNReal.ofReal_toReal h₀, ENNReal.ofReal_toReal h₁]

private noncomputable def bpFiberInd (u : SimpleFunc α ℂ) (c : ℂ) : SimpleFunc α ℂ :=
  (SimpleFunc.const α (1 : ℂ)).restrict (u ⁻¹' {c})

private theorem bpFiberInd_apply (u : SimpleFunc α ℂ) (c : ℂ) (x : α) :
    bpFiberInd u c x = if u x = c then 1 else 0 := by
  simp only [bpFiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c),
    SimpleFunc.coe_const]
  by_cases h : u x = c <;> simp [h]

private theorem smul_bpFiberInd (u : SimpleFunc α ℂ) (a c : ℂ) :
    a • bpFiberInd u c = (SimpleFunc.const α a).restrict (u ⁻¹' {c}) := by
  ext x
  simp [bpFiberInd_apply, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), Set.indicator]

private theorem map_eq_sum_bpFiberInd (u : SimpleFunc α ℂ) (ψ : ℂ → ℂ) :
    u.map ψ = ∑ c ∈ u.range, ψ c • bpFiberInd u c := by
  simp_rw [smul_bpFiberInd]; exact u.map_eq_sum_restrict_const ψ

private theorem eLpNorm_map_bpPowSign_le_one {ρ : Measure α} (u : SimpleFunc α ℂ)
    {s t : ℝ≥0∞} {w : ℂ} (hw : 0 ≤ w.re) (ht : t⁻¹ = ENNReal.ofReal w.re * s⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) : eLpNorm (u.map (bpPowSign w)) t ρ ≤ 1 :=
  (TauCeti.eLpNorm_le_eLpNorm_rpow hw (u.map _).aestronglyMeasurable ht
    (ae_of_all _ fun x ↦ norm_bpPowSign_le w (u x))).trans (ENNReal.rpow_le_one hu hw)

private theorem memLp_bpFiberInd {ρ : Measure α} (u : SimpleFunc α ℂ) {t : ℝ≥0∞} {w c : ℂ}
    (hc : c ≠ 0) (hu : MemLp (u.map (bpPowSign w)) t ρ) : MemLp (bpFiberInd u c) t ρ := by
  have hne : bpPowSign w c ≠ 0 := by
    have : (c / (‖c‖ : ℂ)) ≠ 0 := div_ne_zero hc (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    simpa [bpPowSign] using this
  refine hu.of_le_mul (bpFiberInd u c).aestronglyMeasurable (c := ‖bpPowSign w c‖⁻¹)
    (ae_of_all _ fun x ↦ ?_)
  rw [bpFiberInd_apply, SimpleFunc.map_apply]
  split_ifs with h
  · rw [h, norm_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · simp only [norm_zero]; positivity

private theorem eLpNorm_map_bpPowSign_re_zero {ρ : Measure α} (u : SimpleFunc α ℂ)
    {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 0) :
    eLpNorm (u.map (bpPowSign (bpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₀ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_bpPowSign_le_one u
    (re_bpExpo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz') ?_ hu
  rw [ofReal_re_bpExpo_mul_inv hs₀ hs₁ hθ hs hz', hz]; simp

private theorem eLpNorm_map_bpPowSign_re_one {ρ : Measure α} (u : SimpleFunc α ℂ)
    {s₀ s₁ s : ℝ≥0∞} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹)
    (hu : eLpNorm u s ρ ≤ 1) {z : ℂ} (hz : z.re = 1) :
    eLpNorm (u.map (bpPowSign (bpExpo (s₀⁻¹).toReal (s₁⁻¹).toReal θ z))) s₁ ρ ≤ 1 := by
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [hz]
  refine eLpNorm_map_bpPowSign_le_one u
    (re_bpExpo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz') ?_ hu
  rw [ofReal_re_bpExpo_mul_inv hs₀ hs₁ hθ hs hz', hz]; simp

private theorem map_bpPowSign_one (u : SimpleFunc α ℂ) : u.map (bpPowSign 1) = u :=
  SimpleFunc.ext fun x ↦ bpPowSign_one (u x)

private noncomputable def bpPart {δ : Type*} [AddCommMonoid δ] {K : ℕ}
    (A : Fin K → Set γ) (v : Fin K → δ) (x : γ) : δ :=
  ∑ i, (A i).indicator (fun _ ↦ v i) x

private noncomputable def bpProdPart {m n : ℕ} (A : Fin m → Set β₁) (B : Fin n → Set β₂)
    (c : Fin m → Fin n → ℂ) (z : β₁ × β₂) : ℂ :=
  ∑ i, ∑ j, (A i ×ˢ B j).indicator (fun _ ↦ c i j) z

omit [MeasurableSpace γ] in
private theorem bpPart_apply_of_mem {δ : Type*} [AddCommMonoid δ] {K : ℕ}
    {A : Fin K → Set γ} (hA : Pairwise (Disjoint on A)) (v : Fin K → δ) {i : Fin K} {x : γ}
    (hx : x ∈ A i) : bpPart A v x = v i := by
  rw [bpPart, Finset.sum_eq_single i]
  · simp [hx]
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hj ↦ Set.disjoint_left.1 (hA hji) hj hx) _
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [MeasurableSpace γ] in
private theorem bpPart_apply_of_notMem {δ : Type*} [AddCommMonoid δ] {K : ℕ}
    {A : Fin K → Set γ} (v : Fin K → δ) {x : γ} (hx : ∀ i, x ∉ A i) : bpPart A v x = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hx i) _

private theorem aestronglyMeasurable_bpPart {E : Type*} [NormedAddCommGroup E] {ρ : Measure γ}
    {K : ℕ} {A : Fin K → Set γ} (hAm : ∀ i, MeasurableSet (A i)) (v : Fin K → E) :
    AEStronglyMeasurable (bpPart A v) ρ := by
  have : bpPart A v = ∑ i, (A i).indicator (fun _ ↦ v i) := by ext x; simp [bpPart]
  rw [this]
  exact Finset.aestronglyMeasurable_sum _ fun i _ ↦ aestronglyMeasurable_const.indicator (hAm i)

private theorem eLpNorm_bpPart_lt_top {E : Type*} [NormedAddCommGroup E] {ρ : Measure γ} {K : ℕ}
    {A : Fin K → Set γ} (hAm : ∀ i, MeasurableSet (A i)) (hAfin : ∀ i, ρ (A i) < ∞)
    (v : Fin K → E) {p : ℝ≥0∞} : eLpNorm (bpPart A v) p ρ < ∞ :=
  (memLp_finsetSum Finset.univ fun i _ ↦
    memLp_indicator_const p (hAm i).nullMeasurableSet (v i) (Or.inr (hAfin i).ne)).eLpNorm_lt_top

omit [MeasurableSpace β₁] in
private theorem eLpNorm_bpProdPart_snd {ν₂ : Measure β₂} {m n : ℕ} {A : Fin m → Set β₁}
    {B : Fin n → Set β₂} (hA : Pairwise (Disjoint on A)) (c : Fin m → Fin n → ℂ)
    (r : ℝ≥0∞) (x : β₁) :
    eLpNorm (fun y ↦ bpProdPart A B c (x, y)) r ν₂ =
      bpPart A (fun i ↦ eLpNorm (bpPart B (c i)) r ν₂) x := by
  by_cases hx : ∃ i, x ∈ A i
  · obtain ⟨i, hxi⟩ := hx
    rw [bpPart_apply_of_mem hA _ hxi]
    congr 1; ext y; simp only [bpProdPart, bpPart]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hy : y ∈ B j <;> simp [hxi, hy]
    · intro k _ hki
      exact Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem
        (fun (h : (x, y) ∈ A k ×ˢ B j) ↦ Set.disjoint_left.1 (hA hki) h.1 hxi) _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · push Not at hx
    rw [bpPart_apply_of_notMem _ hx]
    have h0 : (fun y ↦ bpProdPart A B c (x, y)) = 0 := by
      ext y; exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Set.indicator_of_notMem (fun (h : (x, y) ∈ A i ×ˢ B j) ↦ hx i h.1) _
    rw [h0, eLpNorm_zero]

private theorem eProdLpNorm_bpProdPart_eq_real {ν₁ : Measure β₁} {ν₂ : Measure β₂} {m n : ℕ}
    {A : Fin m → Set β₁} {B : Fin n → Set β₂} (hAm : ∀ i, MeasurableSet (A i))
    (hA : Pairwise (Disjoint on A)) (hBm : ∀ j, MeasurableSet (B j))
    (hBfin : ∀ j, ν₂ (B j) < ∞) (c : Fin m → Fin n → ℂ) (q r : ℝ≥0∞) :
    eProdLpNorm (bpProdPart A B c) q r ν₁ ν₂ =
      eLpNorm (bpPart A (fun i ↦ (eLpNorm (bpPart B (c i)) r ν₂).toReal)) q ν₁ := by
  rw [eProdLpNorm_def, ← eLpNorm_eNorm _ (aestronglyMeasurable_bpPart hAm _)]
  congr 1; ext x
  rw [eLpNorm_bpProdPart_snd hA c r x]
  by_cases hx : ∃ i, x ∈ A i
  · obtain ⟨i, hxi⟩ := hx
    rw [bpPart_apply_of_mem hA _ hxi, bpPart_apply_of_mem hA _ hxi,
      ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (eLpNorm_bpPart_lt_top hBm hBfin (c i)).ne]
  · push Not at hx
    rw [bpPart_apply_of_notMem _ hx, bpPart_apply_of_notMem _ hx, eNorm_zero]

/-- Mixed-norm scaling estimate for the two-parameter analytic family on a product partition:
if `1/r_k' = α/r'` and `1/q_k' = β/q'`, then the `L^{q_k'}(L^{r_k'})` norm of the deformed
product-simple function is at most `1`. -/
private theorem eProdLpNorm_bpCell_le_one {ν₁ : Measure β₁} {ν₂ : Measure β₂} {m n : ℕ}
    {A : Fin m → Set β₁} {B : Fin n → Set β₂}
    (hAm : ∀ i, MeasurableSet (A i)) (hA : Pairwise (Disjoint on A))
    (hBm : ∀ j, MeasurableSet (B j)) (hBfin : ∀ j, ν₂ (B j) < ∞)
    (hB : Pairwise (Disjoint on B)) {c' : Fin m → Fin n → ℂ}
    {q' r' qk' rk' : ℝ≥0∞} (hr' : 1 ≤ r')
    (hc'_null : ∀ i j, c' i j ≠ 0 → ν₂ (B j) ≠ 0)
    (hc'_le : eProdLpNorm (bpProdPart A B c') q' r' ν₁ ν₂ ≤ 1)
    {wQ wR : ℂ} (hβ : 0 ≤ wQ.re) (hα : 0 ≤ wR.re)
    (hqk' : qk'⁻¹ = ENNReal.ofReal wQ.re * q'⁻¹)
    (hrk'eq : rk'⁻¹ = ENNReal.ofReal wR.re * r'⁻¹) :
    eProdLpNorm (bpProdPart A B fun i j ↦ if c' i j = 0 then 0 else
      bpPowSign wR (c' i j) *
        exp ((wQ - wR) * (Real.log (eLpNorm (bpPart B (c' i)) r' ν₂).toReal : ℂ)))
      qk' rk' ν₁ ν₂ ≤ 1 := by
  let N : Fin m → ℝ := fun i ↦ (eLpNorm (bpPart B (c' i)) r' ν₂).toReal
  let d : Fin m → Fin n → ℂ := fun i j ↦ if c' i j = 0 then 0 else
    bpPowSign wR (c' i j) * exp ((wQ - wR) * (Real.log (N i) : ℂ))
  have hr'0 : r' ≠ 0 := (zero_lt_one.trans_le hr').ne'
  have hNi_lt : ∀ i, eLpNorm (bpPart B (c' i)) r' ν₂ < ∞ := fun i ↦
    eLpNorm_bpPart_lt_top hBm hBfin (c' i)
  have hNi_pos : ∀ i j, c' i j ≠ 0 → 0 < N i := by
    intro i j hne
    refine ENNReal.toReal_pos (fun h0 ↦ ?_) (hNi_lt i).ne
    have hzero : bpPart B (c' i) =ᵐ[ν₂] 0 := (eLpNorm_eq_zero_iff hr'0).1 h0
    have hsub : B j ⊆ {y | bpPart B (c' i) y ≠ 0} := fun y hy ↦ by
      change bpPart B (c' i) y ≠ 0
      rw [bpPart_apply_of_mem hB _ hy]; exact hne
    exact hc'_null i j hne (measure_mono_null hsub hzero)
  -- Step 1: inner `L^{rk'}` bound on each fiber `i`.
  have hinner : ∀ i, (eLpNorm (bpPart B (d i)) rk' ν₂).toReal ≤ N i ^ wQ.re := by
    intro i
    by_cases hNi0 : N i = 0
    · have hdi0 : bpPart B (d i) = 0 := by
        ext y; exact Finset.sum_eq_zero fun j _ ↦ by
          have hc0 : c' i j = 0 := by
            by_contra hne; exact hNi0.not_gt (hNi_pos i j hne)
          simp [d, hc0]
      rw [hdi0, eLpNorm_zero, ENNReal.toReal_zero]
      exact Real.rpow_nonneg ENNReal.toReal_nonneg _
    · have hNi : 0 < N i := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hNi0)
      let K : ℝ := N i ^ (wQ.re - wR.re)
      have hKpos : 0 < K := Real.rpow_pos_of_pos hNi _
      have hpt : ∀ y, ‖K⁻¹ • bpPart B (d i) y‖ ≤ ‖bpPart B (c' i) y‖ ^ wR.re := by
        intro y
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hKpos.le)]
        by_cases hy : ∃ j, y ∈ B j
        · obtain ⟨j, hyj⟩ := hy
          rw [bpPart_apply_of_mem hB _ hyj, bpPart_apply_of_mem hB _ hyj]
          dsimp only [d]
          split_ifs with hcij
          · simp [Real.rpow_nonneg]
          · rw [norm_mul, norm_exp]
            have hexp : ((wQ - wR) * (Real.log (N i) : ℂ)).re =
                Real.log (N i) * (wQ.re - wR.re) := by simp [mul_comm]
            rw [hexp, ← Real.rpow_def_of_pos hNi]
            calc K⁻¹ * (‖bpPowSign wR (c' i j)‖ * K)
                = ‖bpPowSign wR (c' i j)‖ := by field_simp [hKpos.ne']
              _ ≤ ‖c' i j‖ ^ wR.re := norm_bpPowSign_le wR (c' i j)
        · push Not at hy
          rw [bpPart_apply_of_notMem _ hy, bpPart_apply_of_notMem _ hy, norm_zero, mul_zero]
          exact Real.rpow_nonneg le_rfl _
      have hscale : eLpNorm (bpPart B (d i)) rk' ν₂ =
          ENNReal.ofReal K * eLpNorm (fun y ↦ K⁻¹ • bpPart B (d i) y) rk' ν₂ := by
        have hfun : bpPart B (d i) = K • (fun y ↦ K⁻¹ • bpPart B (d i) y) := by
          ext y; rw [Pi.smul_apply, smul_smul, mul_inv_cancel₀ hKpos.ne', one_smul]
        conv_lhs => rw [hfun]
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hKpos.le]
      have hle_enn : eLpNorm (bpPart B (d i)) rk' ν₂ ≤ ENNReal.ofReal (N i ^ wQ.re) := by
        rw [hscale]
        have hstep := TauCeti.eLpNorm_le_eLpNorm_rpow (μ := ν₂) hα
          ((aestronglyMeasurable_bpPart hBm (d i)).const_smul K⁻¹) hrk'eq (ae_of_all _ hpt)
        calc ENNReal.ofReal K * eLpNorm (fun y ↦ K⁻¹ • bpPart B (d i) y) rk' ν₂
            ≤ ENNReal.ofReal K * eLpNorm (bpPart B (c' i)) r' ν₂ ^ wR.re := by
              gcongr; exact hstep
          _ = ENNReal.ofReal K * ENNReal.ofReal (N i) ^ wR.re := by
              rw [ENNReal.ofReal_toReal (hNi_lt i).ne]
          _ = ENNReal.ofReal (K * N i ^ wR.re) := by
              rw [ENNReal.ofReal_mul hKpos.le, ENNReal.ofReal_rpow_of_pos hNi]
          _ = ENNReal.ofReal (N i ^ wQ.re) := by
              dsimp only [K]; rw [← Real.rpow_add hNi, sub_add_cancel]
      have hres := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg hNi.le _)] at hres
  -- Step 2: outer `L^{qk'}` bound via `TauCeti.eLpNorm_le_eLpNorm_rpow`.
  rw [eProdLpNorm_bpProdPart_eq_real hAm hA hBm hBfin d qk' rk']
  have houter : ∀ x, ‖bpPart A (fun i ↦ (eLpNorm (bpPart B (d i)) rk' ν₂).toReal) x‖ ≤
      ‖bpPart A N x‖ ^ wQ.re := by
    intro x
    by_cases hx : ∃ i, x ∈ A i
    · obtain ⟨i, hxi⟩ := hx
      rw [bpPart_apply_of_mem hA _ hxi, bpPart_apply_of_mem hA _ hxi,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact hinner i
    · push Not at hx
      rw [bpPart_apply_of_notMem _ hx, bpPart_apply_of_notMem _ hx, norm_zero]
      exact Real.rpow_nonneg le_rfl _
  have hbase : eLpNorm (bpPart A N) q' ν₁ ≤ 1 := by
    rwa [← eProdLpNorm_bpProdPart_eq_real hAm hA hBm hBfin c' q' r']
  exact (TauCeti.eLpNorm_le_eLpNorm_rpow hβ (aestronglyMeasurable_bpPart hAm _) hqk'
    (ae_of_all _ houter)).trans (ENNReal.rpow_le_one hbase hβ)

/-- Three-lines pairing bound for a unit-norm simple function `f` and a unit-norm product-simple
function `g`. -/
private theorem norm_integral_mul_le_of_mixed_le_one {μ : Measure α} {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SigmaFinite ν₂]
    (T : SimpleFunc α ℂ →ₗ[ℂ] (β₁ × β₂ →ₘ[ν₁.prod ν₂] ℂ))
    {p₀ p₁ p q₀ q₁ q₀' q₁' q' r₀ r₁ r₀' r₁' r' : ℝ≥0∞}
    [hq₀ : q₀.HolderConjugate q₀'] [hq₁ : q₁.HolderConjugate q₁']
    [hr₀ : r₀.HolderConjugate r₀'] [hr₁ : r₁.HolderConjugate r₁']
    (hr'1 : 1 ≤ r') (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ) * q₀'⁻¹ + ENNReal.ofReal θ * q₁'⁻¹)
    (hr' : r'⁻¹ = ENNReal.ofReal (1 - θ) * r₀'⁻¹ + ENNReal.ofReal θ * r₁'⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eProdLpNorm (T f) q₀ r₀ ν₁ ν₂ ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eProdLpNorm (T f) q₁ r₁ ν₁ ν₂ ≤ M₁ * eLpNorm f p₁ μ)
    {f : SimpleFunc α ℂ} (hf : eLpNorm f p μ ≤ 1) {g : β₁ × β₂ → ℂ}
    (hgps : IsProductSimpleFunc ν₁ ν₂ g) (hg : eProdLpNorm g q' r' ν₁ ν₂ ≤ 1) :
    ‖∫ z, T f z * g z ∂(ν₁.prod ν₂)‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
  obtain ⟨m, n, A, B, c, hAm, hAfin, hAdisj, hBm, hBfin, hBdisj, hgeq⟩ := hgps
  have hq₀'0 : q₀' ≠ 0 := hq₀.symm.ne_zero
  have hq₁'0 : q₁' ≠ 0 := hq₁.symm.ne_zero
  have hr₀'0 : r₀' ≠ 0 := hr₀.symm.ne_zero
  have hr₁'0 : r₁' ≠ 0 := hr₁.symm.ne_zero
  let c' : Fin m → Fin n → ℂ := fun i j ↦ if ν₁ (A i) = 0 ∨ ν₂ (B j) = 0 then 0 else c i j
  have hgc' : g =ᵐ[ν₁.prod ν₂] bpProdPart A B c' := by
    have hcell : ∀ i j, (A i ×ˢ B j).indicator (fun _ ↦ c i j) =ᵐ[ν₁.prod ν₂]
        (A i ×ˢ B j).indicator (fun _ ↦ c' i j) := by
      intro i j
      by_cases h0 : ν₁ (A i) = 0 ∨ ν₂ (B j) = 0
      · have hnull : (ν₁.prod ν₂) (A i ×ˢ B j) = 0 := by
          rw [Measure.prod_prod]; rcases h0 with h | h <;> simp [h]
        have hzero : (A i ×ˢ B j).indicator (fun _ ↦ c i j) =ᵐ[ν₁.prod ν₂] 0 :=
          Set.indicator_ae_eq_zero.2 (measure_mono_null Set.inter_subset_left hnull)
        refine hzero.trans (Eventually.of_forall fun z ↦ ?_)
        simp [c', h0]
      · simp [c', h0]
    have hsum := eventuallyEq_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
      eventuallyEq_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦ hcell i j
    filter_upwards [hsum] with z hz
    rw [hgeq z]; simpa [bpProdPart, Finset.sum_apply] using hz
  have hc'_le : eProdLpNorm (bpProdPart A B c') q' r' ν₁ ν₂ ≤ 1 := by
    rwa [← eProdLpNorm_congr_ae hgc']
  have hc'_null : ∀ i j, c' i j ≠ 0 → ν₂ (B j) ≠ 0 := fun i j hne h0 ↦
    hne (by simp [c', h0])
  let N : Fin m → ℝ := fun i ↦ (eLpNorm (bpPart B (c' i)) r' ν₂).toReal
  set P := bpExpo (p₀⁻¹).toReal (p₁⁻¹).toReal θ with hP
  set Q := bpExpo (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ with hQ
  set R := bpExpo (r₀'⁻¹).toReal (r₁'⁻¹).toReal θ with hR
  let cellCoeff : ℂ → Fin m → Fin n → ℂ := fun z i j ↦ if c' i j = 0 then 0 else
    bpPowSign (R z) (c' i j) * exp ((Q z - R z) * (Real.log (N i) : ℂ))
  -- Integrability of each basis pairing `T (bpFiberInd f a) * 1_{A i × B j}`.
  have hint : ∀ a ∈ f.range, a ≠ 0 → ∀ i j, Integrable
      (fun x ↦ T (bpFiberInd f a) x * (A i ×ˢ B j).indicator (fun _ ↦ (1 : ℂ)) x)
      (ν₁.prod ν₂) := by
    intro a _ ha i j
    have hχ : MemLp (bpFiberInd f a) p₀ μ :=
      memLp_bpFiberInd f (w := P 0) ha <| memLp_iff.2 <|
        (eLpNorm_map_bpPowSign_re_zero f hp₀ hp₁ hθ hp hf (by simp)).trans_lt ENNReal.one_lt_top
    have hTfin : eProdLpNorm (T (bpFiberInd f a)) q₀ r₀ ν₁ ν₂ ≠ ∞ :=
      ((h₀ _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hχ.eLpNorm_lt_top)).ne
    have hion := integrableOn_prod_of_eProdLpNorm_ne_top hq₀.one_le hr₀.one_le
      (T (bpFiberInd f a)).aestronglyMeasurable hTfin (hAm i) (hAfin i) (hBm j) (hBfin j)
    have heq : (fun x ↦ T (bpFiberInd f a) x * (A i ×ˢ B j).indicator (fun _ ↦ (1 : ℂ)) x) =
        (A i ×ˢ B j).indicator (T (bpFiberInd f a)) := by
      ext x; by_cases hx : x ∈ A i ×ˢ B j <;> simp [hx]
    rw [heq]
    exact hion.integrable_indicator ((hAm i).prod (hBm j))
  let I : ℂ → Fin m → Fin n → ℂ := fun a i j ↦
    ∫ x, T (bpFiberInd f a) x * (A i ×ˢ B j).indicator (fun _ ↦ (1 : ℂ)) x ∂(ν₁.prod ν₂)
  let Φ : ℂ → ℂ := fun z ↦
    ∑ a ∈ f.range, ∑ i : Fin m, ∑ j : Fin n, bpPowSign (P z) a * cellCoeff z i j * I a i j
  have hΦ : ∀ z, Φ z = ∫ x, T (f.map (bpPowSign (P z))) x *
      bpProdPart A B (cellCoeff z) x ∂(ν₁.prod ν₂) := by
    intro z
    have hT : ⇑(T (f.map (bpPowSign (P z)))) =ᵐ[ν₁.prod ν₂]
        fun x ↦ ∑ a ∈ f.range, bpPowSign (P z) a * T (bpFiberInd f a) x := by
      rw [map_eq_sum_bpFiberInd, map_sum]; simp_rw [map_smul]
      filter_upwards [(AEEqFun.coeFn_finsetSum _ _).trans
        (eventuallyEq_sum fun a _ ↦ AEEqFun.coeFn_smul (bpPowSign (P z) a) (T (bpFiberInd f a)))]
        with x hx
      rw [hx, Finset.sum_apply]; simp_rw [Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ a ∈ f.range, ∀ i j, Integrable (fun x ↦
        bpPowSign (P z) a * cellCoeff z i j *
          (T (bpFiberInd f a) x * (A i ×ˢ B j).indicator (fun _ ↦ (1 : ℂ)) x))
        (ν₁.prod ν₂) := by
      intro a ha i j
      rcases eq_or_ne a 0 with rfl | ha0
      · simp [bpPowSign_zero_right]
      · exact (hint a ha ha0 i j).const_mul _
    symm
    calc ∫ x, T (f.map (bpPowSign (P z))) x * bpProdPart A B (cellCoeff z) x ∂(ν₁.prod ν₂)
        = ∫ x, ∑ a ∈ f.range, ∑ i : Fin m, ∑ j : Fin n,
            bpPowSign (P z) a * cellCoeff z i j *
              (T (bpFiberInd f a) x * (A i ×ˢ B j).indicator (fun _ ↦ (1 : ℂ)) x)
            ∂(ν₁.prod ν₂) := by
          refine integral_congr_ae ?_
          filter_upwards [hT] with x hx
          rw [hx, bpProdPart, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hxij : x ∈ A i ×ˢ B j <;> simp [hxij]; ring
      _ = Φ z := by
          rw [integral_finsetSum _ fun a ha ↦
            integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm a ha i j]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm a ha i j]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ hterm a ha i j]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hdiff : Differentiable ℂ Φ := by
    refine Differentiable.fun_sum fun a _ ↦ Differentiable.fun_sum fun i _ ↦
      Differentiable.fun_sum fun j _ ↦ ?_
    dsimp only [cellCoeff]
    split_ifs
    · simp
    · simp only [hP, hQ, hR, bpExpo, bpPowSign]; fun_prop
  have hbdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let sP := 1 + |bpSlope (p₀⁻¹).toReal (p₁⁻¹).toReal θ|
    let sQ := 1 + |bpSlope (q₀'⁻¹).toReal (q₁'⁻¹).toReal θ|
    let sR := 1 + |bpSlope (r₀'⁻¹).toReal (r₁'⁻¹).toReal θ|
    refine ⟨∑ a ∈ f.range, ∑ i : Fin m, ∑ j : Fin n,
      Real.exp (sP * |Real.log ‖a‖|) *
        (Real.exp (sR * |Real.log ‖c' i j‖|) * Real.exp ((sQ + sR) * |Real.log (N i)|)) *
        ‖I a i j‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_bpPowSign_bpExpo_le hθ hz a
    · dsimp only [cellCoeff]
      split_ifs
      · simp only [norm_zero]; positivity
      · rw [norm_mul, norm_exp]
        gcongr
        · exact norm_bpPowSign_bpExpo_le hθ hz (c' i j)
        · have hre : ((Q z - R z) * (Real.log (N i) : ℂ)).re =
              ((Q z).re - (R z).re) * Real.log (N i) := by simp
          rw [hre]
          calc ((Q z).re - (R z).re) * Real.log (N i)
              ≤ |((Q z).re - (R z).re) * Real.log (N i)| := le_abs_self _
            _ = |(Q z).re - (R z).re| * |Real.log (N i)| := abs_mul _ _
            _ ≤ (|(Q z).re| + |(R z).re|) * |Real.log (N i)| := by
                gcongr; exact abs_sub _ _
            _ ≤ (sQ + sR) * |Real.log (N i)| := by
                gcongr
                · exact abs_re_bpExpo_le hθ hz
                · exact abs_re_bpExpo_le hθ hz
  have hb₀ : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖Φ z‖ ≤ (M₀ : ℝ) := by
    intro z hz
    have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [show z.re = 0 from hz]
    rw [hΦ]
    have hfn : eLpNorm (f.map (bpPowSign (P z))) p₀ μ ≤ 1 :=
      eLpNorm_map_bpPowSign_re_zero f hp₀ hp₁ hθ hp hf hz
    have hgn : eProdLpNorm (bpProdPart A B (cellCoeff z)) q₀' r₀' ν₁ ν₂ ≤ 1 :=
      eProdLpNorm_bpCell_le_one hAm hAdisj hBm hBfin hBdisj hr'1
        hc'_null hc'_le (re_bpExpo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz')
        (re_bpExpo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz')
        (by rw [ofReal_re_bpExpo_mul_inv hq₀'0 hq₁'0 hθ hq' hz', show z.re = 0 from hz]; simp)
        (by rw [ofReal_re_bpExpo_mul_inv hr₀'0 hr₁'0 hθ hr' hz', show z.re = 0 from hz]; simp)
    have hle : ‖∫ x, T (f.map (bpPowSign (P z))) x *
        bpProdPart A B (cellCoeff z) x ∂(ν₁.prod ν₂)‖ₑ ≤ M₀ := by
      calc _ ≤ eProdLpNorm (T (f.map (bpPowSign (P z)))) q₀ r₀ ν₁ ν₂ *
              eProdLpNorm (bpProdPart A B (cellCoeff z)) q₀' r₀' ν₁ ν₂ :=
            enorm_integral_mul_le_eProdLpNorm _ _
        _ ≤ (M₀ * eLpNorm (f.map (bpPowSign (P z))) p₀ μ) * 1 := by gcongr; exact h₀ _
        _ ≤ M₀ * 1 * 1 := by gcongr
        _ = M₀ := by simp
    exact_mod_cast eNorm_le_coe.1 hle
  have hb₁ : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖Φ z‖ ≤ (M₁ : ℝ) := by
    intro z hz
    have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := by simp [show z.re = 1 from hz]
    rw [hΦ]
    have hfn : eLpNorm (f.map (bpPowSign (P z))) p₁ μ ≤ 1 :=
      eLpNorm_map_bpPowSign_re_one f hp₀ hp₁ hθ hp hf hz
    have hgn : eProdLpNorm (bpProdPart A B (cellCoeff z)) q₁' r₁' ν₁ ν₂ ≤ 1 :=
      eProdLpNorm_bpCell_le_one hAm hAdisj hBm hBfin hBdisj hr'1
        hc'_null hc'_le (re_bpExpo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz')
        (re_bpExpo_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hθ hz')
        (by rw [ofReal_re_bpExpo_mul_inv hq₀'0 hq₁'0 hθ hq' hz', show z.re = 1 from hz]; simp)
        (by rw [ofReal_re_bpExpo_mul_inv hr₀'0 hr₁'0 hθ hr' hz', show z.re = 1 from hz]; simp)
    have hle : ‖∫ x, T (f.map (bpPowSign (P z))) x *
        bpProdPart A B (cellCoeff z) x ∂(ν₁.prod ν₂)‖ₑ ≤ M₁ := by
      calc _ ≤ eProdLpNorm (T (f.map (bpPowSign (P z)))) q₁ r₁ ν₁ ν₂ *
              eProdLpNorm (bpProdPart A B (cellCoeff z)) q₁' r₁' ν₁ ν₂ :=
            enorm_integral_mul_le_eProdLpNorm _ _
        _ ≤ (M₁ * eLpNorm (f.map (bpPowSign (P z))) p₁ μ) * 1 := by gcongr; exact h₁ _
        _ ≤ M₁ * 1 * 1 := by gcongr
        _ = M₁ := by simp
    exact_mod_cast eNorm_le_coe.1 hle
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (z := (θ : ℂ)) zero_lt_one (by simp [Complex.HadamardThreeLines.verticalClosedStrip,
      hθ.1.le, hθ.2.le]) hdiff.diffContOnCl hbdd hb₀ hb₁
  have hθc : cellCoeff θ = c' := by
    ext i j; dsimp only [cellCoeff]
    rw [hQ, hR, bpExpo_self, bpExpo_self, sub_self, zero_mul, exp_zero, mul_one, bpPowSign_one]
    split_ifs with h <;> simp [h]
  rw [hΦ, hP, bpExpo_self, map_bpPowSign_one, hθc] at key
  have heq_int : ∫ z, T f z * g z ∂(ν₁.prod ν₂) =
      ∫ z, T f z * bpProdPart A B c' z ∂(ν₁.prod ν₂) :=
    integral_congr_ae (hgc'.mono fun z hz ↦ by dsimp only; rw [hz])
  rw [heq_int]
  simpa using key

end MixedRieszThorinHelpers

/-! ### 2. Complex Benedek–Panzone Mixed-Norm Riesz–Thorin Interpolation -/

section ComplexInterpolation

variable {α β₁ β₂ : Type*} [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂]

private theorem eProdLpNorm_le_of_endpoint_zero {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite ν₂] {u : β₁ × β₂ → ℂ} (hu : AEStronglyMeasurable u (ν₁.prod ν₂))
    {q₀ r₀ q r : ℝ≥0∞} (hq₀ : q₀ ≠ 0) (hr₀ : r₀ ≠ 0)
    (h0 : eProdLpNorm u q₀ r₀ ν₁ ν₂ = 0) (C : ℝ≥0∞) : eProdLpNorm u q r ν₁ ν₂ ≤ C := by
  rw [eProdLpNorm_congr_ae ((eProdLpNorm_eq_zero_iff hq₀ hr₀ hu).1 h0), eProdLpNorm_zero]
  exact zero_le

/-- **Benedek–Panzone mixed-norm Riesz–Thorin interpolation theorem.** Let `T` be a complex-linear
operator from simple functions on `(α, μ)` to almost-everywhere classes on a σ-finite product
`(β₁ × β₂, ν₁.prod ν₂)` satisfying
`eProdLpNorm (T f) q₀ r₀ ν₁ ν₂ ≤ M₀ * eLpNorm f p₀ μ` and
`eProdLpNorm (T f) q₁ r₁ ν₁ ν₂ ≤ M₁ * eLpNorm f p₁ μ`
for all simple `f`, where `p₀, p₁ ∈ [0, ∞]` and `1 ≤ q₀, q₁, r₀, r₁ ≤ ∞`. For `0 < θ < 1` and the
interpolated exponents `1 / p = (1 - θ) / p₀ + θ / p₁`, `1 / q = (1 - θ) / q₀ + θ / q₁`, and
`1 / r = (1 - θ) / r₀ + θ / r₁`, we have

`eProdLpNorm (T f) q r ν₁ ν₂ ≤ (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ`

for every simple `f`. -/
theorem eProdLpNorm_le_rpow_mul_rpow_mul_eLpNorm {μ : Measure α} {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {T : SimpleFunc α ℂ →ₗ[ℂ] (β₁ × β₂ →ₘ[ν₁.prod ν₂] ℂ)}
    {p₀ p₁ p q₀ q₁ q r₀ r₁ r : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f : SimpleFunc α ℂ, eProdLpNorm (T f) q₀ r₀ ν₁ ν₂ ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f : SimpleFunc α ℂ, eProdLpNorm (T f) q₁ r₁ ν₁ ν₂ ≤ M₁ * eLpNorm f p₁ μ)
    (f : SimpleFunc α ℂ) :
    eProdLpNorm (T f) q r ν₁ ν₂ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hq1 := TauCeti.one_le_of_inv_eq hq₀ hq₁ hθ' hq
  have hr1 := TauCeti.one_le_of_inv_eq hr₀ hr₁ hθ' hr
  have hq' := TauCeti.inv_conjExponent_eq_of_inv_eq hq₀ hq₁ hθ' hq
  have hr' := TauCeti.inv_conjExponent_eq_of_inv_eq hr₀ hr₁ hθ' hr
  have hq₀c := ENNReal.HolderConjugate.conjExponent hq₀
  have hq₁c := ENNReal.HolderConjugate.conjExponent hq₁
  have hqc := ENNReal.HolderConjugate.conjExponent hq1
  have hr₀c := ENNReal.HolderConjugate.conjExponent hr₀
  have hr₁c := ENNReal.HolderConjugate.conjExponent hr₁
  have hrc := ENNReal.HolderConjugate.conjExponent hr1
  have hq₀0 : q₀ ≠ 0 := (zero_lt_one.trans_le hq₀).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  have hr₀0 : r₀ ≠ 0 := (zero_lt_one.trans_le hr₀).ne'
  have hr₁0 : r₁ ≠ 0 := (zero_lt_one.trans_le hr₁).ne'
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · exact eProdLpNorm_le_of_endpoint_zero (T f).aestronglyMeasurable hq₀0 hr₀0
      (nonpos_iff_eq_zero.1 ((h₀ f).trans_eq
        (by rw [eLpNorm_exponent_zero f.aestronglyMeasurable, mul_zero]))) _
  rcases eq_or_ne p₁ 0 with rfl | hp₁
  · exact eProdLpNorm_le_of_endpoint_zero (T f).aestronglyMeasurable hq₁0 hr₁0
      (nonpos_iff_eq_zero.1 ((h₁ f).trans_eq
        (by rw [eLpNorm_exponent_zero f.aestronglyMeasurable, mul_zero]))) _
  by_cases hM : M₀ ^ (1 - θ) * M₁ ^ θ = 0
  · rcases mul_eq_zero.1 hM with h | h
    · exact eProdLpNorm_le_of_endpoint_zero (T f).aestronglyMeasurable hq₀0 hr₀0
        (nonpos_iff_eq_zero.1 ((h₀ f).trans_eq (by simp [(NNReal.rpow_eq_zero_iff.1 h).1]))) _
    · exact eProdLpNorm_le_of_endpoint_zero (T f).aestronglyMeasurable hq₁0 hr₁0
        (nonpos_iff_eq_zero.1 ((h₁ f).trans_eq (by simp [(NNReal.rpow_eq_zero_iff.1 h).1]))) _
  rcases eq_or_ne (eLpNorm f p μ) ∞ with hf | hf
  · rw [hf, ENNReal.mul_top (by exact_mod_cast hM)]; exact le_top
  have hp0 : p ≠ 0 := by
    rw [← ENNReal.inv_ne_top, TauCeti.inv_eq_ofReal_of_inv_eq hp₀ hp₁ hθ' hp]
    exact ENNReal.ofReal_ne_top
  rcases eq_or_ne (eLpNorm f p μ) 0 with hf0 | hf0
  · have hfae : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp0).1 hf0
    exact eProdLpNorm_le_of_endpoint_zero (T f).aestronglyMeasurable hq₀0 hr₀0
      (nonpos_iff_eq_zero.1 ((h₀ f).trans_eq (by rw [eLpNorm_congr_ae hfae]; simp))) _
  -- `f` lies in `L^{p₀}`, so `T f` has finite `L^{q₀}(L^{r₀})` norm and is rectangle-integrable.
  have hf₀ : MemLp f p₀ μ := by
    rcases eq_or_ne p ∞ with hptop | hptop
    · obtain ⟨rfl, rfl⟩ := (TauCeti.eq_top_iff_of_inv_eq hθ hp).1 hptop
      exact f.memLp_top μ
    · exact SimpleFunc.memLp_of_finite_measure_preimage p₀
        (SimpleFunc.measure_preimage_lt_top_of_memLp hp0 hptop f (memLp_iff.2 hf.lt_top))
  have hT₀ : eProdLpNorm (T f) q₀ r₀ ν₁ ν₂ ≠ ∞ :=
    ((h₀ f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf₀.eLpNorm_lt_top)).ne
  have hf_loc : ∀ A B, MeasurableSet A → ν₁ A < ∞ → MeasurableSet B → ν₂ B < ∞ →
      IntegrableOn (T f) (A ×ˢ B) (ν₁.prod ν₂) := fun _ _ hAm hAfin hBm hBfin ↦
    integrableOn_prod_of_eProdLpNorm_ne_top hq₀ hr₀ (T f).aestronglyMeasurable hT₀ hAm hAfin
      hBm hBfin
  refine eProdLpNorm_le_of_forall_isProductSimpleFunc_integral_mul_le (q' := q.conjExponent)
    (r' := r.conjExponent) (T f).aestronglyMeasurable hf_loc fun g hgps hgn ↦ ?_
  set a := (eLpNorm f p μ).toReal
  have ha : 0 < a := ENNReal.toReal_pos hf0 hf
  have hfa : eLpNorm (((a⁻¹ : ℝ) : ℂ) • f) p μ ≤ 1 := by
    rw [FunLike.coe_smul, eLpNorm_const_smul, ← ofReal_norm, norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 ha.le), ENNReal.ofReal_inv_of_pos ha,
      ENNReal.ofReal_toReal hf, ENNReal.inv_mul_cancel hf0 hf]
  have key := norm_integral_mul_le_of_mixed_le_one T hrc.symm.one_le hp₀ hp₁
    hθ hp hq' hr' h₀ h₁ hfa hgps hgn
  have hscale : ∫ z, T (((a⁻¹ : ℝ) : ℂ) • f) z * g z ∂(ν₁.prod ν₂) =
      ((a⁻¹ : ℝ) : ℂ) * ∫ z, T f z * g z ∂(ν₁.prod ν₂) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [show ⇑(T (((a⁻¹ : ℝ) : ℂ) • f)) =ᵐ[ν₁.prod ν₂]
        ((a⁻¹ : ℝ) : ℂ) • ⇑(T f) by rw [map_smul]; exact AEEqFun.coeFn_smul _ _] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hscale, norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 ha.le)] at key
  have hle : ‖∫ z, T f z * g z ∂(ν₁.prod ν₂)‖ ≤ (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * a := by
    refine ((le_div_iff₀' (inv_pos.2 ha)).2 key).trans_eq ?_
    rw [div_eq_mul_inv, inv_inv]
  calc ‖∫ z, T f z * g z ∂(ν₁.prod ν₂)‖ₑ
      = ENNReal.ofReal ‖∫ z, T f z * g z ∂(ν₁.prod ν₂)‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ * a) := ENNReal.ofReal_le_ofReal hle
    _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf, ← NNReal.coe_rpow,
          ← NNReal.coe_rpow, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]

end ComplexInterpolation

/-! ### 3. Positive Monotone Linear and Dominated Real Operators -/

section PositiveAndRealInterpolation

variable {α β₁ β₂ : Type*} [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂]

private theorem ae_ne_top_of_eLpNorm_lt_top {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    {u : γ → ℝ≥0∞} {p : ℝ≥0∞} (hp : p ≠ 0) (hu : eLpNorm u p ρ < ∞) :
    ∀ᵐ x ∂ρ, u x ≠ ∞ := by
  have hum : AEStronglyMeasurable u ρ := by
    by_contra h
    exact hu.ne (eLpNorm_of_not_aestronglyMeasurable h)
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [eLpNorm_exponent_top hum] at hu
    filter_upwards [eNorm_ae_le_eLpNormEssSup u ρ] with x hx
    exact (hx.trans_lt hu).ne
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hptop hum] at hu
    have hpos : 0 < p.toReal := ENNReal.toReal_pos hp hptop
    have hlt : ∫⁻ x, u x ^ p.toReal ∂ρ < ∞ := by
      have := (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hpos)).1 hu
      simpa only [eNorm_eq_self] using this
    filter_upwards [ae_lt_top' (hum.aemeasurable.pow_const p.toReal) hlt.ne] with x hx
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hpos] at hx
    exact lt_irrefl ∞ hx

private theorem ae_ne_top_of_eProdLpNorm_lt_top {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite ν₂] {u : β₁ × β₂ → ℝ≥0∞} (hu : AEMeasurable u (ν₁.prod ν₂))
    {q r : ℝ≥0∞} (hq : q ≠ 0) (hr : r ≠ 0) (hfin : eProdLpNorm u q r ν₁ ν₂ < ∞) :
    ∀ᵐ z ∂(ν₁.prod ν₂), u z ≠ ∞ := by
  obtain ⟨v, hvm, huv⟩ := hu
  have hvfin : eProdLpNorm v q r ν₁ ν₂ < ∞ := by rwa [← eProdLpNorm_congr_ae huv]
  have h1 : ∀ᵐ x ∂ν₁, eLpNorm (fun y ↦ v (x, y)) r ν₂ ≠ ∞ :=
    ae_ne_top_of_eLpNorm_lt_top hq hvfin
  have h2 : ∀ᵐ x ∂ν₁, ∀ᵐ y ∂ν₂, v (x, y) ≠ ∞ :=
    h1.mono fun x hx ↦ ae_ne_top_of_eLpNorm_lt_top hr hx.lt_top
  have h3 : ∀ᵐ z ∂(ν₁.prod ν₂), v z ≠ ∞ :=
    (Measure.ae_prod_iff_ae_ae (hvm (measurableSet_singleton ∞).compl)).2 h2
  filter_upwards [huv, h3] with z hz hvz
  rwa [hz]

private theorem T_finset_sum_ae {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    {T : (α → ℝ≥0∞) → β₁ × β₂ → ℝ≥0∞}
    (hT_zero : T 0 =ᵐ[ν₁.prod ν₂] 0)
    (hT_add : ∀ f g, Measurable f → Measurable g → T (f + g) =ᵐ[ν₁.prod ν₂] T f + T g)
    {ι : Type*} (s : Finset ι) (F : ι → α → ℝ≥0∞) (hFm : ∀ i ∈ s, Measurable (F i)) :
    T (∑ i ∈ s, F i) =ᵐ[ν₁.prod ν₂] fun z ↦ ∑ i ∈ s, T (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hT_zero
  | @insert a s ha ih =>
    have hFa : Measurable (F a) := hFm a (Finset.mem_insert_self a s)
    have hFs : Measurable (∑ i ∈ s, F i) := by
      have hsum : (∑ i ∈ s, F i) = fun x ↦ ∑ i ∈ s, F i x := by ext x; exact Finset.sum_apply x s F
      rw [hsum]
      exact Finset.measurable_sum s fun i hi ↦ hFm i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    filter_upwards [hT_add (F a) (∑ i ∈ s, F i) hFa hFs,
      ih fun i hi ↦ hFm i (Finset.mem_insert_of_mem hi)] with z hz1 hz2
    rw [hz1, Pi.add_apply, hz2, Finset.sum_insert ha]

/-- **Benedek–Panzone mixed-norm interpolation for positive monotone linear operators.**
Let `T : (α → ℝ≥0∞) → β₁ × β₂ → ℝ≥0∞` preserve a.e. measurability, monotonicity, finite sums,
nonnegative scaling, and monotone countable suprema (for instance, an integral operator with a
nonnegative measurable kernel). If `T` satisfies mixed-norm endpoint bounds
`eProdLpNorm (T f) q₀ r₀ ν₁ ν₂ ≤ M₀ * eLpNorm f p₀ μ` and
`eProdLpNorm (T f) q₁ r₁ ν₁ ν₂ ≤ M₁ * eLpNorm f p₁ μ` for all measurable `f : α → ℝ≥0∞`, then
`eProdLpNorm (T f) q r ν₁ ν₂ ≤ (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ` with sharp constant `1`
(no real-scalar factor of `2`). -/
theorem eProdLpNorm_ennreal_le_rpow_mul_rpow_mul_eLpNorm {μ : Measure α} {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {T : (α → ℝ≥0∞) → β₁ × β₂ → ℝ≥0∞}
    (hT_meas : ∀ f, Measurable f → AEMeasurable (T f) (ν₁.prod ν₂))
    (hT_mono : ∀ ⦃f g : α → ℝ≥0∞⦄, Measurable f → Measurable g → f ≤ g →
      T f ≤ᵐ[ν₁.prod ν₂] T g)
    (hT_add : ∀ f g, Measurable f → Measurable g → T (f + g) =ᵐ[ν₁.prod ν₂] T f + T g)
    (hT_smul : ∀ (c : ℝ≥0∞) f, Measurable f →
      T (fun x ↦ c * f x) =ᵐ[ν₁.prod ν₂] fun z ↦ c * T f z)
    (hT_iSup : ∀ u : ℕ → α → ℝ≥0∞, (∀ n, Measurable (u n)) → Monotone u →
      T (fun x ↦ ⨆ n, u n x) =ᵐ[ν₁.prod ν₂] fun z ↦ ⨆ n, T (u n) z)
    {p₀ p₁ p q₀ q₁ q r₀ r₁ r : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, Measurable f → eProdLpNorm (T f) q₀ r₀ ν₁ ν₂ ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, Measurable f → eProdLpNorm (T f) q₁ r₁ ν₁ ν₂ ≤ M₁ * eLpNorm f p₁ μ)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    eProdLpNorm (T f) q r ν₁ ν₂ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hq₀0 : q₀ ≠ 0 := (zero_lt_one.trans_le hq₀).ne'
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  have hr₀0 : r₀ ≠ 0 := (zero_lt_one.trans_le hr₀).ne'
  have hr₁0 : r₁ ≠ 0 := (zero_lt_one.trans_le hr₁).ne'
  have hT_zero : T 0 =ᵐ[ν₁.prod ν₂] 0 := by
    have h0 : (fun x : α ↦ (0 : ℝ≥0∞) * (0 : α → ℝ≥0∞) x) = 0 := by ext x; simp
    filter_upwards [hT_smul 0 0 measurable_const] with z hz
    rw [h0, zero_mul] at hz
    exact hz
  have hzero_case : ∀ {q' r' : ℝ≥0∞}, q' ≠ 0 → r' ≠ 0 →
      eProdLpNorm (T f) q' r' ν₁ ν₂ = 0 →
      eProdLpNorm (T f) q r ν₁ ν₂ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
    intro q' r' hq' hr' h0
    have hae := (eProdLpNorm_eq_zero_iff hq' hr' (hT_meas f hf).aestronglyMeasurable).1 h0
    rw [eProdLpNorm_congr_ae hae, eProdLpNorm_zero]; exact zero_le
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · exact hzero_case hq₀0 hr₀0 (nonpos_iff_eq_zero.1 ((h₀ f hf).trans_eq
      (by rw [eLpNorm_exponent_zero hf.aestronglyMeasurable, mul_zero])))
  rcases eq_or_ne p₁ 0 with rfl | hp₁
  · exact hzero_case hq₁0 hr₁0 (nonpos_iff_eq_zero.1 ((h₁ f hf).trans_eq
      (by rw [eLpNorm_exponent_zero hf.aestronglyMeasurable, mul_zero])))
  by_cases hM : M₀ ^ (1 - θ) * M₁ ^ θ = 0
  · rcases mul_eq_zero.1 hM with h | h
    · exact hzero_case hq₀0 hr₀0 (nonpos_iff_eq_zero.1 ((h₀ f hf).trans_eq
        (by simp [(NNReal.rpow_eq_zero_iff.1 h).1])))
    · exact hzero_case hq₁0 hr₁0 (nonpos_iff_eq_zero.1 ((h₁ f hf).trans_eq
        (by simp [(NNReal.rpow_eq_zero_iff.1 h).1])))
  rcases eq_or_ne (eLpNorm f p μ) ∞ with hftop | hftop
  · rw [hftop, ENNReal.mul_top (by exact_mod_cast hM)]; exact le_top
  have hp0 : p ≠ 0 := by
    rw [← ENNReal.inv_ne_top, TauCeti.inv_eq_ofReal_of_inv_eq hp₀ hp₁ hθ' hp]
    exact ENNReal.ofReal_ne_top
  -- Approximate `f` monotonically by `s n = SimpleFunc.eapprox f n`.
  let s : ℕ → SimpleFunc α ℝ≥0∞ := SimpleFunc.eapprox f
  have hs_meas : ∀ n, Measurable (s n) := fun n ↦ (s n).measurable
  have hs_mono : Monotone fun n ↦ ⇑(s n) := fun _ _ h x ↦ SimpleFunc.monotone_eapprox f h x
  have hs_sup : (fun x ↦ ⨆ n, s n x) = f := by
    ext x; exact SimpleFunc.iSup_eapprox_apply hf x
  have hT_sup : T f =ᵐ[ν₁.prod ν₂] fun z ↦ ⨆ n, T (s n) z := by
    simpa only [hs_sup] using hT_iSup (fun n ↦ ⇑(s n)) hs_meas hs_mono
  have hT_mono_ae : ∀ᵐ z ∂(ν₁.prod ν₂), Monotone fun n ↦ T (s n) z := by
    have hall : ∀ᵐ z ∂(ν₁.prod ν₂), ∀ n, T (s n) z ≤ T (s (n + 1)) z :=
      ae_all_iff.2 fun n ↦ hT_mono (hs_meas n) (hs_meas (n + 1)) (hs_mono (Nat.le_succ n))
    exact hall.mono fun z hz ↦ monotone_nat_of_le_succ hz
  rw [eProdLpNorm_congr_ae hT_sup, eProdLpNorm_iSup_eq (fun n ↦ hT_meas _ (hs_meas n)) hT_mono_ae]
  refine iSup_le fun n ↦ ?_
  let sn := s n
  let S : Set α := {x | sn x ≠ 0}
  have hSm : MeasurableSet S := sn.measurable (measurableSet_singleton 0).compl
  have hsn_le : ⇑sn ≤ f := fun x ↦ by
    rw [← congrFun hs_sup x]
    exact le_iSup (fun k ↦ s k x) n
  -- Show `1_S ∈ L^{p₀}(μ)` so `T (1_S) < ∞` a.e.
  have hS_p₀ : eLpNorm (S.indicator (1 : α → ℝ≥0∞)) p₀ μ < ∞ := by
    rcases eq_or_ne p ∞ with hptop | hptop
    · obtain ⟨rfl, rfl⟩ := (TauCeti.eq_top_iff_of_inv_eq hθ hp).1 hptop
      have hle : eLpNorm (S.indicator (1 : α → ℝ≥0∞)) ∞ μ ≤ 1 := by
        have hSm1 : Measurable (S.indicator (1 : α → ℝ≥0∞)) := measurable_one.indicator hSm
        rw [eLpNorm_exponent_top hSm1.aestronglyMeasurable]
        exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ S <;> simp [hx])
      exact hle.trans_lt ENNReal.one_lt_top
    · have hsn_lt : eLpNorm sn p μ < ∞ :=
        (eLpNorm_mono_eNorm sn.aestronglyMeasurable
          fun x ↦ by simpa only [eNorm_eq_self] using hsn_le x).trans_lt hftop.lt_top
      have hS_fin : μ S < ∞ := by
        have hsub : S ⊆ ⋃ c ∈ sn.range.erase 0, sn ⁻¹' {c} := fun x hx ↦
          Set.mem_iUnion₂.2 ⟨sn x, Finset.mem_erase.2 ⟨hx, sn.mem_range_self x⟩, rfl⟩
        refine (measure_mono hsub).trans_lt ((measure_biUnion_finset_le _ _).trans_lt ?_)
        refine ENNReal.sum_lt_top.2 fun c hc ↦ ?_
        have hc0 : c ≠ 0 := (Finset.mem_erase.1 hc).1
        have hctop : c ≠ ∞ := by
          obtain ⟨x, hx⟩ := SimpleFunc.mem_range.1 (Finset.mem_erase.1 hc).2
          rw [← hx]; exact (SimpleFunc.eapprox_lt_top f n x).ne
        have hle_fib : ∀ x, ‖(sn ⁻¹' {c}).indicator (fun _ ↦ c) x‖ₑ ≤ ‖sn x‖ₑ := fun x ↦ by
          by_cases hx : x ∈ sn ⁻¹' {c}
          · simp [hx, show sn x = c from hx]
          · simp [hx]
        have h1 := (eLpNorm_mono_eNorm
          (measurable_const.indicator (sn.measurableSet_fiber c)).aestronglyMeasurable
          hle_fib).trans_lt hsn_lt
        rw [eLpNorm_indicator_const (sn.measurableSet_fiber c).nullMeasurableSet hp0 hptop] at h1
        have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
        by_contra hinf
        rw [not_lt_top_iff.1 hinf, ENNReal.top_rpow_of_pos (one_div_pos.2 hpos),
          ENNReal.mul_top (by simpa using hc0)] at h1
        exact lt_irrefl ∞ h1
      have hmem : MemLp (S.indicator (fun _ ↦ (1 : ℝ))) p₀ μ :=
        memLp_indicator_const p₀ hSm.nullMeasurableSet (1 : ℝ) (Or.inr hS_fin.ne)
      have heq : (fun x ↦ ‖S.indicator (fun _ ↦ (1 : ℝ)) x‖ₑ) = S.indicator (1 : α → ℝ≥0∞) := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      rw [← heq, eLpNorm_eNorm _ hmem.aestronglyMeasurable]
      exact hmem.eLpNorm_lt_top
  have hTS_fin : ∀ᵐ z ∂(ν₁.prod ν₂), T (S.indicator 1) z ≠ ∞ :=
    ae_ne_top_of_eProdLpNorm_lt_top (hT_meas _ (measurable_const.indicator hSm)) hq₀0 hr₀0
      ((h₀ _ (measurable_const.indicator hSm)).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hS_p₀))
  -- Define the localized complex-linear fiber-sum lift `T_ℂ` on `SimpleFunc α ℂ`.
  classical
  let U : Set α → (β₁ × β₂ →ₘ[ν₁.prod ν₂] ℂ) := fun E ↦
    if hE : MeasurableSet E then
      AEEqFun.mk (fun z ↦ ((T ((E ∩ S).indicator 1) z).toReal : ℂ))
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hT_meas _ (measurable_const.indicator
            (hE.inter hSm))).ennreal_toReal.aestronglyMeasurable)
    else 0
  have hU_coe : ∀ {E : Set α} (hE : MeasurableSet E),
      ⇑(U E) =ᵐ[ν₁.prod ν₂] fun z ↦ ((T ((E ∩ S).indicator 1) z).toReal : ℂ) := fun hE ↦ by
    simp only [U, hE, ↓reduceDIte]; exact AEEqFun.coeFn_mk _ _
  have hU_fin : ∀ {E : Set α} (hE : MeasurableSet E),
      ∀ᵐ z ∂(ν₁.prod ν₂), T ((E ∩ S).indicator 1) z ≠ ∞ := by
    intro E hE
    have hle : (E ∩ S).indicator (1 : α → ℝ≥0∞) ≤ S.indicator 1 := fun x ↦ by
      by_cases hx : x ∈ E ∩ S
      · simp [hx, hx.2]
      · simp [hx]
    filter_upwards [hT_mono (measurable_const.indicator (hE.inter hSm))
      (measurable_const.indicator hSm) hle, hTS_fin] with z hz1 hz2
    exact ne_top_of_le_ne_top hz2 hz1
  have hU_empty : U ∅ = 0 := by
    refine AEEqFun.ext ?_
    filter_upwards [hU_coe MeasurableSet.empty, hT_zero,
      AEEqFun.coeFn_zero (β := ℂ)] with z hz1 hz2 hz3
    rw [hz1, hz3]; simp only [Set.empty_inter, Set.indicator_empty]
    change ((T 0 z).toReal : ℂ) = 0; rw [hz2]; simp
  have hU_union : ∀ {E₁ E₂ : Set α}, MeasurableSet E₁ → MeasurableSet E₂ → Disjoint E₁ E₂ →
      U (E₁ ∪ E₂) = U E₁ + U E₂ := by
    intro E₁ E₂ hE₁ hE₂ hdisj
    have hind : ((E₁ ∪ E₂) ∩ S).indicator (1 : α → ℝ≥0∞) =
        (E₁ ∩ S).indicator 1 + (E₂ ∩ S).indicator 1 := by
      ext x
      by_cases h1 : x ∈ E₁
      · have h2 : x ∉ E₂ := Set.disjoint_left.1 hdisj h1
        by_cases hS : x ∈ S <;> simp [h1, h2, hS]
      · by_cases h2 : x ∈ E₂ <;> by_cases hS : x ∈ S <;> simp [h1, h2, hS]
    refine AEEqFun.ext ?_
    filter_upwards [hU_coe (hE₁.union hE₂), hU_coe hE₁, hU_coe hE₂,
      AEEqFun.coeFn_add (U E₁) (U E₂), hU_fin hE₁, hU_fin hE₂,
      hT_add ((E₁ ∩ S).indicator 1) ((E₂ ∩ S).indicator 1)
        (measurable_const.indicator (hE₁.inter hSm))
        (measurable_const.indicator (hE₂.inter hSm))] with z hzU hz1 hz2 hadd hf1 hf2 hTadd
    rw [hzU, hadd, Pi.add_apply, hz1, hz2, hind, hTadd, Pi.add_apply,
      ENNReal.toReal_add hf1 hf2, Complex.ofReal_add]
  have hU_biUnion : ∀ {ι : Type} (t : Finset ι) (E : ι → Set α),
      (∀ i ∈ t, MeasurableSet (E i)) →
      Set.Pairwise (t : Set ι) (fun i j ↦ Disjoint (E i) (E j)) →
      U (⋃ i ∈ t, E i) = ∑ i ∈ t, U (E i) := by
    intro ι t E hEm hdisj
    induction t using Finset.induction_on with
    | empty => simpa using hU_empty
    | @insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hEa := hEm a (Finset.mem_insert_self a t)
      have hEt : MeasurableSet (⋃ i ∈ t, E i) :=
        Finset.measurableSet_biUnion t fun i hi ↦ hEm i (Finset.mem_insert_of_mem hi)
      have hda : Disjoint (E a) (⋃ i ∈ t, E i) := Set.disjoint_iUnion₂_right.2 fun i hi ↦
        hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
      rw [hU_union hEa hEt hda, ih (fun i hi ↦ hEm i (Finset.mem_insert_of_mem hi))
        (hdisj.mono (by simp))]
  let Tfun : SimpleFunc α ℂ → (β₁ × β₂ →ₘ[ν₁.prod ν₂] ℂ) := fun g ↦
    ∑ c ∈ g.range, c • U (g ⁻¹' {c})
  have hTfun_add : ∀ g₁ g₂ : SimpleFunc α ℂ, Tfun (g₁ + g₂) = Tfun g₁ + Tfun g₂ := by
    intro g₁ g₂
    let P : ℂ × ℂ → Set α := fun p ↦ g₁ ⁻¹' {p.1} ∩ g₂ ⁻¹' {p.2}
    have hPm : ∀ p, MeasurableSet (P p) := fun p ↦
      (g₁.measurableSet_fiber p.1).inter (g₂.measurableSet_fiber p.2)
    have hPdisj : Pairwise (Disjoint on P) := fun p q hpq ↦
      Set.disjoint_left.2 fun x hx1 hx2 ↦ hpq (Prod.ext (hx1.1.symm.trans hx2.1)
        (hx1.2.symm.trans hx2.2))
    have h1 : Tfun g₁ = ∑ p ∈ g₁.range ×ˢ g₂.range, p.1 • U (P p) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have heq : g₁ ⁻¹' {a} = ⋃ b ∈ g₂.range, P (a, b) := by
        ext x; simp only [P, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          Set.mem_inter_iff]
        exact ⟨fun hx ↦ ⟨g₂ x, g₂.mem_range_self x, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      rw [heq, hU_biUnion g₂.range (fun b ↦ P (a, b)) (fun b _ ↦ hPm (a, b))
        (fun b₁ _ b₂ _ hb ↦ hPdisj fun h ↦ hb (congrArg Prod.snd h)), Finset.smul_sum]
    have h2 : Tfun g₂ = ∑ p ∈ g₁.range ×ˢ g₂.range, p.2 • U (P p) := by
      rw [Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have heq : g₂ ⁻¹' {b} = ⋃ a ∈ g₁.range, P (a, b) := by
        ext x; simp only [P, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          Set.mem_inter_iff]
        exact ⟨fun hx ↦ ⟨g₁ x, g₁.mem_range_self x, rfl, hx⟩, fun ⟨_, _, _, hx⟩ ↦ hx⟩
      rw [heq, hU_biUnion g₁.range (fun a ↦ P (a, b)) (fun a _ ↦ hPm (a, b))
        (fun a₁ _ a₂ _ ha ↦ hPdisj fun h ↦ ha (congrArg Prod.fst h)), Finset.smul_sum]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ ↦ add_smul p.1 p.2 (U (P p)))
    have hfiber : ∀ c ∈ (g₁ + g₂).range, (g₁ + g₂) ⁻¹' {c} =
        ⋃ p ∈ (g₁.range ×ˢ g₂.range).filter (fun p ↦ p.1 + p.2 = c), P p := by
      intro c _; ext x
      simp only [P, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_product, Set.mem_inter_iff, FunLike.coe_add,
        Pi.add_apply]
      exact ⟨fun hx ↦ ⟨(g₁ x, g₂ x), ⟨⟨g₁.mem_range_self x, g₂.mem_range_self x⟩, hx⟩,
        rfl, rfl⟩, fun ⟨p, ⟨_, hpc⟩, hx1, hx2⟩ ↦ by rw [hx1, hx2, hpc]⟩
    have hsub : (g₁ + g₂).range ⊆ (g₁.range ×ˢ g₂.range).image (fun p ↦ p.1 + p.2) := by
      intro c hc; obtain ⟨x, hx⟩ := SimpleFunc.mem_range.1 hc
      exact Finset.mem_image.2 ⟨(g₁ x, g₂ x),
        Finset.mem_product.2 ⟨g₁.mem_range_self x, g₂.mem_range_self x⟩, hx⟩
    calc Tfun (g₁ + g₂)
        = ∑ c ∈ (g₁ + g₂).range, ∑ p ∈ (g₁.range ×ˢ g₂.range).filter (fun p ↦ p.1 + p.2 = c),
            (p.1 + p.2) • U (P p) := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [hfiber c hc, hU_biUnion _ P (fun p _ ↦ hPm p) (fun p _ q _ hpq ↦ hPdisj hpq),
            Finset.smul_sum]
          exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2]
      _ = ∑ c ∈ (g₁.range ×ˢ g₂.range).image (fun p ↦ p.1 + p.2),
            ∑ p ∈ (g₁.range ×ˢ g₂.range).filter (fun p ↦ p.1 + p.2 = c),
              (p.1 + p.2) • U (P p) := by
          refine Finset.sum_subset hsub fun c _ hcnot ↦ Finset.sum_eq_zero fun p hp ↦ ?_
          have hPemp : P p = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx1, hx2⟩ ↦
            hcnot (SimpleFunc.mem_range.2 ⟨x, by
              simp [show g₁ x = p.1 from hx1, show g₂ x = p.2 from hx2,
                (Finset.mem_filter.1 hp).2]⟩)
          rw [hPemp, hU_empty]
          exact smul_zero _
      _ = ∑ p ∈ g₁.range ×ˢ g₂.range, (p.1 + p.2) • U (P p) :=
          Finset.sum_fiberwise_of_maps_to (fun _ hp ↦ Finset.mem_image_of_mem _ hp) _
  have hTfun_smul : ∀ (a : ℂ) (g : SimpleFunc α ℂ), Tfun (a • g) = a • Tfun g := by
    intro a g
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_smul, show (0 : ℂ) • Tfun g = 0 from zero_smul ℂ (Tfun g)]
      dsimp only [Tfun]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      obtain ⟨x, hx⟩ := SimpleFunc.mem_range.1 hc
      have : c = 0 := by simpa using hx.symm
      rw [this]
      exact zero_smul ℂ _
    · have hrg : (a • g).range = g.range.image (a * ·) := by
        ext c; simp only [SimpleFunc.mem_range, Finset.mem_image]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨g x, ⟨x, rfl⟩, by simpa [FunLike.coe_smul] using hx⟩,
          fun ⟨d, ⟨x, hxd⟩, hdc⟩ ↦ ⟨x, by simpa [FunLike.coe_smul, hxd] using hdc⟩⟩
      dsimp only [Tfun]
      rw [hrg, Finset.sum_image (fun x _ y _ hxy ↦ mul_left_cancel₀ ha hxy), Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hpre : (a • g) ⁻¹' {a * c} = g ⁻¹' {c} := by
        ext x; simp [mul_right_inj' ha]
      rw [hpre, mul_smul]
  let Tℂ : SimpleFunc α ℂ →ₗ[ℂ] (β₁ × β₂ →ₘ[ν₁.prod ν₂] ℂ) :=
    { toFun := Tfun, map_add' := hTfun_add, map_smul' := hTfun_smul }
  -- Domination: `‖Tℂ g z‖ₑ ≤ᵐ T (fun x ↦ ‖(g.restrict S) x‖ₑ) z`.
  have hTℂ_dom : ∀ g : SimpleFunc α ℂ,
      ∀ᵐ z ∂(ν₁.prod ν₂), ‖Tℂ g z‖ₑ ≤ T (fun x ↦ ‖(g.restrict S) x‖ₑ) z := by
    intro g
    have hcoeff : ∀ c ∈ g.range,
        ⇑(c • U (g ⁻¹' {c})) =ᵐ[ν₁.prod ν₂]
          fun z ↦ c * ((T ((g ⁻¹' {c} ∩ S).indicator 1) z).toReal : ℂ) := fun c _ ↦ by
      filter_upwards [AEEqFun.coeFn_smul c (U (g ⁻¹' {c})),
        hU_coe (g.measurableSet_fiber c)] with z hz1 hz2
      rw [hz1, Pi.smul_apply, smul_eq_mul, hz2]
    have hsum_ae : ⇑(Tℂ g) =ᵐ[ν₁.prod ν₂]
        fun z ↦ ∑ c ∈ g.range, c * ((T ((g ⁻¹' {c} ∩ S).indicator 1) z).toReal : ℂ) := by
      filter_upwards [(AEEqFun.coeFn_finsetSum _ _).trans (eventuallyEq_sum hcoeff)] with z hz
      simpa [Tℂ, Tfun, Finset.sum_apply] using hz
    have hF_eq : (∑ c ∈ g.range, fun x ↦ ‖c‖ₑ * (g ⁻¹' {c} ∩ S).indicator (1 : α → ℝ≥0∞) x) =
        fun x ↦ ‖(g.restrict S) x‖ₑ := by
      ext x; rw [Finset.sum_apply, SimpleFunc.restrict_apply _ hSm]
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, Finset.sum_eq_single (g x)]
        · simp [hxS]
        · intro c _ hcg; simp [Ne.symm hcg]
        · intro h; exact absurd (g.mem_range_self x) h
      · rw [Set.indicator_of_notMem hxS, eNorm_zero]
        exact Finset.sum_eq_zero fun c _ ↦ by simp [hxS]
    have hT_smul_all : ∀ᵐ z ∂(ν₁.prod ν₂), ∀ c ∈ g.range,
        ‖c‖ₑ * T ((g ⁻¹' {c} ∩ S).indicator 1) z =
          T (fun x ↦ ‖c‖ₑ * (g ⁻¹' {c} ∩ S).indicator 1 x) z :=
      (ae_ball_iff g.range.countable_toSet).2 fun c _ ↦
        (hT_smul ‖c‖ₑ _ (measurable_const.indicator ((g.measurableSet_fiber c).inter hSm))).symm
    have hfin_all : ∀ᵐ z ∂(ν₁.prod ν₂), ∀ c ∈ g.range,
        T ((g ⁻¹' {c} ∩ S).indicator 1) z ≠ ∞ :=
      (ae_ball_iff g.range.countable_toSet).2 fun c _ ↦ hU_fin (g.measurableSet_fiber c)
    have hT_sum := T_finset_sum_ae hT_zero hT_add g.range
      (fun c x ↦ ‖c‖ₑ * (g ⁻¹' {c} ∩ S).indicator 1 x)
      (fun c _ ↦ measurable_const.mul (measurable_const.indicator
        ((g.measurableSet_fiber c).inter hSm)))
    rw [hF_eq] at hT_sum
    filter_upwards [hsum_ae, hT_smul_all, hfin_all, hT_sum] with z hz hsm hfin hsum
    rw [hz, hsum]
    calc ‖∑ c ∈ g.range, c * ((T ((g ⁻¹' {c} ∩ S).indicator 1) z).toReal : ℂ)‖ₑ
        ≤ ∑ c ∈ g.range, ‖c * ((T ((g ⁻¹' {c} ∩ S).indicator 1) z).toReal : ℂ)‖ₑ :=
          eNorm_sum_le _ _
      _ = ∑ c ∈ g.range, ‖c‖ₑ * T ((g ⁻¹' {c} ∩ S).indicator 1) z := by
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [eNorm_mul]
          congr 1
          rw [← ofReal_norm, norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (hfin c hc)]
      _ = ∑ c ∈ g.range, T (fun x ↦ ‖c‖ₑ * (g ⁻¹' {c} ∩ S).indicator 1 x) z :=
          Finset.sum_congr rfl fun c hc ↦ hsm c hc
  have hTℂ_bd : ∀ {q' r' p' : ℝ≥0∞} {M : ℝ≥0},
      (∀ u, Measurable u → eProdLpNorm (T u) q' r' ν₁ ν₂ ≤ M * eLpNorm u p' μ) →
      ∀ g : SimpleFunc α ℂ, eProdLpNorm (Tℂ g) q' r' ν₁ ν₂ ≤ M * eLpNorm g p' μ := by
    intro q' r' p' M hMbd g
    calc eProdLpNorm (Tℂ g) q' r' ν₁ ν₂
        ≤ eProdLpNorm (T (fun x ↦ ‖(g.restrict S) x‖ₑ)) q' r' ν₁ ν₂ :=
          eProdLpNorm_mono_enorm_ae (Tℂ g).aestronglyMeasurable
            ((hTℂ_dom g).mono fun z hz ↦ by simpa only [eNorm_eq_self] using hz)
      _ ≤ M * eLpNorm (fun x ↦ ‖(g.restrict S) x‖ₑ) p' μ :=
          hMbd _ (g.restrict S).measurable.eNorm
      _ ≤ M * eLpNorm g p' μ := by
          gcongr
          refine eLpNorm_mono_eNorm (g.restrict S).measurable.eNorm.aestronglyMeasurable fun x ↦ ?_
          rw [eNorm_eq_self, SimpleFunc.restrict_apply _ hSm]
          by_cases hx : x ∈ S <;> simp [hx]
  -- Evaluate `Tℂ` on `sℂ = sn.map (fun x ↦ (x.toReal : ℂ))`.
  let sℂ : SimpleFunc α ℂ := sn.map fun x ↦ (x.toReal : ℂ)
  have hsn_fin : ∀ x, sn x ≠ ∞ := fun x ↦ (SimpleFunc.eapprox_lt_top f n x).ne
  have hsℂ_enorm : ∀ x, ‖sℂ x‖ₑ = sn x := fun x ↦ by
    simp [sℂ, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hsn_fin x)]
  have hsn_eq_sum : (∑ c ∈ sn.range, fun x ↦ c * (sn ⁻¹' {c} ∩ S).indicator (1 : α → ℝ≥0∞) x) =
      ⇑sn := by
    ext x; rw [Finset.sum_apply]
    by_cases hxS : x ∈ S
    · rw [Finset.sum_eq_single (sn x)]
      · simp [hxS]
      · intro c _ hcg; simp [Ne.symm hcg]
      · intro h; exact absurd (sn.mem_range_self x) h
    · have h0 : sn x = 0 := not_not.1 hxS
      rw [h0]; exact Finset.sum_eq_zero fun c _ ↦ by simp [hxS]
  have hTℂ_sℂ : (fun z ↦ ‖Tℂ sℂ z‖ₑ) =ᵐ[ν₁.prod ν₂] T sn := by
    have hrg : sℂ.range = sn.range.image (fun c : ℝ≥0∞ ↦ (c.toReal : ℂ)) := by
      ext y; simp only [SimpleFunc.mem_range, Finset.mem_image, sℂ]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨sn x, ⟨x, rfl⟩, by simpa [SimpleFunc.map_apply] using hx⟩,
        fun ⟨c, ⟨x, hxc⟩, hcy⟩ ↦ ⟨x, by simp [SimpleFunc.map_apply, hxc, hcy]⟩⟩
    have hinj : Set.InjOn (fun c : ℝ≥0∞ ↦ (c.toReal : ℂ)) (sn.range : Set ℝ≥0∞) := by
      intro c₁ hc₁ c₂ hc₂ h
      obtain ⟨x₁, hx₁⟩ := SimpleFunc.mem_range.1 hc₁
      obtain ⟨x₂, hx₂⟩ := SimpleFunc.mem_range.1 hc₂
      have htr : c₁.toReal = c₂.toReal := Complex.ofReal_injective h
      exact (ENNReal.toReal_eq_toReal_iff' (hx₁ ▸ hsn_fin x₁) (hx₂ ▸ hsn_fin x₂)).1 htr
    have hpre : ∀ c ∈ sn.range, sℂ ⁻¹' {(c.toReal : ℂ)} = sn ⁻¹' {c} := by
      intro c hc; ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, sℂ, SimpleFunc.map_apply]
      exact ⟨fun h ↦ hinj (sn.mem_range_self x) hc h, fun h ↦ by rw [h]⟩
    have hTℂ_eq : Tℂ sℂ = ∑ c ∈ sn.range, (c.toReal : ℂ) • U (sn ⁻¹' {c}) := by
      change ∑ y ∈ sℂ.range, y • U (sℂ ⁻¹' {y}) = _
      rw [hrg, Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun c hc ↦ by rw [hpre c hc]
    have hcoeff : ∀ c ∈ sn.range,
        ⇑((c.toReal : ℂ) • U (sn ⁻¹' {c})) =ᵐ[ν₁.prod ν₂]
          fun z ↦ (c.toReal : ℂ) * ((T ((sn ⁻¹' {c} ∩ S).indicator 1) z).toReal : ℂ) :=
      fun c _ ↦ by
        filter_upwards [AEEqFun.coeFn_smul (c.toReal : ℂ) (U (sn ⁻¹' {c})),
          hU_coe (sn.measurableSet_fiber c)] with z hz1 hz2
        rw [hz1, Pi.smul_apply, smul_eq_mul, hz2]
    have hsum_ae : ⇑(Tℂ sℂ) =ᵐ[ν₁.prod ν₂]
        fun z ↦ ∑ c ∈ sn.range,
          (c.toReal : ℂ) * ((T ((sn ⁻¹' {c} ∩ S).indicator 1) z).toReal : ℂ) := by
      rw [hTℂ_eq]
      filter_upwards [(AEEqFun.coeFn_finsetSum _ _).trans (eventuallyEq_sum hcoeff)] with z hz
      simpa [Finset.sum_apply] using hz
    have hT_smul_all : ∀ᵐ z ∂(ν₁.prod ν₂), ∀ c ∈ sn.range,
        c * T ((sn ⁻¹' {c} ∩ S).indicator 1) z =
          T (fun x ↦ c * (sn ⁻¹' {c} ∩ S).indicator 1 x) z :=
      (ae_ball_iff sn.range.countable_toSet).2 fun c _ ↦
        (hT_smul c _ (measurable_const.indicator ((sn.measurableSet_fiber c).inter hSm))).symm
    have hfin_all : ∀ᵐ z ∂(ν₁.prod ν₂), ∀ c ∈ sn.range,
        T ((sn ⁻¹' {c} ∩ S).indicator 1) z ≠ ∞ :=
      (ae_ball_iff sn.range.countable_toSet).2 fun c _ ↦ hU_fin (sn.measurableSet_fiber c)
    have hT_sum := T_finset_sum_ae hT_zero hT_add sn.range
      (fun c x ↦ c * (sn ⁻¹' {c} ∩ S).indicator 1 x)
      (fun c _ ↦ measurable_const.mul (measurable_const.indicator
        ((sn.measurableSet_fiber c).inter hSm)))
    rw [hsn_eq_sum] at hT_sum
    filter_upwards [hsum_ae, hT_smul_all, hfin_all, hT_sum] with z hz hsm hfin hsum
    rw [hz, hsum]
    have hreal : (∑ c ∈ sn.range,
        (c.toReal : ℂ) * ((T ((sn ⁻¹' {c} ∩ S).indicator 1) z).toReal : ℂ)) =
        ((∑ c ∈ sn.range, c.toReal * (T ((sn ⁻¹' {c} ∩ S).indicator 1) z).toReal : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, ← ofReal_norm, norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg
        (fun c _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨x, hx⟩ := SimpleFunc.mem_range.1 hc
    have hcf : c ≠ ∞ := hx ▸ hsn_fin x
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hcf,
      ENNReal.ofReal_toReal (hfin c hc), hsm c hc]
  calc eProdLpNorm (T sn) q r ν₁ ν₂
      = eProdLpNorm (fun z ↦ ‖Tℂ sℂ z‖ₑ) q r ν₁ ν₂ := eProdLpNorm_congr_ae hTℂ_sℂ.symm
    _ = eProdLpNorm (Tℂ sℂ) q r ν₁ ν₂ := eProdLpNorm_enorm (Tℂ sℂ).aestronglyMeasurable
    _ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm sℂ p μ :=
        eProdLpNorm_le_rpow_mul_rpow_mul_eLpNorm hq₀ hq₁ hr₀ hr₁ hθ hp hq hr
          (hTℂ_bd h₀) (hTℂ_bd h₁) sℂ
    _ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
        gcongr
        refine eLpNorm_mono_eNorm sℂ.aestronglyMeasurable fun x ↦ ?_
        rw [hsℂ_enorm x, eNorm_eq_self]
        exact hsn_le x

/-- **Benedek–Panzone mixed-norm interpolation for dominated real-valued outputs.** If `g` is
pointwise a.e. dominated by `T (fun x ↦ ‖f x‖ₑ)` for a positive monotone linear operator `T`
satisfying mixed-norm endpoint bounds, then `eProdLpNorm g q r ν₁ ν₂ ≤
(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ` with sharp constant `1`. -/
theorem eProdLpNorm_real_le_rpow_mul_rpow_mul_eLpNorm {μ : Measure α} {ν₁ : Measure β₁}
    {ν₂ : Measure β₂} [SigmaFinite ν₁] [SigmaFinite ν₂]
    {T : (α → ℝ≥0∞) → β₁ × β₂ → ℝ≥0∞}
    (hT_meas : ∀ f, Measurable f → AEMeasurable (T f) (ν₁.prod ν₂))
    (hT_mono : ∀ ⦃f g : α → ℝ≥0∞⦄, Measurable f → Measurable g → f ≤ g →
      T f ≤ᵐ[ν₁.prod ν₂] T g)
    (hT_add : ∀ f g, Measurable f → Measurable g → T (f + g) =ᵐ[ν₁.prod ν₂] T f + T g)
    (hT_smul : ∀ (c : ℝ≥0∞) f, Measurable f →
      T (fun x ↦ c * f x) =ᵐ[ν₁.prod ν₂] fun z ↦ c * T f z)
    (hT_iSup : ∀ u : ℕ → α → ℝ≥0∞, (∀ n, Measurable (u n)) → Monotone u →
      T (fun x ↦ ⨆ n, u n x) =ᵐ[ν₁.prod ν₂] fun z ↦ ⨆ n, T (u n) z)
    {p₀ p₁ p q₀ q₁ q r₀ r₁ r : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, Measurable f → eProdLpNorm (T f) q₀ r₀ ν₁ ν₂ ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, Measurable f → eProdLpNorm (T f) q₁ r₁ ν₁ ν₂ ≤ M₁ * eLpNorm f p₁ μ)
    {f : α → ℝ} (hf : Measurable f) {g : β₁ × β₂ → ℝ} (hg : AEStronglyMeasurable g (ν₁.prod ν₂))
    (hdom : ∀ᵐ z ∂(ν₁.prod ν₂), ‖g z‖ₑ ≤ T (fun x ↦ ‖f x‖ₑ) z) :
    eProdLpNorm g q r ν₁ ν₂ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  calc eProdLpNorm g q r ν₁ ν₂
      ≤ eProdLpNorm (T (fun x ↦ ‖f x‖ₑ)) q r ν₁ ν₂ :=
        eProdLpNorm_mono_enorm_ae hg (hdom.mono fun z hz ↦ by simpa only [eNorm_eq_self] using hz)
    _ ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm (fun x ↦ ‖f x‖ₑ) p μ :=
        eProdLpNorm_ennreal_le_rpow_mul_rpow_mul_eLpNorm hT_meas hT_mono hT_add hT_smul hT_iSup
          hq₀ hq₁ hr₀ hr₁ hθ hp hq hr h₀ h₁ hf.eNorm
    _ = ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
        rw [eLpNorm_eNorm _ hf.aestronglyMeasurable]

end PositiveAndRealInterpolation

/-! ### 4. Separation and Constant-Sharpness Witnesses -/

section Witnesses

/-- Witness that `eProdLpNorm` genuinely depends on the order of the two coordinates: on
`Fin 2 × Fin 2` with counting measure, the indicator of `{0} ×ˢ univ` has `L^∞(L^1)` norm `2`
while its swapped version has `L^∞(L^1)` norm `1`. -/
theorem exists_eProdLpNorm_swap_ne :
    ∃ f : Fin 2 × Fin 2 → ℝ≥0∞,
      eProdLpNorm f ∞ 1 Measure.count Measure.count ≠
        eProdLpNorm (f ∘ Prod.swap) ∞ 1 Measure.count Measure.count := by
  refine ⟨fun z ↦ if z.1 = 0 then 1 else 0, ?_⟩
  have h1 : eProdLpNorm (fun z : Fin 2 × Fin 2 ↦ if z.1 = 0 then (1 : ℝ≥0∞) else 0)
      ∞ 1 Measure.count Measure.count = 2 := by
    rw [eProdLpNorm_def, eLpNorm_count_top]
    simp only [eNorm_eq_self, eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.rpow_one, div_one, tsum_fintype, Fin.sum_univ_two]
    refine le_antisymm (iSup_le fun i ↦ by fin_cases i <;> simp [one_add_one_eq_two])
      (le_iSup_of_le (0 : Fin 2) (by simp [one_add_one_eq_two]))
  have h2 : eProdLpNorm ((fun z : Fin 2 × Fin 2 ↦ if z.1 = 0 then (1 : ℝ≥0∞) else 0) ∘ Prod.swap)
      ∞ 1 Measure.count Measure.count = 1 := by
    rw [eProdLpNorm_def, eLpNorm_count_top]
    simp only [Function.comp_apply, Prod.swap_prod_mk, eNorm_eq_self,
      eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.rpow_one, div_one, tsum_fintype, Fin.sum_univ_two]
    simp
  rw [h1, h2]
  norm_num

/-- Sharpness witness for `eProdLpNorm_le_rpow_mul_rpow_mul_eLpNorm` on `Fin 2` with counting
measure: for the constant-replication operator `T f (i, j) = f 0`, the endpoint bounds
`L^1 → L^1(L^∞)` with `M₀ = 2` and `L^∞ → L^∞(L^∞)` with `M₁ = 1` interpolate at `θ = 1/2` to
`L^2 → L^2(L^∞)` with constant `√2`, achieved with exact equality on `1_{0}`. -/
theorem exists_mixedRieszThorin_sharp_fin2 :
    ∃ (T : SimpleFunc (Fin 2) ℂ →ₗ[ℂ] (Fin 2 × Fin 2 →ₘ[Measure.count.prod Measure.count] ℂ))
      (f : SimpleFunc (Fin 2) ℂ),
      (∀ g, eProdLpNorm (T g) 1 ∞ Measure.count Measure.count ≤
        (2 : ℝ≥0) * eLpNorm g 1 Measure.count) ∧
      (∀ g, eProdLpNorm (T g) ∞ ∞ Measure.count Measure.count ≤
        (1 : ℝ≥0) * eLpNorm g ∞ Measure.count) ∧
      eProdLpNorm (T f) 2 ∞ Measure.count Measure.count =
        ↑((2 : ℝ≥0) ^ (1 - (1 / 2 : ℝ)) * (1 : ℝ≥0) ^ (1 / 2 : ℝ)) *
          eLpNorm f 2 Measure.count ∧
      eLpNorm f 2 Measure.count ≠ 0 := by
  let Tfun : SimpleFunc (Fin 2) ℂ → (Fin 2 × Fin 2 →ₘ[Measure.count.prod Measure.count] ℂ) :=
    fun g ↦ AEEqFun.const (Fin 2 × Fin 2) (g 0)
  let T : SimpleFunc (Fin 2) ℂ →ₗ[ℂ] (Fin 2 × Fin 2 →ₘ[Measure.count.prod Measure.count] ℂ) :=
    { toFun := Tfun
      map_add' := fun g₁ g₂ ↦ AEEqFun.ext (by
        filter_upwards [AEEqFun.coeFn_const (Fin 2 × Fin 2) ((g₁ + g₂) 0),
          AEEqFun.coeFn_add (Tfun g₁) (Tfun g₂),
          AEEqFun.coeFn_const (Fin 2 × Fin 2) (g₁ 0),
          AEEqFun.coeFn_const (Fin 2 × Fin 2) (g₂ 0)] with z h1 h2 h3 h4
        rw [h2, Pi.add_apply]
        dsimp only [Tfun]
        rw [h1, h3, h4]
        simp)
      map_smul' := fun c g ↦ AEEqFun.ext (by
        filter_upwards [AEEqFun.coeFn_const (Fin 2 × Fin 2) ((c • g) 0),
          AEEqFun.coeFn_smul c (Tfun g),
          AEEqFun.coeFn_const (Fin 2 × Fin 2) (g 0)] with z h1 h2 h3
        rw [RingHom.id_apply, h2, Pi.smul_apply]
        dsimp only [Tfun]
        rw [h1, h3]
        simp) }
  have hT_eq : ∀ g, ⇑(T g) =ᵐ[Measure.count.prod Measure.count] fun _ ↦ g 0 := fun g ↦
    AEEqFun.coeFn_const _ _
  have hT_norm : ∀ g (q : ℝ≥0∞), q ≠ 0 → q ≠ ∞ →
      eProdLpNorm (T g) q ∞ Measure.count Measure.count =
        (2 : ℝ≥0∞) ^ (1 / q.toReal) * ‖g 0‖ₑ := by
    intro g q hq0 hqtop
    rw [eProdLpNorm_congr_ae (hT_eq g), eProdLpNorm_def, eLpNorm_count_eq_tsum hq0 hqtop]
    simp only [eLpNorm_count_top, ciSup_const, eNorm_eq_self, tsum_fintype, Fin.sum_univ_two,
      ← two_mul, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 ENNReal.toReal_nonneg),
      ← ENNReal.rpow_mul, mul_one_div_cancel (ENNReal.toReal_pos hq0 hqtop).ne', ENNReal.rpow_one]
  let f : SimpleFunc (Fin 2) ℂ := (SimpleFunc.const (Fin 2) (1 : ℂ)).restrict {(0 : Fin 2)}
  have hf0 : f 0 = 1 := by simp [f, SimpleFunc.restrict_apply]
  have hf1 : f 1 = 0 := by simp [f, SimpleFunc.restrict_apply]
  refine ⟨T, f, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [hT_norm g 1 one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, div_one, ENNReal.rpow_one,
      eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, div_one,
      ENNReal.rpow_one, tsum_fintype, Fin.sum_univ_two]
    simp only [ENNReal.coe_ofNat, ENNReal.rpow_one]
    gcongr
    exact le_self_add
  · intro g
    rw [eProdLpNorm_congr_ae (hT_eq g), eProdLpNorm_def, eLpNorm_count_top, eLpNorm_count_top]
    simp only [eLpNorm_count_top, ciSup_const, eNorm_eq_self, ENNReal.coe_one, one_mul]
    exact le_iSup (fun i : Fin 2 ↦ ‖g i‖ₑ) 0
  · rw [hT_norm f 2 (by norm_num) (by norm_num),
      eLpNorm_count_eq_tsum (by norm_num) (by norm_num), tsum_fintype, Fin.sum_univ_two,
      hf0, hf1]
    simp only [eNorm_one, eNorm_zero, ENNReal.toReal_ofNat, ENNReal.one_rpow,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), add_zero, mul_one,
      NNReal.one_rpow, mul_one]
    norm_num [ENNReal.coe_rpow_of_nonneg]
  · rw [eLpNorm_count_eq_tsum (by norm_num) (by norm_num), tsum_fintype, Fin.sum_univ_two,
      hf0, hf1]
    simp [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]

end Witnesses

end MeasureTheory
