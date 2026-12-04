/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.RadonTransform.PaleyWiener
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Weighted Light-Ray Time-Fourier Slices, Leibniz Jet Expansion, and Inductive Uniqueness

This module develops 1D time-Fourier slices of weighted light-ray transforms along spatial ray
families: Fubini slice formulas, higher $\eta$-derivative Leibniz jet expansions, strong-induction
$L^\infty(\mathbb{R} \times X)$ injectivity, $L^1(\mathbb{R})$-dominated infinite-cylinder
uniqueness, and 2D Euclidean geodesic segment and continuous tent-cone examples. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.weightedLightRayIntegral`: parameter-shifted weighted light-ray
  integral $(L_W S)(t) = \int_0^\tau S(t + s, \gamma(s))\,W(s)\,ds$ along a spatial ray
  $\gamma \colon \mathbb{R} \to X$ with weight $W \colon \mathbb{R} \to \mathbb{C}$ over horizon
  $\tau \in \mathbb{R}$.
- `PaperLib.MeasureTheory.euclideanTentConeSource`: explicit jointly continuous, compactly
  supported tent-cone source on $\mathbb{R} \times \mathbb{R}^2$.

## Main results

- Compact-time support vanishing, $L^1(\mathbb{R})$ integrability, Fubini slice identity, and
  Leibniz jet formula: `weightedLightRayIntegral_eq_zero_of_notMem_Icc`,
  `integrable_weightedLightRayIntegral`, `angularFourier1D_weightedLightRayIntegral`, and
  `iteratedDeriv_angularFourier1D_weightedLightRayIntegral`.
- Strong-induction jet vanishing and weighted light-ray injectivity on bounded measurable and
  $L^\infty(\mathbb{R} \times X)$ sources:
  `iteratedDeriv_angularFourier1D_zero_ae_eq_zero_of_weightedLightRayIntegral`,
  `ae_eq_zero_of_weightedLightRayIntegral_iterated_ae_eq_zero`,
  `ae_eq_zero_of_weightedLightRayIntegral_ae_eq_zero`, and
  `ae_eq_zero_of_weightedLightRayIntegral_ae_eq_zero_of_memLp_top`.
- $L^1(\mathbb{R})$-dominated infinite-cylinder Fubini slice identity and measurable/continuous
  all-frequency uniqueness theorems: `angularFourier1D_weightedLightRayIntegral_of_dom`,
  `norm_angularFourier1D_slice_le_integral`,
  `ae_eq_zero_of_weightedLightRayIntegral_ae_eq_zero_of_dom`,
  `continuous_angularFourier1D_slice_of_dom`,
  `ae_eq_zero_of_weightedLightRayIntegral_ae_eq_zero_of_dom_continuous`, and
  `ae_slice_eq_zero_of_weightedLightRayIntegral_ae_eq_zero_of_dom_continuous`.
- 2D Euclidean geodesic segment ray family null-pullback transversality, ray injectivity, and
  nontriviality of the tent-cone transform: `euclideanSegmentRay_null_pullback`,
  `ae_eq_zero_of_euclideanSegmentRay_eq_zero`,
  `eq_zero_of_continuous_of_euclideanSegmentRay_eq_zero`,
  `euclideanSegmentRay_pos_horizon_measure`, and
  `not_ae_eq_zero_weightedLightRayIntegral_euclideanTentConeSource`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapters
  7--9, ISBN 0-07-100276-6.
* [L. Hörmander, *The analysis of linear partial differential operators. I: Distribution theory and
  Fourier analysis*][hormander2003] (2003), Springer, Berlin, Chapter VII, Section 7.3
  (Paley--Wiener--Schwartz theory), doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.

## Tags

light-ray transform, Radon transform, Fourier slice, Paley-Wiener, Leibniz rule, uniqueness
-/

public section

open MeasureTheory

namespace PaperLib.MeasureTheory

section CompactTimeLightRayLeibniz

open Filter Set

private lemma angularVectorFourier1D_complex_eq' (g : ℝ → ℂ) (η : ℝ) :
    angularVectorFourier1D g η = angularFourier1D g η := by
  rw [angularVectorFourier1D_complex_eq_integral, angularFourier1D_apply]

private lemma norm_exp_I_mul_real_mul (c s : ℝ) : ‖Complex.exp (Complex.I * c * s)‖ = 1 := by
  rw [show Complex.I * (c : ℂ) * (s : ℂ) = ((c * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_mul_real_mul (c s : ℝ) :
    ‖Complex.exp (-Complex.I * c * s)‖ = 1 := by
  rw [show -Complex.I * (c : ℂ) * (s : ℂ) = ((-(c * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma abs_le_max_abs_of_mem_Icc {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    |t| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [ht.1, neg_abs_le a, le_max_left |a| |b|],
    ht.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

private lemma isFiniteMeasure_restrict_Ioc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

private lemma aestronglyMeasurable_slice {X : Type*} [MeasurableSpace X] {S : ℝ × X → ℂ}
    (hS_meas : Measurable S) (x : X) :
    AEStronglyMeasurable (fun u : ℝ ↦ S (u, x)) volume :=
  (hS_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable

private lemma integrable_of_ae_bdd_of_ae_support_Icc' {a b M : ℝ} {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ᵐ t ∂volume, ‖g t‖ ≤ M)
    (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0) : Integrable g volume := by
  have h_ind : Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ max M 0)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine h_ind.mono' hg_meas ?_
  filter_upwards [hg_bdd, hsupp] with t ht_bdd ht_supp
  by_cases ht : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem ht]
    exact ht_bdd.trans (le_max_left M 0)
  · rw [Set.indicator_of_notMem ht, ht_supp ht, norm_zero]

private lemma integrable_pow_smul_of_ae_support_Icc' {a b : ℝ} {g : ℝ → ℂ}
    (hg : Integrable g volume) (hsupp : ∀ᵐ t ∂volume, t ∉ Set.Icc a b → g t = 0) (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k • g t) volume := by
  refine (hg.norm.const_mul ((max |a| |b|) ^ k)).mono'
    ((continuous_pow k).aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
  filter_upwards [hsupp] with t ht_supp
  by_cases ht : t ∈ Set.Icc a b
  · rw [norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg t) (abs_le_max_abs_of_mem_Icc ht) k) (norm_nonneg _)
  · rw [ht_supp ht, smul_zero, norm_zero]
    positivity

/-- Weighted light-ray integral $(L_W S)(t) = \int_0^\tau S(t + s, \gamma(s))\,W(s)\,ds$. -/
noncomputable def weightedLightRayIntegral {X : Type*} (S : ℝ × X → ℂ) (γ : ℝ → X) (W : ℝ → ℂ)
    (τ t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..τ, S (t + s, γ s) * W s

/-- Pointwise evaluation of `PaperLib.MeasureTheory.weightedLightRayIntegral`. -/
theorem weightedLightRayIntegral_apply {X : Type*}
    (S : ℝ × X → ℂ) (γ : ℝ → X) (W : ℝ → ℂ) (τ t : ℝ) :
    weightedLightRayIntegral S γ W τ t = ∫ s in (0 : ℝ)..τ, S (t + s, γ s) * W s := by
  rfl

/-- The weighted light-ray integral of the zero source vanishes identically. -/
@[simp]
theorem weightedLightRayIntegral_zero_source {X : Type*} (γ : ℝ → X) (W : ℝ → ℂ) (τ t : ℝ) :
    weightedLightRayIntegral (0 : ℝ × X → ℂ) γ W τ t = 0 := by
  simp [weightedLightRayIntegral_apply]

/-- The weighted light-ray integral with zero weight vanishes identically. -/
@[simp]
theorem weightedLightRayIntegral_zero_weight {X : Type*} (S : ℝ × X → ℂ) (γ : ℝ → X)
    (τ t : ℝ) : weightedLightRayIntegral S γ (0 : ℝ → ℂ) τ t = 0 := by
  simp [weightedLightRayIntegral_apply]

/-- The weighted light-ray integral over horizon $\tau = 0$ vanishes identically. -/
@[simp]
theorem weightedLightRayIntegral_zero_horizon {X : Type*} (S : ℝ × X → ℂ) (γ : ℝ → X)
    (W : ℝ → ℂ) (t : ℝ) : weightedLightRayIntegral S γ W 0 t = 0 := by
  simp [weightedLightRayIntegral_apply]

/-- Negating the source negates the weighted light-ray integral. -/
theorem weightedLightRayIntegral_neg_source {X : Type*} (S : ℝ × X → ℂ) (γ : ℝ → X) (W : ℝ → ℂ)
    (τ t : ℝ) :
    weightedLightRayIntegral (-S) γ W τ t = -weightedLightRayIntegral S γ W τ t := by
  simp only [weightedLightRayIntegral_apply, Pi.neg_apply, neg_mul, intervalIntegral.integral_neg]

/-- Negating the weight negates the weighted light-ray integral. -/
theorem weightedLightRayIntegral_neg_weight {X : Type*} (S : ℝ × X → ℂ) (γ : ℝ → X) (W : ℝ → ℂ)
    (τ t : ℝ) :
    weightedLightRayIntegral S γ (-W) τ t = -weightedLightRayIntegral S γ W τ t := by
  simp only [weightedLightRayIntegral_apply, Pi.neg_apply, mul_neg, intervalIntegral.integral_neg]

/-- Complex scalar homogeneity of `PaperLib.MeasureTheory.weightedLightRayIntegral` in the
source. -/
theorem weightedLightRayIntegral_smul_source {X : Type*} (c : ℂ) (S : ℝ × X → ℂ) (γ : ℝ → X)
    (W : ℝ → ℂ) (τ t : ℝ) :
    weightedLightRayIntegral (c • S) γ W τ t = c * weightedLightRayIntegral S γ W τ t := by
  simp only [weightedLightRayIntegral_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]

/-- Complex scalar homogeneity of `PaperLib.MeasureTheory.weightedLightRayIntegral` in the
weight. -/
theorem weightedLightRayIntegral_smul_weight {X : Type*} (S : ℝ × X → ℂ) (γ : ℝ → X) (c : ℂ)
    (W : ℝ → ℂ) (τ t : ℝ) :
    weightedLightRayIntegral S γ (c • W) τ t = c * weightedLightRayIntegral S γ W τ t := by
  simp only [weightedLightRayIntegral_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    intervalIntegral.integral_const_mul]

/-- Additivity of `PaperLib.MeasureTheory.weightedLightRayIntegral` in the source along interval
integrable rays. -/
theorem weightedLightRayIntegral_add_source {X : Type*} {S₁ S₂ : ℝ × X → ℂ} {γ : ℝ → X}
    {W : ℝ → ℂ} {τ t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ S₁ (t + s, γ s) * W s) volume 0 τ)
    (h₂ : IntervalIntegrable (fun s ↦ S₂ (t + s, γ s) * W s) volume 0 τ) :
    weightedLightRayIntegral (S₁ + S₂) γ W τ t =
      weightedLightRayIntegral S₁ γ W τ t + weightedLightRayIntegral S₂ γ W τ t := by
  simp only [weightedLightRayIntegral_apply, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add h₁ h₂

/-- Additivity of `PaperLib.MeasureTheory.weightedLightRayIntegral` in the weight along interval
integrable rays. -/
theorem weightedLightRayIntegral_add_weight {X : Type*} {S : ℝ × X → ℂ} {γ : ℝ → X}
    {W₁ W₂ : ℝ → ℂ} {τ t : ℝ}
    (h₁ : IntervalIntegrable (fun s ↦ S (t + s, γ s) * W₁ s) volume 0 τ)
    (h₂ : IntervalIntegrable (fun s ↦ S (t + s, γ s) * W₂ s) volume 0 τ) :
    weightedLightRayIntegral S γ (W₁ + W₂) τ t =
      weightedLightRayIntegral S γ W₁ τ t + weightedLightRayIntegral S γ W₂ τ t := by
  simp only [weightedLightRayIntegral_apply, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add h₁ h₂

/-- Uniform norm bound $\|(L_W S)(t)\| \le \max(M, 0)\max(C, 0)\tau$ for $\tau \ge 0$ when
$\|S(t + s, \gamma(s))\| \le M$ and $\|W(s)\| \le C$ on $(0, \tau]$. -/
theorem norm_weightedLightRayIntegral_le {X : Type*} {S : ℝ × X → ℂ} {γ : ℝ → X} {W : ℝ → ℂ}
    {τ t M C : ℝ} (hτ : 0 ≤ τ) (hS : ∀ s ∈ Set.Ioc 0 τ, ‖S (t + s, γ s)‖ ≤ M)
    (hW : ∀ s ∈ Set.Ioc 0 τ, ‖W s‖ ≤ C) :
    ‖weightedLightRayIntegral S γ W τ t‖ ≤ max M 0 * max C 0 * τ := by
  rw [weightedLightRayIntegral_apply]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max M 0 * max C 0)
    fun s hs ↦ ?_).trans_eq ?_
  · rw [Set.uIoc_of_le hτ] at hs
    rw [norm_mul]
    exact mul_le_mul ((hS s hs).trans (le_max_left M 0)) ((hW s hs).trans (le_max_left C 0))
      (norm_nonneg _) (le_max_right M 0)
  · rw [sub_zero, abs_of_nonneg hτ]

/-- If $\tau \ge 0$ and $S$ vanishes outside $[a, b]$, $(L_W S)(t) = 0$ outside $[a - \tau, b]$. -/
theorem weightedLightRayIntegral_eq_zero_of_notMem_Icc {X : Type*} {S : ℝ × X → ℂ} (γ : ℝ → X)
    (W : ℝ → ℂ) {a b τ t : ℝ} (hτ : 0 ≤ τ) (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0)
    (ht : t ∉ Set.Icc (a - τ) b) : weightedLightRayIntegral S γ W τ t = 0 := by
  rw [weightedLightRayIntegral_apply, intervalIntegral.integral_of_le hτ]
  have hzero : EqOn (fun s : ℝ ↦ S (t + s, γ s) * W s) (fun _ ↦ (0 : ℂ)) (Set.Ioc 0 τ) :=
    fun s hs ↦ by
      simp only [hS_supp _ _ fun hm : t + s ∈ Set.Icc a b ↦
        ht ⟨by linarith [hm.1, hs.2], by linarith [hm.2, hs.1]⟩, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioc hzero, integral_zero]

/-- If $\tau \ge 0$ and $S$ vanishes outside $[0, T]$, $(L_W S)(t) = 0$ outside $[-\tau, T]$. -/
theorem weightedLightRayIntegral_eq_zero_of_notMem_neg_Icc {X : Type*} {S : ℝ × X → ℂ} (γ : ℝ → X)
    (W : ℝ → ℂ) {T τ t : ℝ} (hτ : 0 ≤ τ) (hS_supp : ∀ u x, u ∉ Set.Icc 0 T → S (u, x) = 0)
    (ht : t ∉ Set.Icc (-τ) T) : weightedLightRayIntegral S γ W τ t = 0 :=
  weightedLightRayIntegral_eq_zero_of_notMem_Icc γ W hτ hS_supp (by simpa only [zero_sub] using ht)

/-- For $\tau \ge 0$, $W = 1$, and $S = \mathbf{1}_{[0, \tau] \times X}$, $(L_1 S)(0) = \tau$. -/
theorem weightedLightRayIntegral_indicator_zero {X : Type*} (γ : ℝ → X) {τ : ℝ} (hτ : 0 ≤ τ) :
    weightedLightRayIntegral (Set.indicator (Set.Icc 0 τ ×ˢ Set.univ) (fun _ ↦ (1 : ℂ)))
      γ (fun _ ↦ (1 : ℂ)) τ 0 = τ := by
  rw [weightedLightRayIntegral_apply, intervalIntegral.integral_of_le hτ]
  have hone : EqOn (fun s : ℝ ↦
        Set.indicator (Set.Icc 0 τ ×ˢ Set.univ) (fun _ ↦ (1 : ℂ)) ((0 : ℝ) + s, γ s) * (1 : ℂ))
      (fun _ ↦ (1 : ℂ)) (Set.Ioc 0 τ) := fun s hs ↦ by
    have hm : ((0 : ℝ) + s, γ s) ∈ Set.Icc 0 τ ×ˢ (Set.univ : Set X) :=
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩
    dsimp only
    rw [Set.indicator_of_mem hm, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioc hone, setIntegral_const, Measure.real_def,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hτ, Complex.real_smul, mul_one]

private lemma integrable_weightedLightRay_of_prod {X : Type*} {S : ℝ × X → ℂ} {γ : ℝ → X}
    {W : ℝ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ)
    (hprod : Integrable (fun p : ℝ × ℝ ↦ S (p.1 + p.2, γ p.2) * W p.2)
      (volume.prod (volume.restrict (Set.Ioc 0 τ)))) :
    Integrable (weightedLightRayIntegral S γ W τ) volume := by
  refine hprod.integral_prod_left.congr (.of_forall fun t ↦ ?_)
  rw [weightedLightRayIntegral_apply, intervalIntegral.integral_of_le hτ]

private lemma integrable_prod_pow_weightedLightRay {X : Type*} [MeasurableSpace X] {S : ℝ × X → ℂ}
    {γ : ℝ → X} {W : ℝ → ℂ} {a b τ M C : ℝ} (hS_meas : Measurable S) (hγ_meas : Measurable γ)
    (hW_meas : Measurable W) (hS_bdd : ∀ p, ‖S p‖ ≤ M) (hW_bdd : ∀ s ∈ Set.Ioc 0 τ, ‖W s‖ ≤ C)
    (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0) (k : ℕ) (η : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ (-Complex.I * p.1) ^ k * Complex.exp (-Complex.I * η * p.1) *
      (S (p.1 + p.2, γ p.2) * W p.2)) (volume.prod (volume.restrict (Set.Ioc 0 τ))) := by
  let μs : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
  have hμs : IsFiniteMeasure μs := isFiniteMeasure_restrict_Ioc 0 τ
  let K : ℝ := (max |a - τ| |b|) ^ k * (max M 0 * max C 0)
  have h_dom : Integrable (fun p : ℝ × ℝ ↦
      Set.indicator (Set.Icc (a - τ) b) (fun _ : ℝ ↦ K) p.1) (volume.prod μs) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).comp_fst μs
  have h_ph : Continuous (fun t : ℝ ↦ (-Complex.I * t) ^ k * Complex.exp (-Complex.I * η * t)) :=
    by fun_prop
  have h_meas : Measurable (fun p : ℝ × ℝ ↦ (-Complex.I * p.1) ^ k *
      Complex.exp (-Complex.I * η * p.1) * (S (p.1 + p.2, γ p.2) * W p.2)) :=
    (h_ph.measurable.comp measurable_fst).mul
      ((hS_meas.comp (measurable_add.prodMk (hγ_meas.comp measurable_snd))).mul
        (hW_meas.comp measurable_snd))
  refine h_dom.mono' h_meas.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp2
  by_cases hp1 : p.1 ∈ Set.Icc (a - τ) b
  · rw [Set.indicator_of_mem hp1, norm_mul, norm_mul, norm_exp_neg_I_mul_real_mul, mul_one,
      norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_mul]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_le_max_abs_of_mem_Icc hp1) k)
      (mul_le_mul ((hS_bdd _).trans (le_max_left M 0))
        ((hW_bdd p.2 hp2).trans (le_max_left C 0)) (norm_nonneg _) (le_max_right M 0))
      (by positivity) (by positivity)
  · have hnot : p.1 + p.2 ∉ Set.Icc a b := fun hm ↦ hp1 ⟨by linarith [hm.1, hp2.2],
      by linarith [hm.2, hp2.1]⟩
    rw [Set.indicator_of_notMem hp1, hS_supp _ _ hnot, zero_mul, mul_zero, norm_zero]

private lemma fubinize_angularFourier1D_weightedLightRay {X : Type*} {S : ℝ × X → ℂ} {γ : ℝ → X}
    {W : ℝ → ℂ} {τ : ℝ} (hτ : 0 ≤ τ) (η : ℝ) (hjoint : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (-Complex.I * η * p.1) * (S (p.1 + p.2, γ p.2) * W p.2))
      (volume.prod (volume.restrict (Set.Ioc 0 τ)))) :
    angularFourier1D (weightedLightRayIntegral S γ W τ) η = ∫ s in (0 : ℝ)..τ,
      Complex.exp (Complex.I * η * s) * angularFourier1D (fun u ↦ S (u, γ s)) η * W s := by
  have h_lhs : angularFourier1D (weightedLightRayIntegral S γ W τ) η =
      ∫ t : ℝ, ∫ s in Set.Ioc 0 τ,
        Complex.exp (-Complex.I * η * t) * (S (t + s, γ s) * W s) := by
    rw [angularFourier1D_apply]
    congr 1 with t
    rw [weightedLightRayIntegral_apply, intervalIntegral.integral_of_le hτ, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      rw [mul_comm (S (t + s, γ s) * W s)]
      congr 2
      ring
  rw [h_lhs, ← integral_prod _ hjoint, integral_prod_symm _ hjoint,
    intervalIntegral.integral_of_le hτ]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun u : ℝ ↦ Complex.exp (-Complex.I * η * ((u : ℂ) - s)) * (S (u, γ s) * W s)) s
  have h_in : (∫ t : ℝ, Complex.exp (-Complex.I * η * t) * (S (t + s, γ s) * W s)) =
      ∫ u : ℝ, Complex.exp (-Complex.I * η * ((u : ℂ) - s)) * (S (u, γ s) * W s) := by
    rw [← hshift]
    congr 1 with t
    congr 2
    push_cast
    ring
  rw [h_in, angularFourier1D_apply, ← integral_const_mul, ← integral_mul_const]
  congr 1 with u
  rw [show Complex.exp (-Complex.I * η * ((u : ℂ) - s)) =
    Complex.exp (Complex.I * η * s) * Complex.exp (-Complex.I * u * η) by
    rw [← Complex.exp_add]
    congr 1
    ring]
  ring

/-- Compactly time-supported bounded measurable sources have $L^1(\mathbb{R})$ weighted light-ray
integrals. -/
theorem integrable_weightedLightRayIntegral {X : Type*} [MeasurableSpace X] {S : ℝ × X → ℂ}
    {γ : ℝ → X} {W : ℝ → ℂ} {a b τ M C : ℝ} (hτ : 0 ≤ τ) (hS_meas : Measurable S)
    (hγ_meas : Measurable γ) (hW_meas : Measurable W) (hS_bdd : ∀ p, ‖S p‖ ≤ M)
    (hW_bdd : ∀ s ∈ Set.Ioc 0 τ, ‖W s‖ ≤ C) (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0) :
    Integrable (weightedLightRayIntegral S γ W τ) volume :=
  integrable_weightedLightRay_of_prod hτ <| by
    simpa only [pow_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] using
      integrable_prod_pow_weightedLightRay hS_meas hγ_meas hW_meas hS_bdd hW_bdd hS_supp 0 0

/-- Fubini time-Fourier slice identity for compactly time-supported weighted light-ray integrals. -/
theorem angularFourier1D_weightedLightRayIntegral {X : Type*} [MeasurableSpace X] {S : ℝ × X → ℂ}
    {γ : ℝ → X} {W : ℝ → ℂ} {a b τ M C : ℝ} (hτ : 0 ≤ τ) (hS_meas : Measurable S)
    (hγ_meas : Measurable γ) (hW_meas : Measurable W) (hS_bdd : ∀ p, ‖S p‖ ≤ M)
    (hW_bdd : ∀ s ∈ Set.Ioc 0 τ, ‖W s‖ ≤ C) (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0)
    (η : ℝ) : angularFourier1D (weightedLightRayIntegral S γ W τ) η = ∫ s in (0 : ℝ)..τ,
      Complex.exp (Complex.I * η * s) * angularFourier1D (fun u ↦ S (u, γ s)) η * W s :=
  fubinize_angularFourier1D_weightedLightRay hτ η <| by
    simpa only [pow_zero, one_mul] using
      integrable_prod_pow_weightedLightRay hS_meas hγ_meas hW_meas hS_bdd hW_bdd hS_supp 0 η

private lemma integrable_slice_S {X : Type*} [MeasurableSpace X] {S : ℝ × X → ℂ} {a b M : ℝ}
    (hS_meas : Measurable S) (hS_bdd : ∀ p, ‖S p‖ ≤ M)
    (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0) (x : X) :
    Integrable (fun u : ℝ ↦ S (u, x)) volume :=
  integrable_of_ae_bdd_of_ae_support_Icc' (a := a) (b := b) (M := M)
    (aestronglyMeasurable_slice hS_meas x)
    (.of_forall fun u ↦ hS_bdd (u, x)) (.of_forall fun u hu ↦ hS_supp u x hu)

private lemma measurable_iteratedDeriv_angularFourier1D_slice {X : Type*} [MeasurableSpace X]
    {S : ℝ × X → ℂ} {a b M : ℝ} (hS_meas : Measurable S) (hS_bdd : ∀ p, ‖S p‖ ≤ M)
    (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0) (j : ℕ) (η : ℝ) :
    Measurable (fun x : X ↦ iteratedDeriv j (angularFourier1D (fun u ↦ S (u, x))) η) := by
  rw [show (fun x : X ↦ iteratedDeriv j (angularFourier1D (fun u ↦ S (u, x))) η) =
      fun x : X ↦ ∫ u : ℝ, (-Complex.I * u) ^ j * Complex.exp (-Complex.I * η * u) * S (u, x) by
    ext x
    rw [show angularFourier1D (fun u ↦ S (u, x)) =
      angularVectorFourier1D (fun u ↦ S (u, x)) from funext fun w ↦
      (angularVectorFourier1D_complex_eq' _ w).symm,
      iteratedDeriv_angularVectorFourier1D_of_ae_support_Icc
        (integrable_slice_S hS_meas hS_bdd hS_supp x) (.of_forall fun u hu ↦ hS_supp u x hu) j η]
    simp only [smul_eq_mul]]
  have h_ph : Continuous (fun u : ℝ ↦ (-Complex.I * u) ^ j * Complex.exp (-Complex.I * η * u)) :=
    by fun_prop
  exact ((h_ph.measurable.comp measurable_fst).mul hS_meas).stronglyMeasurable
    |>.integral_prod_left.measurable

private lemma norm_iteratedDeriv_angularFourier1D_slice_le {X : Type*} [MeasurableSpace X]
    {S : ℝ × X → ℂ} {a b M : ℝ} (hS_meas : Measurable S) (hS_bdd : ∀ p, ‖S p‖ ≤ M)
    (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0) (j : ℕ) (η : ℝ) (x : X) :
    ‖iteratedDeriv j (angularFourier1D (fun u ↦ S (u, x))) η‖ ≤
      (volume (Set.Icc a b)).toReal * ((max |a| |b|) ^ j * max M 0) := by
  let Rj : ℝ := max |a| |b|
  rw [show angularFourier1D (fun u ↦ S (u, x)) = angularVectorFourier1D (fun u ↦ S (u, x)) from
    funext fun w ↦ (angularVectorFourier1D_complex_eq' _ w).symm,
    iteratedDeriv_angularVectorFourier1D_of_ae_support_Icc
      (integrable_slice_S hS_meas hS_bdd hS_supp x) (.of_forall fun u hu ↦ hS_supp u x hu) j η]
  have h_dom : Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ Rj ^ j * max M 0)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) h_dom (.of_forall fun u ↦ ?_)).trans_eq ?_)
  · dsimp only
    by_cases hu : u ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hu, norm_smul, norm_mul, norm_exp_neg_I_mul_real_mul, mul_one,
        norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_le_max_abs_of_mem_Icc hu) j)
        ((hS_bdd _).trans (le_max_left M 0)) (norm_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hu, hS_supp u x hu, smul_zero, norm_zero]
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, smul_eq_mul]

private lemma inner_moment_integral_weightedLightRay {X : Type*} [MeasurableSpace X]
    {S : ℝ × X → ℂ} {γ : ℝ → X} {W : ℝ → ℂ} {a b M : ℝ} (hS_meas : Measurable S)
    (hS_bdd : ∀ p, ‖S p‖ ≤ M) (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0)
    (k : ℕ) (η s : ℝ) :
    (∫ t : ℝ, (-Complex.I * t) ^ k * Complex.exp (-Complex.I * η * t) *
        (S (t + s, γ s) * W s)) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
        ((Complex.I * s) ^ (k - j) * Complex.exp (Complex.I * η * s) *
          iteratedDeriv j (angularFourier1D (fun u ↦ S (u, γ s))) η * W s) := by
  have hS_int := integrable_slice_S hS_meas hS_bdd hS_supp (γ s)
  have hS_sp : ∀ᵐ u ∂volume, u ∉ Set.Icc a b → S (u, γ s) = 0 :=
    .of_forall fun u hu ↦ hS_supp u (γ s) hu
  have hshift := integral_add_right_eq_self (μ := volume) (fun u : ℝ ↦ (-Complex.I *
    ((u : ℂ) - s)) ^ k * Complex.exp (-Complex.I * η * ((u : ℂ) - s)) * (S (u, γ s) * W s)) s
  rw [show (∫ t : ℝ, (-Complex.I * t) ^ k * Complex.exp (-Complex.I * η * t) *
      (S (t + s, γ s) * W s)) = ∫ u : ℝ, (-Complex.I * ((u : ℂ) - s)) ^ k *
      Complex.exp (-Complex.I * η * ((u : ℂ) - s)) * (S (u, γ s) * W s) by
    rw [← hshift]
    congr 1 with t
    rw [show ((t + s : ℝ) : ℂ) - s = t by push_cast; ring]]
  have h_binom : (fun u : ℝ ↦ (-Complex.I * ((u : ℂ) - s)) ^ k *
        Complex.exp (-Complex.I * η * ((u : ℂ) - s)) * (S (u, γ s) * W s)) =
      fun u : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℂ) * ((Complex.I * s) ^ (k - j) * Complex.exp (Complex.I * η * s) *
          ((-Complex.I * u) ^ j * Complex.exp (-Complex.I * η * u) * S (u, γ s)) * W s) := by
    ext u
    rw [show (-Complex.I * ((u : ℂ) - s)) ^ k = ((-Complex.I * u) + (Complex.I * s)) ^ k by
      congr 1; ring, add_pow, show Complex.exp (-Complex.I * η * ((u : ℂ) - s)) =
      Complex.exp (Complex.I * η * s) * Complex.exp (-Complex.I * η * u) by
      rw [← Complex.exp_add]; congr 1; ring, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_binom, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show angularFourier1D (fun u ↦ S (u, γ s)) =
      angularVectorFourier1D (fun u ↦ S (u, γ s)) from funext fun w ↦
      (angularVectorFourier1D_complex_eq' _ w).symm,
      iteratedDeriv_angularVectorFourier1D_of_ae_support_Icc hS_int hS_sp j η]
    simp only [smul_eq_mul]
    rw [integral_const_mul]
    congr 1
    rw [integral_mul_const, integral_const_mul]
  · intro j _
    have hj_mom := integrable_pow_smul_of_ae_support_Icc' hS_int hS_sp j
    have h_ph : Continuous (fun u : ℝ ↦ (-Complex.I * u) ^ j * Complex.exp (-Complex.I * η * u)) :=
      by fun_prop
    have hj_base : Integrable (fun u : ℝ ↦
        (-Complex.I * u) ^ j * Complex.exp (-Complex.I * η * u) * S (u, γ s)) volume := by
      refine hj_mom.norm.mono' (h_ph.aestronglyMeasurable.mul hS_int.aestronglyMeasurable)
        (.of_forall fun u ↦ ?_)
      rw [norm_mul, norm_mul, norm_exp_neg_I_mul_real_mul, mul_one, norm_pow, norm_mul,
        norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
        Real.norm_eq_abs, abs_pow]
    exact (hj_base.const_mul ((Complex.I * s) ^ (k - j) * Complex.exp (Complex.I * η * s))
      |>.mul_const (W s)).const_mul (k.choose j : ℂ)

private lemma integrable_leibniz_term_Ioc {X : Type*} [MeasurableSpace X] {S : ℝ × X → ℂ}
    {γ : ℝ → X} {W : ℝ → ℂ} {a b τ M C : ℝ} (hS_meas : Measurable S) (hγ_meas : Measurable γ)
    (hW_meas : Measurable W) (hS_bdd : ∀ p, ‖S p‖ ≤ M) (hW_bdd : ∀ s ∈ Set.Ioc 0 τ, ‖W s‖ ≤ C)
    (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0) (k j : ℕ) (η : ℝ) :
    Integrable (fun s : ℝ ↦
      (k.choose j : ℂ) * ((Complex.I * s) ^ (k - j) * Complex.exp (Complex.I * η * s) *
        iteratedDeriv j (angularFourier1D (fun u ↦ S (u, γ s))) η * W s))
      (volume.restrict (Set.Ioc 0 τ)) := by
  have hμs : IsFiniteMeasure (volume.restrict (Set.Ioc 0 τ)) := isFiniteMeasure_restrict_Ioc 0 τ
  have hj_meas := measurable_iteratedDeriv_angularFourier1D_slice hS_meas hS_bdd hS_supp j η
  have h_s_cont : Continuous (fun s : ℝ ↦
      (Complex.I * s) ^ (k - j) * Complex.exp (Complex.I * η * s)) := by fun_prop
  have hs_meas : Measurable (fun s : ℝ ↦
      (k.choose j : ℂ) * ((Complex.I * s) ^ (k - j) * Complex.exp (Complex.I * η * s) *
        iteratedDeriv j (angularFourier1D (fun u ↦ S (u, γ s))) η * W s)) :=
    measurable_const.mul ((h_s_cont.measurable.mul (hj_meas.comp hγ_meas)).mul hW_meas)
  let K_s : ℝ := (k.choose j : ℝ) *
    (τ ^ (k - j) * ((volume (Set.Icc a b)).toReal * ((max |a| |b|) ^ j * max M 0)) * max C 0)
  refine (integrable_const K_s).mono' hs_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hτ : 0 ≤ τ := hs.1.le.trans hs.2
  rw [norm_mul, Complex.norm_natCast, norm_mul, norm_mul, norm_mul, norm_exp_I_mul_real_mul,
    mul_one, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.1.le]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ((hW_bdd s hs).trans (le_max_left C 0))
    (norm_nonneg _) (by positivity)) (Nat.cast_nonneg _)
  exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 (k - j))
    (norm_iteratedDeriv_angularFourier1D_slice_le hS_meas hS_bdd hS_supp j η (γ s))
    (norm_nonneg _) (by positivity)

/-- Higher $\eta$-derivative Leibniz formula for weighted light-ray integrals. -/
theorem iteratedDeriv_angularFourier1D_weightedLightRayIntegral {X : Type*} [MeasurableSpace X]
    {S : ℝ × X → ℂ} {γ : ℝ → X} {W : ℝ → ℂ} {a b τ M C : ℝ} (hτ : 0 ≤ τ) (hS_meas : Measurable S)
    (hγ_meas : Measurable γ) (hW_meas : Measurable W) (hS_bdd : ∀ p, ‖S p‖ ≤ M)
    (hW_bdd : ∀ s ∈ Set.Ioc 0 τ, ‖W s‖ ≤ C) (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0)
    (k : ℕ) (η : ℝ) : iteratedDeriv k (angularFourier1D (weightedLightRayIntegral S γ W τ)) η =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
        ∫ s in (0 : ℝ)..τ, (Complex.I * s) ^ (k - j) * Complex.exp (Complex.I * η * s) *
          iteratedDeriv j (angularFourier1D (fun u ↦ S (u, γ s))) η * W s := by
  let μs : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
  have hμs : IsFiniteMeasure μs := isFiniteMeasure_restrict_Ioc 0 τ
  -- Step 1: Express the $k$-th derivative as a moment integral over $\mathbb{R} \times (0, \tau]$.
  have hLW_int :=
    integrable_weightedLightRayIntegral hτ hS_meas hγ_meas hW_meas hS_bdd hW_bdd hS_supp
  have hLW_supp : ∀ᵐ t ∂volume, t ∉ Set.Icc (a - τ) b → weightedLightRayIntegral S γ W τ t = 0 :=
    .of_forall fun t ht ↦ weightedLightRayIntegral_eq_zero_of_notMem_Icc γ W hτ hS_supp ht
  rw [show angularFourier1D (weightedLightRayIntegral S γ W τ) =
      angularVectorFourier1D (weightedLightRayIntegral S γ W τ) from funext fun x ↦
      (angularVectorFourier1D_complex_eq' _ x).symm,
    iteratedDeriv_angularVectorFourier1D_of_ae_support_Icc hLW_int hLW_supp k η]
  have hjoint :=
    integrable_prod_pow_weightedLightRay hS_meas hγ_meas hW_meas hS_bdd hW_bdd hS_supp k η
  have h_lhs : (∫ t : ℝ, ((-Complex.I * t) ^ k * Complex.exp (-Complex.I * η * t)) •
        weightedLightRayIntegral S γ W τ t) = ∫ t : ℝ, ∫ s, (-Complex.I * t) ^ k *
          Complex.exp (-Complex.I * η * t) * (S (t + s, γ s) * W s) ∂μs := by
    congr 1 with t
    rw [smul_eq_mul, weightedLightRayIntegral_apply, intervalIntegral.integral_of_le hτ,
      ← integral_const_mul]
  -- Step 2: Apply Fubini and expand the shifted inner moment integral binomially.
  rw [h_lhs, ← integral_prod _ hjoint, integral_prod_symm _ hjoint]
  simp_rw [inner_moment_integral_weightedLightRay hS_meas hS_bdd hS_supp k η]
  -- Step 3: Pull the finite sum out of the outer $s$-integral.
  rw [integral_finsetSum _ fun j _ ↦
    integrable_leibniz_term_Ioc hS_meas hγ_meas hW_meas hS_bdd hW_bdd hS_supp k j η]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, intervalIntegral.integral_of_le hτ]

/-- Higher $\eta$-derivative Leibniz identity at $\eta = 0$. -/
theorem iteratedDeriv_angularFourier1D_weightedLightRayIntegral_zero {X : Type*} [MeasurableSpace X]
    {S : ℝ × X → ℂ} {γ : ℝ → X} {W : ℝ → ℂ} {a b τ M C : ℝ} (hτ : 0 ≤ τ) (hS_meas : Measurable S)
    (hγ_meas : Measurable γ) (hW_meas : Measurable W) (hS_bdd : ∀ p, ‖S p‖ ≤ M)
    (hW_bdd : ∀ s ∈ Set.Ioc 0 τ, ‖W s‖ ≤ C) (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0)
    (k : ℕ) : iteratedDeriv k (angularFourier1D (weightedLightRayIntegral S γ W τ)) 0 =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
        ∫ s in (0 : ℝ)..τ, (Complex.I * s) ^ (k - j) *
          iteratedDeriv j (angularFourier1D (fun u ↦ S (u, γ s))) 0 * W s := by
  rw [iteratedDeriv_angularFourier1D_weightedLightRayIntegral hτ hS_meas hγ_meas hW_meas hS_bdd
    hW_bdd hS_supp k 0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by simp

end CompactTimeLightRayLeibniz

section InductiveLightRayUniqueness

open Filter

private lemma ae_prod_eq_zero_of_ae_slice_eq_zero {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [SigmaFinite μX] {S : ℝ × X → ℂ} (hS_meas : Measurable S)
    (hx_ae : ∀ᵐ x ∂μX, ∀ᵐ t ∂volume, S (t, x) = 0) : S =ᵐ[volume.prod μX] 0 := by
  have h_zero_meas : MeasurableSet {q : X × ℝ | S (q.2, q.1) = 0} :=
    (measurableSet_singleton (0 : ℂ)).preimage (hS_meas.comp measurable_swap)
  exact (Measure.measurePreserving_swap (μ := volume) (ν := μX)).quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae h_zero_meas).mpr hx_ae)

private lemma ae_ae_weightedLightRay_of_prod_ae_zero {X : Type*} {Γ : Type*} [MeasurableSpace Γ]
    {μΓ : Measure Γ} [SigmaFinite μΓ] {τ : Γ → ℝ} {γ : Γ → ℝ → X} {W : Γ → ℝ → ℂ} {S : ℝ × X → ℂ}
    (hLW : ∀ᵐ p : ℝ × Γ ∂(volume.prod μΓ),
      weightedLightRayIntegral S (γ p.2) (W p.2) (τ p.2) p.1 = 0) :
    ∀ᵐ r ∂μΓ, ∀ᵐ t ∂volume, weightedLightRayIntegral S (γ r) (W r) (τ r) t = 0 :=
  Measure.ae_ae_of_ae_prod (show ∀ᵐ q : Γ × ℝ ∂(μΓ.prod volume),
    weightedLightRayIntegral S (γ q.1) (W q.1) (τ q.1) q.2 = 0 from
    (Measure.measurePreserving_swap (μ := μΓ) (ν := volume)).quasiMeasurePreserving.ae hLW)

private lemma angularFourier1D_eq_zero_of_ae_zero {f : ℝ → ℂ} (hf : ∀ᵐ t ∂volume, f t = 0) (η : ℝ) :
    angularFourier1D f η = 0 := by
  rw [angularFourier1D_apply, integral_congr_ae (hf.mono fun _ ht ↦ by rw [ht, zero_mul]),
    integral_zero]

/-- Strong-induction jet vanishing for the weighted light-ray transform under null-pullback
transversality and stationary weighted X-ray a.e.-injectivity. -/
theorem iteratedDeriv_angularFourier1D_zero_ae_eq_zero_of_weightedLightRayIntegral
    {X : Type*} [MeasurableSpace X] {μX : Measure X} {Γ : Type*} [MeasurableSpace Γ]
    {μΓ : Measure Γ} {τ : Γ → ℝ} {γ : Γ → ℝ → X} {W : Γ → ℝ → ℂ} (hτ : ∀ r, 0 ≤ τ r)
    (hγ_meas : ∀ r, Measurable (γ r)) (hW_meas : ∀ r, Measurable (W r))
    (hW_bdd : ∀ r, ∃ C, ∀ s ∈ Set.Ioc 0 (τ r), ‖W r s‖ ≤ C)
    (h_null : ∀ {A : Set X}, MeasurableSet A → μX A = 0 →
      ∀ᵐ r ∂μΓ, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (τ r)), γ r s ∉ A)
    (h_inj : ∀ f : X → ℂ, Measurable f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      (∀ᵐ r ∂μΓ, ∫ s in (0 : ℝ)..(τ r), f (γ r s) * W r s = 0) → f =ᵐ[μX] 0)
    {a b M : ℝ} {S : ℝ × X → ℂ} (hS_meas : Measurable S) (hS_bdd : ∀ p, ‖S p‖ ≤ M)
    (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0)
    (hLW_ae : ∀ᵐ r ∂μΓ, ∀ᵐ t ∂volume, weightedLightRayIntegral S (γ r) (W r) (τ r) t = 0)
    (k : ℕ) : (fun x : X ↦ iteratedDeriv k (angularFourier1D (fun u ↦ S (u, x))) 0) =ᵐ[μX] 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let fk : X → ℂ := fun x ↦ iteratedDeriv k (angularFourier1D (fun u ↦ S (u, x))) 0
    -- Step 1: Pull back the inductive jet vanishing for $j < k$ along $\gamma_r$.
    have h_low : ∀ j ∈ (Finset.range k : Set ℕ), ∀ᵐ r ∂μΓ, ∫ s in (0 : ℝ)..(τ r),
        (Complex.I * s) ^ (k - j) * iteratedDeriv j (angularFourier1D (fun u ↦ S (u, γ r s))) 0 *
          W r s = 0 := fun j hj ↦ by
      obtain ⟨Aj, hAj_sub, hAj_meas, hAj_null⟩ :=
        exists_measurable_superset_of_null (ae_iff.mp (ih j (Finset.mem_range.mp hj)))
      filter_upwards [h_null hAj_meas hAj_null] with r hr
      rw [intervalIntegral.integral_of_le (hτ r)]
      have hr0 : (fun s : ℝ ↦ (Complex.I * s) ^ (k - j) *
            iteratedDeriv j (angularFourier1D (fun u ↦ S (u, γ r s))) 0 * W r s) =ᵐ[
          volume.restrict (Set.Ioc 0 (τ r))] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hr] with s hs_notMem
        simp only [show iteratedDeriv j (angularFourier1D (fun u ↦ S (u, γ r s))) 0 = 0 from
          by_contra fun hne ↦ hs_notMem (hAj_sub hne), mul_zero, zero_mul]
      rw [integral_congr_ae hr0, integral_zero]
    -- Step 2: Collapse the Leibniz jet at $\eta = 0$ and invoke stationary ray injectivity.
    refine h_inj fk (measurable_iteratedDeriv_angularFourier1D_slice hS_meas hS_bdd hS_supp k 0)
      ⟨_, norm_iteratedDeriv_angularFourier1D_slice_le hS_meas hS_bdd hS_supp k 0⟩ ?_
    filter_upwards [hLW_ae, (ae_ball_iff (Finset.countable_toSet (Finset.range k))).mpr h_low]
      with r hr_zero hr_low
    obtain ⟨Cr, hCr⟩ := hW_bdd r
    have h_lhs0 : iteratedDeriv k
        (angularFourier1D (weightedLightRayIntegral S (γ r) (W r) (τ r))) 0 = 0 := by
      rw [funext (angularFourier1D_eq_zero_of_ae_zero hr_zero)]
      simp
    have h_leib := iteratedDeriv_angularFourier1D_weightedLightRayIntegral_zero (hτ r)
      hS_meas (hγ_meas r) (hW_meas r) hS_bdd hCr hS_supp k
    rw [h_lhs0, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by rw [hr_low j hj, mul_zero],
      zero_add, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self] at h_leib
    simpa only [fk, pow_zero, one_mul] using h_leib.symm

/-- Iterated-a.e. inductive injectivity of the weighted light-ray transform on bounded measurable
compactly time-supported sources. -/
theorem ae_eq_zero_of_weightedLightRayIntegral_iterated_ae_eq_zero
    {X : Type*} [MeasurableSpace X] {μX : Measure X} [SigmaFinite μX]
    {Γ : Type*} [MeasurableSpace Γ] {μΓ : Measure Γ} {τ : Γ → ℝ} {γ : Γ → ℝ → X} {W : Γ → ℝ → ℂ}
    (hτ : ∀ r, 0 ≤ τ r) (hγ_meas : ∀ r, Measurable (γ r)) (hW_meas : ∀ r, Measurable (W r))
    (hW_bdd : ∀ r, ∃ C, ∀ s ∈ Set.Ioc 0 (τ r), ‖W r s‖ ≤ C)
    (h_null : ∀ {A : Set X}, MeasurableSet A → μX A = 0 →
      ∀ᵐ r ∂μΓ, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (τ r)), γ r s ∉ A)
    (h_inj : ∀ f : X → ℂ, Measurable f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      (∀ᵐ r ∂μΓ, ∫ s in (0 : ℝ)..(τ r), f (γ r s) * W r s = 0) → f =ᵐ[μX] 0)
    {a b M : ℝ} {S : ℝ × X → ℂ} (hS_meas : Measurable S) (hS_bdd : ∀ p, ‖S p‖ ≤ M)
    (hS_supp : ∀ u x, u ∉ Set.Icc a b → S (u, x) = 0)
    (hLW_ae : ∀ᵐ r ∂μΓ, ∀ᵐ t ∂volume, weightedLightRayIntegral S (γ r) (W r) (τ r) t = 0) :
    S =ᵐ[volume.prod μX] 0 := by
  have hjet_all := ae_all_iff.mpr fun k ↦
    iteratedDeriv_angularFourier1D_zero_ae_eq_zero_of_weightedLightRayIntegral hτ hγ_meas
      hW_meas hW_bdd h_null h_inj hS_meas hS_bdd hS_supp hLW_ae k
  refine ae_prod_eq_zero_of_ae_slice_eq_zero hS_meas ?_
  filter_upwards [hjet_all] with x hx_jet
  refine ae_eq_zero_of_iteratedDeriv_angularVectorFourier1D_zero_eq_zero
    (integrable_slice_S hS_meas hS_bdd hS_supp x) (.of_forall fun t ht ↦ hS_supp t x ht) fun k ↦ ?_
  have hxk : iteratedDeriv k (angularFourier1D fun u ↦ S (u, x)) 0 = 0 := hx_jet k
  rw [← hxk]
  congr 1
  ext η
  exact angularVectorFourier1D_complex_eq' _ η

/-- Product-measure inductive injectivity of the weighted light-ray transform on bounded measurable
sources supported in $[0, T] \times X$. -/
theorem ae_eq_zero_of_weightedLightRayIntegral_ae_eq_zero {X : Type*} [MeasurableSpace X]
    {μX : Measure X} [SigmaFinite μX] {Γ : Type*} [MeasurableSpace Γ] {μΓ : Measure Γ}
    [SigmaFinite μΓ] {τ : Γ → ℝ} {γ : Γ → ℝ → X} {W : Γ → ℝ → ℂ} (hτ : ∀ r, 0 ≤ τ r)
    (hγ_meas : ∀ r, Measurable (γ r)) (hW_meas : ∀ r, Measurable (W r))
    (hW_bdd : ∀ r, ∃ C, ∀ s ∈ Set.Ioc 0 (τ r), ‖W r s‖ ≤ C)
    (h_null : ∀ {A : Set X}, MeasurableSet A → μX A = 0 →
      ∀ᵐ r ∂μΓ, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (τ r)), γ r s ∉ A)
    (h_inj : ∀ f : X → ℂ, Measurable f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      (∀ᵐ r ∂μΓ, ∫ s in (0 : ℝ)..(τ r), f (γ r s) * W r s = 0) → f =ᵐ[μX] 0)
    {T M : ℝ} {S : ℝ × X → ℂ} (hS_meas : Measurable S) (hS_bdd : ∀ p, ‖S p‖ ≤ M)
    (hS_supp : ∀ u x, u ∉ Set.Icc 0 T → S (u, x) = 0)
    (hLW : ∀ᵐ p : ℝ × Γ ∂(volume.prod μΓ),
      weightedLightRayIntegral S (γ p.2) (W p.2) (τ p.2) p.1 = 0) :
    S =ᵐ[volume.prod μX] 0 :=
  ae_eq_zero_of_weightedLightRayIntegral_iterated_ae_eq_zero hτ hγ_meas hW_meas hW_bdd
    h_null h_inj hS_meas hS_bdd hS_supp (ae_ae_weightedLightRay_of_prod_ae_zero hLW)

/-- $L^\infty(\mathbb{R} \times X)$ inductive injectivity of the weighted light-ray transform for
sources vanishing a.e. outside $[0, T] \times X$. -/
theorem ae_eq_zero_of_weightedLightRayIntegral_ae_eq_zero_of_memLp_top {X : Type*}
    [MeasurableSpace X] {μX : Measure X} [SigmaFinite μX] {Γ : Type*} [MeasurableSpace Γ]
    {μΓ : Measure Γ} [SigmaFinite μΓ] {τ : Γ → ℝ} {γ : Γ → ℝ → X} {W : Γ → ℝ → ℂ}
    (hτ : ∀ r, 0 ≤ τ r) (hγ_meas : ∀ r, Measurable (γ r)) (hW_meas : ∀ r, Measurable (W r))
    (hW_bdd : ∀ r, ∃ C, ∀ s ∈ Set.Ioc 0 (τ r), ‖W r s‖ ≤ C)
    (h_null : ∀ {A : Set X}, MeasurableSet A → μX A = 0 →
      ∀ᵐ r ∂μΓ, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (τ r)), γ r s ∉ A)
    (h_inj : ∀ f : X → ℂ, Measurable f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      (∀ᵐ r ∂μΓ, ∫ s in (0 : ℝ)..(τ r), f (γ r s) * W r s = 0) → f =ᵐ[μX] 0)
    {T : ℝ} {S : ℝ × X → ℂ} (hS_mem : MemLp S ⊤ (volume.prod μX))
    (hS_supp : ∀ᵐ p : ℝ × X ∂(volume.prod μX), p.1 ∉ Set.Icc 0 T → S p = 0)
    (hLW : ∀ᵐ p : ℝ × Γ ∂(volume.prod μΓ),
      weightedLightRayIntegral S (γ p.2) (W p.2) (τ p.2) p.1 = 0) :
    S =ᵐ[volume.prod μX] 0 := by
  -- Step 1: Extract a bounded measurable representative `S₁ =ᵐ S` supported in `[0, T] × X`.
  let M : ℝ := (eLpNorm S ⊤ (volume.prod μX)).toReal
  have hS_ae_bdd : ∀ᵐ p : ℝ × X ∂(volume.prod μX), ‖S p‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := S) (μ := volume.prod μX)] with p hp
    have hle := ENNReal.toReal_mono hS_mem.eLpNorm_lt_top.ne
      (hp.trans_eq (eLpNorm_exponent_top hS_mem.aestronglyMeasurable).symm)
    rwa [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] at hle
  let S₀ : ℝ × X → ℂ := hS_mem.aestronglyMeasurable.mk S
  have hS₀_meas : Measurable S₀ := hS_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let D : Set (ℝ × X) := {p : ℝ × X | p.1 ∈ Set.Icc 0 T ∧ ‖S₀ p‖ ≤ M}
  have hD_meas : MeasurableSet D :=
    (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_Iic.preimage hS₀_meas.norm)
  let S₁ : ℝ × X → ℂ := Set.indicator D S₀
  have hS₁_meas : Measurable S₁ := hS₀_meas.indicator hD_meas
  have hS₁_bdd : ∀ p, ‖S₁ p‖ ≤ max M 0 := fun p ↦ by
    dsimp only [S₁]
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp]
      exact hp.2.trans (le_max_left M 0)
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact le_max_right M 0
  have hS₁_supp : ∀ u x, u ∉ Set.Icc 0 T → S₁ (u, x) = 0 := fun u x hu ↦
    Set.indicator_of_notMem (s := D) (fun h ↦ hu h.1) S₀
  have hS₁_ae_eq : S₁ =ᵐ[volume.prod μX] S := by
    filter_upwards [hS_mem.aestronglyMeasurable.ae_eq_mk, hS_ae_bdd, hS_supp]
      with p hp_mk hp_bdd hp_supp
    dsimp only [S₁, D, S₀]
    by_cases hp : p ∈ {p : ℝ × X | p.1 ∈ Set.Icc 0 T ∧ ‖hS_mem.aestronglyMeasurable.mk S p‖ ≤ M}
    · rw [Set.indicator_of_mem hp]
      exact hp_mk.symm
    · rw [Set.indicator_of_notMem hp]
      exact if hp1 : p.1 ∈ Set.Icc 0 T then False.elim (hp ⟨hp1, hp_mk ▸ hp_bdd⟩)
        else (hp_supp hp1).symm
  -- Step 2: Transfer `S₁ =ᵐ S` along almost every ray via Fubini and null-pullback transversality.
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hS₁_ae_eq)
  have hZ_swap_ae : ∀ᵐ q : X × ℝ ∂(μX.prod volume), (q.2, q.1) ∉ Z := by
    rw [ae_iff, show {q : X × ℝ | ¬(q.2, q.1) ∉ Z} = Prod.swap ⁻¹' Z by ext; simp [Prod.swap],
      ← Measure.map_apply measurable_swap hZ_meas, Measure.prod_swap]
    exact hZ_null
  have hZ_slice : ∀ᵐ x ∂μX, volume {u : ℝ | (u, x) ∈ Z} = 0 :=
    (Measure.ae_ae_of_ae_prod hZ_swap_ae).mono fun x hx ↦ by
      rw [show {u : ℝ | (u, x) ∈ Z} = {u : ℝ | ¬(u, x) ∉ Z} by ext; simp]
      exact ae_iff.mp hx
  obtain ⟨A', hA'_sub, hA'_meas, hA'_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hZ_slice)
  have hLW₁_ae : ∀ᵐ r ∂μΓ, ∀ᵐ t ∂volume, weightedLightRayIntegral S₁ (γ r) (W r) (τ r) t = 0 := by
    filter_upwards [h_null hA'_meas hA'_null, ae_ae_weightedLightRay_of_prod_ae_zero hLW]
      with r hr hr_zero
    let μs : Measure ℝ := volume.restrict (Set.Ioc 0 (τ r))
    have hμs : IsFiniteMeasure μs := isFiniteMeasure_restrict_Ioc 0 (τ r)
    have h_ts_meas : MeasurableSet {q : ℝ × ℝ | (q.2 + q.1, γ r q.1) ∈ Z} := hZ_meas.preimage
      ((measurable_snd.add measurable_fst).prodMk ((hγ_meas r).comp measurable_fst))
    have h_st : ∀ᵐ s ∂μs, ∀ᵐ t ∂volume, (t + s, γ r s) ∉ Z := hr.mono fun s hs_notA' ↦
      (measurePreserving_add_right volume s).quasiMeasurePreserving.ae (ae_iff.mpr <| by
        rw [show {u : ℝ | ¬(u, γ r s) ∉ Z} = {u : ℝ | (u, γ r s) ∈ Z} by ext; simp]
        exact by_contra fun hne ↦ hs_notA' (hA'_sub hne))
    have h_swap : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μs), (p.1 + p.2, γ r p.2) ∉ Z :=
      (Measure.measurePreserving_swap (μ := volume) (ν := μs)).quasiMeasurePreserving.ae
        ((Measure.ae_prod_iff_ae_ae h_ts_meas.compl).mpr h_st)
    filter_upwards [Measure.ae_ae_of_ae_prod h_swap, hr_zero] with t ht ht_zero
    rw [← ht_zero, weightedLightRayIntegral_apply, weightedLightRayIntegral_apply,
      intervalIntegral.integral_of_le (hτ r), intervalIntegral.integral_of_le (hτ r)]
    refine integral_congr_ae ?_
    filter_upwards [ht] with s hs_notZ
    rw [by_contra fun hne : S₁ (t + s, γ r s) ≠ S (t + s, γ r s) ↦ hs_notZ (hZ_sub hne)]
  -- Step 3: Conclude `S₁ =ᵐ 0` by compact-time bounded injectivity, hence `S =ᵐ 0`.
  exact hS₁_ae_eq.symm.trans (ae_eq_zero_of_weightedLightRayIntegral_iterated_ae_eq_zero hτ hγ_meas
    hW_meas hW_bdd h_null h_inj hS₁_meas hS₁_bdd hS₁_supp hLW₁_ae)

end InductiveLightRayUniqueness

section InfiniteCylinderLightRay

open Filter
open scoped Topology

private lemma integrable_prod_dom_weightedLightRay {X : Type*} [MeasurableSpace X] {S : ℝ × X → ℂ}
    {γ : ℝ → X} {W : ℝ → ℂ} {g : ℝ → ℝ} {τ C : ℝ} (hS_meas : Measurable S)
    (hγ_meas : Measurable γ) (hW_meas : Measurable W) (hg_int : Integrable g volume)
    (hS_dom : ∀ t x, ‖S (t, x)‖ ≤ g t) (hW_bdd : ∀ s ∈ Set.Ioc 0 τ, ‖W s‖ ≤ C) (η : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * η * p.1) *
      (S (p.1 + p.2, γ p.2) * W p.2)) (volume.prod (volume.restrict (Set.Ioc 0 τ))) := by
  let μs : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
  have hμs : IsFiniteMeasure μs := isFiniteMeasure_restrict_Ioc 0 τ
  have h_qmp : QuasiMeasurePreserving (fun q : ℝ × ℝ ↦ q.2 + q.1) (μs.prod volume) volume := by
    have hfn : Measurable fun q : ℝ × ℝ ↦ q.2 + q.1 := measurable_snd.add measurable_fst
    refine ⟨hfn.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_⟩
    rw [Measure.map_apply hfn hA, Measure.prod_apply (hA.preimage hfn)]
    have hsl : ∀ s : ℝ, volume ((fun t ↦ t + s) ⁻¹' A) = 0 := fun s ↦
      ((measurePreserving_add_right volume s).measure_preimage hA.nullMeasurableSet).trans hA0
    simpa only [← Set.preimage_comp, Function.comp_def, hsl] using lintegral_zero
  have hg_swap_int : Integrable (fun q : ℝ × ℝ ↦ g (q.2 + q.1)) (μs.prod volume) := by
    refine integrable_prod_iff (hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving h_qmp)
      |>.mpr ⟨.of_forall fun s ↦ hg_int.comp_add_right s, ?_⟩
    rw [show (fun s : ℝ ↦ ∫ t : ℝ, ‖(g ∘ fun q : ℝ × ℝ ↦ q.2 + q.1) (s, t)‖) =
        fun _ : ℝ ↦ ∫ u : ℝ, ‖g u‖ from
      funext fun s ↦ integral_add_right_eq_self (μ := volume) (fun u : ℝ ↦ ‖g u‖) s]
    exact integrable_const _
  have hg_prod_int : Integrable (fun p : ℝ × ℝ ↦ g (p.1 + p.2) * max C 0) (volume.prod μs) :=
    (((Measure.measurePreserving_swap (μ := volume) (ν := μs)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hg_swap_int).mul_const (max C 0)
  have h_ph : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * η * t) := by fun_prop
  have h_meas : Measurable fun p : ℝ × ℝ ↦
      Complex.exp (-Complex.I * η * p.1) * (S (p.1 + p.2, γ p.2) * W p.2) :=
    (h_ph.measurable.comp measurable_fst).mul <|
      (hS_meas.comp (measurable_add.prodMk (hγ_meas.comp measurable_snd))).mul
        (hW_meas.comp measurable_snd)
  refine hg_prod_int.mono' h_meas.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp2
  rw [norm_mul, norm_exp_neg_I_mul_real_mul, one_mul, norm_mul]
  exact mul_le_mul (hS_dom _ _) ((hW_bdd p.2 hp2).trans (le_max_left C 0))
    (norm_nonneg _) ((norm_nonneg (S (p.1 + p.2, γ p.2))).trans (hS_dom _ _))

/-- If $S$ is measurable and dominated in time by $g \in L^1(\mathbb{R}; \mathbb{R})$, then
$t \mapsto (L_W S)(t)$ belongs to $L^1(\mathbb{R}; \mathbb{C})$. -/
theorem integrable_weightedLightRayIntegral_of_dom {X : Type*} [MeasurableSpace X] {S : ℝ × X → ℂ}
    {γ : ℝ → X} {W : ℝ → ℂ} {g : ℝ → ℝ} {τ C : ℝ} (hτ : 0 ≤ τ) (hS_meas : Measurable S)
    (hγ_meas : Measurable γ) (hW_meas : Measurable W) (hg_int : Integrable g volume)
    (hS_dom : ∀ t x, ‖S (t, x)‖ ≤ g t) (hW_bdd : ∀ s ∈ Set.Ioc 0 τ, ‖W s‖ ≤ C) :
    Integrable (weightedLightRayIntegral S γ W τ) volume :=
  integrable_weightedLightRay_of_prod hτ <| by
    simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] using
      integrable_prod_dom_weightedLightRay hS_meas hγ_meas hW_meas hg_int hS_dom hW_bdd 0

/-- Non-compact-time $L^1(\mathbb{R})$-dominated Fubini time-Fourier slice identity. -/
theorem angularFourier1D_weightedLightRayIntegral_of_dom {X : Type*} [MeasurableSpace X]
    {S : ℝ × X → ℂ} {γ : ℝ → X} {W : ℝ → ℂ} {g : ℝ → ℝ} {τ C : ℝ} (hτ : 0 ≤ τ)
    (hS_meas : Measurable S) (hγ_meas : Measurable γ) (hW_meas : Measurable W)
    (hg_int : Integrable g volume) (hS_dom : ∀ t x, ‖S (t, x)‖ ≤ g t)
    (hW_bdd : ∀ s ∈ Set.Ioc 0 τ, ‖W s‖ ≤ C) (η : ℝ) :
    angularFourier1D (weightedLightRayIntegral S γ W τ) η = ∫ s in (0 : ℝ)..τ,
      Complex.exp (Complex.I * η * s) * angularFourier1D (fun u ↦ S (u, γ s)) η * W s :=
  fubinize_angularFourier1D_weightedLightRay hτ η
    (integrable_prod_dom_weightedLightRay hS_meas hγ_meas hW_meas hg_int hS_dom hW_bdd η)

/-- Uniform spatial bound $\|\widehat{S}_t(\eta, y)\| \le \int_{\mathbb{R}} g(u)\,du$ for any source
$S$ dominated in time by $g \in L^1(\mathbb{R}; \mathbb{R})$. -/
theorem norm_angularFourier1D_slice_le_integral {X : Type*} {S : ℝ × X → ℂ} {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hS_dom : ∀ t x, ‖S (t, x)‖ ≤ g t) (η : ℝ) (y : X) :
    ‖angularFourier1D (fun u ↦ S (u, y)) η‖ ≤ ∫ u : ℝ, g u := by
  rw [angularFourier1D_apply]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hg_int (.of_forall fun u ↦ ?_))
  dsimp only
  rw [norm_mul, norm_exp_neg_I_mul_real_mul, mul_one]
  exact hS_dom u y

private lemma weighted_ray_angularFourier1D_slice_ae_eq_zero {X : Type*} [MeasurableSpace X]
    {Γ : Type*} [MeasurableSpace Γ] {μΓ : Measure Γ} [SigmaFinite μΓ] {τ : Γ → ℝ}
    {γ : Γ → ℝ → X} {W : Γ → ℝ → ℂ} {g : ℝ → ℝ} (hτ : ∀ r, 0 ≤ τ r)
    (hγ_meas : ∀ r, Measurable (γ r)) (hW_meas : ∀ r, Measurable (W r))
    (hW_bdd : ∀ r, ∃ C, ∀ s ∈ Set.Ioc 0 (τ r), ‖W r s‖ ≤ C) (hg_int : Integrable g volume)
    {S : ℝ × X → ℂ} (hS_meas : Measurable S) (hS_dom : ∀ t x, ‖S (t, x)‖ ≤ g t)
    (hLW : ∀ᵐ p : ℝ × Γ ∂(volume.prod μΓ),
      weightedLightRayIntegral S (γ p.2) (W p.2) (τ p.2) p.1 = 0) (η : ℝ) : ∀ᵐ r ∂μΓ,
      ∫ s in (0 : ℝ)..(τ r),
        Complex.exp (Complex.I * η * s) * angularFourier1D (fun u ↦ S (u, γ r s)) η * W r s = 0 :=
  (ae_ae_weightedLightRay_of_prod_ae_zero hLW).mono fun r hr_zero ↦ by
    obtain ⟨Cr, hCr⟩ := hW_bdd r
    exact (angularFourier1D_weightedLightRayIntegral_of_dom (hτ r) hS_meas (hγ_meas r) (hW_meas r)
      hg_int hS_dom hCr η).symm.trans (angularFourier1D_eq_zero_of_ae_zero hr_zero η)

private lemma ae_eq_zero_of_dom_of_angularFourier1D_rat_ae_eq_zero {X : Type*} [MeasurableSpace X]
    {μX : Measure X} [SigmaFinite μX] {g : ℝ → ℝ} (hg_int : Integrable g volume) {S : ℝ × X → ℂ}
    (hS_meas : Measurable S) (hS_dom : ∀ t x, ‖S (t, x)‖ ≤ g t)
    (hrat : ∀ q : ℚ, (fun x : X ↦ angularFourier1D (fun u ↦ S (u, x)) (q : ℝ)) =ᵐ[μX] 0) :
    S =ᵐ[volume.prod μX] 0 := by
  refine ae_prod_eq_zero_of_ae_slice_eq_zero hS_meas ?_
  filter_upwards [ae_all_iff.mpr hrat] with x hxq
  have hx_int : Integrable (fun u ↦ S (u, x)) volume :=
    hg_int.mono' (aestronglyMeasurable_slice hS_meas x) (.of_forall fun u ↦ hS_dom u x)
  have hcont_η : Continuous (angularFourier1D (fun u ↦ S (u, x))) := by
    rw [show angularFourier1D (fun u ↦ S (u, x)) =
        fun η : ℝ ↦ ∫ u : ℝ, S (u, x) * Complex.exp (-Complex.I * u * η) from
      funext fun _ ↦ angularFourier1D_apply _ _]
    refine _root_.MeasureTheory.continuous_of_dominated
      (fun η ↦ hx_int.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (fun η ↦ .of_forall fun u ↦ ?_) hx_int.norm (.of_forall fun u ↦ by fun_prop)
    rw [norm_mul, norm_exp_neg_I_mul_real_mul, mul_one]
  refine ae_eq_zero_of_integrable_of_angularVectorFourier1D_eq_zero hx_int fun η ↦ ?_
  rw [angularVectorFourier1D_complex_eq', closure_minimal
    (by rintro _ ⟨q, rfl⟩; exact show _ = (0 : ℂ) from hxq q)
    (isClosed_eq hcont_η continuous_const) (Rat.denseRange_cast η)]

/-- Infinite-cylinder measurable weighted light-ray uniqueness under $L^1(\mathbb{R})$ domination
and all-frequency complex-attenuated spatial ray a.e.-injectivity. -/
theorem ae_eq_zero_of_weightedLightRayIntegral_ae_eq_zero_of_dom {X : Type*} [MeasurableSpace X]
    {μX : Measure X} [SigmaFinite μX] {Γ : Type*} [MeasurableSpace Γ] {μΓ : Measure Γ}
    [SigmaFinite μΓ] {τ : Γ → ℝ} {γ : Γ → ℝ → X} {W : Γ → ℝ → ℂ} {g : ℝ → ℝ}
    (hτ : ∀ r, 0 ≤ τ r) (hγ_meas : ∀ r, Measurable (γ r)) (hW_meas : ∀ r, Measurable (W r))
    (hW_bdd : ∀ r, ∃ C, ∀ s ∈ Set.Ioc 0 (τ r), ‖W r s‖ ≤ C) (hg_int : Integrable g volume)
    {S : ℝ × X → ℂ} (hS_meas : Measurable S) (hS_dom : ∀ t x, ‖S (t, x)‖ ≤ g t)
    (h_inj_η : ∀ (η : ℝ) (f : X → ℂ), Measurable f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      (∀ᵐ r ∂μΓ, ∫ s in (0 : ℝ)..(τ r),
        Complex.exp (Complex.I * η * s) * f (γ r s) * W r s = 0) → f =ᵐ[μX] 0)
    (hLW : ∀ᵐ p : ℝ × Γ ∂(volume.prod μΓ),
      weightedLightRayIntegral S (γ p.2) (W p.2) (τ p.2) p.1 = 0) : S =ᵐ[volume.prod μX] 0 := by
  refine ae_eq_zero_of_dom_of_angularFourier1D_rat_ae_eq_zero hg_int hS_meas hS_dom fun q ↦ ?_
  have h_ph : Continuous fun u : ℝ ↦ Complex.exp (-Complex.I * u * (q : ℝ)) := by fun_prop
  have hf_meas : Measurable fun y : X ↦ angularFourier1D (fun u ↦ S (u, y)) (q : ℝ) := by
    simpa only [angularFourier1D_apply] using
      (hS_meas.mul (h_ph.measurable.comp measurable_fst)).stronglyMeasurable.integral_prod_left
        |>.measurable
  exact h_inj_η (q : ℝ) _ hf_meas
    ⟨∫ u : ℝ, g u, norm_angularFourier1D_slice_le_integral hg_int hS_dom (q : ℝ)⟩
    (weighted_ray_angularFourier1D_slice_ae_eq_zero hτ hγ_meas hW_meas hW_bdd hg_int hS_meas
      hS_dom hLW (q : ℝ))

/-- Spatial continuity of time-Fourier slices under $L^1(\mathbb{R})$ domination on a
first-countable topological space $X$. -/
@[fun_prop]
theorem continuous_angularFourier1D_slice_of_dom {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {S : ℝ × X → ℂ} {g : ℝ → ℝ}
    (hS_meas : ∀ x : X, AEStronglyMeasurable (fun u : ℝ ↦ S (u, x)) volume)
    (hS_cont : ∀ u : ℝ, Continuous (fun x : X ↦ S (u, x)))
    (hg_int : Integrable g volume) (hS_dom : ∀ u x, ‖S (u, x)‖ ≤ g u) (η : ℝ) :
    Continuous (fun x : X ↦ angularFourier1D (fun u ↦ S (u, x)) η) := by
  rw [show (fun x : X ↦ angularFourier1D (fun u ↦ S (u, x)) η) =
    fun x : X ↦ ∫ u : ℝ, S (u, x) * Complex.exp (-Complex.I * u * η) from
    funext fun _ ↦ angularFourier1D_apply _ η]
  refine _root_.MeasureTheory.continuous_of_dominated
    (fun x ↦ (hS_meas x).mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun x ↦ .of_forall fun u ↦ ?_) hg_int (.of_forall fun u ↦ (hS_cont u).mul continuous_const)
  rw [norm_mul, norm_exp_neg_I_mul_real_mul, mul_one]
  exact hS_dom u x

/-- Infinite-cylinder continuous-slice weighted light-ray uniqueness (product-measure form). -/
theorem ae_eq_zero_of_weightedLightRayIntegral_ae_eq_zero_of_dom_continuous {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace X] {μX : Measure X}
    [SigmaFinite μX] {Γ : Type*} [MeasurableSpace Γ] {μΓ : Measure Γ} [SigmaFinite μΓ]
    {τ : Γ → ℝ} {γ : Γ → ℝ → X} {W : Γ → ℝ → ℂ} {g : ℝ → ℝ} (hτ : ∀ r, 0 ≤ τ r)
    (hγ_meas : ∀ r, Measurable (γ r)) (hW_meas : ∀ r, Measurable (W r))
    (hW_bdd : ∀ r, ∃ C, ∀ s ∈ Set.Ioc 0 (τ r), ‖W r s‖ ≤ C) (hg_int : Integrable g volume)
    {S : ℝ × X → ℂ} (hS_meas : Measurable S) (hS_cont : ∀ t : ℝ, Continuous (fun x : X ↦ S (t, x)))
    (hS_dom : ∀ t x, ‖S (t, x)‖ ≤ g t)
    (h_inj_cont : ∀ (η : ℝ) (f : X → ℂ), Continuous f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      (∀ᵐ r ∂μΓ, ∫ s in (0 : ℝ)..(τ r),
        Complex.exp (Complex.I * η * s) * f (γ r s) * W r s = 0) → f =ᵐ[μX] 0)
    (hLW : ∀ᵐ p : ℝ × Γ ∂(volume.prod μΓ),
      weightedLightRayIntegral S (γ p.2) (W p.2) (τ p.2) p.1 = 0) : S =ᵐ[volume.prod μX] 0 :=
  ae_eq_zero_of_dom_of_angularFourier1D_rat_ae_eq_zero hg_int hS_meas hS_dom fun q ↦
    h_inj_cont (q : ℝ) _
      (continuous_angularFourier1D_slice_of_dom (aestronglyMeasurable_slice hS_meas)
        hS_cont hg_int hS_dom (q : ℝ))
      ⟨∫ u : ℝ, g u, norm_angularFourier1D_slice_le_integral hg_int hS_dom (q : ℝ)⟩
      (weighted_ray_angularFourier1D_slice_ae_eq_zero hτ hγ_meas hW_meas hW_bdd hg_int hS_meas
        hS_dom hLW (q : ℝ))

/-- Infinite-cylinder continuous-slice weighted light-ray uniqueness (pointwise-$x$ form). -/
theorem ae_slice_eq_zero_of_weightedLightRayIntegral_ae_eq_zero_of_dom_continuous {X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace X] {Γ : Type*}
    [MeasurableSpace Γ] {μΓ : Measure Γ} [SigmaFinite μΓ] {τ : Γ → ℝ} {γ : Γ → ℝ → X}
    {W : Γ → ℝ → ℂ} {g : ℝ → ℝ} (hτ : ∀ r, 0 ≤ τ r) (hγ_meas : ∀ r, Measurable (γ r))
    (hW_meas : ∀ r, Measurable (W r)) (hW_bdd : ∀ r, ∃ C, ∀ s ∈ Set.Ioc 0 (τ r), ‖W r s‖ ≤ C)
    (hg_int : Integrable g volume) {S : ℝ × X → ℂ} (hS_meas : Measurable S)
    (hS_cont : ∀ t : ℝ, Continuous (fun x : X ↦ S (t, x))) (hS_dom : ∀ t x, ‖S (t, x)‖ ≤ g t)
    (h_inj_cont : ∀ (η : ℝ) (f : X → ℂ), Continuous f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
      (∀ᵐ r ∂μΓ, ∫ s in (0 : ℝ)..(τ r),
        Complex.exp (Complex.I * η * s) * f (γ r s) * W r s = 0) → ∀ x : X, f x = 0)
    (hLW : ∀ᵐ p : ℝ × Γ ∂(volume.prod μΓ),
      weightedLightRayIntegral S (γ p.2) (W p.2) (τ p.2) p.1 = 0) (x : X) :
    (fun t : ℝ ↦ S (t, x)) =ᵐ[volume] 0 := by
  have hx_int : Integrable (fun u ↦ S (u, x)) volume :=
    hg_int.mono' (aestronglyMeasurable_slice hS_meas x) (.of_forall fun u ↦ hS_dom u x)
  refine ae_eq_zero_of_integrable_of_angularVectorFourier1D_eq_zero hx_int fun η ↦ ?_
  rw [angularVectorFourier1D_complex_eq']
  exact h_inj_cont η _
    (continuous_angularFourier1D_slice_of_dom (aestronglyMeasurable_slice hS_meas)
      hS_cont hg_int hS_dom η)
    ⟨∫ u : ℝ, g u, norm_angularFourier1D_slice_le_integral hg_int hS_dom η⟩
    (weighted_ray_angularFourier1D_slice_ae_eq_zero hτ hγ_meas hW_meas hW_bdd hg_int hS_meas
      hS_dom hLW η) x

end InfiniteCylinderLightRay

section EuclideanRayFamilyWitness

open Filter
open scoped Topology

/-- Null-pullback transversality for the variable-horizon geodesic segment ray family
$\gamma_{(x_0, \ell)}(s) = x_0 + s e_0$ ($\ell \in (0, 1)$) on $\mathbb{R}^2$. -/
theorem euclideanSegmentRay_null_pullback
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_meas : MeasurableSet A) (hA_null : volume A = 0) :
    ∀ᵐ r : EuclideanSpace ℝ (Fin 2) × ℝ ∂(volume.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))),
      ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (max r.2 0)),
        r.1 + s • EuclideanSpace.single 0 1 ∉ A := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hs_ae : ∀ s : ℝ, ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x + s • e₀ ∉ A := fun s ↦ by
    rw [ae_iff, show {x : EuclideanSpace ℝ (Fin 2) | ¬x + s • e₀ ∉ A} =
      (fun x ↦ x + s • e₀) ⁻¹' A by ext; simp,
      (measurePreserving_add_right volume (s • e₀)).measure_preimage hA_meas.nullMeasurableSet]
    exact hA_null
  have hprod_meas : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin 2) | q.2 + q.1 • e₀ ∉ A} :=
    hA_meas.compl.preimage (measurable_snd.add (measurable_fst.smul_const e₀))
  have hx_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, ∀ᵐ s : ℝ ∂volume, x + s • e₀ ∉ A :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).quasiMeasurePreserving.ae
        ((Measure.ae_prod_iff_ae_ae hprod_meas).mpr (.of_forall hs_ae)))
  let μℓ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hμℓ : IsFiniteMeasure μℓ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume) (ν := μℓ)).ae hx_ae]
    with r hr
  exact ae_restrict_of_ae hr

/-- All-frequency complex-attenuated ray a.e.-injectivity for the variable-horizon geodesic segment
family on bounded measurable functions $f \colon \mathbb{R}^2 \to \mathbb{C}$. -/
theorem ae_eq_zero_of_euclideanSegmentRay_eq_zero (η : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf_meas : Measurable f) (hf_bdd : ∃ B, ∀ x, ‖f x‖ ≤ B)
    (hray : ∀ᵐ r : EuclideanSpace ℝ (Fin 2) × ℝ
        ∂(volume.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))), ∫ s in (0 : ℝ)..(max r.2 0),
        Complex.exp (Complex.I * η * s) * f (r.1 + s • EuclideanSpace.single 0 1) * (1 : ℂ) = 0) :
    f =ᵐ[volume] 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let μℓ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hμℓ : IsFiniteMeasure μℓ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  obtain ⟨B, hB⟩ := hf_bdd
  -- Step 1: Apply Lebesgue differentiation along a.e. basepoint line $s \mapsto x_0 + s e_0$.
  have hx_s : ∀ᵐ x₀ : EuclideanSpace ℝ (Fin 2) ∂volume, ∀ᵐ s : ℝ ∂μℓ, f (x₀ + s • e₀) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hray] with x₀ hx₀
    let h : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * η * s) * f (x₀ + s • e₀)
    have hh_meas : Measurable h := (Continuous.measurable (by fun_prop)).mul
      (hf_meas.comp (measurable_const.add (measurable_id.smul_const e₀)))
    have hh_bdd : ∀ s : ℝ, ‖h s‖ ≤ max B 0 := fun s ↦ by
      dsimp only [h]
      rw [norm_mul, norm_exp_I_mul_real_mul, one_mul]
      exact (hB _).trans (le_max_left B 0)
    have hh_loc : LocallyIntegrable h volume := fun s ↦
      ⟨Metric.closedBall s 1, Metric.closedBall_mem_nhds s zero_lt_one,
        (integrableOn_const (hs := (isCompact_closedBall s 1).measure_lt_top.ne)).mono'
          hh_meas.aestronglyMeasurable.restrict (.of_forall hh_bdd)⟩
    let G : ℝ → ℂ := fun ℓ ↦ ∫ s in (0 : ℝ)..ℓ, h s
    have hG_cont : Continuous G := intervalIntegral.continuous_primitive (fun a b ↦
      intervalIntegrable_iff.mpr
        ((hh_loc.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)) 0
    have hG_ae0 : ∀ᵐ ℓ : ℝ ∂μℓ, G ℓ = 0 := by
      filter_upwards [hx₀, ae_restrict_mem measurableSet_Ioo] with ℓ hℓ0 hℓ_mem
      simpa only [G, h, max_eq_left hℓ_mem.1.le, mul_one] using hℓ0
    have hG_eq : Set.EqOn G (fun _ ↦ (0 : ℂ)) (Set.Ioo (0 : ℝ) 1) :=
      Measure.eqOn_open_of_ae_eq hG_ae0 isOpen_Ioo hG_cont.continuousOn continuousOn_const
    filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hh_loc),
      ae_restrict_mem measurableSet_Ioo] with s hs_deriv hs_mem
    have hd0 : HasDerivAt G 0 s := (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hs_mem.1 hs_mem.2) fun ℓ hℓ ↦ hG_eq hℓ)
    exact (mul_eq_zero.mp ((hs_deriv 0).unique hd0)).resolve_left (Complex.exp_ne_zero _)
  -- Step 2: Swap Fubini order to pick a slice $s_0 \in (0, 1)$ and translate back to $f =ᵐ 0$.
  have hprod_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ | f (p.1 + p.2 • e₀) = 0} :=
    (measurableSet_singleton (0 : ℂ)).preimage
      (hf_meas.comp (measurable_fst.add (measurable_snd.smul_const e₀)))
  have hs_ae0 : ∀ᵐ s : ℝ ∂μℓ, ∀ᵐ x₀ : EuclideanSpace ℝ (Fin 2) ∂volume, f (x₀ + s • e₀) = 0 :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μℓ) (ν := volume)).quasiMeasurePreserving.ae
        ((Measure.ae_prod_iff_ae_ae hprod_meas).mpr hx_s))
  have hμℓ_ne : NeZero μℓ := ⟨fun h0 ↦ by
    have h_univ := congrArg (· Set.univ) h0
    simp [μℓ, Real.volume_Ioo] at h_univ⟩
  obtain ⟨s₀, hs₀⟩ := hs_ae0.exists
  have hpre : volume ((fun x₀ : EuclideanSpace ℝ (Fin 2) ↦ x₀ + s₀ • e₀) ⁻¹' {y | f y ≠ 0}) = 0 :=
    ae_iff.mp hs₀
  have hmeas_ne : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | f y ≠ 0} :=
    (measurableSet_singleton (0 : ℂ)).compl.preimage hf_meas
  rwa [(measurePreserving_add_right volume (s₀ • e₀)).measure_preimage hmeas_ne.nullMeasurableSet,
    ← ae_iff] at hpre

/-- Pointwise all-frequency complex-attenuated ray injectivity for the variable-horizon geodesic
segment family on bounded continuous functions $f \colon \mathbb{R}^2 \to \mathbb{C}$. -/
theorem eq_zero_of_continuous_of_euclideanSegmentRay_eq_zero (η : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf_cont : Continuous f) (hf_bdd : ∃ B, ∀ x, ‖f x‖ ≤ B)
    (hray : ∀ᵐ r : EuclideanSpace ℝ (Fin 2) × ℝ
        ∂(volume.prod (volume.restrict (Set.Ioo (0 : ℝ) 1))), ∫ s in (0 : ℝ)..(max r.2 0),
        Complex.exp (Complex.I * η * s) * f (r.1 + s • EuclideanSpace.single 0 1) * (1 : ℂ) = 0)
    (x : EuclideanSpace ℝ (Fin 2)) : f x = 0 :=
  congr_fun ((hf_cont.ae_eq_iff_eq volume continuous_const).mp
    (ae_eq_zero_of_euclideanSegmentRay_eq_zero η hf_cont.measurable hf_bdd hray)) x

/-- Strictly positive ray measure of the positive-horizon locus under
$\mathrm{vol} \otimes \mathrm{vol}|_{(0, 1)}$. -/
theorem euclideanSegmentRay_pos_horizon_measure :
    0 < (volume.prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) :
      Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) {r | 0 < max r.2 0} := by
  let X := EuclideanSpace ℝ (Fin 2)
  refine lt_of_lt_of_le ?_ (measure_mono (fun r hr ↦ lt_max_of_lt_left hr.2.1 :
    Metric.ball (0 : X) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ {r : X × ℝ | 0 < max r.2 0}))
  rw [Measure.prod_prod]
  refine ENNReal.mul_pos (Metric.measure_ball_pos volume (0 : X) zero_lt_one).ne' ?_
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo]
  norm_num

/-- Continuous tent-cone source $S(t, x) = \max(0, \min(t, 1 - t))\,\max(0, 1 - \|x\|)$. -/
noncomputable def euclideanTentConeSource (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((max 0 (min p.1 (1 - p.1)) * max 0 (1 - ‖p.2‖) : ℝ) : ℂ)

/-- Pointwise evaluation of `PaperLib.MeasureTheory.euclideanTentConeSource`. -/
theorem euclideanTentConeSource_apply (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    euclideanTentConeSource p = ((max 0 (min p.1 (1 - p.1)) * max 0 (1 - ‖p.2‖) : ℝ) : ℂ) := by
  rfl

/-- Joint continuity of `PaperLib.MeasureTheory.euclideanTentConeSource` on
$\mathbb{R} \times \mathbb{R}^2$. -/
@[fun_prop]
theorem continuous_euclideanTentConeSource : Continuous euclideanTentConeSource := by
  rw [show euclideanTentConeSource = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ((max 0 (min p.1 (1 - p.1)) * max 0 (1 - ‖p.2‖) : ℝ) : ℂ) from
    funext euclideanTentConeSource_apply]
  fun_prop

/-- Borel measurability of `PaperLib.MeasureTheory.euclideanTentConeSource`. -/
@[fun_prop]
theorem measurable_euclideanTentConeSource : Measurable euclideanTentConeSource :=
  continuous_euclideanTentConeSource.measurable

/-- Evaluation of `PaperLib.MeasureTheory.euclideanTentConeSource` at $(1/2, 0)$. -/
theorem euclideanTentConeSource_apply_half_zero :
    euclideanTentConeSource (1 / 2, 0) = 1 / 2 := by
  rw [euclideanTentConeSource_apply, norm_zero]
  norm_num

/-- `PaperLib.MeasureTheory.euclideanTentConeSource` vanishes outside $[0, 1] \times \mathbb{R}^2$.
-/
theorem euclideanTentConeSource_eq_zero_of_notMem_Icc {u : ℝ} (x : EuclideanSpace ℝ (Fin 2))
    (hu : u ∉ Set.Icc (0 : ℝ) 1) : euclideanTentConeSource (u, x) = 0 := by
  have hmin : min u (1 - u) ≤ 0 := by
    by_cases h0 : 0 ≤ u
    · exact min_le_of_right_le (by linarith [not_and.mp hu h0])
    · exact min_le_of_left_le (by linarith)
  simp [euclideanTentConeSource_apply, max_eq_left hmin]

/-- `PaperLib.MeasureTheory.euclideanTentConeSource` vanishes outside the open unit ball
$\{x \in \mathbb{R}^2 : \|x\| < 1\}$. -/
theorem euclideanTentConeSource_eq_zero_of_one_le_norm (u : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 1 ≤ ‖x‖) : euclideanTentConeSource (u, x) = 0 := by
  have hle : 1 - ‖x‖ ≤ 0 := sub_nonpos.mpr hx
  simp [euclideanTentConeSource_apply, max_eq_left hle]

/-- Domination $\|S(t, x)\| \le \mathbf{1}_{[0, 1]}(t)$ for
`PaperLib.MeasureTheory.euclideanTentConeSource`. -/
theorem norm_euclideanTentConeSource_le_indicator (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖euclideanTentConeSource (t, x)‖ ≤ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t := by
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem ht, euclideanTentConeSource_apply, Complex.norm_real]
    have h1 : max 0 (min t (1 - t)) ≤ 1 := max_le zero_le_one ((min_le_left _ _).trans ht.2)
    have h2 : max 0 (1 - ‖x‖) ≤ 1 := max_le zero_le_one (sub_le_self 1 (norm_nonneg x))
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _))]
    nlinarith [le_max_left (0 : ℝ) (min t (1 - t)), le_max_left (0 : ℝ) (1 - ‖x‖)]
  · rw [Set.indicator_of_notMem ht, euclideanTentConeSource_eq_zero_of_notMem_Icc x ht, norm_zero]

/-- Uniform bound $\|S(p)\| \le 1$ for `PaperLib.MeasureTheory.euclideanTentConeSource`. -/
theorem norm_euclideanTentConeSource_le_one (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ‖euclideanTentConeSource p‖ ≤ 1 := by
  refine (norm_euclideanTentConeSource_le_indicator p.1 p.2).trans ?_
  by_cases hp : p.1 ∈ Set.Icc (0 : ℝ) 1 <;> simp [hp]

/-- `PaperLib.MeasureTheory.euclideanTentConeSource` is not
$(\mathrm{vol} \otimes \mathrm{vol})$-a.e. zero. -/
theorem not_ae_eq_zero_euclideanTentConeSource :
    ¬ (euclideanTentConeSource =ᵐ[volume.prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))] 0) :=
  fun hae ↦ by
    have h0 : euclideanTentConeSource (1 / 2, 0) = 0 :=
      congr_fun ((continuous_euclideanTentConeSource.ae_eq_iff_eq _ continuous_const).mp hae)
        (1 / 2, 0)
    rw [euclideanTentConeSource_apply_half_zero] at h0
    norm_num at h0

/-- The weighted light-ray transform of `PaperLib.MeasureTheory.euclideanTentConeSource` is not
a.e. zero. -/
theorem not_ae_eq_zero_weightedLightRayIntegral_euclideanTentConeSource :
    ¬ (∀ᵐ p : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ)
        ∂(volume.prod (volume.prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))),
        weightedLightRayIntegral euclideanTentConeSource
          (fun s ↦ p.2.1 + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (fun _ ↦ (1 : ℂ))
          (max p.2.2 0) p.1 = 0) := fun hLW ↦ by
  let X := EuclideanSpace ℝ (Fin 2)
  let e₀ : X := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hμℓ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  exact not_ae_eq_zero_euclideanTentConeSource <|
    ae_eq_zero_of_weightedLightRayIntegral_ae_eq_zero
      (X := X) (μX := volume) (Γ := X × ℝ)
      (μΓ := volume.prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (τ := fun r ↦ max r.2 0) (γ := fun r s ↦ r.1 + s • e₀) (W := fun _ _ ↦ 1) (T := 1) (M := 1)
      (fun r ↦ le_max_right r.2 0) (fun _ ↦ measurable_const.add (measurable_id.smul_const e₀))
      (fun _ ↦ measurable_const) (fun _ ↦ ⟨1, fun _ _ ↦ by norm_num⟩)
      (fun hA hA0 ↦ euclideanSegmentRay_null_pullback hA hA0)
      (fun _ hf_meas hf_bdd hray ↦ ae_eq_zero_of_euclideanSegmentRay_eq_zero 0 hf_meas hf_bdd (by
        filter_upwards [hray] with r hr
        dsimp only [e₀] at hr
        rw [Set.mem_ofPred_eq] at hr
        simpa only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] using hr))
      measurable_euclideanTentConeSource norm_euclideanTentConeSource_le_one
      (fun _ x hu ↦ euclideanTentConeSource_eq_zero_of_notMem_Icc x hu) hLW

-- Jointly continuous non-vacuity witness on $\mathbb{R} \times \mathbb{R}^2$.
example :
    ∃ (S : ℝ × EuclideanSpace ℝ (Fin 2) → ℂ) (g : ℝ → ℝ), Continuous S ∧ Measurable S ∧
      (∀ t : ℝ, Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ S (t, x))) ∧ (∀ p, ‖S p‖ ≤ 1) ∧
      (∀ u x, u ∉ Set.Icc (0 : ℝ) 1 → S (u, x) = 0) ∧ Integrable g volume ∧
      (∀ t x, ‖S (t, x)‖ ≤ g t) ∧
      ¬ (S =ᵐ[volume.prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))] 0) ∧
      ¬ (∀ᵐ p : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ)
          ∂(volume.prod (volume.prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))),
          weightedLightRayIntegral S
            (fun s ↦ p.2.1 + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (fun _ ↦ (1 : ℂ))
            (max p.2.2 0) p.1 = 0) :=
  ⟨euclideanTentConeSource, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)),
    continuous_euclideanTentConeSource, measurable_euclideanTentConeSource,
    fun _ ↦ continuous_euclideanTentConeSource.comp (continuous_const.prodMk continuous_id),
    norm_euclideanTentConeSource_le_one, fun _ x hu ↦
      euclideanTentConeSource_eq_zero_of_notMem_Icc x hu,
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc,
    norm_euclideanTentConeSource_le_indicator, not_ae_eq_zero_euclideanTentConeSource,
    not_ae_eq_zero_weightedLightRayIntegral_euclideanTentConeSource⟩

end EuclideanRayFamilyWitness

end PaperLib.MeasureTheory
