/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Group.ModularCharacter

import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
import TauCeti.MeasureTheory.Function.Lp.RightTranslation

/-!
# Modular-Twisted Convolution and Global Boundary Young Inequality

This module defines modular-character-twisted convolution on locally compact topological groups,
establishes continuity and nonnegative `ℝ≥0∞`-integral formulas for compactly supported inputs,
records the modular scaling identity for right translations in $L^r$, proves the global
constant-$1$ modular-twisted Young inequality along the boundary exponents
$p_1 = 1$, $p_2 = 1$, and $p_1^{-1} + p_2^{-1} = 1$, and provides a translation-normalization
lemma for witness functions under standard Lean axioms.

## Main declarations

- `MeasureTheory.modularTwistedConv`, `MeasureTheory.modularTwistedConv_def`,
  `MeasureTheory.modularTwistedConv_apply`: modular-character-twisted convolution on a locally
  compact topological group.
- `MeasureTheory.continuous_modularTwistedConv_of_hasCompactSupport`: continuity for continuous
  compactly supported inputs.
- `MeasureTheory.enorm_modularTwistedConv_ofReal_nonneg`: extended-norm integral representation
  for continuous nonnegative real inputs with compactly supported left factor.
- `MeasureTheory.eLpNorm_comp_mul_right`: $L^r$ norm scaling under right translation by the
  modular character.
- `MeasureTheory.eLpNorm_modularTwistedConv_le_of_boundary`: global constant-$1$ boundary Young
  inequality when $p_1 = 1$, $p_2 = 1$, or $p_1^{-1} + p_2^{-1} = 1$.
- `MeasureTheory.exists_normalized_modularTwistedConv_of_lt`: normalized witness extraction
  under left/right translation and scaling.
-/

public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace MeasureTheory

/-- **Modular-character-twisted convolution** on a locally compact group $G$, defined for
$\phi_1, \phi_2 : G \to \mathbb{C}$ by
$(\phi_1 \star_{p_1} \phi_2)(g') = \int_G \phi_1(g)\,\phi_2(g^{-1} g')\,
\Delta(g^{-1} g')^{1 - p_1^{-1}}\,d\mu(g)$,
where $\Delta(y) = \delta(y)^{-1}$ for the modular character `Measure.modularCharacter`. -/
noncomputable def modularTwistedConv {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    (p₁ : ℝ≥0∞) (μ : Measure G) (φ₁ φ₂ : G → ℂ) (g' : G) : ℂ :=
  ∫ g, φ₁ g * φ₂ (g⁻¹ * g') *
    (((Measure.modularCharacter (g⁻¹ * g') : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal) : ℝ) : ℂ) ∂μ

/-- Definitional equality for `modularTwistedConv` as a function of $g' \in G$. -/
theorem modularTwistedConv_def {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    (p₁ : ℝ≥0∞) (μ : Measure G) (φ₁ φ₂ : G → ℂ) :
    modularTwistedConv p₁ μ φ₁ φ₂ = fun g' ↦
      ∫ g, φ₁ g * φ₂ (g⁻¹ * g') *
        (((Measure.modularCharacter (g⁻¹ * g') : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal) : ℝ) : ℂ) ∂μ := by
  unfold modularTwistedConv; rfl

/-- Pointwise evaluation formula for `modularTwistedConv`. -/
@[simp, grind =]
theorem modularTwistedConv_apply {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
    (p₁ : ℝ≥0∞) (μ : Measure G) (φ₁ φ₂ : G → ℂ) (g' : G) :
    modularTwistedConv p₁ μ φ₁ φ₂ g' =
      ∫ g, φ₁ g * φ₂ (g⁻¹ * g') *
        (((Measure.modularCharacter (g⁻¹ * g') : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal) : ℝ) : ℂ) ∂μ := by
  unfold modularTwistedConv; rfl

private lemma complex_enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma modularCharacter_coe_pos
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (y : G) : 0 < (Measure.modularCharacter y : ℝ) :=
  lt_of_le_of_ne (NNReal.coe_nonneg _)
    (left_ne_zero_of_mul_eq_one (TauCeti.modularCharacter_mul_inv y)).symm

private lemma lintegral_mul_inv_right_eq_modularCharacter
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (H : G → ℝ≥0∞) (g' : G) :
    ∫⁻ g, H g ∂μ = ∫⁻ y, Measure.modularCharacter y * H (g' * y⁻¹) ∂μ := by
  rw [← lintegral_mul_left_eq_self H g',
    ← TauCeti.lintegral_inv_eq_lintegral_modularCharacter_mul_of_regular
      (μ := μ) (fun y ↦ H (g' * y⁻¹))]
  simp

private lemma enorm_modularTwistedConv_le
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] (p₁ : ℝ≥0∞) (μ : Measure G) (φ₁ φ₂ : G → ℂ) (g' : G) :
    ‖modularTwistedConv p₁ μ φ₁ φ₂ g'‖ₑ ≤
      ∫⁻ g, ‖φ₁ g‖ₑ * ‖φ₂ (g⁻¹ * g')‖ₑ *
        ENNReal.ofReal ((Measure.modularCharacter (g⁻¹ * g') : ℝ)⁻¹ ^
          (1 - p₁⁻¹.toReal)) ∂μ := by
  rw [modularTwistedConv_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun g ↦ ?_)
  rw [eNorm_mul, eNorm_mul,
    complex_enorm_ofReal_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _)) _)]

/-- Continuity of `modularTwistedConv p₁ μ φ₁ φ₂` when both $\varphi_1$ and $\varphi_2$ are
continuous and compactly supported. -/
theorem continuous_modularTwistedConv_of_hasCompactSupport
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (p₁ : ℝ≥0∞) (μ : Measure G) [μ.IsHaarMeasure]
    {φ₁ φ₂ : G → ℂ} (hφ₁_c : Continuous φ₁) (hφ₁_s : HasCompactSupport φ₁)
    (hφ₂_c : Continuous φ₂) (hφ₂_s : HasCompactSupport φ₂) :
    Continuous (modularTwistedConv p₁ μ φ₁ φ₂) := by
  rw [modularTwistedConv_def]
  obtain ⟨M₂, hM₂⟩ := hφ₂_s.exists_bound_of_continuous hφ₂_c
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (φ₂ 1)).trans (hM₂ 1)
  have hw_c : Continuous (fun y : G ↦
      (Measure.modularCharacter y : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal)) := by
    refine Continuous.rpow_const ?_
      fun _ ↦ Or.inl (inv_pos.mpr (modularCharacter_coe_pos _)).ne'
    exact (NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).inv₀
      fun y ↦ (modularCharacter_coe_pos y).ne'
  obtain ⟨Mw, hMw⟩ := hφ₂_s.isCompact.exists_bound_of_continuousOn hw_c.continuousOn
  let Mw' := max Mw 0
  have hMw'_nn : 0 ≤ Mw' := le_max_right _ _
  refine continuous_of_dominated (bound := fun g ↦ ‖φ₁ g‖ * M₂ * Mw') ?_ ?_ ?_ ?_
  · intro g'
    exact ((hφ₁_c.mul (hφ₂_c.comp (continuous_inv.mul continuous_const))).mul
      (Complex.continuous_ofReal.comp
        (hw_c.comp (continuous_inv.mul continuous_const)))).aestronglyMeasurable
  · intro g'
    refine .of_forall fun g ↦ ?_
    by_cases hg : g⁻¹ * g' ∈ tsupport φ₂
    · rw [norm_mul, norm_mul, Complex.norm_real]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hM₂ _) (norm_nonneg _))
        ((hMw _ hg).trans (le_max_left _ _)) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) hM₂_nn)
    · simp [image_eq_zero_of_notMem_tsupport hg,
        mul_nonneg (mul_nonneg (norm_nonneg (φ₁ g)) hM₂_nn) hMw'_nn]
  · exact ((hφ₁_c.norm.integrable_of_hasCompactSupport hφ₁_s.norm).mul_const _).mul_const _
  · exact .of_forall fun g ↦ (continuous_const.mul
      (hφ₂_c.comp (continuous_const.mul continuous_id))).mul
        (Complex.continuous_ofReal.comp (hw_c.comp (continuous_const.mul continuous_id)))

/-- Extended-norm `lintegral` representation of `modularTwistedConv` for continuous nonnegative
real-valued inputs whose left factor has compact support. -/
theorem enorm_modularTwistedConv_ofReal_nonneg
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (p₁ : ℝ≥0∞) (μ : Measure G) [μ.IsHaarMeasure]
    {f₁ f₂ : G → ℝ} (hf₁_c : Continuous f₁) (hf₁_s : HasCompactSupport f₁)
    (hf₂_c : Continuous f₂) (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x) (g' : G) :
    ‖modularTwistedConv p₁ μ (fun x ↦ (f₁ x : ℂ)) (fun x ↦ (f₂ x : ℂ)) g'‖ₑ =
      ∫⁻ g, ENNReal.ofReal (f₁ g) * ENNReal.ofReal (f₂ (g⁻¹ * g')) *
        ENNReal.ofReal ((Measure.modularCharacter (g⁻¹ * g') : ℝ)⁻¹ ^
          (1 - p₁⁻¹.toReal)) ∂μ := by
  rw [modularTwistedConv_apply]
  let F : G → ℝ := fun g ↦ f₁ g * f₂ (g⁻¹ * g') *
    (Measure.modularCharacter (g⁻¹ * g') : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal)
  have hF_nn : ∀ g, 0 ≤ F g := fun g ↦ mul_nonneg (mul_nonneg (hf₁_nn g) (hf₂_nn _))
    (Real.rpow_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _)) _)
  have hF_c : Continuous F := by
    refine (hf₁_c.mul (hf₂_c.comp (continuous_inv.mul continuous_const))).mul ?_
    refine Continuous.rpow_const ?_
      fun _ ↦ Or.inl (inv_pos.mpr (modularCharacter_coe_pos _)).ne'
    exact (NNReal.continuous_coe.comp
      (TauCeti.continuous_modularCharacter.comp (continuous_inv.mul continuous_const))).inv₀
      fun _ ↦ (modularCharacter_coe_pos _).ne'
  have hF_s : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hf₁_s.isCompact fun g hg ↦
      subset_tsupport f₁ fun h0 ↦ hg (by simp [F, h0])
  have heq : (fun g : G ↦ (f₁ g : ℂ) * (f₂ (g⁻¹ * g') : ℂ) *
      (((Measure.modularCharacter (g⁻¹ * g') : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal) : ℝ) : ℂ)) =
      fun g ↦ (F g : ℂ) := by ext g; simp [F]
  rw [heq, integral_complex_ofReal,
    complex_enorm_ofReal_of_nonneg (integral_nonneg hF_nn),
    ofReal_integral_eq_lintegral_ofReal (hF_c.integrable_of_hasCompactSupport hF_s)
      (.of_forall hF_nn)]
  refine lintegral_congr fun g ↦ ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (hf₁_nn g) (hf₂_nn _)), ENNReal.ofReal_mul (hf₁_nn g)]

/-- Right translation of a function by $g_0 \in G$ scales its $L^r(\mu)$ seminorm by
`(Measure.modularCharacter g₀ : ℝ) ^ r⁻¹.toReal` for any regular left Haar measure $\mu$. -/
theorem eLpNorm_comp_mul_right
    {G : Type u} {E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [Measure.Regular μ]
    [NormedAddCommGroup E] {r : ℝ≥0∞} {f : G → E} (g₀ : G) :
    eLpNorm (fun x ↦ f (x * g₀)) r μ =
      ENNReal.ofReal ((Measure.modularCharacter g₀ : ℝ) ^ r⁻¹.toReal) * eLpNorm f r μ := by
  rw [eLpNorm_comp_mul_right_of_regular, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_rpow, ENNReal.toReal_inv]

/-- **Global constant-$1$ modular-twisted Young inequality at boundary exponents**: on any
second-countable locally compact Hausdorff Borel group $G$ with left Haar measure $\mu$, whenever
$p_1 = 1$, $p_2 = 1$, or $p_1^{-1} + p_2^{-1} = 1$, the modular-twisted convolution satisfies
$\|\varphi_1 \star_{p_1} \varphi_2\|_{L^p(\mu)} \le \|\varphi_1\|_{L^{p_1}(\mu)}
\|\varphi_2\|_{L^{p_2}(\mu)}$ globally on $G$. -/
theorem eLpNorm_modularTwistedConv_le_of_boundary
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hbdry : p₁ = 1 ∨ p₂ = 1 ∨ p₁⁻¹ + p₂⁻¹ = 1)
    {φ₁ φ₂ : G → ℂ} (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    eLpNorm (modularTwistedConv p₁ μ φ₁ φ₂) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ ≤
      eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
  have hmod_meas : Measurable (Measure.modularCharacter : G → ℝ≥0) :=
    TauCeti.continuous_modularCharacter.measurable
  have hconv_asm : ∀ q : ℝ≥0∞, AEStronglyMeasurable (modularTwistedConv q μ φ₁ φ₂) μ := fun q ↦ by
    rw [modularTwistedConv_def]
    have hmul_m : Measurable (fun p : G × G ↦ p.2⁻¹ * p.1) :=
      measurable_snd.inv.mul measurable_fst
    have hm : Measurable (fun p : G × G ↦ φ₁ p.2 * φ₂ (p.2⁻¹ * p.1) *
        (((Measure.modularCharacter (p.2⁻¹ * p.1) : ℝ)⁻¹ ^ (1 - q⁻¹.toReal) : ℝ) : ℂ)) :=
      ((hφ₁.comp measurable_snd).mul (hφ₂.comp hmul_m)).mul
        (Complex.continuous_ofReal.measurable.comp
          ((NNReal.continuous_coe.measurable.comp (hmod_meas.comp hmul_m)).inv.pow_const _))
    exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hcase_p1_one : ∀ q : ℝ≥0∞, 1 ≤ q →
      eLpNorm (modularTwistedConv 1 μ φ₁ φ₂) q μ ≤ eLpNorm φ₁ 1 μ * eLpNorm φ₂ q μ := by
    intro q hq
    rw [eLpNorm_one_eq_lintegral_eNorm hφ₁.aestronglyMeasurable]
    have hpt1 : ∀ g', ‖modularTwistedConv 1 μ φ₁ φ₂ g'‖ₑ ≤
        ∫⁻ g, ‖φ₁ g‖ₑ * ‖φ₂ (g⁻¹ * g')‖ₑ ∂μ :=
      fun g' ↦ (enorm_modularTwistedConv_le 1 μ φ₁ φ₂ g').trans_eq (by simp)
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [eLpNorm_exponent_top (hconv_asm 1), eLpNorm_exponent_top hφ₂.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun g' ↦ (hpt1 g').trans ?_)
      have hae : ∀ᵐ g ∂μ, ‖φ₂ (g⁻¹ * g')‖ₑ ≤ eLpNormEssSup φ₂ μ :=
        (Measure.quasiMeasurePreserving_inv_mul_of_regular (μ := μ) g').ae ae_le_eLpNormEssSup
      exact (lintegral_mono_ae (hae.mono fun _ h ↦ by gcongr)).trans_eq
        (lintegral_mul_const _ hφ₁.eNorm)
    · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
      set r := q.toReal
      have hr : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hq_top hq
      have hr0 : 0 < r := zero_lt_one.trans_le hr
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (hconv_asm 1),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hφ₂.aestronglyMeasurable]
      have hprod_m : Measurable (fun p : G × G ↦ ‖φ₁ p.1‖ₑ * ‖φ₂ (p.1⁻¹ * p.2)‖ₑ) :=
        (hφ₁.eNorm.comp measurable_fst).mul
          (hφ₂.eNorm.comp (measurable_fst.inv.mul measurable_snd))
      calc (∫⁻ g', ‖modularTwistedConv 1 μ φ₁ φ₂ g'‖ₑ ^ r ∂μ) ^ (1 / r)
          ≤ (∫⁻ g', (∫⁻ g, ‖φ₁ g‖ₑ * ‖φ₂ (g⁻¹ * g')‖ₑ ∂μ) ^ r ∂μ) ^ (1 / r) := by
            gcongr with g'; exact hpt1 g'
        _ ≤ ∫⁻ g, (∫⁻ g', (‖φ₁ g‖ₑ * ‖φ₂ (g⁻¹ * g')‖ₑ) ^ r ∂μ) ^ (1 / r) ∂μ :=
            lintegral_rpow_lintegral_le hr hprod_m
        _ = (∫⁻ g, ‖φ₁ g‖ₑ ∂μ) * (∫⁻ g', ‖φ₂ g'‖ₑ ^ r ∂μ) ^ (1 / r) := by
            have hcongr : ∀ g, (∫⁻ g', (‖φ₁ g‖ₑ * ‖φ₂ (g⁻¹ * g')‖ₑ) ^ r ∂μ) ^ (1 / r) =
                ‖φ₁ g‖ₑ * (∫⁻ g', ‖φ₂ g'‖ₑ ^ r ∂μ) ^ (1 / r) := fun g ↦ by
              simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
              have hm_in : Measurable (fun g' : G ↦ ‖φ₂ (g⁻¹ * g')‖ₑ ^ r) :=
                (hφ₂.comp (measurable_const.mul measurable_id)).eNorm.pow_const r
              rw [lintegral_const_mul _ hm_in,
                lintegral_mul_left_eq_self (fun g' ↦ ‖φ₂ g'‖ₑ ^ r) g⁻¹,
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
            simp_rw [hcongr]
            exact lintegral_mul_const _ hφ₁.eNorm
  have hcase_conj : p₁⁻¹ + p₂⁻¹ = 1 →
      eLpNorm (modularTwistedConv p₁ μ φ₁ φ₂) ∞ μ ≤ eLpNorm φ₁ p₁ μ * eLpNorm φ₂ p₂ μ := by
    intro hp₁₂_eq
    rcases eq_or_lt_of_le hp₁ with rfl | hp₁_gt
    · have hp₂_top : p₂ = ∞ := ENNReal.inv_eq_zero.mp (by simpa using hp₁₂_eq)
      subst hp₂_top; exact hcase_p1_one ∞ le_top
    rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
    · have hp₂_one : p₂ = 1 := ENNReal.inv_eq_one.mp (by simpa using hp₁₂_eq)
      subst hp₂_one
      rw [eLpNorm_exponent_top (hconv_asm ∞), eLpNorm_exponent_top hφ₁.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm hφ₂.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun g' ↦ ?_)
      refine (enorm_modularTwistedConv_le ∞ μ φ₁ φ₂ g').trans ?_
      rw [lintegral_mul_inv_right_eq_modularCharacter μ _ g']
      have hsimp : ∀ y : G, (Measure.modularCharacter y : ℝ≥0∞) *
          (‖φ₁ (g' * y⁻¹)‖ₑ * ‖φ₂ ((g' * y⁻¹)⁻¹ * g')‖ₑ *
            ENNReal.ofReal ((Measure.modularCharacter ((g' * y⁻¹)⁻¹ * g') : ℝ)⁻¹ ^
              (1 - (∞ : ℝ≥0∞)⁻¹.toReal))) = ‖φ₁ (g' * y⁻¹)‖ₑ * ‖φ₂ y‖ₑ := fun y ↦ by
        have hgrp : (g' * y⁻¹)⁻¹ * g' = y := by group
        have hcpos := modularCharacter_coe_pos y
        rw [hgrp, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, Real.rpow_one,
          ← ENNReal.ofReal_coe_nnreal]
        have hcan : ENNReal.ofReal (Measure.modularCharacter y : ℝ) *
            ENNReal.ofReal (Measure.modularCharacter y : ℝ)⁻¹ = 1 := by
          rw [← ENNReal.ofReal_mul hcpos.le, mul_inv_cancel₀ hcpos.ne', ENNReal.ofReal_one]
        calc ENNReal.ofReal (Measure.modularCharacter y : ℝ) *
              (‖φ₁ (g' * y⁻¹)‖ₑ * ‖φ₂ y‖ₑ *
                ENNReal.ofReal (Measure.modularCharacter y : ℝ)⁻¹)
            = (‖φ₁ (g' * y⁻¹)‖ₑ * ‖φ₂ y‖ₑ) *
                (ENNReal.ofReal (Measure.modularCharacter y : ℝ) *
                  ENNReal.ofReal (Measure.modularCharacter y : ℝ)⁻¹) := by ring
          _ = ‖φ₁ (g' * y⁻¹)‖ₑ * ‖φ₂ y‖ₑ := by rw [hcan, mul_one]
      simp_rw [hsimp]
      have hqmp : QuasiMeasurePreserving (fun y : G ↦ g' * y⁻¹) μ μ :=
        (measurePreserving_mul_left μ g').quasiMeasurePreserving.comp
          (Measure.quasiMeasurePreserving_inv_of_regular (μ := μ))
      have hae : ∀ᵐ y ∂μ, ‖φ₁ (g' * y⁻¹)‖ₑ ≤ eLpNormEssSup φ₁ μ := hqmp.ae ae_le_eLpNormEssSup
      exact (lintegral_mono_ae (hae.mono fun _ h ↦ by gcongr)).trans_eq
        (lintegral_const_mul _ hφ₂.eNorm)
    · have hp₂_gt : 1 < p₂ := by
        have hp₂_inv_ne : p₂⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp₂).ne'
        have hp₂_inv_lt : p₂⁻¹ < 1 := by
          rw [← hp₁₂_eq, add_comm]
          exact ENNReal.lt_add_right hp₂_inv_ne (ENNReal.inv_pos.mpr hp₁_top).ne'
        rwa [← ENNReal.inv_lt_one]
      have hp₂_top : p₂ ≠ ∞ := by
        rintro rfl; simp only [ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hp₁₂_eq
        exact hp₁_gt.ne' hp₁₂_eq
      set q₁ := p₁.toReal; set q₂ := p₂.toReal
      have hq₁ : 1 < q₁ := by
        simpa [q₁] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁_top).mpr hp₁_gt
      have hq₂ : 1 < q₂ := by
        simpa [q₂] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₂_top).mpr hp₂_gt
      have hconj : q₁.HolderConjugate q₂ := by
        refine Real.holderConjugate_iff.mpr ⟨hq₁, ?_⟩
        have htr := congrArg ENNReal.toReal hp₁₂_eq
        rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp₁_gt).ne')
          (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp₂_gt).ne'),
          ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv] at htr
      rw [eLpNorm_exponent_top (hconv_asm p₁),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp₁_gt).ne' hp₁_top
          hφ₁.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp₂_gt).ne' hp₂_top
          hφ₂.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun g' ↦ ?_)
      have hexp_eq : 1 - p₁⁻¹.toReal = 1 / q₂ := by
        rw [ENNReal.toReal_inv, one_div]; dsimp [q₁, q₂] at hconj ⊢
        linarith [hconj.inv_add_inv_eq_one]
      have hgm : Measurable (fun g : G ↦ ‖φ₂ (g⁻¹ * g')‖ₑ *
          ENNReal.ofReal ((Measure.modularCharacter (g⁻¹ * g') : ℝ)⁻¹ ^ (1 / q₂))) :=
        (hφ₂.comp (measurable_inv.mul measurable_const)).eNorm.mul
          (ENNReal.measurable_ofReal.comp
            (((NNReal.continuous_coe.measurable.comp
              (hmod_meas.comp (measurable_inv.mul measurable_const))).inv).pow_const _))
      have hhold :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hφ₁.eNorm.aemeasurable hgm.aemeasurable
      refine (enorm_modularTwistedConv_le p₁ μ φ₁ φ₂ g').trans ?_
      simp_rw [hexp_eq, mul_assoc]
      refine hhold.trans_eq ?_
      congr 1; congr 1
      rw [lintegral_mul_inv_right_eq_modularCharacter μ _ g']
      refine lintegral_congr fun y ↦ ?_
      have hgrp : (g' * y⁻¹)⁻¹ * g' = y := by group
      have hcpos := modularCharacter_coe_pos y
      rw [hgrp, ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans hq₂).le,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hcpos.le) _)
          (zero_lt_one.trans hq₂).le,
        ← Real.rpow_mul (inv_nonneg.mpr hcpos.le),
        one_div_mul_cancel (zero_lt_one.trans hq₂).ne', Real.rpow_one,
        ← ENNReal.ofReal_coe_nnreal]
      have hcan : ENNReal.ofReal (Measure.modularCharacter y : ℝ) *
          ENNReal.ofReal (Measure.modularCharacter y : ℝ)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul hcpos.le, mul_inv_cancel₀ hcpos.ne', ENNReal.ofReal_one]
      calc ENNReal.ofReal (Measure.modularCharacter y : ℝ) *
            (‖φ₂ y‖ₑ ^ q₂ * ENNReal.ofReal (Measure.modularCharacter y : ℝ)⁻¹)
          = ‖φ₂ y‖ₑ ^ q₂ * (ENNReal.ofReal (Measure.modularCharacter y : ℝ) *
              ENNReal.ofReal (Measure.modularCharacter y : ℝ)⁻¹) := by ring
        _ = ‖φ₂ y‖ₑ ^ q₂ := by rw [hcan, mul_one]
  rcases hbdry with rfl | rfl | hp₁₂_eq
  · rw [inv_one, add_comm, ENNReal.add_sub_cancel_right ENNReal.one_ne_top, inv_inv]
    exact hcase_p1_one p₂ hp₂
  · rw [inv_one, ENNReal.add_sub_cancel_right ENNReal.one_ne_top, inv_inv]
    rcases eq_or_lt_of_le hp₁ with rfl | hp₁_gt
    · exact hcase_p1_one 1 le_rfl
    rcases eq_or_ne p₁ ∞ with rfl | hp₁_top
    · simpa using hcase_conj (by simp : (∞ : ℝ≥0∞)⁻¹ + (1 : ℝ≥0∞)⁻¹ = 1)
    set q₁ := p₁.toReal
    have hq₁ : 1 < q₁ := by
      simpa [q₁] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp₁_top).mpr hp₁_gt
    have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp₁_gt).ne' hp₁_top
        (hconv_asm p₁),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp₁_gt).ne' hp₁_top
        hφ₁.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hφ₂.aestronglyMeasurable]
    have hpt2 : ∀ g', ‖modularTwistedConv p₁ μ φ₁ φ₂ g'‖ₑ ≤
        ∫⁻ y, ‖φ₁ (g' * y⁻¹)‖ₑ * ‖φ₂ y‖ₑ *
          ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁)) ∂μ := fun g' ↦ by
      refine (enorm_modularTwistedConv_le p₁ μ φ₁ φ₂ g').trans_eq ?_
      rw [lintegral_mul_inv_right_eq_modularCharacter μ _ g']
      refine lintegral_congr fun y ↦ ?_
      have hgrp : (g' * y⁻¹)⁻¹ * g' = y := by group
      have hcpos := modularCharacter_coe_pos y
      rw [hgrp, ← ENNReal.ofReal_coe_nnreal]
      have hpow : ENNReal.ofReal (Measure.modularCharacter y : ℝ) *
          ENNReal.ofReal ((Measure.modularCharacter y : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal)) =
          ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁)) := by
        rw [← ENNReal.ofReal_mul hcpos.le, Real.inv_rpow hcpos.le, ← Real.rpow_neg hcpos.le,
          mul_comm, ← Real.rpow_add_one hcpos.ne', ENNReal.toReal_inv]
        congr 2; dsimp [q₁]; ring
      calc ENNReal.ofReal (Measure.modularCharacter y : ℝ) *
            (‖φ₁ (g' * y⁻¹)‖ₑ * ‖φ₂ y‖ₑ *
              ENNReal.ofReal ((Measure.modularCharacter y : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal)))
          = ‖φ₁ (g' * y⁻¹)‖ₑ * ‖φ₂ y‖ₑ *
              (ENNReal.ofReal (Measure.modularCharacter y : ℝ) *
                ENNReal.ofReal ((Measure.modularCharacter y : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal))) := by
              ring
        _ = ‖φ₁ (g' * y⁻¹)‖ₑ * ‖φ₂ y‖ₑ *
              ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁)) := by rw [hpow]
    have hprod_m : Measurable (fun p : G × G ↦ ‖φ₁ (p.2 * p.1⁻¹)‖ₑ *
        (‖φ₂ p.1‖ₑ * ENNReal.ofReal ((Measure.modularCharacter p.1 : ℝ) ^ (1 / q₁)))) :=
      (hφ₁.comp (measurable_snd.mul measurable_fst.inv)).eNorm.mul
        ((hφ₂.comp measurable_fst).eNorm.mul
          (ENNReal.measurable_ofReal.comp
            ((NNReal.continuous_coe.measurable.comp
              (hmod_meas.comp measurable_fst)).pow_const _)))
    calc (∫⁻ g', ‖modularTwistedConv p₁ μ φ₁ φ₂ g'‖ₑ ^ q₁ ∂μ) ^ (1 / q₁)
        ≤ (∫⁻ g', (∫⁻ y, ‖φ₁ (g' * y⁻¹)‖ₑ * (‖φ₂ y‖ₑ *
            ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁))) ∂μ) ^ q₁ ∂μ) ^
            (1 / q₁) := by
          gcongr with g'; simpa only [mul_assoc] using hpt2 g'
      _ ≤ ∫⁻ y, (∫⁻ g', (‖φ₁ (g' * y⁻¹)‖ₑ *
            (‖φ₂ y‖ₑ * ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁)))) ^ q₁
            ∂μ) ^ (1 / q₁) ∂μ :=
          lintegral_rpow_lintegral_le hq₁.le hprod_m
      _ = (∫⁻ g', ‖φ₁ g'‖ₑ ^ q₁ ∂μ) ^ (1 / q₁) * ∫⁻ y, ‖φ₂ y‖ₑ ∂μ := by
          have hcongr : ∀ y, (∫⁻ g', (‖φ₁ (g' * y⁻¹)‖ₑ *
              (‖φ₂ y‖ₑ * ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁)))) ^ q₁
              ∂μ) ^ (1 / q₁) = (∫⁻ g', ‖φ₁ g'‖ₑ ^ q₁ ∂μ) ^ (1 / q₁) * ‖φ₂ y‖ₑ := fun y ↦ by
            have hcpos := modularCharacter_coe_pos y
            have hinv_c : (Measure.modularCharacter y⁻¹ : ℝ≥0∞) =
                ENNReal.ofReal ((Measure.modularCharacter y : ℝ)⁻¹) := by
              rw [← ENNReal.ofReal_coe_nnreal,
                eq_inv_of_mul_eq_one_right (TauCeti.modularCharacter_mul_inv y)]
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq₁0.le]
            have hm_in : Measurable (fun g' : G ↦ ‖φ₁ (g' * y⁻¹)‖ₑ ^ q₁) :=
              (hφ₁.comp (measurable_id.mul measurable_const)).eNorm.pow_const q₁
            rw [lintegral_mul_const _ hm_in,
              TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular
                (μ := μ) (fun g' ↦ ‖φ₁ g'‖ₑ ^ q₁) y⁻¹, hinv_c,
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hq₁0.ne']
            simp_rw [ENNReal.rpow_one]
            rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hcpos.le) (by positivity),
              Real.inv_rpow hcpos.le]
            have hcan : ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁))⁻¹ *
                ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁)) = 1 := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hcpos.le _)),
                inv_mul_cancel₀ (Real.rpow_pos_of_pos hcpos _).ne', ENNReal.ofReal_one]
            calc (ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁))⁻¹ *
                  (∫⁻ x, ‖φ₁ x‖ₑ ^ q₁ ∂μ) ^ (1 / q₁)) *
                  (‖φ₂ y‖ₑ * ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁)))
                = ((∫⁻ x, ‖φ₁ x‖ₑ ^ q₁ ∂μ) ^ (1 / q₁) * ‖φ₂ y‖ₑ) *
                    (ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁))⁻¹ *
                      ENNReal.ofReal ((Measure.modularCharacter y : ℝ) ^ (1 / q₁))) := by
                    ring
              _ = (∫⁻ x, ‖φ₁ x‖ₑ ^ q₁ ∂μ) ^ (1 / q₁) * ‖φ₂ y‖ₑ := by rw [hcan, mul_one]
          simp_rw [hcongr]
          exact lintegral_const_mul'' _ hφ₂.eNorm.aemeasurable
  · rw [hp₁₂_eq, tsub_self, ENNReal.inv_zero]
    exact hcase_conj hp₁₂_eq

/-- Translating and normalizing a pair of continuous compactly supported functions violating a
constant-$Y_0$ modular-twisted Young bound near $1 \in G$ produces $L^{p_1}$- and
$L^{p_2}$-unit-normalized continuous witnesses supported inside $V$. -/
theorem exists_normalized_modularTwistedConv_of_lt
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [Measure.Regular μ] {V : Set G} (g₀ : G)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hp₁₂ : 1 ≤ p₁⁻¹ + p₂⁻¹) {Y₀ : ℝ}
    {ψ₁ ψ₂ : G → ℂ} (hψ₁_c : Continuous ψ₁) (hψ₁_s : HasCompactSupport ψ₁)
    (hψ₂_c : Continuous ψ₂) (hψ₂_s : HasCompactSupport ψ₂)
    (hψ₁_sub : tsupport ψ₁ ⊆ (g₀ * ·) ⁻¹' V)
    (hψ₂_sub : tsupport ψ₂ ⊆ (· * g₀) ⁻¹' V)
    (hψ₁_pos : 0 < eLpNorm ψ₁ p₁ μ) (hψ₂_pos : 0 < eLpNorm ψ₂ p₂ μ)
    (hlt : ENNReal.ofReal Y₀ * eLpNorm ψ₁ p₁ μ * eLpNorm ψ₂ p₂ μ <
      eLpNorm (modularTwistedConv p₁ μ ψ₁ ψ₂) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ) :
    ∃ φ₁ φ₂ : G → ℂ, Continuous φ₁ ∧ HasCompactSupport φ₁ ∧
      Continuous φ₂ ∧ HasCompactSupport φ₂ ∧
      tsupport φ₁ ⊆ V ∧ tsupport φ₂ ⊆ V ∧
      eLpNorm φ₁ p₁ μ = 1 ∧ eLpNorm φ₂ p₂ μ = 1 ∧
      ENNReal.ofReal Y₀ < eLpNorm (modularTwistedConv p₁ μ φ₁ φ₂) (p₁⁻¹ + p₂⁻¹ - 1)⁻¹ μ := by
  set p := (p₁⁻¹ + p₂⁻¹ - 1)⁻¹
  have hp_ge : 1 ≤ p := ENNReal.one_le_inv.mpr (tsub_le_iff_right.mpr
    (by simpa [one_add_one_eq_two] using
      add_le_add (ENNReal.inv_le_one.mpr hp₁) (ENNReal.inv_le_one.mpr hp₂)))
  let ξ₁ : G → ℂ := fun x ↦ ψ₁ (g₀⁻¹ * x)
  let ξ₂ : G → ℂ := fun x ↦ ψ₂ (x * g₀⁻¹)
  have hξ₁_c : Continuous ξ₁ := hψ₁_c.comp (continuous_const.mul continuous_id)
  have hξ₂_c : Continuous ξ₂ := hψ₂_c.comp (continuous_id.mul continuous_const)
  have hξ₁_ts : tsupport ξ₁ = (Homeomorph.mulLeft g₀⁻¹) ⁻¹' tsupport ψ₁ :=
    tsupport_comp_eq_preimage ψ₁ (Homeomorph.mulLeft g₀⁻¹)
  have hξ₂_ts : tsupport ξ₂ = (Homeomorph.mulRight g₀⁻¹) ⁻¹' tsupport ψ₂ :=
    tsupport_comp_eq_preimage ψ₂ (Homeomorph.mulRight g₀⁻¹)
  have hξ₁_s : HasCompactSupport ξ₁ := by
    rw [HasCompactSupport, hξ₁_ts]
    exact (Homeomorph.mulLeft g₀⁻¹).isCompact_preimage.mpr hψ₁_s.isCompact
  have hξ₂_s : HasCompactSupport ξ₂ := by
    rw [HasCompactSupport, hξ₂_ts]
    exact (Homeomorph.mulRight g₀⁻¹).isCompact_preimage.mpr hψ₂_s.isCompact
  have hξ₁_V : tsupport ξ₁ ⊆ V := fun x hx ↦ by
    rw [hξ₁_ts] at hx; simpa using hψ₁_sub hx
  have hξ₂_V : tsupport ξ₂ ⊆ V := fun x hx ↦ by
    rw [hξ₂_ts] at hx; simpa using hψ₂_sub hx
  have hnξ₁ : eLpNorm ξ₁ p₁ μ = eLpNorm ψ₁ p₁ μ :=
    eLpNorm_comp_measurePreserving hψ₁_c.aestronglyMeasurable
      (measurePreserving_mul_left μ g₀⁻¹)
  have hnξ₂ : eLpNorm ξ₂ p₂ μ =
      ENNReal.ofReal ((Measure.modularCharacter g₀⁻¹ : ℝ) ^ p₂⁻¹.toReal) * eLpNorm ψ₂ p₂ μ :=
    eLpNorm_comp_mul_right μ g₀⁻¹
  have hconv_eq : modularTwistedConv p₁ μ ξ₁ ξ₂ = fun z ↦
      (((Measure.modularCharacter g₀ : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal) : ℝ) : ℂ) *
        modularTwistedConv p₁ μ ψ₁ ψ₂ ((g₀⁻¹ * z) * g₀⁻¹) := by
    ext z; rw [modularTwistedConv_apply, modularTwistedConv_apply]
    rw [← integral_mul_left_eq_self (μ := μ) _ g₀, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ξ₁, ξ₂]
    have h1 : g₀⁻¹ * (g₀ * x) = x := by group
    have h2 : ((g₀ * x)⁻¹ * z) * g₀⁻¹ = x⁻¹ * ((g₀⁻¹ * z) * g₀⁻¹) := by group
    have h3 : (g₀ * x)⁻¹ * z = (x⁻¹ * ((g₀⁻¹ * z) * g₀⁻¹)) * g₀ := by group
    rw [h1, h2, h3, map_mul, NNReal.coe_mul, mul_inv,
      Real.mul_rpow (inv_nonneg.mpr (NNReal.coe_nonneg _))
        (inv_nonneg.mpr (NNReal.coe_nonneg _)),
      Complex.ofReal_mul]
    ring
  have hconv_c : Continuous (modularTwistedConv p₁ μ ψ₁ ψ₂) :=
    continuous_modularTwistedConv_of_hasCompactSupport p₁ μ hψ₁_c hψ₁_s hψ₂_c hψ₂_s
  have hn_conv : eLpNorm (modularTwistedConv p₁ μ ξ₁ ξ₂) p μ =
      ENNReal.ofReal ((Measure.modularCharacter g₀⁻¹ : ℝ) ^ p₂⁻¹.toReal) *
        eLpNorm (modularTwistedConv p₁ μ ψ₁ ψ₂) p μ := by
    have hc_g0 := modularCharacter_coe_pos g₀
    have hc_inv : (Measure.modularCharacter g₀⁻¹ : ℝ) = (Measure.modularCharacter g₀ : ℝ)⁻¹ :=
      eq_inv_of_mul_eq_one_right (TauCeti.modularCharacter_mul_inv g₀)
    have hsmul : modularTwistedConv p₁ μ ξ₁ ξ₂ =
        ((Measure.modularCharacter g₀ : ℝ)⁻¹ ^ (1 - p₁⁻¹.toReal)) •
          fun z ↦ modularTwistedConv p₁ μ ψ₁ ψ₂ ((g₀⁻¹ * z) * g₀⁻¹) := by
      ext z; rw [hconv_eq]; simp
    have hl : eLpNorm (fun z ↦ modularTwistedConv p₁ μ ψ₁ ψ₂ ((g₀⁻¹ * z) * g₀⁻¹)) p μ =
        eLpNorm (fun z ↦ modularTwistedConv p₁ μ ψ₁ ψ₂ (z * g₀⁻¹)) p μ :=
      eLpNorm_comp_measurePreserving
        (hconv_c.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
        (measurePreserving_mul_left μ g₀⁻¹)
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity), hl,
      eLpNorm_comp_mul_right μ g₀⁻¹, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), hc_inv, ← Real.rpow_add (inv_pos.mpr hc_g0)]
    congr 3
    rcases eq_or_ne p₁ ∞ with rfl | _
    · have hp₂_one : p₂ = 1 := le_antisymm (by simpa using hp₁₂) hp₂
      subst hp₂_one; simp [p]
    rcases eq_or_ne p₂ ∞ with rfl | _
    · have hp₁_one : p₁ = 1 := le_antisymm (by simpa using hp₁₂) hp₁
      subst hp₁_one; simp [p]
    have h1t : p₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp₁).ne'
    have h2t : p₂⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp₂).ne'
    dsimp [p]
    rw [inv_inv, ENNReal.toReal_sub_of_le hp₁₂ (ENNReal.add_ne_top.mpr ⟨h1t, h2t⟩),
      ENNReal.toReal_add h1t h2t, ENNReal.toReal_one]
    ring
  have hc_pos : 0 < ENNReal.ofReal ((Measure.modularCharacter g₀⁻¹ : ℝ) ^ p₂⁻¹.toReal) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (modularCharacter_coe_pos g₀⁻¹) _)
  have hξ₁_fin : eLpNorm ξ₁ p₁ μ < ∞ := (hξ₁_c.memLp_of_hasCompactSupport hξ₁_s).eLpNorm_lt_top
  have hξ₂_fin : eLpNorm ξ₂ p₂ μ < ∞ := (hξ₂_c.memLp_of_hasCompactSupport hξ₂_s).eLpNorm_lt_top
  have hξ₁_pos : 0 < eLpNorm ξ₁ p₁ μ := hnξ₁ ▸ hψ₁_pos
  have hξ₂_pos : 0 < eLpNorm ξ₂ p₂ μ := hnξ₂ ▸ ENNReal.mul_pos hc_pos.ne' hψ₂_pos.ne'
  have hlt_ξ : ENNReal.ofReal Y₀ * eLpNorm ξ₁ p₁ μ * eLpNorm ξ₂ p₂ μ <
      eLpNorm (modularTwistedConv p₁ μ ξ₁ ξ₂) p μ := by
    rw [hnξ₁, hnξ₂, hn_conv,
      show ENNReal.ofReal Y₀ * eLpNorm ψ₁ p₁ μ *
        (ENNReal.ofReal ((Measure.modularCharacter g₀⁻¹ : ℝ) ^ p₂⁻¹.toReal) * eLpNorm ψ₂ p₂ μ) =
        ENNReal.ofReal ((Measure.modularCharacter g₀⁻¹ : ℝ) ^ p₂⁻¹.toReal) *
          (ENNReal.ofReal Y₀ * eLpNorm ψ₁ p₁ μ * eLpNorm ψ₂ p₂ μ) by ring]
    exact ENNReal.mul_lt_mul_right hc_pos.ne' ENNReal.ofReal_ne_top hlt
  set c₁ := (eLpNorm ξ₁ p₁ μ).toReal⁻¹; set c₂ := (eLpNorm ξ₂ p₂ μ).toReal⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (ENNReal.toReal_pos hξ₁_pos.ne' hξ₁_fin.ne)
  have hc₂_pos : 0 < c₂ := inv_pos.mpr (ENNReal.toReal_pos hξ₂_pos.ne' hξ₂_fin.ne)
  refine ⟨c₁ • ξ₁, c₂ • ξ₂, hξ₁_c.const_smul c₁, hξ₁_s.smul_left,
    hξ₂_c.const_smul c₂, hξ₂_s.smul_left,
    (tsupport_smul_subset_right (fun _ ↦ c₁) ξ₁).trans hξ₁_V,
    (tsupport_smul_subset_right (fun _ ↦ c₂) ξ₂).trans hξ₂_V, ?_, ?_, ?_⟩
  · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc₁_pos.le, ENNReal.ofReal_inv_of_pos
      (ENNReal.toReal_pos hξ₁_pos.ne' hξ₁_fin.ne), ENNReal.ofReal_toReal hξ₁_fin.ne,
      ENNReal.inv_mul_cancel hξ₁_pos.ne' hξ₁_fin.ne]
  · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc₂_pos.le, ENNReal.ofReal_inv_of_pos
      (ENNReal.toReal_pos hξ₂_pos.ne' hξ₂_fin.ne), ENNReal.ofReal_toReal hξ₂_fin.ne,
      ENNReal.inv_mul_cancel hξ₂_pos.ne' hξ₂_fin.ne]
  · have hsmul_conv : modularTwistedConv p₁ μ (c₁ • ξ₁) (c₂ • ξ₂) =
        (c₁ * c₂) • modularTwistedConv p₁ μ ξ₁ ξ₂ := by
      ext z; rw [Pi.smul_apply, modularTwistedConv_apply, modularTwistedConv_apply,
        Complex.real_smul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]; ring
    rw [hsmul_conv, eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_pos hc₁_pos hc₂_pos).le,
      ENNReal.ofReal_mul hc₁_pos.le,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hξ₁_pos.ne' hξ₁_fin.ne),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hξ₂_pos.ne' hξ₂_fin.ne),
      ENNReal.ofReal_toReal hξ₁_fin.ne, ENNReal.ofReal_toReal hξ₂_fin.ne]
    have hprod_ne0 : (eLpNorm ξ₁ p₁ μ)⁻¹ * (eLpNorm ξ₂ p₂ μ)⁻¹ ≠ 0 :=
      mul_ne_zero (ENNReal.inv_ne_zero.mpr hξ₁_fin.ne) (ENNReal.inv_ne_zero.mpr hξ₂_fin.ne)
    have hprod_top : (eLpNorm ξ₁ p₁ μ)⁻¹ * (eLpNorm ξ₂ p₂ μ)⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hξ₁_pos.ne')
        (ENNReal.inv_ne_top.mpr hξ₂_pos.ne')
    calc ENNReal.ofReal Y₀
        = ((eLpNorm ξ₁ p₁ μ)⁻¹ * (eLpNorm ξ₂ p₂ μ)⁻¹) *
            (ENNReal.ofReal Y₀ * eLpNorm ξ₁ p₁ μ * eLpNorm ξ₂ p₂ μ) := by
          rw [show ((eLpNorm ξ₁ p₁ μ)⁻¹ * (eLpNorm ξ₂ p₂ μ)⁻¹) *
              (ENNReal.ofReal Y₀ * eLpNorm ξ₁ p₁ μ * eLpNorm ξ₂ p₂ μ) =
              ENNReal.ofReal Y₀ * ((eLpNorm ξ₁ p₁ μ)⁻¹ * eLpNorm ξ₁ p₁ μ) *
                ((eLpNorm ξ₂ p₂ μ)⁻¹ * eLpNorm ξ₂ p₂ μ) by ring,
            ENNReal.inv_mul_cancel hξ₁_pos.ne' hξ₁_fin.ne,
            ENNReal.inv_mul_cancel hξ₂_pos.ne' hξ₂_fin.ne, mul_one, mul_one]
      _ < ((eLpNorm ξ₁ p₁ μ)⁻¹ * (eLpNorm ξ₂ p₂ μ)⁻¹) *
            eLpNorm (modularTwistedConv p₁ μ ξ₁ ξ₂) p μ :=
          ENNReal.mul_lt_mul_right hprod_ne0 hprod_top hlt_ξ

end MeasureTheory
