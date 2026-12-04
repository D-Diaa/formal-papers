/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Carathéodory `p`-Elliptic Vector Fields and `Lᵖ` Pairing Continuity

This module formalizes Carathéodory `p`-elliptic vector fields
`A : ℝⁿ × ℝⁿ → ℝⁿ` (`1 < p`) satisfying spatial measurability, almost-everywhere
continuity in the gradient argument, `p`-ellipticity coercivity
`C₁ ‖ξ‖ ^ p ≤ ⟪ξ, A x ξ⟫_ℝ`, and `(p - 1)`-growth `‖A x ξ‖ ≤ C₂ ‖ξ‖ ^ (p - 1)`.

## Main declarations

* `PDE.IsCaratheodoryPElliptic`: Carathéodory `p`-ellipticity and `(p - 1)`-growth predicate.
* `PDE.IsCaratheodoryPElliptic.neg`: reflection symmetry `(x, ξ) ↦ -A x (-ξ)`.
* `PDE.IsCaratheodoryPElliptic.ae_map_zero`: almost-everywhere vanishing `A x 0 = 0`.
* `PDE.IsCaratheodoryPElliptic.aestronglyMeasurable_comp`: measurable postcomposition `A x (g x)`.
* `PDE.IsCaratheodoryPElliptic.integrableOn_norm_mul_norm` and
  `PDE.IsCaratheodoryPElliptic.integrableOn_inner`: `L¹` pairing integrability for `g₁, g₂ ∈ Lᵖ`.
* `PDE.IsCaratheodoryPElliptic.tendsto_setIntegral_inner_of_tendsto_eLpNorm`: strong-weak `Lᵖ`
  continuity of `g ↦ ∫_S ⟪A x (h x), g x⟫_ℝ`.
* `PDE.isCaratheodoryPElliptic_pLaplace`, `PDE.isCaratheodoryPElliptic_weightedPLaplace`, and
  `PDE.not_isCaratheodoryPElliptic_zero`: canonical witnesses and sharpness.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace PDE

section CaratheodoryPElliptic

/-- A Carathéodory vector field `A : ℝⁿ × ℝⁿ → ℝⁿ` satisfying `p`-ellipticity and `(p - 1)`-growth
conditions (`1 < p`, `0 < C₁`, `0 < C₂`). -/
structure IsCaratheodoryPElliptic {n : ℕ} (p C₁ C₂ : ℝ)
    (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop where
  /-- The growth exponent satisfies `1 < p`. -/
  one_lt_p : 1 < p
  /-- The ellipticity constant is positive. -/
  c1_pos : 0 < C₁
  /-- The growth constant is positive. -/
  c2_pos : 0 < C₂
  /-- Measurability in the spatial variable for every fixed gradient vector. -/
  meas_left : ∀ ξ, Measurable (fun x ↦ A x ξ)
  /-- Continuity in the gradient variable for almost every spatial point. -/
  cont_right : ∀ᵐ x ∂volume, Continuous (fun ξ ↦ A x ξ)
  /-- Coercivity / `p`-ellipticity lower bound almost everywhere. -/
  elliptic : ∀ᵐ x ∂volume, ∀ ξ, C₁ * ‖ξ‖ ^ p ≤ ⟪ξ, A x ξ⟫_ℝ
  /-- Growth upper bound of order `p - 1` almost everywhere. -/
  growth : ∀ᵐ x ∂volume, ∀ ξ, ‖A x ξ‖ ≤ C₂ * ‖ξ‖ ^ (p - 1)

variable {n : ℕ} {p C₁ C₂ : ℝ}
  {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Reflection symmetry `(x, ξ) ↦ -A x (-ξ)` preserves Carathéodory `p`-ellipticity with the
same constants. -/
theorem IsCaratheodoryPElliptic.neg (hA : IsCaratheodoryPElliptic p C₁ C₂ A) :
    IsCaratheodoryPElliptic p C₁ C₂ (fun x ξ ↦ -A x (-ξ)) where
  one_lt_p := hA.one_lt_p
  c1_pos := hA.c1_pos
  c2_pos := hA.c2_pos
  meas_left := fun ξ ↦ (hA.meas_left (-ξ)).neg
  cont_right := hA.cont_right.mono fun _ hx ↦ (hx.comp continuous_neg).neg
  elliptic := hA.elliptic.mono fun _ hx ξ ↦ by
    simpa [norm_neg, inner_neg_left, inner_neg_right] using hx (-ξ)
  growth := hA.growth.mono fun _ hx ξ ↦ by simpa [norm_neg] using hx (-ξ)

/-- A Carathéodory `p`-elliptic vector field vanishes at `ξ = 0` almost everywhere. -/
theorem IsCaratheodoryPElliptic.ae_map_zero (hA : IsCaratheodoryPElliptic p C₁ C₂ A) :
    ∀ᵐ x ∂volume, A x 0 = 0 := by
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hA.one_lt_p.ne'
  filter_upwards [hA.growth] with x hx
  have h0 := hx 0
  rw [norm_zero, Real.zero_rpow hp0, mul_zero] at h0
  exact norm_le_zero_iff.mp h0

/-- Postcomposition with a Carathéodory `p`-elliptic vector field preserves strong measurability
on any subset `S ⊆ ℝⁿ`. -/
theorem IsCaratheodoryPElliptic.aestronglyMeasurable_comp
    (hA : IsCaratheodoryPElliptic p C₁ C₂ A)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : AEStronglyMeasurable g (volume.restrict S)) :
    AEStronglyMeasurable (fun x ↦ A x (g x)) (volume.restrict S) := by
  let E := EuclideanSpace ℝ (Fin n)
  let g₀ : E → E := hg.mk g
  have hg₀_m : Measurable g₀ := hg.stronglyMeasurable_mk.measurable
  let seq : ℕ → SimpleFunc E E := SimpleFunc.approxOn g₀ hg₀_m Set.univ 0 trivial
  have hseq_meas : ∀ k, AEStronglyMeasurable (fun x ↦ A x (seq k x)) (volume.restrict S) := by
    intro k
    have heq : (fun x ↦ A x (seq k x)) =
        fun x ↦ ∑ ξ ∈ (seq k).range, ((seq k) ⁻¹' {ξ}).indicator (fun y ↦ A y ξ) x := by
      funext x; symm
      refine (@Finset.sum_eq_single _ E _ (seq k).range
        (fun ξ ↦ ((seq k) ⁻¹' {ξ}).indicator (fun y ↦ A y ξ) x) (seq k x)
        (fun ξ _ hne ↦ indicator_of_notMem (s := (seq k) ⁻¹' {ξ})
          (fun hx ↦ hne (Set.mem_singleton_iff.1 hx).symm) _)
        (fun hmem ↦ absurd (SimpleFunc.mem_range_self (seq k) x) hmem)).trans ?_
      exact indicator_of_mem (s := (seq k) ⁻¹' {seq k x}) (Set.mem_singleton (seq k x)) _
    rw [heq]
    exact (Finset.measurable_sum _ fun ξ _ ↦
      (hA.meas_left ξ).indicator ((seq k).measurableSet_preimage {ξ})).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas ?_
  filter_upwards [ae_restrict_of_ae hA.cont_right, hg.ae_eq_mk] with x hx_cont hxg
  rw [hxg]
  exact hx_cont.continuousAt.tendsto.comp
    (SimpleFunc.tendsto_approxOn hg₀_m trivial (by simp))

private lemma rpow_sub_one_mul_le {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ a ^ p + b ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  rcases le_total a b with hab | hba
  · have h2 : a ^ (p - 1) * b ≤ b ^ (p - 1) * b :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab (sub_nonneg.mpr hp.le)) hb
    have hbp : b ^ (p - 1) * b = b ^ p := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp [Real.zero_rpow hp_pos.ne']
      · rw [← Real.rpow_add_one hb_pos.ne' (p - 1)]; congr 1; ring
    linarith [Real.rpow_nonneg ha p]
  · have h2 : a ^ (p - 1) * b ≤ a ^ (p - 1) * a :=
      mul_le_mul_of_nonneg_left hba (Real.rpow_nonneg ha (p - 1))
    have hap : a ^ (p - 1) * a = a ^ p := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp [Real.zero_rpow hp_pos.ne']
      · rw [← Real.rpow_add_one ha_pos.ne' (p - 1)]; congr 1; ring
    linarith [Real.rpow_nonneg hb p]

/-- For `g₁, g₂ ∈ Lᵖ(S)`, the product norm `x ↦ ‖A x (g₁ x)‖ * ‖g₂ x‖` is integrable on `S`. -/
theorem IsCaratheodoryPElliptic.integrableOn_norm_mul_norm
    (hA : IsCaratheodoryPElliptic p C₁ C₂ A)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg₁ : MemLp g₁ (ENNReal.ofReal p) (volume.restrict S))
    (hg₂ : MemLp g₂ (ENNReal.ofReal p) (volume.restrict S)) :
    IntegrableOn (fun x ↦ ‖A x (g₁ x)‖ * ‖g₂ x‖) S volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hA.one_lt_p
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hpE_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint1 : Integrable (fun x ↦ ‖g₁ x‖ ^ p) (volume.restrict S) := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using hg₁.integrable_norm_rpow hpE0 hpE_top
  have hint2 : Integrable (fun x ↦ ‖g₂ x‖ ^ p) (volume.restrict S) := by
    simpa [ENNReal.toReal_ofReal hp_pos.le] using hg₂.integrable_norm_rpow hpE0 hpE_top
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖A x (g₁ x)‖ * ‖g₂ x‖) (volume.restrict S) :=
    (hA.aestronglyMeasurable_comp hg₁.aestronglyMeasurable).norm.mul
      hg₂.aestronglyMeasurable.norm
  refine ((hint1.add hint2).const_mul C₂).mono' hmeas ?_
  filter_upwards [ae_restrict_of_ae hA.growth] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ‖A x (g₁ x)‖ * ‖g₂ x‖
      ≤ (C₂ * ‖g₁ x‖ ^ (p - 1)) * ‖g₂ x‖ :=
        mul_le_mul_of_nonneg_right (hx (g₁ x)) (norm_nonneg _)
    _ = C₂ * (‖g₁ x‖ ^ (p - 1) * ‖g₂ x‖) := mul_assoc _ _ _
    _ ≤ C₂ * (‖g₁ x‖ ^ p + ‖g₂ x‖ ^ p) := mul_le_mul_of_nonneg_left
        (rpow_sub_one_mul_le hA.one_lt_p (norm_nonneg _) (norm_nonneg _)) hA.c2_pos.le

/-- For `g₁, g₂ ∈ Lᵖ(S)`, the pairing `x ↦ ⟪A x (g₁ x), g₂ x⟫_ℝ` is integrable on `S`. -/
theorem IsCaratheodoryPElliptic.integrableOn_inner
    (hA : IsCaratheodoryPElliptic p C₁ C₂ A)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg₁ : MemLp g₁ (ENNReal.ofReal p) (volume.restrict S))
    (hg₂ : MemLp g₂ (ENNReal.ofReal p) (volume.restrict S)) :
    IntegrableOn (fun x ↦ ⟪A x (g₁ x), g₂ x⟫_ℝ) S volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ⟪A x (g₁ x), g₂ x⟫_ℝ) (volume.restrict S) :=
    (hA.aestronglyMeasurable_comp hg₁.aestronglyMeasurable).inner hg₂.aestronglyMeasurable
  refine (hA.integrableOn_norm_mul_norm hg₁ hg₂).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

/-- Strong `Lᵖ(S)` convergence `gSeq j → g` implies convergence of the nonlinear pairings
`∫ x in S, ⟪A x (h x), gSeq j x⟫_ℝ ∂volume → ∫ x in S, ⟪A x (h x), g x⟫_ℝ ∂volume`. -/
theorem IsCaratheodoryPElliptic.tendsto_setIntegral_inner_of_tendsto_eLpNorm
    (hA : IsCaratheodoryPElliptic p C₁ C₂ A)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : MemLp h (ENNReal.ofReal p) (volume.restrict S))
    {gSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hgSeq : ∀ j, MemLp (gSeq j) (ENNReal.ofReal p) (volume.restrict S))
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict S))
    (htend : Filter.Tendsto
      (fun j ↦ eLpNorm (fun x ↦ gSeq j x - g x) (ENNReal.ofReal p) (volume.restrict S))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun j ↦ ∫ x in S, ⟪A x (h x), gSeq j x⟫_ℝ ∂volume)
      Filter.atTop (nhds (∫ x in S, ⟪A x (h x), g x⟫_ℝ ∂volume)) := by
  have hp1 : 1 < p := hA.one_lt_p
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hpE_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  set q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos hp_sub_pos
  have hpq : Real.HolderConjugate q p := (Real.HolderConjugate.conjExponent hp1).symm
  set μ := volume.restrict S
  have hAh_meas : AEStronglyMeasurable (fun x ↦ A x (h x)) μ :=
    hA.aestronglyMeasurable_comp hh.aestronglyMeasurable
  have hC_ne_top : (∫⁻ x, ‖A x (h x)‖ₑ ^ q ∂μ) ^ (1 / q) ≠ ⊤ := by
    have hpow_le : (fun x ↦ ‖A x (h x)‖ₑ ^ q) ≤ᵐ[μ]
        fun x ↦ ENNReal.ofReal C₂ ^ q * ‖h x‖ₑ ^ p := by
      filter_upwards [ae_restrict_of_ae hA.growth] with x hx
      have h1 : ‖A x (h x)‖ₑ ≤ ENNReal.ofReal C₂ * ‖h x‖ₑ ^ (p - 1) := by
        rw [← ofReal_norm, ← ofReal_norm]
        calc ENNReal.ofReal ‖A x (h x)‖
            ≤ ENNReal.ofReal (C₂ * ‖h x‖ ^ (p - 1)) := ENNReal.ofReal_le_ofReal (hx (h x))
          _ = ENNReal.ofReal C₂ * ENNReal.ofReal (‖h x‖ ^ (p - 1)) :=
              ENNReal.ofReal_mul hA.c2_pos.le
          _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal ‖h x‖ ^ (p - 1) := by
              gcongr
              rcases eq_or_lt_of_le (norm_nonneg (h x)) with h0 | hpos
              · simp [← h0, Real.zero_rpow hp_sub_pos.ne']
              · rw [ENNReal.ofReal_rpow_of_pos hpos]
      calc ‖A x (h x)‖ₑ ^ q
          ≤ (ENNReal.ofReal C₂ * ‖h x‖ₑ ^ (p - 1)) ^ q := ENNReal.rpow_le_rpow h1 hq_pos.le
        _ = ENNReal.ofReal C₂ ^ q * (‖h x‖ₑ ^ (p - 1)) ^ q :=
            ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
        _ = ENNReal.ofReal C₂ ^ q * ‖h x‖ₑ ^ p := by
            rw [← ENNReal.rpow_mul]; congr 2; dsimp only [q]; field_simp [hp_sub_pos.ne']
    have hhp : ∫⁻ x, ‖h x‖ₑ ^ p ∂μ < ⊤ := by
      have hlt := hh.eLpNorm_lt_top
      rw [eLpNorm_eq_eLpNorm' hpE0 hpE_top hh.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
        ENNReal.toReal_ofReal hp_pos.le] at hlt
      exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hp_pos)).1 hlt
    have hint_lt : ∫⁻ x, ‖A x (h x)‖ₑ ^ q ∂μ < ⊤ := by
      refine (lintegral_mono_ae hpow_le).trans_lt ?_
      rw [lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)]
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top) hhp
    exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hq_pos.le) hint_lt.ne
  set C : ENNReal := (∫⁻ x, ‖A x (h x)‖ₑ ^ q ∂μ) ^ (1 / q)
  have hbound : ∀ j,
      ‖(∫ x in S, ⟪A x (h x), gSeq j x⟫_ℝ ∂volume) -
        (∫ x in S, ⟪A x (h x), g x⟫_ℝ ∂volume)‖ₑ ≤
      C * eLpNorm (fun x ↦ gSeq j x - g x) (ENNReal.ofReal p) μ := fun j ↦ by
    rw [← integral_sub (hA.integrableOn_inner hh (hgSeq j)) (hA.integrableOn_inner hh hg)]
    have hsub_eq : (fun x ↦ ⟪A x (h x), gSeq j x⟫_ℝ - ⟪A x (h x), g x⟫_ℝ) =
        fun x ↦ ⟪A x (h x), gSeq j x - g x⟫_ℝ := funext fun x ↦ (inner_sub_right _ _ _).symm
    rw [hsub_eq]
    calc ‖∫ x in S, ⟪A x (h x), gSeq j x - g x⟫_ℝ ∂volume‖ₑ
        ≤ ∫⁻ x in S, ‖⟪A x (h x), gSeq j x - g x⟫_ℝ‖ₑ ∂volume :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x in S, ‖A x (h x)‖ₑ * ‖gSeq j x - g x‖ₑ ∂volume := lintegral_mono fun x ↦ by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
      _ ≤ C * (∫⁻ x, ‖gSeq j x - g x‖ₑ ^ p ∂μ) ^ (1 / p) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
            hAh_meas.eNorm ((hgSeq j).sub hg).aestronglyMeasurable.eNorm
      _ = C * eLpNorm (fun x ↦ gSeq j x - g x) (ENNReal.ofReal p) μ := by
          congr 1
          have hsub_fun : (fun x ↦ gSeq j x - g x) = gSeq j - g := rfl
          rw [hsub_fun, eLpNorm_eq_eLpNorm' hpE0 hpE_top ((hgSeq j).sub hg).aestronglyMeasurable,
            eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
          rfl
  have hzero_enorm : Filter.Tendsto
      (fun j ↦ ‖(∫ x in S, ⟪A x (h x), gSeq j x⟫_ℝ ∂volume) -
        (∫ x in S, ⟪A x (h x), g x⟫_ℝ ∂volume)‖ₑ)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul htend (Or.inr hC_ne_top))
      (fun _ ↦ zero_le) hbound
  have hzero_norm : Filter.Tendsto
      (fun j ↦ ‖(∫ x in S, ⟪A x (h x), gSeq j x⟫_ℝ ∂volume) -
        (∫ x in S, ⟪A x (h x), g x⟫_ℝ ∂volume)‖)
      Filter.atTop (nhds 0) := by
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero_enorm
    simp only [Function.comp_def, ENNReal.toReal_zero] at h0
    exact h0.congr fun j ↦ by rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  exact tendsto_iff_norm_sub_tendsto_zero.2 hzero_norm

/-- The standard `p`-Laplace vector field `ξ ↦ ‖ξ‖ ^ (p - 2) • ξ` is Carathéodory `p`-elliptic
with constants `C₁ = 1` and `C₂ = 1` for every `1 < p`. -/
theorem isCaratheodoryPElliptic_pLaplace {n : ℕ} {p : ℝ} (hp : 1 < p) :
    IsCaratheodoryPElliptic p 1 1
      (fun _ (ξ : EuclideanSpace ℝ (Fin n)) ↦ ‖ξ‖ ^ (p - 2) • ξ) where
  one_lt_p := hp
  c1_pos := zero_lt_one
  c2_pos := zero_lt_one
  meas_left := fun _ ↦ measurable_const
  cont_right := ae_of_all _ fun _ ↦ by
    rw [continuous_iff_continuousAt]
    intro ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [ContinuousAt, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (p - 1))
          (nhds 0) (nhds 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using
          ((continuousAt_id (x := (0 : EuclideanSpace ℝ (Fin n)))).norm.rpow_const
            (Or.inr (sub_pos.mpr hp).le)).tendsto
      refine hlim.congr fun y ↦ ?_
      rcases eq_or_ne y 0 with rfl | hy
      · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _),
          ← Real.rpow_add_one hy_pos.ne']
        congr 1; ring
    · exact ((continuousAt_id (x := ξ)).norm.rpow_const
        (Or.inl (norm_pos_iff.mpr hξ).ne')).smul continuousAt_id
  elliptic := ae_of_all _ fun _ ξ ↦ by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
    · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [one_mul, real_inner_smul_right, real_inner_self_eq_norm_sq,
        ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_add hpos]
      have hexp : (p - 2) + (2 : ℕ) = p := by push_cast; ring
      rw [hexp]
  growth := ae_of_all _ fun _ ξ ↦ by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
    · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [one_mul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
        ← Real.rpow_add_one hpos.ne']
      have hexp : (p - 2) + 1 = p - 1 := by ring
      rw [hexp]

/-- A uniformly positive bounded measurable weight `w` yields a Carathéodory `p`-elliptic
weighted `p`-Laplace operator `(x, ξ) ↦ w x • (‖ξ‖ ^ (p - 2) • ξ)`. -/
theorem isCaratheodoryPElliptic_weightedPLaplace {n : ℕ} {p c₁ c₂ : ℝ}
    (hp : 1 < p) (hc₁ : 0 < c₁) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_meas : Measurable w) (hw_bounds : ∀ x, c₁ ≤ w x ∧ w x ≤ c₂) :
    IsCaratheodoryPElliptic p c₁ c₂
      (fun x ξ ↦ w x • (‖ξ‖ ^ (p - 2) • ξ)) := by
  have hpL := isCaratheodoryPElliptic_pLaplace (n := n) hp
  have hc₂ : 0 < c₂ := hc₁.trans_le ((hw_bounds 0).1.trans (hw_bounds 0).2)
  refine ⟨hp, hc₁, hc₂, fun ξ ↦ hw_meas.smul_const _, ?_, ?_, ?_⟩
  · filter_upwards [hpL.cont_right] with x hx
    exact (continuous_const (y := w x)).smul hx
  · filter_upwards [hpL.elliptic] with x hx ξ
    have h1 := hx ξ
    rw [one_mul] at h1
    rw [real_inner_smul_right]
    exact mul_le_mul (hw_bounds x).1 h1 (Real.rpow_nonneg (norm_nonneg ξ) p)
      (hc₁.le.trans (hw_bounds x).1)
  · filter_upwards [hpL.growth] with x hx ξ
    have h1 := hx ξ
    rw [one_mul] at h1
    rw [norm_smul, Real.norm_of_nonneg (hc₁.le.trans (hw_bounds x).1)]
    exact mul_le_mul (hw_bounds x).2 h1 (norm_nonneg _) hc₂.le

/-- Sharpness of `c1_pos`: the zero vector field `A ≡ 0` is not Carathéodory `p`-elliptic in
any positive dimension. -/
theorem not_isCaratheodoryPElliptic_zero {n : ℕ} [NeZero n] (p C₁ C₂ : ℝ) :
    ¬ IsCaratheodoryPElliptic p C₁ C₂
      (fun _ _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n))) := by
  intro hA
  have hU : volume (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
    isOpen_univ.measure_ne_zero volume Set.univ_nonempty
  have hvol_ne : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≠ 0 := fun h ↦ hU (by simp [h])
  have : (ae (volume : Measure (EuclideanSpace ℝ (Fin n)))).NeBot := ae_neBot.2 hvol_ne
  obtain ⟨x, hx⟩ := hA.elliptic.exists
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1
  have h1 := hx e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [he₀, Real.one_rpow, mul_one, inner_zero_right] at h1
  linarith [hA.c1_pos]

end CaratheodoryPElliptic

end PDE
