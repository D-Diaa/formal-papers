/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexExhaustion
public import PaperLib.Analysis.PDE.CollarCommutator
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexTraceLimit
import PaperLib.Analysis.PolyhedralSteklovRegularity.HalfSpaceShift
import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothConvexGeometry
import PaperLib.Analysis.PDE.SmoothDomainGreen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dilation Pullbacks, Compact `L²` Limits, and Limiting Robin Coercivity

This module provides the domain-approximation and dilation tools used in the convex Steklov `H²`
regularity proof:

1. **Restriction bounds and `W^{2,2}` dilation pullback** (`norm_value_restrictL_le_value`,
   `norm_gradient_restrictL_le`, `dilation_pullback_w22`).
2. **Compact interior `L²` convergence from dilated convergence**
   (`tendsto_compact_l2_of_dilated_tendsto`).
3. **Limiting radial trace inequality and Robin coercivity** (`limit_robin_coercivity`).
4. **Domain-exhaustion integral limits** (`tendsto_integral_restrict_domain_mul`,
   `tendsto_inner_gradient_of_dilated`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Module
open scoped ENNReal NNReal ContDiff Distributions InnerProductSpace Pointwise

namespace TauCeti

open PaperLib

/-! ### Section 1: Restriction norm bounds and `W^{2,2}` dilation pullback -/

section DilationPullback

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- Restricting a `W^{1,2}` function to a subdomain does not increase its `L²` value norm. -/
theorem norm_value_restrictL_le_value {U Ω : Opens X} (hU : U ≤ Ω) (u : W1p volume Ω 2) :
    ‖W1p.value (W1p.restrictL hU u)‖ ≤ ‖W1p.value u‖ := by
  have hsq : ‖W1p.value (W1p.restrictL hU u)‖ ^ 2 ≤ ‖W1p.value u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    have heq : ∫ x in (U : Set X), ‖W1p.value (W1p.restrictL hU u) x‖ ^ 2 =
        ∫ x in (U : Set X), ‖W1p.value u x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_restrictL_ae hU u] with x hx
      rw [hx]
    rw [heq]
    have hint : IntegrableOn (fun x ↦ ‖W1p.value u x‖ ^ 2) (Ω : Set X) volume :=
      (Lp.memLp (W1p.value u)).norm.integrable_sq
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hU)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- Restricting a `W^{1,2}` function to a subdomain does not increase its `L²` gradient norm. -/
theorem norm_gradient_restrictL_le {U Ω : Opens X} (hU : U ≤ Ω) (u : W1p volume Ω 2) :
    ‖W1p.gradient (W1p.restrictL hU u)‖ ≤ ‖W1p.gradient u‖ := by
  have hsq : ‖W1p.gradient (W1p.restrictL hU u)‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    have heq : ∫ x in (U : Set X), ‖W1p.gradient (W1p.restrictL hU u) x‖ ^ 2 =
        ∫ x in (U : Set X), ‖W1p.gradient u x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae hU u] with x hx
      rw [hx]
    rw [heq]
    have hint : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (Ω : Set X) volume :=
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hU)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- Pullback of `IntegrableOn` along a nonzero scaling `y ↦ lam • y`. -/
private theorem integrableOn_comp_smul {s : Set X} (hs : MeasurableSet s) {lam : ℝ}
    (hlam : lam ≠ 0) {f : X → ℝ} (hf : IntegrableOn f (lam • s) volume) :
    IntegrableOn (fun y ↦ f (lam • y)) s volume := by
  let em : X ≃ᵐ X := (Homeomorph.smul (isUnit_iff_ne_zero.2 hlam).unit).toMeasurableEquiv
  have hs_smul : MeasurableSet (lam • s) := by
    have : em '' s = lam • s := by
      ext x
      simp only [mem_image, mem_smul_set]
      rfl
    rw [← this]
    exact em.measurableSet_image.2 hs
  have hind : Integrable (fun y ↦ (lam • s).indicator f (lam • y)) volume :=
    ((integrable_indicator_iff hs_smul).2 hf).comp_smul hlam
  refine (integrable_indicator_iff hs).1 (hind.congr (Eventually.of_forall fun y ↦ ?_))
  dsimp only
  by_cases hy : y ∈ s
  · rw [indicator_of_mem (mem_smul_set.2 ⟨y, hy, rfl⟩), indicator_of_mem hy]
  · rw [indicator_of_notMem (by rwa [mem_smul_set_iff_inv_smul_mem₀ hlam, inv_smul_smul₀ hlam]),
      indicator_of_notMem hy]

/-- Pullback of `AEStronglyMeasurable` along a nonzero scaling `y ↦ lam • y` when `lam • s ⊆ t`. -/
private theorem aestronglyMeasurable_comp_smul {s t : Set X} (hs : MeasurableSet s)
    {lam : ℝ} (hlam : lam ≠ 0) (hsub : lam • s ⊆ t) {f : X → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict t)) :
    AEStronglyMeasurable (fun y ↦ f (lam • y)) (volume.restrict s) := by
  let em : X ≃ᵐ X := (Homeomorph.smul (isUnit_iff_ne_zero.2 hlam).unit).toMeasurableEquiv
  have hs_smul : MeasurableSet (lam • s) := by
    have : em '' s = lam • s := by
      ext x
      simp only [mem_image, mem_smul_set]
      rfl
    rw [← this]
    exact em.measurableSet_image.2 hs
  have hpre : s = em ⁻¹' (lam • s) := by
    ext y
    change y ∈ s ↔ lam • y ∈ lam • s
    rw [mem_smul_set_iff_inv_smul_mem₀ hlam, inv_smul_smul₀ hlam]
  have hqmp : QuasiMeasurePreserving em (volume.restrict s) (volume.restrict t) := by
    refine ⟨em.measurable.aemeasurable, ?_⟩
    have hmap : (volume.restrict s).map em =
        ((volume : Measure X).map em).restrict (lam • s) := by
      conv_lhs => rw [hpre]
      exact (Measure.restrict_map em.measurable hs_smul).symm
    have hle : (volume.restrict s).map em ≤
        ENNReal.ofReal |(lam ^ finrank ℝ X)⁻¹| • volume.restrict t := by
      rw [hmap]
      change ((volume : Measure X).map (fun x ↦ lam • x)).restrict (lam • s) ≤ _
      rw [Measure.map_addHaar_smul volume hlam, Measure.restrict_smul]
      refine Measure.le_iff'.2 fun A ↦ ?_
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Measure.restrict_mono hsub le_rfl A) zero_le
    exact Measure.absolutelyContinuous_of_le_smul hle
  exact hf.comp_quasiMeasurePreserving hqmp

/-- Cauchy–Schwarz bound for `∫ x in s, ⟪g x, h x⟫_ℝ` when `g ∈ L²(Ω)`, `s ⊆ Ω`, `volume Ω < ⊤`,
and `‖h x‖ ≤ M`. -/
private theorem norm_setIntegral_inner_le {s Ω : Set X} (hs : MeasurableSet s) (hsΩ : s ⊆ Ω)
    (hΩ_lt : volume Ω < ⊤) {g : Lp X 2 (volume.restrict Ω)} {h : X → X}
    (hh_meas : AEStronglyMeasurable h (volume.restrict s)) {M : ℝ} (hM : 0 ≤ M)
    (hh_bd : ∀ x, ‖h x‖ ≤ M) :
    ‖∫ x in s, ⟪g x, h x⟫_ℝ‖ ≤ ‖g‖ * (M * Real.sqrt (volume s).toReal) := by
  have hs_ne : volume.restrict Ω s ≠ ⊤ := by
    rw [Measure.restrict_apply hs, inter_eq_self_of_subset_left hsΩ]
    exact ne_top_of_le_ne_top hΩ_lt.ne (measure_mono hsΩ)
  have hmem_ind : MemLp (s.indicator fun _ : X ↦ M) 2 (volume.restrict Ω) :=
    memLp_indicator_const 2 hs.nullMeasurableSet M (Or.inr hs_ne)
  let f1 : Lp ℝ 2 (volume.restrict Ω) :=
    MemLp.toLp (fun x ↦ ‖g x‖) (Lp.memLp g).norm
  let f2 : Lp ℝ 2 (volume.restrict Ω) :=
    MemLp.toLp (s.indicator fun _ : X ↦ M) hmem_ind
  have hnorm_f1 : ‖f1‖ = ‖g‖ := by
    have hsq : ‖f1‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (Lp.memLp g).norm] with x hx
      rw [hx, Real.norm_of_nonneg (norm_nonneg _)]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq
  have hnorm_f2 : ‖f2‖ = M * Real.sqrt (volume s).toReal := by
    have hsq : ‖f2‖ ^ 2 = (M * Real.sqrt (volume s).toReal) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      have h1 : ∫ x in Ω, ‖f2 x‖ ^ 2 = ∫ x in Ω, s.indicator (fun _ ↦ M ^ 2) x := by
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hmem_ind] with x hx
        rw [hx]
        by_cases hxs : x ∈ s
        · rw [indicator_of_mem hxs, indicator_of_mem hxs, Real.norm_of_nonneg hM]
        · rw [indicator_of_notMem hxs, indicator_of_notMem hxs, norm_zero, zero_pow (by norm_num)]
      rw [h1, integral_indicator hs, Measure.restrict_restrict hs,
        inter_eq_self_of_subset_left hsΩ, setIntegral_const, smul_eq_mul, Measure.real_def,
        mul_comm]
    simpa only [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg hM (Real.sqrt_nonneg _))] using congrArg Real.sqrt hsq
  have hinner_eq : ∫ x in s, ‖g x‖ * M = ⟪f1, f2⟫_ℝ := by
    rw [L2.inner_def]
    have h1 : ∫ x in s, ‖g x‖ * M = ∫ x in Ω, s.indicator (fun y ↦ ‖g y‖ * M) x := by
      rw [integral_indicator hs, Measure.restrict_restrict hs, inter_eq_self_of_subset_left hsΩ]
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (Lp.memLp g).norm, MemLp.coeFn_toLp hmem_ind] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, indicator_of_mem hxs]
    · rw [indicator_of_notMem hxs, indicator_of_notMem hxs, mul_zero]
  have hint_rhs : IntegrableOn (fun x ↦ ‖g x‖ * M) s volume := by
    have hprod : IntegrableOn (fun x ↦ ‖g x‖ * s.indicator (fun _ : X ↦ M) x) Ω volume :=
      (Lp.memLp g).norm.integrable_mul hmem_ind
    have h1 : IntegrableOn (fun x ↦ ‖g x‖ * s.indicator (fun _ : X ↦ M) x) s volume :=
      hprod.mono_set hsΩ
    exact h1.congr_fun (fun x hx ↦ by dsimp only; rw [indicator_of_mem hx]) hs
  have hint_lhs : IntegrableOn (fun x ↦ ‖⟪g x, h x⟫_ℝ‖) s volume := by
    refine hint_rhs.mono'
      ((((Lp.aestronglyMeasurable g).mono_measure
        (Measure.restrict_mono hsΩ le_rfl)).inner hh_meas).norm)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_norm, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hh_bd x) (norm_nonneg _))
  have hle_int : ‖∫ x in s, ⟪g x, h x⟫_ℝ‖ ≤ ∫ x in s, ‖g x‖ * M := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hh_bd x) (norm_nonneg _))
  calc ‖∫ x in s, ⟪g x, h x⟫_ℝ‖ ≤ ⟪f1, f2⟫_ℝ := hle_int.trans_eq hinner_eq
    _ ≤ ‖f1‖ * ‖f2‖ := real_inner_le_norm f1 f2
    _ = ‖g‖ * (M * Real.sqrt (volume s).toReal) := by rw [hnorm_f1, hnorm_f2]

/-- `L²` norm change-of-variables bound for a scaled pullback `g(x) = c • f(λ • x)` on `Ω`
with `λ • Ω ⊆ Ωk`. -/
private theorem lp_norm_sq_le_of_smul_ae {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω Ωk : Opens X} {lam c : ℝ} (hlam : 0 < lam)
    (hsub : lam • (Ω : Set X) ⊆ (Ωk : Set X))
    (g : Lp Y 2 (volume.restrict (Ω : Set X)))
    (f : Lp Y 2 (volume.restrict (Ωk : Set X)))
    (hae : (g : X → Y) =ᵐ[volume.restrict (Ω : Set X)] fun x ↦ c • f (lam • x)) :
    ‖g‖ ^ 2 ≤ c ^ 2 * ((lam ^ finrank ℝ X)⁻¹ * ‖f‖ ^ 2) := by
  rw [← Lp.integral_norm_sq_eq_norm_sq g, ← Lp.integral_norm_sq_eq_norm_sq f]
  have h1 : ∫ x in (Ω : Set X), ‖g x‖ ^ 2 =
      c ^ 2 * ∫ x in (Ω : Set X), ‖f (lam • x)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1]
  have h2 : ∫ x in (Ω : Set X), ‖f (lam • x)‖ ^ 2 =
      (lam ^ finrank ℝ X)⁻¹ * ∫ y in lam • (Ω : Set X), ‖f y‖ ^ 2 := by
    simpa only [smul_eq_mul] using
      Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ ‖f y‖ ^ 2) (Ω : Set X) hlam
  rw [h2]
  have hint : IntegrableOn (fun y ↦ ‖f y‖ ^ 2) (Ωk : Set X) volume :=
    (Lp.memLp f).norm.integrable_sq
  have hmono : ∫ y in lam • (Ω : Set X), ‖f y‖ ^ 2 ≤ ∫ y in (Ωk : Set X), ‖f y‖ ^ 2 :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hsub)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (pow_nonneg hlam.le _))) (sq_nonneg c)

/-- **Dilation pullback in `W^{2,2}`**: for `0 < lam` and `lam • Ω ⊆ Ωk`, pulling back
`U ∈ W^{2,2}(Ωk)` by `x ↦ lam • x` yields `w ∈ W^{2,2}(Ω)` with explicit a.e. value, gradient,
and Hessian formulas and exact `L²` scaling bounds. -/
theorem dilation_pullback_w22 {Ω Ωk : Opens X} {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam • (Ω : Set X) ⊆ (Ωk : Set X)) (U : Wkp volume Ωk 2 2) :
    ∃ w : Wkp volume Ω 2 2,
      (W1p.value (Wkp.lowerOrder 1 w) =ᵐ[volume.restrict (Ω : Set X)]
        fun x ↦ W1p.value (Wkp.lowerOrder 1 U) (lam • x)) ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) =ᵐ[volume.restrict (Ω : Set X)]
        fun x ↦ lam • W1p.gradient (Wkp.lowerOrder 1 U) (lam • x)) ∧
      ‖W1p.value (Wkp.lowerOrder 1 w)‖ ^ 2 ≤
        (lam ^ finrank ℝ X)⁻¹ * ‖W1p.value (Wkp.lowerOrder 1 U)‖ ^ 2 ∧
      ‖W1p.gradient (Wkp.lowerOrder 1 w)‖ ^ 2 ≤
        lam ^ 2 * ((lam ^ finrank ℝ X)⁻¹ * ‖W1p.gradient (Wkp.lowerOrder 1 U)‖ ^ 2) ∧
      ‖Wkp.iteratedGradient 1 w‖ ^ 2 ≤
        lam ^ 4 * ((lam ^ finrank ℝ X)⁻¹ * ‖Wkp.iteratedGradient 1 U‖ ^ 2) := by
  let Ωlam : Opens X := ⟨lam • (Ω : Set X), Ω.isOpen.smul₀ hlam.ne'⟩
  have hle : Ωlam ≤ Ωk := hsub
  let e : X ≃L[ℝ] X := ContinuousLinearEquiv.equivOfInverse
    (lam • ContinuousLinearMap.id ℝ X) (lam⁻¹ • ContinuousLinearMap.id ℝ X)
    (fun x ↦ by simp [smul_smul, mul_inv_cancel₀ hlam.ne'])
    (fun x ↦ by simp [smul_smul, inv_mul_cancel₀ hlam.ne'])
  have he_apply : ∀ x : X, e x = lam • x := fun _ ↦ rfl
  have he_coe : (e : X →L[ℝ] X) = lam • ContinuousLinearMap.id ℝ X := by ext x; rfl
  have he_adj : (e : X →L[ℝ] X).adjoint = lam • ContinuousLinearMap.id ℝ X := by
    rw [he_coe, map_smul, ContinuousLinearMap.adjoint_id]
  have hpre : (Ω : Set X) = e ⁻¹' (Ωlam : Set X) := by
    ext x
    simp only [mem_preimage, Ωlam, Opens.coe_mk, he_apply, mem_smul_set_iff_inv_smul_mem₀ hlam.ne',
      inv_smul_smul₀ hlam.ne']
  have hmaps : MapsTo e (Ω : Set X) (Ωlam : Set X) := fun x hx ↦
    mem_smul_set.2 ⟨x, hx, rfl⟩
  let hcov : Wkp.IsChangeOfVariables 2 Ω Ωlam e ‖(e : X →L[ℝ] X)‖ |(e : X →L[ℝ] X).det| :=
    Wkp.IsChangeOfVariables.continuousLinearEquiv e hmaps
  let Ures : Wkp volume Ωlam 2 2 := Wkp.restrictL hle 2 U
  obtain ⟨w, hw_val, hw_hess, -⟩ :=
    Wkp.exists_value_ae_eq_comp_continuousLinearEquiv ENNReal.ofNat_ne_top e hpre Ures
  have hw_comp : Wkp.compL hcov ENNReal.ofNat_ne_top Ures = w :=
    (Wkp.compL_eq_iff hcov ENNReal.ofNat_ne_top Ures w).2 hw_val
  have hlow_res : Wkp.lowerOrder 1 Ures = W1p.restrictL hle (Wkp.lowerOrder 1 U) := by
    change Wkp.lowerOrder 1 (Wkp.restrictL hle (1 + 1) U) = W1p.restrictL hle (Wkp.lowerOrder 1 U)
    rw [Wkp.lowerOrder_restrictL hle 1 U, Wkp.restrictL_one]
    rfl
  have hval_ae : W1p.value (Wkp.lowerOrder 1 w) =ᵐ[volume.restrict (Ω : Set X)]
      fun x ↦ W1p.value (Wkp.lowerOrder 1 U) (lam • x) := by
    have h1 : W1p.value (Wkp.lowerOrder 1 w) = Wkp.value 2 w :=
      (Wkp.value_one _).symm.trans (Wkp.value_succ 1 w).symm
    have h2 : Wkp.value 2 Ures =ᵐ[volume.restrict (Ωlam : Set X)]
        W1p.value (Wkp.lowerOrder 1 U) := by
      have hUval : Wkp.value 2 U = W1p.value (Wkp.lowerOrder 1 U) :=
        (Wkp.value_succ 1 U).trans (Wkp.value_one _)
      simpa only [hUval] using Wkp.value_restrictL_ae hle 2 U
    rw [h1]
    filter_upwards [hw_val, hcov.ae_comp h2] with x hx1 hx2
    rw [hx1, hx2, he_apply]
  have hgrad_ae : W1p.gradient (Wkp.lowerOrder 1 w) =ᵐ[volume.restrict (Ω : Set X)]
      fun x ↦ lam • W1p.gradient (Wkp.lowerOrder 1 U) (lam • x) := by
    have hw1 : Wkp.lowerOrder 1 w =
        W1p.compL e ENNReal.ofNat_ne_top hcov.differentiableOn hcov.injOn hcov.mapsTo
          hcov.norm_fderiv_le hcov.pos hcov.le_abs_det (Wkp.lowerOrder 1 Ures) := by
      rw [← Wkp.firstOrder_one w, ← hw_comp, Wkp.firstOrder_compL hcov ENNReal.ofNat_ne_top Ures,
        Wkp.firstOrder_one]
    rw [hw1]
    have hgres : W1p.gradient (Wkp.lowerOrder 1 Ures) =ᵐ[volume.restrict (Ωlam : Set X)]
        W1p.gradient (Wkp.lowerOrder 1 U) := by
      rw [hlow_res]
      exact W1p.gradient_restrictL_ae hle (Wkp.lowerOrder 1 U)
    filter_upwards [W1p.gradient_compL_ae e ENNReal.ofNat_ne_top hcov.differentiableOn
        hcov.injOn hcov.mapsTo hcov.norm_fderiv_le hcov.pos hcov.le_abs_det
        (Wkp.lowerOrder 1 Ures), hcov.ae_comp hgres] with x hx1 hx2
    rw [hx1, e.fderiv, he_adj, hx2, he_apply]
    rfl
  have hhess_ae : Wkp.iteratedGradient 1 w =ᵐ[volume.restrict (Ω : Set X)]
      fun x ↦ lam ^ 2 • Wkp.iteratedGradient 1 U (lam • x) := by
    filter_upwards [hw_hess, hcov.ae_comp (Wkp.iteratedGradient_restrictL_ae hle 1 U)]
      with x hx1 hx2
    rw [hx1, he_adj, he_coe, hx2, he_apply]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, sq]
  refine ⟨w, hval_ae, hgrad_ae, ?_, ?_, ?_⟩
  · have := lp_norm_sq_le_of_smul_ae (c := 1) hlam hsub (W1p.value (Wkp.lowerOrder 1 w))
      (W1p.value (Wkp.lowerOrder 1 U))
      (hval_ae.mono fun x hx ↦ by simpa only [one_smul] using hx)
    simpa only [one_pow, one_mul] using this
  · exact lp_norm_sq_le_of_smul_ae hlam hsub (W1p.gradient (Wkp.lowerOrder 1 w))
      (W1p.gradient (Wkp.lowerOrder 1 U)) hgrad_ae
  · have := lp_norm_sq_le_of_smul_ae hlam hsub (Wkp.iteratedGradient 1 w)
      (Wkp.iteratedGradient 1 U) hhess_ae
    simpa only [show (lam ^ 2) ^ 2 = lam ^ 4 by ring] using this

end DilationPullback

/-! ### Section 2: Compact interior `L²` convergence from dilated convergence -/

section DilatedCompactL2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every compact subset `K ⊆ Ω` is eventually contained in `lam k • Ω` whenever `lam k → 1`. -/
private theorem eventually_subset_smul_domain {Ω : Opens (WithLp 2 (ℝ × E))}
    {lam : ℕ → ℝ} (hlam_half : ∀ k, (1 / 2 : ℝ) ≤ lam k)
    (hlam_lt : ∀ k, lam k < 1) (hlam_lim : Tendsto lam atTop (𝓝 1))
    {K : Set (WithLp 2 (ℝ × E))} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∀ᶠ k in atTop, K ⊆ lam k • (Ω : Set (WithLp 2 (ℝ × E))) := by
  let X := WithLp 2 (ℝ × E)
  have hloc : ∀ x : K, ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ k ≥ N, Metric.ball (x : X) δ ⊆ lam k • (Ω : Set X) := fun x ↦ by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x.1 (hK_sub x.2)
    let δ : ℝ := ρ / 2
    have hδ : 0 < δ := half_pos hρ
    let M : ℝ := ‖(x : X)‖ + δ + 1
    have hM : 0 < M := by positivity
    let η : ℝ := min (1 / 2) (δ / (4 * M))
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hlam_lim.eventually (Ioi_mem_nhds (a := 1 - η) (by linarith)))
    refine ⟨δ, N, hδ, fun k hk y hy ↦ ?_⟩
    have hl_half : (1 / 2 : ℝ) ≤ lam k := hlam_half k
    have hl_pos : 0 < lam k := lt_of_lt_of_le (by norm_num) hl_half
    have hl_lt1 : lam k < 1 := hlam_lt k
    have hl_gt : 1 - η < lam k := hN k hk
    have hyx : ‖y - x.1‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
    have hy_norm : ‖y‖ ≤ M := by
      have htri : ‖y‖ ≤ ‖y - x.1‖ + ‖x.1‖ := by simpa using norm_add_le (y - x.1) x.1
      linarith
    have hscaled : (lam k)⁻¹ • y ∈ Metric.ball x.1 ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsplit : (lam k)⁻¹ • y - x.1 = ((lam k)⁻¹ - 1) • y + (y - x.1) := by
        rw [sub_smul, one_smul]; abel
      have hcoeff_nn : 0 ≤ (lam k)⁻¹ - 1 := by
        have h1 : 1 ≤ (lam k)⁻¹ := (one_le_inv₀ hl_pos).2 hl_lt1.le
        linarith
      have hcoeff_le : (lam k)⁻¹ - 1 ≤ 2 * η := by
        have h1 : (lam k)⁻¹ - 1 = (1 - lam k) / lam k := by field_simp [hl_pos.ne']
        rw [h1, div_le_iff₀ hl_pos]
        nlinarith [min_le_left (1 / 2 : ℝ) (δ / (4 * M))]
      have hηM : 2 * η * M ≤ δ / 2 := by
        have hη2 : η ≤ δ / (4 * M) := min_le_right _ _
        have h4M : η * (4 * M) ≤ δ := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).1 hη2
        linarith
      calc ‖(lam k)⁻¹ • y - x.1‖
          ≤ ‖((lam k)⁻¹ - 1) • y‖ + ‖y - x.1‖ := by rw [hsplit]; exact norm_add_le _ _
        _ = ((lam k)⁻¹ - 1) * ‖y‖ + ‖y - x.1‖ := by
            rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
        _ ≤ 2 * η * M + ‖y - x.1‖ := by
            nlinarith [norm_nonneg y, hcoeff_le, hy_norm]
        _ < ρ := by dsimp only [δ] at hηM hyx; linarith
    exact mem_smul_set.2 ⟨(lam k)⁻¹ • y, hball hscaled, smul_inv_smul₀ hl_pos.ne' y⟩
  choose δ N hδ hN using hloc
  have hcov : K ⊆ ⋃ x : K, Metric.ball (x : X) (δ x) := fun y hy ↦
    mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover (fun x : K ↦ Metric.ball (x : X) (δ x))
    (fun _ ↦ Metric.isOpen_ball) hcov
  refine eventually_atTop.2 ⟨s.sup N, fun k hk y hy ↦ ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hs hy)
  exact hN x k ((Finset.le_sup hx).trans hk) hyx

/-- `L²` continuity of radial dilations on a bounded convex Lipschitz domain containing `0`:
`∫_Ω (U(y) - U(lam k • y))² → 0` as `lam k → 1⁻`. -/
private theorem tendsto_integral_sub_smul_sq {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))))
    (h0 : (0 : WithLp 2 (ℝ × E)) ∈ (Ω : Set (WithLp 2 (ℝ × E))))
    {lam : ℕ → ℝ} (hlam_half : ∀ k, (1 / 2 : ℝ) ≤ lam k)
    (hlam_lt : ∀ k, lam k < 1) (hlam_lim : Tendsto lam atTop (𝓝 1))
    (U : W1p volume Ω 2) :
    Tendsto (fun k ↦ ∫ y in (Ω : Set (WithLp 2 (ℝ × E))),
        (W1p.value U y - W1p.value U (lam k • y)) ^ 2) atTop (𝓝 0) := by
  let X := WithLp 2 (ℝ × E)
  let d : ℕ := finrank ℝ X
  have hsmul_sub : ∀ k, lam k • (Ω : Set X) ⊆ (Ω : Set X) := fun k y hy ↦ by
    rcases mem_smul_set.1 hy with ⟨z, hz, rfl⟩
    have hlam0 : 0 ≤ lam k := by linarith [hlam_half k]
    have h1 : lam k • z = (1 - lam k) • (0 : X) + lam k • z := by simp
    rw [h1]
    exact hconv h0 hz (by linarith [hlam_lt k]) hlam0 (by ring)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Cpow : ℝ := 3 + 3 * (2 : ℝ) ^ d
  have hCpow : 0 < Cpow := by positivity
  let δ : ℝ := Real.sqrt (ε / (2 * Cpow))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hdense := W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ hb
  rw [Metric.denseRange_iff] at hdense
  obtain ⟨φ, hφ_dist⟩ := hdense U δ hδ
  let wφ : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hvalφ : W1p.value wφ =ᵐ[volume.restrict (Ω : Set X)] (φ : X → ℝ) :=
    W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
  have hval_diff_lt : ‖W1p.value U - W1p.value wφ‖ < δ := by
    have h1 : ‖W1p.value (U - wφ)‖ ≤ ‖U - wφ‖ := by
      have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (U - wφ)
      have hle : ‖W1p.value (U - wφ)‖ ^ 2 ≤ ‖U - wφ‖ ^ 2 := by
        nlinarith [sq_nonneg ‖W1p.gradient (U - wφ)‖]
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle
    have hval_sub : W1p.value (U - wφ) = W1p.value U - W1p.value wφ := by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    rw [← hval_sub]
    calc ‖W1p.value (U - wφ)‖ ≤ ‖U - wφ‖ := h1
      _ = dist U wφ := (dist_eq_norm U wφ).symm
      _ < δ := hφ_dist
  have hint_diff : IntegrableOn (fun y ↦ (W1p.value U y - φ y) ^ 2) (Ω : Set X) volume := by
    have hmem : MemLp (fun y ↦ W1p.value U y - φ y) 2 (volume.restrict (Ω : Set X)) :=
      ((Lp.memLp (W1p.value U)).sub (Lp.memLp (W1p.value wφ))).ae_eq
        (by filter_upwards [hvalφ] with y hy; rw [Pi.sub_apply, hy])
    exact hmem.integrable_sq
  have hI1 : ∫ y in (Ω : Set X), (W1p.value U y - φ y) ^ 2 =
      ‖W1p.value U - W1p.value wφ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.value U) (W1p.value wφ), hvalφ] with y h1 h2
    rw [h1, Pi.sub_apply, h2, RCLike.inner_apply, conj_trivial, sq]
  obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  have hmeas_lt : volume (Ω : Set X) < ⊤ := hb.measure_lt_top
  have hT2_lim : Tendsto (fun k ↦ ∫ y in (Ω : Set X), (φ y - φ (lam k • y)) ^ 2)
      atTop (𝓝 0) := by
    have h0_eq : (0 : ℝ) = ∫ _ in (Ω : Set X), (0 : ℝ) := (integral_zero _ _).symm
    rw [h0_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * max Mφ 0) ^ 2) ?_ ?_ ?_ ?_
    · intro k
      exact ((φ.continuous.sub (φ.continuous.comp (continuous_const_smul (lam k)))).pow
        2).aestronglyMeasurable
    · exact integrableOn_const hmeas_lt.ne
    · intro k
      refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |φ y| ≤ max Mφ 0 := (Real.norm_eq_abs _ ▸ hMφ y).trans (le_max_left _ _)
      have h2 : |φ (lam k • y)| ≤ max Mφ 0 :=
        (Real.norm_eq_abs _ ▸ hMφ (lam k • y)).trans (le_max_left _ _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
    · refine Eventually.of_forall fun y ↦ ?_
      have hpt : Tendsto (fun k ↦ φ (lam k • y)) atTop (𝓝 (φ y)) := by
        have hsm : Tendsto (fun k ↦ lam k • y) atTop (𝓝 ((1 : ℝ) • y)) :=
          hlam_lim.smul tendsto_const_nhds
        rw [one_smul] at hsm
        exact (φ.continuous.tendsto y).comp hsm
      simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0)] using
        ((tendsto_const_nhds (x := φ y)).sub hpt).pow 2
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hT2_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 6 by linarith)))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlam_pos : 0 < lam k := lt_of_lt_of_le (by norm_num) (hlam_half k)
  have hint_T2 : IntegrableOn (fun y ↦ (φ y - φ (lam k • y)) ^ 2) (Ω : Set X) volume := by
    refine (integrableOn_const hmeas_lt.ne (C := (2 * max Mφ 0) ^ 2)).mono'
      (((φ.continuous.sub (φ.continuous.comp (continuous_const_smul (lam k)))).pow
        2).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |φ y| ≤ max Mφ 0 := (Real.norm_eq_abs _ ▸ hMφ y).trans (le_max_left _ _)
    have h2 : |φ (lam k • y)| ≤ max Mφ 0 :=
      (Real.norm_eq_abs _ ▸ hMφ (lam k • y)).trans (le_max_left _ _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have hint_T3 : IntegrableOn (fun y ↦ (φ (lam k • y) - W1p.value U (lam k • y)) ^ 2)
      (Ω : Set X) volume := by
    have hsymm : IntegrableOn (fun x ↦ (φ x - W1p.value U x) ^ 2)
        (lam k • (Ω : Set X)) volume :=
      (hint_diff.mono_set (hsmul_sub k)).congr_fun (fun x _ ↦ by ring)
        (Ω.isOpen.smul₀ hlam_pos.ne').measurableSet
    exact integrableOn_comp_smul Ω.isOpen.measurableSet hlam_pos.ne' hsymm
  have hint_lhs : IntegrableOn (fun y ↦ (W1p.value U y - W1p.value U (lam k • y)) ^ 2)
      (Ω : Set X) volume := by
    have hmeas_sm : AEStronglyMeasurable (fun y ↦ W1p.value U (lam k • y))
        (volume.restrict (Ω : Set X)) :=
      aestronglyMeasurable_comp_smul Ω.isOpen.measurableSet hlam_pos.ne' (hsmul_sub k)
        (Lp.aestronglyMeasurable (W1p.value U))
    refine (((hint_diff.const_mul 3).add (hint_T2.const_mul 3)).add (hint_T3.const_mul 3)).mono'
      (((Lp.aestronglyMeasurable (W1p.value U)).sub hmeas_sm).pow 2)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (W1p.value U y - φ y - (φ y - φ (lam k • y))),
      sq_nonneg (W1p.value U y - φ y - (φ (lam k • y) - W1p.value U (lam k • y))),
      sq_nonneg (φ y - φ (lam k • y) - (φ (lam k • y) - W1p.value U (lam k • y)))]
  have hI3_le : ∫ y in (Ω : Set X), (φ (lam k • y) - W1p.value U (lam k • y)) ^ 2 ≤
      (2 : ℝ) ^ d * ‖W1p.value U - W1p.value wφ‖ ^ 2 := by
    have hch : ∫ y in (Ω : Set X), (φ (lam k • y) - W1p.value U (lam k • y)) ^ 2 =
        ((lam k) ^ d)⁻¹ * ∫ x in lam k • (Ω : Set X), (φ x - W1p.value U x) ^ 2 := by
      simpa only [smul_eq_mul] using Measure.setIntegral_comp_smul_of_pos volume
        (fun x ↦ (φ x - W1p.value U x) ^ 2) (Ω : Set X) hlam_pos
    have hinv_le : ((lam k) ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ (inv_nonneg.2 hlam_pos.le) ?_ d
      rw [inv_le_iff_one_le_mul₀ hlam_pos]
      linarith [hlam_half k]
    have hmono : ∫ x in lam k • (Ω : Set X), (φ x - W1p.value U x) ^ 2 ≤
        ∫ x in (Ω : Set X), (W1p.value U x - φ x) ^ 2 := by
      have heq : ∫ x in lam k • (Ω : Set X), (φ x - W1p.value U x) ^ 2 =
          ∫ x in lam k • (Ω : Set X), (W1p.value U x - φ x) ^ 2 :=
        setIntegral_congr_fun (Ω.isOpen.smul₀ hlam_pos.ne').measurableSet fun x _ ↦ by ring
      rw [heq]
      exact setIntegral_mono_set hint_diff (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (hsmul_sub k))
    rw [hch, ← hI1]
    exact mul_le_mul hinv_le hmono (setIntegral_nonneg (Ω.isOpen.smul₀ hlam_pos.ne').measurableSet
      fun _ _ ↦ sq_nonneg _) (by positivity)
  have htot : ∫ y in (Ω : Set X), (W1p.value U y - W1p.value U (lam k • y)) ^ 2 ≤
      3 * (∫ y in (Ω : Set X), (W1p.value U y - φ y) ^ 2) +
        3 * (∫ y in (Ω : Set X), (φ y - φ (lam k • y)) ^ 2) +
        3 * (∫ y in (Ω : Set X), (φ (lam k • y) - W1p.value U (lam k • y)) ^ 2) := by
    have h12 : IntegrableOn (fun y ↦ 3 * (W1p.value U y - φ y) ^ 2 +
        3 * (φ y - φ (lam k • y)) ^ 2) (Ω : Set X) volume :=
      (hint_diff.const_mul 3).add (hint_T2.const_mul 3)
    have h123 : IntegrableOn (fun y ↦ 3 * (W1p.value U y - φ y) ^ 2 +
        3 * (φ y - φ (lam k • y)) ^ 2 +
        3 * (φ (lam k • y) - W1p.value U (lam k • y)) ^ 2) (Ω : Set X) volume :=
      h12.add (hint_T3.const_mul 3)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_diff.const_mul 3) (hint_T2.const_mul 3),
      ← integral_add h12 (hint_T3.const_mul 3)]
    refine integral_mono hint_lhs h123 fun y ↦ ?_
    nlinarith [sq_nonneg (W1p.value U y - φ y - (φ y - φ (lam k • y))),
      sq_nonneg (W1p.value U y - φ y - (φ (lam k • y) - W1p.value U (lam k • y))),
      sq_nonneg (φ y - φ (lam k • y) - (φ (lam k • y) - W1p.value U (lam k • y)))]
  have hnonneg : 0 ≤ ∫ y in (Ω : Set X), (W1p.value U y - W1p.value U (lam k • y)) ^ 2 :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hδ2 : ‖W1p.value U - W1p.value wφ‖ ^ 2 < δ ^ 2 :=
    pow_lt_pow_left₀ hval_diff_lt (norm_nonneg _) (by norm_num)
  have hδ2_eq : δ ^ 2 = ε / (2 * Cpow) := Real.sq_sqrt (by positivity)
  have hT2_lt : ∫ y in (Ω : Set X), (φ y - φ (lam k • y)) ^ 2 < ε / 6 := hN k hk
  have hC_bound : Cpow * ‖W1p.value U - W1p.value wφ‖ ^ 2 < ε / 2 := by
    have := mul_lt_mul_of_pos_left hδ2 hCpow
    rw [hδ2_eq] at this
    have heq : Cpow * (ε / (2 * Cpow)) = ε / 2 := by field_simp [hCpow.ne']
    linarith
  have hcomb : 3 * ‖W1p.value U - W1p.value wφ‖ ^ 2 +
      3 * ((2 : ℝ) ^ d * ‖W1p.value U - W1p.value wφ‖ ^ 2) =
      Cpow * ‖W1p.value U - W1p.value wφ‖ ^ 2 := by
    dsimp only [Cpow]; ring
  linarith [htot, hI1, hI3_le, hT2_lt, hC_bound, hcomb]

/-- **Compact interior `L²` convergence from dilated convergence**: if `w k` agrees with
`u k ∘ (lam k • ·)` on `Ω` and `W1p.value (w k) → W1p.value U` in `L²(Ω)`, then `u k → U` in
`L²(K)` on every compact `K ⊆ Ω`. -/
theorem tendsto_compact_l2_of_dilated_tendsto
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))))
    (h0 : (0 : WithLp 2 (ℝ × E)) ∈ (Ω : Set (WithLp 2 (ℝ × E))))
    {Ωk : ℕ → Opens (WithLp 2 (ℝ × E))} {lam : ℕ → ℝ}
    (hlam_half : ∀ k, (1 / 2 : ℝ) ≤ lam k) (hlam_lt : ∀ k, lam k < 1)
    (hlam_lim : Tendsto lam atTop (𝓝 1))
    {u : ∀ k, W1p volume (Ωk k) 2} {w : ℕ → W1p volume Ω 2} {U : W1p volume Ω 2}
    (hw_val : ∀ k, W1p.value (w k) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ W1p.value (u k) (lam k • x))
    (hw_lim : Tendsto (fun k ↦ W1p.value (w k)) atTop (𝓝 (W1p.value U)))
    {K : Set (WithLp 2 (ℝ × E))} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ (Ω : Set (WithLp 2 (ℝ × E)))) :
    Tendsto (fun k ↦ ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2) atTop (𝓝 0) := by
  let X := WithLp 2 (ℝ × E)
  let d : ℕ := finrank ℝ X
  have hsmul_sub : ∀ k, lam k • (Ω : Set X) ⊆ (Ω : Set X) := fun k y hy ↦ by
    rcases mem_smul_set.1 hy with ⟨z, hz, rfl⟩
    have hlam0 : 0 ≤ lam k := by linarith [hlam_half k]
    have h1 : lam k • z = (1 - lam k) • (0 : X) + lam k • z := by simp
    rw [h1]
    exact hconv h0 hz (by linarith [hlam_lt k]) hlam0 (by ring)
  have hnorm_lim : Tendsto (fun k ↦ ‖W1p.value (w k) - W1p.value U‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖W1p.value (w k) - W1p.value U‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hw_lim
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using h1.pow 2
  have hdil_lim := tendsto_integral_sub_smul_sq hΩ hb hconv h0 hlam_half hlam_lt hlam_lim U
  have hmaj_lim : Tendsto (fun k ↦
      (lam k) ^ d * (2 * ‖W1p.value (w k) - W1p.value U‖ ^ 2 +
        2 * ∫ y in (Ω : Set X), (W1p.value U y - W1p.value U (lam k • y)) ^ 2))
      atTop (𝓝 0) := by
    have h1 := (hlam_lim.pow d).mul ((hnorm_lim.const_mul 2).add (hdil_lim.const_mul 2))
    simpa only [one_pow, mul_zero, add_zero] using h1
  refine squeeze_zero_norm' ?_ hmaj_lim
  filter_upwards [eventually_subset_smul_domain hlam_half hlam_lt hlam_lim hK_cpt hK_sub]
    with k hk_sub
  have hlam_pos : 0 < lam k := lt_of_lt_of_le (by norm_num) (hlam_half k)
  have hnonneg : 0 ≤ ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2 :=
    setIntegral_nonneg hK_cpt.measurableSet fun _ _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hnonneg]
  let K' : Set X := (lam k)⁻¹ • K
  have hK'_sub : K' ⊆ (Ω : Set X) := fun y hy ↦ by
    rcases mem_smul_set.1 hy with ⟨x, hxK, rfl⟩
    have hx_sm : x ∈ lam k • (Ω : Set X) := hk_sub hxK
    rwa [mem_smul_set_iff_inv_smul_mem₀ hlam_pos.ne'] at hx_sm
  have hK'_eq : lam k • K' = K := by
    ext x
    simp only [K', smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
  have hch : ∫ y in K', (W1p.value (u k) (lam k • y) - W1p.value U (lam k • y)) ^ 2 =
      ((lam k) ^ d)⁻¹ * ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2 := by
    have := Measure.setIntegral_comp_smul_of_pos volume
      (fun x ↦ (W1p.value (u k) x - W1p.value U x) ^ 2) K' hlam_pos
    simpa only [hK'_eq, smul_eq_mul] using this
  have hK_eq : ∫ x in K, (W1p.value (u k) x - W1p.value U x) ^ 2 =
      (lam k) ^ d * ∫ y in K', (W1p.value (u k) (lam k • y) - W1p.value U (lam k • y)) ^ 2 := by
    rw [hch, ← mul_assoc, mul_inv_cancel₀ (pow_pos hlam_pos d).ne', one_mul]
  rw [hK_eq]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam_pos.le d)
  have hrepl : ∫ y in K', (W1p.value (u k) (lam k • y) - W1p.value U (lam k • y)) ^ 2 =
      ∫ y in K', (W1p.value (w k) y - W1p.value U (lam k • y)) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [(hw_val k).filter_mono (ae_mono (Measure.restrict_mono hK'_sub le_rfl))]
      with y hy
    rw [hy]
  rw [hrepl]
  have hmeasU_sm : AEStronglyMeasurable (fun y ↦ W1p.value U (lam k • y))
      (volume.restrict (Ω : Set X)) :=
    aestronglyMeasurable_comp_smul Ω.isOpen.measurableSet hlam_pos.ne' (hsmul_sub k)
      (Lp.aestronglyMeasurable (W1p.value U))
  have hmemU : IntegrableOn (fun y ↦ (W1p.value U y) ^ 2) (Ω : Set X) volume :=
    (Lp.memLp (W1p.value U)).integrable_sq
  have hmemU_sm : IntegrableOn (fun y ↦ (W1p.value U (lam k • y)) ^ 2) (Ω : Set X) volume :=
    integrableOn_comp_smul Ω.isOpen.measurableSet hlam_pos.ne' (hmemU.mono_set (hsmul_sub k))
  have hint_a : IntegrableOn (fun y ↦ (W1p.value (w k) y - W1p.value U y) ^ 2)
      (Ω : Set X) volume :=
    ((Lp.memLp (W1p.value (w k))).sub (Lp.memLp (W1p.value U))).integrable_sq
  have hint_b : IntegrableOn (fun y ↦ (W1p.value U y - W1p.value U (lam k • y)) ^ 2)
      (Ω : Set X) volume := by
    refine ((hmemU.const_mul 2).add (hmemU_sm.const_mul 2)).mono'
      (((Lp.aestronglyMeasurable (W1p.value U)).sub hmeasU_sm).pow 2)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (W1p.value U y + W1p.value U (lam k • y))]
  have hint_K' : IntegrableOn (fun y ↦ (W1p.value (w k) y - W1p.value U (lam k • y)) ^ 2)
      K' volume := by
    have hmem_wk : IntegrableOn (fun y ↦ (W1p.value (w k) y) ^ 2) (Ω : Set X) volume :=
      (Lp.memLp (W1p.value (w k))).integrable_sq
    have hmem_on_Ω : IntegrableOn (fun y ↦ (W1p.value (w k) y - W1p.value U (lam k • y)) ^ 2)
        (Ω : Set X) volume := by
      refine ((hmem_wk.const_mul 2).add (hmemU_sm.const_mul 2)).mono'
        (((Lp.aestronglyMeasurable (W1p.value (w k))).sub hmeasU_sm).pow 2)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (W1p.value (w k) y + W1p.value U (lam k • y))]
    exact hmem_on_Ω.mono_set hK'_sub
  have hint_sum : IntegrableOn (fun y ↦
      2 * (W1p.value (w k) y - W1p.value U y) ^ 2 +
        2 * (W1p.value U y - W1p.value U (lam k • y)) ^ 2) (Ω : Set X) volume :=
    (hint_a.const_mul 2).add (hint_b.const_mul 2)
  have hnorm_eq : ‖W1p.value (w k) - W1p.value U‖ ^ 2 =
      ∫ y in (Ω : Set X), (W1p.value (w k) y - W1p.value U y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (W1p.value (w k)) (W1p.value U)] with y hy
    rw [hy, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
  rw [hnorm_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_a.const_mul 2) (hint_b.const_mul 2)]
  calc ∫ y in K', (W1p.value (w k) y - W1p.value U (lam k • y)) ^ 2
      ≤ ∫ y in K', (2 * (W1p.value (w k) y - W1p.value U y) ^ 2 +
          2 * (W1p.value U y - W1p.value U (lam k • y)) ^ 2) := by
        refine integral_mono hint_K' (hint_sum.mono_set hK'_sub) fun y ↦ ?_
        nlinarith [sq_nonneg ((W1p.value (w k) y - W1p.value U y) -
          (W1p.value U y - W1p.value U (lam k • y)))]
    _ ≤ ∫ y in (Ω : Set X), (2 * (W1p.value (w k) y - W1p.value U y) ^ 2 +
          2 * (W1p.value U y - W1p.value U (lam k • y)) ^ 2) :=
        setIntegral_mono_set hint_sum (Eventually.of_forall fun _ ↦ by positivity)
          (Eventually.of_forall hK'_sub)

end DilatedCompactL2

/-! ### Section 3: Limiting radial trace inequality and Robin coercivity -/

section LimitingTraceCoercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Limiting radial trace inequality** on a centered bounded convex Lipschitz domain
`B(0, r) ⊆ Ω₀ ⊆ B(0, R)`. -/
private theorem norm_frontierTrace_sq_le_of_convex_ball
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω₀ r R)
    (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {ε : ℝ} (hε : 0 < ε) (v : W1p volume Ω₀ 2) :
    (r / 2) * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
        (Metric.isBounded_ball.subset hsub) v‖ ^ 2 ≤
      ((finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) + R / ε) * ‖W1p.value v‖ ^ 2 +
        (R * ε) * ‖W1p.gradient v‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  let hΩk (k : ℕ) := (ex.isSmoothConvex k).isLipschitzDomainWith (L := 1) zero_lt_one
  let u : ∀ k, W1p volume (ex.domain k) 2 := fun k ↦ W1p.restrictL (ex.subsetDomain k) v
  have htr_lim : Tendsto (fun k ↦
      (r / 2) * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
          (ex.isSmoothConvex k).isBounded (u k)‖ ^ 2)
      atTop
      (𝓝 ((r / 2) * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
          (Metric.isBounded_ball.subset hsub) v‖ ^ 2)) := by
    have hsq_lim := ex.tendsto_integral_frontierTrace_sq hΩ₀_conv hball hsub hΩ₀ hΩk
      (u := u) (U := v) (B := ‖v‖) (norm_nonneg v)
      (fun k ↦ W1p.norm_restrictL_le (ex.subsetDomain k) v)
      (fun K hK_cpt hK_sub ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ex.eventually_subset_domain hK_cpt hK_sub] with k hk_sub
        have hzero : ∫ x in K, (W1p.value (u k) x - W1p.value v x) ^ 2 = ∫ _ in K, (0 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [(W1p.value_restrictL_ae (ex.subsetDomain k) v).filter_mono
            (ae_mono (Measure.restrict_mono hk_sub le_rfl))] with x hx
          rw [hx, sub_self, zero_pow (by norm_num)]
        rw [hzero, integral_zero])
    have heq_k : ∀ k, ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
        (ex.isSmoothConvex k).isBounded (u k)‖ ^ 2 =
        ∫ x in frontier (ex.domain k : Set X),
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
            (ex.isSmoothConvex k).isBounded (u k) x) ^ 2 ∂μHE[finrank ℝ E] := fun k ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    have heq_0 : ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
        (Metric.isBounded_ball.subset hsub) v‖ ^ 2 =
        ∫ x in frontier (Ω₀ : Set X),
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
            (Metric.isBounded_ball.subset hsub) v x) ^ 2 ∂μHE[finrank ℝ E] := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    rw [heq_0]
    exact (hsq_lim.congr fun k ↦ (heq_k k).symm).const_mul (r / 2)
  refine le_of_tendsto htr_lim (Eventually.of_forall fun k ↦ ?_)
  have hk := PaperLib.norm_frontierTrace_sq_le_of_isSmoothConvexDomain (ex.isSmoothConvex k)
    (hΩk k) hε (u k)
  have hval_le : ‖W1p.value (u k)‖ ^ 2 ≤ ‖W1p.value v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_value_restrictL_le_value (ex.subsetDomain k) v) 2
  have hgrad_le : ‖W1p.gradient (u k)‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_restrictL_le (ex.subsetDomain k) v) 2
  have hR_nn : 0 ≤ R := (ex.isSmoothConvex k).R_pos.le
  have hdim_nn : (0 : ℝ) ≤ (finrank ℝ X : ℝ) := Nat.cast_nonneg _
  calc (r / 2) * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top (hΩk k)
          (ex.isSmoothConvex k).isBounded (u k)‖ ^ 2
      ≤ ((finrank ℝ X : ℝ) + R / ε) * ‖W1p.value (u k)‖ ^ 2 +
          (R * ε) * ‖W1p.gradient (u k)‖ ^ 2 := hk
    _ ≤ ((finrank ℝ X : ℝ) + R / ε) * ‖W1p.value v‖ ^ 2 +
          (R * ε) * ‖W1p.gradient v‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hval_le (by positivity))
          (mul_le_mul_of_nonneg_left hgrad_le (by positivity))

/-- **Limiting shifted Robin coercivity** on a centered bounded convex Lipschitz domain
`B(0, r) ⊆ Ω₀ ⊆ B(0, R)`: for `Λ = robinShift E (r / 2) R σ`,
`(1 / 2) * ‖v‖² ≤ ‖∇v‖² + Λ * ‖v‖_{L²}² - σ * ‖Tr v‖²`. -/
theorem limit_robin_coercivity
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω₀ r R)
    (hr : 0 < r) (hR : r ≤ R)
    (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {L : ℝ≥0} (hΩ₀ : (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (σ : ℝ) (v : W1p volume Ω₀ 2) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      ‖W1p.gradient v‖ ^ 2 + robinShift E (r / 2) R σ * ‖W1p.value v‖ ^ 2 -
        σ * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
          (Metric.isBounded_ball.subset hsub) v‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hR0 : 0 < R := lt_of_lt_of_le hr hR
  let M : ℝ := max σ 0 + 1
  have hM : 0 < M := by dsimp only [M]; linarith [le_max_right σ 0]
  have hσM : σ ≤ M := by dsimp only [M]; linarith [le_max_left σ 0]
  let ε : ℝ := r' / (2 * R * M)
  have hε : 0 < ε := div_pos hr' (by positivity)
  have htr := norm_frontierTrace_sq_le_of_convex_ball ex hΩ₀_conv hball hsub hΩ₀ hε v
  have hM_tr : M * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
        (Metric.isBounded_ball.subset hsub) v‖ ^ 2 ≤
      (M / r') * ((finrank ℝ X : ℝ) + 2 * R ^ 2 * M / r') * ‖W1p.value v‖ ^ 2 +
        (1 / 2 : ℝ) * ‖W1p.gradient v‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left htr (div_nonneg hM.le hr'.le)
    have hLHS : (M / r') * (r' * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
          (Metric.isBounded_ball.subset hsub) v‖ ^ 2) =
        M * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
          (Metric.isBounded_ball.subset hsub) v‖ ^ 2 := by
      field_simp [hr'.ne']
    have hC1 : R / ε = 2 * R ^ 2 * M / r' := by
      dsimp only [ε]; field_simp [hr'.ne', hR0.ne', hM.ne']
    have hC2 : (M / r') * (R * ε) = 1 / 2 := by
      dsimp only [ε]; field_simp [hr'.ne', hR0.ne', hM.ne']
    calc M * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
            (Metric.isBounded_ball.subset hsub) v‖ ^ 2
        = (M / r') * (r' * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
            (Metric.isBounded_ball.subset hsub) v‖ ^ 2) := hLHS.symm
      _ ≤ (M / r') * (((finrank ℝ X : ℝ) + R / ε) * ‖W1p.value v‖ ^ 2 +
            (R * ε) * ‖W1p.gradient v‖ ^ 2) := hmul
      _ = (M / r') * ((finrank ℝ X : ℝ) + 2 * R ^ 2 * M / r') * ‖W1p.value v‖ ^ 2 +
            (1 / 2 : ℝ) * ‖W1p.gradient v‖ ^ 2 := by
          rw [mul_add, ← mul_assoc, hC1, ← mul_assoc, hC2]
  have hΛ : robinShift E r' R σ = 1 + (M / r') * ((finrank ℝ X : ℝ) + 2 * R ^ 2 * M / r') := by
    rw [robinShift_def]
  have hσ_le : σ * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
        (Metric.isBounded_ball.subset hsub) v‖ ^ 2 ≤
      M * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ₀
        (Metric.isBounded_ball.subset hsub) v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hσM (sq_nonneg _)
  have hnorm := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v
  dsimp only [r'] at hM_tr hΛ
  rw [hΛ, add_mul, one_mul]
  linarith [sq_nonneg ‖W1p.value v‖, hM_tr, hσ_le, hnorm]

end LimitingTraceCoercivity

/-! ### Section 4: Exhaustion inner-product and gradient limits -/

section ExhaustionLimits

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Dominated convergence for `L²` inner products restricted to an exhausting family
`ex.domain n`. -/
theorem tendsto_integral_restrict_domain_mul
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω₀ r R)
    (f g : Lp ℝ 2 (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E))))) :
    Tendsto (fun n ↦ ∫ x in (ex.domain n : Set (WithLp 2 (ℝ × E))), f x * g x)
      atTop (𝓝 (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), f x * g x)) := by
  have hrew : ∀ n, ∫ x in (ex.domain n : Set (WithLp 2 (ℝ × E))), f x * g x =
      ∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        (ex.domain n : Set (WithLp 2 (ℝ × E))).indicator (fun y ↦ f y * g y) x := fun n ↦ by
    rw [integral_indicator (ex.domain n).isOpen.measurableSet,
      Measure.restrict_restrict (ex.domain n).isOpen.measurableSet,
      inter_eq_self_of_subset_left (ex.subsetDomain n)]
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |f x * g x|) ?_ ?_ ?_ ?_
  · intro n
    exact ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)).indicator
      (ex.domain n).isOpen.measurableSet
  · exact ((Lp.memLp f).integrable_mul (Lp.memLp g)).abs
  · intro n
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ (ex.domain n : Set (WithLp 2 (ℝ × E)))
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, abs_zero]
      exact abs_nonneg _
  · filter_upwards [ae_restrict_mem Ω₀.isOpen.measurableSet] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ex.eventually_subset_domain isCompact_singleton
      (singleton_subset_iff.2 hx)] with n hn
    exact (indicator_of_mem (hn rfl) (fun y ↦ f y * g y)).symm

/-- Inner scaled part of the gradient limit:
`∫_{lam n • Ω₀} ⟪∇(u n) x, g x⟫_ℝ → ∫_{Ω₀} ⟪∇ u_lim x, g x⟫_ℝ`. -/
private theorem tendsto_inner_gradient_smul_part
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω₀ r R)
    (hmeas_lt : volume (Ω₀ : Set (WithLp 2 (ℝ × E))) < ⊤)
    {u : ∀ n, W1p volume (ex.domain n) 2} {w : ℕ → W1p volume Ω₀ 2} {u_lim : W1p volume Ω₀ 2}
    (hw_grad : ∀ n, W1p.gradient (w n) =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ ex.scale n • W1p.gradient (u n) (ex.scale n • x))
    (hw_lim : Tendsto w atTop (𝓝 u_lim))
    {g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hg_cont : Continuous g)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM_le : ∀ x, ‖g x‖ ≤ M) :
    Tendsto (fun n ↦ ∫ x in ex.scale n • (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient (u n) x, g x⟫_ℝ)
      atTop
      (𝓝 (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))), ⟪W1p.gradient u_lim x, g x⟫_ℝ)) := by
  let d : ℕ := finrank ℝ (WithLp 2 (ℝ × E))
  have hmemM : MemLp (fun _ : WithLp 2 (ℝ × E) ↦ M) 2
      (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))) := by
    have hΩ_ne : volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))
        (Ω₀ : Set (WithLp 2 (ℝ × E))) ≠ ⊤ := by
      rw [Measure.restrict_apply Ω₀.isOpen.measurableSet, inter_self]
      exact hmeas_lt.ne
    exact (memLp_indicator_const 2 Ω₀.isOpen.measurableSet.nullMeasurableSet M
      (Or.inr hΩ_ne)).ae_eq (by
        filter_upwards [ae_restrict_mem Ω₀.isOpen.measurableSet] with x hx
        exact indicator_of_mem hx _)
  have hgrad_lim : Tendsto (fun n ↦ ‖W1p.gradient (w n) - W1p.gradient u_lim‖)
      atTop (𝓝 0) := by
    have h1 := ((W1p.gradientL (mu := volume) (Omega := Ω₀) (p := 2)).continuous.tendsto
      u_lim).comp hw_lim
    rw [W1p.gradientL_apply] at h1
    exact tendsto_iff_norm_sub_tendsto_zero.1 (h1.congr fun n ↦ W1p.gradientL_apply (w n))
  have hA1_lim : Tendsto (fun n ↦
      ∫ y in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient (w n) y - W1p.gradient u_lim y, g (ex.scale n • y)⟫_ℝ)
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n ↦
        ‖W1p.gradient (w n) - W1p.gradient u_lim‖ *
          (M * Real.sqrt (volume (Ω₀ : Set (WithLp 2 (ℝ × E)))).toReal)) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        hgrad_lim.mul_const (M * Real.sqrt (volume (Ω₀ : Set (WithLp 2 (ℝ × E)))).toReal)
    refine squeeze_zero_norm (fun n ↦ ?_) hmaj
    have heq : ∫ y in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient (w n) y - W1p.gradient u_lim y, g (ex.scale n • y)⟫_ℝ =
        ∫ y in (Ω₀ : Set (WithLp 2 (ℝ × E))),
          ⟪(W1p.gradient (w n) - W1p.gradient u_lim) y, g (ex.scale n • y)⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.gradient (w n)) (W1p.gradient u_lim)] with y hy
      rw [hy, Pi.sub_apply]
    rw [heq]
    exact norm_setIntegral_inner_le Ω₀.isOpen.measurableSet Subset.rfl hmeas_lt
      (hg_cont.comp (continuous_const_smul (ex.scale n))).aestronglyMeasurable hM_nn
      (fun y ↦ hM_le _)
  have hA2_lim : Tendsto (fun n ↦
      ∫ y in (Ω₀ : Set (WithLp 2 (ℝ × E))), ⟪W1p.gradient u_lim y, g (ex.scale n • y)⟫_ℝ)
      atTop (𝓝 (∫ y in (Ω₀ : Set (WithLp 2 (ℝ × E))), ⟪W1p.gradient u_lim y, g y⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖W1p.gradient u_lim y‖ * M)
      ?_ ?_ ?_ ?_
    · intro n
      exact (Lp.aestronglyMeasurable (W1p.gradient u_lim)).inner
        (hg_cont.comp (continuous_const_smul (ex.scale n))).aestronglyMeasurable
    · exact (Lp.memLp (W1p.gradient u_lim)).norm.integrable_mul hmemM
    · intro n
      refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM_le _) (norm_nonneg _))
    · refine Eventually.of_forall fun y ↦ ?_
      have hsm : Tendsto (fun n ↦ ex.scale n • y) atTop (𝓝 ((1 : ℝ) • y)) :=
        ex.tendstoScale.smul tendsto_const_nhds
      rw [one_smul] at hsm
      exact tendsto_const_nhds.inner ((hg_cont.tendsto y).comp hsm)
  have hcoeff : Tendsto (fun n ↦ (ex.scale n) ^ d * (ex.scale n)⁻¹) atTop (𝓝 1) := by
    have := (ex.tendstoScale.pow d).mul (ex.tendstoScale.inv₀ one_ne_zero)
    simpa only [one_pow, inv_one, mul_one] using this
  have hprod := hcoeff.mul (hA1_lim.add hA2_lim)
  simp only [zero_add, one_mul] at hprod
  refine hprod.congr fun n ↦ ?_
  have hlam_pos : 0 < ex.scale n := lt_of_lt_of_le (by norm_num) (ex.halfLeScale n)
  have hch : ∫ y in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient (u n) (ex.scale n • y), g (ex.scale n • y)⟫_ℝ =
      ((ex.scale n) ^ d)⁻¹ * ∫ x in ex.scale n • (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient (u n) x, g x⟫_ℝ := by
    simpa only [smul_eq_mul] using Measure.setIntegral_comp_smul_of_pos volume
      (fun x ↦ ⟪W1p.gradient (u n) x, g x⟫_ℝ) (Ω₀ : Set (WithLp 2 (ℝ × E))) hlam_pos
  have hint1 : Integrable (fun y ↦
      ⟪W1p.gradient (w n) y - W1p.gradient u_lim y, g (ex.scale n • y)⟫_ℝ)
      (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))) := by
    have hint_rhs : Integrable (fun y ↦ ‖(W1p.gradient (w n) - W1p.gradient u_lim) y‖ * M)
        (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))) :=
      (Lp.memLp (W1p.gradient (w n) - W1p.gradient u_lim)).norm.integrable_mul hmemM
    refine hint_rhs.mono'
      (((Lp.aestronglyMeasurable (W1p.gradient (w n))).sub
        (Lp.aestronglyMeasurable (W1p.gradient u_lim))).inner
        (hg_cont.comp (continuous_const_smul (ex.scale n))).aestronglyMeasurable) ?_
    filter_upwards [Lp.coeFn_sub (W1p.gradient (w n)) (W1p.gradient u_lim)] with y hy
    rw [Real.norm_eq_abs, ← Pi.sub_apply, ← hy]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM_le _) (norm_nonneg _))
  have hint2 : Integrable (fun y ↦ ⟪W1p.gradient u_lim y, g (ex.scale n • y)⟫_ℝ)
      (volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))) := by
    refine ((Lp.memLp (W1p.gradient u_lim)).norm.integrable_mul hmemM).mono'
      ((Lp.aestronglyMeasurable (W1p.gradient u_lim)).inner
        (hg_cont.comp (continuous_const_smul (ex.scale n))).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM_le _) (norm_nonneg _))
  have hadd : (∫ y in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient (w n) y - W1p.gradient u_lim y, g (ex.scale n • y)⟫_ℝ) +
      (∫ y in (Ω₀ : Set (WithLp 2 (ℝ × E))), ⟪W1p.gradient u_lim y, g (ex.scale n • y)⟫_ℝ) =
      ex.scale n * ∫ y in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient (u n) (ex.scale n • y), g (ex.scale n • y)⟫_ℝ := by
    rw [← integral_add hint1 hint2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hw_grad n] with y hy
    rw [← inner_add_left, sub_add_cancel, hy, real_inner_smul_left]
  rw [hadd, hch]
  field_simp [hlam_pos.ne']

/-- Thin shell part of the gradient limit:
`∫_{ex.domain n \ lam n • Ω₀} ⟪∇(u n) x, g x⟫_ℝ → 0`. -/
private theorem tendsto_inner_gradient_diff_part
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω₀ r R)
    (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (h0 : (0 : WithLp 2 (ℝ × E)) ∈ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hmeas_lt : volume (Ω₀ : Set (WithLp 2 (ℝ × E))) < ⊤)
    {u : ∀ n, W1p volume (ex.domain n) 2} {B : ℝ} (hB_nn : 0 ≤ B)
    (hu_bd : ∀ n, ‖W1p.gradient (u n)‖ ≤ B)
    {g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hg_cont : Continuous g)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM_le : ∀ x, ‖g x‖ ≤ M) :
    Tendsto (fun n ↦ ∫ x in (ex.domain n : Set (WithLp 2 (ℝ × E))) \
        (ex.scale n • (Ω₀ : Set (WithLp 2 (ℝ × E)))), ⟪W1p.gradient (u n) x, g x⟫_ℝ)
      atTop (𝓝 0) := by
  let d : ℕ := finrank ℝ (WithLp 2 (ℝ × E))
  have hsmul_sub : ∀ n, ex.scale n • (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆
      (Ω₀ : Set (WithLp 2 (ℝ × E))) := fun n y hy ↦ by
    rcases mem_smul_set.1 hy with ⟨z, hz, rfl⟩
    have hlam0 : 0 ≤ ex.scale n := by linarith [ex.halfLeScale n]
    have h1 : ex.scale n • z = (1 - ex.scale n) • (0 : WithLp 2 (ℝ × E)) + ex.scale n • z := by
      simp
    rw [h1]
    exact hΩ₀_conv h0 hz (by linarith [ex.scaleLtOne n]) hlam0 (by ring)
  have hvol_lim : Tendsto (fun n ↦
      B * (M * Real.sqrt ((1 - (ex.scale n) ^ d) *
        (volume (Ω₀ : Set (WithLp 2 (ℝ × E)))).toReal))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (1 - (ex.scale n) ^ d) *
        (volume (Ω₀ : Set (WithLp 2 (ℝ × E)))).toReal) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (ex.tendstoScale.pow d)).mul_const
        (volume (Ω₀ : Set (WithLp 2 (ℝ × E)))).toReal
      simpa only [one_pow, sub_self, zero_mul] using this
    have h2 := h1.sqrt
    simp only [Real.sqrt_zero] at h2
    simpa only [mul_zero] using (h2.const_mul M).const_mul B
  refine squeeze_zero_norm (fun n ↦ ?_) hvol_lim
  have hlam_pos : 0 < ex.scale n := lt_of_lt_of_le (by norm_num) (ex.halfLeScale n)
  let S1 : Set (WithLp 2 (ℝ × E)) := ex.scale n • (Ω₀ : Set (WithLp 2 (ℝ × E)))
  let S2 : Set (WithLp 2 (ℝ × E)) := (ex.domain n : Set (WithLp 2 (ℝ × E))) \ S1
  have hS1_meas : MeasurableSet S1 := (Ω₀.isOpen.smul₀ hlam_pos.ne').measurableSet
  have hS2_meas : MeasurableSet S2 := (ex.domain n).isOpen.measurableSet.diff hS1_meas
  have hdom_lt : volume (ex.domain n : Set (WithLp 2 (ℝ × E))) < ⊤ :=
    (ex.isSmoothConvex n).isBounded.measure_lt_top
  have hcs := norm_setIntegral_inner_le hS2_meas (sdiff_subset : S2 ⊆ (ex.domain n : Set _))
    hdom_lt (g := W1p.gradient (u n)) hg_cont.aestronglyMeasurable hM_nn hM_le
  have hvol_le : (volume S2).toReal ≤
      (1 - (ex.scale n) ^ d) * (volume (Ω₀ : Set (WithLp 2 (ℝ × E)))).toReal := by
    have hdiff_lt : volume ((Ω₀ : Set (WithLp 2 (ℝ × E))) \ S1) ≠ ⊤ :=
      ne_top_of_le_ne_top hmeas_lt.ne (measure_mono sdiff_subset)
    have h1 : (volume S2).toReal ≤ (volume ((Ω₀ : Set (WithLp 2 (ℝ × E))) \ S1)).toReal :=
      ENNReal.toReal_mono hdiff_lt (measure_mono (sdiff_subset_sdiff_left (ex.subsetDomain n)))
    have hS1_vol : volume S1 =
        ENNReal.ofReal ((ex.scale n) ^ d) * volume (Ω₀ : Set (WithLp 2 (ℝ × E))) := by
      simpa only [S1] using
        Measure.addHaar_smul_of_nonneg volume hlam_pos.le (Ω₀ : Set (WithLp 2 (ℝ × E)))
    have hdiff_eq : volume ((Ω₀ : Set (WithLp 2 (ℝ × E))) \ S1) =
        volume (Ω₀ : Set (WithLp 2 (ℝ × E))) - volume S1 :=
      measure_sdiff (hsmul_sub n) hS1_meas.nullMeasurableSet
        (ne_top_of_le_ne_top hmeas_lt.ne (measure_mono (hsmul_sub n)))
    have htoReal : (volume ((Ω₀ : Set (WithLp 2 (ℝ × E))) \ S1)).toReal =
        (1 - (ex.scale n) ^ d) * (volume (Ω₀ : Set (WithLp 2 (ℝ × E)))).toReal := by
      rw [hdiff_eq, ENNReal.toReal_sub_of_le (measure_mono (hsmul_sub n)) hmeas_lt.ne,
        hS1_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hlam_pos.le d)]
      ring
    rwa [htoReal] at h1
  exact hcs.trans (mul_le_mul (hu_bd n)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvol_le) hM_nn)
    (mul_nonneg hM_nn (Real.sqrt_nonneg _)) hB_nn)

/-- Passing the gradient pairing `∫_{Ω_n} ⟪∇(u_n), ∇ψ⟫` to the limit `∫_{Ω₀} ⟪∇ u_lim, ∇ψ⟫`
from strong `W^{1,2}` convergence of the dilated pullbacks `w_n = u_n ∘ (λ_n • ·) → u_lim`. -/
theorem tendsto_inner_gradient_of_dilated
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {r R : ℝ} (ex : SmoothConvexExhaustion Ω₀ r R)
    (hΩ₀_conv : Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (h0 : (0 : WithLp 2 (ℝ × E)) ∈ (Ω₀ : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    {u : ∀ n, W1p volume (ex.domain n) 2} {w : ℕ → W1p volume Ω₀ 2} {u_lim : W1p volume Ω₀ 2}
    {B : ℝ} (hB_nn : 0 ≤ B) (hu_bd : ∀ n, ‖W1p.gradient (u n)‖ ≤ B)
    (hw_grad : ∀ n, W1p.gradient (w n) =ᵐ[volume.restrict (Ω₀ : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ ex.scale n • W1p.gradient (u n) (ex.scale n • x))
    (hw_lim : Tendsto w atTop (𝓝 u_lim))
    (ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    Tendsto (fun n ↦ ∫ x in (ex.domain n : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient (u n) x, gradient (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ)
      atTop
      (𝓝 (∫ x in (Ω₀ : Set (WithLp 2 (ℝ × E))),
        ⟪W1p.gradient u_lim x, gradient (ψ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ)) := by
  have hmeas_lt : volume (Ω₀ : Set (WithLp 2 (ℝ × E))) < ⊤ :=
    (Metric.isBounded_ball.subset hsub).measure_lt_top
  let gψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := gradient (ψ : WithLp 2 (ℝ × E) → ℝ)
  have hgψ_cont : Continuous gψ :=
    (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.continuous.comp
      (ψ.contDiff.continuous_fderiv (by simp))
  have hgψ_cpt : HasCompactSupport gψ := by
    refine HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact
      fun x hx ↦ ?_
    by_contra hnot
    have hzero : fderiv ℝ (ψ : WithLp 2 (ℝ × E) → ℝ) x = 0 := by
      have hnbhd : (ψ : WithLp 2 (ℝ × E) → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hnbhd.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    apply hx
    change (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm
      (fderiv ℝ (ψ : WithLp 2 (ℝ × E) → ℝ) x) = 0
    rw [hzero, map_zero]
  obtain ⟨Mg, hMg⟩ := hgψ_cpt.exists_bound_of_continuous hgψ_cont
  let M : ℝ := max Mg 0
  have hM_nn : 0 ≤ M := le_max_right Mg 0
  have hM_le : ∀ x, ‖gψ x‖ ≤ M := fun x ↦ (hMg x).trans (le_max_left _ _)
  have hS1 := tendsto_inner_gradient_smul_part ex hmeas_lt hw_grad hw_lim hgψ_cont hM_nn hM_le
  have hS2 := tendsto_inner_gradient_diff_part ex hΩ₀_conv h0 hmeas_lt hB_nn hu_bd hgψ_cont
    hM_nn hM_le
  have hsplit : ∀ n,
      (∫ x in (ex.domain n : Set (WithLp 2 (ℝ × E))), ⟪W1p.gradient (u n) x, gψ x⟫_ℝ) =
        (∫ x in ex.scale n • (Ω₀ : Set (WithLp 2 (ℝ × E))), ⟪W1p.gradient (u n) x, gψ x⟫_ℝ) +
        (∫ x in (ex.domain n : Set (WithLp 2 (ℝ × E))) \
          (ex.scale n • (Ω₀ : Set (WithLp 2 (ℝ × E)))), ⟪W1p.gradient (u n) x, gψ x⟫_ℝ) :=
    fun n ↦ by
      have hlam_pos : 0 < ex.scale n := lt_of_lt_of_le (by norm_num) (ex.halfLeScale n)
      have hS1_meas : MeasurableSet (ex.scale n • (Ω₀ : Set (WithLp 2 (ℝ × E)))) :=
        (Ω₀.isOpen.smul₀ hlam_pos.ne').measurableSet
      have hS2_meas : MeasurableSet ((ex.domain n : Set (WithLp 2 (ℝ × E))) \
          (ex.scale n • (Ω₀ : Set (WithLp 2 (ℝ × E))))) :=
        (ex.domain n).isOpen.measurableSet.diff hS1_meas
      have hdom_ne : volume.restrict (ex.domain n : Set (WithLp 2 (ℝ × E)))
          (ex.domain n : Set (WithLp 2 (ℝ × E))) ≠ ⊤ := by
        rw [Measure.restrict_apply (ex.domain n).isOpen.measurableSet, inter_self]
        exact (ex.isSmoothConvex n).isBounded.measure_lt_top.ne
      have hmemM : MemLp (fun _ : WithLp 2 (ℝ × E) ↦ M) 2
          (volume.restrict (ex.domain n : Set (WithLp 2 (ℝ × E)))) :=
        (memLp_indicator_const 2 (ex.domain n).isOpen.measurableSet.nullMeasurableSet M
          (Or.inr hdom_ne)).ae_eq (by
            filter_upwards [ae_restrict_mem (ex.domain n).isOpen.measurableSet] with x hx
            exact indicator_of_mem hx _)
      have hint_dom : IntegrableOn (fun x ↦ ⟪W1p.gradient (u n) x, gψ x⟫_ℝ)
          (ex.domain n : Set (WithLp 2 (ℝ × E))) volume := by
        refine ((Lp.memLp (W1p.gradient (u n))).norm.integrable_mul hmemM).mono'
          ((Lp.aestronglyMeasurable (W1p.gradient (u n))).inner hgψ_cont.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hM_le x) (norm_nonneg _))
      have hunion := setIntegral_union disjoint_sdiff_self_right hS2_meas
        (hint_dom.mono_set (ex.smulSubset n)) (hint_dom.mono_set sdiff_subset)
      rw [union_sdiff_cancel (ex.smulSubset n)] at hunion
      exact hunion
  simpa only [add_zero] using (hS1.add hS2).congr fun n ↦ (hsplit n).symm

end ExhaustionLimits

end TauCeti
