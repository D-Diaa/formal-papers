/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.ConstantSpeed
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Gołab's Theorem for Images of Lipschitz Paths

This module formalizes Gołab's lower semicontinuity theorem for one-dimensional Euclidean
Hausdorff measure along uniformly convergent sequences of uniformly Lipschitz curves in
finite-dimensional real inner product spaces:
1. Lower semicontinuity of the optimal Lipschitz constant under pointwise convergence.
2. Local unit-speed arc approximation at $\mathcal{H}^1$-almost every point of the trace of a
   Lipschitz curve via arclength reparameterization (`naturalParameterization`).
3. Gołab's theorem for images of finite unions of closed and relatively open subintervals,
   proved via weak compactness (Prokhorov), Portmanteau's closed-set bound, tangential
   projection with the intermediate value theorem, and the Hausdorff upper-density comparison.
4. Gołab's theorem for images of arbitrary Lebesgue-measurable subsets of a compact interval,
   via outer regularity of Lebesgue measure and rational open-interval exhaustion.
5. A concrete polygonal sawtooth witness in `EuclideanSpace ℝ (Fin 2)` exhibiting strict
   inequality $1 < \sqrt{2}$ in Gołab's theorem.

## Main declarations

- `MeasureTheory.eLipschitzOnConst`, `MeasureTheory.eLipschitzOnConst_le_iff`,
  `MeasureTheory.lipschitzOnWith_toNNReal_eLipschitzOnConst`,
  `MeasureTheory.eLipschitzOnConst_le_liminf`, `MeasureTheory.edist_le_liminf_mul_edist`,
  `MeasureTheory.lipschitzOnWith_liminf`, `MeasureTheory.lipschitzOnWith_of_tendsto`:
  optimal extended Lipschitz constant on a set and its lower semicontinuity under pointwise limits.
- `MeasureTheory.exists_localUnitSpeedArc_ae`: local unit-speed arclength approximation at
  `μHE[1]`-almost every image point of a Lipschitz curve.
- `MeasureTheory.hausdorffMeasure_image_biUnion_Icc_le_liminf`,
  `MeasureTheory.hausdorffMeasure_image_biUnion_relOpen_le_liminf`: Gołab's lower semicontinuity
  theorem for finite unions of closed or relatively open intervals.
- `MeasureTheory.hausdorffMeasure_image_le_liminf_of_tendstoUniformlyOn`: Gołab's theorem for
  images of arbitrary Lebesgue-measurable subsets of a compact interval.
- `MeasureTheory.sawtoothCurve`, `MeasureTheory.sawtoothCurve_lipschitzOnWith`,
  `MeasureTheory.tendstoUniformlyOn_sawtoothCurve`,
  `MeasureTheory.hausdorffMeasure_image_sawtoothCurve`,
  `MeasureTheory.hausdorffMeasure_image_sawtoothCurve_strict_lt`: polygonal sawtooth witness in
  `EuclideanSpace ℝ (Fin 2)` exhibiting strict inequality in Gołab's theorem.
-/

public section

open Filter Function Metric MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace MeasureTheory

/-! ### Part 1: Lower Semicontinuity of the Lipschitz Constant -/

section LipschitzLsc

variable {α X : Type*} [PseudoMetricSpace α] [PseudoMetricSpace X]

/-- The optimal extended Lipschitz constant of a map `γ : α → X` on a set `s ⊆ α`, defined as
the infimum of all `K : ℝ≥0` such that `LipschitzOnWith K γ s`. -/
noncomputable def eLipschitzOnConst (γ : α → X) (s : Set α) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : LipschitzOnWith K γ s), (K : ℝ≥0∞)

/-- The optimal extended Lipschitz constant on `s` is at most `K` if and only if `γ` is
`K`-Lipschitz on `s`. -/
@[simp]
theorem eLipschitzOnConst_le_iff {γ : α → X} {s : Set α} {K : ℝ≥0} :
    eLipschitzOnConst γ s ≤ (K : ℝ≥0∞) ↔ LipschitzOnWith K γ s := by
  refine ⟨fun h t₁ ht₁ t₂ ht₂ ↦ ?_, fun h ↦ iInf₂_le K h⟩
  have hlt : eLipschitzOnConst γ s < ⊤ := h.trans_lt ENNReal.coe_lt_top
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ≥0, LipschitzOnWith K₀ γ s := by
    by_contra hno
    push Not at hno
    have htop : eLipschitzOnConst γ s = ⊤ := by
      simp [eLipschitzOnConst, hno]
    exact hlt.ne htop
  by_cases hd : edist t₁ t₂ = 0
  · have h0 := hK₀ ht₁ ht₂
    rw [hd, mul_zero] at h0
    simpa [hd] using h0
  · have hdiv : edist (γ t₁) (γ t₂) / edist t₁ t₂ ≤ eLipschitzOnConst γ s := by
      refine le_iInf₂ fun K' hK' ↦ ?_
      rw [ENNReal.div_le_iff hd (edist_ne_top t₁ t₂)]
      exact hK' ht₁ ht₂
    have hle := hdiv.trans h
    rwa [ENNReal.div_le_iff hd (edist_ne_top t₁ t₂)] at hle

/-- If `eLipschitzOnConst γ s ≠ ⊤`, then `γ` is Lipschitz on `s` with constant
`(eLipschitzOnConst γ s).toNNReal`. -/
theorem lipschitzOnWith_toNNReal_eLipschitzOnConst {γ : α → X} {s : Set α}
    (hfin : eLipschitzOnConst γ s ≠ ⊤) :
    LipschitzOnWith (eLipschitzOnConst γ s).toNNReal γ s := by
  rw [← eLipschitzOnConst_le_iff, ENNReal.coe_toNNReal hfin]

/-- Pointwise limits of sequences of maps with Lipschitz constants `K j` satisfy the extended
distance bound with constant `liminf_j K j`. -/
theorem edist_le_liminf_mul_edist {γs : ℕ → α → X} {γ : α → X} {K : ℕ → ℝ≥0} {s : Set α}
    (hK : ∀ j, LipschitzOnWith (K j) (γs j) s)
    (htend : ∀ t ∈ s, Tendsto (fun j ↦ γs j t) atTop (𝓝 (γ t)))
    {t₁ t₂ : α} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    edist (γ t₁) (γ t₂) ≤ (liminf (fun j ↦ (K j : ℝ≥0∞)) atTop) * edist t₁ t₂ := by
  have hed : Tendsto (fun j ↦ edist (γs j t₁) (γs j t₂)) atTop (𝓝 (edist (γ t₁) (γ t₂))) :=
    (htend t₁ ht₁).edist (htend t₂ ht₂)
  calc edist (γ t₁) (γ t₂)
      = liminf (fun j ↦ edist (γs j t₁) (γs j t₂)) atTop := hed.liminf_eq.symm
    _ ≤ liminf (fun j ↦ (K j : ℝ≥0∞) * edist t₁ t₂) atTop :=
        liminf_le_liminf (Eventually.of_forall fun j ↦ hK j ht₁ ht₂)
    _ = (liminf (fun j ↦ (K j : ℝ≥0∞)) atTop) * edist t₁ t₂ := by
        rw [ENNReal.liminf_mul_const_of_ne_top (edist_ne_top t₁ t₂), mul_comm]

/-- If `γs j` is `K j`-Lipschitz on `s`, converges pointwise to `γ` on `s`, and
`liminf_j K j ≠ ⊤`, then `γ` is `(liminf_j K j).toNNReal`-Lipschitz on `s`. -/
theorem lipschitzOnWith_liminf {γs : ℕ → α → X} {γ : α → X} {K : ℕ → ℝ≥0} {s : Set α}
    (hK : ∀ j, LipschitzOnWith (K j) (γs j) s)
    (htend : ∀ t ∈ s, Tendsto (fun j ↦ γs j t) atTop (𝓝 (γ t)))
    (hfin : liminf (fun j ↦ (K j : ℝ≥0∞)) atTop ≠ ⊤) :
    LipschitzOnWith (liminf (fun j ↦ (K j : ℝ≥0∞)) atTop).toNNReal γ s := by
  intro t₁ ht₁ t₂ ht₂
  rw [ENNReal.coe_toNNReal hfin]
  exact edist_le_liminf_mul_edist hK htend ht₁ ht₂

/-- Lower semicontinuity of the optimal extended Lipschitz constant under pointwise convergence. -/
theorem eLipschitzOnConst_le_liminf {γs : ℕ → α → X} {γ : α → X} {s : Set α}
    (htend : ∀ t ∈ s, Tendsto (fun j ↦ γs j t) atTop (𝓝 (γ t))) :
    eLipschitzOnConst γ s ≤ liminf (fun j ↦ eLipschitzOnConst (γs j) s) atTop := by
  set L := liminf (fun j ↦ eLipschitzOnConst (γs j) s) atTop
  by_cases hL : L = ⊤
  · simp [hL]
  rw [← ENNReal.coe_toNNReal hL, eLipschitzOnConst_le_iff]
  intro t₁ ht₁ t₂ ht₂
  rw [ENNReal.coe_toNNReal hL]
  have hed : Tendsto (fun j ↦ edist (γs j t₁) (γs j t₂)) atTop (𝓝 (edist (γ t₁) (γ t₂))) :=
    (htend t₁ ht₁).edist (htend t₂ ht₂)
  by_cases hd : edist t₁ t₂ = 0
  · have hfreq : ∃ᶠ j in atTop, eLipschitzOnConst (γs j) s < ⊤ :=
      frequently_lt_of_liminf_lt (f := atTop) (h := lt_top_iff_ne_top.2 hL)
    have hzero : ∃ᶠ j in atTop, edist (γs j t₁) (γs j t₂) ≤ 0 := by
      refine hfreq.mono fun j hj ↦ ?_
      have hlip := lipschitzOnWith_toNNReal_eLipschitzOnConst hj.ne
      have h0 := hlip ht₁ ht₂
      simpa [hd] using h0
    have hle : edist (γ t₁) (γ t₂) ≤ 0 :=
      hed.liminf_eq.symm.le.trans (liminf_le_of_frequently_le hzero)
    simpa [hd] using hle
  · calc edist (γ t₁) (γ t₂)
        = liminf (fun j ↦ edist (γs j t₁) (γs j t₂)) atTop := hed.liminf_eq.symm
      _ ≤ liminf (fun j ↦ eLipschitzOnConst (γs j) s * edist t₁ t₂) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)
          by_cases hj : eLipschitzOnConst (γs j) s = ⊤
          · simp [hj, ENNReal.top_mul hd]
          · simpa [ENNReal.coe_toNNReal hj] using
              lipschitzOnWith_toNNReal_eLipschitzOnConst hj ht₁ ht₂
      _ = L * edist t₁ t₂ := by
          rw [ENNReal.liminf_mul_const_of_ne_top (edist_ne_top t₁ t₂), mul_comm]

/-- A pointwise limit of uniformly `C`-Lipschitz maps on `s` is `C`-Lipschitz on `s`. -/
theorem lipschitzOnWith_of_tendsto {γs : ℕ → α → X} {γ : α → X} {C : ℝ≥0} {s : Set α}
    (hC : ∀ j, LipschitzOnWith C (γs j) s)
    (htend : ∀ t ∈ s, Tendsto (fun j ↦ γs j t) atTop (𝓝 (γ t))) :
    LipschitzOnWith C γ s := by
  intro t₁ ht₁ t₂ ht₂
  have h := edist_le_liminf_mul_edist (K := fun _ ↦ C) hC htend ht₁ ht₂
  simpa using h

end LipschitzLsc

/-! ### Part 2: Local Unit-Speed Arc Approximation -/

section LocalUnitSpeedArc

/-- A Lipschitz curve on a compact interval `[a, b]` has bounded variation on `[a, b]`. -/
private lemma lipschitzOnWith_boundedVariationOn_Icc {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {a b : ℝ} {C : ℝ≥0} (hγ : LipschitzOnWith C γ (Icc a b)) :
    BoundedVariationOn γ (Icc a b) := by
  have hid : BoundedVariationOn (id : ℝ → ℝ) (Icc a b) :=
    monotoneOn_id.boundedVariationOn (C := max |a| |b|) fun t ht ↦
      abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans ht.1),
        ht.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  simpa only [Function.comp_id] using hγ.comp_boundedVariationOn (mapsTo_id _) hid

/-- A `K`-Lipschitz curve on `s ⊆ ℝ` satisfies `μHE[1] (γ '' s) ≤ K * volume s`. -/
private lemma euclideanHausdorffMeasure_one_image_le_mul_volume {X : Type*}
    [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {γ : ℝ → X} {s : Set ℝ} {K : ℝ≥0} (hγ : LipschitzOnWith K γ s) :
    μHE[1] (γ '' s) ≤ (K : ℝ≥0∞) * volume s :=
  calc μHE[1] (γ '' s) ≤ (K : ℝ≥0∞) ^ 1 * μHE[1] s := hγ.euclideanHausdorffMeasure_image_le 1
    _ = (K : ℝ≥0∞) * volume s := by
      rw [pow_one, Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real]

/-- For a Lipschitz curve `γ : ℝ → E` on `[a, b]` with `a ≤ b` into a finite-dimensional real
normed space, the arclength parameterization `η = naturalParameterization γ (Icc a b) a` is
differentiable with unit-norm derivative at `μHE[1]`-almost every image point of `γ` on `[a, b]`. -/
private lemma euclideanHausdorffMeasure_diff_goodArclength_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b) {C : ℝ≥0} (hγ : LipschitzOnWith C γ (Icc a b)) :
    let L := (eVariationOn γ (Icc a b)).toReal
    let η := naturalParameterization γ (Icc a b) a
    let G := {u ∈ Ioo 0 L | DifferentiableAt ℝ η u ∧ ‖deriv η u‖ = 1}
    η '' G ⊆ γ '' Icc a b ∧ μHE[1] ((γ '' Icc a b) \ (η '' G)) = 0 := by
  intro L η G
  have hbv : BoundedVariationOn γ (Icc a b) := lipschitzOnWith_boundedVariationOn_Icc hγ
  have hcont : ContinuousOn γ (Icc a b) := hγ.continuousOn
  have himg : η '' Icc 0 L = γ '' Icc a b := hbv.image_naturalParameterization_Icc hcont hab
  have hunit : HasUnitSpeedOn η (Icc 0 L) := hbv.hasUnitSpeedOn_naturalParameterization hcont hab
  have hlip : LipschitzOnWith 1 η (Icc 0 L) := hunit.lipschitzOnWith
  have hsub : η '' G ⊆ γ '' Icc a b := himg ▸ image_mono fun _ hu ↦ Ioo_subset_Icc_self hu.1
  refine ⟨hsub, ?_⟩
  have hdiff_sub : (γ '' Icc a b) \ (η '' G) ⊆ η '' (Icc 0 L \ G) := by
    rw [← himg]
    rintro _ ⟨⟨u, hu, rfl⟩, hnot⟩
    exact ⟨u, ⟨hu, fun huG ↦ hnot ⟨u, huG, rfl⟩⟩, rfl⟩
  have hae : ∀ᵐ u ∂volume.restrict (Icc 0 L), DifferentiableAt ℝ η u ∧ ‖deriv η u‖ = 1 := by
    have hunit' : HasConstantSpeedOnWith η (uIcc 0 L) 1 := by
      rwa [uIcc_of_le ENNReal.toReal_nonneg]
    have h' := hunit'.ae_norm_deriv_eq
    rwa [uIcc_of_le ENNReal.toReal_nonneg] at h'
  have hvol_bad : volume (Icc 0 L \ G) = 0 := by
    have hsplit : Icc 0 L \ G ⊆ ({0, L} : Set ℝ) ∪
        {u ∈ Icc 0 L | ¬ (DifferentiableAt ℝ η u ∧ ‖deriv η u‖ = 1)} := by
      intro u hu
      by_cases h0 : u = 0
      · exact Or.inl (Or.inl h0)
      by_cases hL : u = L
      · exact Or.inl (Or.inr hL)
      refine Or.inr ⟨hu.1, fun hgood ↦ hu.2 ⟨⟨lt_of_le_of_ne hu.1.1 (Ne.symm h0),
        lt_of_le_of_ne hu.1.2 hL⟩, hgood⟩⟩
    have hpair : volume ({0, L} : Set ℝ) = 0 :=
      ((finite_singleton L).insert 0).measure_zero volume
    refine measure_mono_null hsplit (measure_union_null hpair ?_)
    have hmeas : volume.restrict (Icc 0 L) {u | ¬ (DifferentiableAt ℝ η u ∧ ‖deriv η u‖ = 1)} = 0 :=
      ae_iff.1 hae
    rwa [Measure.restrict_apply' measurableSet_Icc, inter_comm] at hmeas
  refine measure_mono_null hdiff_sub ?_
  have hle := euclideanHausdorffMeasure_one_image_le_mul_volume (hlip.mono (sdiff_subset (t := G)))
  exact nonpos_iff_eq_zero.1 (hle.trans_eq (by rw [hvol_bad, mul_zero]))

/-- **Local unit-speed arc approximation.** Let `γ : ℝ → E` be Lipschitz on `[a, b]` into a
finite-dimensional real normed space. Then for `μHE[1]`-almost every `x ∈ γ '' Icc a b`, there
exist `δ > 0` and a `1`-Lipschitz curve `ϱ : ℝ → E` mapping `[-δ, δ]` into `γ '' Icc a b` with
unit speed almost everywhere on `[-δ, δ]`, differentiable at `0` with `‖deriv ϱ 0‖ = 1` and
`ϱ 0 = x`, and satisfying the local lower bi-Lipschitz estimate
`|t₁ - t₂| - r * ε ≤ ‖ϱ t₁ - ϱ t₂‖` on `[-r, r]` for arbitrarily small `r ∈ (0, δ]`. -/
theorem exists_localUnitSpeedArc_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {γ : ℝ → E} {a b : ℝ} {C : ℝ≥0} (hγ : LipschitzOnWith C γ (Icc a b)) :
    ∀ᵐ x ∂μHE[1].restrict (γ '' Icc a b),
      ∃ (δ : ℝ) (ϱ : ℝ → E), 0 < δ ∧ MapsTo ϱ (Icc (-δ) δ) (γ '' Icc a b) ∧
        LipschitzOnWith 1 ϱ (Icc (-δ) δ) ∧
        (∀ᵐ t ∂volume.restrict (Icc (-δ) δ), ‖deriv ϱ t‖ = 1) ∧
        DifferentiableAt ℝ ϱ 0 ∧ ‖deriv ϱ 0‖ = 1 ∧ ϱ 0 = x ∧
        ∀ ε > 0, ∃ r ∈ Ioc 0 δ,
          ∀ t₁ ∈ Icc (-r) r, ∀ t₂ ∈ Icc (-r) r, |t₁ - t₂| - r * ε ≤ ‖ϱ t₁ - ϱ t₂‖ := by
  rcases le_or_gt a b with hab | hba
  swap
  · simp [Icc_eq_empty_of_lt hba]
  set L := (eVariationOn γ (Icc a b)).toReal
  set η := naturalParameterization γ (Icc a b) a
  set G := {u ∈ Ioo 0 L | DifferentiableAt ℝ η u ∧ ‖deriv η u‖ = 1}
  have hbv : BoundedVariationOn γ (Icc a b) := lipschitzOnWith_boundedVariationOn_Icc hγ
  have hcont : ContinuousOn γ (Icc a b) := hγ.continuousOn
  have himg : η '' Icc 0 L = γ '' Icc a b := hbv.image_naturalParameterization_Icc hcont hab
  have hunit : HasUnitSpeedOn η (Icc 0 L) := hbv.hasUnitSpeedOn_naturalParameterization hcont hab
  have hlip : LipschitzOnWith 1 η (Icc 0 L) := hunit.lipschitzOnWith
  have hgood := euclideanHausdorffMeasure_diff_goodArclength_eq_zero hab hγ
  have hmeas_img : MeasurableSet (γ '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont).isClosed.measurableSet
  rw [ae_restrict_iff' hmeas_img]
  have hae_mem : ∀ᵐ x ∂μHE[1], x ∈ γ '' Icc a b → x ∈ η '' G := by
    rw [ae_iff]
    refine measure_mono_null ?_ hgood.2
    intro x hx
    push Not at hx
    exact hx
  filter_upwards [hae_mem] with x hx_imp hx_mem
  obtain ⟨u₀, ⟨hu₀_Ioo, hu₀_diff, hu₀_norm⟩, rfl⟩ := hx_imp hx_mem
  set δ := min u₀ (L - u₀)
  have hδ : 0 < δ := lt_min hu₀_Ioo.1 (sub_pos.2 hu₀_Ioo.2)
  set ϱ : ℝ → E := fun t ↦ η (u₀ + t)
  have hshift_maps : MapsTo (fun t ↦ u₀ + t) (Icc (-δ) δ) (Icc 0 L) := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left u₀ (L - u₀)], by linarith [ht.2, min_le_right u₀ (L - u₀)]⟩
  have hϱ_maps : MapsTo ϱ (Icc (-δ) δ) (γ '' Icc a b) := by
    intro t ht
    rw [← himg]
    exact ⟨u₀ + t, hshift_maps ht, rfl⟩
  have hϱ_lip : LipschitzOnWith 1 ϱ (Icc (-δ) δ) := by
    intro t₁ ht₁ t₂ ht₂
    have h1 := hlip (hshift_maps ht₁) (hshift_maps ht₂)
    simpa [ϱ, edist_dist] using h1
  have hϱ_ae : ∀ᵐ t ∂volume.restrict (Icc (-δ) δ), ‖deriv ϱ t‖ = 1 := by
    have hunit' : HasConstantSpeedOnWith η (uIcc 0 L) 1 := by
      rwa [uIcc_of_le ENNReal.toReal_nonneg]
    have hη_ae : ∀ᵐ u ∂volume.restrict (Icc 0 L), DifferentiableAt ℝ η u ∧ ‖deriv η u‖ = 1 := by
      have h' := hunit'.ae_norm_deriv_eq
      rwa [uIcc_of_le ENNReal.toReal_nonneg] at h'
    rw [ae_restrict_iff' measurableSet_Icc] at hη_ae ⊢
    have hmp := measurePreserving_add_left volume u₀
    have hpull := hmp.quasiMeasurePreserving.ae hη_ae
    filter_upwards [hpull] with t ht htI
    have hgood_t := ht (hshift_maps htI)
    have hderiv : deriv ϱ t = deriv η (u₀ + t) := by
      have hhd : HasDerivAt ϱ (deriv η (u₀ + t)) t := by
        simpa [ϱ, Function.comp_def, one_smul] using
          hgood_t.1.hasDerivAt.scomp t ((hasDerivAt_id t).const_add u₀)
      exact hhd.deriv
    rw [hderiv, hgood_t.2]
  have hϱ_hasDeriv : HasDerivAt ϱ (deriv η u₀) 0 := by
    have h0 : HasDerivAt η (deriv η u₀) (u₀ + 0) := by simpa [add_zero] using hu₀_diff.hasDerivAt
    simpa [ϱ, Function.comp_def, one_smul] using
      h0.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add u₀)
  have hϱ_diff0 : DifferentiableAt ℝ ϱ 0 := hϱ_hasDeriv.differentiableAt
  have hϱ_norm0 : ‖deriv ϱ 0‖ = 1 := by rw [hϱ_hasDeriv.deriv, hu₀_norm]
  have hϱ_zero : ϱ 0 = η u₀ := by simp [ϱ]
  refine ⟨δ, ϱ, hδ, hϱ_maps, hϱ_lip, hϱ_ae, hϱ_diff0, hϱ_norm0, hϱ_zero, fun ε hε ↦ ?_⟩
  have hlo := (hasDerivAt_iff_isLittleO.1 hϱ_hasDeriv).bound (half_pos hε)
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨r₀, hr₀, hr₀_bound⟩ := hlo
  set r := min δ (r₀ / 2)
  have hr_pos : 0 < r := lt_min hδ (half_pos hr₀)
  refine ⟨r, ⟨hr_pos, min_le_left _ _⟩, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hbound (t : ℝ) (ht : t ∈ Icc (-r) r) :
      ‖ϱ t - ϱ 0 - t • deriv η u₀‖ ≤ (ε / 2) * |t| := by
    have ht_lt : dist t 0 < r₀ := by
      rw [Real.dist_eq, sub_zero]
      have habs : |t| ≤ r := abs_le.2 ht
      exact habs.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀))
    simpa [sub_zero, Real.norm_eq_abs] using hr₀_bound ht_lt
  have h1 := hbound t₁ ht₁
  have h2 := hbound t₂ ht₂
  set e₁ := ϱ t₁ - ϱ 0 - t₁ • deriv η u₀
  set e₂ := ϱ t₂ - ϱ 0 - t₂ • deriv η u₀
  have hdecomp : (t₁ - t₂) • deriv η u₀ = (ϱ t₁ - ϱ t₂) - (e₁ - e₂) := by
    simp only [e₁, e₂, sub_smul]
    abel
  have hnorm_lin : ‖(t₁ - t₂) • deriv η u₀‖ = |t₁ - t₂| := by
    rw [norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one]
  have htri : |t₁ - t₂| ≤ ‖ϱ t₁ - ϱ t₂‖ + (‖e₁‖ + ‖e₂‖) := by
    calc |t₁ - t₂| = ‖(ϱ t₁ - ϱ t₂) - (e₁ - e₂)‖ := by rw [← hdecomp, hnorm_lin]
      _ ≤ ‖ϱ t₁ - ϱ t₂‖ + ‖e₁ - e₂‖ := norm_sub_le _ _
      _ ≤ ‖ϱ t₁ - ϱ t₂‖ + (‖e₁‖ + ‖e₂‖) := add_le_add le_rfl (norm_sub_le _ _)
  have habs1 : |t₁| ≤ r := abs_le.2 ht₁
  have habs2 : |t₂| ≤ r := abs_le.2 ht₂
  have herr : ‖e₁‖ + ‖e₂‖ ≤ r * ε := by
    calc ‖e₁‖ + ‖e₂‖ ≤ (ε / 2) * |t₁| + (ε / 2) * |t₂| := add_le_add h1 h2
      _ ≤ (ε / 2) * r + (ε / 2) * r := by gcongr
      _ = r * ε := by ring
  linarith

end LocalUnitSpeedArc

/-! ### Part 3: Gołab's Theorem for Finite Unions of Intervals -/

/-- Linear approximation along a unit tangent direction `v` yields opposite-sign inner-product
bounds at symmetric increments `u₀ ± h`. -/
private lemma inner_sub_bounds_of_deriv_approx
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y_m y_p v : E} {h r ε : ℝ} (hnorm : ‖v‖ = 1) (hh : h = (1 - 2 * ε) * r) (hr : 0 < r)
    (hm : ‖y_m - x - (-h) • v‖ ≤ ε * h) (hp : ‖y_p - x - h • v‖ ≤ ε * h) :
    ⟪y_m - x, v⟫ ≤ -(1 - 3 * ε) * r ∧ (1 - 3 * ε) * r ≤ ⟪y_p - x, v⟫ := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hsq : 0 ≤ 2 * ε ^ 2 * r := by positivity
  constructor
  · have hcs : |⟪y_m - x - (-h) • v, v⟫| ≤ ε * h := by
      calc |⟪y_m - x - (-h) • v, v⟫| ≤ ‖y_m - x - (-h) • v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = ‖y_m - x - (-h) • v‖ := by rw [hnorm, mul_one]
        _ ≤ ε * h := hm
    have hlin : ⟪y_m - x - (-h) • v, v⟫ = ⟪y_m - x, v⟫ + h := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hvv, mul_one, sub_neg_eq_add]
    have hle1 : ⟪y_m - x, v⟫ ≤ -(1 - ε) * h := by linarith [(abs_le.1 hcs).2]
    linarith [show -(1 - ε) * h ≤ -(1 - 3 * ε) * r by rw [hh]; linarith]
  · have hcs : |⟪y_p - x - h • v, v⟫| ≤ ε * h := by
      calc |⟪y_p - x - h • v, v⟫| ≤ ‖y_p - x - h • v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = ‖y_p - x - h • v‖ := by rw [hnorm, mul_one]
        _ ≤ ε * h := hp
    have hlin : ⟪y_p - x - h • v, v⟫ = ⟪y_p - x, v⟫ - h := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hvv, mul_one]
    have hge1 : (1 - ε) * h ≤ ⟪y_p - x, v⟫ := by linarith [(abs_le.1 hcs).1]
    linarith [show (1 - 3 * ε) * r ≤ (1 - ε) * h by rw [hh]; linarith]

/-- If two sets `O ⊆ J` differ by a finite set, then `f '' O` and `f '' J` have equal `μHE[1]`
measure for every function `f : ℝ → E`. -/
private lemma euclideanHausdorffMeasure_one_image_eq_of_finite_diff
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : ℝ → X) {O J : Set ℝ} (hOJ : O ⊆ J) (hfin : (J \ O).Finite) :
    μHE[1] (f '' O) = μHE[1] (f '' J) := by
  refine le_antisymm (measure_mono (image_mono hOJ)) ?_
  have hcov : f '' J ⊆ f '' O ∪ f '' (J \ O) := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases htO : t ∈ O
    exacts [Or.inl ⟨t, htO, rfl⟩, Or.inr ⟨t, ⟨ht, htO⟩, rfl⟩]
  have hnull : μHE[1] (f '' (J \ O)) = 0 := by
    rw [Measure.euclideanHausdorffMeasure_one]
    have : NullSingletonClass (μH[1] : Measure X) := nullSingletonClass_hausdorff X zero_lt_one
    exact (hfin.image f).countable.measure_zero μH[1]
  calc μHE[1] (f '' J) ≤ μHE[1] (f '' O ∪ f '' (J \ O)) := measure_mono hcov
    _ ≤ μHE[1] (f '' O) + μHE[1] (f '' (J \ O)) := measure_union_le _ _
    _ = μHE[1] (f '' O) := by rw [hnull, add_zero]

section GolabIntervals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Tightness of a family of 1-Hausdorff restrictions to images of uniformly `C`-Lipschitz
curves converging pointwise at `a₀` on `[a₀, b₀]`. -/
private lemma isTightMeasureSet_restrict_images [FiniteDimensional ℝ E]
    {γs : ℕ → ℝ → E} {γ : ℝ → E} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) {C : ℝ≥0}
    (hLip : ∀ k, LipschitzOnWith C (γs k) (Icc a₀ b₀))
    (hpt : Tendsto (fun k ↦ γs k a₀) atTop (𝓝 (γ a₀)))
    {J : Set ℝ} (hJ : J ⊆ Icc a₀ b₀) :
    IsTightMeasureSet (range fun k ↦ (μHE[1] : Measure E).restrict (γs k '' J)) := by
  have hball_ev : ∀ᶠ k in atTop, dist (γs k a₀) (γ a₀) < 1 :=
    (Metric.tendsto_nhds.1 hpt) 1 zero_lt_one
  rw [eventually_atTop] at hball_ev
  obtain ⟨N, hN⟩ := hball_ev
  set M₀ : ℝ := (((Finset.range N).sup (fun k ↦ ‖γs k a₀‖₊) : ℝ≥0) : ℝ)
  set R : ℝ := max (‖γ a₀‖ + 1) M₀ + (C : ℝ) * (b₀ - a₀)
  have hsub (k : ℕ) : γs k '' J ⊆ closedBall (0 : E) R := by
    rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ Icc a₀ b₀ := hJ ht
    have hdist_t : dist (γs k t) (γs k a₀) ≤ (C : ℝ) * (b₀ - a₀) := by
      have h1 := (hLip k).dist_le_mul t htI a₀ (left_mem_Icc.2 hab)
      have h2 : dist t a₀ ≤ b₀ - a₀ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 htI.1)]
        linarith [htI.2]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 C.coe_nonneg)
    have hnorm0 : ‖γs k a₀‖ ≤ max (‖γ a₀‖ + 1) M₀ := by
      by_cases hk : k < N
      · refine le_trans ?_ (le_max_right _ _)
        have hle : ‖γs k a₀‖₊ ≤ (Finset.range N).sup (fun j ↦ ‖γs j a₀‖₊) :=
          Finset.le_sup (f := fun j ↦ ‖γs j a₀‖₊) (Finset.mem_range.2 hk)
        exact_mod_cast hle
      · refine le_trans ?_ (le_max_left _ _)
        have hlt := hN k (not_lt.1 hk)
        rw [dist_eq_norm] at hlt
        linarith [norm_sub_norm_le (γs k a₀) (γ a₀)]
    rw [mem_closedBall_zero_iff]
    rw [dist_eq_norm] at hdist_t
    linarith [norm_sub_norm_le (γs k t) (γs k a₀)]
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  refine ⟨closedBall (0 : E) R, isCompact_closedBall 0 R, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Measure.restrict_apply isClosed_closedBall.isOpen_compl.measurableSet]
  have hempty : (closedBall (0 : E) R)ᶜ ∩ (γs k '' J) = ∅ :=
    disjoint_iff_inter_eq_empty.1 (disjoint_compl_left_iff_subset.2 (hsub k))
  simp [hempty]

/-- Tangential projection lower bound at a good arclength point `x = η u₀` along a uniformly
convergent sequence of Lipschitz curves: for small `r > 0`, eventually
`ENNReal.ofReal (1 - 4 * ε) * ENNReal.ofReal (2 * r) ^ 1 ≤ μHE[1] (closedBall x r ∩ γ' k '' J)`. -/
private lemma eventually_measure_closedBall_ge_of_goodArclength
    {γ' : ℕ → ℝ → E} {γ : ℝ → E} {a₀ b₀ a b : ℝ} {C : ℝ≥0}
    (hab : a ≤ b) (hsub_ab : Icc a b ⊆ Icc a₀ b₀) {J : Set ℝ} (hsub_J : Icc a b ⊆ J)
    (hLip : ∀ k, LipschitzOnWith C (γ' k) (Icc a₀ b₀))
    (hunif : TendstoUniformlyOn γ' γ atTop (Icc a₀ b₀))
    (hγ : LipschitzOnWith C γ (Icc a₀ b₀))
    {u₀ : ℝ}
    (hu₀ : u₀ ∈ Ioo 0 (eVariationOn γ (Icc a b)).toReal)
    (hdiff : DifferentiableAt ℝ (naturalParameterization γ (Icc a b) a) u₀)
    (hnorm : ‖deriv (naturalParameterization γ (Icc a b) a) u₀‖ = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    let x := naturalParameterization γ (Icc a b) a u₀
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      ENNReal.ofReal (1 - 4 * ε) * ENNReal.ofReal (2 * r) ^ (1 : ℝ) ≤
        (μHE[1].restrict (γ' k '' J)) (closedBall x r) := by
  intro x
  set L := (eVariationOn γ (Icc a b)).toReal
  set η := naturalParameterization γ (Icc a b) a
  set V := variationOnFromTo γ (Icc a b) a
  set v := deriv η u₀
  have hγ_ab : LipschitzOnWith C γ (Icc a b) := hγ.mono hsub_ab
  have hbv : BoundedVariationOn γ (Icc a b) := lipschitzOnWith_boundedVariationOn_Icc hγ_ab
  have hcont : ContinuousOn γ (Icc a b) := hγ_ab.continuousOn
  have hV_img : V '' Icc a b = Icc 0 L := hbv.image_variationOnFromTo_Icc hcont hab
  have hV_mono : MonotoneOn V (Icc a b) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn (left_mem_Icc.2 hab)
  have hη_lip : LipschitzOnWith 1 η (Icc 0 L) :=
    (hbv.hasUnitSpeedOn_naturalParameterization hcont hab).lipschitzOnWith
  have hδ : 0 < min u₀ (L - u₀) := lt_min hu₀.1 (sub_pos.2 hu₀.2)
  have hlo := (hasDerivAt_iff_isLittleO.1 hdiff.hasDerivAt).bound hε0
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨r₁, hr₁, hr₁_bound⟩ := hlo
  set r₀ := min (min u₀ (L - u₀)) r₁
  have hr₀ : 0 < r₀ := lt_min hδ hr₁
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hr_pos : 0 < r := hr.1
  have hr_δ : r < min u₀ (L - u₀) := hr.2.trans_le (min_le_left _ _)
  have hr_r₁ : r < r₁ := hr.2.trans_le (min_le_right _ _)
  set h := (1 - 2 * ε) * r
  have hh_pos : 0 < h := mul_pos (by linarith) hr_pos
  have hh_lt_r : h < r := by nlinarith
  have hum_mem : u₀ - h ∈ Icc 0 L :=
    ⟨by linarith [min_le_left u₀ (L - u₀)], by linarith [hu₀.2]⟩
  have hup_mem : u₀ + h ∈ Icc 0 L :=
    ⟨by linarith [hu₀.1], by linarith [min_le_right u₀ (L - u₀)]⟩
  obtain ⟨sm, hsm_mem, hsm_eq⟩ : u₀ - h ∈ V '' Icc a b := hV_img.symm ▸ hum_mem
  obtain ⟨sp, hsp_mem, hsp_eq⟩ : u₀ + h ∈ V '' Icc a b := hV_img.symm ▸ hup_mem
  have hsm_le_sp : sm ≤ sp := by
    by_contra hlt
    push Not at hlt
    have hle := hV_mono hsp_mem hsm_mem hlt.le
    rw [hsp_eq, hsm_eq] at hle
    linarith
  have hγ_fac (s : ℝ) (hs : s ∈ Icc a b) : η (V s) = γ s :=
    hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo (left_mem_Icc.2 hab) hs
  have hclose (s : ℝ) (hs : s ∈ Icc sm sp) : ‖γ s - x‖ ≤ h := by
    have hs_ab : s ∈ Icc a b := ⟨hsm_mem.1.trans hs.1, hs.2.trans hsp_mem.2⟩
    have hVs_Icc : V s ∈ Icc 0 L :=
      ⟨hum_mem.1.trans (hsm_eq ▸ hV_mono hsm_mem hs_ab hs.1),
        (hsp_eq ▸ hV_mono hs_ab hsp_mem hs.2).trans hup_mem.2⟩
    have hd := hη_lip.dist_le_mul (V s) hVs_Icc u₀ (Ioo_subset_Icc_self hu₀)
    rw [hγ_fac s hs_ab, NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq] at hd
    have hlo_v : u₀ - h ≤ V s := hsm_eq ▸ hV_mono hsm_mem hs_ab hs.1
    have hhi_v : V s ≤ u₀ + h := hsp_eq ▸ hV_mono hs_ab hsp_mem hs.2
    exact hd.trans (abs_le.2 ⟨by linarith, by linarith⟩)
  have hm_err : ‖γ sm - x - (-h) • v‖ ≤ ε * h := by
    have hdist : dist (u₀ - h) u₀ < r₁ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh_pos]
      exact hh_lt_r.trans hr_r₁
    have hγsm : γ sm = η (u₀ - h) := (hsm_eq ▸ hγ_fac sm hsm_mem).symm
    simpa [hγsm, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos] using
      hr₁_bound hdist
  have hp_err : ‖γ sp - x - h • v‖ ≤ ε * h := by
    have hdist : dist (u₀ + h) u₀ < r₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh_pos]
      exact hh_lt_r.trans hr_r₁
    have hγsp : γ sp = η (u₀ + h) := (hsp_eq ▸ hγ_fac sp hsp_mem).symm
    simpa [hγsp, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh_pos] using
      hr₁_bound hdist
  obtain ⟨hinner_sm, hinner_sp⟩ :=
    inner_sub_bounds_of_deriv_approx hnorm rfl hr_pos hm_err hp_err
  -- Project `γ' k '' Icc sm sp` onto the unit direction `v`.
  have hev := (Metric.tendstoUniformlyOn_iff.1 hunif) (ε * r) (mul_pos hε0 hr_pos)
  filter_upwards [hev] with k hk
  have hball_sub : γ' k '' Icc sm sp ⊆ closedBall x r ∩ γ' k '' J := by
    rintro _ ⟨s, hs, rfl⟩
    have hs_ab : s ∈ Icc a b := ⟨hsm_mem.1.trans hs.1, hs.2.trans hsp_mem.2⟩
    refine ⟨?_, ⟨s, hsub_J hs_ab, rfl⟩⟩
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖γ' k s - γ s‖ < ε * r := by
      simpa [dist_eq_norm, norm_sub_rev] using hk s (hsub_ab hs_ab)
    have h2 : ‖γ s - x‖ ≤ h := hclose s hs
    have htri : ‖γ' k s - x‖ ≤ ‖γ' k s - γ s‖ + ‖γ s - x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (γ' k s - γ s) (γ s - x)
    dsimp only [h] at h2
    linarith
  set p : E → ℝ := fun y ↦ ⟪y - x, v⟫
  have hp_lip : LipschitzWith 1 p := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    simp only [p, NNReal.coe_one, one_mul, dist_eq_norm]
    rw [Real.norm_eq_abs, ← inner_sub_left, sub_sub_sub_cancel_right]
    calc |⟪y₁ - y₂, v⟫| ≤ ‖y₁ - y₂‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖y₁ - y₂‖ := by rw [hnorm, mul_one]
  have hpert (s : ℝ) (hs : s ∈ Icc a b) : |⟪γ' k s - γ s, v⟫| ≤ ε * r := by
    have hdiff_s : ‖γ' k s - γ s‖ < ε * r := by
      simpa [dist_eq_norm, norm_sub_rev] using hk s (hsub_ab hs)
    calc |⟪γ' k s - γ s, v⟫| ≤ ‖γ' k s - γ s‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖γ' k s - γ s‖ := by rw [hnorm, mul_one]
      _ ≤ ε * r := hdiff_s.le
  have hpm : p (γ' k sm) ≤ -(1 - 4 * ε) * r := by
    have hde : p (γ' k sm) = ⟪γ' k sm - γ sm, v⟫ + ⟪γ sm - x, v⟫ := by
      simp only [p, ← inner_add_left, sub_add_sub_cancel]
    linarith [(abs_le.1 (hpert sm hsm_mem)).2]
  have hpp : (1 - 4 * ε) * r ≤ p (γ' k sp) := by
    have hde : p (γ' k sp) = ⟪γ' k sp - γ sp, v⟫ + ⟪γ sp - x, v⟫ := by
      simp only [p, ← inner_add_left, sub_add_sub_cancel]
    linarith [(abs_le.1 (hpert sp hsp_mem)).1]
  have hcont_comp : ContinuousOn (p ∘ γ' k) (Icc sm sp) :=
    hp_lip.continuous.comp_continuousOn ((hLip k).continuousOn.mono
      (fun s hs ↦ hsub_ab ⟨hsm_mem.1.trans hs.1, hs.2.trans hsp_mem.2⟩))
  have hivt : Icc (-(1 - 4 * ε) * r) ((1 - 4 * ε) * r) ⊆ p '' (γ' k '' Icc sm sp) := by
    rw [← image_comp]
    exact (Icc_subset_Icc hpm hpp).trans (intermediate_value_Icc hsm_le_sp hcont_comp)
  have hvol_eq : ENNReal.ofReal (1 - 4 * ε) * ENNReal.ofReal (2 * r) ^ (1 : ℝ) =
      μHE[1] (Icc (-(1 - 4 * ε) * r) ((1 - 4 * ε) * r)) := by
    rw [Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real, Real.volume_Icc,
      ENNReal.rpow_one, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  calc ENNReal.ofReal (1 - 4 * ε) * ENNReal.ofReal (2 * r) ^ (1 : ℝ)
      = μHE[1] (Icc (-(1 - 4 * ε) * r) ((1 - 4 * ε) * r)) := hvol_eq
    _ ≤ μHE[1] (p '' (γ' k '' Icc sm sp)) := measure_mono hivt
    _ ≤ (1 : ℝ≥0∞) ^ 1 * μHE[1] (γ' k '' Icc sm sp) :=
        hp_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le 1
    _ = μHE[1] (γ' k '' Icc sm sp) := by simp
    _ ≤ μHE[1] (closedBall x r ∩ γ' k '' J) := measure_mono hball_sub
    _ = (μHE[1].restrict (γ' k '' J)) (closedBall x r) :=
        (Measure.restrict_apply measurableSet_closedBall).symm

variable [FiniteDimensional ℝ E]

/-- **Gołab's theorem for a finite union of closed intervals.** Let `γs` be uniformly
`C`-Lipschitz curves on `[a₀, b₀]` converging uniformly on `[a₀, b₀]` to `γ`, and let
`J = ⋃ i : Fin l, Icc (a i) (b i)` be a finite union of closed subintervals of `[a₀, b₀]`. Then
`μHE[1] (γ '' J) ≤ liminf_j μHE[1] (γs j '' J)`. -/
theorem hausdorffMeasure_image_biUnion_Icc_le_liminf
    {γs : ℕ → ℝ → E} {γ : ℝ → E} {a₀ b₀ : ℝ} {C : ℝ≥0}
    (hLip : ∀ j, LipschitzOnWith C (γs j) (Icc a₀ b₀))
    (hunif : TendstoUniformlyOn γs γ atTop (Icc a₀ b₀))
    {l : ℕ} {a b : Fin l → ℝ} (hsub : ∀ i, Icc (a i) (b i) ⊆ Icc a₀ b₀) :
    μHE[1] (γ '' (⋃ i, Icc (a i) (b i))) ≤
      liminf (fun j ↦ μHE[1] (γs j '' (⋃ i, Icc (a i) (b i)))) atTop := by
  set J : Set ℝ := ⋃ i, Icc (a i) (b i)
  have hJ_sub : J ⊆ Icc a₀ b₀ := iUnion_subset hsub
  rcases le_or_gt a₀ b₀ with hab₀ | hba₀
  swap
  · have hJ_empty : J = ∅ := eq_empty_of_subset hJ_sub (Icc_eq_empty_of_lt hba₀)
    simp [hJ_empty]
  have hγ : LipschitzOnWith C γ (Icc a₀ b₀) :=
    lipschitzOnWith_of_tendsto hLip (fun t ht ↦ hunif.tendsto_at ht)
  -- Step 1: Extract a subsequence attaining the liminf.
  obtain ⟨ψ, hψ_lim, hψ_top⟩ :=
    exists_seq_tendsto_liminf (u := fun j ↦ μHE[1] (γs j '' J)) (f := atTop)
  set σ : ℕ → Measure E := fun k ↦ (μHE[1] : Measure E).restrict (γs (ψ k) '' J)
  set M : ℝ≥0 := C * ⟨b₀ - a₀, sub_nonneg.2 hab₀⟩
  have hmass : ∀ k, σ k univ ≤ (M : ℝ≥0∞) := fun k ↦ by
    rw [Measure.restrict_apply_univ]
    calc μHE[1] (γs (ψ k) '' J) ≤ μHE[1] (γs (ψ k) '' Icc a₀ b₀) :=
          measure_mono (image_mono hJ_sub)
      _ ≤ (C : ℝ≥0∞) * volume (Icc a₀ b₀) :=
          euclideanHausdorffMeasure_one_image_le_mul_volume (hLip (ψ k))
      _ = (M : ℝ≥0∞) := by
          rw [Real.volume_Icc, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 hab₀),
            ← ENNReal.coe_mul]
          rfl
  have hTight : IsTightMeasureSet (range σ) :=
    isTightMeasureSet_restrict_images hab₀ (fun k ↦ hLip (ψ k))
      ((hunif.tendsto_at (left_mem_Icc.2 hab₀)).comp hψ_top) hJ_sub
  -- Step 2: Apply Prokhorov's theorem to extract a weakly convergent further subsequence.
  obtain ⟨μ, φ, hμ_fin, hφ_mono, _, hweak_int⟩ :=
    TauCeti.finite_measure_subseq_limit σ M hmass hTight
  have hσ_fin (k : ℕ) : IsFiniteMeasure (σ (φ k)) :=
    ⟨(hmass (φ k)).trans_lt ENNReal.coe_lt_top⟩
  let σf : ℕ → FiniteMeasure E := fun k ↦ ⟨σ (φ k), hσ_fin k⟩
  let μf : FiniteMeasure E := ⟨μ, hμ_fin⟩
  have hweak : Tendsto σf atTop (𝓝 μf) := by
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    simpa [σf, μf] using hweak_int g
  have hμ_univ : μ univ = liminf (fun j ↦ μHE[1] (γs j '' J)) atTop := by
    have h1 : Tendsto (fun k ↦ σ (φ k) univ) atTop (𝓝 (μ univ)) := by
      have h := (ENNReal.continuous_coe.tendsto μf.mass).comp hweak.mass
      have h' : Tendsto (fun k ↦ ((σf k).mass : ℝ≥0∞)) atTop (𝓝 (μf.mass : ℝ≥0∞)) := h
      simp_rw [FiniteMeasure.ennreal_mass] at h'
      exact h'
    have h2 : Tendsto (fun k ↦ σ (φ k) univ) atTop
        (𝓝 (liminf (fun j ↦ μHE[1] (γs j '' J)) atTop)) := by
      have hc := hψ_lim.comp hφ_mono.tendsto_atTop
      simpa only [Function.comp_def, σ, Measure.restrict_apply_univ] using hc
    exact tendsto_nhds_unique h1 h2
  -- Step 3: Good arclength subset `A ⊆ γ '' J` of full `μHE[1]` measure.
  classical
  let Ai : Fin l → Set E := fun i ↦
    if _ : a i ≤ b i then
      naturalParameterization γ (Icc (a i) (b i)) (a i) ''
        {u ∈ Ioo 0 (eVariationOn γ (Icc (a i) (b i))).toReal |
          DifferentiableAt ℝ (naturalParameterization γ (Icc (a i) (b i)) (a i)) u ∧
          ‖deriv (naturalParameterization γ (Icc (a i) (b i)) (a i)) u‖ = 1}
    else ∅
  set A : Set E := ⋃ i, Ai i
  have hA_sub : A ⊆ γ '' J := by
    refine iUnion_subset fun i ↦ ?_
    dsimp only [Ai]
    split_ifs with hi
    · exact (euclideanHausdorffMeasure_diff_goodArclength_eq_zero hi
        (hγ.mono (hsub i))).1.trans (image_mono (subset_iUnion (fun i ↦ Icc (a i) (b i)) i))
    · exact empty_subset _
  have hdiff_null : μHE[1] ((γ '' J) \ A) = 0 := by
    have hcov : (γ '' J) \ A ⊆ ⋃ i, (γ '' Icc (a i) (b i)) \ Ai i := by
      rintro x ⟨⟨t, ht, rfl⟩, hxA⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 ht
      exact mem_iUnion.2 ⟨i, ⟨t, hi, rfl⟩, fun hxi ↦ hxA (mem_iUnion.2 ⟨i, hxi⟩)⟩
    refine measure_mono_null hcov (measure_iUnion_null fun i ↦ ?_)
    dsimp only [Ai]
    split_ifs with hi
    · exact (euclideanHausdorffMeasure_diff_goodArclength_eq_zero hi (hγ.mono (hsub i))).2
    · simp [Icc_eq_empty_of_lt (not_le.1 hi)]
  have hμA_eq : μH[1] A = μHE[1] (γ '' J) := by
    rw [← Measure.euclideanHausdorffMeasure_one]
    refine le_antisymm (measure_mono hA_sub) ?_
    calc μHE[1] (γ '' J) ≤ μHE[1] (A ∪ ((γ '' J) \ A)) :=
          measure_mono fun x hx ↦ by
            by_cases hxA : x ∈ A
            exacts [Or.inl hxA, Or.inr ⟨hx, hxA⟩]
      _ ≤ μHE[1] A + μHE[1] ((γ '' J) \ A) := measure_union_le _ _
      _ = μHE[1] A := by rw [hdiff_null, add_zero]
  -- Step 4: Lower density bound for `μ` on `A` for every `ε ∈ (0, 1/4)`.
  have hunif' : TendstoUniformlyOn (fun k ↦ γs (ψ (φ k))) γ atTop (Icc a₀ b₀) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (hψ_top.comp hφ_mono.tendsto_atTop).eventually (Metric.tendstoUniformlyOn_iff.1 hunif ε hε)
  have hstep (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
      ENNReal.ofReal (1 - 4 * ε) * μHE[1] (γ '' J) ≤ μ univ := by
    rw [← hμA_eq]
    refine Measure.mul_hausdorffMeasure_le_measure_of_isOpen μ zero_le_one isOpen_univ
      (subset_univ A) fun x hx ↦ ?_
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    dsimp only [Ai] at hxi
    split_ifs at hxi with hi
    swap
    · exact hxi.elim
    obtain ⟨u₀, ⟨hu₀_Ioo, hu₀_diff, hu₀_norm⟩, rfl⟩ := hxi
    have hball := eventually_measure_closedBall_ge_of_goodArclength hi (hsub i)
      (subset_iUnion (fun i ↦ Icc (a i) (b i)) i) (fun k ↦ hLip (ψ (φ k))) hunif' hγ
      hu₀_Ioo hu₀_diff hu₀_norm hε0 hε4
    refine hball.frequently.mono fun r hr ↦ ?_
    calc ENNReal.ofReal (1 - 4 * ε) * ENNReal.ofReal (2 * r) ^ (1 : ℝ)
        ≤ limsup (fun k ↦ (σf k : Measure E) (closedBall _ r)) atTop :=
          le_limsup_of_frequently_le hr.frequently
      _ ≤ μ (closedBall _ r) :=
          FiniteMeasure.limsup_measure_closed_le_of_tendsto hweak isClosed_closedBall
  -- Step 5: Let `ε → 0⁺`.
  rw [← hμ_univ]
  have hseq : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 4 * (1 / (4 * ((n : ℝ) + 2)))) *
      μHE[1] (γ '' J)) atTop (𝓝 (1 * μHE[1] (γ '' J))) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 4 * (1 / (4 * ((n : ℝ) + 2)))) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hmul : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + 2)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) hnat
      have hinv : Tendsto (fun n : ℕ ↦ 1 / (4 * ((n : ℝ) + 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hmul
      simpa using hinv.const_mul 4
    have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 4 * (1 / (4 * ((n : ℝ) + 2)))))
        atTop (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal h1
    have hfin : μHE[1] (γ '' J) ≠ ∞ := by
      have hle : μHE[1] (γ '' J) ≤ (C : ℝ≥0∞) * volume (Icc a₀ b₀) :=
        (measure_mono (image_mono hJ_sub)).trans
          (euclideanHausdorffMeasure_one_image_le_mul_volume hγ)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) hle
    exact ENNReal.Tendsto.mul_const h2 (Or.inr hfin)
  simpa only [one_mul] using le_of_tendsto' hseq fun n ↦ by
    have hpos : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 2)) := by positivity
    have hlt : 1 / (4 * ((n : ℝ) + 2)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hstep _ hpos hlt

/-- **Gołab's theorem for a finite union of relatively open intervals.** Let `γs` be uniformly
`C`-Lipschitz curves on `[a₀, b₀]` converging uniformly on `[a₀, b₀]` to `γ`, and let
`O = ⋃ i : Fin l, (Ioo (a i) (b i) ∩ Icc a₀ b₀)` be a finite union of relatively open intervals
in `[a₀, b₀]`. Then `μHE[1] (γ '' O) ≤ liminf_j μHE[1] (γs j '' O)`. -/
theorem hausdorffMeasure_image_biUnion_relOpen_le_liminf
    {γs : ℕ → ℝ → E} {γ : ℝ → E} {a₀ b₀ : ℝ} {C : ℝ≥0}
    (hLip : ∀ j, LipschitzOnWith C (γs j) (Icc a₀ b₀))
    (hunif : TendstoUniformlyOn γs γ atTop (Icc a₀ b₀))
    {l : ℕ} (a b : Fin l → ℝ) :
    μHE[1] (γ '' (⋃ i, (Ioo (a i) (b i) ∩ Icc a₀ b₀))) ≤
      liminf (fun j ↦ μHE[1] (γs j '' (⋃ i, (Ioo (a i) (b i) ∩ Icc a₀ b₀)))) atTop := by
  classical
  rcases lt_or_ge a₀ b₀ with hab₀ | hba₀
  swap
  · have hfin : (Icc a₀ b₀).Finite := by
      rcases hba₀.eq_or_lt with rfl | hlt
      · simp
      · simp [Icc_eq_empty_of_lt hlt]
    have hO_fin : (⋃ i, (Ioo (a i) (b i) ∩ Icc a₀ b₀)).Finite :=
      hfin.subset (iUnion_subset fun _ ↦ inter_subset_right)
    have hzero : μHE[1] (γ '' (⋃ i, (Ioo (a i) (b i) ∩ Icc a₀ b₀))) = 0 := by
      rw [Measure.euclideanHausdorffMeasure_one]
      have : NullSingletonClass (μH[1] : Measure E) := nullSingletonClass_hausdorff E zero_lt_one
      exact (hO_fin.image γ).countable.measure_zero μH[1]
    rw [hzero]
    exact bot_le
  let a' : Fin l → ℝ := fun i ↦ if max (a i) a₀ < min (b i) b₀ then max (a i) a₀ else b₀ + 1
  let b' : Fin l → ℝ := fun i ↦ if max (a i) a₀ < min (b i) b₀ then min (b i) b₀ else b₀
  set O : Set ℝ := ⋃ i, (Ioo (a i) (b i) ∩ Icc a₀ b₀)
  set J : Set ℝ := ⋃ i, Icc (a' i) (b' i)
  have hsub : ∀ i, Icc (a' i) (b' i) ⊆ Icc a₀ b₀ := fun i ↦ by
    dsimp only [a', b']
    split_ifs with hi
    · exact Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
    · rw [Icc_eq_empty_of_lt (by linarith)]
      exact empty_subset _
  have hOJ : O ⊆ J := iUnion_mono fun i t ⟨⟨hat, htb⟩, ha₀t, htb₀⟩ ↦ by
    have hlt : max (a i) a₀ < min (b i) b₀ := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨hat.trans htb, ha₀t.trans_lt htb⟩, ⟨hat.trans_le htb₀, hab₀⟩⟩
    simp only [a', b', hlt, ↓reduceIte, mem_Icc, max_le_iff, le_min_iff]
    exact ⟨⟨hat.le, ha₀t⟩, ⟨htb.le, htb₀⟩⟩
  have hdiff_fin : (J \ O).Finite := by
    have hcov : J \ O ⊆ ⋃ i : Fin l, ({a' i, b' i} : Set ℝ) := by
      rintro t ⟨htJ, htO⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 htJ
      refine mem_iUnion.2 ⟨i, ?_⟩
      dsimp only [a', b'] at hi ⊢
      split_ifs at hi ⊢ with hlt
      · by_contra hne
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
        have hgt : max (a i) a₀ < t := lt_of_le_of_ne hi.1 (Ne.symm hne.1)
        have hlt' : t < min (b i) b₀ := lt_of_le_of_ne hi.2 hne.2
        exact htO (mem_iUnion.2 ⟨i, ⟨(le_max_left _ _).trans_lt hgt,
          hlt'.trans_le (min_le_left _ _)⟩,
          ⟨(le_max_right _ _).trans hgt.le, hlt'.le.trans (min_le_right _ _)⟩⟩)
      · exact (not_lt.2 (hi.1.trans hi.2) (by linarith)).elim
    exact (finite_iUnion fun i ↦ (finite_singleton _).insert _).subset hcov
  rw [euclideanHausdorffMeasure_one_image_eq_of_finite_diff γ hOJ hdiff_fin]
  simp_rw [euclideanHausdorffMeasure_one_image_eq_of_finite_diff (γs _) hOJ hdiff_fin]
  exact hausdorffMeasure_image_biUnion_Icc_le_liminf hLip hunif hsub

end GolabIntervals

/-! ### Part 4: Gołab's Theorem for Arbitrary Lebesgue-Measurable Subsets -/

section GolabMeasurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Outer approximation of a Lebesgue-measurable subset of a compact interval by an open set
with arbitrarily small difference measure. -/
private lemma exists_isOpen_sdiff_lt_of_nullMeasurableSet {T : Set ℝ} {a₀ b₀ : ℝ}
    (hT_sub : T ⊆ Icc a₀ b₀) (hT : NullMeasurableSet T volume) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ U : Set ℝ, T ⊆ U ∧ IsOpen U ∧ volume (U \ T) < δ := by
  obtain ⟨T₀, hTT₀, hT₀_meas, hT₀_ae⟩ := hT.exists_measurable_superset_ae_eq
  set T₁ := T₀ ∩ Icc a₀ b₀
  have hT₁_meas : MeasurableSet T₁ := hT₀_meas.inter measurableSet_Icc
  have hTT₁ : T ⊆ T₁ := subset_inter hTT₀ hT_sub
  have hT₁_fin : volume T₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)
  have hnull : volume (T₁ \ T) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left inter_subset_left) (ae_eq_set.1 hT₀_ae).1
  obtain ⟨U, hT₁U, hU_open, -, hUT₁⟩ := hT₁_meas.exists_isOpen_sdiff_lt hT₁_fin hδ
  refine ⟨U, hTT₁.trans hT₁U, hU_open, ?_⟩
  have hcov : U \ T ⊆ (U \ T₁) ∪ (T₁ \ T) := by
    intro x hx
    by_cases hx1 : x ∈ T₁
    exacts [Or.inr ⟨hx1, hx.2⟩, Or.inl ⟨hx.1, hx1⟩]
  calc volume (U \ T) ≤ volume ((U \ T₁) ∪ (T₁ \ T)) := measure_mono hcov
    _ ≤ volume (U \ T₁) + volume (T₁ \ T) := measure_union_le _ _
    _ = volume (U \ T₁) := by rw [hnull, add_zero]
    _ < δ := hUT₁

/-- Every open subset of `ℝ` is a countable union of open intervals `Ioo (a n) (b n)`. -/
private lemma exists_seq_Ioo_iUnion_eq_of_isOpen {U : Set ℝ} (hU : IsOpen U) :
    ∃ a b : ℕ → ℝ, (⋃ n, Ioo (a n) (b n)) = U := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  refine ⟨fun n ↦ if Ioo ((e n).1 : ℝ) ((e n).2 : ℝ) ⊆ U then (e n).1 else 0,
    fun n ↦ if Ioo ((e n).1 : ℝ) ((e n).2 : ℝ) ⊆ U then (e n).2 else 0, ?_⟩
  refine subset_antisymm (iUnion_subset fun n ↦ ?_) (fun x hx ↦ ?_)
  · dsimp only
    split_ifs with hsub
    · exact hsub
    · simp
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x hr)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
    obtain ⟨n, hn⟩ := he (q₁, q₂)
    have hsub : Ioo ((e n).1 : ℝ) ((e n).2 : ℝ) ⊆ U := by
      rw [hn]
      intro y hy
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine mem_iUnion.2 ⟨n, ?_⟩
    dsimp only
    rw [ite_eq_left hsub, ite_eq_left hsub, hn]
    exact ⟨hq₁_hi, hq₂_lo⟩

/-- **Gołab's theorem for images of Lebesgue-measurable sets.** Let `γs` be uniformly
`C`-Lipschitz curves on `[a₀, b₀]` converging uniformly on `[a₀, b₀]` to `γ`, and let `T ⊆ [a₀, b₀]`
be any Lebesgue-measurable (`NullMeasurableSet T volume`) subset. Then
`μHE[1] (γ '' T) ≤ liminf_j μHE[1] (γs j '' T)`. -/
theorem hausdorffMeasure_image_le_liminf_of_tendstoUniformlyOn
    {γs : ℕ → ℝ → E} {γ : ℝ → E} {a₀ b₀ : ℝ} {C : ℝ≥0}
    (hLip : ∀ j, LipschitzOnWith C (γs j) (Icc a₀ b₀))
    (hunif : TendstoUniformlyOn γs γ atTop (Icc a₀ b₀))
    {T : Set ℝ} (hT_sub : T ⊆ Icc a₀ b₀) (hT : NullMeasurableSet T volume) :
    μHE[1] (γ '' T) ≤ liminf (fun j ↦ μHE[1] (γs j '' T)) atTop := by
  have hγ : LipschitzOnWith C γ (Icc a₀ b₀) :=
    lipschitzOnWith_of_tendsto hLip (fun t ht ↦ hunif.tendsto_at ht)
  by_cases hC : C = 0
  · subst hC
    have h0 : μHE[1] (γ '' T) = 0 := by
      have hle := euclideanHausdorffMeasure_one_image_le_mul_volume (hγ.mono hT_sub)
      simpa using hle
    rw [h0]
    exact bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hC0 : (C : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hC
  have h2Ctop : (2 : ℝ≥0∞) * (C : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / (2 * (C : ℝ≥0∞))
  have hδ0 : δ ≠ 0 := (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') h2Ctop).ne'
  have hCδ : (C : ℝ≥0∞) * δ = (ε : ℝ≥0∞) / 2 := by
    dsimp only [δ]
    rw [← mul_div_assoc, mul_comm (2 : ℝ≥0∞) (C : ℝ≥0∞),
      ENNReal.mul_div_mul_left _ _ hC0 ENNReal.coe_ne_top]
  obtain ⟨U, hTU, hU_open, hUT_lt⟩ :=
    exists_isOpen_sdiff_lt_of_nullMeasurableSet hT_sub hT hδ0
  set O : Set ℝ := U ∩ Icc a₀ b₀
  have hTO : T ⊆ O := subset_inter hTU hT_sub
  have hOT_lt : volume (O \ T) < δ :=
    (measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans_lt hUT_lt
  obtain ⟨a, b, hab_eq⟩ := exists_seq_Ioo_iUnion_eq_of_isOpen hU_open
  set Oseq : ℕ → Set ℝ := fun N ↦ ⋃ i : Fin N, (Ioo (a i) (b i) ∩ Icc a₀ b₀)
  have hOseq_sub (N : ℕ) : Oseq N ⊆ O := by
    refine iUnion_subset fun i ↦ inter_subset_inter_left _ ?_
    rw [← hab_eq]
    exact subset_iUnion (fun n ↦ Ioo (a n) (b n)) i
  have htend_diff : Tendsto (fun N ↦ volume (O \ Oseq N)) atTop (𝓝 0) := by
    have hmeas (N : ℕ) : NullMeasurableSet (O \ Oseq N) volume :=
      ((hU_open.measurableSet.inter measurableSet_Icc).diff
        (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo.inter measurableSet_Icc)).nullMeasurableSet
    have hanti : Antitone (fun N ↦ O \ Oseq N) := fun M N hMN ↦
      sdiff_subset_sdiff_right (iUnion_subset fun i ↦ subset_iUnion_of_subset
        ⟨i.1, lt_of_lt_of_le i.2 hMN⟩ Subset.rfl)
    have hfin0 : volume (O \ Oseq 0) ≠ ∞ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono (sdiff_subset.trans inter_subset_right))
    have hempty : (⋂ N, O \ Oseq N) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      have hxO : x ∈ O := (mem_iInter.1 hx 0).1
      have hxU : x ∈ U := hxO.1
      rw [← hab_eq] at hxU
      obtain ⟨n, hn⟩ := mem_iUnion.1 hxU
      have hnot := (mem_iInter.1 hx (n + 1)).2
      exact hnot (mem_iUnion.2 ⟨⟨n, Nat.lt_succ_self n⟩, hn, hxO.2⟩)
    simpa [Function.comp_def, hempty] using tendsto_measure_iInter_atTop hmeas hanti ⟨0, hfin0⟩
  obtain ⟨N, hN⟩ := (htend_diff.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hδ0))).exists
  set Otilde : Set ℝ := Oseq N
  have hOtilde_j (j : ℕ) :
      μHE[1] (γs j '' Otilde) ≤ μHE[1] (γs j '' T) + (ε : ℝ≥0∞) / 2 := by
    have hcov : γs j '' Otilde ⊆ γs j '' T ∪ γs j '' (O \ T) := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases htT : t ∈ T
      exacts [Or.inl ⟨t, htT, rfl⟩, Or.inr ⟨t, ⟨hOseq_sub N ht, htT⟩, rfl⟩]
    calc μHE[1] (γs j '' Otilde)
        ≤ μHE[1] (γs j '' T ∪ γs j '' (O \ T)) := measure_mono hcov
      _ ≤ μHE[1] (γs j '' T) + μHE[1] (γs j '' (O \ T)) := measure_union_le _ _
      _ ≤ μHE[1] (γs j '' T) + (C : ℝ≥0∞) * volume (O \ T) :=
          add_le_add le_rfl (euclideanHausdorffMeasure_one_image_le_mul_volume
            ((hLip j).mono (sdiff_subset.trans inter_subset_right)))
      _ ≤ μHE[1] (γs j '' T) + (C : ℝ≥0∞) * δ := by gcongr
      _ = μHE[1] (γs j '' T) + (ε : ℝ≥0∞) / 2 := by rw [hCδ]
  have hliminf_le :
      liminf (fun j ↦ μHE[1] (γs j '' Otilde)) atTop ≤
        liminf (fun j ↦ μHE[1] (γs j '' T)) atTop + (ε : ℝ≥0∞) / 2 := by
    have h1 : liminf (fun j ↦ μHE[1] (γs j '' Otilde)) atTop ≤
        liminf (fun j ↦ μHE[1] (γs j '' T) + (ε : ℝ≥0∞) / 2) atTop :=
      liminf_le_liminf (Eventually.of_forall hOtilde_j)
    have hadd : liminf (fun j ↦ μHE[1] (γs j '' T) + (ε : ℝ≥0∞) / 2) atTop =
        liminf (fun j ↦ μHE[1] (γs j '' T)) atTop + (ε : ℝ≥0∞) / 2 :=
      (Monotone.map_liminf_of_continuousAt (F := atTop)
        (f := fun x : ℝ≥0∞ ↦ x + (ε : ℝ≥0∞) / 2) (fun _ _ h ↦ add_le_add h le_rfl)
        (fun j ↦ μHE[1] (γs j '' T))
        (continuous_id.add continuous_const).continuousAt).symm
    exact h1.trans_eq hadd
  have hγ_le : μHE[1] (γ '' T) ≤ μHE[1] (γ '' Otilde) + (ε : ℝ≥0∞) / 2 := by
    have hcov : γ '' T ⊆ γ '' Otilde ∪ γ '' (O \ Otilde) := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases htO : t ∈ Otilde
      exacts [Or.inl ⟨t, htO, rfl⟩, Or.inr ⟨t, ⟨hTO ht, htO⟩, rfl⟩]
    calc μHE[1] (γ '' T)
        ≤ μHE[1] (γ '' Otilde ∪ γ '' (O \ Otilde)) := measure_mono hcov
      _ ≤ μHE[1] (γ '' Otilde) + μHE[1] (γ '' (O \ Otilde)) := measure_union_le _ _
      _ ≤ μHE[1] (γ '' Otilde) + (C : ℝ≥0∞) * volume (O \ Otilde) :=
          add_le_add le_rfl (euclideanHausdorffMeasure_one_image_le_mul_volume
            (hγ.mono (sdiff_subset.trans inter_subset_right)))
      _ ≤ μHE[1] (γ '' Otilde) + (C : ℝ≥0∞) * δ := by gcongr
      _ = μHE[1] (γ '' Otilde) + (ε : ℝ≥0∞) / 2 := by rw [hCδ]
  have hgolab := hausdorffMeasure_image_biUnion_relOpen_le_liminf hLip hunif
    (fun i : Fin N ↦ a i) (fun i : Fin N ↦ b i)
  calc μHE[1] (γ '' T)
      ≤ μHE[1] (γ '' Otilde) + (ε : ℝ≥0∞) / 2 := hγ_le
    _ ≤ liminf (fun j ↦ μHE[1] (γs j '' Otilde)) atTop + (ε : ℝ≥0∞) / 2 :=
        add_le_add hgolab le_rfl
    _ ≤ (liminf (fun j ↦ μHE[1] (γs j '' T)) atTop + (ε : ℝ≥0∞) / 2) + (ε : ℝ≥0∞) / 2 :=
        add_le_add hliminf_le le_rfl
    _ = liminf (fun j ↦ μHE[1] (γs j '' T)) atTop + (ε : ℝ≥0∞) := by
        rw [add_assoc, ENNReal.add_halves]

end GolabMeasurable

/-! ### Part 5: Concrete Sawtooth Witness in `EuclideanSpace ℝ (Fin 2)` -/

section SawtoothWitness

/-- A sequence of uniformly `2`-Lipschitz polygonal sawtooth curves on `[0, 1]` in
`EuclideanSpace ℝ (Fin 2)` converging uniformly to the unit horizontal segment `t ↦ (t, 0)`,
each having image 1-Hausdorff measure `√2 > 1`. -/
noncomputable def sawtoothCurve (j : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, |((j + 1 : ℝ) * t) - round ((j + 1 : ℝ) * t)| / (j + 1 : ℝ)]

private lemma abs_sub_round_lipschitzWith :
    LipschitzWith 1 (fun u : ℝ ↦ |u - round u|) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have h1 : |u - round u| ≤ |u - v| + |v - round v| :=
    (round_le u (round v)).trans (by
      simpa [sub_add_sub_cancel] using abs_add_le (u - v) (v - round v))
  have h2 : |v - round v| ≤ |u - v| + |u - round u| :=
    (round_le v (round u)).trans (by
      simpa [abs_sub_comm u v, sub_add_sub_cancel] using abs_add_le (v - u) (u - round u))
  exact ⟨by linarith, by linarith⟩

/-- Each sawtooth curve `sawtoothCurve j` is `2`-Lipschitz on `[0, 1]` (in fact globally
`√2`-Lipschitz on `ℝ`). -/
theorem sawtoothCurve_lipschitzOnWith (j : ℕ) :
    LipschitzOnWith 2 (sawtoothCurve j) (Icc (0 : ℝ) 1) := by
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun t₁ t₂ ↦ ?_).lipschitzOnWith
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [sawtoothCurve, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  have hy : |(|((j + 1 : ℝ) * t₁) - round ((j + 1 : ℝ) * t₁)| / (j + 1 : ℝ)) -
      (|((j + 1 : ℝ) * t₂) - round ((j + 1 : ℝ) * t₂)| / (j + 1 : ℝ))| ≤ |t₁ - t₂| := by
    rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hlip := abs_sub_round_lipschitzWith.dist_le_mul ((j + 1 : ℝ) * t₁) ((j + 1 : ℝ) * t₂)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
    calc |(|((j + 1 : ℝ) * t₁) - round ((j + 1 : ℝ) * t₁)|) -
            (|((j + 1 : ℝ) * t₂) - round ((j + 1 : ℝ) * t₂)|)|
        ≤ |((j + 1 : ℝ) * t₁) - ((j + 1 : ℝ) * t₂)| := hlip
      _ = |t₁ - t₂| * ((j : ℝ) + 1) := by
          rw [← mul_sub, abs_mul, abs_of_pos hpos, mul_comm]
  have hsq : (|((j + 1 : ℝ) * t₁) - round ((j + 1 : ℝ) * t₁)| / (j + 1 : ℝ) -
      |((j + 1 : ℝ) * t₂) - round ((j + 1 : ℝ) * t₂)| / (j + 1 : ℝ)) ^ 2 ≤ (t₁ - t₂) ^ 2 :=
    sq_le_sq.2 hy
  calc √((t₁ - t₂) ^ 2 +
        (|((j + 1 : ℝ) * t₁) - round ((j + 1 : ℝ) * t₁)| / (j + 1 : ℝ) -
          |((j + 1 : ℝ) * t₂) - round ((j + 1 : ℝ) * t₂)| / (j + 1 : ℝ)) ^ 2)
      ≤ √((2 * |t₁ - t₂|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (t₁ - t₂) ^ 2 = |t₁ - t₂| ^ 2 := (sq_abs _).symm
        nlinarith [sq_nonneg (t₁ - t₂)]
    _ = 2 * |t₁ - t₂| := Real.sqrt_sq (by positivity)
    _ = ((2 : ℝ≥0) : ℝ) * dist t₁ t₂ := by simp [Real.dist_eq]

/-- The sawtooth curves converge uniformly on `[0, 1]` to the horizontal unit segment
`t ↦ (t, 0)`. -/
theorem tendstoUniformlyOn_sawtoothCurve :
    TendstoUniformlyOn sawtoothCurve (fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) atTop (Icc (0 : ℝ) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  rw [eventually_atTop]
  refine ⟨N, fun j hj t _ ↦ ?_⟩
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [sawtoothCurve, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
    norm_zero, zero_pow two_ne_zero, zero_add, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [Real.sqrt_sq (div_nonneg (abs_nonneg _) hpos.le)]
  have hbound : |((j + 1 : ℝ) * t) - round ((j + 1 : ℝ) * t)| / (j + 1 : ℝ) ≤
      1 / ((j : ℝ) + 1) := by
    refine div_le_div_of_nonneg_right ?_ hpos.le
    linarith [abs_sub_round ((j + 1 : ℝ) * t)]
  have hjN : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
  exact (hbound.trans hjN).trans_lt hN

private lemma isometry_diagLine (s : ℝ) (hs : s ^ 2 = 1) (c : ℝ) :
    Isometry (fun u : ℝ ↦ WithLp.toLp 2 ![u / Real.sqrt 2, s * (u / Real.sqrt 2) + c]) := by
  refine Isometry.of_dist_eq fun u₁ u₂ ↦ ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.dist_eq]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hsum : (u₁ / Real.sqrt 2 - u₂ / Real.sqrt 2) ^ 2 +
      (s * (u₁ / Real.sqrt 2) + c - (s * (u₂ / Real.sqrt 2) + c)) ^ 2 = (u₁ - u₂) ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    calc (u₁ / Real.sqrt 2 - u₂ / Real.sqrt 2) ^ 2 +
          (s * (u₁ / Real.sqrt 2) + c - (s * (u₂ / Real.sqrt 2) + c)) ^ 2
        = (1 + s ^ 2) * ((u₁ - u₂) / Real.sqrt 2) ^ 2 := by ring
      _ = 2 * ((u₁ - u₂) ^ 2 / (Real.sqrt 2) ^ 2) := by rw [hs, div_pow]; norm_num
      _ = (u₁ - u₂) ^ 2 := by rw [hsq2]; field_simp
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- Exact 1-Hausdorff measure of one affine open piece of `sawtoothCurve j`. -/
private lemma hausdorffMeasure_image_sawtoothCurve_piece (j : ℕ) (k : Fin (2 * (j + 1))) :
    μHE[1] (sawtoothCurve j ''
      Ioo ((k : ℝ) / ((2 * (j + 1) : ℕ) : ℝ)) (((k : ℝ) + 1) / ((2 * (j + 1) : ℕ) : ℝ))) =
        ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (1 / ((2 * (j + 1) : ℕ) : ℝ)) := by
  let M : ℕ := j + 1
  let N : ℕ := 2 * M
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
  let U : Set ℝ := Ioo ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))
  have hvolU : μHE[1] U = ENNReal.ofReal (1 / (N : ℝ)) := by
    rw [Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_real, Real.volume_Ioo]
    congr 1
    ring
  have hscale (s c : ℝ) (hs : s ^ 2 = 1)
      (heq : EqOn (sawtoothCurve j) (fun t ↦ WithLp.toLp 2 ![t, s * t + c]) U) :
      μHE[1] (sawtoothCurve j '' U) =
        ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (1 / (N : ℝ)) := by
    let g : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ WithLp.toLp 2 ![u / Real.sqrt 2, s * (u / Real.sqrt 2) + c]
    have hg : Isometry g := isometry_diagLine s hs c
    have hcomp : sawtoothCurve j '' U = g '' ((Real.sqrt 2 : ℝ) • U) := by
      rw [image_congr heq]
      ext p
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Real.sqrt 2 * t, ⟨t, ht, rfl⟩, by simp only [g, mul_div_cancel_left₀ _ hsqrt2_ne]⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp only [g, smul_eq_mul, mul_div_cancel_left₀ _ hsqrt2_ne]⟩
    rw [hcomp, hg.euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_smul₀ 1
      hsqrt2_ne, pow_one, hvolU, ENNReal.smul_def, smul_eq_mul,
      ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg 2)]
    congr 1
    simp [Real.nnNorm_of_nonneg (Real.sqrt_nonneg 2)]
  have hN_eq : (N : ℝ) = 2 * (M : ℝ) := by exact_mod_cast rfl
  have hcast : ((j : ℝ) + 1) = (M : ℝ) := by push_cast [M]; rfl
  rcases Nat.even_or_odd k.1 with ⟨m', hm'⟩ | ⟨m', hm'⟩
  · refine hscale 1 (-(m' : ℝ) / (M : ℝ)) (by norm_num) fun t ht ↦ ?_
    have hk_eq : (k : ℝ) = 2 * (m' : ℝ) := by exact_mod_cast (by omega : k.1 = 2 * m')
    have hMt_lo : (m' : ℝ) < (M : ℝ) * t := by
      have h1 : (k : ℝ) < (N : ℝ) * t := (div_lt_iff₀ hN_pos).1 ht.1 |>.trans_eq (mul_comm _ _)
      rw [hk_eq, hN_eq] at h1
      linarith
    have hMt_hi : (M : ℝ) * t < (m' : ℝ) + 1 / 2 := by
      have h2 : (N : ℝ) * t < (k : ℝ) + 1 := (lt_div_iff₀ hN_pos).1 ht.2 |> fun h ↦ by linarith
      rw [hk_eq, hN_eq] at h2
      linarith
    have hround : round (((j : ℝ) + 1) * t) = (m' : ℤ) := by
      rw [round_eq_iff, hcast]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hy : |((j + 1 : ℝ) * t) - (m' : ℤ)| / (j + 1 : ℝ) = 1 * t + -(m' : ℝ) / (M : ℝ) := by
      rw [hcast, Int.cast_natCast, abs_of_pos (sub_pos.2 hMt_lo), one_mul]
      field_simp
      ring
    simp only [sawtoothCurve, hround, hy]
  · refine hscale (-1) (((m' : ℝ) + 1) / (M : ℝ)) (by norm_num) fun t ht ↦ ?_
    have hk_eq : (k : ℝ) = 2 * (m' : ℝ) + 1 := by exact_mod_cast (by omega : k.1 = 2 * m' + 1)
    have hMt_lo : (m' : ℝ) + 1 / 2 < (M : ℝ) * t := by
      have h1 : (k : ℝ) < (N : ℝ) * t := (div_lt_iff₀ hN_pos).1 ht.1 |>.trans_eq (mul_comm _ _)
      rw [hk_eq, hN_eq] at h1
      linarith
    have hMt_hi : (M : ℝ) * t < (m' : ℝ) + 1 := by
      have h2 : (N : ℝ) * t < (k : ℝ) + 1 := (lt_div_iff₀ hN_pos).1 ht.2 |> fun h ↦ by linarith
      rw [hk_eq, hN_eq] at h2
      linarith
    have hround : round (((j : ℝ) + 1) * t) = ((m' + 1 : ℕ) : ℤ) := by
      rw [round_eq_iff, hcast]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hy : |((j + 1 : ℝ) * t) - ((m' + 1 : ℕ) : ℤ)| / (j + 1 : ℝ) =
        (-1) * t + ((m' : ℝ) + 1) / (M : ℝ) := by
      have hlt : ((j : ℝ) + 1) * t - ((m' : ℝ) + 1) < 0 := by rw [hcast]; linarith [hMt_hi]
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one, abs_of_neg hlt, hcast]
      field_simp
      ring
    simp only [sawtoothCurve, hround, hy]

/-- Each sawtooth curve `sawtoothCurve j` has exact 1-Hausdorff image length `√2`. -/
theorem hausdorffMeasure_image_sawtoothCurve (j : ℕ) :
    μHE[1] (sawtoothCurve j '' Icc (0 : ℝ) 1) = ENNReal.ofReal (Real.sqrt 2) := by
  let N : ℕ := 2 * (j + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let lo : Fin N → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
  let hi : Fin N → ℝ := fun k ↦ ((k : ℝ) + 1) / (N : ℝ)
  let U : Fin N → Set ℝ := fun k ↦ Ioo (lo k) (hi k)
  let V : Set ℝ := ⋃ k : Fin N, U k
  have hV_sub : V ⊆ Icc (0 : ℝ) 1 := iUnion_subset fun k t ht ↦ by
    refine ⟨(div_nonneg (Nat.cast_nonneg k) hN_pos.le).trans ht.1.le, ht.2.le.trans ?_⟩
    rw [div_le_one hN_pos]
    exact_mod_cast k.isLt
  have hdiff_fin : (Icc (0 : ℝ) 1 \ V).Finite := by
    have hcov :
        Icc (0 : ℝ) 1 \ V ⊆ (Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℝ) / (N : ℝ)) := by
      intro t ⟨htI, htV⟩
      by_cases ht1 : t = 1
      · refine Finset.mem_coe.2
          (Finset.mem_image.2 ⟨N, Finset.mem_range.2 (Nat.lt_succ_self N), ?_⟩)
        rw [ht1, div_self hN_pos.ne']
      · have ht_lt1 : t < 1 := lt_of_le_of_ne htI.2 ht1
        set k : ℕ := ⌊(N : ℝ) * t⌋₊
        have hk_lt : k < N := by
          rw [Nat.floor_lt (mul_nonneg hN_pos.le htI.1)]
          nlinarith
        have hk_le : (k : ℝ) ≤ (N : ℝ) * t := Nat.floor_le (mul_nonneg hN_pos.le htI.1)
        have hlt_k1 : (N : ℝ) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        by_cases heq : (k : ℝ) = (N : ℝ) * t
        · refine Finset.mem_coe.2 (Finset.mem_image.2
            ⟨k, Finset.mem_range.2 (hk_lt.trans (Nat.lt_succ_self N)), ?_⟩)
          rw [heq, mul_div_cancel_left₀ _ hN_pos.ne']
        · exfalso
          have hk_lt_t : (k : ℝ) < (N : ℝ) * t := lt_of_le_of_ne hk_le heq
          refine htV (mem_iUnion.2 ⟨⟨k, hk_lt⟩, ?_, ?_⟩)
          · dsimp only [lo]
            rwa [div_lt_iff₀ hN_pos, mul_comm]
          · dsimp only [hi]
            rwa [lt_div_iff₀ hN_pos, mul_comm]
    exact (Finset.finite_toSet _).subset hcov
  rw [← euclideanHausdorffMeasure_one_image_eq_of_finite_diff (sawtoothCurve j) hV_sub hdiff_fin,
    image_iUnion]
  have hmeas_img (k : Fin N) : MeasurableSet (sawtoothCurve j '' U k) := by
    have heq : sawtoothCurve j '' U k =
        (sawtoothCurve j '' Icc (0 : ℝ) 1) ∩ {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 0 ∈ U k} := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨⟨t, hV_sub (mem_iUnion.2 ⟨k, ht⟩), rfl⟩, by simp [sawtoothCurve, ht]⟩
      · rintro _ ⟨⟨t, _, rfl⟩, htU⟩
        exact ⟨t, by simpa [sawtoothCurve] using htU, rfl⟩
    rw [heq]
    have hcomp : IsCompact (sawtoothCurve j '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.image_of_continuousOn (sawtoothCurve_lipschitzOnWith j).continuousOn
    have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 0 ∈ U k} :=
      isOpen_Ioo.preimage ((EuclideanSpace.proj (0 : Fin 2)).continuous)
    exact hcomp.isClosed.measurableSet.inter hopen.measurableSet
  have hdisj : Pairwise (Disjoint on fun k : Fin N ↦ sawtoothCurve j '' U k) := by
    intro k₁ k₂ hne
    rw [Function.onFun, disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
    have ht : t₁ = t₂ := by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 0) hEq
      simpa [sawtoothCurve] using h0.symm
    subst ht
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h12 : hi k₁ ≤ lo k₂ := by
        dsimp only [hi, lo]
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [ht₁.2, ht₂.1]
    · have h21 : hi k₂ ≤ lo k₁ := by
        dsimp only [hi, lo]
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [ht₂.2, ht₁.1]
  rw [measure_iUnion hdisj hmeas_img, tsum_fintype]
  dsimp only [U, lo, hi, N]
  simp_rw [hausdorffMeasure_image_sawtoothCurve_piece j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg (2 * (j + 1)))]
  congr 1
  have hne : ((2 * (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Nontrivial witness exhibiting strict inequality in Gołab's theorem.** On
`EuclideanSpace ℝ (Fin 2)`, the sawtooth curves `sawtoothCurve j` satisfy all hypotheses of
`hausdorffMeasure_image_le_liminf_of_tendstoUniformlyOn` with limit `t ↦ (t, 0)`, yet the
1-Hausdorff measure strictly drops in the limit: `1 < √2`. -/
theorem hausdorffMeasure_image_sawtoothCurve_strict_lt :
    μHE[1] ((fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) '' Icc (0 : ℝ) 1) <
      liminf (fun j ↦ μHE[1] (sawtoothCurve j '' Icc (0 : ℝ) 1)) atTop := by
  have hseg_iso : Isometry (fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) := by
    refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.dist_eq]
    simp [Real.sqrt_sq_eq_abs]
  have hlim_val : μHE[1] ((fun t : ℝ ↦ WithLp.toLp 2 ![t, 0]) '' Icc (0 : ℝ) 1) = 1 := by
    rw [hseg_iso.euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_one,
      hausdorffMeasure_real, Real.volume_Icc]
    simp
  have hliminf_val :
      liminf (fun j ↦ μHE[1] (sawtoothCurve j '' Icc (0 : ℝ) 1)) atTop =
        ENNReal.ofReal (Real.sqrt 2) := by
    simp_rw [hausdorffMeasure_image_sawtoothCurve]
    exact liminf_const _
  rw [hlim_val, hliminf_val, ← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 zero_lt_two)).2 ?_
  have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
  rw [h1]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

end SawtoothWitness

end MeasureTheory
