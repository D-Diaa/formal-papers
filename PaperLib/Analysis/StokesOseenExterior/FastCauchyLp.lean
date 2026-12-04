/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TorusSpace

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mixed Torus-Space $L^q_t L^r_x$ Algebra and Fast-Cauchy Completeness

This module provides triangle inequalities for `lpNorm` and `mixedTorusSpaceLpNorm`, local
$L^q(\mathbb{T}_T \times B_R)$ embeddings from mixed $L^q(\mathbb{T}_T; L^r(\mathbb{R}^3))$ spaces,
and simultaneous fast-Cauchy completeness (under standard Lean axioms) in:

1. Standard $L^q(\mu)$ spaces (`fastCauchy_lp_tendsto`),
2. Slicewise a.e.-$t$ product spaces $L^q(\nu)$ (`ae_slice_fastCauchy_prod_tendsto`) and spatial
   balls $L^q(B_R)$ (`ae_slice_fastCauchy_ball_tendsto`),
3. Mixed Bochner–Lebesgue spaces $L^q(\mathbb{T}_T; L^r(\mathbb{R}^3))$
   (`fastCauchy_mixed_tendsto`),

all converging almost everywhere to the single canonical pointwise limit `limUnder atTop`.

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.lpNorm_add_le_of_one_le`,
  `PaperLib.Analysis.StokesOseenExterior.lpNorm_sub_le_of_one_le`,
  `PaperLib.Analysis.StokesOseenExterior.abs_lpNorm_sub_le_of_one_le`:
  triangle and reverse triangle inequalities for `lpNorm` ($1 \le q$).
* `PaperLib.Analysis.StokesOseenExterior.aestronglyMeasurable_lpNorm_slice`:
  a.e. strong measurability of the slicewise `lpNorm` map on product measure spaces.
* `PaperLib.Analysis.StokesOseenExterior.memMixedTorusSpaceLp_add`,
  `PaperLib.Analysis.StokesOseenExterior.memMixedTorusSpaceLp_sub`,
  `PaperLib.Analysis.StokesOseenExterior.mixedTorusSpaceLpNorm_add_le`,
  `PaperLib.Analysis.StokesOseenExterior.abs_mixedTorusSpaceLpNorm_sub_le`:
  linear closure and triangle inequalities in $L^q(\mathbb{T}_T; L^r(\mathbb{R}^3))$.
* `PaperLib.Analysis.StokesOseenExterior.memLp_restrict_ball_of_memMixedTorusSpaceLp`:
  local $L^q(\mathbb{T}_T \times B_R)$ membership and norm bound for $1 \le q \le r$.
* `PaperLib.Analysis.StokesOseenExterior.fastCauchy_lp_tendsto`:
  fast-Cauchy completeness in $L^q(\mu)$.
* `PaperLib.Analysis.StokesOseenExterior.ae_slice_fastCauchy_prod_tendsto`:
  slicewise fast-Cauchy convergence on product measure spaces $\mu \otimes \nu$.
* `PaperLib.Analysis.StokesOseenExterior.ae_slice_fastCauchy_ball_tendsto`:
  slicewise a.e.-$t$ fast-Cauchy convergence on $\mathbb{T}_T \times B_R$.
* `PaperLib.Analysis.StokesOseenExterior.fastCauchy_mixed_tendsto`:
  fast-Cauchy completeness in mixed $L^q(\mathbb{T}_T; L^r(\mathbb{R}^3))$.

## References

* P. Constantin and C. Foias, *Navier-Stokes Equations*, University of Chicago Press, 1988.
* H. Kozono and M. Nakao, *Periodic solutions of the Navier-Stokes equations in unbounded domains*,
  Tohoku Math. J. **48** (1996), 33–50.
* M. Kyed, *The existence and regularity of time-periodic solutions to the three-dimensional
  Navier–Stokes equations in the whole space*, Nonlinearity **27** (2014), 2909–2935.
-/

public section

namespace PaperLib.Analysis.StokesOseenExterior

open Filter MeasureTheory Metric Set TauCeti.PDE
open scoped ENNReal Topology

section MixedLpAndFastCauchy

/-- Triangle inequality for `lpNorm` when $1 \le q$. -/
theorem lpNorm_add_le_of_one_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) {f g : α → E}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    lpNorm (f + g) (ENNReal.ofReal q) μ ≤
      lpNorm f (ENNReal.ofReal q) μ + lpNorm g (ENNReal.ofReal q) μ := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hle : eLpNorm (f + g) (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal q) μ + eLpNorm g (ENNReal.ofReal q) μ :=
    eLpNorm_add_le h1
  have hfin : eLpNorm f (ENNReal.ofReal q) μ + eLpNorm g (ENNReal.ofReal q) μ < ⊤ :=
    ENNReal.add_lt_top.2 ⟨hf.eLpNorm_lt_top, hg.eLpNorm_lt_top⟩
  have htr := ENNReal.toReal_mono hfin.ne hle
  rwa [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at htr

/-- Subtraction triangle inequality for `lpNorm` when $1 \le q$. -/
theorem lpNorm_sub_le_of_one_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) {f g : α → E}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    lpNorm (f - g) (ENNReal.ofReal q) μ ≤
      lpNorm f (ENNReal.ofReal q) μ + lpNorm g (ENNReal.ofReal q) μ := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hle : eLpNorm (f - g) (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal q) μ + eLpNorm g (ENNReal.ofReal q) μ :=
    eLpNorm_sub_le h1
  have hfin : eLpNorm f (ENNReal.ofReal q) μ + eLpNorm g (ENNReal.ofReal q) μ < ⊤ :=
    ENNReal.add_lt_top.2 ⟨hf.eLpNorm_lt_top, hg.eLpNorm_lt_top⟩
  have htr := ENNReal.toReal_mono hfin.ne hle
  rwa [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at htr

/-- Reverse triangle inequality for `lpNorm` when $1 \le q$. -/
theorem abs_lpNorm_sub_le_of_one_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) {f g : α → E}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    |lpNorm f (ENNReal.ofReal q) μ - lpNorm g (ENNReal.ofReal q) μ| ≤
      lpNorm (f - g) (ENNReal.ofReal q) μ := by
  have hfg : MemLp (f - g) (ENNReal.ofReal q) μ := hf.sub hg
  have hgf : MemLp (g - f) (ENNReal.ofReal q) μ := hg.sub hf
  have h1 : lpNorm f (ENNReal.ofReal q) μ ≤
      lpNorm (f - g) (ENNReal.ofReal q) μ + lpNorm g (ENNReal.ofReal q) μ := by
    have heq : f = (f - g) + g := by ext x; simp
    conv_lhs => rw [heq]
    exact lpNorm_add_le_of_one_le hq hfg hg
  have h2 : lpNorm g (ENNReal.ofReal q) μ ≤
      lpNorm (f - g) (ENNReal.ofReal q) μ + lpNorm f (ENNReal.ofReal q) μ := by
    have heq : g = (g - f) + f := by ext x; simp
    have hneg : lpNorm (g - f) (ENNReal.ofReal q) μ = lpNorm (f - g) (ENNReal.ofReal q) μ := by
      have h : g - f = -(f - g) := by ext x; simp
      change (eLpNorm (g - f) (ENNReal.ofReal q) μ).toReal =
        (eLpNorm (f - g) (ENNReal.ofReal q) μ).toReal
      rw [h, eLpNorm_neg]
    conv_lhs => rw [heq]
    exact (lpNorm_add_le_of_one_le hq hgf hf).trans_eq (by rw [hneg])
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Measurability of the slicewise `lpNorm` function on a product measure space. -/
lemma aestronglyMeasurable_lpNorm_slice {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {r : ℝ} (hr : 0 < r) {w : α × β → E} (hw : AEStronglyMeasurable w (μ.prod ν)) :
    AEStronglyMeasurable (fun t ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) ν) μ := by
  have hm1 : AEMeasurable (fun t ↦ ∫⁻ x, ‖w (t, x)‖ₑ ^ r ∂ν) μ :=
    (hw.eNorm.pow_const r).lintegral_prod_right'
  have hm2 :
      AEMeasurable (fun t ↦ ((∫⁻ x, ‖w (t, x)‖ₑ ^ r ∂ν) ^ (1 / r)).toReal) μ :=
    ENNReal.measurable_toReal.comp_aemeasurable (hm1.pow_const (1 / r))
  refine (hm2.congr ?_).aestronglyMeasurable
  filter_upwards [hw.prodMk_left] with t ht
  change ((∫⁻ x, ‖w (t, x)‖ₑ ^ r ∂ν) ^ (1 / r)).toReal =
    (eLpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) ν).toReal
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top ht,
    ENNReal.toReal_ofReal hr.le]

/-- Closure of `MemMixedTorusSpaceLp` under addition when $1 \le r$. -/
theorem memMixedTorusSpaceLp_add {E : Type*} [NormedAddCommGroup E] {T : ℝ} [Fact (0 < T)]
    {q r : ℝ} (hr : 1 ≤ r) {w₁ w₂ : AddCircle T × Euclid3 → E}
    (h₁ : MemMixedTorusSpaceLp T q r w₁) (h₂ : MemMixedTorusSpaceLp T q r w₂) :
    MemMixedTorusSpaceLp T q r (w₁ + w₂) := by
  refine ⟨h₁.1.add h₂.1, ?_, ?_⟩
  · filter_upwards [h₁.2.1, h₂.2.1] with t ht₁ ht₂
    exact ht₁.add ht₂
  · have hmeas := aestronglyMeasurable_lpNorm_slice (by linarith : 0 < r) (h₁.1.add h₂.1)
    refine (h₁.2.2.add h₂.2.2).mono hmeas ?_
    filter_upwards [h₁.2.1, h₂.2.1] with t ht₁ ht₂
    rw [Pi.add_apply, Real.norm_of_nonneg lpNorm_nonneg,
      Real.norm_of_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)]
    exact lpNorm_add_le_of_one_le hr ht₁ ht₂

/-- Closure of `MemMixedTorusSpaceLp` under subtraction when $1 \le r$. -/
theorem memMixedTorusSpaceLp_sub {E : Type*} [NormedAddCommGroup E] {T : ℝ} [Fact (0 < T)]
    {q r : ℝ} (hr : 1 ≤ r) {w₁ w₂ : AddCircle T × Euclid3 → E}
    (h₁ : MemMixedTorusSpaceLp T q r w₁) (h₂ : MemMixedTorusSpaceLp T q r w₂) :
    MemMixedTorusSpaceLp T q r (w₁ - w₂) := by
  have hneg : MemMixedTorusSpaceLp T q r (-w₂) := by
    refine ⟨h₂.1.neg, h₂.2.1.mono fun t ht ↦ ht.neg, ?_⟩
    have heq : (fun t ↦ lpNorm (fun x ↦ (-w₂) (t, x)) (ENNReal.ofReal r) volume) =
        fun t ↦ lpNorm (fun x ↦ w₂ (t, x)) (ENNReal.ofReal r) volume := by
      ext t
      change (eLpNorm (fun x ↦ -w₂ (t, x)) (ENNReal.ofReal r) volume).toReal =
        (eLpNorm (fun x ↦ w₂ (t, x)) (ENNReal.ofReal r) volume).toReal
      rw [show (fun x ↦ -w₂ (t, x)) = -(fun x ↦ w₂ (t, x)) by rfl, eLpNorm_neg]
    rw [heq]
    exact h₂.2.2
  rw [sub_eq_add_neg]
  exact memMixedTorusSpaceLp_add hr h₁ hneg

/-- Triangle inequality for `mixedTorusSpaceLpNorm` when $1 \le q, r$. -/
theorem mixedTorusSpaceLpNorm_add_le {E : Type*} [NormedAddCommGroup E] {T : ℝ} [Fact (0 < T)]
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) {w₁ w₂ : AddCircle T × Euclid3 → E}
    (h₁ : MemMixedTorusSpaceLp T q r w₁) (h₂ : MemMixedTorusSpaceLp T q r w₂) :
    mixedTorusSpaceLpNorm T q r (w₁ + w₂) ≤
      mixedTorusSpaceLpNorm T q r w₁ + mixedTorusSpaceLpNorm T q r w₂ := by
  have hsum : MemLp (fun t ↦ lpNorm (fun x ↦ w₁ (t, x)) (ENNReal.ofReal r) volume +
      lpNorm (fun x ↦ w₂ (t, x)) (ENNReal.ofReal r) volume)
      (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) := h₁.2.2.add h₂.2.2
  have hmeas := aestronglyMeasurable_lpNorm_slice (by linarith : 0 < r) (h₁.1.add h₂.1)
  have hle : mixedTorusSpaceLpNorm T q r (w₁ + w₂) ≤
      lpNorm (fun t ↦ lpNorm (fun x ↦ w₁ (t, x)) (ENNReal.ofReal r) volume +
        lpNorm (fun x ↦ w₂ (t, x)) (ENNReal.ofReal r) volume)
        (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) := by
    refine ENNReal.toReal_mono hsum.eLpNorm_lt_top.ne (eLpNorm_mono_ae hmeas ?_)
    filter_upwards [h₁.2.1, h₂.2.1] with t ht₁ ht₂
    rw [Real.norm_of_nonneg lpNorm_nonneg,
      Real.norm_of_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg)]
    exact lpNorm_add_le_of_one_le hr ht₁ ht₂
  exact hle.trans (lpNorm_add_le_of_one_le hq h₁.2.2 h₂.2.2)

/-- Reverse triangle inequality for `mixedTorusSpaceLpNorm` when $1 \le q, r$. -/
theorem abs_mixedTorusSpaceLpNorm_sub_le {E : Type*} [NormedAddCommGroup E] {T : ℝ} [Fact (0 < T)]
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) {w₁ w₂ : AddCircle T × Euclid3 → E}
    (h₁ : MemMixedTorusSpaceLp T q r w₁) (h₂ : MemMixedTorusSpaceLp T q r w₂) :
    |mixedTorusSpaceLpNorm T q r w₁ - mixedTorusSpaceLpNorm T q r w₂| ≤
      mixedTorusSpaceLpNorm T q r (w₁ - w₂) := by
  have h12 := memMixedTorusSpaceLp_sub hr h₁ h₂
  have h21 := memMixedTorusSpaceLp_sub hr h₂ h₁
  have hneg :
      mixedTorusSpaceLpNorm T q r (w₂ - w₁) = mixedTorusSpaceLpNorm T q r (w₁ - w₂) := by
    rw [mixedTorusSpaceLpNorm_def, mixedTorusSpaceLpNorm_def]
    congr 1; ext t
    change (eLpNorm (fun x ↦ (w₂ - w₁) (t, x)) (ENNReal.ofReal r) volume).toReal =
      (eLpNorm (fun x ↦ (w₁ - w₂) (t, x)) (ENNReal.ofReal r) volume).toReal
    rw [show (fun x ↦ (w₂ - w₁) (t, x)) = -(fun x ↦ (w₁ - w₂) (t, x)) by ext x; simp,
      eLpNorm_neg]
  have hle1 : mixedTorusSpaceLpNorm T q r w₁ ≤
      mixedTorusSpaceLpNorm T q r (w₁ - w₂) + mixedTorusSpaceLpNorm T q r w₂ := by
    have heq : w₁ = (w₁ - w₂) + w₂ := by ext z; simp
    conv_lhs => rw [heq]
    exact mixedTorusSpaceLpNorm_add_le hq hr h12 h₂
  have hle2 : mixedTorusSpaceLpNorm T q r w₂ ≤
      mixedTorusSpaceLpNorm T q r (w₁ - w₂) + mixedTorusSpaceLpNorm T q r w₁ := by
    have heq : w₂ = (w₂ - w₁) + w₁ := by ext z; simp
    conv_lhs => rw [heq]
    exact (mixedTorusSpaceLpNorm_add_le hq hr h21 h₁).trans_eq (by rw [hneg])
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Local $L^q(\mathbb{T}_T \times B_R)$ membership and norm bound from mixed
$L^q(\mathbb{T}_T; L^r(\mathbb{R}^3))$ membership when $1 \le q \le r$. -/
theorem memLp_restrict_ball_of_memMixedTorusSpaceLp {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} [Fact (0 < T)] {q r R : ℝ} (hq : 1 ≤ q) (hqr : q ≤ r)
    {w : AddCircle T × Euclid3 → E} (hw : MemMixedTorusSpaceLp T q r w) :
    MemLp w (ENNReal.ofReal q)
      ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)) ∧
    lpNorm w (ENNReal.ofReal q)
        ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)) ≤
      (volume (Metric.ball (0 : Euclid3) R)).toReal ^ (1 / q - 1 / r) *
        mixedTorusSpaceLpNorm T q r w := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hqr_e : ENNReal.ofReal q ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hqr
  have hvol_lt : volume (Metric.ball (0 : Euclid3) R) < ⊤ := measure_ball_lt_top
  set VR : ℝ := (volume (Metric.ball (0 : Euclid3) R)).toReal
  have hVR_nn : 0 ≤ VR := ENNReal.toReal_nonneg
  have hexp_nn : 0 ≤ 1 / q - 1 / r := by
    have : 1 / r ≤ 1 / q := one_div_le_one_div_of_le hq0 hqr
    linarith
  have hmeas_res : AEStronglyMeasurable w
      ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)) :=
    hw.1.restrict
  have hprod_eq : (torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R) =
      (@AddCircle.haarAddCircle T _).prod (volume.restrict (Metric.ball 0 R)) := by
    rw [torusSpaceMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ]
  have hlint_le : (∫⁻ z, ‖w z‖ₑ ^ q ∂((torusSpaceMeasure T).restrict
        (Set.univ ×ˢ Metric.ball 0 R))) ^ (1 / q) ≤
      ENNReal.ofReal (VR ^ (1 / q - 1 / r)) *
        eLpNorm (fun t ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
          (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) := by
    have hw_pow : AEMeasurable (fun z ↦ ‖w z‖ₑ ^ q)
        ((@AddCircle.haarAddCircle T _).prod (volume.restrict (Metric.ball 0 R))) := by
      rw [← hprod_eq]
      exact (hw.1.eNorm.pow_const q).restrict
    rw [hprod_eq, lintegral_prod _ hw_pow]
    have hslice : ∀ᵐ t ∂(@AddCircle.haarAddCircle T _),
        ∫⁻ x in Metric.ball (0 : Euclid3) R, ‖w (t, x)‖ₑ ^ q ≤
          ENNReal.ofReal (VR ^ (1 / q - 1 / r)) ^ q *
            ‖lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume‖ₑ ^ q := by
      filter_upwards [hw.2.1] with t ht
      have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqr_e
        (ht.aestronglyMeasurable.restrict (s := Metric.ball 0 R))
      rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq0.le,
        ENNReal.toReal_ofReal hr0.le] at hcomp
      have hle1 : eLpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal q)
            (volume.restrict (Metric.ball 0 R)) ≤
          ENNReal.ofReal (VR ^ (1 / q - 1 / r)) *
            ‖lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume‖ₑ := by
        have hr_le : eLpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r)
            (volume.restrict (Metric.ball 0 R)) ≤
            eLpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume :=
          eLpNorm_restrict_le _ _ _ _
        calc eLpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal q)
              (volume.restrict (Metric.ball 0 R))
            ≤ eLpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume *
                volume (Metric.ball (0 : Euclid3) R) ^ (1 / q - 1 / r) :=
              hcomp.trans (mul_le_mul_left hr_le _)
          _ = ENNReal.ofReal (VR ^ (1 / q - 1 / r)) *
                ‖lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume‖ₑ := by
              rw [mul_comm, ← ENNReal.ofReal_toReal hvol_lt.ne,
                ENNReal.ofReal_rpow_of_nonneg hVR_nn hexp_nn,
                Real.eNorm_of_nonneg lpNorm_nonneg, ← toReal_eLpNorm,
                ENNReal.ofReal_toReal ht.eLpNorm_lt_top.ne]
      have hpow := ENNReal.rpow_le_rpow hle1 hq0.le
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
          ENNReal.ofReal_ne_top ht.aestronglyMeasurable.restrict,
        ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hq0.le] at hpow
      exact hpow
    calc (∫⁻ t, (∫⁻ x in Metric.ball (0 : Euclid3) R, ‖w (t, x)‖ₑ ^ q)
            ∂(@AddCircle.haarAddCircle T _)) ^ (1 / q)
        ≤ (∫⁻ t, ENNReal.ofReal (VR ^ (1 / q - 1 / r)) ^ q *
            ‖lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume‖ₑ ^ q
            ∂(@AddCircle.haarAddCircle T _)) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (lintegral_mono_ae hslice) (by positivity)
      _ = ENNReal.ofReal (VR ^ (1 / q - 1 / r)) *
            (∫⁻ t, ‖lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume‖ₑ ^ q
              ∂(@AddCircle.haarAddCircle T _)) ^ (1 / q) := by
          rw [lintegral_const_mul'' _ (hw.2.2.aestronglyMeasurable.eNorm.pow_const q),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
      _ = ENNReal.ofReal (VR ^ (1 / q - 1 / r)) *
            eLpNorm (fun t ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
              (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
              ENNReal.ofReal_ne_top hw.2.2.aestronglyMeasurable,
            ENNReal.toReal_ofReal hq0.le]
  have heLp_le : eLpNorm w (ENNReal.ofReal q)
        ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)) ≤
      ENNReal.ofReal (VR ^ (1 / q - 1 / r)) *
        eLpNorm (fun t ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
          (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hmeas_res,
      ENNReal.toReal_ofReal hq0.le]
    exact hlint_le
  have hfin : ENNReal.ofReal (VR ^ (1 / q - 1 / r)) *
      eLpNorm (fun t ↦ lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
        (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2.2.eLpNorm_lt_top
  refine ⟨memLp_iff.2 (heLp_le.trans_lt hfin), ?_⟩
  have htr := ENNReal.toReal_mono hfin.ne heLp_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hVR_nn _)] at htr
  exact htr

private lemma summable_of_tsum_ofReal_lt_top {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : (∑' n, ENNReal.ofReal (a n)) < ⊤) : Summable a := by
  have hnn : Summable (fun n ↦ (Real.toNNReal (a n) : ℝ)) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact h.ne
  refine hnn.congr fun n ↦ Real.coe_toNNReal (a n) (ha n)

private lemma tendsto_tsum_tail_zero {a : ℕ → ℝ} (ha : Summable a) :
    Tendsto (fun n ↦ ∑' k, a (n + k)) atTop (𝓝 0) := by
  have hsub : (fun n ↦ ∑' k, a (n + k)) =
      fun n ↦ (∑' m, a m) - ∑ m ∈ Finset.range n, a m := by
    ext n
    have hsplit := ha.sum_add_tsum_nat_add n
    linarith [show ∑' k, a (n + k) = ∑' k, a (k + n) from
      tsum_congr fun k ↦ by rw [add_comm]]
  rw [hsub]
  have htend : Tendsto (fun n ↦ (∑' m, a m) - ∑ m ∈ Finset.range n, a m) atTop
      (𝓝 ((∑' m, a m) - ∑' m, a m)) :=
    tendsto_const_nhds.sub ha.hasSum.tendsto_sum_nat
  rwa [sub_self] at htend

private lemma eLpNorm_tsum_enorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 1 ≤ q) (d : ℕ → α → ℝ≥0∞) (hd : ∀ n, AEMeasurable (d n) μ) :
    (∫⁻ x, (∑' n, d n x) ^ q ∂μ) ^ (1 / q) ≤
      ∑' n, (∫⁻ x, (d n x) ^ q ∂μ) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hinv_pos : 0 < 1 / q := one_div_pos.2 hq0
  have htsum : ∀ x,
      (∑' n, d n x) ^ q = ⨆ N : ℕ, (∑ n ∈ Finset.range N, d n x) ^ q := fun x ↦ by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact ENNReal.iSup_rpow_of_pos hq0 (fun N ↦ ∑ n ∈ Finset.range N, d n x)
  have hmon : Monotone (fun N : ℕ ↦ fun x : α ↦ (∑ n ∈ Finset.range N, d n x) ^ q) :=
    fun m n hmn x ↦ ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hq0.le
  have hmN : ∀ N : ℕ, AEMeasurable (fun x : α ↦ (∑ n ∈ Finset.range N, d n x) ^ q) μ :=
    fun N ↦ (Finset.aemeasurable_fun_sum (Finset.range N) fun n _ ↦ hd n).pow_const q
  simp_rw [htsum]
  rw [lintegral_iSup' hmN (Eventually.of_forall fun _ _ _ hmn ↦ hmon hmn _),
    ENNReal.iSup_rpow_of_pos hinv_pos]
  refine iSup_le fun N ↦ ?_
  have hmink := eLpNorm'_sum_le (μ := μ) (f := d) (s := Finset.range N)
    (fun n _ ↦ (hd n).aestronglyMeasurable) hq
  calc (∫⁻ x, (∑ n ∈ Finset.range N, d n x) ^ q ∂μ) ^ (1 / q)
      ≤ ∑ n ∈ Finset.range N, (∫⁻ x, (d n x) ^ q ∂μ) ^ (1 / q) := by
        simpa [eLpNorm', eNorm_eq_self] using hmink
    _ ≤ ∑' n, (∫⁻ x, (d n x) ^ q ∂μ) ^ (1 / q) := sum_le_tsum _

private lemma ae_tsum_lt_top_of_summable_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 1 ≤ q) (d : ℕ → α → ℝ≥0∞) (hd : ∀ n, AEMeasurable (d n) μ)
    (a : ℕ → ℝ) (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hd_norm : ∀ n, (∫⁻ x, (d n x) ^ q ∂μ) ^ (1 / q) = ENNReal.ofReal (a n)) :
    ∀ᵐ x ∂μ, (∑' n, d n x) < ⊤ := by
  have hq0 : 0 < q := by linarith
  have hS_fin : (∫⁻ x, (∑' n, d n x) ^ q ∂μ) ^ (1 / q) < ⊤ := by
    refine (eLpNorm_tsum_enorm_le hq d hd).trans_lt ?_
    simp_rw [hd_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn ha_sum]
    exact ENNReal.ofReal_lt_top
  have hS_int_fin : ∫⁻ x, (∑' n, d n x) ^ q ∂μ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hS_fin
    exact lt_irrefl _ hS_fin
  filter_upwards [ae_lt_top' ((AEMeasurable.tsum hd).pow_const q) hS_int_fin] with x hx
  by_contra htop
  have heq : ∑' n, d n x = ⊤ := top_le_iff.1 (le_of_not_gt htop)
  rw [heq, ENNReal.top_rpow_of_pos hq0] at hx
  exact lt_irrefl _ hx

/-- **Fast-Cauchy $L^q$ completeness**: if $\sum_n \|f_{n+1} - f_n\|_{L^q(\mu)} < \infty$ with
$1 \le q$ and complete codomain $F$, then $g(x) := \lim_{n \to \infty} f_n(x)$ is the a.e.
pointwise limit and the $L^q(\mu)$ limit of $f_n$. -/
theorem fastCauchy_lp_tendsto {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [CompleteSpace F] {μ : Measure α} {q : ℝ} (hq : 1 ≤ q) (f : ℕ → α → F)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal q) μ)
    (hsum : Summable (fun n ↦ lpNorm (f (n + 1) - f n) (ENNReal.ofReal q) μ)) :
    let g : α → F := fun x ↦ limUnder atTop (fun n ↦ f n x)
    (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
    MemLp g (ENNReal.ofReal q) μ ∧
    Tendsto (fun n ↦ lpNorm (f n - g) (ENNReal.ofReal q) μ) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ lpNorm (f n) (ENNReal.ofReal q) μ) atTop
      (𝓝 (lpNorm g (ENNReal.ofReal q) μ)) := by
  have hq0 : 0 < q := by linarith
  let d : ℕ → α → ℝ≥0∞ := fun n x ↦ ‖f (n + 1) x - f n x‖ₑ
  have hd_meas : ∀ n, AEMeasurable (d n) μ := fun n ↦
    ((hf (n + 1)).aestronglyMeasurable.sub (hf n).aestronglyMeasurable).eNorm
  have hd_norm : ∀ n, (∫⁻ x, (d n x) ^ q ∂μ) ^ (1 / q) =
      ENNReal.ofReal (lpNorm (f (n + 1) - f n) (ENNReal.ofReal q) μ) := fun n ↦ by
    have hm : MemLp (f (n + 1) - f n) (ENNReal.ofReal q) μ := (hf (n + 1)).sub (hf n)
    rw [← toReal_eLpNorm, ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    rfl
  have hS_ae : ∀ᵐ x ∂μ, (∑' n, d n x) < ⊤ :=
    ae_tsum_lt_top_of_summable_rpow hq d hd_meas _ (fun _ ↦ lpNorm_nonneg) hsum hd_norm
  set g : α → F := fun x ↦ limUnder atTop (fun n ↦ f n x)
  have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
    filter_upwards [hS_ae] with x hx
    have hsumm : Summable (fun n ↦ ‖f (n + 1) x - f n x‖) :=
      summable_of_tsum_ofReal_lt_top (fun _ ↦ norm_nonneg _)
        (by simpa only [ofReal_norm] using hx)
    have hcauchy : CauchySeq (fun n ↦ f n x) := cauchySeq_of_summable_dist (by
      simpa only [dist_eq_norm, norm_sub_rev] using hsumm)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlim : g x = y := hy.limUnder_eq
    rwa [hlim]
  have hg_meas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf n).aestronglyMeasurable) hae_lim
  have htail_bound : ∀ n, eLpNorm (f n - g) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (∑' k, lpNorm (f (n + k + 1) - f (n + k)) (ENNReal.ofReal q) μ) := by
    intro n
    have hpt : ∀ᵐ x ∂μ, ‖f n x - g x‖ₑ ≤ ∑' k, d (n + k) x := by
      filter_upwards [hS_ae, hae_lim] with x hx hlim
      have hsumm : Summable (fun k ↦ ‖f (n + k + 1) x - f (n + k) x‖) :=
        (summable_of_tsum_ofReal_lt_top (a := fun m ↦ ‖f (m + 1) x - f m x‖)
          (fun _ ↦ norm_nonneg _)
          (by simpa only [ofReal_norm] using hx)).comp_injective (add_right_injective n)
      have htele : ∀ K : ℕ, ‖f (n + K) x - f n x‖ ≤
          ∑ k ∈ Finset.range K, ‖f (n + k + 1) x - f (n + k) x‖ := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          have h1 : f (n + (K + 1)) x - f n x =
              (f (n + K + 1) x - f (n + K) x) + (f (n + K) x - f n x) := by
            rw [← add_assoc]
            abel_nf
          rw [h1, Finset.sum_range_succ]
          exact (norm_add_le _ _).trans (by linarith)
      have hle_real : ‖f n x - g x‖ ≤ ∑' k, ‖f (n + k + 1) x - f (n + k) x‖ := by
        rw [norm_sub_rev]
        have h1 : Tendsto (fun K ↦ ‖f (n + K) x - f n x‖) atTop (𝓝 ‖g x - f n x‖) := by
          simpa only [Function.comp_def, add_comm] using
            ((hlim.comp (tendsto_add_atTop_nat n)).sub_const (f n x)).norm
        have h2 : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, ‖f (n + k + 1) x - f (n + k) x‖)
            atTop (𝓝 (∑' k, ‖f (n + k + 1) x - f (n + k) x‖)) :=
          hsumm.hasSum.tendsto_sum_nat
        exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall htele)
      calc ‖f n x - g x‖ₑ = ENNReal.ofReal ‖f n x - g x‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (∑' k, ‖f (n + k + 1) x - f (n + k) x‖) :=
            ENNReal.ofReal_le_ofReal hle_real
        _ = ∑' k, d (n + k) x := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm]
            exact tsum_congr fun k ↦ ofReal_norm _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top ((hf n).aestronglyMeasurable.sub hg_meas),
      ENNReal.toReal_ofReal hq0.le]
    calc (∫⁻ x, ‖f n x - g x‖ₑ ^ q ∂μ) ^ (1 / q)
        ≤ (∫⁻ x, (∑' k, d (n + k) x) ^ q ∂μ) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (lintegral_mono_ae (hpt.mono fun x hx ↦
            ENNReal.rpow_le_rpow hx hq0.le)) (by positivity)
      _ ≤ ∑' k, (∫⁻ x, (d (n + k) x) ^ q ∂μ) ^ (1 / q) :=
          eLpNorm_tsum_enorm_le hq (fun k ↦ d (n + k)) (fun k ↦ hd_meas (n + k))
      _ = ENNReal.ofReal (∑' k, lpNorm (f (n + k + 1) - f (n + k)) (ENNReal.ofReal q) μ) := by
          simp_rw [hd_norm]
          exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ lpNorm_nonneg)
            (hsum.comp_injective (add_right_injective n))).symm
  have hg_mem : MemLp g (ENNReal.ofReal q) μ := by
    have h0 : MemLp (f 0 - g) (ENNReal.ofReal q) μ :=
      memLp_iff.2 ((htail_bound 0).trans_lt ENNReal.ofReal_lt_top)
    have heq : g = f 0 - (f 0 - g) := by ext x; simp
    rw [heq]
    exact (hf 0).sub h0
  have htend0 : Tendsto (fun n ↦ lpNorm (f n - g) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
    have htail_zero : Tendsto (fun n ↦ ∑' k, lpNorm (f (n + k + 1) - f (n + k))
        (ENNReal.ofReal q) μ) atTop (𝓝 0) :=
      tendsto_tsum_tail_zero hsum
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) htail_zero
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail_bound n)
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ lpNorm_nonneg)] at htr
  have htend_norm : Tendsto (fun n ↦ lpNorm (f n) (ENNReal.ofReal q) μ) atTop
      (𝓝 (lpNorm g (ENNReal.ofReal q) μ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend0) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := abs_lpNorm_sub_le_of_one_le hq (hf n) hg_mem
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg] at h2
    exact h1.trans_lt h2
  exact ⟨hae_lim, hg_mem, htend0, htend_norm⟩

/-- **Slicewise fast-Cauchy convergence on product measure spaces**: if
$\sum_n \|f_{n+1} - f_n\|_{L^q(\mu \otimes \nu)} < \infty$ for $1 \le q$ and $s$-finite $\nu$,
then for $\mu$-a.e. $t \in \alpha$, the slices $f_n(t, \cdot)$ converge in $L^q(\nu)$ to
$g(t, \cdot) = \lim_n f_n(t, \cdot)$. -/
theorem ae_slice_fastCauchy_prod_tendsto {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [CompleteSpace F] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {q : ℝ} (hq : 1 ≤ q) (f : ℕ → α × β → F)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal q) (μ.prod ν))
    (hsum : Summable (fun n ↦ lpNorm (f (n + 1) - f n) (ENNReal.ofReal q) (μ.prod ν))) :
    let g : α × β → F := fun z ↦ limUnder atTop (fun n ↦ f n z)
    ∀ᵐ t ∂μ,
      MemLp (fun x ↦ g (t, x)) (ENNReal.ofReal q) ν ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ f n (t, x) - g (t, x)) (ENNReal.ofReal q) ν)
        atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hslice_mem : ∀ n, ∀ᵐ t ∂μ, MemLp (fun x ↦ f n (t, x)) (ENNReal.ofReal q) ν := by
    intro n
    have hfn := hf n
    have hlt : ∫⁻ t, (∫⁻ x, ‖f n (t, x)‖ₑ ^ q ∂ν) ∂μ < ⊤ := by
      have he := hfn.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
          ENNReal.ofReal_ne_top hfn.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le,
        lintegral_prod _ (hfn.aestronglyMeasurable.eNorm.pow_const q)] at he
      by_contra hge
      have htop : ∫⁻ t, (∫⁻ x, ‖f n (t, x)‖ₑ ^ q ∂ν) ∂μ = ⊤ := top_le_iff.1 (le_of_not_gt hge)
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at he
      exact lt_irrefl _ he
    filter_upwards [hfn.aestronglyMeasurable.prodMk_left,
      ae_lt_top' ((hfn.aestronglyMeasurable.eNorm.pow_const q).lintegral_prod_right') hlt.ne]
      with t ht_m ht_fin
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top ht_m,
      ENNReal.toReal_ofReal hq0.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ht_fin.ne
  let d : ℕ → α → ℝ≥0∞ := fun n t ↦
    (∫⁻ x, ‖f (n + 1) (t, x) - f n (t, x)‖ₑ ^ q ∂ν) ^ (1 / q)
  have hd_meas : ∀ n, AEMeasurable (d n) μ := fun n ↦ by
    have hm := (hf (n + 1)).sub (hf n)
    exact ((hm.aestronglyMeasurable.eNorm.pow_const q).lintegral_prod_right').pow_const (1 / q)
  have hd_norm : ∀ n, (∫⁻ t, (d n t) ^ q ∂μ) ^ (1 / q) =
      ENNReal.ofReal (lpNorm (f (n + 1) - f n) (ENNReal.ofReal q) (μ.prod ν)) := fun n ↦ by
    have hm := (hf (n + 1)).sub (hf n)
    have hpow : ∀ t, (d n t) ^ q = ∫⁻ x, ‖f (n + 1) (t, x) - f n (t, x)‖ₑ ^ q ∂ν := fun t ↦ by
      dsimp only [d]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    simp_rw [hpow]
    rw [← toReal_eLpNorm, ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le,
      lintegral_prod _ (hm.aestronglyMeasurable.eNorm.pow_const q)]
    rfl
  have hS_ae : ∀ᵐ t ∂μ, (∑' n, d n t) < ⊤ :=
    ae_tsum_lt_top_of_summable_rpow hq d hd_meas _ (fun _ ↦ lpNorm_nonneg) hsum hd_norm
  filter_upwards [ae_all_iff.2 hslice_mem, hS_ae] with t ht_mem ht_fin
  have ht_sum : Summable (fun n ↦ lpNorm (fun x ↦ f (n + 1) (t, x) - f n (t, x))
      (ENNReal.ofReal q) ν) := by
    refine summable_of_tsum_ofReal_lt_top (fun _ ↦ lpNorm_nonneg) ?_
    refine lt_of_le_of_lt (le_of_eq (tsum_congr fun n ↦ ?_)) ht_fin
    have hdiff : MemLp (fun x ↦ f (n + 1) (t, x) - f n (t, x)) (ENNReal.ofReal q) ν :=
      (ht_mem (n + 1)).sub (ht_mem n)
    rw [← toReal_eLpNorm, ENNReal.ofReal_toReal hdiff.eLpNorm_lt_top.ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hdiff.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
  have hres := fastCauchy_lp_tendsto hq (fun n x ↦ f n (t, x)) ht_mem ht_sum
  exact ⟨hres.2.1, hres.2.2.1⟩

/-- **Slicewise a.e.-$t$ fast-Cauchy convergence on balls**: if
$\sum_n \|f_{n+1} - f_n\|_{L^q(\mathbb{T}_T \times B_R)} < \infty$ for $1 \le q$, then for
Haar-a.e. $t \in \mathbb{T}_T$, the slices $f_n(t, \cdot)$ converge in $L^q(B_R)$ to
$g(t, \cdot) = \lim_n f_n(t, \cdot)$. -/
theorem ae_slice_fastCauchy_ball_tendsto {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {T q R : ℝ} [Fact (0 < T)] (hq : 1 ≤ q) (f : ℕ → AddCircle T × Euclid3 → F)
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal q)
      ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)))
    (hsum : Summable (fun n ↦ lpNorm (f (n + 1) - f n) (ENNReal.ofReal q)
      ((torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R)))) :
    let g : AddCircle T × Euclid3 → F := fun z ↦ limUnder atTop (fun n ↦ f n z)
    ∀ᵐ t ∂(@AddCircle.haarAddCircle T _),
      MemLp (fun x ↦ g (t, x)) (ENNReal.ofReal q) (volume.restrict (Metric.ball 0 R)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ f n (t, x) - g (t, x)) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball 0 R))) atTop (𝓝 0) := by
  have hprod_eq : (torusSpaceMeasure T).restrict (Set.univ ×ˢ Metric.ball 0 R) =
      (@AddCircle.haarAddCircle T _).prod (volume.restrict (Metric.ball 0 R)) := by
    rw [torusSpaceMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod_eq] at hf hsum
  exact ae_slice_fastCauchy_prod_tendsto hq f hf hsum

/-- **Fast-Cauchy completeness in mixed $L^q(\mathbb{T}_T; L^r(\mathbb{R}^3))$**: if
$\sum_n \|f_{n+1} - f_n\|_{L^q_t L^r_x} < \infty$ with $1 \le q, r$ and complete $F$, then
$g(z) := \lim_{n \to \infty} f_n(z)$ belongs to $L^q(\mathbb{T}_T; L^r(\mathbb{R}^3))$ and
$f_n \to g$ in `mixedTorusSpaceLpNorm`. -/
theorem fastCauchy_mixed_tendsto {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {T q r : ℝ} [Fact (0 < T)] (hq : 1 ≤ q) (hr : 1 ≤ r) (f : ℕ → AddCircle T × Euclid3 → F)
    (hf : ∀ n, MemMixedTorusSpaceLp T q r (f n))
    (hsum : Summable (fun n ↦ mixedTorusSpaceLpNorm T q r (f (n + 1) - f n))) :
    let g : AddCircle T × Euclid3 → F := fun z ↦ limUnder atTop (fun n ↦ f n z)
    (∀ᵐ z ∂(torusSpaceMeasure T), Tendsto (fun n ↦ f n z) atTop (𝓝 (g z))) ∧
    MemMixedTorusSpaceLp T q r g ∧
    Tendsto (fun n ↦ mixedTorusSpaceLpNorm T q r (f n - g)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ mixedTorusSpaceLpNorm T q r (f n)) atTop
      (𝓝 (mixedTorusSpaceLpNorm T q r g)) := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  let d : ℕ → AddCircle T → ℝ≥0∞ := fun n t ↦
    ENNReal.ofReal (lpNorm (fun x ↦ f (n + 1) (t, x) - f n (t, x)) (ENNReal.ofReal r) volume)
  have hd_meas : ∀ n, AEMeasurable (d n) (@AddCircle.haarAddCircle T _) := fun n ↦
    (memMixedTorusSpaceLp_sub hr
      (hf (n + 1)) (hf n)).2.2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hd_norm : ∀ n, (∫⁻ t, (d n t) ^ q ∂(@AddCircle.haarAddCircle T _)) ^ (1 / q) =
      ENNReal.ofReal (mixedTorusSpaceLpNorm T q r (f (n + 1) - f n)) := fun n ↦ by
    have hm := (memMixedTorusSpaceLp_sub hr (hf (n + 1)) (hf n)).2.2
    rw [mixedTorusSpaceLpNorm_def, ← toReal_eLpNorm, ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    congr 1
    refine lintegral_congr fun t ↦ ?_
    rw [Real.eNorm_of_nonneg lpNorm_nonneg]
    rfl
  have hS_ae : ∀ᵐ t ∂(@AddCircle.haarAddCircle T _), (∑' n, d n t) < ⊤ :=
    ae_tsum_lt_top_of_summable_rpow hq d hd_meas _
      (fun _ ↦ mixedTorusSpaceLpNorm_nonneg _ _ _ _) hsum hd_norm
  set g : AddCircle T × Euclid3 → F := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hslice_all : ∀ᵐ t ∂(@AddCircle.haarAddCircle T _),
      (∀ᵐ x ∂volume, (∑' n, ‖f (n + 1) (t, x) - f n (t, x)‖ₑ) < ⊤) ∧
      MemLp (fun x ↦ g (t, x)) (ENNReal.ofReal r) volume ∧
      ∀ n, ENNReal.ofReal (lpNorm (fun x ↦ f n (t, x) - g (t, x)) (ENNReal.ofReal r) volume) ≤
        ∑' k, d (n + k) t := by
    filter_upwards [ae_all_iff.2 (fun n ↦ (hf n).2.1), hS_ae] with t ht_mem ht_fin
    let ft : ℕ → Euclid3 → F := fun n x ↦ f n (t, x)
    let gt : Euclid3 → F := fun x ↦ g (t, x)
    have ht_sum : Summable (fun n ↦ lpNorm (ft (n + 1) - ft n) (ENNReal.ofReal r) volume) :=
      summable_of_tsum_ofReal_lt_top (fun _ ↦ lpNorm_nonneg) ht_fin
    have htsum_ae : ∀ᵐ x ∂volume, (∑' n, ‖ft (n + 1) x - ft n x‖ₑ) < ⊤ :=
      ae_tsum_lt_top_of_summable_rpow hr
        (fun n x ↦ ‖ft (n + 1) x - ft n x‖ₑ)
        (fun n ↦
          ((ht_mem (n + 1)).aestronglyMeasurable.sub (ht_mem n).aestronglyMeasurable).eNorm)
        (fun n ↦ lpNorm (ft (n + 1) - ft n) (ENNReal.ofReal r) volume)
        (fun _ ↦ lpNorm_nonneg) ht_sum fun n ↦ by
          have hm := (ht_mem (n + 1)).sub (ht_mem n)
          rw [← toReal_eLpNorm, ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr0).ne'
              ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
            ENNReal.toReal_ofReal hr0.le]
          rfl
    have hfc := fastCauchy_lp_tendsto hr ft ht_mem ht_sum
    refine ⟨htsum_ae, hfc.2.1, fun n ↦ ?_⟩
    have htele : ∀ K : ℕ, lpNorm (ft (n + K) - ft n) (ENNReal.ofReal r) volume ≤
        ∑ k ∈ Finset.range K,
          lpNorm (ft (n + k + 1) - ft (n + k)) (ENNReal.ofReal r) volume := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        have h1 : ft (n + (K + 1)) - ft n =
            (ft (n + K + 1) - ft (n + K)) + (ft (n + K) - ft n) := by
          ext x
          simp only [Pi.sub_apply, Pi.add_apply, ← add_assoc]
          abel_nf
        rw [h1, Finset.sum_range_succ]
        exact (lpNorm_add_le_of_one_le hr ((ht_mem (n + K + 1)).sub (ht_mem (n + K)))
          ((ht_mem (n + K)).sub (ht_mem n))).trans (by linarith)
    have hlim_sub : Tendsto (fun K ↦ lpNorm (ft (n + K) - ft n) (ENNReal.ofReal r) volume) atTop
        (𝓝 (lpNorm (ft n - gt) (ENNReal.ofReal r) volume)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hfc.2.2.1) ε hε
      refine ⟨N, fun K hK ↦ ?_⟩
      rw [Real.dist_eq]
      have hdist_le :
          |lpNorm (ft (n + K) - ft n) (ENNReal.ofReal r) volume -
            lpNorm (ft n - gt) (ENNReal.ofReal r) volume| ≤
          lpNorm (ft (n + K) - gt) (ENNReal.ofReal r) volume := by
        have hneg : lpNorm (ft n - gt) (ENNReal.ofReal r) volume =
            lpNorm (gt - ft n) (ENNReal.ofReal r) volume := by
          change (eLpNorm (ft n - gt) (ENNReal.ofReal r) volume).toReal =
            (eLpNorm (gt - ft n) (ENNReal.ofReal r) volume).toReal
          rw [show ft n - gt = -(gt - ft n) by ext x; simp, eLpNorm_neg]
        rw [hneg]
        have htri := abs_lpNorm_sub_le_of_one_le hr ((ht_mem (n + K)).sub (ht_mem n))
          (hfc.2.1.sub (ht_mem n))
        have hdiff_eq : (ft (n + K) - ft n) - (gt - ft n) = ft (n + K) - gt := by
          ext x; simp
        rwa [hdiff_eq] at htri
      have hN' := hN (n + K) (le_trans hK (Nat.le_add_left K n))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg] at hN'
      exact hdist_le.trans_lt hN'
    have hsum_n := ht_sum.comp_injective (add_right_injective n)
    have hle_real : lpNorm (ft n - gt) (ENNReal.ofReal r) volume ≤
        ∑' k, lpNorm (ft (n + k + 1) - ft (n + k)) (ENNReal.ofReal r) volume :=
      le_of_tendsto_of_tendsto hlim_sub hsum_n.hasSum.tendsto_sum_nat (Eventually.of_forall htele)
    calc ENNReal.ofReal (lpNorm (ft n - gt) (ENNReal.ofReal r) volume)
        ≤ ENNReal.ofReal (∑' k, lpNorm (ft (n + k + 1) - ft (n + k))
            (ENNReal.ofReal r) volume) := ENNReal.ofReal_le_ofReal hle_real
      _ = ∑' k, d (n + k) t :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ lpNorm_nonneg) hsum_n
  have hae_prod :
      ∀ᵐ z ∂(torusSpaceMeasure T), Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := by
    let S : AddCircle T × Euclid3 → ℝ≥0∞ :=
      fun z ↦ ∑' n, ‖f (n + 1) z - f n z‖ₑ
    have hS_aem : AEMeasurable S (torusSpaceMeasure T) :=
      AEMeasurable.tsum fun n ↦ ((hf (n + 1)).1.sub (hf n).1).eNorm
    let Sm : AddCircle T × Euclid3 → ℝ≥0∞ := hS_aem.mk S
    have hSm_eq : S =ᵐ[torusSpaceMeasure T] Sm := hS_aem.ae_eq_mk
    have hSm_fin : ∀ᵐ z ∂(torusSpaceMeasure T), Sm z < ⊤ := by
      rw [torusSpaceMeasure_def, Measure.ae_prod_iff_ae_ae
        (measurableSet_lt hS_aem.measurable_mk measurable_const)]
      filter_upwards [hslice_all, Measure.ae_ae_of_ae_prod hSm_eq] with t ht hteq
      filter_upwards [ht.1, hteq] with x hx hxeq
      change Sm (t, x) < ⊤
      rwa [← hxeq]
    filter_upwards [hSm_fin, hSm_eq] with z hz hzeq
    have hS_lt : S z < ⊤ := by rwa [hzeq]
    have hsumm : Summable (fun n ↦ ‖f (n + 1) z - f n z‖) :=
      summable_of_tsum_ofReal_lt_top (fun _ ↦ norm_nonneg _)
        (by simpa only [ofReal_norm] using hS_lt)
    have hcauchy : CauchySeq (fun n ↦ f n z) := cauchySeq_of_summable_dist (by
      simpa only [dist_eq_norm, norm_sub_rev] using hsumm)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlim : g z = y := hy.limUnder_eq
    rwa [hlim]
  have hg_meas : AEStronglyMeasurable g (torusSpaceMeasure T) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf n).1) hae_prod
  have htail_bound : ∀ n,
      eLpNorm (fun t ↦ lpNorm (fun x ↦ (f n - g) (t, x)) (ENNReal.ofReal r) volume)
        (ENNReal.ofReal q) (@AddCircle.haarAddCircle T _) ≤
      ENNReal.ofReal (∑' k, mixedTorusSpaceLpNorm T q r (f (n + k + 1) - f (n + k))) := by
    intro n
    have hsm := aestronglyMeasurable_lpNorm_slice hr0 ((hf n).1.sub hg_meas)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq0).ne'
        ENNReal.ofReal_ne_top hsm,
      ENNReal.toReal_ofReal hq0.le]
    calc (∫⁻ t, ‖lpNorm (fun x ↦ (f n - g) (t, x)) (ENNReal.ofReal r) volume‖ₑ ^ q
            ∂(@AddCircle.haarAddCircle T _)) ^ (1 / q)
        ≤ (∫⁻ t, (∑' k, d (n + k) t) ^ q ∂(@AddCircle.haarAddCircle T _)) ^ (1 / q) := by
          refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
          filter_upwards [hslice_all] with t ht
          rw [Real.eNorm_of_nonneg lpNorm_nonneg]
          exact ENNReal.rpow_le_rpow (ht.2.2 n) hq0.le
      _ ≤ ∑' k, (∫⁻ t, (d (n + k) t) ^ q ∂(@AddCircle.haarAddCircle T _)) ^ (1 / q) :=
          eLpNorm_tsum_enorm_le hq (fun k ↦ d (n + k)) (fun k ↦ hd_meas (n + k))
      _ = ENNReal.ofReal (∑' k, mixedTorusSpaceLpNorm T q r (f (n + k + 1) - f (n + k))) := by
          simp_rw [hd_norm]
          exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mixedTorusSpaceLpNorm_nonneg _ _ _ _)
            (hsum.comp_injective (add_right_injective n))).symm
  have hg_mem : MemMixedTorusSpaceLp T q r g := by
    have h0 : MemMixedTorusSpaceLp T q r (f 0 - g) :=
      ⟨(hf 0).1.sub hg_meas,
        by filter_upwards [(hf 0).2.1, hslice_all] with t ht0 htg; exact ht0.sub htg.2.1,
        memLp_iff.2 ((htail_bound 0).trans_lt ENNReal.ofReal_lt_top)⟩
    have heq : g = f 0 - (f 0 - g) := by ext z; simp
    rw [heq]
    exact memMixedTorusSpaceLp_sub hr (hf 0) h0
  have htend0 : Tendsto (fun n ↦ mixedTorusSpaceLpNorm T q r (f n - g)) atTop (𝓝 0) := by
    have htail_zero : Tendsto (fun n ↦ ∑' k, mixedTorusSpaceLpNorm T q r
        (f (n + k + 1) - f (n + k))) atTop (𝓝 0) :=
      tendsto_tsum_tail_zero hsum
    refine squeeze_zero (fun _ ↦ mixedTorusSpaceLpNorm_nonneg _ _ _ _) (fun n ↦ ?_) htail_zero
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail_bound n)
    rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ mixedTorusSpaceLpNorm_nonneg _ _ _ _)] at htr
  have htend_norm : Tendsto (fun n ↦ mixedTorusSpaceLpNorm T q r (f n)) atTop
      (𝓝 (mixedTorusSpaceLpNorm T q r g)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend0) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := abs_mixedTorusSpaceLpNorm_sub_le hq hr (hf n) hg_mem
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mixedTorusSpaceLpNorm_nonneg _ _ _ _)] at h2
    exact h1.trans_lt h2
  exact ⟨hae_prod, hg_mem, htend0, htend_norm⟩

end MixedLpAndFastCauchy

end PaperLib.Analysis.StokesOseenExterior
