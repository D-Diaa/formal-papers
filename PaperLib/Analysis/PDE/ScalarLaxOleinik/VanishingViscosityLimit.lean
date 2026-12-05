/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.ViscousUniqueness
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.ViscousEntropy

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Helly Compactness and Vanishing-Viscosity Convergence to Kružkov Entropy Solutions

Establishes the Helly selection theorem for bounded antitone sequences on $\mathbb{R}$, uniform
$C^{1/2}_t([a, \infty); L^1([-R, R]))$ time-equicontinuity for uniformly bounded classical viscous
solutions satisfying a one-sided Oleĭnik bound, subsequential compactness to a global
one-dimensional Kružkov entropy solution, and full vanishing-viscosity convergence in
$L^1_{\mathrm{loc}}(\mathbb{R})$ as $\varepsilon \to 0^+$ (under standard Lean axioms).

## Main declarations

* `PaperLib.ConservationLaw.helly_selection_antitone`: Helly selection theorem for pointwise-bounded
  sequences of antitone functions on $\mathbb{R}$.
* `PaperLib.ConservationLaw.integral_abs_sub_time_le_of_oleinik`: uniform $C^{1/2}_t([a, \infty);
  L^1([-R, R]))$ time-equicontinuity for bounded classical viscous solutions with lower Oleĭnik
  bound $1 / (c t)$.
* `PaperLib.ConservationLaw.exists_subseq_isKruzkovEntropySolution1D_of_vanishingViscosity`:
  subsequential
  vanishing-viscosity compactness to a global 1D Kružkov entropy solution.
* `PaperLib.ConservationLaw.tendsto_l1_vanishingViscosity_of_oleinik`: full $L^1(K)$
  vanishing-viscosity
  convergence as $\varepsilon \to 0^+$ to the unique 1D Kružkov entropy solution.
-/

public section
noncomputable section
open ConservationLaw

namespace PaperLib.ConservationLaw
open MeasureTheory Filter Set Topology TauCeti.PDE
open scoped ENNReal ContDiff

/-! ### Section 1: Helly Selection Theorem for Bounded Antitone Sequences -/

private lemma exists_antitone_ae_tendsto_of_rat_tendsto
    {g : ℕ → ℝ → ℝ} (hanti : ∀ n, Antitone (g n)) {h : ℚ → ℝ}
    (hrat : ∀ q : ℚ, Tendsto (fun n ↦ g n (q : ℝ)) atTop (𝓝 (h q))) :
    ∃ glim : ℝ → ℝ, Antitone glim ∧
      ∀ᵐ x ∂volume, Tendsto (fun n ↦ g n x) atTop (𝓝 (glim x)) := by
  have hh_anti : Antitone h := fun _ _ hq ↦
    le_of_tendsto_of_tendsto (hrat _) (hrat _)
      (Eventually.of_forall fun n ↦ hanti n (by exact_mod_cast hq))
  let S : ℝ → Set ℝ := fun x ↦ (fun q : ℚ ↦ h q) '' {q : ℚ | (q : ℝ) ≤ x}
  have hS_ne : ∀ x, (S x).Nonempty := fun x ↦ let ⟨q, hq⟩ := exists_rat_lt x; ⟨h q, q, hq.le, rfl⟩
  have hS_bdd : ∀ x, BddBelow (S x) := fun x ↦ by
    obtain ⟨r, hr⟩ := exists_rat_gt x
    exact ⟨h r, by rintro _ ⟨q, hq, rfl⟩; exact hh_anti (by exact_mod_cast (hq.trans hr.le))⟩
  let glim : ℝ → ℝ := fun x ↦ sInf (S x)
  have hglim_anti : Antitone glim := fun _ _ hx ↦
    csInf_le_csInf (hS_bdd _) (hS_ne _) (image_mono fun _ hq ↦ le_trans hq hx)
  have hglim_rat : ∀ q : ℚ, glim (q : ℝ) = h q := fun q ↦
    le_antisymm (csInf_le (hS_bdd _) ⟨q, show (q : ℝ) ≤ (q : ℝ) from le_rfl, rfl⟩)
      (le_csInf (hS_ne _) (by rintro _ ⟨r, hr, rfl⟩; exact hh_anti (by exact_mod_cast hr)))
  refine ⟨glim, hglim_anti, (ae_iff.mpr (hglim_anti.countable_not_continuousAt.measure_zero _)).mono
    fun x hx ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (sub_lt_self x hδ_pos)
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ_pos)
  have hq_bd : ∀ q : ℚ, x - δ < q → (q : ℝ) < x + δ → |h q - glim x| < ε / 2 := fun q hlo hhi ↦ by
    rw [← hglim_rat q, ← Real.dist_eq]
    exact hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h1 := hq_bd q₁ hq₁_gt (by linarith); have h2 := hq_bd q₂ (by linarith) hq₂_lt
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hrat q₁) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hrat q₂) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hg₁ := hN₁ n (le_of_max_le_left hn); have hg₂ := hN₂ n (le_of_max_le_right hn)
  have hlo := hanti n hq₂_gt.le; have hhi := hanti n hq₁_lt.le
  rw [Real.dist_eq, abs_lt] at hg₁ hg₂ ⊢; rw [abs_lt] at h1 h2; constructor <;> linarith

/-- **Helly selection theorem for bounded antitone sequences**: every sequence of antitone
functions on $\mathbb{R}$ that is pointwise bounded at every rational point admits a strictly
increasing subsequence converging Lebesgue almost everywhere to an antitone limit. -/
theorem helly_selection_antitone
    {g : ℕ → ℝ → ℝ} (hanti : ∀ n, Antitone (g n))
    (hbdd : ∀ q : ℚ, ∃ B : ℝ, ∀ n, |g n (q : ℝ)| ≤ B) :
    ∃ (φ : ℕ → ℕ) (glim : ℝ → ℝ),
      StrictMono φ ∧ Antitone glim ∧
      ∀ᵐ x ∂volume, Tendsto (fun k ↦ g (φ k) x) atTop (𝓝 (glim x)) := by
  choose B hB using hbdd
  obtain ⟨h, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_univ_pi fun q : ℚ ↦
    isCompact_Icc (a := -B q) (b := B q)).isSeqCompact
      (x := fun n (q : ℚ) ↦ g n (q : ℝ)) (fun n q _ ↦ abs_le.mp (hB q n))
  obtain ⟨glim, hglim_anti, hglim_ae⟩ :=
    exists_antitone_ae_tendsto_of_rat_tendsto (fun k ↦ hanti (φ k)) (tendsto_pi_nhds.mp hφ_lim)
  exact ⟨φ, glim, hφ_mono, hglim_anti, hglim_ae⟩

/-! ### Section 2: Mollifiers, Spatial $W^{1,1}$ Estimates, and Time-Equicontinuity -/

private lemma one_le_two_enat : (1 : WithTop ℕ∞) ≤ 2 := by norm_num

private lemma two_le_infty_enat : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp

private lemma one_le_infty_enat : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp

private lemma one_ne_zero_enat : (1 : WithTop ℕ∞) ≠ 0 := by norm_num

private lemma two_ne_zero_enat : (2 : WithTop ℕ∞) ≠ 0 := by norm_num

private lemma infty_ne_zero_enat : (∞ : WithTop ℕ∞) ≠ 0 := by simp

private lemma int_Icc_const {a b C : ℝ} : IntegrableOn (fun _ : ℝ ↦ C) (Icc a b) volume :=
  integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)

private lemma int_Icc_of_cont {a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g (Icc a b) volume := hg.continuousOn.integrableOn_compact isCompact_Icc

private lemma int_prod_Icc_of_cont {a₁ b₁ a₂ b₂ : ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Integrable g ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma exists_abs_bound_on_Icc {g : ℝ → ℝ} (hg : Continuous g) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (-M) M, |g x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max 0 B, le_max_left _ _, fun x hx ↦
    (by simpa [Real.norm_eq_abs] using hB x hx : |g x| ≤ B).trans (le_max_right _ _)⟩

private lemma integrableOn_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {g : α → ℝ} {C : ℝ} (hs : μ s ≠ ⊤) (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable g (μ.restrict s)) (hb : ∀ᵐ x ∂μ.restrict s, |g x| ≤ C) :
    IntegrableOn g s μ :=
  Integrable.mono (integrableOn_const (C := C) (s := s) (μ := μ) (hs := hs)) hm
    (hb.mono fun x hx ↦ by rwa [Real.norm_eq_abs, Real.norm_of_nonneg hC])

private lemma integrable_of_bdd_zero_outside {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs_m : MeasurableSet s) (hs : μ s ≠ ⊤) {g : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable g μ) (hb : ∀ᵐ x ∂μ.restrict s, |g x| ≤ C)
    (hz : ∀ x, x ∉ s → g x = 0) : Integrable g μ :=
  ((integrable_indicator_iff hs_m).mpr (integrableOn_of_ae_abs_le hs hC hm.restrict hb)).congr
    (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ s <;> [exact indicator_of_mem hx g; rw [indicator_of_notMem hx, hz x hx]])

private lemma integral_eq_setIntegral_of_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {g : α → ℝ} (hz : ∀ x, x ∉ s → g x = 0) :
    ∫ x, g x ∂μ = ∫ x in s, g x ∂μ := by
  rw [← integral_indicator hs]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx, hz])

private lemma abs_ge_of_notMem_Icc {r x : ℝ} (hx : x ∉ Icc (-r) r) : r ≤ |x| :=
  le_of_not_gt fun h ↦ hx (abs_le.mp h.le)

private lemma abs_ge_of_sub_notMem_Icc {R δ x y : ℝ} (hδ1 : δ ≤ 1)
    (hx : x ∈ Icc (-R) R) (hy : y ∉ Icc (-R - 1) (R + 1)) : δ ≤ |x - y| :=
  le_of_not_gt fun h ↦ hy ⟨by linarith [hx.1, (abs_le.mp (h.le.trans hδ1)).2],
    by linarith [hx.2, (abs_le.mp (h.le.trans hδ1)).1]⟩

private lemma integrableOn_abs_sub_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {M B : ℝ} {f g h : α → ℝ} (hs : μ s ≠ ⊤) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∀ x, |f x| ≤ M) (hgb : ∀ x, |g x| ≤ M) (hhb : ∀ x, 0 ≤ h x ∧ h x ≤ B) :
    IntegrableOn (fun x ↦ |f x - g x| * h x) s μ :=
  integrableOn_of_ae_abs_le hs (C := 2 * M * B) (by positivity)
    ((continuous_abs.measurable.comp (hf.sub hg)).mul hh).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [abs_mul, abs_abs, abs_of_nonneg (hhb x).1]
      exact mul_le_mul (by linarith [abs_sub (f x) (g x), hfb x, hgb x])
        (hhb x).2 (hhb x).1 (by positivity))

private def unitBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def mollKernel (x : ℝ) : ℝ := unitBump.normed volume x

private def mollScaled (δ x : ℝ) : ℝ := δ⁻¹ * mollKernel (x / δ)

private lemma contDiff_mollKernel : ContDiff ℝ ∞ mollKernel := unitBump.contDiff_normed

private lemma mollKernel_nonneg (x : ℝ) : 0 ≤ mollKernel x := unitBump.nonneg_normed x

private lemma integral_mollKernel : ∫ x : ℝ, mollKernel x = 1 := unitBump.integral_normed

private lemma contDiff_mollScaled {δ : ℝ} : ContDiff ℝ ∞ (mollScaled δ) :=
  contDiff_const.mul (contDiff_mollKernel.comp (contDiff_id.div_const δ))

private lemma mollScaled_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ mollScaled δ x :=
  mul_nonneg (inv_nonneg.mpr hδ.le) (mollKernel_nonneg _)

private lemma mollScaled_neg (δ x : ℝ) : mollScaled δ (-x) = mollScaled δ x := by
  simp [mollScaled, mollKernel, ContDiffBump.normed_def, neg_div, unitBump.neg]

private lemma mollScaled_zero_of_abs_ge {δ x : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x|) :
    mollScaled δ x = 0 := by
  have hz : unitBump (x / δ) = 0 := Function.notMem_support.mp (by
    rw [unitBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt,
      show unitBump.rOut = 1 from rfl]
    rwa [abs_div, abs_of_pos hδ, one_le_div hδ])
  rw [mollScaled, mollKernel, ContDiffBump.normed_def, hz, zero_div, mul_zero]

private lemma hasCompactSupport_mollScaled {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (mollScaled δ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦ by
    by_contra hnot; exact hx (mollScaled_zero_of_abs_ge hδ (abs_ge_of_notMem_Icc hnot))

private lemma integral_mollScaled {δ : ℝ} (hδ : 0 < δ) : ∫ x : ℝ, mollScaled δ x = 1 := by
  unfold mollScaled
  rw [integral_const_mul, Measure.integral_comp_div mollKernel δ, smul_eq_mul, abs_of_pos hδ,
    integral_mollKernel, mul_one, inv_mul_cancel₀ hδ.ne']

private lemma setIntegral_Icc_mollScaled {δ : ℝ} (hδ : 0 < δ) :
    ∫ z in Icc (-δ) δ, mollScaled δ z = 1 := by
  rw [← integral_eq_setIntegral_of_zero measurableSet_Icc
    fun z hz ↦ mollScaled_zero_of_abs_ge hδ (abs_ge_of_notMem_Icc hz), integral_mollScaled hδ]

private lemma integral_abs_deriv_mollScaled {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, |deriv (mollScaled δ) x| = δ⁻¹ * ∫ y : ℝ, |deriv mollKernel y| := by
  have hd : ∀ x, deriv (mollScaled δ) x = δ⁻¹ * (deriv mollKernel (x / δ) * δ⁻¹) := fun x ↦ by
    have h := (((contDiff_mollKernel.differentiable infty_ne_zero_enat (x / δ)).hasDerivAt).comp x
      ((hasDerivAt_id x).div_const δ)).const_mul δ⁻¹
    change deriv (fun y ↦ δ⁻¹ * mollKernel (y / δ)) x = _
    simpa only [one_div, Function.comp_def, id_eq] using h.deriv
  rw [show (fun x ↦ |deriv (mollScaled δ) x|) =
        fun x ↦ (δ⁻¹ * δ⁻¹) * |deriv mollKernel (x / δ)| from funext fun x ↦ by
        rw [hd x, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ)]; ring,
    integral_const_mul, Measure.integral_comp_div (fun y ↦ |deriv mollKernel y|) δ,
    smul_eq_mul, abs_of_pos hδ]
  field_simp [hδ.ne']

private lemma exists_abs_bound_of_compactSupport' {g : ℝ → ℝ} (hg : Continuous g)
    (hcs : HasCompactSupport g) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |g x| ≤ B := by
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (by simpa [Real.norm_eq_abs] using hB x hx : |g x| ≤ B).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_left _ _

private lemma intervalIntegral_abs_deriv_le_of_oleinik {K₀ M a b : ℝ} {v : ℝ → ℝ}
    (hK₀ : 0 ≤ K₀) (hab : a ≤ b) (hv : ContDiff ℝ 1 v)
    (hbdd : ∀ x, |v x| ≤ M) (hol : HasLowerOleinikBound K₀ v 0) :
    ∫ x in a..b, |deriv v x| ≤ 2 * K₀ * (b - a) + 2 * M := by
  have hle : ∀ x, deriv v x ≤ K₀ := fun x ↦
    le_of_tendsto ((hv.differentiable one_ne_zero_enat x).hasDerivAt.tendsto_slope_zero_right) (by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      rw [smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hh]
      simpa using hol x (x + h) (lt_add_of_pos_right x hh))
  have hcont : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    (hcont.abs.intervalIntegrable a b)
    (((continuous_const (y := 2 * K₀)).sub hcont).intervalIntegrable a b) fun x _ ↦ by
      dsimp only [Pi.sub_apply]; have := hle x
      rcases le_total 0 (deriv v x) with h | h <;>
        [rw [abs_of_nonneg h]; rw [abs_of_nonpos h]] <;> linarith
  dsimp only [Pi.sub_apply] at hmono
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hv.differentiable one_ne_zero_enat x).hasDerivAt)
      (hcont.intervalIntegrable a b)] at hmono
  linarith [abs_le.mp (hbdd a), abs_le.mp (hbdd b)]

private lemma setIntegral_abs_shift_sub_le_of_oleinik {K₀ M R h : ℝ} {v : ℝ → ℝ}
    (hK₀ : 0 ≤ K₀) (hR : 0 ≤ R) (hh : |h| ≤ 1) (hv : ContDiff ℝ 1 v)
    (hbdd : ∀ x, |v x| ≤ M) (hol : HasLowerOleinikBound K₀ v 0) :
    ∫ x in Icc (-R) R, |v (x + h) - v x| ≤ |h| * (2 * K₀ * (2 * R + 2) + 2 * M) := by
  have hcont : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have hpt : ∀ x, |v (x + h) - v x| ≤
      |h| * ∫ θ in Icc (0 : ℝ) 1, |deriv v (x + θ * h)| := fun x ↦ by
    have hftc : v (x + h) - v x = ∫ θ in (0 : ℝ)..1, deriv v (x + θ * h) * h := by
      have hd : ∀ θ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ v (x + s * h)) (deriv v (x + θ * h) * h) θ :=
        fun θ _ ↦ ((hv.differentiable one_ne_zero_enat (x + θ * h)).hasDerivAt).comp θ
          (((hasDerivAt_const θ x).add ((hasDerivAt_id θ).mul_const h)).congr_deriv (by ring))
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((hcont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
          continuous_const).intervalIntegrable 0 1)).symm
    rw [hftc, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc
      fun _ _ ↦ by rw [abs_mul, mul_comm]))
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |deriv v (p.1 + p.2 * h)|)
      ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    int_prod_Icc_of_cont
      ((hcont.comp (continuous_fst.add (continuous_snd.mul continuous_const))).abs)
  calc ∫ x in Icc (-R) R, |v (x + h) - v x|
      ≤ ∫ x in Icc (-R) R, |h| * ∫ θ in Icc (0 : ℝ) 1, |deriv v (x + θ * h)| :=
        setIntegral_mono_on (int_Icc_of_cont (((hv.continuous.comp
            (continuous_id.add continuous_const)).sub hv.continuous).abs))
          (hint_prod.integral_prod_left.const_mul |h|) measurableSet_Icc fun x _ ↦ hpt x
    _ = |h| * ∫ θ in Icc (0 : ℝ) 1, ∫ x in Icc (-R) R, |deriv v (x + θ * h)| := by
        rw [integral_const_mul, integral_integral_swap hint_prod]
    _ ≤ |h| * ∫ _θ in Icc (0 : ℝ) 1, (2 * K₀ * (2 * R + 2) + 2 * M) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_prod.integral_prod_right
          int_Icc_const measurableSet_Icc fun θ hθ ↦ ?_) (abs_nonneg h)
        have hth : |θ * h| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hθ.1]
          exact (mul_le_mul_of_nonneg_left hh hθ.1).trans (by linarith [hθ.2])
        calc ∫ x in Icc (-R) R, |deriv v (x + θ * h)|
            = ∫ y in Icc (-R + θ * h) (R + θ * h), |deriv v y| := by
              rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
                intervalIntegral.integral_comp_add_right (fun y ↦ |deriv v y|) (θ * h),
                intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
          _ ≤ ∫ y in Icc (-R - 1) (R + 1), |deriv v y| :=
              setIntegral_mono_set (int_Icc_of_cont hcont.abs)
                (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (Eventually.of_forall fun _ hy ↦
                  ⟨by linarith [hy.1, (abs_le.mp hth).1], by linarith [hy.2, (abs_le.mp hth).2]⟩)
          _ ≤ 2 * K₀ * (2 * R + 2) + 2 * M := by
              rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
              simpa [show (R + 1) - (-R - 1) = 2 * R + 2 by ring] using
                intervalIntegral_abs_deriv_le_of_oleinik hK₀ (by linarith : -R - 1 ≤ R + 1)
                  hv hbdd hol
    _ = |h| * (2 * K₀ * (2 * R + 2) + 2 * M) := by simp

private def mollConv (δ : ℝ) (χ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y : ℝ, mollScaled δ (x - y) * χ y

private lemma mollConv_properties {δ R : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {χ : ℝ → ℝ} (hχ_meas : AEStronglyMeasurable χ volume)
    (hχ_bd : ∀ y, |χ y| ≤ 1) (hχ_zero : ∀ y, y ∉ Icc (-R) R → χ y = 0) :
    ContDiff ℝ 1 (mollConv δ χ) ∧ (∀ x, x ∉ Icc (-R - 1) (R + 1) → mollConv δ χ x = 0) ∧
    HasCompactSupport (mollConv δ χ) ∧
    (∀ x, |deriv (mollConv δ χ) x| ≤ δ⁻¹ * ∫ y : ℝ, |deriv mollKernel y|) := by
  have hχ_int : Integrable χ volume :=
    integrable_of_bdd_zero_outside measurableSet_Icc isCompact_Icc.measure_lt_top.ne zero_le_one
      hχ_meas (Eventually.of_forall hχ_bd) hχ_zero
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_abs_bound_of_compactSupport'
    (contDiff_mollScaled (δ := δ)).continuous (hasCompactSupport_mollScaled hδ)
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_abs_bound_of_compactSupport'
    ((contDiff_mollScaled (δ := δ)).continuous_deriv one_le_infty_enat)
    (hasCompactSupport_mollScaled hδ).deriv
  have hF'_m : ∀ z : ℝ, AEStronglyMeasurable (fun y ↦ deriv (mollScaled δ) (z - y) * χ y) volume :=
    fun _ ↦ (((contDiff_mollScaled.continuous_deriv one_le_infty_enat).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hχ_meas
  have hF'_bd : ∀ z y : ℝ, ‖deriv (mollScaled δ) (z - y) * χ y‖ ≤ B₁ * |χ y| := fun z y ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hB₁ (z - y)) (abs_nonneg _)
  have hderiv : ∀ x,
      HasDerivAt (mollConv δ χ) (∫ y, deriv (mollScaled δ) (x - y) * χ y) x := fun x ↦ by
    have hF_m : ∀ z : ℝ, AEStronglyMeasurable (fun y ↦ mollScaled δ (z - y) * χ y) volume :=
      fun _ ↦ ((contDiff_mollScaled.continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hχ_meas
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
      (F' := fun z y ↦ deriv (mollScaled δ) (z - y) * χ y) (bound := fun y ↦ B₁ * |χ y|)
      univ_mem (Eventually.of_forall hF_m)
      ((hχ_int.norm.const_mul B₀).mono (hF_m x) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB₀ (x - y)) (abs_nonneg _)))
      (hF'_m x) (Eventually.of_forall fun y z _ ↦ hF'_bd z y) (hχ_int.abs.const_mul B₁)
      (Eventually.of_forall fun y z _ ↦ by
        have hd := (((contDiff_mollScaled (δ := δ)).differentiable infty_ne_zero_enat
          (z - y)).hasDerivAt).comp z ((hasDerivAt_id z).sub_const y)
        simpa using hd.mul_const (χ y))).2
  have hcd1 : ContDiff ℝ 1 (mollConv δ χ) := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hderiv x).differentiableAt, by
      rw [show deriv (mollConv δ χ) = fun x ↦ ∫ y, deriv (mollScaled δ) (x - y) * χ y from
        funext fun x ↦ (hderiv x).deriv]
      exact continuous_of_dominated hF'_m (fun x ↦ Eventually.of_forall (hF'_bd x))
        (hχ_int.abs.const_mul B₁) (Eventually.of_forall fun _ ↦
          ((contDiff_mollScaled.continuous_deriv one_le_infty_enat).comp
            (continuous_id.sub continuous_const)).mul continuous_const)⟩
  have hzero : ∀ x, x ∉ Icc (-R - 1) (R + 1) → mollConv δ χ x = 0 := fun x hx ↦
    integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ by
      dsimp only [Pi.zero_apply]
      by_cases hy : y ∈ Icc (-R) R
      · rw [mollScaled_zero_of_abs_ge hδ (abs_sub_comm y x ▸
          abs_ge_of_sub_notMem_Icc hδ1 hy hx), zero_mul]
      · rw [hχ_zero y hy, mul_zero])
  refine ⟨hcd1, hzero, HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦ by
      by_contra hnot; exact hx (hzero x hnot), fun x ↦ ?_⟩
  rw [(hderiv x).deriv, ← integral_abs_deriv_mollScaled hδ]
  have hint1 : Integrable (fun y ↦ |deriv (mollScaled δ) (x - y) * χ y|) volume :=
    (hχ_int.abs.const_mul B₁).mono (continuous_abs.comp_aestronglyMeasurable (hF'_m x))
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (mul_nonneg hB₁_nn (abs_nonneg _))]
        simpa [Real.norm_eq_abs] using hF'_bd x y)
  have hint2 : Integrable (fun y ↦ |deriv (mollScaled δ) (x - y)|) volume :=
    (((contDiff_mollScaled.continuous_deriv one_le_infty_enat).abs.integrable_of_hasCompactSupport
      ((hasCompactSupport_mollScaled hδ).deriv.comp_left abs_zero)).comp_sub_left x)
  calc |∫ y : ℝ, deriv (mollScaled δ) (x - y) * χ y|
      ≤ ∫ y : ℝ, |deriv (mollScaled δ) (x - y) * χ y| := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ, |deriv (mollScaled δ) (x - y)| := integral_mono hint1 hint2 fun y ↦ by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hχ_bd y) (abs_nonneg _)).trans (by simp)
    _ = ∫ z : ℝ, |deriv (mollScaled δ) z| :=
        integral_sub_left_eq_self (fun z ↦ |deriv (mollScaled δ) z|) volume x

private lemma abs_integral_mul_sub_mollConv_le {δ R K₀ M : ℝ} {v χ : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀)
    (hv : ContDiff ℝ 1 v) (hb : ∀ x, |v x| ≤ M) (hol : HasLowerOleinikBound K₀ v 0)
    (hχ_meas : AEStronglyMeasurable χ volume)
    (hχ_bd : ∀ y, |χ y| ≤ 1) (hχ_zero : ∀ y, y ∉ Icc (-R) R → χ y = 0) :
    |∫ x : ℝ, v x * (χ x - mollConv δ χ x)| ≤ δ * (2 * K₀ * (2 * R + 2) + 2 * M) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (v 0)).trans (hb 0)
  have hconv := mollConv_properties hδ hδ1 hχ_meas hχ_bd hχ_zero
  have hint_vχ : Integrable (fun x ↦ v x * χ x) volume :=
    integrable_of_bdd_zero_outside measurableSet_Icc isCompact_Icc.measure_lt_top.ne hM_nn
      (hv.continuous.aestronglyMeasurable.mul hχ_meas)
      (Eventually.of_forall fun x ↦ by
        rw [abs_mul]; exact (mul_le_mul (hb x) (hχ_bd x) (abs_nonneg _) hM_nn).trans (by simp))
      fun x hx ↦ by rw [hχ_zero x hx, mul_zero]
  have hint_vg : Integrable (fun x ↦ v x * mollConv δ χ x) volume :=
    (hv.continuous.mul hconv.1.continuous).integrable_of_hasCompactSupport hconv.2.2.1.mul_left
  have hF_prod : Integrable (fun p : ℝ × ℝ ↦ v p.1 * (mollScaled δ (p.1 - p.2) * χ p.2))
      (volume.prod volume) := by
    obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_abs_bound_of_compactSupport'
      (contDiff_mollScaled (δ := δ)).continuous (hasCompactSupport_mollScaled hδ)
    refine integrable_of_bdd_zero_outside
      (s := Icc (-R - 1) (R + 1) ×ˢ Icc (-R) R) (isCompact_Icc.prod isCompact_Icc).measurableSet
      (by rw [← Measure.volume_eq_prod]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
      (C := M * B₀) (by positivity)
      ((hv.continuous.comp continuous_fst).aestronglyMeasurable.mul
        ((contDiff_mollScaled.continuous.comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
          (hχ_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
      (Eventually.of_forall fun p ↦ by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (hb p.1) (mul_le_mul (hB₀ _) (hχ_bd _) (abs_nonneg _) hB₀_nn)
          (by positivity) hM_nn).trans_eq (by ring))
      fun p hp ↦ by
        by_cases hp2 : p.2 ∈ Icc (-R) R
        · rw [mollScaled_zero_of_abs_ge hδ (abs_sub_comm p.2 p.1 ▸
            abs_ge_of_sub_notMem_Icc hδ1 hp2 fun h1 ↦ hp ⟨h1, hp2⟩), zero_mul, mul_zero]
        · rw [hχ_zero p.2 hp2, mul_zero, mul_zero]
  have hswap_pt : ∀ y : ℝ, ∫ x : ℝ, v x * (mollScaled δ (x - y) * χ y) =
      (∫ z : ℝ, v (y + z) * mollScaled δ z) * χ y := fun y ↦ by
    rw [show (fun x ↦ v x * (mollScaled δ (x - y) * χ y)) =
        fun x ↦ (v x * mollScaled δ (x - y)) * χ y from funext fun _ ↦ by ring,
      integral_mul_const]; congr 1
    exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
      rw [show y + (x + -y) = x by ring, sub_eq_add_neg])).trans
      (integral_add_right_eq_self (μ := volume) (fun z ↦ v (y + z) * mollScaled δ z) (-y))
  have hdiff : ∫ x : ℝ, v x * (χ x - mollConv δ χ x) =
      ∫ y in Icc (-R) R, (∫ z in Icc (-δ) δ, (v y - v (y + z)) * mollScaled δ z) * χ y := by
    rw [show (fun x ↦ v x * (χ x - mollConv δ χ x)) = fun x ↦ v x * χ x - v x * mollConv δ χ x
          from funext fun _ ↦ by ring, integral_sub hint_vχ hint_vg,
      show ∫ x : ℝ, v x * mollConv δ χ x = ∫ y : ℝ, (∫ z : ℝ, v (y + z) * mollScaled δ z) * χ y by
        rw [show (fun x ↦ v x * mollConv δ χ x) = fun x ↦ ∫ y, v x * (mollScaled δ (x - y) * χ y)
              from funext fun x ↦ by simp [mollConv, integral_const_mul],
            integral_integral_swap hF_prod]
        exact integral_congr_ae (Eventually.of_forall hswap_pt),
      ← integral_sub hint_vχ (hF_prod.integral_prod_right.congr (Eventually.of_forall hswap_pt)),
      integral_eq_setIntegral_of_zero measurableSet_Icc
        fun y hy ↦ by rw [hχ_zero y hy, mul_zero, mul_zero, sub_zero]]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    rw [← sub_mul]; congr 1
    conv_lhs => rw [show v y = ∫ z : ℝ, v y * mollScaled δ z by
      rw [integral_const_mul, integral_mollScaled hδ, mul_one]]
    rw [← integral_sub ((contDiff_mollScaled.continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_mollScaled hδ)).const_mul (v y))
      (show Integrable (fun z ↦ v (y + z) * mollScaled δ z) volume from
        ((hv.continuous.comp (continuous_const.add continuous_id)).mul
          contDiff_mollScaled.continuous).integrable_of_hasCompactSupport
          (hasCompactSupport_mollScaled hδ).mul_left),
      integral_eq_setIntegral_of_zero measurableSet_Icc fun z hz ↦ by
        rw [mollScaled_zero_of_abs_ge hδ (abs_ge_of_notMem_Icc hz)]; ring]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
  rw [hdiff]
  have hprod2 : Integrable (fun p : ℝ × ℝ ↦ |v (p.1 + p.2) - v p.1| * mollScaled δ p.2)
      ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-δ) δ))) :=
    int_prod_Icc_of_cont ((((hv.continuous.comp (continuous_fst.add continuous_snd)).sub
      (hv.continuous.comp continuous_fst)).abs).mul
      (contDiff_mollScaled.continuous.comp continuous_snd))
  have hpt_bd : ∀ y : ℝ, |(∫ z in Icc (-δ) δ, (v y - v (y + z)) * mollScaled δ z) * χ y| ≤
      ∫ z in Icc (-δ) δ, |v (y + z) - v y| * mollScaled δ z := fun y ↦ by
    rw [abs_mul]
    exact (mul_le_mul abs_integral_le_integral_abs (hχ_bd y) (abs_nonneg _)
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)).trans_eq (by
        rw [mul_one]; exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦ by
          rw [abs_mul, abs_sub_comm, abs_of_nonneg (mollScaled_nonneg hδ z)])
  have hint_lhs2 : IntegrableOn
      (fun y ↦ |(∫ z in Icc (-δ) δ, (v y - v (y + z)) * mollScaled δ z) * χ y|)
      (Icc (-R) R) volume :=
    hprod2.integral_prod_left.mono (continuous_abs.comp_aestronglyMeasurable
      ((int_prod_Icc_of_cont (a₁ := -R) (b₁ := R) (a₂ := -δ) (b₂ := δ)
        (((hv.continuous.comp continuous_fst).sub
          (hv.continuous.comp (continuous_fst.add continuous_snd))).mul
          ((contDiff_mollScaled (δ := δ)).continuous.comp
            continuous_snd))).integral_prod_left.aestronglyMeasurable.mul hχ_meas.restrict))
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc
          fun z _ ↦ mul_nonneg (abs_nonneg _) (mollScaled_nonneg hδ z))]
        exact hpt_bd y)
  calc |∫ y in Icc (-R) R, (∫ z in Icc (-δ) δ, (v y - v (y + z)) * mollScaled δ z) * χ y|
      ≤ ∫ y in Icc (-R) R, |(∫ z in Icc (-δ) δ, (v y - v (y + z)) * mollScaled δ z) * χ y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y in Icc (-R) R, ∫ z in Icc (-δ) δ, |v (y + z) - v y| * mollScaled δ z :=
        setIntegral_mono_on hint_lhs2 hprod2.integral_prod_left measurableSet_Icc fun y _ ↦ hpt_bd y
    _ = ∫ z in Icc (-δ) δ, (∫ y in Icc (-R) R, |v (y + z) - v y|) * mollScaled δ z := by
        rw [integral_integral_swap hprod2]
        exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ integral_mul_const _ _
    _ ≤ ∫ z in Icc (-δ) δ, (δ * (2 * K₀ * (2 * R + 2) + 2 * M)) * mollScaled δ z :=
        setIntegral_mono_on (hprod2.integral_prod_right.congr
            (Eventually.of_forall fun _ ↦ by dsimp only; exact integral_mul_const _ _))
          ((int_Icc_of_cont contDiff_mollScaled.continuous).const_mul _) measurableSet_Icc
          fun z hz ↦ mul_le_mul_of_nonneg_right
            ((setIntegral_abs_shift_sub_le_of_oleinik hK₀ hR ((abs_le.mpr hz).trans hδ1)
              hv hb hol).trans (mul_le_mul_of_nonneg_right (abs_le.mpr hz) (by positivity)))
            (mollScaled_nonneg hδ z)
    _ = δ * (2 * K₀ * (2 * R + 2) + 2 * M) := by
        rw [integral_const_mul, setIntegral_Icc_mollScaled hδ, mul_one]

private lemma integral_viscous_time_diff_mul_le
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε M K₀ F_M R B_g t₁ t₂ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hK₀ : 0 ≤ K₀) (hFM : 0 ≤ F_M) (hR : 0 ≤ R)
    (hBg : 0 ≤ B_g) (hf_bd : ∀ y ∈ Icc (-M) M, |f y| ≤ F_M)
    {u₀ : ℝ → ℝ} {uε : ℝ → ℝ → ℝ}
    (hu : IsViscousConservationSolutionOn f ε u₀ uε) (hbdd : ∀ t > 0, ∀ x : ℝ, |uε t x| ≤ M)
    (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) (hol : ∀ s ∈ Icc t₁ t₂, HasLowerOleinikBound K₀ (uε s) 0)
    {g : ℝ → ℝ} (hg_cd : ContDiff ℝ 1 g) (hg_zero : ∀ x, x ∉ Icc (-R - 1) (R + 1) → g x = 0)
    (hg_cs : HasCompactSupport g) (hg'_bd : ∀ x, |deriv g x| ≤ B_g) :
    ∫ x : ℝ, (uε t₂ x - uε t₁ x) * g x ≤
      (t₂ - t₁) * B_g * ((2 * R + 2) * F_M + 2 * K₀ * (2 * R + 2) + 2 * M) := by
  have hdt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ uε s p.2) p.1)
      (Ioi (0 : ℝ) ×ˢ univ) :=
    ((hu.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ)
      one_le_two_enat).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ by
        have hd := ((hu.contDiffOn.differentiableOn two_ne_zero_enat).differentiableAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).hasFDerivAt.comp_hasDerivAt p.1
          (show HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 from
            (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
        simpa only [Function.comp_def, Function.uncurry] using hd.deriv
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ uε s p.2) p.1 * g p.2)
      ((volume.restrict (Icc t₁ t₂)).prod (volume.restrict (Icc (-R - 1) (R + 1)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hdt_cont.mono (show Icc t₁ t₂ ×ˢ Icc (-R - 1) (R + 1) ⊆
        Ioi (0 : ℝ) ×ˢ univ from fun _ hp ↦ ⟨lt_of_lt_of_le ht₁ hp.1.1, trivial⟩)).mul
      (hg_cd.continuous.comp continuous_snd).continuousOn).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  rw [integral_eq_setIntegral_of_zero measurableSet_Icc fun x hx ↦ by rw [hg_zero x hx, mul_zero],
    show ∫ x in Icc (-R - 1) (R + 1), (uε t₂ x - uε t₁ x) * g x =
        ∫ s in Icc t₁ t₂, ∫ x in Icc (-R - 1) (R + 1), deriv (fun r ↦ uε r x) s * g x by
      rw [integral_integral_swap hprod_int]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      rw [integral_mul_const]; congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ uε r x) (fun s hs ↦
        (((hu.contDiffOn.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hr ↦
          ⟨hr, trivial⟩).differentiableOn two_ne_zero_enat).differentiableAt
          (isOpen_Ioi.mem_nhds (lt_of_lt_of_le ht₁ (uIcc_of_le ht ▸ hs).1))).hasDerivAt)
        ((hdt_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ (hs : _ ∈ Icc t₁ t₂) ↦
          ⟨lt_of_lt_of_le ht₁ hs.1, trivial⟩).intervalIntegrable_of_Icc ht)).symm]
  refine (setIntegral_mono_on hprod_int.integral_prod_left
    (int_Icc_const (C := B_g * ((2 * R + 2) * F_M + 2 * K₀ * (2 * R + 2) + 2 * M)))
    measurableSet_Icc fun s hs ↦ ?_).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht]; ring)
  have hs_pos : 0 < s := lt_of_lt_of_le ht₁ hs.1
  have hus_cd2 : ContDiff ℝ 2 (uε s) := hu.contDiff_slice hs_pos
  have hus_cd1 : ContDiff ℝ 1 (uε s) := hus_cd2.of_le one_le_two_enat
  have hus'_cd1 : ContDiff ℝ 1 (deriv (uε s)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (uε s) from hus_cd2)).2.2
  have hfus_cd1 : ContDiff ℝ 1 (fun x ↦ f (uε s x)) := hf.comp hus_cd1
  have hibp : ∫ x in Icc (-R - 1) (R + 1), deriv (fun r ↦ uε r x) s * g x =
      ∫ x in Icc (-R - 1) (R + 1), (f (uε s x) - ε * deriv (uε s) x) * deriv g x := by
    let H : ℝ → ℝ := fun x ↦ (ε * deriv (uε s) x - f (uε s x)) * g x
    have h0 : ∫ x : ℝ, (deriv (fun r ↦ uε r x) s * g x -
        (f (uε s x) - ε * deriv (uε s) x) * deriv g x) = 0 := by
      have hd : ∀ x, deriv H x =
          deriv (fun r ↦ uε r x) s * g x - (f (uε s x) - ε * deriv (uε s) x) * deriv g x := by
        intro x
        have h2 : HasDerivAt H
            ((ε * deriv (deriv (uε s)) x - deriv (fun y ↦ f (uε s y)) x) * g x +
              (ε * deriv (uε s) x - f (uε s x)) * deriv g x) x :=
          (((hus'_cd1.differentiable one_ne_zero_enat x).hasDerivAt.const_mul ε).sub
            (hfus_cd1.differentiable one_ne_zero_enat x).hasDerivAt).mul
            (hg_cd.differentiable one_ne_zero_enat x).hasDerivAt
        have hpde := hu.pde_eq hs_pos x; rw [smul_eq_mul] at hpde
        rw [h2.deriv, show ε * deriv (deriv (uε s)) x - deriv (fun y ↦ f (uε s y)) x =
          deriv (fun r ↦ uε r x) s by linarith]; ring
      have hH_cd : ContDiff ℝ 1 H := ((contDiff_const.mul hus'_cd1).sub hfus_cd1).mul hg_cd
      simpa only [hd] using integral_deriv_eq_zero_of_hasCompactSupport hH_cd hg_cs.mul_left
    have hi1 : Integrable (fun x ↦ deriv (fun r ↦ uε r x) s * g x) volume :=
      ((continuousOn_univ.mp (hdt_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ _ ↦ ⟨hs_pos, trivial⟩)).mul
        hg_cd.continuous).integrable_of_hasCompactSupport hg_cs.mul_left
    have hi2 : Integrable (fun x ↦ (f (uε s x) - ε * deriv (uε s) x) * deriv g x) volume :=
      ((hfus_cd1.continuous.sub (continuous_const.mul hus'_cd1.continuous)).mul
        (hg_cd.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hg_cs.deriv.mul_left
    rw [integral_sub hi1 hi2] at h0
    rw [← integral_eq_setIntegral_of_zero measurableSet_Icc
          fun x hx ↦ by rw [hg_zero x hx, mul_zero],
        ← integral_eq_setIntegral_of_zero measurableSet_Icc fun x hx ↦ by
          have hev : g =ᶠ[𝓝 x] fun _ ↦ 0 :=
            mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hx) fun y hy ↦ hg_zero y hy
          rw [hev.deriv_eq, deriv_const, mul_zero]]
    linarith
  rw [hibp]
  have hint_d : IntegrableOn (fun x ↦ |deriv (uε s) x|) (Icc (-R - 1) (R + 1)) volume :=
    int_Icc_of_cont hus'_cd1.continuous.abs
  have h1 : ∫ x in Icc (-R - 1) (R + 1), (f (uε s x) - ε * deriv (uε s) x) * deriv g x ≤
      B_g * ∫ x in Icc (-R - 1) (R + 1), (F_M + |deriv (uε s) x|) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (int_Icc_of_cont ((hfus_cd1.continuous.sub
      (continuous_const.mul hus'_cd1.continuous)).mul (hg_cd.continuous_deriv le_rfl)))
      ((int_Icc_const.add hint_d).const_mul B_g) measurableSet_Icc
      fun x _ ↦ (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm B_g]
    refine mul_le_mul ((abs_sub _ _).trans ?_) (hg'_bd x) (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_of_pos hε]
    exact add_le_add (hf_bd _ (abs_le.mp (hbdd s hs_pos x)))
      ((mul_le_mul_of_nonneg_right hε1 (abs_nonneg _)).trans (by simp))
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hBg)
  rw [integral_add int_Icc_const hint_d, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith)]
  have hd := intervalIntegral_abs_deriv_le_of_oleinik hK₀ (by linarith : -R - 1 ≤ R + 1)
    hus_cd1 (hbdd s hs_pos) (hol s hs)
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at hd
  linarith

/-- Uniform $C^{1/2}_t([a, \infty); L^1([-R, R]))$ time-equicontinuity for uniformly bounded
classical viscous solutions satisfying the one-sided Oleĭnik bound `1 / (c * t)`. -/
theorem integral_abs_sub_time_le_of_oleinik
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {M c a R : ℝ}
    (hM : 0 ≤ M) (hc : 0 < c) (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε : ℝ} {u₀ : ℝ → ℝ} {uε : ℝ → ℝ → ℝ},
        0 < ε → ε ≤ 1 →
        IsViscousConservationSolutionOn f ε u₀ uε →
        (∀ t > 0, ∀ x : ℝ, |uε t x| ≤ M) →
        (∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (uε t) 0) →
        ∀ {t₁ t₂ : ℝ}, a ≤ t₁ → t₁ ≤ t₂ →
          ∫ x in Icc (-R) R, |uε t₂ x - uε t₁ x| ≤ C * Real.sqrt (t₂ - t₁) := by
  obtain ⟨F_M, hFM_nn, hf_bd⟩ := exists_abs_bound_on_Icc hf.continuous M
  set K₀ : ℝ := 1 / (c * a); set C₁ : ℝ := ∫ y : ℝ, |deriv mollKernel y|
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun _ ↦ abs_nonneg _
  set A : ℝ := 2 * (2 * K₀ * (2 * R + 2) + 2 * M)
  set B : ℝ := C₁ * ((2 * R + 2) * F_M + 2 * K₀ * (2 * R + 2) + 2 * M)
  set C : ℝ := A + B + 4 * R * M
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨C, by positivity, fun {ε u₀ uε} hε hε1 hu hbdd hol {t₁ t₂} ht₁ ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ha ht₁
  have ht₂_pos : 0 < t₂ := lt_trans ht₁_pos hlt
  by_cases hgt1 : 1 < t₂ - t₁
  · have htriv : ∫ x in Icc (-R) R, |uε t₂ x - uε t₁ x| ≤ 4 * R * M :=
      (setIntegral_mono_on (int_Icc_of_cont (((hu.contDiff_slice ht₂_pos).continuous.sub
          (hu.contDiff_slice ht₁_pos).continuous).abs)) (int_Icc_const (C := 2 * M))
        measurableSet_Icc fun x _ ↦ by
          dsimp only [Pi.sub_apply]
          linarith [abs_sub (uε t₂ x) (uε t₁ x), hbdd t₂ ht₂_pos x, hbdd t₁ ht₁_pos x]).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring)
    exact (htriv.trans (le_mul_of_one_le_right (by positivity)
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hgt1.le))).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.sqrt_nonneg _))
  · push Not at hgt1
    set δ : ℝ := Real.sqrt (t₂ - t₁)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hδ1 : δ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hgt1
    let χ : ℝ → ℝ := (Icc (-R) R).indicator fun x ↦ if uε t₂ x < uε t₁ x then -1 else 1
    have hχ_meas : AEStronglyMeasurable χ volume :=
      ((Measurable.ite (measurableSet_lt ((hu.contDiff_slice ht₂_pos).continuous.measurable)
        ((hu.contDiff_slice ht₁_pos).continuous.measurable))
        measurable_const measurable_const).indicator measurableSet_Icc).aestronglyMeasurable
    have hχ_bd : ∀ y, |χ y| ≤ 1 := fun y ↦ by
      by_cases hy : y ∈ Icc (-R) R
      · simp only [χ, indicator_of_mem hy]; split_ifs <;> norm_num
      · simp [χ, indicator_of_notMem hy]
    have hχ_zero : ∀ y, y ∉ Icc (-R) R → χ y = 0 := fun _ hy ↦ indicator_of_notMem hy _
    have hhol_s : ∀ s ∈ Icc t₁ t₂, HasLowerOleinikBound K₀ (uε s) 0 := fun s hs ↦
      (hol s (lt_of_lt_of_le ht₁_pos hs.1)).mono (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (ht₁.trans hs.1) hc.le)) le_rfl
    have hconv := mollConv_properties hδ_pos hδ1 hχ_meas hχ_bd hχ_zero
    have hint_diff_s : ∀ {s : ℝ}, 0 < s →
        Integrable (fun x ↦ uε s x * (χ x - mollConv δ χ x)) volume := fun {s} hs ↦
      ((integrable_of_bdd_zero_outside measurableSet_Icc isCompact_Icc.measure_lt_top.ne hM
          ((hu.contDiff_slice hs).continuous.aestronglyMeasurable.mul hχ_meas)
          (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.mul_apply]; rw [abs_mul]
            exact (mul_le_mul (hbdd s hs x) (hχ_bd x) (abs_nonneg _) hM).trans (by simp))
          fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hχ_zero x hx, mul_zero]).sub
        (((hu.contDiff_slice hs).continuous.mul
          hconv.1.continuous).integrable_of_hasCompactSupport hconv.2.2.1.mul_left)).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring)
    have hsplit : ∫ x in Icc (-R) R, |uε t₂ x - uε t₁ x| =
        (∫ x : ℝ, (uε t₂ x - uε t₁ x) * mollConv δ χ x) +
        (∫ x : ℝ, uε t₂ x * (χ x - mollConv δ χ x)) -
        (∫ x : ℝ, uε t₁ x * (χ x - mollConv δ χ x)) := by
      have hint_wg : Integrable (fun x ↦ (uε t₂ x - uε t₁ x) * mollConv δ χ x) volume :=
        (((hu.contDiff_slice ht₂_pos).continuous.sub (hu.contDiff_slice ht₁_pos).continuous).mul
          hconv.1.continuous).integrable_of_hasCompactSupport hconv.2.2.1.mul_left
      have hint_d : Integrable (fun x ↦ uε t₂ x * (χ x - mollConv δ χ x) -
          uε t₁ x * (χ x - mollConv δ χ x)) volume :=
            (hint_diff_s ht₂_pos).sub (hint_diff_s ht₁_pos)
      rw [add_sub_assoc, ← integral_sub (hint_diff_s ht₂_pos) (hint_diff_s ht₁_pos),
        ← integral_add hint_wg hint_d, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx, show (uε t₂ x - uε t₁ x) * mollConv δ χ x +
            (uε t₂ x * (χ x - mollConv δ χ x) - uε t₁ x * (χ x - mollConv δ χ x)) =
            (uε t₂ x - uε t₁ x) * χ x by ring]
        simp only [χ, indicator_of_mem hx]
        split_ifs with h <;> [rw [abs_of_neg (sub_neg.mpr h)];
          rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]] <;> ring
      · rw [indicator_of_notMem hx, hχ_zero x hx]; ring
    have hterm1 : ∫ x : ℝ, (uε t₂ x - uε t₁ x) * mollConv δ χ x ≤ B * δ :=
      (integral_viscous_time_diff_mul_le hf hε hε1 hK₀_nn hFM_nn hR
        (mul_nonneg (inv_nonneg.mpr hδ_pos.le) hC₁_nn) hf_bd hu hbdd ht₁_pos ht hhol_s
        hconv.1 hconv.2.1 hconv.2.2.1 hconv.2.2.2).trans_eq (by
          rw [show t₂ - t₁ = δ * δ from (Real.mul_self_sqrt (sub_pos.mpr hlt).le).symm]
          dsimp only [B]; field_simp [hδ_pos.ne'])
    have hterm2_hi := abs_integral_mul_sub_mollConv_le hδ_pos hδ1 hR hK₀_nn
      ((hu.contDiff_slice ht₂_pos).of_le one_le_two_enat) (hbdd t₂ ht₂_pos) (hhol_s t₂ ⟨ht, le_rfl⟩)
      hχ_meas hχ_bd hχ_zero
    have hterm2_lo := abs_integral_mul_sub_mollConv_le hδ_pos hδ1 hR hK₀_nn
      ((hu.contDiff_slice ht₁_pos).of_le one_le_two_enat) (hbdd t₁ ht₁_pos) (hhol_s t₁ ⟨le_rfl, ht⟩)
      hχ_meas hχ_bd hχ_zero
    rw [abs_le] at hterm2_hi hterm2_lo
    exact (by dsimp only [A]; linarith : ∫ x in Icc (-R) R, |uε t₂ x - uε t₁ x| ≤ (A + B) * δ).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [mul_nonneg hR hM]) hδ_pos.le)

/-! ### Section 3: Diagonal Subsequence Extraction and Pointwise Limit -/

private lemma eLpNorm_one_eq_ofReal_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : Integrable g μ) :
    eLpNorm g 1 μ = ENNReal.ofReal (∫ x, |g x| ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hg]
  simp only [Real.norm_eq_abs]

private lemma tendsto_eLpNorm_one_of_tendsto_integral_abs {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {l : Filter ι} {g : ι → α → ℝ} (hg : ∀ᶠ i in l, Integrable (g i) μ)
    (hlim : Tendsto (fun i ↦ ∫ x, |g i x| ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (g i) 1 μ) l (𝓝 0) :=
  (by simpa only [ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hlim :
    Tendsto (fun i ↦ ENNReal.ofReal (∫ x, |g i x| ∂μ)) l (𝓝 0)).congr'
    (hg.mono fun _ hi ↦ (eLpNorm_one_eq_ofReal_integral_abs hi).symm)

private lemma tendsto_setIntegral_abs_sub_zero_of_ae {s : Set ℝ} {M : ℝ}
    (hs : volume s ≠ ⊤) {u : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (hu_m : ∀ k, AEStronglyMeasurable (u k) (volume.restrict s))
    (hu_bd : ∀ k x, |u k x| ≤ M) (hae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ u k x) atTop (𝓝 (w x))) :
    Tendsto (fun k ↦ ∫ x in s, |u k x - w x|) atTop (𝓝 0) := by
  have hwm := aestronglyMeasurable_of_tendsto_ae atTop hu_m (ae_restrict_of_ae hae)
  have hwb : ∀ᵐ x ∂volume, |w x| ≤ M :=
    hae.mono fun x hx ↦ le_of_tendsto hx.abs (Eventually.of_forall fun k ↦ hu_bd k x)
  rw [show (0 : ℝ) = ∫ _x in s, (0 : ℝ) by simp]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
    (fun k ↦ continuous_abs.comp_aestronglyMeasurable ((hu_m k).sub hwm))
    (integrableOn_const (hs := hs))
    (fun k ↦ (ae_restrict_of_ae hwb).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_abs]; linarith [abs_sub (u k x) (w x), hu_bd k x])
    ((ae_restrict_of_ae hae).mono fun x hx ↦ by
      simpa using (hx.sub (tendsto_const_nhds (x := w x))).abs)

private lemma ae_tendsto_limUnder_of_lintegral_le_geom {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} (hF_meas : ∀ k, AEMeasurable (F k) μ) {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ j, ∫⁻ a, ENNReal.ofReal |F (j + 1) a - F j a| ∂μ ≤
      ENNReal.ofReal (C * (1 / 2 : ℝ) ^ j)) :
    ∀ᵐ a ∂μ, Tendsto (fun k ↦ F k a) atTop (𝓝 (limUnder atTop (fun k ↦ F k a))) := by
  have hterm : ∀ j : ℕ, AEMeasurable (fun a ↦ ENNReal.ofReal |F (j + 1) a - F j a|) μ := fun j ↦
    (ENNReal.measurable_ofReal.comp continuous_abs.measurable).comp_aemeasurable
      ((hF_meas (j + 1)).sub (hF_meas j))
  have htot : ∫⁻ a, ∑' j : ℕ, ENNReal.ofReal |F (j + 1) a - F j a| ∂μ < ⊤ := by
    rw [lintegral_tsum hterm]
    exact (tsum_le_tsum hstep).trans_lt ((ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C)).symm.trans_lt
      ENNReal.ofReal_lt_top)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hterm) htot.ne] with a ha
  have hsum : Summable (fun j : ℕ ↦ dist (F j a) (F (j + 1) a)) := by
    refine (summable_of_sum_le (c := (∑' j : ℕ, ENNReal.ofReal |F (j + 1) a - F j a|).toReal)
      (fun _ ↦ abs_nonneg _) fun s ↦ ?_).congr fun j ↦ by rw [Real.dist_eq, abs_sub_comm]
    have htr := ENNReal.toReal_mono ha.ne ((ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      abs_nonneg _).trans_le (sum_le_tsum s))
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at htr
    simpa only [abs_sub_comm] using htr
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum))

private lemma exists_fast_subseq_of_viscous_oleinik
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    {u₀ : ℝ → ℝ} {uε : ℝ → ℝ → ℝ → ℝ}
    (hsol : ∀ ε > 0, IsViscousConservationSolutionOn f ε u₀ (uε ε))
    (hbdd : ∀ ε > 0, ∀ t > 0, ∀ x : ℝ, |uε ε t x| ≤ M)
    (hol : ∀ ε > 0, ∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (uε ε t) 0)
    {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n) (hη_lim : Tendsto η atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → ℝ → ℝ),
      StrictMono φ ∧ (∀ k, η (φ k) ≤ 1) ∧ (∀ t ≤ 0, w t = u₀) ∧
      (∀ t > 0, ∀ᵐ x ∂volume, Tendsto (fun k ↦ uε (η (φ k)) t x) atTop (𝓝 (w t x))) ∧
      (∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
        Tendsto (fun k ↦ uε (η (φ k)) p.1 p.2) atTop (𝓝 (w p.1 p.2))) := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hη_lim 1 zero_lt_one
  let η' : ℕ → ℝ := fun n ↦ η (n + N₀)
  have hη'_pos : ∀ n, 0 < η' n := fun n ↦ hη_pos (n + N₀)
  have hη'_le : ∀ n, η' n ≤ 1 := fun n ↦ by
    have := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hη'_pos n)] at this; exact this.le
  let I := {q : ℚ // (0 : ℚ) < q} × ℚ
  let G : ℕ → I → ℝ := fun n i ↦
    uε (η' n) (i.1.1 : ℝ) (i.2 : ℝ) - (1 / (c * (i.1.1 : ℝ))) * (i.2 : ℝ)
  let B : I → ℝ := fun i ↦ M + |(1 / (c * (i.1.1 : ℝ))) * (i.2 : ℝ)|
  obtain ⟨hlim, _, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    (isCompact_univ_pi fun i : I ↦ isCompact_Icc (a := -B i) (b := B i)).isSeqCompact (x := G)
      fun n i _ ↦ abs_le.mp (by
        have hq : (0 : ℝ) < (i.1.1 : ℝ) := by exact_mod_cast i.1.2
        dsimp only [G, B]
        linarith [abs_sub (uε (η' n) (i.1.1 : ℝ) (i.2 : ℝ))
          ((1 / (c * (i.1.1 : ℝ))) * (i.2 : ℝ)), hbdd _ (hη'_pos n) _ hq (i.2 : ℝ)])
  let u : ℕ → ℝ → ℝ → ℝ := fun k ↦ uε (η' (φ₀ k))
  have hu_sol : ∀ k, IsViscousConservationSolutionOn f (η' (φ₀ k)) u₀ (u k) :=
    fun k ↦ hsol _ (hη'_pos (φ₀ k))
  have hu_bd : ∀ k, ∀ t > 0, ∀ x, |u k t x| ≤ M := fun k ↦ hbdd _ (hη'_pos (φ₀ k))
  have hcauchy_rat : ∀ (q : {q : ℚ // (0 : ℚ) < q}) {R δ : ℝ}, 0 ≤ R → 0 < δ →
      ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∫ x in Icc (-R) R, |u j (q.1 : ℝ) x - u k (q.1 : ℝ) x| < δ := by
    intro q R δ _ hδ; have hq_pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2
    obtain ⟨glim, _, hae⟩ := exists_antitone_ae_tendsto_of_rat_tendsto
      (fun k ↦ hasLowerOleinikBound_zero_iff_antitone.mp (hol _ (hη'_pos _) _ hq_pos))
      fun r ↦ (tendsto_pi_nhds.mp hφ₀_lim) (q, r)
    let vq : ℝ → ℝ := fun x ↦ glim x + (1 / (c * (q.1 : ℝ))) * x
    have hae_v : ∀ᵐ x ∂volume, Tendsto (fun k ↦ u k (q.1 : ℝ) x) atTop (𝓝 (vq x)) :=
      hae.mono fun x hx ↦ by
        simpa only [G, u, vq, sub_add_cancel] using
          hx.add (tendsto_const_nhds (x := (1 / (c * (q.1 : ℝ))) * x))
    have hvq_bd : ∀ᵐ x ∂volume, |vq x| ≤ M :=
      hae_v.mono fun x hx ↦
        le_of_tendsto hx.abs (Eventually.of_forall fun k ↦ hu_bd k _ hq_pos x)
    have hvq_m : AEStronglyMeasurable vq (volume.restrict (Icc (-R) R)) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k ↦ ((hu_sol k).contDiff_slice hq_pos).continuous.aestronglyMeasurable)
        (ae_restrict_of_ae hae_v)
    have hint_v : ∀ n : ℕ, IntegrableOn (fun x ↦ |u n (q.1 : ℝ) x - vq x|) (Icc (-R) R) volume :=
      fun n ↦ integrableOn_of_ae_abs_le isCompact_Icc.measure_lt_top.ne (C := 2 * M) (by positivity)
        (continuous_abs.comp_aestronglyMeasurable
          (((hu_sol n).contDiff_slice hq_pos).continuous.aestronglyMeasurable.restrict.sub hvq_m))
        ((ae_restrict_of_ae hvq_bd).mono fun x hx ↦ by
          rw [abs_abs]; linarith [abs_sub (u n (q.1 : ℝ) x) (vq x), hu_bd n _ hq_pos x])
    have hdct : Tendsto (fun k ↦ ∫ x in Icc (-R) R, |u k (q.1 : ℝ) x - vq x|) atTop (𝓝 0) :=
      tendsto_setIntegral_abs_sub_zero_of_ae isCompact_Icc.measure_lt_top.ne
        (fun k ↦ ((hu_sol k).contDiff_slice hq_pos).continuous.aestronglyMeasurable)
        (fun k ↦ hu_bd k _ hq_pos) hae_v
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdct (δ / 2) (half_pos hδ)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hlt_n : ∀ n ≥ N, ∫ x in Icc (-R) R, |u n (q.1 : ℝ) x - vq x| < δ / 2 := fun n hn ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc
        fun _ _ ↦ abs_nonneg _)] using hN n hn
    have htri : ∫ x in Icc (-R) R, |u j (q.1 : ℝ) x - u k (q.1 : ℝ) x| ≤
        (∫ x in Icc (-R) R, |u j (q.1 : ℝ) x - vq x|) +
        (∫ x in Icc (-R) R, |u k (q.1 : ℝ) x - vq x|) := by
      rw [← integral_add (hint_v j) (hint_v k)]
      exact setIntegral_mono_on (int_Icc_of_cont
        ((((hu_sol j).contDiff_slice hq_pos).continuous.sub
          ((hu_sol k).contDiff_slice hq_pos).continuous).abs))
        ((hint_v j).add (hint_v k)) measurableSet_Icc fun x _ ↦
        (abs_sub_le (u j (q.1 : ℝ) x) (vq x) (u k (q.1 : ℝ) x)).trans_eq
          (by rw [abs_sub_comm (vq x)])
    linarith [hlt_n j hj, hlt_n k hk]
  have hunif_cauchy : ∀ {a T R δ : ℝ}, 0 < a → a ≤ T → 0 ≤ R → 0 < δ →
      ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ t ∈ Icc a T, ∫ x in Icc (-R) R, |u j t x - u k t x| < δ := by
    intro a T R δ ha _ hR hδ
    obtain ⟨C, hC_nn, hC⟩ := integral_abs_sub_time_le_of_oleinik hf hM hc ha hR
    set r : ℝ := (δ / (6 * (C + 1))) ^ 2
    have hCr : C * Real.sqrt r < δ / 3 := by
      rw [Real.sqrt_sq (by positivity), show C * (δ / (6 * (C + 1))) = (C / (C + 1)) * (δ / 6) by
        field_simp [show C + 1 ≠ 0 by linarith]]
      have : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith); nlinarith
    let Q := {q : ℚ // a ≤ (q : ℝ)}
    obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun q : Q ↦ Metric.ball (q.1 : ℝ) r)
      (fun _ ↦ Metric.isOpen_ball) fun t (ht : t ∈ Icc a T) ↦ by
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t (by positivity : 0 < r))
        exact mem_iUnion.mpr ⟨⟨q, ht.1.trans hq_gt.le⟩, by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith⟩
    choose Nq hNq using fun q : Q ↦
      hcauchy_rat ⟨q.1, by exact_mod_cast (lt_of_lt_of_le ha q.2)⟩ hR (by positivity : 0 < δ / 3)
    refine ⟨F.sup Nq, fun j hj k hk t ht ↦ ?_⟩
    obtain ⟨q, hqF, htq⟩ := mem_iUnion₂.mp (hF ht)
    have hq_pos : (0 : ℝ) < (q.1 : ℝ) := lt_of_lt_of_le ha q.2
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hdist : |t - (q.1 : ℝ)| < r := by simpa [Metric.mem_ball, Real.dist_eq] using htq
    have htime : ∀ n : ℕ, ∫ x in Icc (-R) R, |u n t x - u n (q.1 : ℝ) x| ≤ C * Real.sqrt r := by
      intro n; rcases le_total t (q.1 : ℝ) with hle | hle
      · rw [setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ abs_sub_comm _ _]
        exact (hC (hη'_pos _) (hη'_le _) (hu_sol n) (hu_bd n) (hol _ (hη'_pos _)) ht.1 hle).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by rw [abs_lt] at hdist; linarith)) hC_nn)
      · exact (hC (hη'_pos _) (hη'_le _) (hu_sol n) (hu_bd n) (hol _ (hη'_pos _)) q.2 hle).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by rw [abs_lt] at hdist; linarith)) hC_nn)
    have hq_close := hNq q j ((Finset.le_sup (f := Nq) hqF).trans hj)
      k ((Finset.le_sup (f := Nq) hqF).trans hk)
    have hint_p : ∀ (n₁ n₂ : ℕ) {s₁ s₂ : ℝ}, 0 < s₁ → 0 < s₂ →
        IntegrableOn (fun x ↦ |u n₁ s₁ x - u n₂ s₂ x|) (Icc (-R) R) volume :=
      fun n₁ n₂ {_ _} h₁ h₂ ↦ int_Icc_of_cont ((((hu_sol n₁).contDiff_slice h₁).continuous.sub
        ((hu_sol n₂).contDiff_slice h₂).continuous).abs)
    have h2 := hint_p j j ht_pos hq_pos; have h3 := hint_p j k hq_pos hq_pos
    have h4 := hint_p k k ht_pos hq_pos
    have h234 := integral_add (h2.add h3) h4; dsimp only [Pi.add_apply] at h234
    have htri : ∫ x in Icc (-R) R, |u j t x - u k t x| ≤
        (∫ x in Icc (-R) R, |u j t x - u j (q.1 : ℝ) x|) +
        (∫ x in Icc (-R) R, |u j (q.1 : ℝ) x - u k (q.1 : ℝ) x|) +
        (∫ x in Icc (-R) R, |u k t x - u k (q.1 : ℝ) x|) := by
      rw [← integral_add h2 h3, ← h234]
      exact setIntegral_mono_on (hint_p j k ht_pos ht_pos) ((h2.add h3).add h4) measurableSet_Icc
        fun x _ ↦ by
          have := abs_sub_le (u j t x) (u j (q.1 : ℝ) x) (u k t x)
          have := abs_sub_le (u j (q.1 : ℝ) x) (u k (q.1 : ℝ) x) (u k t x)
          rw [abs_sub_comm (u k (q.1 : ℝ) x) (u k t x)] at this; linarith
    linarith [htime j, htime k]
  let Im : ℕ → Set ℝ := fun m ↦ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)
  let Jm : ℕ → Set ℝ := fun m ↦ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1)
  choose Nf hNf using fun m : ℕ ↦ hunif_cauchy (a := 1 / ((m : ℝ) + 1)) (T := (m : ℝ) + 1)
    (R := (m : ℝ) + 1) (δ := (1 / 2 : ℝ) ^ m) (by positivity)
    (((div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)).trans (by linarith))
    (by positivity) (by positivity)
  let ψ : ℕ → ℕ := Nat.rec (Nf 0) fun m prev ↦ max (prev + 1) (Nf (m + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun _ ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hNf_le : ∀ m, Nf m ≤ ψ m := fun m ↦ by cases m <;> [exact le_rfl; exact le_max_right _ _]
  let φ : ℕ → ℕ := fun k ↦ φ₀ (ψ k) + N₀
  let v : ℕ → ℝ → ℝ → ℝ := fun k t x ↦ uε (η (φ k)) t x
  let w : ℝ → ℝ → ℝ := fun t x ↦ if t ≤ 0 then u₀ x else limUnder atTop (fun k ↦ v k t x)
  have hslice_ae : ∀ t > 0, ∀ᵐ x ∂volume, Tendsto (fun k ↦ v k t x) atTop (𝓝 (w t x)) := by
    intro t ht; obtain ⟨m₀, hm₀⟩ := exists_nat_gt (max t t⁻¹)
    have hunion : (⋃ k : ℕ, Im (k + m₀)) = univ := by
      ext x; simp only [mem_iUnion, Im, mem_Icc, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      exact ⟨k, by push_cast; linarith [(abs_le.mp hk.le).1, Nat.cast_nonneg (α := ℝ) m₀],
        by push_cast; linarith [(abs_le.mp hk.le).2, Nat.cast_nonneg (α := ℝ) m₀]⟩
    rw [← Measure.restrict_univ (μ := volume), ← hunion, ae_restrict_iUnion_iff]; intro k
    have htm : t ∈ Jm (k + m₀) := by
      have hm' : max t t⁻¹ < ((k + m₀ : ℕ) : ℝ) + 1 :=
        lt_trans hm₀ (by exact_mod_cast Nat.lt_succ_of_le (Nat.le_add_left m₀ k))
      exact ⟨by rw [one_div]; exact (inv_anti₀ (inv_pos.mpr ht)
        ((le_max_right _ _).trans hm'.le)).trans_eq (inv_inv t), (le_max_left _ _).trans hm'.le⟩
    have hv_c : ∀ j, Continuous (v j t) := fun _ ↦
      ((hsol _ (hη_pos _)).contDiff_slice ht).continuous
    have hgeom := ae_tendsto_limUnder_of_lintegral_le_geom (μ := volume.restrict (Im (k + m₀)))
      (F := fun j x ↦ v (j + (k + m₀)) t x) (fun _ ↦ (hv_c _).measurable.aemeasurable)
      (C := (1 / 2 : ℝ) ^ (k + m₀)) (by positivity) fun j ↦ by
        set m := k + m₀
        have hcd : Continuous (fun x ↦ v (j + 1 + m) t x - v (j + m) t x) := (hv_c _).sub (hv_c _)
        have htm' : t ∈ Jm (j + m) := by
          dsimp only [Jm]; push_cast
          exact ⟨(one_div_le_one_div_of_le (by positivity)
            (by linarith [Nat.cast_nonneg (α := ℝ) j])).trans htm.1,
            htm.2.trans (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩
        have hle1 : ∫ x in Im m, |v (j + 1 + m) t x - v (j + m) t x| ≤ (1 / 2 : ℝ) ^ (j + m) :=
          (setIntegral_mono_set (t := Im (j + m)) (int_Icc_of_cont hcd.abs)
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ hx ↦ by
              dsimp only [Im] at hx ⊢; push_cast
              exact ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) j],
                by linarith [hx.2, Nat.cast_nonneg (α := ℝ) j]⟩)).trans (by
            simpa only [show j + 1 + m = j + m + 1 by omega] using
              (hNf (j + m) (ψ (j + m + 1)) ((hNf_le _).trans (hψ_mono (Nat.lt_succ_self _)).le)
                (ψ (j + m)) (hNf_le _) t htm').le)
        have hof := ofReal_integral_norm_eq_lintegral_eNorm (int_Icc_of_cont (a := -((m : ℝ) + 1))
          (b := (m : ℝ) + 1) hcd)
        simp only [Real.norm_eq_abs, Real.eNorm_eq_ofReal_abs] at hof
        rw [← hof, show (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) ^ (j + m) by
          rw [add_comm j m]; exact (pow_add _ m j).symm]
        exact ENNReal.ofReal_le_ofReal hle1
    refine hgeom.mono fun x hx ↦ ?_
    rw [show w t x = limUnder atTop (fun n ↦ v n t x) by simp [w, not_le.mpr ht]]
    exact tendsto_nhds_limUnder ⟨_, (tendsto_add_atTop_iff_nat (k + m₀)).mp hx⟩
  have hprod_ae : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ),
      Tendsto (fun k ↦ v k p.1 p.2) atTop (𝓝 (w p.1 p.2)) := by
    let E : Set (ℝ × ℝ) := ⋂ m : ℕ, ⋃ N : ℕ, ⋂ j ≥ N, ⋂ k ≥ N,
      (Ioi (0 : ℝ) ×ˢ univ) ∩ (fun p : ℝ × ℝ ↦ |v j p.1 p.2 - v k p.1 p.2|) ⁻¹'
        Iio (1 / ((m : ℝ) + 1))
    have hE_m : MeasurableSet E := .iInter fun _ ↦ .iUnion fun _ ↦ .iInter fun _ ↦ .iInter fun _ ↦
      .iInter fun _ ↦ .iInter fun _ ↦ ((((hsol _ (hη_pos _)).contDiffOn.continuousOn.sub
        (hsol _ (hη_pos _)).contDiffOn.continuousOn).abs).isOpen_inter_preimage
        (isOpen_Ioi.prod isOpen_univ) isOpen_Iio).measurableSet
    have hE_ae : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, p ∈ E :=
      (Measure.ae_prod_iff_ae_ae hE_m).mpr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        (hslice_ae t ht).mono fun x hx ↦ mem_iInter.mpr fun m ↦ by
          obtain ⟨N, hN⟩ :=
            Metric.cauchySeq_iff.mp hx.cauchySeq (1 / ((m : ℝ) + 1)) (by positivity)
          exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun j hj ↦ mem_iInter₂.mpr fun k hk ↦
            ⟨⟨ht, trivial⟩, by simpa [Real.dist_eq] using hN j hj k hk⟩⟩)
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
    refine hE_ae.mono fun p hp ↦ ?_
    have hp_pos : 0 < p.1 := by
      rcases mem_iUnion.mp (mem_iInter.mp hp 0) with ⟨N, hN⟩
      exact (mem_iInter₂.mp (mem_iInter₂.mp hN N le_rfl) N le_rfl).1.1
    rw [show w p.1 p.2 = limUnder atTop (fun k ↦ v k p.1 p.2) by simp [w, not_le.mpr hp_pos]]
    refine tendsto_nhds_limUnder
      (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := mem_iUnion.mp (mem_iInter.mp hp m)
    exact ⟨N, fun j hj k hk ↦ lt_trans (by simpa [Real.dist_eq] using
      (mem_iInter₂.mp (mem_iInter₂.mp hN j hj) k hk).2) hm⟩
  exact ⟨φ, w, fun _ _ hab ↦ Nat.add_lt_add_right (hφ₀_mono (hψ_mono hab)) N₀,
    fun k ↦ hη'_le (φ₀ (ψ k)), fun t ht ↦ funext fun _ ↦ by simp [w, ht], hslice_ae, hprod_ae⟩

/-! ### Section 4: Initial-Trace Attainment and Distributional Kružkov Entropy Limit -/

private lemma clamp_ae_measurable {M : ℝ} (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hm : AEStronglyMeasurable g volume) (hb : ∀ᵐ x ∂volume, |g x| ≤ M) :
    ∃ gc : ℝ → ℝ, Measurable gc ∧ (∀ x, |gc x| ≤ M) ∧ g =ᵐ[volume] gc := by
  refine ⟨fun x ↦ max (-M) (min M (hm.mk g x)),
    measurable_const.max (measurable_const.min hm.measurable_mk),
    fun _ ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
  filter_upwards [hm.ae_eq_mk, hb] with x hx hbx
  rw [← hx, min_eq_right (abs_le.mp hbx).2, max_eq_right (abs_le.mp hbx).1]

private lemma tendsto_initial_trace_of_const_ineq
    {M L R : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hR : 0 ≤ R)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {w : ℝ → ℝ → ℝ}
    (hw_meas : ∀ t > 0, AEStronglyMeasurable (w t) volume)
    (hw_bdd : ∀ t > 0, ∀ᵐ x ∂volume, |w t x| ≤ M)
    (hconst : ∀ {k : ℝ}, |k| ≤ M → ∀ {ψ : ℝ → ℝ},
      ContDiff ℝ 2 ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) → ∀ {t : ℝ}, 0 < t →
        ∫ x, |w t x - k| * ψ x ≤
          (∫ x, |u₀ x - k| * ψ x) + t * (2 * M) * (L * ∫ x, |deriv ψ x|)) :
    Tendsto (fun t ↦ ∫ x in Icc (-R) R, |w t x - u₀ x|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨u₀c, hu₀c_meas, hu₀c_bd, hu₀c_ae⟩ :=
    clamp_ae_measurable hM hu₀.aestronglyMeasurable hu₀_bdd
  rw [Metric.tendsto_nhds]; intro ε hε
  let KR : Set ℝ := Icc (-R) R; let SR : Set ℝ := Icc (-R - 1) (R + 1)
  let BR : Set ℝ := Icc (-R - 2) (R + 2); let g₀ : ℝ → ℝ := BR.indicator u₀c
  have hg₀_int : Integrable g₀ volume :=
    integrable_of_bdd_zero_outside measurableSet_Icc isCompact_Icc.measure_lt_top.ne hM
      (hu₀c_meas.indicator measurableSet_Icc).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ BR <;> simp [g₀, hx, hu₀c_bd x, hM])
      fun _ hx ↦ indicator_of_notMem hx _
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.tendsto_nhds_nhds.mp
    (hg₀_int.tendsto_integral_norm_translate_sub (b := (0 : ℝ)) tendsto_id) (ε / 4) (by positivity)
  set r : ℝ := min 1 (r₀ / 2)
  have hr_pos : 0 < r := lt_min zero_lt_one (half_pos hr₀_pos)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have htrans_r : ∀ z ∈ Icc (-r) r, ∫ x in SR, |u₀c (x + z) - u₀c x| ≤ ε / 4 := fun z hz ↦ by
    have hz_abs : |z| ≤ r := abs_le.mpr hz
    have hlt := hr₀ (show dist (-z) 0 < r₀ by
      rw [Real.dist_eq, sub_zero, abs_neg]
      exact hz_abs.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀_pos)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hlt
    calc ∫ x in SR, |u₀c (x + z) - u₀c x|
        = ∫ x in SR, ‖g₀ (x - (-z)) - g₀ (x - 0)‖ :=
          setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
            have hz1 := abs_le.mp (hz_abs.trans hr_le1)
            have hx1 : x ∈ BR := ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have hx2 : x + z ∈ BR := ⟨by linarith [hx.1], by linarith [hx.2]⟩
            simp [g₀, indicator_of_mem hx1, indicator_of_mem hx2, Real.norm_eq_abs]
      _ ≤ ∫ x : ℝ, ‖g₀ (x - (-z)) - g₀ (x - 0)‖ := setIntegral_le_integral
          ((hg₀_int.comp_sub_right (-z)).sub (hg₀_int.comp_sub_right 0)).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ ε / 4 := hlt.le
  set C₁ : ℝ := ∫ y : ℝ, |deriv mollKernel y|
  set Dr : ℝ := (2 * M) * (L * (r⁻¹ * C₁)) * (2 * R + 2)
  have hDr_nn : 0 ≤ Dr := by have : 0 ≤ C₁ := integral_nonneg fun _ ↦ abs_nonneg _; positivity
  set t_max : ℝ := ε / (2 * (Dr + 1))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : 0 < t_max))]
    with t (ht : 0 < t) (ht_lt : t < t_max)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
  obtain ⟨wt, hwt_meas, hwt_bd, hwt_ae⟩ := clamp_ae_measurable hM (hw_meas t ht) (hw_bdd t ht)
  rw [setIntegral_congr_ae measurableSet_Icc
    ((hwt_ae.and hu₀c_ae).mono fun x ⟨h1, h2⟩ _ ↦ by rw [h1, h2])]
  obtain ⟨Br, hBr_nn, hBr⟩ := exists_abs_bound_of_compactSupport'
    (contDiff_mollScaled (δ := r)).continuous (hasCompactSupport_mollScaled hr_pos)
  have hm_bd : ∀ z, 0 ≤ mollScaled r z ∧ mollScaled r z ≤ Br := fun z ↦
    ⟨mollScaled_nonneg hr_pos z, (le_abs_self _).trans (hBr z)⟩
  have hm_p : Measurable (fun p : ℝ × ℝ ↦ mollScaled r (p.1 - p.2)) :=
    (contDiff_mollScaled.continuous.comp (continuous_fst.sub continuous_snd)).measurable
  have hprod_Icc : ∀ {a₁ b₁ a₂ b₂ : ℝ} {f₁ f₂ h : ℝ × ℝ → ℝ},
      Measurable f₁ → Measurable f₂ → Measurable h →
      (∀ p, |f₁ p| ≤ M) → (∀ p, |f₂ p| ≤ M) → (∀ p, 0 ≤ h p ∧ h p ≤ Br) →
      Integrable (fun p : ℝ × ℝ ↦ |f₁ p - f₂ p| * h p)
        ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) :=
    fun hf₁ hf₂ hh h1 h2 h3 ↦ by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact integrableOn_abs_sub_mul (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne hM hBr_nn
        hf₁ hf₂ hh h1 h2 h3
  have hprod_wu : Integrable (fun p : ℝ × ℝ ↦ |wt p.1 - u₀c p.2| * mollScaled r (p.1 - p.2))
      ((volume.restrict KR).prod (volume.restrict SR)) :=
    hprod_Icc (hwt_meas.comp measurable_fst) (hu₀c_meas.comp measurable_snd) hm_p
      (fun p ↦ hwt_bd p.1) (fun p ↦ hu₀c_bd p.2) (fun _ ↦ hm_bd _)
  have hprod_uu : Integrable (fun p : ℝ × ℝ ↦ |u₀c p.2 - u₀c p.1| * mollScaled r (p.1 - p.2))
      ((volume.restrict KR).prod (volume.restrict SR)) :=
    hprod_Icc (hu₀c_meas.comp measurable_snd) (hu₀c_meas.comp measurable_fst) hm_p
      (fun p ↦ hu₀c_bd p.2) (fun p ↦ hu₀c_bd p.1) (fun _ ↦ hm_bd _)
  have hprod_z1 : Integrable (fun p : ℝ × ℝ ↦ |u₀c (p.1 + p.2) - u₀c p.1| * mollScaled r p.2)
      ((volume.restrict SR).prod (volume.restrict (Icc (-r) r))) :=
    hprod_Icc (hu₀c_meas.comp (measurable_fst.add measurable_snd)) (hu₀c_meas.comp measurable_fst)
      (contDiff_mollScaled.continuous.comp continuous_snd).measurable
      (fun _ ↦ hu₀c_bd _) (fun _ ↦ hu₀c_bd _) (fun _ ↦ hm_bd _)
  have havg : ∫ y in SR, ∫ z in Icc (-r) r, |u₀c (y + z) - u₀c y| * mollScaled r z ≤ ε / 4 := by
    calc ∫ y in SR, ∫ z in Icc (-r) r, |u₀c (y + z) - u₀c y| * mollScaled r z
        = ∫ z in Icc (-r) r, (∫ y in SR, |u₀c (y + z) - u₀c y|) * mollScaled r z := by
          rw [integral_integral_swap hprod_z1]
          exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ integral_mul_const _ _
      _ ≤ ∫ z in Icc (-r) r, (ε / 4) * mollScaled r z :=
          setIntegral_mono_on (hprod_z1.integral_prod_right.congr
              (Eventually.of_forall fun _ ↦ by dsimp only; exact integral_mul_const _ _))
            ((int_Icc_of_cont contDiff_mollScaled.continuous).const_mul _) measurableSet_Icc
            fun z hz ↦ mul_le_mul_of_nonneg_right (htrans_r z hz) (mollScaled_nonneg hr_pos z)
      _ = ε / 4 := by rw [integral_const_mul, setIntegral_Icc_mollScaled hr_pos, mul_one]
  have hmoll_y : ∀ x ∈ KR, ∫ y in SR, mollScaled r (x - y) = 1 := fun x hx ↦ by
    rw [← integral_eq_setIntegral_of_zero measurableSet_Icc
        fun y hy ↦ mollScaled_zero_of_abs_ge hr_pos (abs_ge_of_sub_notMem_Icc hr_le1 hx hy),
      integral_sub_left_eq_self (mollScaled r) volume x, integral_mollScaled hr_pos]
  have hstep1 : ∫ x in KR, |wt x - u₀c x| ≤
      (∫ y in SR, ∫ x in KR, |wt x - u₀c y| * mollScaled r (x - y)) +
      (∫ x in KR, ∫ y in SR, |u₀c y - u₀c x| * mollScaled r (x - y)) := by
    have hint_wu0 : IntegrableOn (fun x ↦ |wt x - u₀c x|) KR volume :=
      integrableOn_of_ae_abs_le isCompact_Icc.measure_lt_top.ne (C := 2 * M) (by positivity)
        (continuous_abs.measurable.comp (hwt_meas.sub hu₀c_meas)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [abs_abs]; linarith [abs_sub (wt x) (u₀c x), hwt_bd x, hu₀c_bd x])
    rw [← integral_integral_swap hprod_wu,
      ← integral_add hprod_wu.integral_prod_left hprod_uu.integral_prod_left]
    refine setIntegral_mono_on hint_wu0
      (hprod_wu.integral_prod_left.add hprod_uu.integral_prod_left) measurableSet_Icc fun x hx ↦ ?_
    have hmx_m : Measurable (fun y ↦ mollScaled r (x - y)) :=
      (contDiff_mollScaled.continuous.comp (continuous_const.sub continuous_id)).measurable
    have ha := integrableOn_abs_sub_mul (μ := volume) (s := SR) isCompact_Icc.measure_lt_top.ne
      hM hBr_nn measurable_const hu₀c_meas hmx_m (fun _ ↦ hwt_bd x) hu₀c_bd (fun _ ↦ hm_bd _)
    have hb := integrableOn_abs_sub_mul (μ := volume) (s := SR) isCompact_Icc.measure_lt_top.ne
      hM hBr_nn hu₀c_meas measurable_const hmx_m hu₀c_bd (fun _ ↦ hu₀c_bd x) (fun _ ↦ hm_bd _)
    rw [show |wt x - u₀c x| = ∫ y in SR, |wt x - u₀c x| * mollScaled r (x - y) by
        rw [integral_const_mul, hmoll_y x hx, mul_one], ← integral_add ha hb]
    exact setIntegral_mono_on (int_Icc_of_cont (continuous_const.mul
      (contDiff_mollScaled.continuous.comp (continuous_const.sub continuous_id)))) (ha.add hb)
      measurableSet_Icc fun y _ ↦ by
        nlinarith [abs_sub_le (wt x) (u₀c y) (u₀c x), mollScaled_nonneg hr_pos (x - y)]
  have hstep2 : ∫ y in SR, ∫ x in KR, |wt x - u₀c y| * mollScaled r (x - y) ≤ ε / 4 + t * Dr := by
    have hpt_y : ∀ y ∈ SR, ∫ x in KR, |wt x - u₀c y| * mollScaled r (x - y) ≤
        (∫ z in Icc (-r) r, |u₀c (y + z) - u₀c y| * mollScaled r z) +
          t * (2 * M) * (L * (r⁻¹ * C₁)) := fun y hy ↦ by
      have hψ_m : Measurable (fun x ↦ |wt x - u₀c y| * mollScaled r (x - y)) :=
        (continuous_abs.measurable.comp (hwt_meas.sub measurable_const)).mul
          (contDiff_mollScaled.continuous.comp (continuous_id.sub continuous_const)).measurable
      have hψ_int : Integrable (fun x ↦ |wt x - u₀c y| * mollScaled r (x - y)) volume :=
        integrable_of_bdd_zero_outside (s := BR) measurableSet_Icc isCompact_Icc.measure_lt_top.ne
          (C := 2 * M * Br) (by positivity) hψ_m.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            rw [abs_mul, abs_abs, abs_of_nonneg (mollScaled_nonneg hr_pos _)]
            exact mul_le_mul (by linarith [abs_sub (wt x) (u₀c y), hwt_bd x, hu₀c_bd y])
              (hm_bd _).2 (hm_bd _).1 (by positivity))
          fun x hx ↦ by
            have hge : r ≤ |x - y| := abs_sub_comm y x ▸ abs_ge_of_sub_notMem_Icc (R := R + 1)
              hr_le1 ⟨by linarith [hy.1], hy.2⟩ (fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩)
            rw [mollScaled_zero_of_abs_ge hr_pos hge, mul_zero]
      have hle_all : ∫ x in KR, |wt x - u₀c y| * mollScaled r (x - y) ≤
          ∫ x, |w t x - u₀c y| * mollScaled r (x - y) := by
        rw [integral_congr_ae (hwt_ae.mono fun x hx ↦ by rw [hx])]
        exact setIntegral_le_integral hψ_int
          (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (mollScaled_nonneg hr_pos _))
      have hc_le := hconst (k := u₀c y) (hu₀c_bd y) (ψ := fun x ↦ mollScaled r (x - y))
        ((contDiff_mollScaled.of_le two_le_infty_enat).comp (contDiff_id.sub contDiff_const))
        ((hasCompactSupport_mollScaled hr_pos).comp_homeomorph (Homeomorph.subRight y))
        (fun _ ↦ mollScaled_nonneg hr_pos _) ht
      have hd_eq : ∫ x, |deriv (fun x ↦ mollScaled r (x - y)) x| = r⁻¹ * C₁ := by
        rw [show (fun x ↦ |deriv (fun z ↦ mollScaled r (z - y)) x|) =
            fun x ↦ |deriv (mollScaled r) (x - y)| from funext fun x ↦ by rw [deriv_comp_sub_const],
          integral_sub_right_eq_self (μ := volume) (fun z ↦ |deriv (mollScaled r) z|) y,
          integral_abs_deriv_mollScaled hr_pos]
      have hu0_eq : ∫ x, |u₀ x - u₀c y| * mollScaled r (x - y) =
          ∫ z in Icc (-r) r, |u₀c (y + z) - u₀c y| * mollScaled r z := by
        rw [integral_congr_ae (hu₀c_ae.mono fun x hx ↦ by rw [hx]),
          ← integral_add_right_eq_self (μ := volume)
            (fun x ↦ |u₀c x - u₀c y| * mollScaled r (x - y)) y,
          integral_eq_setIntegral_of_zero measurableSet_Icc fun z hz ↦ by
            rw [add_sub_cancel_right, mollScaled_zero_of_abs_ge hr_pos (abs_ge_of_notMem_Icc hz),
              mul_zero]]
        exact setIntegral_congr_fun measurableSet_Icc fun z _ ↦ by
          rw [add_comm z y, add_sub_cancel_left]
      rw [hd_eq, hu0_eq] at hc_le; exact hle_all.trans hc_le
    calc ∫ y in SR, ∫ x in KR, |wt x - u₀c y| * mollScaled r (x - y)
        ≤ ∫ y in SR, ((∫ z in Icc (-r) r, |u₀c (y + z) - u₀c y| * mollScaled r z) +
            t * (2 * M) * (L * (r⁻¹ * C₁))) :=
          setIntegral_mono_on hprod_wu.integral_prod_right
            (hprod_z1.integral_prod_left.add int_Icc_const) measurableSet_Icc hpt_y
      _ = (∫ y in SR, ∫ z in Icc (-r) r, |u₀c (y + z) - u₀c y| * mollScaled r z) + t * Dr := by
          rw [integral_add hprod_z1.integral_prod_left int_Icc_const, setIntegral_const,
            smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          dsimp only [Dr]; ring
      _ ≤ ε / 4 + t * Dr := add_le_add havg le_rfl
  have hstep3 : ∫ x in KR, ∫ y in SR, |u₀c y - u₀c x| * mollScaled r (x - y) ≤ ε / 4 := by
    calc ∫ x in KR, ∫ y in SR, |u₀c y - u₀c x| * mollScaled r (x - y)
        = ∫ x in KR, ∫ z in Icc (-r) r, |u₀c (x + z) - u₀c x| * mollScaled r z :=
          setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
            rw [← integral_eq_setIntegral_of_zero measurableSet_Icc fun y hy ↦ by
                  rw [mollScaled_zero_of_abs_ge hr_pos
                    (abs_ge_of_sub_notMem_Icc hr_le1 hx hy), mul_zero],
              ← integral_eq_setIntegral_of_zero measurableSet_Icc fun z hz ↦ by
                  rw [mollScaled_zero_of_abs_ge hr_pos (abs_ge_of_notMem_Icc hz), mul_zero],
              ← integral_add_right_eq_self (μ := volume)
                (fun y ↦ |u₀c y - u₀c x| * mollScaled r (x - y)) x]
            exact integral_congr_ae (Eventually.of_forall fun z ↦ by
              dsimp only; rw [add_comm z x, show x - (x + z) = -z by ring, mollScaled_neg])
      _ ≤ ∫ x in SR, ∫ z in Icc (-r) r, |u₀c (x + z) - u₀c x| * mollScaled r z :=
          setIntegral_mono_set hprod_z1.integral_prod_left
            (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc
              fun _ _ ↦ mul_nonneg (abs_nonneg _) (mollScaled_nonneg hr_pos _))
            (Eventually.of_forall fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      _ ≤ ε / 4 := havg
  have htDr : t * Dr < ε / 2 :=
    (mul_le_mul_of_nonneg_left (show Dr ≤ Dr + 1 by linarith) ht.le).trans_lt
      ((mul_lt_mul_of_pos_right ht_lt (by positivity)).trans_eq
        (by dsimp only [t_max]; field_simp [show Dr + 1 ≠ 0 by linarith]))
  linarith

/-- **Subsequential vanishing-viscosity compactness**: given any sequence of viscosities
$\eta_n \to 0^+$ and uniformly bounded classical viscous solutions $u^{\eta_n}$ satisfying the
one-sided Oleĭnik bound $1 / (c t)$, there exist a strictly increasing subsequence $\varphi$ and a
global 1D Kružkov entropy solution $w$ such that $u^{\eta_{\varphi(k)}}(t, \cdot) \to w(t, \cdot)$
strongly in $L^1(K)$ for every $t > 0$ and every compact $K \subset \mathbb{R}$. -/
theorem exists_subseq_isKruzkovEntropySolution1D_of_vanishingViscosity
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {uε : ℝ → ℝ → ℝ → ℝ}
    (hsol : ∀ ε > 0, IsViscousConservationSolutionOn f ε u₀ (uε ε))
    (hbdd : ∀ ε > 0, ∀ t > 0, ∀ x : ℝ, |uε ε t x| ≤ M)
    (hol : ∀ ε > 0, ∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (uε ε t) 0)
    {η : ℕ → ℝ} (hη_pos : ∀ n, 0 < η n) (hη_lim : Tendsto η atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → ℝ → ℝ),
      StrictMono φ ∧
      IsKruzkovEntropySolution1D f u₀ w ∧
      (∀ t > 0, ∀ K : Set ℝ, IsCompact K →
        Tendsto (fun k ↦ eLpNorm (fun x ↦ uε (η (φ k)) t x - w t x) 1 (volume.restrict K))
          atTop (𝓝 0)) := by
  obtain ⟨φ, w, hφ_mono, hφ_le, hw_nonpos, hslice_ae, hprod_ae⟩ :=
    exists_fast_subseq_of_viscous_oleinik hf hM hc hsol hbdd hol hη_pos hη_lim
  let v : ℕ → ℝ → ℝ → ℝ := fun k ↦ uε (η (φ k))
  have hηφ_pos : ∀ k, 0 < η (φ k) := fun k ↦ hη_pos (φ k)
  have hηφ_lim : Tendsto (fun k ↦ η (φ k)) atTop (𝓝 0) := hη_lim.comp hφ_mono.tendsto_atTop
  have hv_sol : ∀ k, IsViscousConservationSolutionOn f (η (φ k)) u₀ (v k) :=
    fun k ↦ hsol _ (hηφ_pos k)
  have hv_bd : ∀ k, ∀ t > 0, ∀ x, |v k t x| ≤ M := fun k ↦ hbdd _ (hηφ_pos k)
  have hw_slice_meas : ∀ t > 0, AEStronglyMeasurable (w t) volume := fun t ht ↦
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ ((hv_sol k).contDiff_slice ht).continuous.aestronglyMeasurable) (hslice_ae t ht)
  have hw_slice_bdd : ∀ t > 0, ∀ᵐ x ∂volume, |w t x| ≤ M := fun t ht ↦
    (hslice_ae t ht).mono fun x hx ↦
      le_of_tendsto hx.abs (Eventually.of_forall fun k ↦ hv_bd k t ht x)
  have hconv_l1 : ∀ t > 0, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun k ↦ eLpNorm (fun x ↦ v k t x - w t x) 1 (volume.restrict K)) atTop (𝓝 0) :=
    fun t ht K hK ↦ tendsto_eLpNorm_one_of_tendsto_integral_abs (Eventually.of_forall fun k ↦
      integrableOn_of_ae_abs_le hK.measure_lt_top.ne (C := 2 * M) (by positivity)
        ((((hv_sol k).contDiff_slice ht).continuous.aestronglyMeasurable.sub
          (hw_slice_meas t ht)).restrict)
        (ae_restrict_of_ae ((hw_slice_bdd t ht).mono fun x hx ↦ by
          linarith [abs_sub (v k t x) (w t x), hv_bd k t ht x])))
      (tendsto_setIntegral_abs_sub_zero_of_ae hK.measure_lt_top.ne
        (fun k ↦ ((hv_sol k).contDiff_slice ht).continuous.aestronglyMeasurable)
        (fun k ↦ hv_bd k t ht) (hslice_ae t ht))
  let Ω : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hΩ_open : IsOpen Ω := isOpen_Ioi.prod isOpen_univ
  have hw_prod_meas : AEStronglyMeasurable (Function.uncurry w) (volume.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ ((hv_sol k).contDiffOn.continuousOn).aestronglyMeasurable hΩ_open.measurableSet)
      hprod_ae
  have hw_prod_bdd : ∀ᵐ p ∂volume.restrict Ω, ‖Function.uncurry w p‖ ≤ M := by
    filter_upwards [hprod_ae, ae_restrict_mem hΩ_open.measurableSet] with p hp hpΩ
    rw [Real.norm_eq_abs]
    exact le_of_tendsto hp.abs (Eventually.of_forall fun k ↦ hv_bd k p.1 hpΩ.1 p.2)
  have hw_memLp : MemLp (Function.uncurry w) ∞ (volume.restrict Ω) :=
    memLp_top_of_bound hw_prod_meas M hw_prod_bdd
  have hw_locInt : ∀ t ≥ 0, LocallyIntegrable (w t) volume := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [hw_nonpos 0 le_rfl]; exact hu₀.locallyIntegrable le_top
    · exact (memLp_top_of_bound (hw_slice_meas t hpos) M (by
        simpa only [Real.norm_eq_abs] using hw_slice_bdd t hpos)).locallyIntegrable le_top
  obtain ⟨L, hL_nn, hLip⟩ := exists_abs_bound_on_Icc (hf.continuous_deriv le_rfl) M
  have hconst_lim : ∀ {k : ℝ}, |k| ≤ M → ∀ {ψ : ℝ → ℝ},
      ContDiff ℝ 2 ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) → ∀ {t : ℝ}, 0 < t →
        ∫ x, |w t x - k| * ψ x ≤
          (∫ x, |u₀ x - k| * ψ x) + t * (2 * M) * (L * ∫ x, |deriv ψ x|) := by
    intro k hk ψ hψ_cd hψ_cs hψ_nn t ht
    refine le_of_tendsto_of_tendsto
      (tendsto_integral_of_dominated_convergence (fun x ↦ (2 * M) * ψ x)
        (fun j ↦ ((((hv_sol j).contDiff_slice ht).continuous.sub continuous_const).abs.mul
          hψ_cd.continuous).aestronglyMeasurable)
        ((hψ_cd.continuous.integrable_of_hasCompactSupport hψ_cs).const_mul _)
        (fun j ↦ Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply, Pi.sub_apply]
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hψ_nn x)]
          exact mul_le_mul_of_nonneg_right
            (by linarith [abs_sub (v j t x) k, hv_bd j t ht x]) (hψ_nn x))
        ((hslice_ae t ht).mono fun _ hx ↦ ((hx.sub tendsto_const_nhds).abs).mul_const _))
      (by simpa only [zero_mul, add_zero] using
        (((hηφ_lim.mul_const (∫ x, |deriv (deriv ψ) x|)).const_add
          (L * ∫ x, |deriv ψ x|)).const_mul (t * (2 * M))).const_add (∫ x, |u₀ x - k| * ψ x))
      (Eventually.of_forall fun j ↦ integral_abs_sub_const_viscous_le hf (hηφ_pos j) hM hL_nn hLip
        (hv_sol j) (hv_bd j) hk hψ_cd hψ_cs hψ_nn ht)
  have hw_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ w t x - w t₀ x) 1 (volume.restrict K))
        (𝓝[Ici 0] t₀) (𝓝 0) := by
    intro K hK t₀ ht₀
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    set R : ℝ := max 0 R₀
    have hKR : K ⊆ Icc (-R) R := fun _ hx ↦ abs_le.mp
      ((by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR₀ hx :
        _ ≤ R₀).trans (le_max_right _ _))
    have hint_diff : ∀ {t : ℝ}, 0 ≤ t → Integrable (fun x ↦ w t x - w t₀ x) (volume.restrict K) :=
      fun ht ↦ ((hw_locInt _ ht).integrableOn_isCompact hK).sub
        ((hw_locInt _ ht₀).integrableOn_isCompact hK)
    have hmonoK : ∀ {t : ℝ}, 0 ≤ t →
        ∫ x in K, |w t x - w t₀ x| ≤ ∫ x in Icc (-R) R, |w t x - w t₀ x| := fun ht ↦ by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using setIntegral_mono_set
        (((hw_locInt _ ht).integrableOn_isCompact isCompact_Icc).sub
          ((hw_locInt _ ht₀).integrableOn_isCompact isCompact_Icc)).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hKR)
    rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
    · rw [show (Ici (0 : ℝ)) = {0} ∪ Ioi 0 by ext x; simp [le_iff_eq_or_lt, eq_comm],
        nhdsWithin_union, tendsto_sup]
      refine ⟨by rw [nhdsWithin_singleton, tendsto_pure_left]
                 exact fun _ hs ↦ by simpa using mem_of_mem_nhds hs,
        tendsto_eLpNorm_one_of_tendsto_integral_abs
          (eventually_nhdsWithin_of_forall fun _ ht ↦ hint_diff (le_of_lt ht))
          (squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ setIntegral_nonneg
            hK.measurableSet fun _ _ ↦ abs_nonneg _)
            (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
              have h := hmonoK ht.le; conv_rhs at h => rw [hw_nonpos 0 le_rfl]
              exact h) (tendsto_initial_trace_of_const_ineq hM hL_nn (le_max_left 0 R₀)
                hu₀ hu₀_bdd hw_slice_meas hw_slice_bdd hconst_lim))⟩
    · obtain ⟨C, _, hC⟩ :=
        integral_abs_sub_time_le_of_oleinik hf hM hc (half_pos ht₀_pos) (le_max_left 0 R₀)
      have hlim_time : ∀ {t₁ t₂ : ℝ}, t₀ / 2 ≤ t₁ → t₁ ≤ t₂ →
          ∫ x in Icc (-R) R, |w t₂ x - w t₁ x| ≤ C * Real.sqrt (t₂ - t₁) := by
        intro t₁ t₂ ht₁ ht₁₂
        have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos ht₀_pos) ht₁
        have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos ht₁₂
        exact le_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
          (fun k ↦ (((hv_sol k).contDiff_slice ht₂_pos).continuous.sub
            ((hv_sol k).contDiff_slice ht₁_pos).continuous).abs.aestronglyMeasurable) int_Icc_const
          (fun k ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_abs]; dsimp only [Pi.sub_apply]
            linarith [abs_sub (v k t₂ x) (v k t₁ x), hv_bd k t₂ ht₂_pos x, hv_bd k t₁ ht₁_pos x])
          (ae_restrict_of_ae (((hslice_ae t₂ ht₂_pos).and (hslice_ae t₁ ht₁_pos)).mono
            fun _ ⟨h2, h1⟩ ↦ (h2.sub h1).abs)))
          (Eventually.of_forall fun k ↦ hC (hηφ_pos k) (hφ_le k) (hv_sol k) (hv_bd k)
            (hol _ (hηφ_pos k)) ht₁ ht₁₂)
      refine tendsto_eLpNorm_one_of_tendsto_integral_abs
        (eventually_nhdsWithin_of_forall fun _ ht ↦ hint_diff ht)
        (squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ setIntegral_nonneg
          hK.measurableSet fun _ _ ↦ abs_nonneg _) ?_
          (show Tendsto (fun t : ℝ ↦ C * Real.sqrt |t - t₀|) (𝓝[Ici 0] t₀) (𝓝 0) by
            have hcont : Continuous (fun t : ℝ ↦ C * Real.sqrt |t - t₀|) :=
              continuous_const.mul ((continuous_id.sub continuous_const).abs.sqrt)
            simpa [sub_self, abs_zero, Real.sqrt_zero, mul_zero] using
              (hcont.continuousAt (x := t₀)).tendsto.mono_left nhdsWithin_le_nhds))
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self ht₀_pos))]
        with t (ht : 0 ≤ t) (hta : t₀ / 2 < t)
      refine (hmonoK ht).trans ?_
      rcases le_total t t₀ with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
          setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ abs_sub_comm _ _]
        exact hlim_time hta.le hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hlim_time (half_lt_self ht₀_pos).le hle
  have hw_ent : SatisfiesKruzkovEntropy1DOn Ω f (Function.uncurry w) := by
    have hloc_of_top : ∀ {g : ℝ × ℝ → ℝ}, MemLp g ∞ (volume.restrict Ω) →
        LocallyIntegrableOn g Ω volume := fun {g} hg p hp ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open p hp
      let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
      have : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall p _).measure_lt_top⟩
      have hK_sub : K ⊆ Ω := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
      exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
        (by rw [← Measure.restrict_restrict_of_subset hK_sub]; exact hg.restrict K :
          MemLp g ∞ (volume.restrict K)).integrable le_top⟩
    obtain ⟨F_M, _, hf_bd⟩ := exists_abs_bound_on_Icc hf.continuous M
    have hfw_memLp : MemLp (f ∘ Function.uncurry w) ∞ (volume.restrict Ω) :=
      memLp_top_of_bound (hf.continuous.comp_aestronglyMeasurable hw_prod_meas) F_M
        (hw_prod_bdd.mono fun p hp ↦ by
          rw [Function.comp_apply, Real.norm_eq_abs]
          exact hf_bd _ (abs_le.mp (by simpa [Real.norm_eq_abs] using hp)))
    refine ⟨hloc_of_top hw_memLp, hloc_of_top hfw_memLp, fun k φf hφ ↦ ?_⟩
    let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φf (s, p.2)) p.1
    let φx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun z ↦ φf (p.1, z)) p.2
    let φxx : ℝ × ℝ → ℝ := fun p ↦ deriv (deriv (fun z ↦ φf (p.1, z))) p.2
    have hφ_cd := hφ.isSmoothCompactTestOn.contDiff
    have hdx : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g →
        ∀ p : ℝ × ℝ, deriv (fun z ↦ g (p.1, z)) p.2 = fderiv ℝ g p (0, 1) := fun hg p ↦
      ((hg.differentiable infty_ne_zero_enat p).hasFDerivAt.comp_hasDerivAt p.2
        (show HasDerivAt (fun z : ℝ ↦ (p.1, z)) ((0 : ℝ), (1 : ℝ)) p.2 from
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    have hφt_eq : ∀ p : ℝ × ℝ, φt p = fderiv ℝ φf p (1, 0) := fun p ↦
      ((hφ_cd.differentiable infty_ne_zero_enat p).hasFDerivAt.comp_hasDerivAt p.1
        (show HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 from
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    have hφx_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ φf p (0, 1)) :=
      (hφ_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have hφt_cont : Continuous φt := ((hφ_cd.continuous_fderiv infty_ne_zero_enat).clm_apply
      (continuous_const (y := ((1 : ℝ), (0 : ℝ))))).congr fun p ↦ (hφt_eq p).symm
    have hφx_cont : Continuous φx := hφx_cd.continuous.congr fun p ↦ (hdx hφ_cd p).symm
    have hφxx_cont : Continuous φxx := ((hφx_cd.continuous_fderiv infty_ne_zero_enat).clm_apply
      (continuous_const (y := ((0 : ℝ), (1 : ℝ))))).congr fun p ↦ by
        dsimp only [φxx]
        rw [show deriv (fun z ↦ φf (p.1, z)) = fun z ↦ fderiv ℝ φf (p.1, z) (0, 1) from
          funext fun z ↦ hdx hφ_cd (p.1, z)]
        exact (hdx hφx_cd p).symm
    have hφxx_zero : ∀ p, p ∉ tsupport φf → φxx p = 0 := fun p hp ↦ by
      have hev : (fun z ↦ deriv (fun y ↦ φf (p.1, y)) z) =ᶠ[𝓝 p.2] fun _ ↦ 0 :=
        mem_of_superset (((isClosed_tsupport φf).isOpen_compl.preimage
          (continuous_const.prodMk continuous_id)).mem_nhds hp) fun z hz ↦ by
          change deriv (fun y ↦ φf (p.1, y)) z = 0
          rw [hdx hφ_cd (p.1, z), fderiv_eq_zero_of_notMem_tsupport (x := (p.1, z)) hz]; simp
      rw [show φxx p = deriv (fun z ↦ deriv (fun y ↦ φf (p.1, y)) z) p.2 from rfl,
        hev.deriv_eq, deriv_const]
    have hq_cont : Continuous (kruzkovFlux f k) := by
      rw [show kruzkovFlux f k = fun u ↦ if k ≤ u then f u - f k else f k - f u from
        funext fun u ↦ kruzkovFlux_apply f k u]
      exact Continuous.if_le (hf.continuous.sub continuous_const)
        (continuous_const.sub hf.continuous) continuous_const continuous_id fun _ hu ↦ by rw [hu]
    let bound : ℝ × ℝ → ℝ := fun p ↦
      (M + |k|) * |φt p| + (F_M + |f k|) * |φx p| + (M + |k|) * |φxx p|
    have hbound_int : IntegrableOn bound Ω volume :=
      (((integrable_indicator_iff (isClosed_tsupport φf).measurableSet).mpr
        ((((continuous_const.mul hφt_cont.abs).add (continuous_const.mul hφx_cont.abs)).add
          (continuous_const.mul hφxx_cont.abs)).continuousOn.integrableOn_compact
          hφ.isSmoothCompactTestOn.hasCompactSupport)).congr (Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ tsupport φf
        · exact indicator_of_mem hp _
        · rw [indicator_of_notMem hp]; simp [bound, φx, hφt_eq p, hdx hφ_cd p,
            fderiv_eq_zero_of_notMem_tsupport hp, hφxx_zero p hp])).integrableOn
    have htend : Tendsto (fun j ↦ ∫ p in Ω,
        (|v j p.1 p.2 - k| * φt p + kruzkovFlux f k (v j p.1 p.2) * φx p +
          η (φ j) * |v j p.1 p.2 - k| * φxx p)) atTop
        (𝓝 (∫ p in Ω, (|w p.1 p.2 - k| * φt p + kruzkovFlux f k (w p.1 p.2) * φx p))) := by
      rw [show (fun p : ℝ × ℝ ↦ |w p.1 p.2 - k| * φt p + kruzkovFlux f k (w p.1 p.2) * φx p) =
          fun p ↦ |w p.1 p.2 - k| * φt p + kruzkovFlux f k (w p.1 p.2) * φx p +
            0 * |w p.1 p.2 - k| * φxx p from funext fun _ ↦ by ring]
      refine tendsto_integral_of_dominated_convergence bound
        (fun j ↦ (((((hv_sol j).contDiffOn.continuousOn.sub continuousOn_const).abs.mul
            hφt_cont.continuousOn).add
          ((hq_cont.comp_continuousOn (hv_sol j).contDiffOn.continuousOn).mul
            hφx_cont.continuousOn)).add
          ((continuousOn_const.mul
            (((hv_sol j).contDiffOn.continuousOn.sub continuousOn_const).abs)).mul
            hφxx_cont.continuousOn)).aestronglyMeasurable hΩ_open.measurableSet) hbound_int
        (fun j ↦ (ae_restrict_mem hΩ_open.measurableSet).mono fun p hp ↦ by
          have huk : |v j p.1 p.2 - k| ≤ M + |k| := by
            linarith [abs_sub (v j p.1 p.2) k, hv_bd j p.1 hp.1 p.2]
          have hq_bd : |kruzkovFlux f k (v j p.1 p.2)| ≤ F_M + |f k| := by
            have hf_u := hf_bd _ (abs_le.mp (hv_bd j p.1 hp.1 p.2))
            rw [kruzkovFlux_apply]
            split_ifs <;> linarith [abs_sub (f (v j p.1 p.2)) (f k),
              abs_sub (f k) (f (v j p.1 p.2))]
          rw [Real.norm_eq_abs]
          have h1 := abs_add_le (|v j p.1 p.2 - k| * φt p +
            kruzkovFlux f k (v j p.1 p.2) * φx p) (η (φ j) * |v j p.1 p.2 - k| * φxx p)
          have h2 := abs_add_le (|v j p.1 p.2 - k| * φt p) (kruzkovFlux f k (v j p.1 p.2) * φx p)
          simp only [abs_mul, abs_abs, abs_of_pos (hηφ_pos j)] at h1 h2; dsimp only [bound]
          have h3 : η (φ j) * |v j p.1 p.2 - k| ≤ M + |k| :=
            (mul_le_mul (hφ_le j) huk (abs_nonneg _) zero_le_one).trans (by simp)
          linarith [mul_le_mul_of_nonneg_right huk (abs_nonneg (φt p)),
            mul_le_mul_of_nonneg_right hq_bd (abs_nonneg (φx p)),
            mul_le_mul_of_nonneg_right h3 (abs_nonneg (φxx p))])
        (hprod_ae.mono fun _ hp ↦ ((((hp.sub tendsto_const_nhds).abs.mul_const _).add
            ((hq_cont.continuousAt.tendsto.comp hp).mul_const _)).add
            ((hηφ_lim.mul (hp.sub tendsto_const_nhds).abs).mul_const _)))
    exact ge_of_tendsto htend (Eventually.of_forall fun j ↦
      kruzkov_viscous_entropy_ineq hf (hηφ_pos j) (hv_sol j) (hv_bd j) k hφ)
  exact ⟨φ, w, hφ_mono,
    ⟨hw_memLp, hw_locInt, by rw [hw_nonpos 0 le_rfl], hw_cont, hw_ent⟩, hconv_l1⟩

/-- **Vanishing-viscosity $L^1_{\mathrm{loc}}$ convergence to the unique Kružkov entropy solution**:
for a $C^1$ flux $f$, $L^\infty$ initial datum $u_0$, uniformly bounded classical viscous solutions
$u^\varepsilon$ satisfying the one-sided Oleĭnik bound $1 / (c t)$, and the unique global 1D
Kružkov entropy solution $u$, $u^\varepsilon(t, \cdot) \to u(t, \cdot)$ in $L^1(K)$ as
$\varepsilon \to 0^+$ for every $t > 0$ and every compact $K \subset \mathbb{R}$. -/
theorem tendsto_l1_vanishingViscosity_of_oleinik
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {uε : ℝ → ℝ → ℝ → ℝ}
    (hsol : ∀ ε > 0, IsViscousConservationSolutionOn f ε u₀ (uε ε))
    (hbdd : ∀ ε > 0, ∀ t > 0, ∀ x : ℝ, |uε ε t x| ≤ M)
    (hol : ∀ ε > 0, ∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (uε ε t) 0)
    {u : ℝ → ℝ → ℝ} (hu : IsKruzkovEntropySolution1D f u₀ u)
    {t : ℝ} (ht : 0 < t) {K : Set ℝ} (hK : IsCompact K) :
    Tendsto (fun η ↦ eLpNorm (fun x ↦ uε η t x - u t x) 1 (volume.restrict K))
      (𝓝[>] 0) (𝓝 0) := by
  by_contra hnot
  rw [ENNReal.tendsto_nhds_zero] at hnot; push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  choose η hη_big hη_pos hη_lt using fun n : ℕ ↦ (hfreq.and_eventually
    (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))).exists
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hη_pos n).le) (fun n ↦ (hη_lt n).le)
      (by simpa only [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨φ, w, _, hw, hconv⟩ := exists_subseq_isKruzkovEntropySolution1D_of_vanishingViscosity
    hf hM hc hu₀ hu₀_bdd hsol hbdd hol hη_pos hη_lim
  have hconv_u : Tendsto
      (fun k ↦ eLpNorm (fun x ↦ uε (η (φ k)) t x - u t x) 1 (volume.restrict K)) atTop (𝓝 0) :=
    (hconv t ht K hK).congr fun k ↦ eLpNorm_congr_ae (ae_restrict_of_ae
      ((kruzkov1D_uniqueness_ae hf hu₀ hu hw ht.le).mono fun _ hx ↦ by dsimp only; rw [hx]))
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.mp hconv_u δ hδ_pos).exists
  exact not_le_of_gt (hη_big (φ k)) hk

end PaperLib.ConservationLaw
