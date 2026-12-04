module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.ConservationLaw.NonlocalScalar

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.Monotone

/-!
# Stieltjes Measure Representation and Convolution Calculus for Anisotropic Kernels

This module develops the one-dimensional Stieltjes measure representation and derivative calculus
for spatial convolutions against rescaled anisotropic kernels
$\eta_\varepsilon(z) = \varepsilon^{-1}\eta(z / \varepsilon)$ satisfying
`ConservationLaw.IsAnisotropicKernel`.

Given an anisotropic kernel $\eta$ and $\varepsilon > 0$, the reflected kernel
$g(r) = \eta_\varepsilon(-r)$ is non-increasing, nonnegative, bounded, and integrable on
$(0, \infty)$ with $\int_0^\infty g(r)\,dr = 1$. Its right-continuous regularization
$g^+(s) = \sup_{r > s} g(r)$ yields a monotone right-continuous Stieltjes function
$F(s) = -g^+(s)$ for $s \ge 0$ (constant equal to $-g^+(0)$ on $(-\infty, 0)$), whose associated
finite Borel measure $\nu_{\eta,\varepsilon}$ (`ConservationLaw.anisotropicMeasure`) is supported
on $(0, \infty)$, satisfies $\nu_{\eta,\varepsilon}((r, \infty)) = \eta_\varepsilon(-r)$ for
almost every $r > 0$, has total mass at most $M_\eta / \varepsilon$, and has unit first moment
$\int_{\mathbb{R}} s\,d\nu_{\eta,\varepsilon}(s) = 1$.

Via Tonelli/Fubini and dominated convergence, this representation yields exact derivative formulas
$$\frac{d}{dx}(f * \eta_\varepsilon)(x) =
  \int_{\mathbb{R}} \bigl(f(x + s) - f(x)\bigr)\,d\nu_{\eta,\varepsilon}(s),$$
second-derivative formulas for $C^1_b$ profiles, $L^\infty$ and Lipschitz bounds, one-sided
barrier inequalities, and joint spacetime continuity on $[0, T] \times \mathbb{R}$. All results
are proved under standard Lean axioms.

## Main declarations

* `ConservationLaw.anisotropicMeasure`: finite Borel Stieltjes measure $\nu_{\eta,\varepsilon}$
  associated with an anisotropic kernel $\eta$ and scale $\varepsilon > 0$.
* `ConservationLaw.isFiniteMeasure_anisotropicMeasure`,
  `ConservationLaw.anisotropicMeasure_Iic_zero`,
  `ConservationLaw.anisotropicMeasure_real_univ_le`,
  `ConservationLaw.anisotropicMeasure_real_Ioi_ae`,
  `ConservationLaw.integrable_id_anisotropicMeasure`,
  `ConservationLaw.integral_id_anisotropicMeasure`: structural properties of
  $\nu_{\eta,\varepsilon}$.
* `ConservationLaw.anisoConv`, `ConservationLaw.spatialConv_eq_anisoConv`: one-dimensional
  convolution $(f * \eta_\varepsilon)(x) = \int_{\mathbb{R}} f(y)\,\eta_\varepsilon(x - y)\,dy$.
* `ConservationLaw.anisoConv_mem_Icc`, `ConservationLaw.abs_anisoConv_le`,
  `ConservationLaw.abs_anisoConv_sub_le`: range preservation and $L^\infty$ stability.
* `ConservationLaw.hasDerivAt_anisoConv`, `ConservationLaw.abs_deriv_anisoConv_le`,
  `ConservationLaw.abs_deriv_anisoConv_sub_le`, `ConservationLaw.abs_deriv_anisoConv_lip`:
  first-derivative Stieltjes representation and quantitative bounds.
* `ConservationLaw.hasDerivAt_deriv_anisoConv`, `ConservationLaw.abs_deriv2_anisoConv_le`,
  `ConservationLaw.abs_deriv2_anisoConv_lip`: second-derivative Stieltjes representation and
  bounds.
* `ConservationLaw.deriv_anisoConv_ge_of_le`, `ConservationLaw.deriv_anisoConv_le_of_ge`:
  one-sided derivative barrier estimates.
* `ConservationLaw.continuousOn_spatialConv_rescaled`,
  `ConservationLaw.continuousOn_deriv_spatialConv_rescaled`,
  `ConservationLaw.continuousOn_deriv2_spatialConv_rescaled`: joint continuity on
  $[0, T] \times \mathbb{R}$.
-/

public section

noncomputable section

namespace ConservationLaw

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

/-! ### Internal helpers for the reflected kernel and its Stieltjes function -/

private def reflKernel (η : ℝ → ℝ) (ε : ℝ) (r : ℝ) : ℝ :=
  rescaledKernel η ε (-r)

private def reflKernelPlus (η : ℝ → ℝ) (ε : ℝ) (s : ℝ) : ℝ :=
  sSup (reflKernel η ε '' Ioi s)

private def anisoStieltjesFun (η : ℝ → ℝ) (ε : ℝ) (s : ℝ) : ℝ :=
  if 0 ≤ s then -reflKernelPlus η ε s else -reflKernelPlus η ε 0

private lemma reflKernel_nonneg {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ} (hε : 0 < ε)
    (r : ℝ) : 0 ≤ reflKernel η ε r :=
  rescaledKernel_nonneg hη.nonneg hε (-r)

private lemma reflKernel_le_div {η : ℝ → ℝ} {ε M : ℝ} (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M)
    (r : ℝ) : reflKernel η ε r ≤ M / ε := by
  simp only [reflKernel, rescaledKernel_apply, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM _)) (inv_nonneg.mpr hε.le)

private lemma reflKernel_antitoneOn {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) : AntitoneOn (reflKernel η ε) (Ici 0) :=
  fun _ hr₁ _ hr₂ hle ↦ monotoneOn_rescaledKernel hη.monotoneOn_nonpos hε
    (neg_nonpos.mpr hr₂) (neg_nonpos.mpr hr₁) (neg_le_neg hle)

private lemma reflKernel_image_nonempty (η : ℝ → ℝ) (ε s : ℝ) :
    (reflKernel η ε '' Ioi s).Nonempty :=
  ⟨reflKernel η ε (s + 1), s + 1, lt_add_one s, rfl⟩

private lemma bddAbove_reflKernel_image {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) (s : ℝ) : BddAbove (reflKernel η ε '' Ioi s) := by
  obtain ⟨M, hM⟩ := hη.bounded
  exact ⟨M / ε, by rintro _ ⟨r, _, rfl⟩; exact reflKernel_le_div hε hM r⟩

private lemma reflKernelPlus_nonneg {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) (s : ℝ) : 0 ≤ reflKernelPlus η ε s :=
  (reflKernel_nonneg hη hε (s + 1)).trans
    (le_csSup (bddAbove_reflKernel_image hη hε s) ⟨s + 1, lt_add_one s, rfl⟩)

private lemma reflKernelPlus_le_div {η : ℝ → ℝ} {ε M : ℝ} (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M)
    (s : ℝ) : reflKernelPlus η ε s ≤ M / ε :=
  csSup_le (reflKernel_image_nonempty η ε s)
    (by rintro _ ⟨r, _, rfl⟩; exact reflKernel_le_div hε hM r)

private lemma reflKernelPlus_anti {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) : Antitone (reflKernelPlus η ε) := fun s₁ s₂ hle ↦
  csSup_le_csSup (bddAbove_reflKernel_image hη hε s₁) (reflKernel_image_nonempty η ε s₂)
    (image_mono (Ioi_subset_Ioi hle))

private lemma anisoStieltjesFun_mono {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) : Monotone (anisoStieltjesFun η ε) := by
  intro s₁ s₂ hle
  simp only [anisoStieltjesFun]
  split_ifs with h₁ h₂ h₂
  · exact neg_le_neg (reflKernelPlus_anti hη hε hle)
  · exact absurd (h₁.trans hle) h₂
  · exact neg_le_neg (reflKernelPlus_anti hη hε h₂)
  · exact le_rfl

private lemma anisoStieltjesFun_right_continuous {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ContinuousWithinAt (anisoStieltjesFun η ε) (Ici s) s := by
  by_cases hs : 0 ≤ s
  · rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro δ hδ
    have hlt : reflKernelPlus η ε s - δ < sSup (reflKernel η ε '' Ioi s) := by
      dsimp only [reflKernelPlus]; linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hgu⟩ := exists_lt_of_lt_csSup (reflKernel_image_nonempty η ε s) hlt
    let t : ℝ := (s + u) / 2
    have hst : s < t := by dsimp [t]; linarith [mem_Ioi.mp hu]
    have htu : t < u := by dsimp [t]; linarith [mem_Ioi.mp hu]
    have ht_le : reflKernelPlus η ε s - δ < reflKernelPlus η ε t :=
      hgu.trans_le (le_csSup (bddAbove_reflKernel_image hη hε t) ⟨u, htu, rfl⟩)
    filter_upwards [Ico_mem_nhdsGE hst] with r hr
    have hmono := anisoStieltjesFun_mono hη hε
    have h1 := hmono hr.1
    have h2 := hmono hr.2.le
    have h3 : anisoStieltjesFun η ε t < anisoStieltjesFun η ε s + δ := by
      simp only [anisoStieltjesFun, hs, hs.trans hst.le, ↓reduceIte]; linarith
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  · push Not at hs
    have heq : anisoStieltjesFun η ε =ᶠ[𝓝 s] fun _ ↦ -reflKernelPlus η ε 0 := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      simp [anisoStieltjesFun, not_le.mpr (mem_Iio.mp hr)]
    exact (continuousAt_const.congr heq.symm).continuousWithinAt

private def anisoStieltjes {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) : StieltjesFunction ℝ where
  toFun := anisoStieltjesFun η ε
  mono' := anisoStieltjesFun_mono hη hε
  right_continuous' := anisoStieltjesFun_right_continuous hη hε

private lemma integral_Ioi_reflKernel_eq_one {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε : ℝ} (hε : 0 < ε) : ∫ r in Ioi (0 : ℝ), reflKernel η ε r = 1 := by
  have hneg : ∫ r in Ioi (0 : ℝ), reflKernel η ε r = ∫ z in Iic (0 : ℝ), rescaledKernel η ε z := by
    simpa [reflKernel] using integral_comp_neg_Ioi (0 : ℝ) (rescaledKernel η ε)
  rw [hneg]
  have hcompl : ∀ z ∉ Iic (0 : ℝ), rescaledKernel η ε z = 0 := fun z hz ↦
    rescaledKernel_eq_zero_of_pos hη.support_nonpos hε (not_le.mp hz)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_rescaledKernel hε, hη.integral_eq_one]

private lemma reflKernel_le_inv {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ} (hε : 0 < ε)
    {r : ℝ} (hr : 0 < r) : reflKernel η ε r ≤ 1 / r := by
  have hint : Integrable (reflKernel η ε) volume :=
    (integrable_rescaledKernel hη.integrable hε.ne').comp_neg
  have h1 : r * reflKernel η ε r = ∫ _ in Ioc 0 r, reflKernel η ε r := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hr.le]
  have h2 : ∫ _ in Ioc 0 r, reflKernel η ε r ≤ ∫ t in Ioc 0 r, reflKernel η ε t :=
    setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Ioc
      fun t ht ↦ reflKernel_antitoneOn hη hε ht.1.le hr.le ht.2
  have h3 : ∫ t in Ioc 0 r, reflKernel η ε t ≤ ∫ t in Ioi 0, reflKernel η ε t :=
    setIntegral_mono_set hint.integrableOn
      (Filter.Eventually.of_forall (reflKernel_nonneg hη hε))
      (Filter.Eventually.of_forall fun _ ht ↦ ht.1)
  rw [integral_Ioi_reflKernel_eq_one hη hε] at h3
  rw [le_div_iff₀' hr]; linarith

private lemma tendsto_anisoStieltjes_atBot {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (anisoStieltjes hη hε) atBot (𝓝 (-reflKernelPlus η ε 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
  change -reflKernelPlus η ε 0 = anisoStieltjesFun η ε s
  simp [anisoStieltjesFun, not_le.mpr hs]

private lemma tendsto_anisoStieltjes_atTop {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (anisoStieltjes hη hε) atTop (𝓝 0) := by
  have hplus : Tendsto (reflKernelPlus η ε) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      (Filter.Eventually.of_forall (reflKernelPlus_nonneg hη hε)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    refine csSup_le (reflKernel_image_nonempty η ε s) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact (reflKernel_le_inv hη hε (hs.trans hr)).trans (one_div_le_one_div_of_le hs hr.le)
  refine (by simpa using hplus.neg : Tendsto (fun s ↦ -reflKernelPlus η ε s) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  change -reflKernelPlus η ε s = anisoStieltjesFun η ε s
  simp [anisoStieltjesFun, hs]

/-! ### Stieltjes measure of an anisotropic kernel -/

/-- The finite Borel Stieltjes measure $\nu_{\eta,\varepsilon}$ on $\mathbb{R}$ associated with an
anisotropic kernel $\eta$ and scale $\varepsilon > 0$, supported on $(0, \infty)$ with tail
$\nu_{\eta,\varepsilon}((r, \infty)) = \eta_\varepsilon(-r)$ for almost every $r > 0$. Outside
the valid regime (`IsAnisotropicKernel η ∧ 0 < ε`), it defaults to the zero measure. -/
def anisotropicMeasure (η : ℝ → ℝ) (ε : ℝ) : Measure ℝ := by
  classical
  exact if h : IsAnisotropicKernel η ∧ 0 < ε then (anisoStieltjes h.1 h.2).measure else 0

private lemma anisotropicMeasure_eq {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) : anisotropicMeasure η ε = (anisoStieltjes hη hε).measure := by
  unfold anisotropicMeasure
  split_ifs with h
  · rfl
  · exact absurd ⟨hη, hε⟩ h

/-- The Stieltjes measure `anisotropicMeasure η ε` is a finite Borel measure. -/
theorem isFiniteMeasure_anisotropicMeasure {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε : ℝ} (hε : 0 < ε) : IsFiniteMeasure (anisotropicMeasure η ε) := by
  rw [anisotropicMeasure_eq hη hε]
  exact (anisoStieltjes hη hε).isFiniteMeasure
    (tendsto_anisoStieltjes_atBot hη hε) (tendsto_anisoStieltjes_atTop hη hε)

/-- The Stieltjes measure `anisotropicMeasure η ε` assigns zero mass to $(-\infty, 0]$. -/
theorem anisotropicMeasure_Iic_zero {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε : ℝ} (hε : 0 < ε) : anisotropicMeasure η ε (Iic 0) = 0 := by
  rw [anisotropicMeasure_eq hη hε,
    (anisoStieltjes hη hε).measure_Iic (tendsto_anisoStieltjes_atBot hη hε) 0]
  change ENNReal.ofReal (anisoStieltjesFun η ε 0 - (-reflKernelPlus η ε 0)) = 0
  simp [anisoStieltjesFun]

private lemma anisotropicMeasure_ae_mem_Ioi {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) : ∀ᵐ s ∂(anisotropicMeasure η ε), s ∈ Ioi (0 : ℝ) := by
  rw [ae_iff]
  have hset : {s : ℝ | s ∉ Ioi (0 : ℝ)} = Iic (0 : ℝ) := by ext s; simp
  rw [hset]
  exact anisotropicMeasure_Iic_zero hη hε

/-- Total mass bound $\nu_{\eta,\varepsilon}(\mathbb{R}) \le M_\eta / \varepsilon$ when
$|\eta| \le M_\eta$. -/
theorem anisotropicMeasure_real_univ_le {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε M_η : ℝ} (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M_η) :
    (anisotropicMeasure η ε).real univ ≤ M_η / ε := by
  rw [anisotropicMeasure_eq hη hε, Measure.real,
    (anisoStieltjes hη hε).measure_univ (tendsto_anisoStieltjes_atBot hη hε)
      (tendsto_anisoStieltjes_atTop hη hε),
    zero_sub, neg_neg, ENNReal.toReal_ofReal (reflKernelPlus_nonneg hη hε 0)]
  exact reflKernelPlus_le_div hε hM 0

private lemma anisotropicMeasure_Ioi_eq {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) :
    anisotropicMeasure η ε (Ioi r) = ENNReal.ofReal (reflKernelPlus η ε r) := by
  rw [anisotropicMeasure_eq hη hε,
    (anisoStieltjes hη hε).measure_Ioi (tendsto_anisoStieltjes_atTop hη hε) r]
  change ENNReal.ofReal (0 - anisoStieltjesFun η ε r) = ENNReal.ofReal (reflKernelPlus η ε r)
  simp [anisoStieltjesFun, hr]

private lemma anisotropicMeasure_real_Ioi_eq {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) :
    (anisotropicMeasure η ε).real (Ioi r) = reflKernelPlus η ε r := by
  rw [Measure.real, anisotropicMeasure_Ioi_eq hη hε hr,
    ENNReal.toReal_ofReal (reflKernelPlus_nonneg hη hε r)]

/-- Almost-everywhere tail identity
$\nu_{\eta,\varepsilon}((r, \infty)) = \eta_\varepsilon(-r)$ for Lebesgue-a.e. $r > 0$. -/
theorem anisotropicMeasure_real_Ioi_ae {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ r ∂(volume.restrict (Ioi 0)),
      (anisotropicMeasure η ε).real (Ioi r) = rescaledKernel η ε (-r) := by
  have hanti : AntitoneOn (reflKernel η ε) (Ioi 0) :=
    (reflKernel_antitoneOn hη hε).mono Ioi_subset_Ici_self
  have hnull : volume {r ∈ Ioi (0 : ℝ) |
      ¬ContinuousWithinAt (reflKernel η ε) (Ioi 0) r} = 0 :=
    hanti.countable_not_continuousWithinAt.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hae : ∀ᵐ r ∂volume,
      r ∉ {r ∈ Ioi (0 : ℝ) | ¬ContinuousWithinAt (reflKernel η ε) (Ioi 0) r} := by
    rw [ae_iff]; simpa using hnull
  filter_upwards [hae] with r hr hr_pos
  have hcont : ContinuousWithinAt (reflKernel η ε) (Ioi 0) r := by
    by_contra hnc; exact hr ⟨hr_pos, hnc⟩
  rw [anisotropicMeasure_real_Ioi_eq hη hε (mem_Ioi.mp hr_pos).le]
  change reflKernelPlus η ε r = reflKernel η ε r
  apply le_antisymm
  · refine csSup_le (reflKernel_image_nonempty η ε r) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hanti hr_pos ((mem_Ioi.mp hr_pos).trans ht) (mem_Ioi.mp ht).le
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have htend : Tendsto (reflKernel η ε) (𝓝[>] r) (𝓝 (reflKernel η ε r)) :=
      hcont.mono (Ioi_subset_Ioi (mem_Ioi.mp hr_pos).le)
    have hev : ∀ᶠ t in 𝓝[>] r, |reflKernel η ε t - reflKernel η ε r| < δ :=
      (Metric.tendsto_nhds.mp htend δ hδ).mono fun t ht ↦ by simpa [Real.dist_eq] using ht
    obtain ⟨t, ht_close, ht_gt⟩ := (hev.and self_mem_nhdsWithin).exists
    have hgt_le : reflKernel η ε t ≤ reflKernelPlus η ε r :=
      le_csSup (bddAbove_reflKernel_image hη hε r) ⟨t, ht_gt, rfl⟩
    linarith [(abs_lt.mp ht_close).1]

private lemma lintegral_indicator_lt_anisotropicMeasure {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ s, (∫⁻ r in Ioi (0 : ℝ), if r < s then (1 : ℝ≥0∞) else 0) ∂(anisotropicMeasure η ε) =
      ∫⁻ s, ENNReal.ofReal s ∂(anisotropicMeasure η ε) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (anisotropicMeasure_ae_mem_Ioi hη hε)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have heq : (fun r ↦ if r < s then (1 : ℝ≥0∞) else 0) = (Iio s).indicator (fun _ ↦ 1) := by
    ext r; simp [indicator, mem_Iio]
  rw [heq, lintegral_indicator measurableSet_Iio, lintegral_const, one_mul,
    Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iio,
    Iio_inter_Ioi, Real.volume_Ioo, sub_zero]

private lemma lintegral_ofReal_id_anisotropicMeasure {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ s, ENNReal.ofReal s ∂(anisotropicMeasure η ε) = 1 := by
  have : IsFiniteMeasure (anisotropicMeasure η ε) := isFiniteMeasure_anisotropicMeasure hη hε
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const measurable_const
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := anisotropicMeasure η ε) (f := fun r s ↦ if r < s then (1 : ℝ≥0∞) else 0)
    hmeas.aemeasurable
  have hlhs : ∫⁻ r in Ioi (0 : ℝ),
      ∫⁻ s, (if r < s then (1 : ℝ≥0∞) else 0) ∂(anisotropicMeasure η ε) = 1 := by
    have h1 : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ s, (if r < s then (1 : ℝ≥0∞) else 0) ∂(anisotropicMeasure η ε) =
          anisotropicMeasure η ε (Ioi r) := by
      intro r _
      have heq : (fun s ↦ if r < s then (1 : ℝ≥0∞) else 0) = (Ioi r).indicator (fun _ ↦ 1) := by
        ext s; simp [indicator, mem_Ioi]
      rw [heq, lintegral_indicator measurableSet_Ioi, lintegral_const, one_mul,
        Measure.restrict_apply_univ]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1]
    have hae : (fun r ↦ anisotropicMeasure η ε (Ioi r)) =ᵐ[volume.restrict (Ioi 0)]
        fun r ↦ ENNReal.ofReal (reflKernel η ε r) := by
      filter_upwards [anisotropicMeasure_real_Ioi_ae hη hε,
        ae_restrict_mem measurableSet_Ioi] with r hr hr_pos
      rw [anisotropicMeasure_Ioi_eq hη hε (mem_Ioi.mp hr_pos).le]
      rw [anisotropicMeasure_real_Ioi_eq hη hε (mem_Ioi.mp hr_pos).le] at hr
      rw [hr]; rfl
    rw [lintegral_congr_ae hae]
    have hint : IntegrableOn (reflKernel η ε) (Ioi 0) volume :=
      ((integrable_rescaledKernel hη.integrable hε.ne').comp_neg).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (reflKernel_nonneg hη hε)),
      integral_Ioi_reflKernel_eq_one hη hε, ENNReal.ofReal_one]
  rw [← lintegral_indicator_lt_anisotropicMeasure hη hε, ← hswap, hlhs]

/-- First-moment integrability $\int_{\mathbb{R}} |s|\,d\nu_{\eta,\varepsilon}(s) < \infty$. -/
theorem integrable_id_anisotropicMeasure {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε : ℝ} (hε : 0 < ε) : Integrable (fun s : ℝ ↦ s) (anisotropicMeasure η ε) := by
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun s : ℝ ↦ ‖s‖ₑ) =ᵐ[anisotropicMeasure η ε] fun s ↦ ENNReal.ofReal s :=
    (anisotropicMeasure_ae_mem_Ioi hη hε).mono fun s hs ↦ Real.eNorm_eq_ofReal (mem_Ioi.mp hs).le
  rw [lintegral_congr_ae heq, lintegral_ofReal_id_anisotropicMeasure hη hε]
  exact ENNReal.one_lt_top

/-- Unit first-moment identity $\int_{\mathbb{R}} s\,d\nu_{\eta,\varepsilon}(s) = 1$. -/
theorem integral_id_anisotropicMeasure {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε : ℝ} (hε : 0 < ε) : ∫ s, s ∂(anisotropicMeasure η ε) = 1 := by
  have hae : ∀ᵐ s ∂(anisotropicMeasure η ε), 0 ≤ s :=
    (anisotropicMeasure_ae_mem_Ioi hη hε).mono fun _ hs ↦ (mem_Ioi.mp hs).le
  rw [integral_eq_lintegral_of_nonneg_ae hae aestronglyMeasurable_id,
    lintegral_ofReal_id_anisotropicMeasure hη hε, ENNReal.toReal_one]

/-! ### One-dimensional anisotropic convolution and range/stability bounds -/

/-- One-dimensional spatial convolution $(f * \eta_\varepsilon)(x) =
\int_{\mathbb{R}} f(y)\,\eta_\varepsilon(x - y)\,dy$ against the rescaled kernel
$\eta_\varepsilon$. -/
def anisoConv (η : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f y * rescaledKernel η ε (x - y)

/-- Unfolding formula for `anisoConv`. -/
theorem anisoConv_def (η : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    anisoConv η ε f x = ∫ y, f y * rescaledKernel η ε (x - y) := by rfl

/-- Evaluation formula for `anisoConv`. -/
@[simp, grind =]
theorem anisoConv_apply (η : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    anisoConv η ε f x = ∫ y, f y * rescaledKernel η ε (x - y) := by rfl

/-- Identification of `spatialConv u (rescaledKernel η ε)` with `anisoConv`. -/
theorem spatialConv_eq_anisoConv (u : ℝ × ℝ → ℝ) (η : ℝ → ℝ) (ε t x : ℝ) :
    spatialConv u (rescaledKernel η ε) t x = anisoConv η ε (fun y ↦ u (t, y)) x := by
  rw [spatialConv_def, anisoConv_def]

private lemma anisoConv_eq_integral_shift (η : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    anisoConv η ε f x = ∫ z, f (x - z) * rescaledKernel η ε z := by
  rw [anisoConv_apply]
  have h := integral_sub_left_eq_self (fun z ↦ f (x - z) * rescaledKernel η ε z) volume x
  simpa [sub_sub_cancel] using h

private lemma anisoConv_eq_integral_Ioi {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε : ℝ}
    (hε : 0 < ε) (f : ℝ → ℝ) (x : ℝ) :
    anisoConv η ε f x = ∫ r in Ioi (0 : ℝ), f (x + r) * reflKernel η ε r := by
  rw [anisoConv_eq_integral_shift]
  have hcompl : ∀ z ∉ Iic (0 : ℝ), f (x - z) * rescaledKernel η ε z = 0 := fun z hz ↦ by
    rw [rescaledKernel_eq_zero_of_pos hη.support_nonpos hε (not_le.mp hz), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  simpa [reflKernel, sub_neg_eq_add] using
    (integral_comp_neg_Ioi (0 : ℝ) (fun z ↦ f (x - z) * rescaledKernel η ε z)).symm

private lemma integrable_mul_rescaledKernel {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε B : ℝ}
    (hε : 0 < ε) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∀ y, |f y| ≤ B) (x : ℝ) :
    Integrable (fun z ↦ f (x - z) * rescaledKernel η ε z) volume := by
  have hk : Integrable (rescaledKernel η ε) volume :=
    integrable_rescaledKernel hη.integrable hε.ne'
  refine (hk.const_mul B).mono'
    ((hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hk.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rescaledKernel_nonneg hη.nonneg hε z)]
  exact mul_le_mul_of_nonneg_right (hf_bdd _) (rescaledKernel_nonneg hη.nonneg hε z)

/-- Range preservation: if $f$ is continuous with $f(y) \in [a, b]$ for all $y \in \mathbb{R}$,
then $(f * \eta_\varepsilon)(x) \in [a, b]$. -/
theorem anisoConv_mem_Icc {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε a b : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mem : ∀ y, f y ∈ Icc a b) (x : ℝ) :
    anisoConv η ε f x ∈ Icc a b := by
  have hf_bdd : ∀ y, |f y| ≤ max |a| |b| := fun y ↦ by
    rw [abs_le]
    have ha : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨ha.trans (hf_mem y).1, (hf_mem y).2.trans hb⟩
  have hk : Integrable (rescaledKernel η ε) volume :=
    integrable_rescaledKernel hη.integrable hε.ne'
  have hint := integrable_mul_rescaledKernel hη hε hf_cont hf_bdd x
  have h1 : ∫ z, rescaledKernel η ε z = 1 := by
    rw [integral_rescaledKernel hε, hη.integral_eq_one]
  rw [anisoConv_eq_integral_shift]
  refine ⟨?_, ?_⟩
  · calc a = a * ∫ z, rescaledKernel η ε z := by rw [h1, mul_one]
      _ = ∫ z, a * rescaledKernel η ε z := (integral_const_mul a _).symm
      _ ≤ ∫ z, f (x - z) * rescaledKernel η ε z :=
        integral_mono (hk.const_mul a) hint fun z ↦
          mul_le_mul_of_nonneg_right (hf_mem _).1 (rescaledKernel_nonneg hη.nonneg hε z)
  · calc ∫ z, f (x - z) * rescaledKernel η ε z
        ≤ ∫ z, b * rescaledKernel η ε z :=
          integral_mono hint (hk.const_mul b) fun z ↦
            mul_le_mul_of_nonneg_right (hf_mem _).2 (rescaledKernel_nonneg hη.nonneg hε z)
      _ = b * ∫ z, rescaledKernel η ε z := integral_const_mul b _
      _ = b := by rw [h1, mul_one]

/-- $L^\infty$ contraction: $|(f * \eta_\varepsilon)(x)| \le B$ whenever $|f| \le B$. -/
theorem abs_anisoConv_le {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε B : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∀ y, |f y| ≤ B) (x : ℝ) :
    |anisoConv η ε f x| ≤ B :=
  abs_le.mpr (anisoConv_mem_Icc hη hε hf_cont (fun y ↦ abs_le.mp (hf_bdd y)) x)

/-- $L^\infty$ difference bound:
$|(f_1 * \eta_\varepsilon)(x) - (f_2 * \eta_\varepsilon)(x)| \le D$ whenever
$|f_1 - f_2| \le D$. -/
theorem abs_anisoConv_sub_le {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε B₁ B₂ D : ℝ}
    (hε : 0 < ε) {f₁ f₂ : ℝ → ℝ} (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂)
    (hf₁_bdd : ∀ y, |f₁ y| ≤ B₁) (hf₂_bdd : ∀ y, |f₂ y| ≤ B₂)
    (hD : ∀ y, |f₁ y - f₂ y| ≤ D) (x : ℝ) :
    |anisoConv η ε f₁ x - anisoConv η ε f₂ x| ≤ D := by
  have heq : anisoConv η ε f₁ x - anisoConv η ε f₂ x =
      anisoConv η ε (fun y ↦ f₁ y - f₂ y) x := by
    rw [anisoConv_eq_integral_shift, anisoConv_eq_integral_shift, anisoConv_eq_integral_shift,
      ← integral_sub (integrable_mul_rescaledKernel hη hε hf₁_cont hf₁_bdd x)
        (integrable_mul_rescaledKernel hη hε hf₂_cont hf₂_bdd x)]
    congr 1; ext z; ring
  rw [heq]
  exact abs_anisoConv_le hη hε (hf₁_cont.sub hf₂_cont) hD x

/-! ### First and second derivative formulas via `anisotropicMeasure` -/

private lemma anisoConv_sub_eq_integral_interval {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε B : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∀ y, |f y| ≤ B) (x h : ℝ) :
    anisoConv η ε f (x + h) - anisoConv η ε f x =
      ∫ s, (∫ v in (0 : ℝ)..h, (f (x + s + v) - f (x + v))) ∂(anisotropicMeasure η ε) := by
  have : IsFiniteMeasure (anisotropicMeasure η ε) := isFiniteMeasure_anisotropicMeasure hη hε
  have hint_g : IntegrableOn (reflKernel η ε) (Ioi 0) volume :=
    ((integrable_rescaledKernel hη.integrable hε.ne').comp_neg).integrableOn
  have hint_shift : ∀ a : ℝ, IntegrableOn (fun r ↦ f (a + r) * reflKernel η ε r) (Ioi 0) volume :=
    fun a ↦ (hint_g.const_mul B).mono'
      ((hf_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable.mul
        hint_g.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (reflKernel_nonneg hη hε r)]
        exact mul_le_mul_of_nonneg_right (hf_bdd _) (reflKernel_nonneg hη hε r))
  have hdiff : anisoConv η ε f (x + h) - anisoConv η ε f x =
      ∫ r in Ioi (0 : ℝ), (f (x + h + r) - f (x + r)) * reflKernel η ε r := by
    rw [anisoConv_eq_integral_Ioi hη hε, anisoConv_eq_integral_Ioi hη hε,
      ← integral_sub (hint_shift (x + h)) (hint_shift x)]
    congr 1; ext r; ring
  let Φ : ℝ → ℝ → ℝ := fun r s ↦ if r < s then f (x + h + r) - f (x + r) else 0
  have hΦ_eq_lhs : ∫ r in Ioi (0 : ℝ), (f (x + h + r) - f (x + r)) * reflKernel η ε r =
      ∫ r in Ioi (0 : ℝ), ∫ s, Φ r s ∂(anisotropicMeasure η ε) := by
    refine integral_congr_ae ?_
    filter_upwards [anisotropicMeasure_real_Ioi_ae hη hε] with r hr
    have hinner : ∫ s, Φ r s ∂(anisotropicMeasure η ε) =
        (f (x + h + r) - f (x + r)) * (anisotropicMeasure η ε).real (Ioi r) := by
      have heq : Φ r = (Ioi r).indicator (fun _ ↦ f (x + h + r) - f (x + r)) := by
        ext s; simp [Φ, indicator, mem_Ioi]
      rw [heq, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]
    rw [hinner, hr]; rfl
  have hΦ_meas : Measurable (uncurry Φ) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((hf_cont.comp (continuous_const.add continuous_fst)).sub
        (hf_cont.comp (continuous_const.add continuous_fst))).measurable measurable_const
  have hΦ_int :
      Integrable (uncurry Φ) ((volume.restrict (Ioi 0)).prod (anisotropicMeasure η ε)) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hind_meas : Measurable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        measurable_const measurable_const
    have hle : ∀ p : ℝ × ℝ, ‖uncurry Φ p‖ₑ ≤
        ENNReal.ofReal (2 * B) * (if p.1 < p.2 then 1 else 0) := by
      intro p; dsimp only [uncurry, Φ]
      split_ifs
      · rw [mul_one, Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |f (x + h + p.1) - f (x + p.1)| ≤ |f (x + h + p.1)| + |f (x + p.1)| := abs_sub _ _
          _ ≤ B + B := add_le_add (hf_bdd _) (hf_bdd _)
          _ = 2 * B := by ring
      · simp
    calc ∫⁻ p, ‖uncurry Φ p‖ₑ ∂((volume.restrict (Ioi 0)).prod (anisotropicMeasure η ε))
        ≤ ∫⁻ p, ENNReal.ofReal (2 * B) * (if p.1 < p.2 then 1 else 0)
            ∂((volume.restrict (Ioi 0)).prod (anisotropicMeasure η ε)) := lintegral_mono hle
      _ = ENNReal.ofReal (2 * B) *
            ∫⁻ p, (if p.1 < p.2 then (1 : ℝ≥0∞) else 0)
              ∂((volume.restrict (Ioi 0)).prod (anisotropicMeasure η ε)) :=
          lintegral_const_mul _ hind_meas
      _ = ENNReal.ofReal (2 * B) *
            ∫⁻ s, (∫⁻ r in Ioi (0 : ℝ), if r < s then (1 : ℝ≥0∞) else 0)
              ∂(anisotropicMeasure η ε) := by
          congr 1; exact lintegral_prod_symm _ hind_meas.aemeasurable
      _ = ENNReal.ofReal (2 * B) * 1 := by
          rw [lintegral_indicator_lt_anisotropicMeasure hη hε,
            lintegral_ofReal_id_anisotropicMeasure hη hε]
      _ < ⊤ := by rw [mul_one]; exact ENNReal.ofReal_lt_top
  rw [hdiff, hΦ_eq_lhs, integral_integral_swap hΦ_int]
  refine integral_congr_ae ?_
  filter_upwards [anisotropicMeasure_ae_mem_Ioi hη hε] with s hs
  have hs_pos : 0 < s := mem_Ioi.mp hs
  have hinner : ∫ r in Ioi (0 : ℝ), Φ r s = ∫ r in (0 : ℝ)..s, (f (x + h + r) - f (x + r)) := by
    have heq : (fun r ↦ Φ r s) = (Iio s).indicator (fun r ↦ f (x + h + r) - f (x + r)) := by
      ext r; simp [Φ, indicator, mem_Iio]
    rw [heq, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
      intervalIntegral.integral_of_le hs_pos.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [hinner]
  have hc : ∀ a : ℝ, Continuous (fun r ↦ f (a + r)) :=
    fun a ↦ hf_cont.comp (continuous_const.add continuous_id)
  rw [intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
  have hshift1 : ∫ r in (0 : ℝ)..s, f (x + h + r) = ∫ u in h..(s + h), f (x + u) := by
    have heq : (fun r ↦ f (x + h + r)) = fun r ↦ f (x + (r + h)) := by ext r; congr 1; ring
    rw [heq, intervalIntegral.integral_comp_add_right (fun u ↦ f (x + u)) h, zero_add]
  have hshift2 : ∫ v in (0 : ℝ)..h, f (x + s + v) = ∫ u in s..(s + h), f (x + u) := by
    have heq : (fun v ↦ f (x + s + v)) = fun v ↦ f (x + (v + s)) := by ext v; congr 1; ring
    rw [heq, intervalIntegral.integral_comp_add_right (fun u ↦ f (x + u)) s, zero_add, add_comm h s]
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    ((hc x).intervalIntegrable (μ := volume) 0 h)
    ((hc x).intervalIntegrable (μ := volume) h (s + h))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    ((hc x).intervalIntegrable (μ := volume) 0 s)
    ((hc x).intervalIntegrable (μ := volume) s (s + h))
  rw [intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _)
      ((hc _).intervalIntegrable _ _), hshift1, hshift2]
  linarith

/-- First-derivative Stieltjes representation: for continuous bounded $f$,
$$\frac{d}{dx}(f * \eta_\varepsilon)(x) =
  \int_{\mathbb{R}} \bigl(f(x + s) - f(x)\bigr)\,d\nu_{\eta,\varepsilon}(s).$$ -/
theorem hasDerivAt_anisoConv {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε B : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∀ y, |f y| ≤ B) (x : ℝ) :
    HasDerivAt (anisoConv η ε f)
      (∫ s, (f (x + s) - f x) ∂(anisotropicMeasure η ε)) x := by
  have : IsFiniteMeasure (anisotropicMeasure η ε) := isFiniteMeasure_anisotropicMeasure hη hε
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let Q : ℝ → ℝ → ℝ := fun h s ↦ h⁻¹ * ∫ v in (0 : ℝ)..h, (f (x + s + v) - f (x + v))
  have hslope_eq : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      h⁻¹ • (anisoConv η ε f (x + h) - anisoConv η ε f x) =
        ∫ s, Q h s ∂(anisotropicMeasure η ε) :=
    Filter.Eventually.of_forall fun h ↦ by
      rw [anisoConv_sub_eq_integral_interval hη hε hf_cont hf_bdd x h, smul_eq_mul,
        ← integral_const_mul]
  refine Tendsto.congr' (hslope_eq.mono fun _ h ↦ h.symm) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * B) ?_ ?_
    (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    exact (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hf_cont.comp ((continuous_const.add continuous_fst).add continuous_snd)).sub
          (hf_cont.comp (continuous_const.add continuous_snd))) 0 h)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv]
    have hint_le : |∫ v in (0 : ℝ)..h, (f (x + s + v) - f (x + v))| ≤ (2 * B) * |h| := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
        (C := 2 * B) (f := fun v ↦ f (x + s + v) - f (x + v)) fun v _ ↦ by
          rw [Real.norm_eq_abs]
          calc |f (x + s + v) - f (x + v)| ≤ |f (x + s + v)| + |f (x + v)| := abs_sub _ _
            _ ≤ B + B := add_le_add (hf_bdd _) (hf_bdd _)
            _ = 2 * B := by ring
      simpa [Real.norm_eq_abs, sub_zero] using hnorm
    calc |h|⁻¹ * |∫ v in (0 : ℝ)..h, (f (x + s + v) - f (x + v))|
        ≤ |h|⁻¹ * (2 * B * |h|) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (abs_nonneg _))
      _ = 2 * B := by field_simp [abs_ne_zero.mpr hh]
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    have hcont_v : Continuous (fun v ↦ f (x + s + v) - f (x + v)) :=
      (hf_cont.comp (continuous_const.add continuous_id)).sub
        (hf_cont.comp (continuous_const.add continuous_id))
    have hftc : HasDerivAt (fun h ↦ ∫ v in (0 : ℝ)..h, (f (x + s + v) - f (x + v)))
        (f (x + s + 0) - f (x + 0)) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hcont_v.intervalIntegrable 0 0)
        hcont_v.stronglyMeasurable.stronglyMeasurableAtFilter hcont_v.continuousAt
    rw [add_zero, add_zero, hasDerivAt_iff_tendsto_slope_zero] at hftc
    simpa [Q, smul_eq_mul, intervalIntegral.integral_same] using hftc

private lemma integrable_diff_anisotropicMeasure {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε B : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∀ y, |f y| ≤ B) (x : ℝ) :
    Integrable (fun s ↦ f (x + s) - f x) (anisotropicMeasure η ε) := by
  have : IsFiniteMeasure (anisotropicMeasure η ε) := isFiniteMeasure_anisotropicMeasure hη hε
  refine (integrable_const (2 * B)).mono'
    ((hf_cont.comp (continuous_const.add continuous_id)).sub continuous_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |f (x + s) - f x| ≤ |f (x + s)| + |f x| := abs_sub _ _
    _ ≤ B + B := add_le_add (hf_bdd _) (hf_bdd _)
    _ = 2 * B := by ring

private lemma abs_integral_anisotropicMeasure_le {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε M_η C : ℝ} (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M_η) {g : ℝ → ℝ}
    (hg_int : Integrable g (anisotropicMeasure η ε)) (hg_le : ∀ s, |g s| ≤ C) :
    |∫ s, g s ∂(anisotropicMeasure η ε)| ≤ C * (M_η / ε) := by
  have : IsFiniteMeasure (anisotropicMeasure η ε) := isFiniteMeasure_anisotropicMeasure hη hε
  have hC : 0 ≤ C := (abs_nonneg (g 0)).trans (hg_le 0)
  calc |∫ s, g s ∂(anisotropicMeasure η ε)|
      ≤ ∫ s, |g s| ∂(anisotropicMeasure η ε) := abs_integral_le_integral_abs
    _ ≤ ∫ _s, C ∂(anisotropicMeasure η ε) := integral_mono hg_int.abs (integrable_const C) hg_le
    _ = C * (anisotropicMeasure η ε).real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ C * (M_η / ε) := mul_le_mul_of_nonneg_left (anisotropicMeasure_real_univ_le hη hε hM) hC

/-- First-derivative $L^\infty$ bound:
$|(f * \eta_\varepsilon)'(x)| \le 2 B M_\eta / \varepsilon$. -/
theorem abs_deriv_anisoConv_le {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε M_η B : ℝ}
    (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M_η) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∀ y, |f y| ≤ B) (x : ℝ) :
    |deriv (anisoConv η ε f) x| ≤ 2 * B * (M_η / ε) := by
  rw [(hasDerivAt_anisoConv hη hε hf_cont hf_bdd x).deriv]
  exact abs_integral_anisotropicMeasure_le hη hε hM
    (integrable_diff_anisotropicMeasure hη hε hf_cont hf_bdd x) fun s ↦ by
      calc |f (x + s) - f x| ≤ |f (x + s)| + |f x| := abs_sub _ _
        _ ≤ B + B := add_le_add (hf_bdd _) (hf_bdd _)
        _ = 2 * B := by ring

/-- First-derivative difference bound:
$|(f_1 * \eta_\varepsilon)'(x) - (f_2 * \eta_\varepsilon)'(x)| \le 2 D M_\eta / \varepsilon$. -/
theorem abs_deriv_anisoConv_sub_le {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε M_η B₁ B₂ D : ℝ} (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M_η) {f₁ f₂ : ℝ → ℝ}
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂)
    (hf₁_bdd : ∀ y, |f₁ y| ≤ B₁) (hf₂_bdd : ∀ y, |f₂ y| ≤ B₂)
    (hD : ∀ y, |f₁ y - f₂ y| ≤ D) (x : ℝ) :
    |deriv (anisoConv η ε f₁) x - deriv (anisoConv η ε f₂) x| ≤ 2 * D * (M_η / ε) := by
  rw [(hasDerivAt_anisoConv hη hε hf₁_cont hf₁_bdd x).deriv,
    (hasDerivAt_anisoConv hη hε hf₂_cont hf₂_bdd x).deriv,
    ← integral_sub (integrable_diff_anisotropicMeasure hη hε hf₁_cont hf₁_bdd x)
      (integrable_diff_anisotropicMeasure hη hε hf₂_cont hf₂_bdd x)]
  exact abs_integral_anisotropicMeasure_le hη hε hM
    ((integrable_diff_anisotropicMeasure hη hε hf₁_cont hf₁_bdd x).sub
      (integrable_diff_anisotropicMeasure hη hε hf₂_cont hf₂_bdd x)) fun s ↦ by
      have heq : (f₁ (x + s) - f₁ x) - (f₂ (x + s) - f₂ x) =
          (f₁ (x + s) - f₂ (x + s)) - (f₁ x - f₂ x) := by ring
      rw [heq]
      calc |(f₁ (x + s) - f₂ (x + s)) - (f₁ x - f₂ x)|
          ≤ |f₁ (x + s) - f₂ (x + s)| + |f₁ x - f₂ x| := abs_sub _ _
        _ ≤ D + D := add_le_add (hD _) (hD _)
        _ = 2 * D := by ring

/-- First-derivative Lipschitz bound:
$|(f * \eta_\varepsilon)'(y) - (f * \eta_\varepsilon)'(x)| \le 2 L (M_\eta / \varepsilon) |y - x|$.
-/
theorem abs_deriv_anisoConv_lip {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε M_η B L : ℝ}
    (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M_η) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∀ y, |f y| ≤ B) (hf_lip : ∀ y z, |f y - f z| ≤ L * |y - z|) (x y : ℝ) :
    |deriv (anisoConv η ε f) y - deriv (anisoConv η ε f) x| ≤ 2 * L * (M_η / ε) * |y - x| := by
  rw [(hasDerivAt_anisoConv hη hε hf_cont hf_bdd y).deriv,
    (hasDerivAt_anisoConv hη hε hf_cont hf_bdd x).deriv,
    ← integral_sub (integrable_diff_anisotropicMeasure hη hε hf_cont hf_bdd y)
      (integrable_diff_anisotropicMeasure hη hε hf_cont hf_bdd x)]
  have hle := abs_integral_anisotropicMeasure_le hη hε hM
    ((integrable_diff_anisotropicMeasure hη hε hf_cont hf_bdd y).sub
      (integrable_diff_anisotropicMeasure hη hε hf_cont hf_bdd x))
    (C := 2 * L * |y - x|) fun s ↦ by
      dsimp only [Pi.sub_apply]
      have heq : (f (y + s) - f y) - (f (x + s) - f x) =
          (f (y + s) - f (x + s)) - (f y - f x) := by ring
      rw [heq]
      calc |(f (y + s) - f (x + s)) - (f y - f x)|
          ≤ |f (y + s) - f (x + s)| + |f y - f x| := abs_sub _ _
        _ ≤ L * |(y + s) - (x + s)| + L * |y - x| := add_le_add (hf_lip _ _) (hf_lip _ _)
        _ = 2 * L * |y - x| := by rw [add_sub_add_right_eq_sub]; ring
  simpa [Pi.sub_apply, mul_assoc, mul_left_comm, mul_comm] using hle

/-- Second-derivative Stieltjes representation: for $f \in C^1_b(\mathbb{R})$,
$$\frac{d^2}{dx^2}(f * \eta_\varepsilon)(x) =
  \int_{\mathbb{R}} \bigl(f'(x + s) - f'(x)\bigr)\,d\nu_{\eta,\varepsilon}(s).$$ -/
theorem hasDerivAt_deriv_anisoConv {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε B₀ B₁ : ℝ}
    (hε : 0 < ε) {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f) (hf'_cont : Continuous (deriv f))
    (hf_bdd : ∀ y, |f y| ≤ B₀) (hf'_bdd : ∀ y, |deriv f y| ≤ B₁) (x : ℝ) :
    HasDerivAt (deriv (anisoConv η ε f))
      (∫ s, (deriv f (x + s) - deriv f x) ∂(anisotropicMeasure η ε)) x := by
  have : IsFiniteMeasure (anisotropicMeasure η ε) := isFiniteMeasure_anisotropicMeasure hη hε
  have hfn : deriv (anisoConv η ε f) =
      fun y ↦ ∫ s, (f (y + s) - f y) ∂(anisotropicMeasure η ε) := by
    ext y; exact (hasDerivAt_anisoConv hη hε hf_diff.continuous hf_bdd y).deriv
  rw [hfn]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := anisotropicMeasure η ε)
    (F := fun y s ↦ f (y + s) - f y) (F' := fun y s ↦ deriv f (y + s) - deriv f y)
    (bound := fun _ ↦ 2 * B₁) (s := univ) univ_mem
    (Filter.Eventually.of_forall fun y ↦
      ((hf_diff.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const).aestronglyMeasurable)
    (integrable_diff_anisotropicMeasure hη hε hf_diff.continuous hf_bdd x)
    ((hf'_cont.comp (continuous_const.add continuous_id)).sub continuous_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s y _ ↦ by
      rw [Real.norm_eq_abs]
      calc |deriv f (y + s) - deriv f y| ≤ |deriv f (y + s)| + |deriv f y| := abs_sub _ _
        _ ≤ B₁ + B₁ := add_le_add (hf'_bdd _) (hf'_bdd _)
        _ = 2 * B₁ := by ring)
    (integrable_const _)
    (Filter.Eventually.of_forall fun s y _ ↦ by
      have h1 : HasDerivAt (fun z ↦ f (z + s)) (deriv f (y + s)) y := by
        simpa [Function.comp_def] using
          (hf_diff (y + s)).hasDerivAt.comp y ((hasDerivAt_id y).add_const s)
      exact h1.sub (hf_diff y).hasDerivAt)
  exact hd.2

/-- Second-derivative $L^\infty$ bound:
$|(f * \eta_\varepsilon)''(x)| \le 2 B_1 M_\eta / \varepsilon$. -/
theorem abs_deriv2_anisoConv_le {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε M_η B₀ B₁ : ℝ}
    (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M_η) {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf'_cont : Continuous (deriv f)) (hf_bdd : ∀ y, |f y| ≤ B₀)
    (hf'_bdd : ∀ y, |deriv f y| ≤ B₁) (x : ℝ) :
    |deriv (deriv (anisoConv η ε f)) x| ≤ 2 * B₁ * (M_η / ε) := by
  rw [(hasDerivAt_deriv_anisoConv hη hε hf_diff hf'_cont hf_bdd hf'_bdd x).deriv]
  exact abs_integral_anisotropicMeasure_le hη hε hM
    (integrable_diff_anisotropicMeasure hη hε hf'_cont hf'_bdd x) fun s ↦ by
      calc |deriv f (x + s) - deriv f x| ≤ |deriv f (x + s)| + |deriv f x| := abs_sub _ _
        _ ≤ B₁ + B₁ := add_le_add (hf'_bdd _) (hf'_bdd _)
        _ = 2 * B₁ := by ring

/-- Second-derivative Lipschitz bound:
$|(f * \eta_\varepsilon)''(y) - (f * \eta_\varepsilon)''(x)| \le
2 L_2 (M_\eta / \varepsilon) |y - x|$. -/
theorem abs_deriv2_anisoConv_lip {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε M_η B₀ B₁ L₂ : ℝ}
    (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M_η) {f : ℝ → ℝ} (hf_diff : Differentiable ℝ f)
    (hf'_cont : Continuous (deriv f)) (hf_bdd : ∀ y, |f y| ≤ B₀)
    (hf'_bdd : ∀ y, |deriv f y| ≤ B₁)
    (hf'_lip : ∀ y z, |deriv f y - deriv f z| ≤ L₂ * |y - z|) (x y : ℝ) :
    |deriv (deriv (anisoConv η ε f)) y - deriv (deriv (anisoConv η ε f)) x| ≤
      2 * L₂ * (M_η / ε) * |y - x| := by
  rw [(hasDerivAt_deriv_anisoConv hη hε hf_diff hf'_cont hf_bdd hf'_bdd y).deriv,
    (hasDerivAt_deriv_anisoConv hη hε hf_diff hf'_cont hf_bdd hf'_bdd x).deriv,
    ← integral_sub (integrable_diff_anisotropicMeasure hη hε hf'_cont hf'_bdd y)
      (integrable_diff_anisotropicMeasure hη hε hf'_cont hf'_bdd x)]
  have hle := abs_integral_anisotropicMeasure_le hη hε hM
    ((integrable_diff_anisotropicMeasure hη hε hf'_cont hf'_bdd y).sub
      (integrable_diff_anisotropicMeasure hη hε hf'_cont hf'_bdd x))
    (C := 2 * L₂ * |y - x|) fun s ↦ by
      dsimp only [Pi.sub_apply]
      have heq : (deriv f (y + s) - deriv f y) - (deriv f (x + s) - deriv f x) =
          (deriv f (y + s) - deriv f (x + s)) - (deriv f y - deriv f x) := by ring
      rw [heq]
      calc |(deriv f (y + s) - deriv f (x + s)) - (deriv f y - deriv f x)|
          ≤ |deriv f (y + s) - deriv f (x + s)| + |deriv f y - deriv f x| := abs_sub _ _
        _ ≤ L₂ * |(y + s) - (x + s)| + L₂ * |y - x| := add_le_add (hf'_lip _ _) (hf'_lip _ _)
        _ = 2 * L₂ * |y - x| := by rw [add_sub_add_right_eq_sub]; ring
  simpa [Pi.sub_apply, mul_assoc, mul_left_comm, mul_comm] using hle

/-! ### One-sided derivative barrier inequalities -/

/-- Lower derivative barrier: if $c \le f(y)$ for all $y \in \mathbb{R}$, then
$-(M_\eta / \varepsilon)(f(x) - c) \le (f * \eta_\varepsilon)'(x)$. -/
theorem deriv_anisoConv_ge_of_le {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε M_η B c : ℝ}
    (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M_η) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∀ y, |f y| ≤ B) (hc : ∀ y, c ≤ f y) (x : ℝ) :
    -(M_η / ε) * (f x - c) ≤ deriv (anisoConv η ε f) x := by
  have : IsFiniteMeasure (anisotropicMeasure η ε) := isFiniteMeasure_anisotropicMeasure hη hε
  rw [(hasDerivAt_anisoConv hη hε hf_cont hf_bdd x).deriv]
  have hfx : 0 ≤ f x - c := sub_nonneg.mpr (hc x)
  calc -(M_η / ε) * (f x - c)
      ≤ -(anisotropicMeasure η ε).real univ * (f x - c) := by
        have hle := mul_le_mul_of_nonneg_right (anisotropicMeasure_real_univ_le hη hε hM) hfx
        linarith
    _ = ∫ _s, (c - f x) ∂(anisotropicMeasure η ε) := by rw [integral_const, smul_eq_mul]; ring
    _ ≤ ∫ s, (f (x + s) - f x) ∂(anisotropicMeasure η ε) :=
        integral_mono (integrable_const _)
          (integrable_diff_anisotropicMeasure hη hε hf_cont hf_bdd x)
          fun s ↦ sub_le_sub_right (hc (x + s)) (f x)

/-- Upper derivative barrier: if $f(y) \le c$ for all $y \in \mathbb{R}$, then
$(f * \eta_\varepsilon)'(x) \le (M_\eta / \varepsilon)(c - f(x))$. -/
theorem deriv_anisoConv_le_of_ge {η : ℝ → ℝ} (hη : IsAnisotropicKernel η) {ε M_η B c : ℝ}
    (hε : 0 < ε) (hM : ∀ x, |η x| ≤ M_η) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∀ y, |f y| ≤ B) (hc : ∀ y, f y ≤ c) (x : ℝ) :
    deriv (anisoConv η ε f) x ≤ (M_η / ε) * (c - f x) := by
  have : IsFiniteMeasure (anisotropicMeasure η ε) := isFiniteMeasure_anisotropicMeasure hη hε
  rw [(hasDerivAt_anisoConv hη hε hf_cont hf_bdd x).deriv]
  have hfx : 0 ≤ c - f x := sub_nonneg.mpr (hc x)
  calc ∫ s, (f (x + s) - f x) ∂(anisotropicMeasure η ε)
      ≤ ∫ _s, (c - f x) ∂(anisotropicMeasure η ε) :=
        integral_mono (integrable_diff_anisotropicMeasure hη hε hf_cont hf_bdd x)
          (integrable_const _) fun s ↦ sub_le_sub_right (hc (x + s)) (f x)
    _ = (anisotropicMeasure η ε).real univ * (c - f x) := by rw [integral_const, smul_eq_mul]
    _ ≤ (M_η / ε) * (c - f x) :=
        mul_le_mul_of_nonneg_right (anisotropicMeasure_real_univ_le hη hε hM) hfx

/-! ### Joint spacetime continuity on $[0, T] \times \mathbb{R}$ -/

private lemma continuous_slice {T : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (fun y ↦ g (t, y)) :=
  continuousOn_univ.mp
    (hg.comp (continuous_const.prodMk continuous_id).continuousOn fun w _ ↦ ⟨ht, mem_univ w⟩)

private lemma continuousOn_integral_diff_anisotropicMeasure {η : ℝ → ℝ}
    (hη : IsAnisotropicKernel η) {ε T C : ℝ} (hε : 0 < ε) {g : ℝ × ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 T ×ˢ univ))
    (hg_bdd : ∀ t ∈ Icc 0 T, ∀ y, |g (t, y)| ≤ C) :
    ContinuousOn (fun q : ℝ × ℝ ↦
      ∫ s, (g (q.1, q.2 + s) - g (q.1, q.2)) ∂(anisotropicMeasure η ε))
      (Icc 0 T ×ˢ univ) := by
  have : IsFiniteMeasure (anisotropicMeasure η ε) := isFiniteMeasure_anisotropicMeasure hη hε
  refine continuousOn_of_dominated (bound := fun _ ↦ 2 * C) ?_ ?_ (integrable_const _) ?_
  · intro q hq
    exact (((continuous_slice hg_cont hq.1).comp (continuous_const.add continuous_id)).sub
      continuous_const).aestronglyMeasurable
  · intro q hq
    refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs]
    calc |g (q.1, q.2 + s) - g (q.1, q.2)|
        ≤ |g (q.1, q.2 + s)| + |g (q.1, q.2)| := abs_sub _ _
      _ ≤ C + C := add_le_add (hg_bdd q.1 hq.1 _) (hg_bdd q.1 hq.1 _)
      _ = 2 * C := by ring
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ g (q.1, q.2 + s)) (Icc 0 T ×ˢ univ) :=
      hg_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        fun q hq ↦ ⟨hq.1, mem_univ _⟩
    exact h1.sub hg_cont

/-- Joint continuity of $(t, x) \mapsto (f(t, \cdot) * \eta_\varepsilon)(x)$ on
$[0, T] \times \mathbb{R}$. -/
theorem continuousOn_spatialConv_rescaled {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε T B : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hf_bdd : ∀ t ∈ Icc 0 T, ∀ y, |f (t, y)| ≤ B) :
    ContinuousOn (fun q : ℝ × ℝ ↦ anisoConv η ε (fun y ↦ f (q.1, y)) q.2)
      (Icc 0 T ×ˢ univ) := by
  have hk : Integrable (rescaledKernel η ε) volume :=
    integrable_rescaledKernel hη.integrable hε.ne'
  have hcongr : ContinuousOn (fun q : ℝ × ℝ ↦
      ∫ z, f (q.1, q.2 - z) * rescaledKernel η ε z) (Icc 0 T ×ˢ univ) := by
    refine continuousOn_of_dominated (bound := fun z ↦ B * rescaledKernel η ε z) ?_ ?_
      (hk.const_mul B) ?_
    · intro q hq
      exact ((continuous_slice hf_cont hq.1).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hk.aestronglyMeasurable
    · intro q hq
      refine Filter.Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rescaledKernel_nonneg hη.nonneg hε z)]
      exact mul_le_mul_of_nonneg_right (hf_bdd q.1 hq.1 _)
        (rescaledKernel_nonneg hη.nonneg hε z)
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ f (q.1, q.2 - z)) (Icc 0 T ×ˢ univ) :=
        hf_cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
          fun q hq ↦ ⟨hq.1, mem_univ _⟩
      exact h1.mul continuousOn_const
  exact hcongr.congr fun q _ ↦ anisoConv_eq_integral_shift η ε (fun y ↦ f (q.1, y)) q.2

/-- Joint continuity of $(t, x) \mapsto \partial_x (f(t, \cdot) * \eta_\varepsilon)(x)$ on
$[0, T] \times \mathbb{R}$. -/
theorem continuousOn_deriv_spatialConv_rescaled {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε T B : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hf_bdd : ∀ t ∈ Icc 0 T, ∀ y, |f (t, y)| ≤ B) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (anisoConv η ε (fun y ↦ f (q.1, y))) q.2)
      (Icc 0 T ×ˢ univ) :=
  (continuousOn_integral_diff_anisotropicMeasure hη hε hf_cont hf_bdd).congr fun q hq ↦
    (hasDerivAt_anisoConv hη hε (continuous_slice hf_cont hq.1) (hf_bdd q.1 hq.1) q.2).deriv

/-- Joint continuity of $(t, x) \mapsto \partial_{xx} (f(t, \cdot) * \eta_\varepsilon)(x)$ on
$[0, T] \times \mathbb{R}$. -/
theorem continuousOn_deriv2_spatialConv_rescaled {η : ℝ → ℝ} (hη : IsAnisotropicKernel η)
    {ε T B B₁ : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ}
    (hf_bdd : ∀ t ∈ Icc 0 T, ∀ y, |f (t, y)| ≤ B)
    (hf_diff : ∀ t ∈ Icc 0 T, Differentiable ℝ (fun y ↦ f (t, y)))
    (hf'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun y ↦ f (q.1, y)) q.2)
      (Icc 0 T ×ˢ univ))
    (hf'_bdd : ∀ t ∈ Icc 0 T, ∀ y, |deriv (fun y ↦ f (t, y)) y| ≤ B₁) :
    ContinuousOn (fun q : ℝ × ℝ ↦ deriv (deriv (anisoConv η ε (fun y ↦ f (q.1, y)))) q.2)
      (Icc 0 T ×ˢ univ) :=
  (continuousOn_integral_diff_anisotropicMeasure hη hε hf'_cont hf'_bdd).congr fun q hq ↦
    (hasDerivAt_deriv_anisoConv hη hε (hf_diff q.1 hq.1) (continuous_slice hf'_cont hq.1)
      (hf_bdd q.1 hq.1) (hf'_bdd q.1 hq.1) q.2).deriv

end ConservationLaw
