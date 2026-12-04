module

public import PaperLib.Analysis.Complex.PreSchwarzian.Basic

import PaperLib.Analysis.Complex.BeckerPommerenke
import PaperLib.Analysis.Complex.BeckerUnivalence
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Homotopy.Covering

/-!
# Becker's Pre-Schwarzian Univalence Criterion on the Unit Disc

Establishes Becker's univalence criterion
(`PaperLib.Complex.injOn_ball_of_norm_mul_preSchwarzian_le_one`,
`PaperLib.Complex.injOn_ball_of_preSchwarzianNormENNReal_le_one`,
`PaperLib.Complex.IsNormalizedAnalytic.isSchlicht_of_preSchwarzianNormENNReal_le_one`,
`PaperLib.Complex.IsNormalizedAnalytic.isSchlicht_of_preSchwarzianNorm_le_one`) on
`Metric.ball (0 : ℂ) 1` via dilated Becker–Pommerenke reflection extensions, $C^1$ Fréchet
differentiability across the unit circle, Wirtinger invertibility, coercivity, and covering-map
injectivity, together with sharpness and totalized-value counterexample witnesses.

## Main results

- `PaperLib.Complex.injOn_ball_of_norm_mul_preSchwarzian_le_one`,
  `PaperLib.Complex.injOn_ball_of_preSchwarzianNormENNReal_le_one`,
  `PaperLib.Complex.IsNormalizedAnalytic.isSchlicht_of_preSchwarzianNormENNReal_le_one`,
  `PaperLib.Complex.IsNormalizedAnalytic.isSchlicht_of_preSchwarzianNorm_le_one`.
- `PaperLib.Complex.exists_hasFinitePreSchwarzianNorm_not_injOn`,
  `PaperLib.Complex.exists_isLocallyUnivalent_preSchwarzianNormENNReal_top_not_injOn`.

## References

- J. Becker, *Löwnersche Differentialgleichung und quasikonform fortsetzbare schlichte
  Funktionen*, J. Reine Angew. Math. **255** (1972), 23–43,
  DOI: `10.1515/crll.1972.255.23`.
- S. Ruscheweyh, *New criteria for univalent functions*, Proc. Amer. Math. Soc. **49** (1975),
  109–115, DOI: `10.1090/s0002-9939-1975-0367176-1`.
- Y. C. Kim, S. Ponnusamy, and T. Sugawa, *Mapping properties of nonlinear integral operators and
  pre-Schwarzian derivatives*, J. Math. Anal. Appl. **299** (2004), 433–447,
  DOI: `10.1016/j.jmaa.2004.03.081`.
- J. A. Jenkins, *Univalent Functions and Conformal Mapping*, Springer, Berlin–Heidelberg (1958),
  DOI: `10.1007/978-3-642-88563-1`.
- G. Schober, *Univalent Functions—Selected Topics*, Lecture Notes in Mathematics **478**,
  Springer, Berlin–Heidelberg (1975), DOI: `10.1007/bfb0077279`.
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace PaperLib.Complex
open _root_.Complex

/-! ### Becker's univalence criterion via dilated reflection extension -/

section BeckerDisc

private noncomputable def unitRetract (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else (conj z)⁻¹

private lemma continuous_unitRetract : Continuous unitRetract := by
  have hcover : {z : ℂ | ‖z‖ ≤ 1} ∪ {z : ℂ | 1 ≤ ‖z‖} = univ := by
    ext z; simp [le_total ‖z‖ 1]
  have h1 : ContinuousOn unitRetract {z : ℂ | ‖z‖ ≤ 1} :=
    continuousOn_id.congr fun z hz ↦ by simp [unitRetract, show ‖z‖ ≤ 1 from hz]
  have h2 : ContinuousOn unitRetract {z : ℂ | 1 ≤ ‖z‖} := by
    have hc : ContinuousOn (fun z : ℂ ↦ (conj z)⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
      continuous_conj.continuousOn.inv₀ fun z (hz : 1 ≤ ‖z‖) ↦ by
        rw [ne_eq, map_eq_zero]
        exact norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
    refine hc.congr fun z (hz : 1 ≤ ‖z‖) ↦ ?_
    by_cases hle : ‖z‖ ≤ 1
    · have heq : ‖z‖ = 1 := le_antisymm hle hz
      have hinv : (conj z)⁻¹ = z :=
        inv_eq_of_mul_eq_one_left (by rw [mul_conj, normSq_eq_norm_sq, heq]; norm_num)
      simp [unitRetract, hle, hinv]
    · simp [unitRetract, hle]
  rw [← continuousOn_univ, ← hcover]
  exact h1.union_of_isClosed h2 (isClosed_le continuous_norm continuous_const)
    (isClosed_le continuous_const continuous_norm)

private lemma norm_unitRetract_le_one (z : ℂ) : ‖unitRetract z‖ ≤ 1 := by
  by_cases h : ‖z‖ ≤ 1
  · simp [unitRetract, h]
  · have hgt : 1 < ‖z‖ := not_le.mp h
    simp only [unitRetract, h, ↓reduceIte, norm_inv, norm_conj]
    exact (inv_lt_one_of_one_lt₀ hgt).le

private noncomputable def beckerExtFDeriv (h : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  if ‖z‖ ≤ 1 then wirtingerMap (deriv h z) 0
  else wirtingerMap (deriv h (conj z)⁻¹)
    (-((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹) * deriv (deriv h) (conj z)⁻¹)

private lemma hasFDerivAt_beckerPommerenkeExtension_of_differentiableOn {h : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (z₀ : ℂ) :
    HasFDerivAt (beckerPommerenkeExtension h) (beckerExtFDeriv h z₀) z₀ := by
  have hball_open : IsOpen (Metric.ball (0 : ℂ) R) := isOpen_ball
  rcases lt_trichotomy ‖z₀‖ 1 with hlt | heq | hgt
  · have hev : beckerPommerenkeExtension h =ᶠ[𝓝 z₀] h :=
      beckerPommerenkeExtension_eventuallyEq_of_norm_lt_one h hlt
    have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hlt.trans hR)
    have hfd : HasFDerivAt h ((ContinuousLinearMap.mul ℝ ℂ (deriv h z₀))) z₀ := by
      have h1 := ((hh.differentiableAt
        (hball_open.mem_nhds hz₀_mem)).hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have heq_m : (ContinuousLinearMap.toSpanSingleton ℂ (deriv h z₀)).restrictScalars ℝ =
          ContinuousLinearMap.mul ℝ ℂ (deriv h z₀) := by ext v; simp [mul_comm]
      rwa [heq_m] at h1
    have heq_w : ContinuousLinearMap.mul ℝ ℂ (deriv h z₀) = beckerExtFDeriv h z₀ := by
      ext v
      simp [beckerExtFDeriv, hlt.le, wirtingerMap_apply]
    exact (heq_w ▸ hfd).congr_of_eventuallyEq hev
  · have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (heq.symm ▸ hR)
    have hh_at : HasDerivAt h (deriv h z₀) z₀ :=
      (hh.differentiableAt (hball_open.mem_nhds hz₀_mem)).hasDerivAt
    have hdh_cont : ContinuousAt (deriv h) z₀ :=
      ((hh.deriv hball_open).differentiableAt (hball_open.mem_nhds hz₀_mem)).continuousAt
    have heq_fd : beckerExtFDeriv h z₀ = wirtingerMap (deriv h z₀) 0 := by
      simp [beckerExtFDeriv, heq.le]
    rw [heq_fd, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp hh_at.isLittleO (half_pos hc))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hdh_cont (c / 4) (by positivity)
    rw [Metric.eventually_nhds_iff]
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz ↦ ?_⟩
    rw [beckerPommerenkeExtension_of_norm_le_one h heq.le, wirtingerMap_apply, zero_mul, add_zero]
    by_cases hle : ‖z‖ ≤ 1
    · rw [beckerPommerenkeExtension_of_norm_le_one h hle]
      have h1 : ‖h z - h z₀ - deriv h z₀ * (z - z₀)‖ ≤ c / 2 * ‖z - z₀‖ := by
        simpa [smul_eq_mul, mul_comm] using hδ₁ (hz.trans_le (min_le_left _ _))
      exact h1.trans (by nlinarith [norm_nonneg (z - z₀)])
    · have hgt' : 1 < ‖z‖ := not_le.mp hle
      have hcz_ne : conj z ≠ 0 := by
        rw [ne_eq, map_eq_zero]
        exact norm_pos_iff.mp (zero_lt_one.trans hgt')
      let w : ℂ := (conj z)⁻¹
      have hw_diff_eq : w - z₀ = z₀ * conj (z₀ - z) / conj z := by
        have hmul : z₀ * conj z₀ = 1 := by rw [mul_conj, normSq_eq_norm_sq, heq]; norm_num
        dsimp [w]
        field_simp [hcz_ne]
        rw [map_sub]
        linear_combination -hmul
      have hw_norm : ‖w - z₀‖ < ‖z - z₀‖ := by
        rw [hw_diff_eq, norm_div, norm_mul, norm_conj, norm_conj, heq, one_mul, norm_sub_rev]
        exact div_lt_self (norm_pos_iff.mpr fun h0 ↦ by
          rw [sub_eq_zero.mp h0, heq] at hgt'; exact lt_irrefl 1 hgt') hgt'
      have hzw_norm : ‖z - w‖ ≤ 2 * ‖z - z₀‖ := by
        rw [show z - w = (z - z₀) - (w - z₀) by ring]
        linarith [norm_sub_le (z - z₀) (w - z₀), hw_norm]
      have hw_dist : dist w z₀ < ‖z - z₀‖ := by simpa [dist_eq_norm] using hw_norm
      have hz_norm' : ‖z - z₀‖ < min δ₁ δ₂ := by simpa [dist_eq_norm] using hz
      have h1 : ‖h w - h z₀ - deriv h z₀ * (w - z₀)‖ ≤ c / 2 * ‖w - z₀‖ := by
        simpa [smul_eq_mul, mul_comm] using
          hδ₁ (hw_dist.trans (hz_norm'.trans_le (min_le_left _ _)))
      have h2 := (hδ₂ (hw_dist.trans (hz_norm'.trans_le (min_le_right _ _)))).le
      rw [dist_eq_norm] at h2
      rw [beckerPommerenkeExtension_of_one_lt_norm h hgt', beckerPommerenkeExterior_apply,
        show h w + deriv h w * (z - w) - h z₀ - deriv h z₀ * (z - z₀) =
          (h w - h z₀ - deriv h z₀ * (w - z₀)) + (deriv h w - deriv h z₀) * (z - w) by ring]
      have htri := norm_add_le (h w - h z₀ - deriv h z₀ * (w - z₀))
        ((deriv h w - deriv h z₀) * (z - w))
      rw [norm_mul] at htri
      have hb1 : ‖h w - h z₀ - deriv h z₀ * (w - z₀)‖ ≤ c / 2 * ‖z - z₀‖ :=
        h1.trans (mul_le_mul_of_nonneg_left hw_norm.le (half_pos hc).le)
      have hb2 : ‖deriv h w - deriv h z₀‖ * ‖z - w‖ ≤ (c / 4) * (2 * ‖z - z₀‖) :=
        mul_le_mul h2 hzw_norm (norm_nonneg _) (by positivity)
      linarith
  · have hh_ball1 : DifferentiableOn ℂ h (Metric.ball 0 1) :=
      hh.mono (Metric.ball_subset_ball hR.le)
    have hev : beckerPommerenkeExtension h =ᶠ[𝓝 z₀] beckerPommerenkeExterior h :=
      beckerPommerenkeExtension_eventuallyEq_of_one_lt_norm h hgt
    have hda := differentiableAt_beckerPommerenkeExterior hh_ball1 hgt
    have hfd_eq : fderiv ℝ (beckerPommerenkeExterior h) z₀ = beckerExtFDeriv h z₀ := by
      ext v
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
        planarWirtingerDeriv_beckerPommerenkeExterior hh_ball1 hgt,
        planarWirtingerDerivBar_beckerPommerenkeExterior hh_ball1 hgt]
      simp [beckerExtFDeriv, not_le.mpr hgt, wirtingerMap_apply]
    exact (hfd_eq ▸ hda.hasFDerivAt).congr_of_eventuallyEq hev

private lemma continuous_beckerExtFDeriv {h : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) :
    Continuous (beckerExtFDeriv h) := by
  have hball_open : IsOpen (Metric.ball (0 : ℂ) R) := isOpen_ball
  let a : ℂ → ℂ := fun z ↦ deriv h (unitRetract z)
  let b : ℂ → ℂ := fun z ↦
    if ‖z‖ ≤ 1 then 0
    else -((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹) * deriv (deriv h) (conj z)⁻¹
  have hretract_mem : ∀ z : ℂ, unitRetract z ∈ Metric.ball (0 : ℂ) R := fun z ↦
    mem_ball_zero_iff.mpr ((norm_unitRetract_le_one z).trans_lt hR)
  have ha_cont : Continuous a :=
    (hh.deriv hball_open).continuousOn.comp_continuous continuous_unitRetract hretract_mem
  have hfeq : beckerExtFDeriv h = fun z ↦ wirtingerMap (a z) (b z) := by
    ext z v
    by_cases hz : ‖z‖ ≤ 1
    · simp [beckerExtFDeriv, a, b, unitRetract, hz]
    · simp [beckerExtFDeriv, a, b, unitRetract, hz]
  rw [hfeq]
  refine continuous_wirtingerMap.comp (ha_cont.prodMk ?_)
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · have hev : b =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)] with w hw
      simp [b, (mem_ball_zero_iff.mp hw).le]
    exact continuousAt_const.congr hev.symm
  · have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
    let b' : ℂ → ℂ := fun w ↦ -((w - unitRetract w) * ((conj w) ^ 2)⁻¹) *
      deriv (deriv h) (unitRetract w)
    have hb'_cont : ContinuousAt b' z := by
      have hconj_ne : conj z ^ 2 ≠ 0 := pow_ne_zero 2 (by rwa [ne_eq, map_eq_zero])
      have hd2_cont : ContinuousAt (fun w ↦ deriv (deriv h) (unitRetract w)) z :=
        (((hh.deriv hball_open).deriv hball_open).continuousOn.comp_continuous
          continuous_unitRetract hretract_mem).continuousAt
      exact (((((continuous_id.sub continuous_unitRetract).continuousAt).mul
        ((continuous_conj.pow 2).continuousAt.inv₀ hconj_ne)).neg).mul hd2_cont)
    have hev : b =ᶠ[𝓝 z] b' := by
      filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds hz_ne] with w _
      by_cases hle : ‖w‖ ≤ 1
      · simp [b, b', unitRetract, hle]
      · simp [b, b', unitRetract, hle]
    exact hb'_cont.congr hev.symm
  · have hopen := (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
    have hev : b =ᶠ[𝓝 z] fun w ↦
        -((w - (conj w)⁻¹) * ((conj w) ^ 2)⁻¹) * deriv (deriv h) (conj w)⁻¹ := by
      filter_upwards [hopen] with w hw
      simp [b, not_le.mpr hw]
    have hconj_ne : conj z ^ 2 ≠ 0 := pow_ne_zero 2 (by
      rw [ne_eq, map_eq_zero]; exact norm_pos_iff.mp (zero_lt_one.trans hgt))
    have hinv_norm : ‖(conj z)⁻¹‖ < 1 := by
      rw [norm_inv, norm_conj]; exact inv_lt_one_of_one_lt₀ hgt
    have hinv_mem : (conj z)⁻¹ ∈ Metric.ball (0 : ℂ) R :=
      mem_ball_zero_iff.mpr (hinv_norm.trans hR)
    have hinv_cont : ContinuousAt (fun w : ℂ ↦ (conj w)⁻¹) z :=
      continuous_conj.continuousAt.inv₀ (by
        rw [ne_eq, map_eq_zero]; exact norm_pos_iff.mp (zero_lt_one.trans hgt))
    have hd2_at : ContinuousAt (fun w : ℂ ↦ deriv (deriv h) (conj w)⁻¹) z :=
      (((hh.deriv hball_open).deriv hball_open).continuousOn.continuousAt
        (hball_open.mem_nhds hinv_mem)).comp (f := fun w : ℂ ↦ (conj w)⁻¹) hinv_cont
    exact ((((continuousAt_id.sub hinv_cont).mul
      ((continuous_conj.pow 2).continuousAt.inv₀ hconj_ne)).neg).mul hd2_at).congr hev.symm

private lemma coercive_beckerPommerenkeExtension {h : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (hh0 : h 0 = 0) (hdh0 : deriv h 0 = 1) :
    Tendsto (beckerPommerenkeExtension h) (cobounded ℂ) (cobounded ℂ) := by
  have hball_open : IsOpen (Metric.ball (0 : ℂ) R) := isOpen_ball
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [zero_lt_one.trans hR]
  have hconj_cob : Tendsto (conj : ℂ → ℂ) (cobounded ℂ) (cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp (by
      simpa using (tendsto_norm_cobounded_atTop : Tendsto norm (cobounded ℂ) atTop))
  have hinv_lim : Tendsto (fun z : ℂ ↦ (conj z)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp hconj_cob
  have hh_cont : ContinuousAt h 0 := (hh.differentiableAt (hball_open.mem_nhds h0_mem)).continuousAt
  have hdh_cont : ContinuousAt (deriv h) 0 :=
    ((hh.deriv hball_open).differentiableAt (hball_open.mem_nhds h0_mem)).continuousAt
  have hderiv_lb : ∀ᶠ z in cobounded ℂ, (1 / 2 : ℝ) ≤ ‖deriv h (conj z)⁻¹‖ := by
    filter_upwards [(hdh_cont.tendsto.comp hinv_lim).eventually
      (Metric.ball_mem_nhds (deriv h 0) (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
    rw [Function.comp_apply, hdh0, dist_eq_norm] at hz
    have htri := norm_sub_norm_le (1 : ℂ) (deriv h (conj z)⁻¹)
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hrest_ub : ∀ᶠ z in cobounded ℂ,
      ‖h (conj z)⁻¹ - deriv h (conj z)⁻¹ * (conj z)⁻¹‖ ≤ 1 := by
    have hlim : Tendsto (fun z : ℂ ↦ h (conj z)⁻¹ - deriv h (conj z)⁻¹ * (conj z)⁻¹)
        (cobounded ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℂ ↦ h (conj z)⁻¹) (cobounded ℂ) (𝓝 0) :=
        hh0 ▸ hh_cont.tendsto.comp hinv_lim
      have h2 : Tendsto (fun z : ℂ ↦ deriv h (conj z)⁻¹ * (conj z)⁻¹) (cobounded ℂ) (𝓝 (1 * 0)) :=
        (hdh0 ▸ hdh_cont.tendsto.comp hinv_lim).mul hinv_lim
      simpa using h1.sub h2
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz
    rw [dist_eq_norm, sub_zero] at hz
    exact hz.le
  have hgt_one : ∀ᶠ z in cobounded ℂ, 1 < ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' (cobounded ℂ) ?_
    ((tendsto_norm_cobounded_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards [hgt_one, hderiv_lb, hrest_ub] with z hgt hd_lb hr_ub
  rw [beckerPommerenkeExtension_of_one_lt_norm h hgt, beckerPommerenkeExterior_apply,
    show h (conj z)⁻¹ + deriv h (conj z)⁻¹ * (z - (conj z)⁻¹) =
      deriv h (conj z)⁻¹ * z + (h (conj z)⁻¹ - deriv h (conj z)⁻¹ * (conj z)⁻¹) by ring]
  have htri := norm_sub_le (deriv h (conj z)⁻¹ * z +
      (h (conj z)⁻¹ - deriv h (conj z)⁻¹ * (conj z)⁻¹))
    (h (conj z)⁻¹ - deriv h (conj z)⁻¹ * (conj z)⁻¹)
  rw [add_sub_cancel_right, norm_mul] at htri
  have hmul : (1 / 2 : ℝ) * ‖z‖ ≤ ‖deriv h (conj z)⁻¹‖ * ‖z‖ :=
    mul_le_mul_of_nonneg_right hd_lb (norm_nonneg z)
  linarith

private lemma injOn_ball_of_becker_dilated {h : ℂ → ℂ} {R k : ℝ} (hR : 1 < R) (hk : k < 1)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (hh0 : h 0 = 0) (hdh0 : deriv h 0 = 1)
    (hh' : ∀ w ∈ Metric.ball (0 : ℂ) R, deriv h w ≠ 0)
    (hbecker : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv h) w / deriv h w‖ ≤ k) :
    Set.InjOn h (Metric.ball 0 1) := by
  let G := beckerPommerenkeExtension h
  have hG_fderiv : ∀ z : ℂ, HasFDerivAt G (beckerExtFDeriv h z) z :=
    hasFDerivAt_beckerPommerenkeExtension_of_differentiableOn hR hh
  have hG'_cont : Continuous (beckerExtFDeriv h) := continuous_beckerExtFDeriv hR hh
  have hG_strict : ∀ z : ℂ, HasStrictFDerivAt G (beckerExtFDeriv h z) z := fun z ↦
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall hG_fderiv)
      hG'_cont.continuousAt
  have hG_local : IsLocalHomeomorph G := by
    refine IsLocalHomeomorph.mk G fun z ↦ ?_
    have hexiv : ∃ e : ℂ ≃L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ) = beckerExtFDeriv h z := by
      by_cases hz : ‖z‖ ≤ 1
      · have hz_mem : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hz.trans_lt hR)
        refine ⟨wirtingerEquiv (deriv h z) 0 (by simp [hh' z hz_mem]), ?_⟩
        simp [beckerExtFDeriv, hz]
      · have hgt : 1 < ‖z‖ := not_le.mp hz
        have hw : (conj z)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_inv, norm_conj]; exact inv_lt_one_of_one_lt₀ hgt
        have hwR : (conj z)⁻¹ ∈ Metric.ball (0 : ℂ) R :=
          mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hw).trans hR)
        have hda : deriv h (conj z)⁻¹ ≠ 0 := hh' _ hwR
        have hh_ball1 : DifferentiableOn ℂ h (Metric.ball 0 1) :=
          hh.mono (Metric.ball_subset_ball hR.le)
        have hlt : ‖-((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹) * deriv (deriv h) (conj z)⁻¹‖ <
            ‖deriv h (conj z)⁻¹‖ := by
          rw [← planarWirtingerDerivBar_beckerPommerenkeExterior hh_ball1 hgt,
            norm_planarWirtingerDerivBar_beckerPommerenkeExterior hh_ball1 hgt]
          have hbk := hbecker _ hw
          rw [norm_div, div_eq_mul_inv, ← mul_assoc,
            mul_inv_le_iff₀ (norm_pos_iff.mpr hda)] at hbk
          exact hbk.trans_lt ((mul_lt_mul_of_pos_right hk (norm_pos_iff.mpr hda)).trans_eq
            (one_mul _))
        refine ⟨wirtingerEquiv (deriv h (conj z)⁻¹)
          (-((z - (conj z)⁻¹) * ((conj z) ^ 2)⁻¹) * deriv (deriv h) (conj z)⁻¹) hlt, ?_⟩
        simp [beckerExtFDeriv, hz]
    obtain ⟨e, he⟩ := hexiv
    have hs : HasStrictFDerivAt G (e : ℂ →L[ℝ] ℂ) z := he ▸ hG_strict z
    exact ⟨hs.toOpenPartialHomeomorph G, hs.mem_toOpenPartialHomeomorph_source,
      fun _ _ ↦ (congr_fun hs.toOpenPartialHomeomorph_coe _).symm⟩
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr fun z ↦ (hG_fderiv z).continuousAt
  have hG_proper : IsProperMap G := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hG_cont, ?_⟩
    simpa [Metric.cobounded_eq_cocompact] using coercive_beckerPommerenkeExtension hR hh hh0 hdh0
  have hG_cov : IsCoveringMap G := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    refine hG_proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ ↦ ?_) ?_
    · refine (hG_proper.isCompact_preimage isCompact_singleton).finite ?_
      refine hG_local.isLocalHomeomorphOn.isDiscrete_of_image ?_
      exact Set.Subsingleton.isDiscrete
        ((Set.subsingleton_singleton (a := y)).anti (image_preimage_subset G {y}))
    · simpa [preimage_univ, ← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] using hG_local
  intro z₁ hz₁ z₂ hz₂ heq
  exact hG_cov.injective (by
    simpa [G, beckerPommerenkeExtension_of_norm_le_one h (mem_ball_zero_iff.mp hz₁).le,
      beckerPommerenkeExtension_of_norm_le_one h (mem_ball_zero_iff.mp hz₂).le] using heq)

/-- **Becker's weighted pre-Schwarzian univalence criterion:** any `f` in
`PaperLib.Complex.IsLocallyUnivalent` satisfying `(1 - ‖z‖^2) * ‖z * preSchwarzian f z‖ ≤ 1`
for all `z ∈ Metric.ball (0 : ℂ) 1` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_ball_of_norm_mul_preSchwarzian_le_one {f : ℂ → ℂ}
    (hf : IsLocallyUnivalent f)
    (hbd : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖z * preSchwarzian f z‖ ≤ 1) :
    Set.InjOn f (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hfz
  let m : ℝ := max ‖z₁‖ ‖z₂‖
  have hm_lt : m < 1 := max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
  let r : ℝ := (m + 1) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ m := le_trans (norm_nonneg z₁) (le_max_left _ _)
    dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hR : 1 < r⁻¹ := one_lt_inv₀ hr_pos |>.mpr hr_lt
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  have hdf0 : deriv f 0 ≠ 0 := hf.deriv_ne_zero (mem_ball_self one_pos)
  let h : ℂ → ℂ := fun w ↦ (f ((r : ℂ) * w) - f 0) / ((r : ℂ) * deriv f 0)
  have hrw_mem : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) r⁻¹ →
      (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := fun {w} hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hr_pos
    rwa [mul_inv_cancel₀ hr_pos.ne'] at this
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 r⁻¹) := by
    have hcomp : DifferentiableOn ℂ (fun w : ℂ ↦ f ((r : ℂ) * w)) (Metric.ball 0 r⁻¹) :=
      hf.differentiableOn.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id)
        fun _ hw ↦ hrw_mem hw
    exact (hcomp.sub (differentiableOn_const _)).div_const _
  have hdh_eq : ∀ w ∈ Metric.ball (0 : ℂ) r⁻¹,
      deriv h w = deriv f ((r : ℂ) * w) / deriv f 0 := fun w hw ↦ by
    have hf_at := (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hrw_mem hw))).hasDerivAt
    have hmul : HasDerivAt (fun u : ℂ ↦ (r : ℂ) * u) (r : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (r : ℂ)
    have hd1 := ((hf_at.comp w hmul).sub_const (f 0)).div_const ((r : ℂ) * deriv f 0)
    have hd1' := hd1.deriv
    change deriv h w = _ at hd1'
    rw [hd1']
    field_simp [hrc, hdf0]
  have hddh_eq : ∀ w ∈ Metric.ball (0 : ℂ) r⁻¹,
      deriv (deriv h) w = (r : ℂ) * deriv (deriv f) ((r : ℂ) * w) / deriv f 0 := fun w hw ↦ by
    have hev : deriv h =ᶠ[𝓝 w] fun u ↦ deriv f ((r : ℂ) * u) / deriv f 0 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hdh_eq
    have hdf_at := ((hf.differentiableOn.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (hrw_mem hw))).hasDerivAt
    have hmul : HasDerivAt (fun u : ℂ ↦ (r : ℂ) * u) (r : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (r : ℂ)
    have hd2 := ((hdf_at.comp w hmul).div_const (deriv f 0)).deriv
    change deriv (fun u : ℂ ↦ deriv f ((r : ℂ) * u) / deriv f 0) w = _ at hd2
    rw [hev.deriv_eq, hd2]
    ring
  have hh0 : h 0 = 0 := by simp [h]
  have hdh0 : deriv h 0 = 1 := by
    rw [hdh_eq 0 (mem_ball_self (inv_pos.mpr hr_pos)), mul_zero, div_self hdf0]
  have hh' : ∀ w ∈ Metric.ball (0 : ℂ) r⁻¹, deriv h w ≠ 0 := fun w hw ↦ by
    rw [hdh_eq w hw]
    exact div_ne_zero (hf.deriv_ne_zero (hrw_mem hw)) hdf0
  have hpre_cont : ContinuousOn (fun w : ℂ ↦ ‖preSchwarzian h w‖) (Metric.closedBall 0 1) := by
    refine continuous_norm.comp_continuousOn fun w hw ↦ ?_
    have hwR : w ∈ Metric.ball (0 : ℂ) r⁻¹ := closedBall_subset_ball hR hw
    have hdiff_pre : DifferentiableOn ℂ (preSchwarzian h) (Metric.ball 0 r⁻¹) := by
      rw [preSchwarzian_def]
      exact ((hh_diff.deriv isOpen_ball).deriv isOpen_ball).div (hh_diff.deriv isOpen_ball) hh'
    exact (hdiff_pre.continuousOn w hwR).mono (closedBall_subset_ball hR)
  obtain ⟨wmax, _, hwmax⟩ := isCompact_closedBall (0 : ℂ) 1 |>.exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hpre_cont
  let M : ℝ := ‖preSchwarzian h wmax‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hM_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖preSchwarzian h w‖ ≤ M := fun w hw ↦
    hwmax (ball_subset_closedBall hw)
  let δ : ℝ := min (1 / 2) (1 / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  let k : ℝ := max (1 / 2) ((1 - δ ^ 2) / (1 - r ^ 2 * δ ^ 2))
  have hk_lt : k < 1 := by
    refine max_lt (by norm_num) ?_
    have hrδ : r ^ 2 * δ ^ 2 < δ ^ 2 :=
      mul_lt_of_lt_one_left (sq_pos_of_pos hδ_pos) (by nlinarith)
    have hden : 0 < 1 - r ^ 2 * δ ^ 2 := by nlinarith
    rw [div_lt_one hden]
    linarith
  have hbecker : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv h) w / deriv h w‖ ≤ k := fun w hw ↦ by
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have _h1w : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw_lt
    by_cases hwδ : ‖w‖ ≤ δ
    · have h1 : (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv h) w / deriv h w‖ ≤
          ‖w‖ * ‖preSchwarzian h w‖ := by
        rw [mul_div_assoc, norm_mul, ← preSchwarzian_apply]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith [sq_nonneg ‖w‖])
      have h2 : ‖w‖ * ‖preSchwarzian h w‖ ≤ δ * M :=
        mul_le_mul hwδ (hM_bd w hw) (norm_nonneg _) hδ_pos.le
      have h3 : δ * M ≤ 1 / 2 := by
        have hδM : δ ≤ 1 / (2 * (M + 1)) := min_le_right _ _
        calc δ * M ≤ (1 / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hδM hM_nn
          _ ≤ (1 / (2 * (M + 1))) * (M + 1) := by gcongr; linarith
          _ = 1 / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
      exact (h1.trans (h2.trans h3)).trans (le_max_left _ _)
    · have hδw : δ < ‖w‖ := not_le.mp hwδ
      have hwR : w ∈ Metric.ball (0 : ℂ) r⁻¹ := mem_ball_zero_iff.mpr (hw_lt.trans hR)
      have hrw_mem' : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := hrw_mem hwR
      have hpre_rw : w * deriv (deriv h) w / deriv h w =
          ((r : ℂ) * w) * preSchwarzian f ((r : ℂ) * w) := by
        rw [hdh_eq w hwR, hddh_eq w hwR, preSchwarzian_apply]
        have hda : deriv f ((r : ℂ) * w) ≠ 0 := hf.deriv_ne_zero hrw_mem'
        field_simp [hdf0, hda]
      have hbd_rw := hbd _ hrw_mem'
      have hrw_norm : ‖(r : ℂ) * w‖ ^ 2 = r ^ 2 * ‖w‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow]
      have hden_rw : 0 < 1 - r ^ 2 * ‖w‖ ^ 2 := by
        rw [← hrw_norm]
        exact TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hrw_mem')
      have hratio : (1 - ‖w‖ ^ 2) / (1 - r ^ 2 * ‖w‖ ^ 2) ≤
          (1 - δ ^ 2) / (1 - r ^ 2 * δ ^ 2) := by
        have hden_δ : 0 < 1 - r ^ 2 * δ ^ 2 := by nlinarith
        rw [div_le_div_iff₀ hden_rw hden_δ]
        have hsq : δ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hδw.le 2
        have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
        nlinarith
      calc (1 - ‖w‖ ^ 2) * ‖w * deriv (deriv h) w / deriv h w‖
          = ((1 - ‖w‖ ^ 2) / (1 - r ^ 2 * ‖w‖ ^ 2)) *
              ((1 - ‖(r : ℂ) * w‖ ^ 2) * ‖((r : ℂ) * w) * preSchwarzian f ((r : ℂ) * w)‖) := by
            rw [hpre_rw, hrw_norm]
            have hmul_cancel :
                ((1 - ‖w‖ ^ 2) / (1 - r ^ 2 * ‖w‖ ^ 2)) *
                  ((1 - r ^ 2 * ‖w‖ ^ 2) * ‖(r : ℂ) * w * preSchwarzian f ((r : ℂ) * w)‖) =
                (1 - ‖w‖ ^ 2) * ‖(r : ℂ) * w * preSchwarzian f ((r : ℂ) * w)‖ := by
              rw [← mul_assoc, div_mul_cancel₀ _ hden_rw.ne']
            exact hmul_cancel.symm
        _ ≤ ((1 - δ ^ 2) / (1 - r ^ 2 * δ ^ 2)) * 1 :=
            mul_le_mul hratio hbd_rw
              (mul_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
                (mem_ball_zero_iff.mp hrw_mem')).le (norm_nonneg _))
              (div_nonneg (by nlinarith) (by nlinarith))
        _ ≤ k := by rw [mul_one]; exact le_max_right _ _
  have hinj_h := injOn_ball_of_becker_dilated hR hk_lt hh_diff hh0 hdh0 hh' hbecker
  let w₁ : ℂ := z₁ / (r : ℂ)
  let w₂ : ℂ := z₂ / (r : ℂ)
  have hw₁_ball : w₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      div_lt_one hr_pos]
    have : ‖z₁‖ ≤ m := le_max_left _ _
    dsimp [r]; linarith
  have hw₂_ball : w₂ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      div_lt_one hr_pos]
    have : ‖z₂‖ ≤ m := le_max_right _ _
    dsimp [r]; linarith
  have heq_h : h w₁ = h w₂ := by
    have h1 : (r : ℂ) * w₁ = z₁ := mul_div_cancel₀ z₁ hrc
    have h2 : (r : ℂ) * w₂ = z₂ := mul_div_cancel₀ z₂ hrc
    simp [h, h1, h2, hfz]
  have hw_eq := hinj_h hw₁_ball hw₂_ball heq_h
  have h1 : (r : ℂ) * w₁ = z₁ := mul_div_cancel₀ z₁ hrc
  have h2 : (r : ℂ) * w₂ = z₂ := mul_div_cancel₀ z₂ hrc
  rw [← h1, ← h2, hw_eq]

/-- **Becker's univalence criterion (`ℝ≥0∞` form):** if `f ∈ PaperLib.Complex.IsLocallyUnivalent`
and `preSchwarzianNormENNReal f ≤ 1`, then `f` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_ball_of_preSchwarzianNormENNReal_le_one {f : ℂ → ℂ} (hf : IsLocallyUnivalent f)
    (hnorm : preSchwarzianNormENNReal f ≤ 1) : Set.InjOn f (Metric.ball 0 1) := by
  refine injOn_ball_of_norm_mul_preSchwarzian_le_one hf fun z hz ↦ ?_
  have hle : (1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖ ≤ 1 := by
    have hpt : ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖preSchwarzian f z‖) ≤
        preSchwarzianNormENNReal f := by
      rw [preSchwarzianNormENNReal_def]
      exact le_iSup (fun w : Metric.ball (0 : ℂ) 1 ↦
        ENNReal.ofReal ((1 - ‖(w : ℂ)‖ ^ 2) * ‖preSchwarzian f w‖)) ⟨z, hz⟩
    have h1 := hpt.trans hnorm
    rw [← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
  have hnorm_z : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  rw [norm_mul, ← mul_assoc, mul_comm (1 - ‖z‖ ^ 2) ‖z‖, mul_assoc]
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 :=
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)).le
  exact (mul_le_of_le_one_left (mul_nonneg h1z (norm_nonneg _)) hnorm_z).trans hle

/-- **Becker's univalence criterion for normalized maps (`ℝ≥0∞` form):** if
`hf : IsNormalizedAnalytic f`, `hf_loc : IsLocallyUnivalent f`, and
`preSchwarzianNormENNReal f ≤ 1`, then `f ∈ Complex.IsSchlicht`. -/
theorem IsNormalizedAnalytic.isSchlicht_of_preSchwarzianNormENNReal_le_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hf_loc : IsLocallyUnivalent f)
    (hnorm : preSchwarzianNormENNReal f ≤ 1) : IsSchlicht f :=
  isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr
    ⟨hf, injOn_ball_of_preSchwarzianNormENNReal_le_one hf_loc hnorm⟩

/-- **Becker's univalence criterion for normalized maps (`ℝ` form):** if
`hf : IsNormalizedAnalytic f`, `hf_loc : IsLocallyUnivalent f`,
`hf_fin : HasFinitePreSchwarzianNorm f` (ensuring `preSchwarzianNorm` is non-truncated), and
`preSchwarzianNorm f ≤ 1`, then `f ∈ Complex.IsSchlicht`. -/
theorem IsNormalizedAnalytic.isSchlicht_of_preSchwarzianNorm_le_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hf_loc : IsLocallyUnivalent f)
    (hf_fin : HasFinitePreSchwarzianNorm f) (hnorm : preSchwarzianNorm f ≤ 1) :
    IsSchlicht f := by
  have henorm : preSchwarzianNormENNReal f ≤ 1 := by
    rw [preSchwarzianNormENNReal_def]
    refine iSup_le fun z ↦ ?_
    rw [← ENNReal.ofReal_one]
    rw [preSchwarzianNorm_def] at hnorm
    exact ENNReal.ofReal_le_ofReal
      ((le_csSup ((hasFinitePreSchwarzianNorm_def f).mp hf_fin) ⟨z.1, z.2, rfl⟩).trans hnorm)
  exact IsNormalizedAnalytic.isSchlicht_of_preSchwarzianNormENNReal_le_one hf hf_loc henorm

end BeckerDisc

/-! ### Non-vacuity and sharpness witnesses for Becker's criterion -/

section BeckerWitnesses

/-- Sharpness witness for Becker's bound: `f(z) = Complex.exp (4 * z)` is locally univalent on
`Metric.ball (0 : ℂ) 1` with finite pre-Schwarzian norm `preSchwarzianNorm f = 4 > 1`, and fails
to be injective on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_hasFinitePreSchwarzianNorm_not_injOn :
    ∃ f : ℂ → ℂ, IsLocallyUnivalent f ∧ HasFinitePreSchwarzianNorm f ∧
      preSchwarzianNorm f = 4 ∧ ¬ Set.InjOn f (Metric.ball 0 1) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (4 * z)
  have hf_diff : Differentiable ℂ f := ((differentiable_const (4 : ℂ)).mul differentiable_id).cexp
  have hdf : ∀ z : ℂ, deriv f z = 4 * f z := fun z ↦ by simp [f, mul_comm]
  have hf_loc : IsLocallyUnivalent f := isLocallyUnivalent_iff.mpr
    ⟨hf_diff.differentiableOn, fun z _ ↦ by
      rw [hdf z]; exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)⟩
  have hpre : ∀ z : ℂ, preSchwarzian f z = 4 := fun z ↦ by
    rw [preSchwarzian_apply, show deriv f = fun w ↦ 4 * f w from funext hdf,
      deriv_const_mul _ (hf_diff z), hdf z]
    have hf_ne : f z ≠ 0 := Complex.exp_ne_zero _
    field_simp [hf_ne]
  have hbdd : IsPreSchwarzianBoundedBy f 4 := isPreSchwarzianBoundedBy_iff.mpr fun z _hz ↦ by
    rw [hpre z, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have h1z : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
    linarith
  have hfin : HasFinitePreSchwarzianNorm f := hbdd.hasFinitePreSchwarzianNorm
  have hnorm_le : preSchwarzianNorm f ≤ 4 := hbdd.preSchwarzianNorm_le
  have hnorm_ge : 4 ≤ preSchwarzianNorm f := by
    have h0 : (1 - ‖(0 : ℂ)‖ ^ 2) * ‖preSchwarzian f 0‖ ≤ preSchwarzianNorm f := by
      rw [preSchwarzianNorm_def]
      exact le_csSup ((hasFinitePreSchwarzianNorm_def f).mp hfin) ⟨0, mem_ball_self one_pos, rfl⟩
    rw [hpre 0, show ‖(4 : ℂ)‖ = 4 by norm_num, norm_zero, zero_pow two_ne_zero, sub_zero,
      one_mul] at h0
    exact h0
  let z₁ : ℂ := ((Real.pi / 4 : ℝ) : ℂ) * I
  let z₂ : ℂ := ((-(Real.pi / 4) : ℝ) : ℂ) * I
  have hz₁_mem : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith [Real.pi_lt_four]
  have hz₂_mem : z₂ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonpos (by linarith [Real.pi_pos])]
    linarith [Real.pi_lt_four]
  have hnot_inj : ¬ Set.InjOn f (Metric.ball 0 1) := fun hinj ↦ by
    have heq : f z₁ = f z₂ := by
      dsimp [f, z₁, z₂]
      rw [show (4 : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I by
          push_cast; ring,
        show (4 : ℂ) * (((-(Real.pi / 4) : ℝ) : ℂ) * I) = -((Real.pi : ℂ) * I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hz12 := hinj hz₁_mem hz₂_mem heq
    have him := congrArg im hz12
    simp only [z₁, z₂, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
      add_zero] at him
    linarith [Real.pi_pos]
  exact ⟨f, hf_loc, hfin, le_antisymm hnorm_le hnorm_ge, hnot_inj⟩

/-- Totalized-value sharpness witness: `f(z) = Complex.exp (10 * z / (1 - z))` is locally
univalent on `Metric.ball (0 : ℂ) 1` with `preSchwarzianNormENNReal f = ⊤`, so its real-valued
totalization `preSchwarzianNorm f = 0 ≤ 1`, yet `f` fails injectivity on `Metric.ball 0 1`
(demonstrating that the `HasFinitePreSchwarzianNorm f` guard in
`PaperLib.Complex.IsNormalizedAnalytic.isSchlicht_of_preSchwarzianNorm_le_one` is essential). -/
theorem exists_isLocallyUnivalent_preSchwarzianNormENNReal_top_not_injOn :
    ∃ f : ℂ → ℂ, IsLocallyUnivalent f ∧ preSchwarzianNormENNReal f = ⊤ ∧
      preSchwarzianNorm f = 0 ∧ ¬ Set.InjOn f (Metric.ball 0 1) := by
  let g : ℂ → ℂ := fun z ↦ 10 * z / (1 - z)
  let f : ℂ → ℂ := fun z ↦ Complex.exp (g z)
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 :=
    fun z hz ↦ (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hg_at : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (10 / (1 - z) ^ 2) z := fun z hz ↦ by
    have hd1 : HasDerivAt (fun u : ℂ ↦ 10 * u) 10 z := by
      simpa using (hasDerivAt_id z).const_mul (10 : ℂ)
    have hd2 : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub 1
    exact (hd1.fun_div hd2 (h1z_ne z hz)).congr_deriv (by
      have hne := h1z_ne z hz; field_simp [hne]; ring)
  have hf_at : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f (10 / (1 - z) ^ 2 * f z) z := fun z hz ↦ by
    simpa [f, mul_comm] using (hg_at z hz).cexp
  have hf_loc : IsLocallyUnivalent f := isLocallyUnivalent_iff.mpr
    ⟨fun z hz ↦ (hf_at z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ by
      rw [(hf_at z hz).deriv]
      exact mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 (h1z_ne z hz)))
        (Complex.exp_ne_zero _)⟩
  have hpre_r : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (1 - r ^ 2) * ‖preSchwarzian f (r : ℂ)‖ = (2 * (1 - r) + 10) * (1 + r) / (1 - r) := by
    intro r hr0 hr1
    have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have h1r_ne : (1 : ℂ) - (r : ℂ) ≠ 0 := h1z_ne _ hz
    have hev : deriv f =ᶠ[𝓝 (r : ℂ)] fun u ↦ 10 / (1 - u) ^ 2 * f u := by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu using (hf_at u hu).deriv
    have h1 : HasDerivAt (fun u : ℂ ↦ 10 / (1 - u) ^ 2)
        (20 / (1 - (r : ℂ)) ^ 3) (r : ℂ) := by
      have dsub : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ 2) (2 * (1 - (r : ℂ)) ^ 1 * (-1)) (r : ℂ) :=
        ((hasDerivAt_id (r : ℂ)).const_sub 1).pow 2
      exact ((hasDerivAt_const (r : ℂ) (10 : ℂ)).div dsub (pow_ne_zero 2 h1r_ne)).congr_deriv
        (by field_simp [h1r_ne]; ring)
    have hd2 := (h1.fun_mul (hf_at _ hz)).deriv
    change deriv (fun u : ℂ ↦ 10 / (1 - u) ^ 2 * f u) (r : ℂ) = _ at hd2
    have hpre_eq : preSchwarzian f (r : ℂ) =
        (((2 * (1 - r) + 10) / (1 - r) ^ 2 : ℝ) : ℂ) := by
      rw [preSchwarzian_apply, hev.deriv_eq, hev.self_of_nhds, hd2]
      push_cast
      have hf_ne : f (r : ℂ) ≠ 0 := Complex.exp_ne_zero _
      field_simp [h1r_ne, hf_ne]
      ring
    rw [hpre_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1r' : 1 - r ≠ 0 := h1mr.ne'
    field_simp [h1r']
    ring
  have htop : preSchwarzianNormENNReal f = ⊤ := by
    rw [preSchwarzianNormENNReal_def]
    refine eq_top_iff.mpr (le_iSup_iff.mpr fun b hb ↦ by
      by_contra! hlt
      have hb_top : b ≠ ⊤ := ne_top_of_lt hlt
      let B : ℝ := b.toReal + 1
      let r : ℝ := max (1 / 2) (1 - 10 / (B + 11))
      have hr0 : 0 ≤ r := le_trans (by norm_num) (le_max_left _ _)
      have hr1 : r < 1 := by
        have _hB : 0 < B + 11 := by positivity
        exact max_lt (by norm_num) (by linarith [show 0 < 10 / (B + 11) by positivity])
      have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr1
      have h1mr : 0 < 1 - r := sub_pos.mpr hr1
      have h1mr_le : 1 - r ≤ 10 / (B + 11) := by
        have : 1 - 10 / (B + 11) ≤ r := le_max_right _ _
        linarith
      have hbig : B < (1 - r ^ 2) * ‖preSchwarzian f (r : ℂ)‖ := by
        rw [hpre_r r hr0 hr1]
        have hnum : (2 * (1 - r) + 10) * (1 + r) ≥ 10 := by nlinarith
        have hdiv : 10 / (1 - r) ≥ B + 11 := by
          rw [ge_iff_le, le_div_iff₀ h1mr]
          have hBpos : 0 < B + 11 := by positivity
          have := mul_le_mul_of_nonneg_left h1mr_le hBpos.le
          rwa [mul_div_cancel₀ _ hBpos.ne'] at this
        have : 10 / (1 - r) ≤ (2 * (1 - r) + 10) * (1 + r) / (1 - r) :=
          div_le_div_of_nonneg_right hnum h1mr.le
        linarith
      have hbd := hb ⟨(r : ℂ), hz⟩
      rw [Complex.norm_real, Real.norm_of_nonneg hr0] at hbd
      have hreal := (ENNReal.ofReal_le_iff_le_toReal hb_top).mp hbd
      linarith)
  have hnot_bdd : ¬ HasFinitePreSchwarzianNorm f := by
    rw [hasFinitePreSchwarzianNorm_iff_preSchwarzianNormENNReal_lt_top, htop]
    exact lt_irrefl ⊤
  have hnorm_zero : preSchwarzianNorm f = 0 := by
    rw [preSchwarzianNorm_def]
    exact Real.sSup_of_not_bddAbove (mt (hasFinitePreSchwarzianNorm_def f).mpr hnot_bdd)
  let w : ℂ := ((2 * Real.pi : ℝ) : ℂ) * I
  let z₀ : ℂ := w / (10 + w)
  have h10w : 10 + w ≠ 0 := fun h0 ↦ by
    have hre := congrArg re h0
    simp [w] at hre
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr h10w)]
    have hsq : ‖w‖ ^ 2 < ‖10 + w‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      simp [w, normSq_apply]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    have := div_eq_zero_iff.mp h0
    rcases this with hw | h10
    · have him := congrArg im hw
      simp [w] at him
    · exact h10w h10
  have hg_val : g z₀ = w := by
    dsimp [g, z₀]
    have h1 : 1 - w / (10 + w) = 10 / (10 + w) := by field_simp [h10w]; ring
    rw [h1]; field_simp [h10w]
  have hnot_inj : ¬ Set.InjOn f (Metric.ball 0 1) := fun hinj ↦ by
    have heq : f z₀ = f 0 := by
      dsimp [f]
      rw [hg_val, show w = 2 * (Real.pi : ℂ) * I by simp [w],
        Complex.exp_two_pi_mul_I]
      simp [g]
    exact hz₀_ne (hinj hz₀_mem (mem_ball_self one_pos) heq)
  exact ⟨f, hf_loc, htop, hnorm_zero, hnot_inj⟩

end BeckerWitnesses

end PaperLib.Complex
