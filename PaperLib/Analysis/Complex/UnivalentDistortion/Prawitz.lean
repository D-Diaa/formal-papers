module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.Complex.UnivalentDistortion.HardySpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import PaperLib.Analysis.Complex.ThreeCircles
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Prawitz's Inequality, Hardy Spaces of Univalent Maps, and Koebe Sharpness

This module establishes Prawitz's 1927 inequality for analytic univalent functions on the unit disc
`Metric.ball (0 : ℂ) 1` vanishing at `0`: for all `0 < p` and `r ∈ Set.Ioo 0 1`,
$$\frac{1}{2\pi} \int_0^{2\pi} |f(r e^{i\theta})|^p \, d\theta
  \le p \int_0^r \frac{M_\infty(\rho, f)^p}{\rho} \, d\rho.$$
Combining Prawitz's inequality with Koebe's growth estimate yields Prawitz's theorem that every
analytic univalent function on `Metric.ball (0 : ℂ) 1` belongs to $H^p(\mathbb{D})$
(`Complex.InHardySpace p f`) for all $0 < p < 1 / 2$, with sharpness at $p = 1 / 2$ witnessed by
the Koebe function `Complex.koebeFun` (from `HardySpace`).

## Main declarations

* `Complex.prawitz_inequality`: Prawitz's integral-mean inequality for analytic univalent maps on
  `Metric.ball (0 : ℂ) 1` with `f 0 = 0`, valid for every `0 < p` and `r ∈ Set.Ioo 0 1`.
* `Complex.inHardySpace_of_isSchlicht`, `Complex.inHardySpace_of_differentiableOn_injOn`:
  Prawitz's theorem that every normalized schlicht or general analytic univalent map on
  `Metric.ball (0 : ℂ) 1` lies in `Complex.InHardySpace p` for all `0 < p < 1 / 2`.
* `Complex.inHardySpace_koebeFun`: positive membership of `Complex.koebeFun` in `InHardySpace p`
  for every `0 < p < 1 / 2` (complementing `Complex.not_inHardySpace_half_koebeFun` and
  `Complex.not_inHardySpace_koebeFun_of_ge_half` in `HardySpace`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Differentiability, polar-coordinate, and Hardy–Stein helper lemmas -/

private lemma sphere_subset_ball_of_lt {r R : ℝ} (h : r < R) :
    Metric.sphere (0 : ℂ) r ⊆ Metric.ball 0 R := fun _ hz ↦ by
  rw [mem_ball_zero_iff]; rw [mem_sphere_zero_iff_norm] at hz; exact hz.symm ▸ h

private lemma continuous_circleMap_prod :
    Continuous (fun q : ℝ × ℝ ↦ circleMap 0 q.1 q.2) :=
  ((Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_const : Continuous fun _ : ℝ × ℝ ↦ I)))).congr
    fun _ ↦ by simp [circleMap]

private lemma continuousOn_intervalIntegral_prod {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi)) :
    ContinuousOn (fun ρ : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, F ρ θ) (Set.Icc a b) := by
  intro ρ₀ hρ₀
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ B)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact ((hF.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨hρ, hθ⟩).mono
      (by rw [uIoc_of_le hpi]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [uIoc_of_le hpi] at hθ; exact hB (ρ, θ) ⟨hρ, Ioc_subset_Icc_self hθ⟩
  · refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [uIoc_of_le hpi] at hθ
    exact (hF.continuousWithinAt ⟨hρ₀, Ioc_subset_Icc_self hθ⟩).comp
      (continuousWithinAt_id.prodMk continuousWithinAt_const)
      fun ρ hρ ↦ ⟨hρ, Ioc_subset_Icc_self hθ⟩

private lemma hasDerivAt_integral_of_continuousOn {F F' : ℝ → ℝ → ℝ} {a b ρ₀ : ℝ}
    (hρ₀ : ρ₀ ∈ Set.Ioo a b)
    (hFc : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hF'c : ContinuousOn (Function.uncurry F') (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hdiff : ∀ ρ ∈ Set.Ioo a b, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      HasDerivAt (fun r : ℝ ↦ F r θ) (F' ρ θ) ρ) :
    HasDerivAt (fun ρ : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, F ρ θ)
      (∫ θ in (-Real.pi)..Real.pi, F' ρ₀ θ) ρ₀ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'c
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hmeas : ∀ G : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry G) (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi) →
      ∀ ρ ∈ Set.Ioo a b,
        AEStronglyMeasurable (G ρ) (volume.restrict (uIoc (-Real.pi) Real.pi)) :=
    fun G hGc ρ hρ ↦
      ((hGc.comp (continuousOn_const.prodMk continuousOn_id)
        fun θ hθ ↦ ⟨Ioo_subset_Icc_self hρ, hθ⟩).mono
        (by rw [uIoc_of_le hpi]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
  have hF_int : IntervalIntegrable (F ρ₀) volume (-Real.pi) Real.pi :=
    (hFc.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ by
      rw [uIcc_of_le hpi] at hθ; exact ⟨Ioo_subset_Icc_self hρ₀, hθ⟩).intervalIntegrable
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds hρ₀)
    (Eventually.mono (isOpen_Ioo.mem_nhds hρ₀) fun ρ hρ ↦ hmeas F hFc ρ hρ)
    hF_int (hmeas F' hF'c ρ₀ hρ₀)
    (Eventually.of_forall fun θ hθ ρ hρ ↦ by
      rw [uIoc_of_le hpi] at hθ
      exact hM (ρ, θ) ⟨Ioo_subset_Icc_self hρ, Ioc_subset_Icc_self hθ⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun θ hθ ρ hρ ↦ by
      rw [uIoc_of_le hpi] at hθ; exact hdiff ρ hρ θ (Ioc_subset_Icc_self hθ))).2

private lemma hasDerivAt_norm_rpow {w : ℝ → ℂ} {w' : ℂ} {t p : ℝ}
    (hw : HasDerivAt w w' t) (h0 : w t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ ‖w s‖ ^ p) (p * ‖w t‖ ^ p * (w' / w t).re) t := by
  have hn_pos : 0 < ‖w t‖ := norm_pos_iff.mpr h0
  have hsq : HasDerivAt (fun s : ℝ ↦ (‖w s‖ ^ 2) ^ (p / 2))
      ((2 * inner ℝ (w t) w') * (p / 2) * (‖w t‖ ^ 2) ^ (p / 2 - 1)) t :=
    hw.norm_sq.rpow_const (Or.inl (sq_pos_of_pos hn_pos).ne')
  have hev :
      (fun s : ℝ ↦ ‖w s‖ ^ p) =ᶠ[𝓝 t] fun s : ℝ ↦ (‖w s‖ ^ 2) ^ (p / 2) := by
    filter_upwards with s
    rw [← Real.rpow_natCast ‖w s‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  refine (hsq.congr_of_eventuallyEq hev).congr_deriv ?_
  have hpow : (‖w t‖ ^ 2) ^ (p / 2 - 1) = ‖w t‖ ^ p / ‖w t‖ ^ 2 := by
    rw [← Real.rpow_natCast ‖w t‖ 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
      mul_sub, mul_div_cancel₀ _ two_ne_zero, mul_one, Real.rpow_sub hn_pos, Real.rpow_two]
  have hdiv : (w' / w t).re = inner ℝ (w t) w' / ‖w t‖ ^ 2 := by
    rw [Complex.inner, ← Complex.normSq_eq_norm_sq, _root_.div_eq_mul_inv, Complex.inv_def,
      ofReal_inv, show w' * (starRingEnd ℂ (w t) * (Complex.normSq (w t) : ℂ)⁻¹) =
        (w' * starRingEnd ℂ (w t)) / (Complex.normSq (w t) : ℂ) by ring, div_ofReal_re]
  rw [hpow, hdiv]; ring

private lemma hasDerivAt_circleMap_radius (ρ θ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ circleMap 0 r θ) (Complex.exp (θ * I)) ρ :=
  (((hasDerivAt_id ρ).ofReal_comp.mul_const (Complex.exp (θ * I))).congr_deriv
    (one_mul (Complex.exp (θ * I)))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [circleMap])

private lemma norm_le_four_mul_of_univalent_small {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) :
    ∃ c0 : ℝ, 0 ≤ c0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), ‖f z‖ ≤ c0 * ‖z‖) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), z ≠ 0 → ‖z * deriv f z / f z‖ ≤ 3) := by
  have hd0 : deriv f 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj (mem_ball_self one_pos)
  let fn : ℂ → ℂ := fun z ↦ f z / deriv f 0
  have hfn : IsSchlicht fn := by
    refine isSchlicht_iff.mpr ⟨hf.div_const _, fun z₁ hz₁ z₂ hz₂ heq ↦
      hinj hz₁ hz₂ ((div_left_inj₀ hd0).mp heq), by simp [fn, hf0], ?_⟩
    have hd := (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    rw [(hd.div_const (deriv f 0)).deriv, div_self hd0]
  refine ⟨4 * ‖deriv f 0‖, by positivity, fun z hz ↦ ?_, fun z hz hz0 ↦ ?_⟩
  · have hzh : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have hsq : (1 : ℝ) / 4 ≤ (1 - ‖z‖) ^ 2 := by nlinarith
    have hfn_le : ‖fn z‖ ≤ 4 * ‖z‖ := (norm_bounds_of_isSchlicht hfn hzb).2.trans
      (by rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg z])
    have hfeq : ‖f z‖ = ‖deriv f 0‖ * ‖fn z‖ := by
      dsimp [fn]; rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hd0)]
    rw [hfeq]; nlinarith [norm_nonneg (deriv f 0)]
  · have hzh : ‖z‖ < 1 / 2 := mem_ball_zero_iff.mp hz
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have hd_eq : deriv fn z = deriv f z / deriv f 0 :=
      ((hf.differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt.div_const (deriv f 0)).deriv
    rw [show z * deriv f z / f z = z * deriv fn z / fn z by
      dsimp [fn]; rw [hd_eq]; field_simp [hd0]]
    exact (norm_mul_deriv_div_bounds_of_isSchlicht hfn hzb hz0).2.trans
      (by rw [div_le_iff₀ (by linarith)]; linarith)

private lemma tendsto_const_mul_rpow_zero {c p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ ↦ (c * ε) ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul c
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
    (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hmul

/-- Hardy–Stein derivative identities for an analytic univalent function `f` on `ball 0 1` with
`f 0 = 0` and exponent `p > 0`. -/
private lemma prawitz_deriv_identity {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) {p : ℝ} (hp0 : 0 < p) :
    let L : ℂ → ℂ := fun z ↦ z * deriv f z / f z
    let J : ℝ → ℝ := fun ρ ↦ ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 ρ θ)‖ ^ p
    let K : ℝ → ℝ := fun ρ ↦
      ∫ θ in (-Real.pi)..Real.pi,
        p * ‖f (circleMap 0 ρ θ)‖ ^ p * (L (circleMap 0 ρ θ)).re
    (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt J (ρ⁻¹ * K ρ) ρ) ∧
    (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt K
      (∫ θ in (-Real.pi)..Real.pi,
        ρ * p ^ 2 * ‖f (circleMap 0 ρ θ)‖ ^ (p - 2) *
          ‖deriv f (circleMap 0 ρ θ)‖ ^ 2) ρ) := by
  intro L J K
  suffices hboth : ∀ ρ₀ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt J (ρ₀⁻¹ * K ρ₀) ρ₀ ∧
      HasDerivAt K (∫ θ in (-Real.pi)..Real.pi,
        ρ₀ * p ^ 2 * ‖f (circleMap 0 ρ₀ θ)‖ ^ (p - 2) *
          ‖deriv f (circleMap 0 ρ₀ θ)‖ ^ 2) ρ₀ by
    exact ⟨fun ρ hρ ↦ (hboth ρ hρ).1, fun ρ hρ ↦ (hboth ρ hρ).2⟩
  have hU_open : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, f z ≠ 0 := fun z hz hfz ↦
    hz.2 (hinj hz.1 (mem_ball_self one_pos) (hfz.trans hf0.symm))
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1 \ {0}) :=
    (differentiableOn_id.mul ((hf.deriv isOpen_ball).mono Set.sdiff_subset)).div
      (hf.mono Set.sdiff_subset) hf_ne
  have hL'_cont : ContinuousOn (deriv L) (Metric.ball 0 1 \ {0}) :=
    (hL_diff.deriv hU_open).continuousOn
  have hcm_mem : ∀ {ρ : ℝ} (_ : ρ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ),
      circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) 1 \ {0} := fun {ρ} hρ θ ↦
    ⟨by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ.1]; exact hρ.2,
      circleMap_ne_center hρ.1.ne'⟩
  have hrad_f : ∀ {ρ : ℝ} (_ : ρ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ),
      HasDerivAt (fun r : ℝ ↦ f (circleMap 0 r θ))
        (Complex.exp (θ * I) * deriv f (circleMap 0 ρ θ)) ρ := fun {ρ} hρ θ ↦
    ((hf.differentiableAt (isOpen_ball.mem_nhds (hcm_mem hρ θ).1)).hasDerivAt.scomp ρ
      (hasDerivAt_circleMap_radius ρ θ)).congr_deriv (smul_eq_mul _ _)
  have hrad_L : ∀ {ρ : ℝ} (_ : ρ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ),
      HasDerivAt (fun r : ℝ ↦ (L (circleMap 0 r θ)).re)
        (ρ⁻¹ * (circleMap 0 ρ θ * deriv L (circleMap 0 ρ θ)).re) ρ := by
    intro ρ hρ θ
    have hc :=
      ((hL_diff.differentiableAt (hU_open.mem_nhds (hcm_mem hρ θ))).hasDerivAt.scomp ρ
        (hasDerivAt_circleMap_radius ρ θ)).congr_deriv (smul_eq_mul _ _)
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ρ hc).congr_deriv ?_
    simp only [Complex.reCLM_apply]
    have hρne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
    have hcm : Complex.exp (θ * I) = (ρ : ℂ)⁻¹ * circleMap 0 ρ θ := by
      simp [circleMap, ← mul_assoc, inv_mul_cancel₀ hρne]
    rw [hcm, mul_assoc, ← ofReal_inv, Complex.re_ofReal_mul]
  have hrad_u : ∀ {ρ : ℝ} (_ : ρ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ),
      HasDerivAt (fun r : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ p)
        (ρ⁻¹ * (p * ‖f (circleMap 0 ρ θ)‖ ^ p * (L (circleMap 0 ρ θ)).re)) ρ :=
    fun {ρ} hρ θ ↦ by
      refine (hasDerivAt_norm_rpow (p := p) (hrad_f hρ θ)
        (hf_ne _ (hcm_mem hρ θ))).congr_deriv ?_
      have hρne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
      have hcm : Complex.exp (θ * I) * deriv f (circleMap 0 ρ θ) / f (circleMap 0 ρ θ) =
          ((ρ⁻¹ : ℝ) : ℂ) * L (circleMap 0 ρ θ) := by
        dsimp [L]; simp only [circleMap, zero_add, ofReal_inv]; field_simp [hρne]
      rw [hcm, Complex.re_ofReal_mul]; ring
  have hrad_K : ∀ {ρ : ℝ} (_ : ρ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ),
      HasDerivAt (fun r : ℝ ↦ p * ‖f (circleMap 0 r θ)‖ ^ p * (L (circleMap 0 r θ)).re)
        (ρ⁻¹ * (p ^ 2 * ‖f (circleMap 0 ρ θ)‖ ^ p * (L (circleMap 0 ρ θ)).re ^ 2 +
          p * ‖f (circleMap 0 ρ θ)‖ ^ p *
            (circleMap 0 ρ θ * deriv L (circleMap 0 ρ θ)).re)) ρ := fun {_} hρ θ ↦
    (((hrad_u hρ θ).const_mul p).mul (hrad_L hρ θ)).congr_deriv (by ring)
  have hang_u : ∀ {ρ : ℝ} (_ : ρ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ),
      HasDerivAt (fun t : ℝ ↦ ‖f (circleMap 0 ρ t)‖ ^ p)
        (-(p * ‖f (circleMap 0 ρ θ)‖ ^ p * (L (circleMap 0 ρ θ)).im)) θ :=
    fun {ρ} hρ θ ↦ by
      have hcomp :=
        ((hf.differentiableAt (isOpen_ball.mem_nhds (hcm_mem hρ θ).1)).hasDerivAt.scomp
          θ (hasDerivAt_circleMap 0 ρ θ)).congr_deriv (smul_eq_mul _ _)
      refine (hasDerivAt_norm_rpow (p := p) hcomp (hf_ne _ (hcm_mem hρ θ))).congr_deriv ?_
      dsimp only [Function.comp_apply]
      rw [show circleMap 0 ρ θ * I * deriv f (circleMap 0 ρ θ) / f (circleMap 0 ρ θ) =
          I * L (circleMap 0 ρ θ) by dsimp [L]; ring, Complex.I_mul_re]; ring
  have hang_L : ∀ {ρ : ℝ} (_ : ρ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ),
      HasDerivAt (fun t : ℝ ↦ (L (circleMap 0 ρ t)).im)
        (circleMap 0 ρ θ * deriv L (circleMap 0 ρ θ)).re θ := fun {ρ} hρ θ ↦ by
    have hc :=
      ((hL_diff.differentiableAt (hU_open.mem_nhds (hcm_mem hρ θ))).hasDerivAt.scomp θ
        (hasDerivAt_circleMap 0 ρ θ)).congr_deriv (smul_eq_mul _ _)
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hc).congr_deriv ?_
    simp only [Complex.imCLM_apply]
    rw [show circleMap 0 ρ θ * I * deriv L (circleMap 0 ρ θ) =
        I * (circleMap 0 ρ θ * deriv L (circleMap 0 ρ θ)) by ring, Complex.I_mul_im]
  have hang_K : ∀ {ρ : ℝ} (_ : ρ ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(p * ‖f (circleMap 0 ρ t)‖ ^ p * (L (circleMap 0 ρ t)).im))
        (p ^ 2 * ‖f (circleMap 0 ρ θ)‖ ^ p * (L (circleMap 0 ρ θ)).im ^ 2 -
          p * ‖f (circleMap 0 ρ θ)‖ ^ p *
            (circleMap 0 ρ θ * deriv L (circleMap 0 ρ θ)).re) θ := fun {_} hρ θ ↦
    ((((hang_u hρ θ).const_mul p).mul (hang_L hρ θ)).neg).congr_deriv (by ring)
  intro ρ₀ hρ₀
  let a : ℝ := ρ₀ / 2
  let b : ℝ := (ρ₀ + 1) / 2
  have hρ₀_ab : ρ₀ ∈ Set.Ioo a b :=
    ⟨by dsimp [a]; linarith [hρ₀.1], by dsimp [b]; linarith [hρ₀.2]⟩
  have hab : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun ρ hρ ↦
    ⟨by dsimp [a] at hρ; linarith [hρ.1, hρ₀.1],
     by dsimp [b] at hρ; linarith [hρ.2, hρ₀.2]⟩
  have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ circleMap 0 q.1 q.2)
      (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi) (Metric.ball 0 1 \ {0}) :=
    fun q hq ↦ hcm_mem (hab hq.1) q.2
  have huc : ContinuousOn (fun q : ℝ × ℝ ↦ ‖f (circleMap 0 q.1 q.2)‖ ^ p)
      (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    ((hf.continuousOn.mono Set.sdiff_subset).comp continuous_circleMap_prod.continuousOn
      hmaps).norm.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hLc : ContinuousOn (fun q : ℝ × ℝ ↦ (L (circleMap 0 q.1 q.2)).re)
      (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    Complex.continuous_re.comp_continuousOn
      (hL_diff.continuousOn.comp continuous_circleMap_prod.continuousOn hmaps)
  have hinv_c : ContinuousOn (fun q : ℝ × ℝ ↦ q.1⁻¹)
      (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    continuousOn_fst.inv₀ fun q (hq : q ∈ Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi) ↦
      (hab hq.1).1.ne'
  constructor
  · have hd := hasDerivAt_integral_of_continuousOn (ρ₀ := ρ₀)
      (F := fun r θ ↦ ‖f (circleMap 0 r θ)‖ ^ p)
      (F' := fun r θ ↦ r⁻¹ * (p * ‖f (circleMap 0 r θ)‖ ^ p * (L (circleMap 0 r θ)).re))
      hρ₀_ab huc (hinv_c.mul ((continuousOn_const.mul huc).mul hLc))
      (fun ρ hρ θ _ ↦ hrad_u (hab (Ioo_subset_Icc_self hρ)) θ)
    simpa only [J, K, intervalIntegral.integral_const_mul] using hd
  · have hL'c : ContinuousOn (fun q : ℝ × ℝ ↦
        (circleMap 0 q.1 q.2 * deriv L (circleMap 0 q.1 q.2)).re)
        (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      Complex.continuous_re.comp_continuousOn
        (continuous_circleMap_prod.continuousOn.mul
          (hL'_cont.comp continuous_circleMap_prod.continuousOn hmaps))
    have hF'c : ContinuousOn (fun q : ℝ × ℝ ↦
        q.1⁻¹ * (p ^ 2 * ‖f (circleMap 0 q.1 q.2)‖ ^ p * (L (circleMap 0 q.1 q.2)).re ^ 2 +
          p * ‖f (circleMap 0 q.1 q.2)‖ ^ p *
            (circleMap 0 q.1 q.2 * deriv L (circleMap 0 q.1 q.2)).re))
        (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      hinv_c.mul (((continuousOn_const.mul huc).mul (hLc.pow 2)).add
        ((continuousOn_const.mul huc).mul hL'c))
    have hd := hasDerivAt_integral_of_continuousOn (ρ₀ := ρ₀)
      (F := fun r θ ↦ p * ‖f (circleMap 0 r θ)‖ ^ p * (L (circleMap 0 r θ)).re)
      (F' := fun r θ ↦
        r⁻¹ * (p ^ 2 * ‖f (circleMap 0 r θ)‖ ^ p * (L (circleMap 0 r θ)).re ^ 2 +
          p * ‖f (circleMap 0 r θ)‖ ^ p *
            (circleMap 0 r θ * deriv L (circleMap 0 r θ)).re))
      hρ₀_ab ((continuousOn_const.mul huc).mul hLc) hF'c
      (fun ρ hρ θ _ ↦ hrad_K (hab (Ioo_subset_Icc_self hρ)) θ)
    let g_ang : ℝ → ℝ := fun θ ↦
      p ^ 2 * ‖f (circleMap 0 ρ₀ θ)‖ ^ p * (L (circleMap 0 ρ₀ θ)).im ^ 2 -
        p * ‖f (circleMap 0 ρ₀ θ)‖ ^ p *
          (circleMap 0 ρ₀ θ * deriv L (circleMap 0 ρ₀ θ)).re
    have hc_ang : Continuous g_ang := by
      have huc1 : Continuous (fun θ : ℝ ↦ ‖f (circleMap 0 ρ₀ θ)‖ ^ p) :=
        ((hf.continuousOn.mono Set.sdiff_subset).comp_continuous
          (continuous_circleMap 0 ρ₀) fun θ ↦ hcm_mem hρ₀ θ).norm.rpow_const
          fun _ ↦ Or.inr hp0.le
      have hLi : Continuous (fun θ : ℝ ↦ (L (circleMap 0 ρ₀ θ)).im) :=
        Complex.continuous_im.comp
          (hL_diff.continuousOn.comp_continuous
            (continuous_circleMap 0 ρ₀) fun θ ↦ hcm_mem hρ₀ θ)
      have hL'1 : Continuous (fun θ : ℝ ↦
          (circleMap 0 ρ₀ θ * deriv L (circleMap 0 ρ₀ θ)).re) :=
        Complex.continuous_re.comp ((continuous_circleMap 0 ρ₀).mul
          (hL'_cont.comp_continuous (continuous_circleMap 0 ρ₀) fun θ ↦ hcm_mem hρ₀ θ))
      exact ((continuous_const.mul huc1).mul (hLi.pow 2)).sub
        ((continuous_const.mul huc1).mul hL'1)
    have hzero_ang : ∫ θ in (-Real.pi)..Real.pi, g_ang θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hang_K hρ₀ θ)
        (hc_ang.intervalIntegrable (-Real.pi) Real.pi)]
      have hper : circleMap 0 ρ₀ Real.pi = circleMap 0 ρ₀ (-Real.pi) := by
        simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
          periodic_circleMap 0 ρ₀ (-Real.pi)
      rw [hper, sub_self]
    refine hd.congr_deriv ?_
    let g_rad : ℝ → ℝ := fun θ ↦
      ρ₀⁻¹ * (p ^ 2 * ‖f (circleMap 0 ρ₀ θ)‖ ^ p * (L (circleMap 0 ρ₀ θ)).re ^ 2 +
        p * ‖f (circleMap 0 ρ₀ θ)‖ ^ p *
          (circleMap 0 ρ₀ θ * deriv L (circleMap 0 ρ₀ θ)).re)
    have hint1 : IntervalIntegrable g_rad volume (-Real.pi) Real.pi :=
      (hF'c.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ by
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        exact ⟨Ioo_subset_Icc_self hρ₀_ab, hθ⟩).intervalIntegrable
    have hint2 :
        IntervalIntegrable (fun θ : ℝ ↦ ρ₀⁻¹ * g_ang θ) volume (-Real.pi) Real.pi :=
      (continuous_const.mul hc_ang).intervalIntegrable (-Real.pi) Real.pi
    have hzero_ang' : ∫ θ in (-Real.pi)..Real.pi, ρ₀⁻¹ * g_ang θ = 0 := by
      rw [intervalIntegral.integral_const_mul, hzero_ang, mul_zero]
    have hadd : (∫ θ in (-Real.pi)..Real.pi, g_rad θ) =
        (∫ θ in (-Real.pi)..Real.pi, g_rad θ) +
          ∫ θ in (-Real.pi)..Real.pi, ρ₀⁻¹ * g_ang θ := by
      rw [hzero_ang', add_zero]
    change (∫ θ in (-Real.pi)..Real.pi, g_rad θ) = _
    rw [hadd, ← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hfz_pos : 0 < ‖f (circleMap 0 ρ₀ θ)‖ :=
      norm_pos_iff.mpr (hf_ne _ (hcm_mem hρ₀ θ))
    have hLnorm : (L (circleMap 0 ρ₀ θ)).re ^ 2 + (L (circleMap 0 ρ₀ θ)).im ^ 2 =
        ρ₀ ^ 2 * ‖deriv f (circleMap 0 ρ₀ θ)‖ ^ 2 /
          ‖f (circleMap 0 ρ₀ θ)‖ ^ 2 := by
      rw [show (L (circleMap 0 ρ₀ θ)).re ^ 2 + (L (circleMap 0 ρ₀ θ)).im ^ 2 =
          ‖L (circleMap 0 ρ₀ θ)‖ ^ 2 by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
      dsimp [L]
      rw [norm_div, norm_mul, norm_circleMap_zero, abs_of_pos hρ₀.1, div_pow, mul_pow]
    calc
      g_rad θ + ρ₀⁻¹ * g_ang θ
        = ρ₀⁻¹ * p ^ 2 * ‖f (circleMap 0 ρ₀ θ)‖ ^ p *
            ((L (circleMap 0 ρ₀ θ)).re ^ 2 + (L (circleMap 0 ρ₀ θ)).im ^ 2) := by
          dsimp [g_rad, g_ang]; ring
      _ = ρ₀ * p ^ 2 * ‖f (circleMap 0 ρ₀ θ)‖ ^ (p - 2) *
            ‖deriv f (circleMap 0 ρ₀ θ)‖ ^ 2 := by
          rw [hLnorm, Real.rpow_sub hfz_pos, Real.rpow_two]
          have hρne : ρ₀ ≠ 0 := hρ₀.1.ne'
          have hfn : ‖f (circleMap 0 ρ₀ θ)‖ ^ 2 ≠ 0 := (sq_pos_of_pos hfz_pos).ne'
          field_simp [hρne, hfn]

/-- Key Prawitz radial-derivative bound: for `f` holomorphic and injective on `ball 0 1` with
`f 0 = 0`, `K(r) ≤ 2π p M_∞(r, f)^p`. -/
private lemma prawitz_K_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) {p r : ℝ} (hp0 : 0 < p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ θ in (-Real.pi)..Real.pi,
        p * ‖f (circleMap 0 r θ)‖ ^ p *
          (circleMap 0 r θ * deriv f (circleMap 0 r θ) / f (circleMap 0 r θ)).re ≤
      2 * Real.pi * p * diskMaxModulus f r ^ p := by
  let L : ℂ → ℂ := fun z ↦ z * deriv f z / f z
  let K : ℝ → ℝ := fun ρ ↦
    ∫ θ in (-Real.pi)..Real.pi, p * ‖f (circleMap 0 ρ θ)‖ ^ p * (L (circleMap 0 ρ θ)).re
  change K r ≤ 2 * Real.pi * p * diskMaxModulus f r ^ p
  have hKderiv := (prawitz_deriv_identity hf hinj hf0 hp0).2
  have hf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, f z ≠ 0 := fun z hz hfz ↦
    hz.2 (hinj hz.1 (mem_ball_self one_pos) (hfz.trans hf0.symm))
  have hM_pos : 0 < diskMaxModulus f r := by
    have hmem : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
      simp [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have hne : f (r : ℂ) ≠ 0 := hf_ne (r : ℂ)
      ⟨sphere_subset_ball_of_lt hr.2 hmem, by simp [Complex.ofReal_eq_zero, hr.1.ne']⟩
    exact (norm_pos_iff.mpr hne).trans_le
      (norm_le_diskMaxModulus (hf.continuousOn.mono (sphere_subset_ball_of_lt hr.2)) hmem)
  let M : ℝ := diskMaxModulus f r
  have hdiff_le : ∀ ε : ℝ, 0 < ε → ε < r → K r - K ε ≤ 2 * Real.pi * p * M ^ p := by
    intro ε hε hεr
    have hcm_mem : ∀ q ∈ Set.Icc ε r ×ˢ Set.Icc (-Real.pi) Real.pi,
        circleMap 0 q.1 q.2 ∈ Metric.ball (0 : ℂ) 1 \ {0} := fun q hq ↦ by
      have hq1 : 0 < q.1 := hε.trans_le hq.1.1
      exact ⟨by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hq1]
                exact hq.1.2.trans_lt hr.2, circleMap_ne_center hq1.ne'⟩
    let D : ℝ → ℝ → ℝ := fun ρ θ ↦
      ρ * p ^ 2 * ‖f (circleMap 0 ρ θ)‖ ^ (p - 2) * ‖deriv f (circleMap 0 ρ θ)‖ ^ 2
    have hcont2 :
        ContinuousOn (Function.uncurry D) (Set.Icc ε r ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      ((continuousOn_fst.mul continuousOn_const).mul
        (((hf.continuousOn.mono Set.sdiff_subset).comp
          continuous_circleMap_prod.continuousOn hcm_mem).norm.rpow_const
          fun q hq ↦ Or.inl (norm_ne_zero_iff.mpr (hf_ne _ (hcm_mem q hq))))).mul
        ((((hf.deriv isOpen_ball).continuousOn.mono Set.sdiff_subset).comp
          continuous_circleMap_prod.continuousOn hcm_mem).norm.pow 2)
    have hcont_inner : ContinuousOn (fun ρ : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, D ρ θ)
        (Set.Icc ε r) := continuousOn_intervalIntegral_prod hcont2
    have hftc : K r - K ε = ∫ ρ in ε..r, ∫ θ in (-Real.pi)..Real.pi, D ρ θ := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hεr.le).mpr
          (hcont_inner.integrableOn_compact isCompact_Icc))).symm
      intro ρ hρ; rw [uIcc_of_le hεr.le] at hρ
      exact hKderiv ρ ⟨hε.trans_le hρ.1, hρ.2.trans_lt hr.2⟩
    let s : Set ℂ := openAnnulusAt 0 ε r
    have hs_meas : MeasurableSet s := (isOpen_openAnnulusAt 0 ε r).measurableSet
    have hs_sub : s ⊆ Metric.ball (0 : ℂ) 1 \ {0} := fun z hz ↦ by
      rw [mem_openAnnulusAt, sub_zero] at hz
      exact ⟨mem_ball_zero_iff.mpr (hz.2.trans hr.2), norm_pos_iff.mp (hε.trans hz.1)⟩
    let g : ℂ → ℝ≥0∞ := fun w ↦ if w = 0 then 0 else ENNReal.ofReal (‖w‖ ^ (p - 2))
    have hcov := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul (s := s) (f := f)
      (fun z hz ↦ hf.differentiableAt (isOpen_ball.mem_nhds (hs_sub hz).1))
      hs_meas (hinj.mono (hs_sub.trans Set.sdiff_subset)) g
    have himg_sub : f '' s ⊆ Metric.ball (0 : ℂ) M :=
      (Set.image_mono fun z hz ↦ by
        rw [mem_openAnnulusAt, sub_zero] at hz; exact mem_ball_zero_iff.mpr hz.2).trans
        (image_ball_subset_ball_diskMaxModulus hf hinj hr)
    have hlint_le : ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 * g (f z) ≤
        ENNReal.ofReal (2 * Real.pi * (M ^ p / p)) := by
      rw [← hcov]
      exact (lintegral_mono_set himg_sub).trans_eq (lintegral_ball_norm_rpow_sub_two hM_pos hp0)
    have hpolar_eq : ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 * g (f z) =
        ∫⁻ ρ in Set.Ioo ε r, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (ρ * ‖f (circleMap 0 ρ θ)‖ ^ (p - 2) *
            ‖deriv f (circleMap 0 ρ θ)‖ ^ 2) := by
      classical
      let h0 : ℂ → ℝ := fun z ↦ ‖deriv f z‖ ^ 2 * ‖f z‖ ^ (p - 2)
      have h0_cont : ContinuousOn h0 s :=
        (((hf.deriv isOpen_ball).continuousOn.mono
          (hs_sub.trans Set.sdiff_subset)).norm.pow 2).mul
          ((hf.continuousOn.mono (hs_sub.trans Set.sdiff_subset)).norm.rpow_const
            fun z hz ↦ Or.inl (norm_ne_zero_iff.mpr (hf_ne z (hs_sub hz))))
      have h0_meas : Measurable (s.indicator h0) := by
        convert h0_cont.measurable_piecewise continuous_zero.continuousOn hs_meas using 1
        ext z; by_cases hz : z ∈ s <;> simp [Set.piecewise, hz]
      let h : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (s.indicator h0 z)
      have hh_meas : Measurable (s.indicator h) :=
        (ENNReal.measurable_ofReal.comp h0_meas).indicator hs_meas
      have h_eq : ∀ z ∈ s, ‖deriv f z‖ₑ ^ 2 * g (f z) = h z := fun z hz ↦ by
        simp only [h, Set.indicator_of_mem hz, h0, g, hf_ne z (hs_sub hz), ↓reduceIte,
          ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_mul (sq_nonneg _)]
      rw [setLIntegral_congr_fun hs_meas h_eq, ← lintegral_indicator hs_meas,
        lintegral_comp_polarCoord_circleMap hh_meas]
      have hinner : ∀ ρ ∈ Set.Ioi (0 : ℝ),
          (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ρ * s.indicator h (circleMap 0 ρ θ)) =
          (Set.Ioo ε r).indicator (fun ρ : ℝ ↦
            ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (ρ * ‖f (circleMap 0 ρ θ)‖ ^ (p - 2) *
                ‖deriv f (circleMap 0 ρ θ)‖ ^ 2)) ρ := by
        intro ρ hρ
        have hρ0 : 0 < ρ := hρ
        by_cases hρ_mem : ρ ∈ Set.Ioo ε r
        · rw [Set.indicator_of_mem hρ_mem]
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
          have hs_mem : circleMap 0 ρ θ ∈ s := by
            rw [mem_openAnnulusAt, sub_zero, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ_mem
          simp only [h, Set.indicator_of_mem hs_mem, h0]
          rw [← ENNReal.ofReal_mul hρ0.le]; congr 1; ring
        · rw [Set.indicator_of_notMem hρ_mem]
          have hzero : ∀ θ : ℝ, ENNReal.ofReal ρ * s.indicator h (circleMap 0 ρ θ) = 0 :=
            fun θ ↦ by
              have hnot : circleMap 0 ρ θ ∉ s := by
                rw [mem_openAnnulusAt, sub_zero, norm_circleMap_zero, abs_of_pos hρ0]
                exact hρ_mem
              rw [Set.indicator_of_notMem hnot, mul_zero]
          simp_rw [hzero, lintegral_zero]
      have hsub_ioi : Set.Ioo ε r ⊆ Set.Ioi (0 : ℝ) := fun ρ hρ ↦ hε.trans hρ.1
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left hsub_ioi]
    have hofReal_eq : ENNReal.ofReal (K r - K ε) =
        ENNReal.ofReal (p ^ 2) * ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 * g (f z) := by
      rw [hftc, hpolar_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hD_nn : ∀ ρ ∈ Set.Ioo ε r, ∀ θ, 0 ≤ D ρ θ := fun ρ hρ _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hε.trans hρ.1).le (sq_nonneg p))
          (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
      have hint_outer : IntegrableOn (fun ρ : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, D ρ θ)
          (Set.Ioo ε r) volume :=
        (hcont_inner.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [intervalIntegral.integral_of_le hεr.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hint_outer
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun ρ hρ ↦
            intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
              fun θ _ ↦ hD_nn ρ hρ θ))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hint_in : IntegrableOn (fun θ : ℝ ↦ D ρ θ) (Set.Ioo (-Real.pi) Real.pi) volume :=
        ((hcont2.comp (continuousOn_const.prodMk continuousOn_id)
          fun θ hθ ↦ ⟨Ioo_subset_Icc_self hρ, hθ⟩).integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal hint_in (Eventually.of_forall (hD_nn ρ hρ))]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg p)]; dsimp [D]; congr 1; ring
    have hbound_enn : ENNReal.ofReal (K r - K ε) ≤ ENNReal.ofReal (2 * Real.pi * p * M ^ p) :=
      calc
        ENNReal.ofReal (K r - K ε)
          = ENNReal.ofReal (p ^ 2) * ∫⁻ z in s, ‖deriv f z‖ₑ ^ 2 * g (f z) := hofReal_eq
        _ ≤ ENNReal.ofReal (p ^ 2) * ENNReal.ofReal (2 * Real.pi * (M ^ p / p)) :=
            mul_le_mul_right hlint_le _
        _ = ENNReal.ofReal (2 * Real.pi * p * M ^ p) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg p)]; congr 1; field_simp [hp0.ne']
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound_enn
  obtain ⟨c0, hc0, hf_sm, hL_sm⟩ := norm_le_four_mul_of_univalent_small hf hinj hf0
  have hK_tendsto : Tendsto K (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun ε : ℝ ↦ 2 * Real.pi * (3 * p * (c0 * ε) ^ p)) (𝓝[>] 0) (𝓝 0) by
        simpa using ((tendsto_const_mul_rpow_zero (c := c0) hp0).const_mul (3 * p)).const_mul
          (2 * Real.pi))
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hnorm_le : ‖K ε‖ ≤ (3 * p * (c0 * ε) ^ p) * |Real.pi - (-Real.pi)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      have hcm : circleMap 0 ε θ ∈ Metric.ball (0 : ℂ) (1 / 2) := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hε.1]; exact hε.2
      have hfz : ‖f (circleMap 0 ε θ)‖ ≤ c0 * ε := by
        simpa [norm_circleMap_zero, abs_of_pos hε.1] using hf_sm _ hcm
      have hLre : |(L (circleMap 0 ε θ)).re| ≤ 3 :=
        (Complex.abs_re_le_norm _).trans (hL_sm _ hcm (circleMap_ne_center hε.1.ne'))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp0,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      calc
        p * ‖f (circleMap 0 ε θ)‖ ^ p * |(L (circleMap 0 ε θ)).re|
          ≤ p * (c0 * ε) ^ p * 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hfz hp0.le) hp0.le)
              hLre (abs_nonneg _)
              (mul_nonneg hp0.le (Real.rpow_nonneg (mul_nonneg hc0 hε.1.le) p))
        _ = 3 * p * (c0 * ε) ^ p := by ring
    rwa [sub_neg_eq_add, ← two_mul, abs_of_pos Real.two_pi_pos, mul_comm] at hnorm_le
  refine le_of_tendsto (by simpa using tendsto_const_nhds.sub hK_tendsto) ?_
  filter_upwards [Ioo_mem_nhdsGT hr.1] with ε hε using hdiff_le ε hε.1 hε.2

/-! ### Prawitz's inequality, Hardy membership of univalent maps, and Koebe sharpness -/

/-- **Prawitz's Inequality (1927):** if `f` is holomorphic and injective on `Metric.ball 0 1`
with `f 0 = 0`, then for every `0 < p` and `r ∈ Set.Ioo (0 : ℝ) 1`,
$M_p(r, f)^p \le p \int_0^r M_\infty(\rho, f)^p / \rho \, d\rho$. -/
theorem prawitz_inequality {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) {p r : ℝ} (hp : 0 < p) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    diskIntegralMeanPow f p r ≤
      ENNReal.ofReal p *
        ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) := by
  let L : ℂ → ℂ := fun z ↦ z * deriv f z / f z
  let J : ℝ → ℝ := fun ρ ↦ ∫ θ in (-Real.pi)..Real.pi, ‖f (circleMap 0 ρ θ)‖ ^ p
  let K : ℝ → ℝ := fun ρ ↦
    ∫ θ in (-Real.pi)..Real.pi, p * ‖f (circleMap 0 ρ θ)‖ ^ p * (L (circleMap 0 ρ θ)).re
  have hJderiv := (prawitz_deriv_identity hf hinj hf0 hp).1
  have hf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, f z ≠ 0 := fun z hz hfz ↦
    hz.2 (hinj hz.1 (mem_ball_self one_pos) (hfz.trans hf0.symm))
  have hper : Function.Periodic (fun θ : ℝ ↦ ‖f (circleMap 0 r θ)‖ ^ p) (2 * Real.pi) :=
    fun θ ↦ by dsimp only; rw [periodic_circleMap 0 r θ]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 r θ)‖ ^ p = J r := by
    simpa [J, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [diskIntegralMeanPow_eq_ofReal_integral hr.1.le hp
      (hf.continuousOn.mono (sphere_subset_ball_of_lt hr.2)), hshift]
  have hstep : ∀ δ : ℝ, 0 < δ → δ < r →
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (J r - J δ)) ≤
        ENNReal.ofReal p *
          ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) := by
    intro δ hδ hδr
    have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ circleMap 0 q.1 q.2)
        (Set.Icc δ r ×ˢ Set.Icc (-Real.pi) Real.pi) (Metric.ball 0 1 \ {0}) := fun q hq ↦ by
      have hq1 : 0 < q.1 := hδ.trans_le hq.1.1
      exact ⟨by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hq1]
                exact hq.1.2.trans_lt hr.2, circleMap_ne_center hq1.ne'⟩
    have hFc : ContinuousOn (fun q : ℝ × ℝ ↦
        p * ‖f (circleMap 0 q.1 q.2)‖ ^ p * (L (circleMap 0 q.1 q.2)).re)
        (Set.Icc δ r ×ˢ Set.Icc (-Real.pi) Real.pi) :=
      (continuousOn_const.mul
        (((hf.continuousOn.mono Set.sdiff_subset).comp continuous_circleMap_prod.continuousOn
          hmaps).norm.rpow_const fun _ _ ↦ Or.inr hp.le)).mul
        (Complex.continuous_re.comp_continuousOn
          ((continuous_circleMap_prod.continuousOn.mul
            (((hf.deriv isOpen_ball).continuousOn.mono Set.sdiff_subset).comp
              continuous_circleMap_prod.continuousOn hmaps)).div
            ((hf.continuousOn.mono Set.sdiff_subset).comp
              continuous_circleMap_prod.continuousOn hmaps)
            fun q hq ↦ hf_ne _ (hmaps hq)))
    have hK_cont : ContinuousOn (fun ρ : ℝ ↦ ρ⁻¹ * K ρ) (Set.Icc δ r) :=
      (continuousOn_id.inv₀ fun ρ (hρ : ρ ∈ Set.Icc δ r) ↦ (hδ.trans_le hρ.1).ne').mul
        (continuousOn_intervalIntegral_prod hFc)
    have hftc : J r - J δ = ∫ ρ in δ..r, ρ⁻¹ * K ρ := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hδr.le).mpr
          (hK_cont.integrableOn_compact isCompact_Icc))).symm
      intro ρ hρ; rw [uIcc_of_le hδr.le] at hρ
      exact hJderiv ρ ⟨hδ.trans_le hρ.1, hρ.2.trans_lt hr.2⟩
    have hK_int : IntegrableOn (fun ρ : ℝ ↦ (2 * Real.pi)⁻¹ * (ρ⁻¹ * K ρ))
        (Set.Ioo δ r) volume :=
      ((continuousOn_const.mul hK_cont).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    let q : ℝ → ℝ := fun ρ ↦ max 0 ((2 * Real.pi)⁻¹ * (ρ⁻¹ * K ρ))
    have hq_cont : ContinuousOn q (Set.Icc δ r) :=
      (continuous_const.max continuous_id).comp_continuousOn (continuousOn_const.mul hK_cont)
    have hq_int : IntegrableOn q (Set.Ioo δ r) volume :=
      (hq_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hle_q : (2 * Real.pi)⁻¹ * (J r - J δ) ≤ ∫ ρ in Set.Ioo δ r, q ρ := by
      rw [hftc, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hδr.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact MeasureTheory.setIntegral_mono_on hK_int hq_int measurableSet_Ioo
        fun ρ _ ↦ le_max_right _ _
    have hq_le : ∀ ρ ∈ Set.Ioo δ r,
        ENNReal.ofReal (q ρ) ≤
          ENNReal.ofReal p * ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) := fun ρ hρ ↦ by
      have hρ0 : 0 < ρ := hδ.trans hρ.1
      have hρ1 : ρ < 1 := hρ.2.trans hr.2
      have hKb := prawitz_K_bound hf hinj hf0 hp ⟨hρ0, hρ1⟩
      have hM0 : 0 ≤ diskMaxModulus f ρ :=
        diskMaxModulus_nonneg hρ0.le (hf.continuousOn.mono (sphere_subset_ball_of_lt hρ1))
      rw [← ENNReal.ofReal_mul hp.le]
      refine ENNReal.ofReal_le_ofReal (max_le (by positivity) ?_)
      calc
        (2 * Real.pi)⁻¹ * (ρ⁻¹ * K ρ)
          ≤ (2 * Real.pi)⁻¹ * (ρ⁻¹ * (2 * Real.pi * p * diskMaxModulus f ρ ^ p)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKb (inv_nonneg.mpr hρ0.le))
              (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = p * (diskMaxModulus f ρ ^ p / ρ) := by field_simp [Real.two_pi_pos.ne', hρ0.ne']
    calc
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (J r - J δ))
        ≤ ENNReal.ofReal (∫ ρ in Set.Ioo δ r, q ρ) := ENNReal.ofReal_le_ofReal hle_q
      _ = ∫⁻ ρ in Set.Ioo δ r, ENNReal.ofReal (q ρ) :=
          ofReal_integral_eq_lintegral_ofReal hq_int
            ((ae_restrict_iff' measurableSet_Ioo).mpr
              (Eventually.of_forall fun _ _ ↦ le_max_left _ _))
      _ ≤ ∫⁻ ρ in Set.Ioo δ r,
            ENNReal.ofReal p * ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) :=
          setLIntegral_mono' measurableSet_Ioo hq_le
      _ = ENNReal.ofReal p *
            ∫⁻ ρ in Set.Ioo δ r, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal p *
            ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) :=
          mul_le_mul_right (lintegral_mono_set (Ioo_subset_Ioo_left hδ.le)) _
  obtain ⟨c0, _, hf_sm, _⟩ := norm_le_four_mul_of_univalent_small hf hinj hf0
  have hJ_tendsto : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_const_mul_rpow_zero (c := c0) hp).const_mul (2 * Real.pi))
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have hnorm_le : ‖J δ‖ ≤ (c0 * δ) ^ p * |Real.pi - (-Real.pi)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      have hfz : ‖f (circleMap 0 δ θ)‖ ≤ c0 * δ := by
        simpa [norm_circleMap_zero, abs_of_pos hδ.1] using hf_sm (circleMap 0 δ θ)
          (by rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hδ.1]; exact hδ.2)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact Real.rpow_le_rpow (norm_nonneg _) hfz hp.le
    rwa [sub_neg_eq_add, ← two_mul, abs_of_pos Real.two_pi_pos, mul_comm] at hnorm_le
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * (J r - J δ)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((2 * Real.pi)⁻¹ * J r))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa [sub_zero] using (tendsto_const_nhds.sub hJ_tendsto).const_mul (2 * Real.pi)⁻¹)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hr.1] with δ hδ using hstep δ hδ.1 hδ.2

/-- **Prawitz's Theorem (1927) for normalized schlicht functions:** every $f \in \mathcal{S}$
(`Complex.IsSchlicht`) belongs to $H^p(\mathbb{D})$ (`Complex.InHardySpace p f`) for all
$0 < p < 1 / 2$. -/
theorem inHardySpace_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : InHardySpace p f := by
  have h1m2p : 0 < 1 - 2 * p := by linarith
  let C : ℝ := 2 * Real.pi * p * (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p))
  refine (inHardySpace_iff_exists_bound hp0).mpr ⟨C, by dsimp [C]; positivity, fun r hr ↦ ?_⟩
  have hpw := prawitz_inequality hf.differentiableOn hf.injOn hf.map_zero hp0 hr
  let g_up : ℝ → ℝ :=
    fun ρ ↦ 2 ^ (2 * p) * ρ ^ (p - 1) + 2 ^ (1 - p) * (1 - ρ) ^ (-2 * p)
  have hpt : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) ≤ ENNReal.ofReal (g_up ρ) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    have hρ1 : ρ < 1 := hρ.2.trans hr.2
    have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hM0 : 0 ≤ diskMaxModulus f ρ := diskMaxModulus_nonneg hρ0.le
      (hf.differentiableOn.continuousOn.mono (sphere_subset_ball_of_lt hρ1))
    refine ENNReal.ofReal_le_ofReal ?_
    have hstep1 : diskMaxModulus f ρ ^ p / ρ ≤ ρ ^ (p - 1) * (1 - ρ) ^ (-2 * p) :=
      calc
        diskMaxModulus f ρ ^ p / ρ ≤ (ρ / (1 - ρ) ^ 2) ^ p / ρ :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow hM0 (diskMaxModulus_le_of_isSchlicht hf ⟨hρ0, hρ1⟩) hp0.le)
            hρ0.le
        _ = ρ ^ (p - 1) * (1 - ρ) ^ (-2 * p) := by
          rw [Real.div_rpow hρ0.le (sq_nonneg _), ← Real.rpow_natCast (1 - ρ) 2,
            ← Real.rpow_mul h1mρ.le, Nat.cast_ofNat, show (-2 * p : ℝ) = -(2 * p) by ring,
            Real.rpow_neg h1mρ.le, Real.rpow_sub hρ0, Real.rpow_one,
            div_eq_mul_inv, div_eq_mul_inv]
          ring
    refine hstep1.trans ?_
    rcases le_total ρ (1 / 2) with hhalf | hhalf
    · have h1 : (1 - ρ) ^ (-2 * p) ≤ 2 ^ (2 * p) :=
        calc
          (1 - ρ) ^ (-2 * p) = ((1 - ρ)⁻¹) ^ (2 * p) := by
            rw [Real.inv_rpow h1mρ.le, ← Real.rpow_neg h1mρ.le]; ring_nf
          _ ≤ 2 ^ (2 * p) := Real.rpow_le_rpow (inv_nonneg.mpr h1mρ.le)
            (by rw [inv_le_comm₀ h1mρ zero_lt_two]; linarith) (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hρ0.le _)).trans
        (by dsimp [g_up]; rw [mul_comm]; exact le_add_of_nonneg_right (by positivity))
    · have h2 : ρ ^ (p - 1) ≤ 2 ^ (1 - p) :=
        calc
          ρ ^ (p - 1) = (ρ⁻¹) ^ (1 - p) := by
            rw [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le]; congr 1; ring
          _ ≤ 2 ^ (1 - p) := Real.rpow_le_rpow (inv_nonneg.mpr hρ0.le)
            (by rw [inv_le_comm₀ hρ0 zero_lt_two]; linarith) (by linarith)
      exact (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h1mρ.le _)).trans
        (by dsimp [g_up]; exact le_add_of_nonneg_left (by positivity))
  have hint1 : ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (ρ ^ (p - 1)) ≤
      ENNReal.ofReal (1 / p) := by
    rw [lintegral_Ioo_rpow_sub_one hr.1 hp0]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.rpow_le_one hr.1.le hr.2.le hp0.le) hp0.le)
  have hint2 : ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal ((1 - ρ) ^ (-2 * p)) ≤
      ENNReal.ofReal (1 / (1 - 2 * p)) := by
    have hcont : ContinuousOn (fun ρ : ℝ ↦ (1 - ρ) ^ (-2 * p)) (Set.Icc 0 r) :=
      (continuousOn_const.sub continuousOn_id).rpow_const
        fun ρ hρ ↦ Or.inl (sub_pos.mpr (hρ.2.trans_lt hr.2)).ne'
    have hi : IntegrableOn (fun ρ : ℝ ↦ (1 - ρ) ^ (-2 * p)) (Set.Ioo 0 r) volume :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioo).mpr
      (Eventually.of_forall fun ρ hρ ↦ Real.rpow_nonneg (sub_pos.mpr (hρ.2.trans hr.2)).le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le]
    have hd : ∀ ρ ∈ uIcc 0 r,
        HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ (1 - 2 * p) / (1 - 2 * p)))
          ((1 - ρ) ^ (-2 * p)) ρ := fun ρ hρ ↦ by
      rw [uIcc_of_le hr.1.le] at hρ
      have h1mρ : 0 < 1 - ρ := sub_pos.mpr (hρ.2.trans_lt hr.2)
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ρ := by
        simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
      refine (((hlin.rpow_const (p := 1 - 2 * p) (Or.inl h1mρ.ne')).div_const
        (1 - 2 * p)).neg).congr_deriv ?_
      rw [show (1 - 2 * p) - 1 = -2 * p by ring]; field_simp [h1m2p.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1.le).mpr
        (hcont.integrableOn_compact isCompact_Icc))]
    simp only [sub_zero, Real.one_rpow, sub_neg_eq_add]
    have hdiv_nn : 0 ≤ (1 - r) ^ (1 - 2 * p) / (1 - 2 * p) :=
      div_nonneg (Real.rpow_nonneg (by linarith [hr.2]) _) h1m2p.le
    linarith
  have hg_bound :
      ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ) ≤
        ENNReal.ofReal (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p)) :=
    calc
      ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (diskMaxModulus f ρ ^ p / ρ)
        ≤ ∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (g_up ρ) :=
          setLIntegral_mono' measurableSet_Ioo hpt
      _ = ∫⁻ ρ in Set.Ioo (0 : ℝ) r,
            (ENNReal.ofReal (2 ^ (2 * p)) * ENNReal.ofReal (ρ ^ (p - 1)) +
              ENNReal.ofReal (2 ^ (1 - p)) * ENNReal.ofReal ((1 - ρ) ^ (-2 * p))) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
          have h1 : 0 ≤ 2 ^ (2 * p) * ρ ^ (p - 1) := by have := hρ.1; positivity
          have h2 : 0 ≤ 2 ^ (1 - p) * (1 - ρ) ^ (-2 * p) := by
            have : 0 < 1 - ρ := sub_pos.mpr (hρ.2.trans hr.2); positivity
          dsimp [g_up]
          rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 ^ (2 * p)) *
              (∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal (ρ ^ (p - 1))) +
            ENNReal.ofReal (2 ^ (1 - p)) *
              (∫⁻ ρ in Set.Ioo (0 : ℝ) r, ENNReal.ofReal ((1 - ρ) ^ (-2 * p))) := by
          have hm1 : Measurable (fun ρ : ℝ ↦
              ENNReal.ofReal (2 ^ (2 * p)) * ENNReal.ofReal (ρ ^ (p - 1))) :=
            measurable_const.mul (measurable_id.pow_const _).ennreal_ofReal
          rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ (2 * p)) * ENNReal.ofReal (1 / p) +
            ENNReal.ofReal (2 ^ (1 - p)) * ENNReal.ofReal (1 / (1 - 2 * p)) :=
          add_le_add (mul_le_mul_right hint1 _) (mul_le_mul_right hint2 _)
      _ = ENNReal.ofReal (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  calc
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ₑ ^ p
      = ENNReal.ofReal (2 * Real.pi) * diskIntegralMeanPow f p r :=
        (two_pi_mul_diskIntegralMeanPow f p r).symm
    _ ≤ ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal p *
            ENNReal.ofReal (2 ^ (2 * p) / p + 2 ^ (1 - p) / (1 - 2 * p))) :=
        mul_le_mul_right (hpw.trans (mul_le_mul_right hg_bound _)) _
    _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul Real.two_pi_pos.le]
        dsimp [C]; congr 1; ring

/-- **Prawitz's Theorem (1927):** every analytic univalent function on `Metric.ball (0 : ℂ) 1`
belongs to $H^p(\mathbb{D})$ (`Complex.InHardySpace p f`) for all $0 < p < 1 / 2$. -/
theorem inHardySpace_of_differentiableOn_injOn {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : InHardySpace p f := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv f 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj h0
  let g : ℂ → ℂ := fun z ↦ (f z - f 0) / deriv f 0
  have hg : IsSchlicht g := by
    refine isSchlicht_iff.mpr ⟨(hf.sub (differentiableOn_const (f 0))).div_const (deriv f 0),
      fun z₁ hz₁ z₂ hz₂ heq ↦
        hinj hz₁ hz₂ (sub_left_inj.mp ((div_left_inj₀ hd0).mp heq)),
      by simp [g], ?_⟩
    have hd := ((hf.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.sub_const
      (f 0)).div_const (deriv f 0)
    rw [hd.deriv, div_self hd0]
  have hfeq : f = fun z ↦ deriv f 0 * g z + f 0 := by
    ext z; dsimp [g]; rw [mul_div_cancel₀ _ hd0, sub_add_cancel]
  rw [hfeq]
  exact ((inHardySpace_of_isSchlicht hg hp0 hp).const_mul (deriv f 0)).add_const (f 0)

/-- Positive witness for Prawitz's theorem: the Koebe function belongs to `InHardySpace p` for
every `0 < p < 1 / 2`. -/
theorem inHardySpace_koebeFun {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    InHardySpace p koebeFun :=
  inHardySpace_of_isSchlicht isSchlicht_koebeFun hp0 hp

end Complex
