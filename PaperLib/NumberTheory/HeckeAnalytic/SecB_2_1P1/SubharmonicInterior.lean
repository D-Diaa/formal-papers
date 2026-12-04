module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P1.HalfPlaneHardy

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Subharmonic Interior Pointwise Bounds on `H^p(ℂ_{<a})` for All `p > 0`

This module establishes the subharmonic circular and area mean-value inequalities for `‖f z‖ ^ p`
for any holomorphic function `f : ℂ → ℂ` and any real exponent `p > 0` (including the
non-locally-convex regime `0 < p < 1`), deriving the sharp interior pointwise evaluation bound
on the left half-plane Hardy space `Complex.LeftHalfPlaneHardySpace a p`
(following Duren, *Theory of H^p Spaces*, Chapter 11):

* `Complex.LeftHalfPlaneHardySpace.norm_apply_le_of_pos`:
  `‖Φ z‖ ≤ (4 / (π * (a - z.re))) ^ (1 / p) * (leftHalfPlaneHardyENorm a p Φ).toReal`
  for every `p > 0`, `Φ : LeftHalfPlaneHardySpace a p`, and `z ∈ leftHalfPlane a`.
* `Complex.LeftHalfPlaneHardySpace.eLpNorm_vertical_le_ofReal_toReal`:
  `eLpNorm (fun y : ℝ ↦ Φ (σ + i y)) (ENNReal.ofReal p) volume ≤`
  `ENNReal.ofReal (leftHalfPlaneHardyENorm a p Φ).toReal` for every `σ < a`.

## Source correspondence

Standalone reusable `H^p(ℂ_{<a})` (`p > 0`) subharmonic interior evaluation bound.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

namespace LeftHalfPlaneHardySpace

variable {a p : ℝ}

private lemma lintegral_enorm_rpow_le_of_eLpNorm_le' {f : ℝ → ℂ} {C : ℝ≥0∞}
    (hp : 0 < p) (hf : Continuous f) (hbd : eLpNorm f (ENNReal.ofReal p) volume ≤ C) :
    ∫⁻ y : ℝ, ‖f y‖ₑ ^ p ≤ C ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp.le] at hbd
  calc ∫⁻ y : ℝ, ‖f y‖ₑ ^ p
      = ((∫⁻ y : ℝ, ‖f y‖ₑ ^ p) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ C ^ p := ENNReal.rpow_le_rpow hbd hp.le

/-- Circular mean subharmonicity for `‖f z‖ ^ p` (`p > 0`) on any circle of radius `0 < ρ < R`
inside `closedBall z R` where `f : ℂ → ℂ` is holomorphic:
`‖f z‖ ^ p ≤ (2 * π)⁻¹ * ∫ θ in 0..2π, ‖f (circleMap z ρ θ)‖ ^ p`. -/
private lemma norm_rpow_le_inv_two_pi_circleIntegral {f : ℂ → ℂ} {z : ℂ} {ρ R : ℝ}
    (hp : 0 < p) (hρ : 0 < ρ) (hρR : ρ < R) (hf : DifferentiableOn ℂ f (closedBall z R)) :
    ‖f z‖ ^ p ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z ρ θ)‖ ^ p := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let F : ℂ → ℂ := fun w ↦ f (z + (ρ : ℂ) * w)
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) (R / ρ)) := by
    refine hf.comp ((differentiable_const z).add
      ((differentiable_const (ρ : ℂ)).mul differentiable_id)).differentiableOn fun w hw ↦ ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    have hwR : ‖w‖ < R / ρ := by simpa [mem_ball] using hw
    exact ((mul_lt_mul_of_pos_left hwR hρ).trans_eq (mul_div_cancel₀ R hρ.ne')).le
  have hsub := PolydiscHardyCore.norm_rpow_le_poissonIntegral_of_differentiableOn (H := ℂ)
    ((one_lt_div hρ).mpr hρR) hF_diff hp le_rfl zero_lt_one (0 : AddCircle (1 : ℝ))
  have hF0 : F ((0 : ℝ) * PolydiscHardyCore.circleChar (0 : AddCircle (1 : ℝ))) = f z := by
    simp [F]
  rw [hF0] at hsub
  refine hsub.trans_eq ?_
  have hP0 : ∀ ψ : AddCircle (1 : ℝ),
      PolydiscHardyCore.poissonKernel 0 ((0 : AddCircle (1 : ℝ)) - ψ) = 1 := fun ψ ↦ by
    rw [PolydiscHardyCore.poissonKernel_def]
    simp
  simp_rw [hP0, one_mul]
  rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
  simp only [inv_one, one_smul]
  have hcomp : ∀ t : ℝ,
      ‖F (PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ)))‖ ^ p =
      ‖f (circleMap z ρ (2 * Real.pi * t))‖ ^ p := fun t ↦ by
    dsimp [F]
    rw [PolydiscHardyCore.circleChar_coe_real, circleMap]
    congr 3
    rw [show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by
      push_cast; ring, mul_comm (ρ : ℂ)]
  simp_rw [hcomp]
  simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ ‖f (circleMap z ρ θ)‖ ^ p)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := 2 * Real.pi) Real.two_pi_pos.ne'

/-- Subharmonic area mean-value inequality for `‖f z‖ ^ p` (`p > 0`):
`Real.pi * R ^ 2 * ‖f z‖ ^ p ≤ ∫ w in ball z R, ‖f w‖ ^ p`. -/
private lemma pi_mul_sq_mul_norm_rpow_le_ball_integral {f : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hp : 0 < p) (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall z R)) :
    Real.pi * R ^ 2 * ‖f z‖ ^ p ≤ ∫ w in ball z R, ‖f w‖ ^ p := by
  let g : ℂ → ℝ := fun w ↦ ‖f (z + w)‖ ^ p
  have hg_cont : ContinuousOn g (closedBall 0 R) := by
    refine (hf.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      fun w hw ↦ ?_).norm.rpow_const fun _ _ ↦ Or.inr hp.le
    simpa [mem_closedBall, dist_eq_norm] using hw
  have hshift : ∫ w in ball z R, ‖f w‖ ^ p = ∫ w in ball 0 R, g w := by
    have hmp := measurePreserving_add_left (volume : Measure ℂ) z
    have hemb : MeasurableEmbedding (fun w : ℂ ↦ z + w) := measurableEmbedding_addLeft z
    have hpre : (fun w : ℂ ↦ z + w) ⁻¹' ball z R = ball 0 R := by
      ext w; simp [mem_ball, dist_eq_norm]
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb hemb (fun w ↦ ‖f w‖ ^ p) (ball z R)).symm
  rw [hshift]
  have hpol : ∫ w in ball 0 R, g w =
      ∫ ρ in (0 : ℝ)..R, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 ρ θ) := by
    have h0 := (Complex.integral_comp_polarCoord_symm
      (fun w : ℂ ↦ (ball (0 : ℂ) R).indicator g w)).symm
    have hball_eq : ∫ w in ball 0 R, g w =
        ∫ w : ℂ, (ball (0 : ℂ) R).indicator g w :=
      (integral_indicator measurableSet_ball).symm
    rw [hball_eq, h0, polarCoord_target]
    have hset : ∫ p0 : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p0.1 • (ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p0) =
        ∫ ρ in Ioo (0 : ℝ) R, ∫ θ in (-Real.pi)..Real.pi, ρ * g (circleMap 0 ρ θ) := by
      have hsub_eq : Set.EqOn
          (fun p0 : ℝ × ℝ ↦ p0.1 • (ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p0))
          ((Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun p0 : ℝ × ℝ ↦ p0.1 * g (circleMap 0 p0.1 p0.2)))
          (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
        intro ⟨ρ, θ⟩ ⟨hρ0, hθ⟩
        have hnorm_p : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
          simp [abs_of_pos hρ0]
        have hcm : Complex.polarCoord.symm (ρ, θ) = circleMap 0 ρ θ := by
          simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
        by_cases hρR : ρ < R
        · have hm1 : (ρ, θ) ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρR⟩, hθ⟩
          have hm2 : Complex.polarCoord.symm (ρ, θ) ∈ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff, hnorm_p]; exact hρR
          dsimp only
          rw [Set.indicator_of_mem hm2, Set.indicator_of_mem hm1, hcm, smul_eq_mul]
        · have hm1 : (ρ, θ) ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hρR h.1.2
          have hm2 : Complex.polarCoord.symm (ρ, θ) ∉ ball (0 : ℂ) R := by
            rw [mem_ball_zero_iff, hnorm_p]; exact hρR
          dsimp only
          rw [Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm1, smul_zero]
      rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hsub_eq,
        integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
        Measure.restrict_restrict_of_subset (Set.prod_mono Ioo_subset_Ioi_self le_rfl)]
      have hv : (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) =
          (volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
        (Measure.prod_restrict _ _).symm
      rw [hv]
      have hint_p : Integrable (fun p0 : ℝ × ℝ ↦ p0.1 * g (circleMap 0 p0.1 p0.2))
          ((volume.restrict (Ioo (0 : ℝ) R)).prod
            (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
        have hcont_p : ContinuousOn (fun p0 : ℝ × ℝ ↦ p0.1 * g (circleMap 0 p0.1 p0.2))
            (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) := by
          refine continuousOn_fst.mul (hg_cont.comp (by unfold circleMap; fun_prop) fun p0 hp0 ↦ ?_)
          rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hp0.1.1]
          exact hp0.1.2
        have hcomp : IsCompact (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) :=
          isCompact_Icc.prod isCompact_Icc
        have hint_cc : IntegrableOn (fun p0 : ℝ × ℝ ↦ p0.1 * g (circleMap 0 p0.1 p0.2))
            (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) volume :=
          hcont_p.integrableOn_compact hcomp
        have hint_oo : IntegrableOn (fun p0 : ℝ × ℝ ↦ p0.1 * g (circleMap 0 p0.1 p0.2))
            (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) volume :=
          hint_cc.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        simpa [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using hint_oo
      rw [MeasureTheory.integral_prod _ hint_p]
      refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    rw [hset, intervalIntegral.integral_of_le hR.le, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun ρ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_eq_mul_left_iff.mpr (Or.inl ?_)
    have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 ρ θ)) (2 * Real.pi) := fun θ ↦ by
      dsimp [g]; rw [periodic_circleMap 0 ρ θ]
    simpa [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [hpol]
  have h1 : IntervalIntegrable (fun ρ : ℝ ↦ (2 * Real.pi * ‖f z‖ ^ p) * ρ) volume 0 R :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 R
  have h2 : IntervalIntegrable
      (fun ρ : ℝ ↦ ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 ρ θ)) volume 0 R := by
    have hc_on : ContinuousOn
        (fun ρ : ℝ ↦ ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 ρ θ)) (Icc 0 R) := by
      refine continuousOn_id.mul ?_
      have hcont_sub : Continuous (fun p0 : Icc (0 : ℝ) R × ℝ ↦ g (circleMap 0 p0.1.1 p0.2)) := by
        refine hg_cont.comp_continuous (by unfold circleMap; fun_prop) fun p0 ↦ ?_
        rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg p0.1.2.1]
        exact p0.1.2.2
      exact continuousOn_iff_continuous_domRestrict.mpr
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hcont_sub 0 (2 * Real.pi))
    exact hc_on.intervalIntegrable_of_Icc hR.le
  have hmono : ∫ ρ in (0 : ℝ)..R, (2 * Real.pi * ‖f z‖ ^ p) * ρ ≤
      ∫ ρ in (0 : ℝ)..R, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 ρ θ) := by
    rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on (h1.1.mono_set Ioo_subset_Ioc_self)
      (h2.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun ρ hρ ↦ ?_
    have hsub_ρ := norm_rpow_le_inv_two_pi_circleIntegral hp hρ.1 hρ.2 hf
    have hrew : (fun θ : ℝ ↦ g (circleMap 0 ρ θ)) = fun θ : ℝ ↦ ‖f (circleMap z ρ θ)‖ ^ p := by
      ext θ; dsimp [g]; congr 3; simp [circleMap]
    rw [hrew]
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    have hmul2 : 2 * Real.pi * ‖f z‖ ^ p ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z ρ θ)‖ ^ p := by
      have := mul_le_mul_of_nonneg_left hsub_ρ h2pi_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul] at this
    calc (2 * Real.pi * ‖f z‖ ^ p) * ρ
        ≤ (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z ρ θ)‖ ^ p) * ρ :=
          mul_le_mul_of_nonneg_right hmul2 hρ.1.le
      _ = ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap z ρ θ)‖ ^ p := mul_comm _ _
  have hint_ρ : ∫ ρ in (0 : ℝ)..R, (2 * Real.pi * ‖f z‖ ^ p) * ρ =
      Real.pi * R ^ 2 * ‖f z‖ ^ p := by
    have hid : ∫ ρ in (0 : ℝ)..R, ρ = R ^ 2 / 2 := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable 0 R)]
      ring
    rw [intervalIntegral.integral_const_mul, hid]
    ring
  exact hint_ρ ▸ hmono

/-- **General `p > 0` interior pointwise evaluation estimate in `H^p(ℂ_{<a})`**:
for every `p > 0` (`[Fact (0 < p)]`), `Φ : LeftHalfPlaneHardySpace a p`, and `z ∈ leftHalfPlane a`,
`‖Φ z‖ ≤ (4 / (π * (a - z.re))) ^ (1 / p) * (leftHalfPlaneHardyENorm a p Φ).toReal`. -/
theorem norm_apply_le_of_pos [hp : Fact (0 < p)] (Φ : LeftHalfPlaneHardySpace a p) {z : ℂ}
    (hz : z ∈ leftHalfPlane a) :
    ‖Φ z‖ ≤ (4 / (Real.pi * (a - z.re))) ^ (1 / p) * (leftHalfPlaneHardyENorm a p Φ).toReal := by
  have hp_pos : 0 < p := hp.out
  have ha_pos : 0 < a - z.re := sub_pos.mpr hz
  let r : ℝ := (a - z.re) / 2
  have hr_pos : 0 < r := half_pos ha_pos
  have hball : closedBall z r ⊆ leftHalfPlane a := fun w hw ↦ by
    have hre : w.re - z.re ≤ r := (le_abs_self _).trans <| by
      simpa [sub_re] using (abs_re_le_norm (w - z)).trans (by simpa [dist_eq_norm] using hw)
    change w.re < a
    linarith [show z.re + r < a by dsimp [r]; linarith]
  have harea :=
    pi_mul_sq_mul_norm_rpow_le_ball_integral hp_pos hr_pos (Φ.differentiableOn.mono hball)
  let I0 := Ioo (z.re - r) (z.re + r)
  have hball_sub : ball z r ⊆ I0 ×ℂ univ := fun w hw ↦ by
    have hre : |w.re - z.re| < r :=
      (abs_re_le_norm (w - z)).trans_lt (by simpa [dist_eq_norm] using hw)
    exact ⟨⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩, mem_univ _⟩
  have hswap := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun q : ℝ × ℝ ↦ ‖Φ ((q.1 : ℂ) + (q.2 : ℂ) * I)‖ₑ ^ p) (I0 ×ˢ univ)
  have hpre : Complex.measurableEquivRealProd ⁻¹' (I0 ×ˢ univ) = I0 ×ℂ univ := by
    ext w; simp [Complex.reProdIm]
  have heq_pre : (fun w : ℂ ↦ ‖Φ (((Complex.measurableEquivRealProd w).1 : ℂ) +
      ((Complex.measurableEquivRealProd w).2 : ℂ) * I)‖ₑ ^ p) =
      fun w : ℂ ↦ ‖Φ w‖ₑ ^ p := by ext w; simp [Complex.re_add_im]
  rw [hpre, heq_pre] at hswap
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ Φ ((q.1 : ℂ) + (q.2 : ℂ) * I)) (I0 ×ˢ univ) := by
    refine Φ.continuousOn.comp ((continuous_ofReal.comp continuous_fst).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn fun q hq ↦ ?_
    change ((q.1 : ℂ) + (q.2 : ℂ) * I).re < a
    have hq1 : q.1 < z.re + r := hq.1.2
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    linarith [show z.re + r < a by dsimp [r]; linarith]
  have hg_meas : AEMeasurable (fun q : ℝ × ℝ ↦ ‖Φ ((q.1 : ℂ) + (q.2 : ℂ) * I)‖ₑ ^ p)
      ((volume.restrict I0).prod volume) := by
    refine ENNReal.continuous_rpow_const.measurable.comp_aemeasurable ?_
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hcont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)).eNorm
  have hton : ∫⁻ q : ℝ × ℝ in I0 ×ˢ univ, ‖Φ ((q.1 : ℂ) + (q.2 : ℂ) * I)‖ₑ ^ p =
      ∫⁻ x in I0, ∫⁻ y : ℝ, ‖Φ ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p := by
    have hprod : (volume.restrict (I0 ×ˢ univ) : Measure (ℝ × ℝ)) =
        (volume.restrict I0).prod volume :=
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) I0).symm
    rw [hprod, lintegral_prod _ hg_meas]
  have hset : ∫⁻ x in I0, ∫⁻ y : ℝ, ‖Φ ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p ≤
      ENNReal.ofReal (2 * r) * leftHalfPlaneHardyENorm a p Φ ^ p := by
    calc ∫⁻ x in I0, ∫⁻ y : ℝ, ‖Φ ((x : ℂ) + (y : ℂ) * I)‖ₑ ^ p
        ≤ ∫⁻ _ in I0, leftHalfPlaneHardyENorm a p Φ ^ p :=
          setLIntegral_mono_ae aemeasurable_const
            (ae_of_all _ fun x hx ↦ by
              have hx2 : x < z.re + r := hx.2
              have hxa : x < a := by dsimp [r] at hx2; linarith
              exact lintegral_enorm_rpow_le_of_eLpNorm_le' hp_pos (Φ.continuous_vertical hxa)
                (eLpNorm_vertical_le_leftHalfPlaneHardyENorm hxa))
      _ = ENNReal.ofReal (2 * r) * leftHalfPlaneHardyENorm a p Φ ^ p := by
          rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; ring_nf
  have htot := (lintegral_mono_set hball_sub).trans (hswap.trans_le (hton.trans_le hset))
  have hint_eq : ENNReal.ofReal (∫ w in ball z r, ‖Φ w‖ ^ p) =
      ∫⁻ w in ball z r, ‖Φ w‖ₑ ^ p := by
    have hint_f : IntegrableOn (fun w : ℂ ↦ ‖Φ w‖ ^ p) (ball z r) volume :=
      (((Φ.continuousOn.mono hball).norm.rpow_const fun _ _ ↦
        Or.inr hp_pos.le).integrableOn_compact (isCompact_closedBall z r)).mono_set
        ball_subset_closedBall
    rw [ofReal_integral_eq_lintegral_ofReal hint_f
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun w ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hfin_rhs : ENNReal.ofReal (2 * r) * leftHalfPlaneHardyENorm a p Φ ^ p ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp_pos.le Φ.enorm_ne_top)
  have hreal_bound : ∫ w in ball z r, ‖Φ w‖ ^ p ≤
      (2 * r) * (leftHalfPlaneHardyENorm a p Φ).toReal ^ p := by
    have h1 := ENNReal.toReal_mono hfin_rhs (hint_eq ▸ htot)
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← ENNReal.toReal_rpow] at h1
  have hpir : 0 < Real.pi * r ^ 2 := by positivity
  have hrpow_z : ‖Φ z‖ ^ p ≤
      (4 / (Real.pi * (a - z.re))) * (leftHalfPlaneHardyENorm a p Φ).toReal ^ p := by
    have hdiv := (le_div_iff₀' hpir).mpr (harea.trans hreal_bound)
    refine hdiv.trans_eq ?_
    dsimp [r]
    field_simp [Real.pi_ne_zero, ha_pos.ne']
    ring
  calc ‖Φ z‖ = (‖Φ z‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ ((4 / (Real.pi * (a - z.re))) * (leftHalfPlaneHardyENorm a p Φ).toReal ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hrpow_z (by positivity)
    _ = (4 / (Real.pi * (a - z.re))) ^ (1 / p) * (leftHalfPlaneHardyENorm a p Φ).toReal := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
          ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Every vertical slice `L^p` norm on `Re s = σ < a` is bounded by
`ENNReal.ofReal (leftHalfPlaneHardyENorm a p Φ).toReal`. -/
theorem eLpNorm_vertical_le_ofReal_toReal (Φ : LeftHalfPlaneHardySpace a p) {σ : ℝ} (hσ : σ < a) :
    eLpNorm (fun y : ℝ ↦ Φ ((σ : ℂ) + (y : ℂ) * I)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (leftHalfPlaneHardyENorm a p Φ).toReal := by
  rw [ENNReal.ofReal_toReal Φ.enorm_ne_top]
  exact eLpNorm_vertical_le_leftHalfPlaneHardyENorm hσ

end LeftHalfPlaneHardySpace

end Complex
