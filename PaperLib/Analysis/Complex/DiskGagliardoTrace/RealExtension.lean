/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskGagliardoTrace.PoissonGradient

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import PaperLib.Analysis.Complex.CircleFractionalSobolev.PoissonSemigroup

/-!
# Real $W^{1,p}(\mathbb{D}; \mathbb{R})$ Poisson Trace Extension for $1 < p < \infty$

Quantitative `L^p(𝔻; ℝ)` and `W^{1,p}(𝔻; ℝ)` Poisson extension estimates on the planar unit
disk `𝔻 = Metric.ball (0 : ℂ) 1` for continuous `W^{1 - 1/p, p}(𝕋_{2π}; ℝ)` boundary data.

## Main definitions

* `PaperLib.Complex.dgtGradConst`: explicit Sobolev gradient constant
  `C_p = 48^p / (16π) + (3π / 2)^p * (2(2p - 1))^(p - 1) * (2 + 1 / p)`.

## Main results

* `PaperLib.Complex.lintegral_enorm_rpow_diskPoissonIntegral_le`,
  `PaperLib.Complex.memLp_diskPoissonIntegral_ball`,
  `PaperLib.Complex.integral_norm_rpow_diskPoissonIntegral_le`: quantitative `L^p(𝔻; ℝ)`
  Poisson integral estimates.
* `PaperLib.Complex.lintegral_enorm_rpow_diskPoissonGrad_le`,
  `PaperLib.Complex.memLp_diskPoissonGrad_ball`,
  `PaperLib.Complex.integral_norm_rpow_diskPoissonGrad_le`,
  `PaperLib.Complex.integral_opNorm_fderiv_rpow_diskPoissonIntegral_le`: quantitative `L^p(𝔻)`
  gradient and Fréchet-derivative estimates.
* `PaperLib.Complex.hasWeakFDerivOn_diskPoissonIntegral`,
  `PaperLib.Complex.exists_w1p_diskPoissonIntegral`: weak gradient and `TauCeti.W1p`
  realization of `diskPoissonIntegral f` on `𝔻`.

## References

* E. Gagliardo, "Caratterizzazioni delle tracce sulla frontiera relative ad alcune classi di
  funzioni in $n$ variabili", *Rend. Sem. Mat. Univ. Padova* **27** (1957), 284–305.
* E. Di Nezza, G. Palatucci, and E. Valdinoci, "Hitchhiker's guide to the fractional Sobolev
  spaces", *Bull. Sci. Math.* **136** (2012), no. 5, 521–573,
  DOI `10.1016/j.bulsci.2011.12.004`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  Chapter 2 & Chapter 5, ISBN 978-0-8218-4974-3.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003,
  ISBN 978-0-12-044143-3.
-/

public section

open MeasureTheory InnerProductSpace Metric _root_.AddCircle Topology
open scoped ENNReal NNReal Real

namespace PaperLib.Complex

local instance instFactTwoPiPosDGTExt : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

/-! ### Part 6: Quantitative $W^{1,p}(\mathbb{D}; \mathbb{R})$ Extension for Real Boundary Data -/

section RealExtension

/-- Explicit Sobolev gradient extension constant for `1 < p < ∞`:
`C_p = 48^p / (16π) + (3π / 2)^p * (2(2p - 1))^(p - 1) * (2 + 1 / p)`. -/
def dgtGradConst (p : ℝ) : ℝ :=
  48 ^ p / (16 * Real.pi) +
    (3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) * (2 + 1 / p)

/-- Definitional formula for `PaperLib.Complex.dgtGradConst`. -/
theorem dgtGradConst_def (p : ℝ) :
    dgtGradConst p =
      48 ^ p / (16 * Real.pi) +
        (3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) * (2 + 1 / p) := by
  unfold dgtGradConst; rfl

/-- Strict positivity of `PaperLib.Complex.dgtGradConst` for `1 < p`. -/
theorem dgtGradConst_pos {p : ℝ} (hp : 1 < p) : 0 < dgtGradConst p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : 0 < 48 ^ p / (16 * Real.pi) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)
  have h2 : 0 < (3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) * (2 + 1 / p) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos (by linarith) _)) (by positivity)
  rw [dgtGradConst_def]
  exact add_pos h1 h2

private lemma continuousOn_eNorm_rpow {F : Type*} [NormedAddCommGroup F] {p : ℝ} (hp : 0 < p)
    {u : ℂ → F} {s : Set ℂ} (hu : ContinuousOn u s) :
    ContinuousOn (fun z ↦ ‖u z‖ₑ ^ p) s := by
  have hc : ContinuousOn (fun z ↦ ENNReal.ofReal (‖u z‖ ^ p)) s :=
    ENNReal.continuous_ofReal.comp_continuousOn ((hu.norm).rpow_const fun _ _ ↦ Or.inr hp.le)
  refine hc.congr fun z _ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private lemma lintegral_ball_eq_polar_addCircle {g : ℂ → ℝ≥0∞}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, g z =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ : AddCircle (2 * Real.pi), g ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) := by
  let G : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) 1).indicator g
  have hpolar := _root_.Complex.lintegral_comp_polarCoord_symm G
  rw [lintegral_indicator isOpen_ball.measurableSet] at hpolar
  have hsymm_eq : ∀ p : ℝ × ℝ,
      _root_.Complex.polarCoord.symm p =
        (p.1 : ℂ) * _root_.Complex.exp ((p.2 : ℂ) * _root_.Complex.I) := fun p ↦ by
    rw [_root_.Complex.polarCoord_symm_apply, _root_.Complex.exp_mul_I]
    simp
  have hprod_eq : (∫⁻ p in _root_.Complex.polarCoord.target,
        ENNReal.ofReal p.1 • G (_root_.Complex.polarCoord.symm p)) =
      ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * g (_root_.Complex.polarCoord.symm p) := by
    rw [_root_.Complex.polarCoord_target, ← lintegral_indicator
        (isOpen_Ioi.prod isOpen_Ioo).measurableSet,
      ← lintegral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
    refine lintegral_congr fun p ↦ ?_
    by_cases hθ : p.2 ∈ Set.Ioo (-Real.pi) Real.pi
    · by_cases hr0 : 0 < p.1
      · have hpt : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hr0, hθ⟩
        rw [Set.indicator_of_mem hpt]; dsimp [G]
        have hmb : _root_.Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1 ↔ p.1 < 1 := by
          rw [mem_ball_zero_iff, _root_.Complex.norm_polarCoord_symm, abs_of_pos hr0]
        by_cases hr1 : p.1 < 1
        · have hp2 : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr0, hr1⟩, hθ⟩
          rw [Set.indicator_of_mem (hmb.mpr hr1), Set.indicator_of_mem hp2]
        · have hp2 : p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hr1 h.1.2
          rw [Set.indicator_of_notMem (mt hmb.mp hr1), Set.indicator_of_notMem hp2]
          simp
      · have h1 : p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hr0 h.1
        have h2 : p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hr0 h.1.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hθ h.2
      have h2 : p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hθ h.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hvol_prod : (volume : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  have hc_symm : Continuous fun p : ℝ × ℝ ↦ _root_.Complex.polarCoord.symm p := by
    simp_rw [hsymm_eq]; fun_prop
  have hmeas_integrand : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (_root_.Complex.polarCoord.symm p))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict (Set.Ioo (0 : ℝ) 1) (Set.Ioo (-Real.pi) Real.pi)]
    have hc_g : ContinuousOn (fun p : ℝ × ℝ ↦ g (_root_.Complex.polarCoord.symm p))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      hg.comp hc_symm.continuousOn fun p hp ↦ by
        rw [mem_ball_zero_iff, _root_.Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
        exact hp.1.2
    have hm1 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1)
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
      (ENNReal.continuous_ofReal.comp continuous_fst).aemeasurable
    have hm2 : AEMeasurable (fun p : ℝ × ℝ ↦ g (_root_.Complex.polarCoord.symm p))
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)) :=
      hc_g.aemeasurable (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    exact hm1.mul hm2
  refine hpolar.symm.trans (hprod_eq.trans ?_)
  rw [hvol_prod, ← Measure.prod_restrict (Set.Ioo (0 : ℝ) 1) (Set.Ioo (-Real.pi) Real.pi),
    MeasureTheory.lintegral_prod _ hmeas_integrand]
  refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun r hr ↦ ?_
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  calc ∫⁻ τ in Set.Ioo (-Real.pi) Real.pi, g (_root_.Complex.polarCoord.symm (r, τ))
      = ∫⁻ τ in Set.Ioo (-Real.pi) Real.pi,
          g ((r : ℂ) * (AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : ℂ)) := by
        refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun τ _ ↦ ?_
        rw [hsymm_eq, AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul,
          Circle.coe_exp, mul_comm]
    _ = ∫⁻ τ in Set.Ioc (-Real.pi) Real.pi,
          g ((r : ℂ) * (AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : ℂ)) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    _ = ∫⁻ θ : AddCircle (2 * Real.pi), g ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) := by
        have h_pre := AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi)
          (fun θ : AddCircle (2 * Real.pi) ↦ g ((r : ℂ) * (AddCircle.toCircle θ : ℂ)))
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h_pre
        exact h_pre

private lemma lintegral_Ioo_split_half (h : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, h r ≤
      (∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2), h r) + ∫⁻ r in Set.Ioo (1 / 2) 1, h r := by
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆
      Set.Ioo (0 : ℝ) (1 / 2) ∪ ({(1 / 2 : ℝ)} ∪ Set.Ioo (1 / 2) 1) := by
    intro r hr
    rcases lt_trichotomy r (1 / 2) with hlt | heq | hgt
    · exact Or.inl ⟨hr.1, hlt⟩
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr ⟨hgt, hr.2⟩)
  have h0 : ∫⁻ r in ({(1 / 2 : ℝ)} : Set ℝ), h r = 0 := by
    rw [Measure.restrict_eq_zero.mpr (by simp : (volume : Measure ℝ) {(1 / 2 : ℝ)} = 0),
      lintegral_zero_measure]
  calc ∫⁻ r in Set.Ioo (0 : ℝ) 1, h r
      ≤ ∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2) ∪ ({(1 / 2 : ℝ)} ∪ Set.Ioo (1 / 2) 1), h r :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2), h r) +
          ∫⁻ r in ({(1 / 2 : ℝ)} ∪ Set.Ioo (1 / 2) 1), h r := lintegral_union_le _ _ _
    _ ≤ (∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2), h r) +
          ((∫⁻ r in ({(1 / 2 : ℝ)} : Set ℝ), h r) + ∫⁻ r in Set.Ioo (1 / 2) 1, h r) :=
        add_le_add le_rfl (lintegral_union_le _ _ _)
    _ = (∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2), h r) + ∫⁻ r in Set.Ioo (1 / 2) 1, h r := by
        rw [h0, zero_add]

private lemma diskPoissonIntegral_polar_eq_circlePoissonConv
    (f : AddCircle (2 * Real.pi) → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (2 * Real.pi)) :
    diskPoissonIntegral f ((r : ℂ) * (AddCircle.toCircle θ : ℂ)) =
      _root_.Complex.circlePoissonConv r f θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H α =>
    have h_coe : ∀ s : ℝ, ((AddCircle.toCircle (s : AddCircle (2 * Real.pi)) : Circle) : ℂ) =
        _root_.Complex.exp ((s : ℂ) * _root_.Complex.I) := fun s ↦ by
      rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp,
        mul_comm]
    have hk_eq : ∀ s : ℝ,
        diskPoissonKernel r (α - s) =
          _root_.Complex.circlePoissonKernel r ((α : AddCircle (2 * Real.pi)) - s) := fun s ↦ by
      rw [← sub_zero (α - s), ← poissonKernel_zero_eq_diskPoissonKernel, _root_.poissonKernel_def,
        sub_zero, sub_zero, _root_.Complex.circlePoissonKernel_def, ← QuotientAddGroup.mk_sub,
        h_coe, _root_.Complex.ofReal_zero, zero_mul, _root_.Complex.exp_zero,
        norm_one, one_pow, _root_.Complex.norm_mul,
        _root_.Complex.norm_exp_ofReal_mul_I, mul_one, _root_.Complex.norm_real,
        Real.norm_eq_abs, sq_abs, norm_sub_rev]
    rw [h_coe α, diskPoissonIntegral_eq_intervalIntegral f hr0 hr1 α,
      _root_.Complex.circlePoissonConv_eq_sub, smul_eq_mul]
    congr 1
    simp_rw [smul_eq_mul]
    have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h_pre := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
      (fun φ : AddCircle (2 * Real.pi) ↦
        _root_.Complex.circlePoissonKernel r ((α : AddCircle (2 * Real.pi)) - φ) * f φ)
    rw [hpi] at h_pre
    rw [← h_pre]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hk_eq s, mul_comm (f _)]

/-- Quantitative `L^p(𝔻)` `ℝ≥0∞`-estimate for `diskPoissonIntegral f`:
`∫⁻ z in ball 0 1, ‖P[f](z)‖ₑ^p ≤ (1/2) * ∫⁻ θ, ‖f θ‖ₑ^p` for `1 ≤ p`. -/
theorem lintegral_enorm_rpow_diskPoissonIntegral_le {p : ℝ} (hp : 1 ≤ p)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖diskPoissonIntegral f z‖ₑ ^ p ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ θ : AddCircle (2 * Real.pi), ‖f θ‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc_enorm := continuousOn_eNorm_rpow hp0
    ((continuousOn_diskPoissonIntegral hf).mono Metric.ball_subset_closedBall)
  rw [lintegral_ball_eq_polar_addCircle hc_enorm]
  have hr_bound : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ θ : AddCircle (2 * Real.pi),
          ‖diskPoissonIntegral f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
        ∫⁻ θ : AddCircle (2 * Real.pi), ‖f θ‖ₑ ^ p := by
    intro r hr
    have h_eq : (fun θ : AddCircle (2 * Real.pi) ↦
          ‖diskPoissonIntegral f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p) =
        fun θ ↦ ‖_root_.Complex.circlePoissonConv r f θ‖ₑ ^ p := by
      ext θ; rw [diskPoissonIntegral_polar_eq_circlePoissonConv f hr.1.le hr.2 θ]
    rw [h_eq]
    have hf_lp : MemLp f (ENNReal.ofReal p) volume :=
      hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcon := _root_.Complex.eLpNorm_circlePoissonConv_le hp hr.1.le hr.2 hf_lp
    have hc_conv : Continuous (_root_.Complex.circlePoissonConv r f) :=
      _root_.Complex.continuous_circlePoissonConv hr.1.le hr.2
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 := MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top
      (hc_conv.aestronglyMeasurable (μ := (volume : Measure (AddCircle (2 * Real.pi)))))
    have h2 := MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top
      (hf.aestronglyMeasurable (μ := (volume : Measure (AddCircle (2 * Real.pi)))))
    have h_rpow := ENNReal.rpow_le_rpow hcon hp0.le
    rw [h1, h2] at h_rpow
    simp only [ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one] at h_rpow
    exact h_rpow
  have h_mono :
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
          ∫⁻ θ : AddCircle (2 * Real.pi),
            ‖diskPoissonIntegral f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
        ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * ∫⁻ θ : AddCircle (2 * Real.pi), ‖f θ‖ₑ ^ p := by
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
    exact mul_le_mul_of_nonneg_left (hr_bound r hr) (by positivity)
  refine h_mono.trans ?_
  rw [lintegral_mul_const _ ENNReal.continuous_ofReal.measurable]
  have hr_int : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioc 0 1) volume :=
      continuous_id.integrableOn_Ioc
    have hint_ii : IntervalIntegrable (fun r : ℝ ↦ r) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hr.1.le),
      ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦ r ^ 2 / 2)
        (f' := fun r : ℝ ↦ r) (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun r _ ↦ ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)) hint_ii]
    congr 1; norm_num
  rw [hr_int]

/-- `diskPoissonIntegral f` belongs to `L^p(𝔻; ℝ)` for `1 ≤ p` and `f ∈ C(𝕋_{2π}; ℝ)`. -/
theorem memLp_diskPoissonIntegral_ball {p : ℝ} (hp : 1 ≤ p)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    MemLp (diskPoissonIntegral f) (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have haesm : AEStronglyMeasurable (diskPoissonIntegral f)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    ((continuousOn_diskPoissonIntegral hf).mono Metric.ball_subset_closedBall).aestronglyMeasurable
      isOpen_ball.measurableSet
  change eLpNorm (diskPoissonIntegral f) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) < ⊤
  rw [← ENNReal.rpow_lt_top_iff_of_pos hp0,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top haesm,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one]
  have hf_lp : MemLp f (ENNReal.ofReal p) volume :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_lt : ∫⁻ θ : AddCircle (2 * Real.pi), ‖f θ‖ₑ ^ p < ⊤ := by
    have h1 := (ENNReal.rpow_lt_top_iff_of_pos hp0).mpr hf_lp.eLpNorm_lt_top
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top
        (hf.aestronglyMeasurable (μ := (volume : Measure (AddCircle (2 * Real.pi))))),
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one] at h1
  exact (lintegral_enorm_rpow_diskPoissonIntegral_le hp hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt)

/-- Quantitative `L^p(𝔻)` Bochner integral bounds for `diskPoissonIntegral f` (`1 < p < ∞`):
`∫_{𝔻} |P[f](z)|^p dA(z) ≤ (1/2) ∫_{𝕋_{2π}} |f|^p ≤ π ‖f‖_∞^p`. -/
theorem integral_norm_rpow_diskPoissonIntegral_le {p : ℝ} (hp : 1 < p)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    ∫ z in Metric.ball (0 : ℂ) 1, |diskPoissonIntegral f z| ^ p ≤
      (1 / 2 : ℝ) * ∫ θ : AddCircle (2 * Real.pi), |f θ| ^ p ∧
    (1 / 2 : ℝ) * ∫ θ : AddCircle (2 * Real.pi), |f θ| ^ p ≤
      Real.pi * ‖ContinuousMap.mk f hf‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmem_ball := memLp_diskPoissonIntegral_ball hp.le hf
  have hmem_circ : MemLp f (ENNReal.ofReal p) volume :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ball : Integrable (fun z : ℂ ↦ |diskPoissonIntegral f z| ^ p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hmem_ball.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hint_circ : Integrable (fun θ : AddCircle (2 * Real.pi) ↦ |f θ| ^ p) volume := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using hmem_circ.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have h1_enn := lintegral_enorm_rpow_diskPoissonIntegral_le hp.le hf
  have h_lhs :
      ENNReal.ofReal (∫ z in Metric.ball (0 : ℂ) 1, |diskPoissonIntegral f z| ^ p) =
        ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖diskPoissonIntegral f z‖ₑ ^ p := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_ball
      (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have h_rhs :
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ θ : AddCircle (2 * Real.pi), |f θ| ^ p) =
        ENNReal.ofReal (1 / 2) * ∫⁻ θ : AddCircle (2 * Real.pi), ‖f θ‖ₑ ^ p := by
    rw [ENNReal.ofReal_mul (by norm_num),
      ofReal_integral_eq_lintegral_ofReal hint_circ
        (Filter.Eventually.of_forall fun θ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1
    refine lintegral_congr fun θ ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hfirst :
      ∫ z in Metric.ball (0 : ℂ) 1, |diskPoissonIntegral f z| ^ p ≤
        (1 / 2 : ℝ) * ∫ θ : AddCircle (2 * Real.pi), |f θ| ^ p := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (integral_nonneg fun θ ↦ Real.rpow_nonneg (abs_nonneg _) _)), h_lhs, h_rhs]
    exact h1_enn
  have hsecond :
      (1 / 2 : ℝ) * ∫ θ : AddCircle (2 * Real.pi), |f θ| ^ p ≤
        Real.pi * ‖ContinuousMap.mk f hf‖ ^ p := by
    have hpt : ∀ θ : AddCircle (2 * Real.pi), |f θ| ^ p ≤ ‖ContinuousMap.mk f hf‖ ^ p :=
      fun θ ↦ Real.rpow_le_rpow (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using (ContinuousMap.mk f hf).norm_coe_le_norm θ) hp0.le
    have hint_le : ∫ θ : AddCircle (2 * Real.pi), |f θ| ^ p ≤
        ∫ _ : AddCircle (2 * Real.pi), ‖ContinuousMap.mk f hf‖ ^ p :=
      integral_mono hint_circ (integrable_const _) hpt
    have hconst_int : ∫ _ : AddCircle (2 * Real.pi), ‖ContinuousMap.mk f hf‖ ^ p =
        2 * Real.pi * ‖ContinuousMap.mk f hf‖ ^ p := by
      rw [integral_const, smul_eq_mul, measureReal_def, AddCircle.measure_univ,
        ENNReal.toReal_ofReal Real.two_pi_pos.le]
    rw [hconst_int] at hint_le
    nlinarith
  exact ⟨hfirst, hsecond⟩

private lemma lintegral_addCircle_sub_eq_add {f : AddCircle (2 * Real.pi) → ℝ} (p : ℝ)
    (t : AddCircle (2 * Real.pi)) :
    ∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p =
      ∫⁻ ξ : AddCircle (2 * Real.pi), ‖f (ξ + t) - f ξ‖ₑ ^ p := by
  rw [← lintegral_sub_right_eq_self (μ := (volume : Measure (AddCircle (2 * Real.pi))))
    (fun ξ ↦ ‖f (ξ + t) - f ξ‖ₑ ^ p) t]
  refine lintegral_congr fun θ ↦ ?_
  rw [sub_add_cancel, eNorm_sub_rev]

private lemma lintegral_diff_div_chord_eq_gagliardoCircleESeminorm
    {p : ℝ} (hp : 0 < p) {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    ∫⁻ t : AddCircle (2 * Real.pi),
        (∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p) *
          ENNReal.ofReal (‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p)) =
      _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f := by
  rw [_root_.Complex.gagliardoCircleESeminorm_eq_lintegral_diff (1 - 1 / p) p
    hf.aestronglyMeasurable]
  refine lintegral_congr fun t ↦ ?_
  rw [lintegral_addCircle_sub_eq_add p t]
  have hexp : 1 + (1 - 1 / p) * p = p := by field_simp; ring
  rw [hexp]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [ENNReal.zero_rpow_of_pos hp]
  · have hpos : 0 < ‖(AddCircle.toCircle t : ℂ) - 1‖ := by
      have h0 := (_root_.Complex.circleChordDist_eq_zero_iff t 0).not.mpr ht
      rw [_root_.Complex.circleChordDist_def] at h0
      simpa [norm_pos_iff] using h0
    rw [Real.rpow_neg hpos.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hpos _),
      ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm, ← div_eq_mul_inv]

private lemma norm_cartesianPoissonKernelGrad_polar_addCircle_le
    {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) (θ t : AddCircle (2 * Real.pi)) :
    ‖cartesianPoissonKernelGrad ((r : ℂ) * (AddCircle.toCircle θ : ℂ))
        (AddCircle.toCircle (θ - t) : ℂ)‖ ≤
      3 * Real.pi ^ 2 / ((1 - r) ^ 2 + ‖t‖ ^ 2) := by
  induction θ using QuotientAddGroup.induction_on with
  | H α =>
    induction t using QuotientAddGroup.induction_on with
    | H β =>
      have h_coe : ∀ s : ℝ, ((AddCircle.toCircle (s : AddCircle (2 * Real.pi)) : Circle) : ℂ) =
          _root_.Complex.exp ((s : ℂ) * _root_.Complex.I) := fun s ↦ by
        rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp,
          mul_comm]
      rw [← QuotientAddGroup.mk_sub, h_coe α, h_coe (α - β)]
      exact norm_cartesianPoissonKernelGrad_polar_le hr0 hr1 α β

private lemma continuous_cartesianPoissonKernelGrad_polar_addCircle
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : AddCircle (2 * Real.pi)) :
    Continuous fun t : AddCircle (2 * Real.pi) ↦
      ‖cartesianPoissonKernelGrad ((r : ℂ) * (AddCircle.toCircle θ : ℂ))
          (AddCircle.toCircle (θ - t) : ℂ)‖ := by
  have hz_c : Continuous fun _ : AddCircle (2 * Real.pi) ↦
      (r : ℂ) * (AddCircle.toCircle θ : ℂ) := continuous_const
  have hζ_c : Continuous fun t : AddCircle (2 * Real.pi) ↦
      (AddCircle.toCircle (θ - t) : ℂ) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_const.sub continuous_id))
  refine Continuous.norm ?_
  simp_rw [cartesianPoissonKernelGrad_def]
  refine Continuous.smul (Continuous.inv₀ ((hζ_c.sub hz_c).norm.pow 4) fun t ↦ ?_) ?_
  · apply pow_ne_zero 4
    have h1 : 0 < 1 - ‖(r : ℂ) * (AddCircle.toCircle θ : ℂ)‖ := by
      simp [abs_of_nonneg hr0, hr1]
    have h2 := norm_sub_norm_le (AddCircle.toCircle (θ - t) : ℂ)
      ((r : ℂ) * (AddCircle.toCircle θ : ℂ))
    rw [Circle.norm_coe] at h2
    exact (h1.trans_le h2).ne'
  · have hc1 : Continuous fun _ : AddCircle (2 * Real.pi) ↦
        (2 * (1 - ‖(r : ℂ) * (AddCircle.toCircle θ : ℂ)‖ ^ 2) : ℝ) := continuous_const
    have hc2 : Continuous fun t : AddCircle (2 * Real.pi) ↦
        2 * ‖(AddCircle.toCircle (θ - t) : ℂ) -
          (r : ℂ) * (AddCircle.toCircle θ : ℂ)‖ ^ 2 :=
      continuous_const.mul ((hζ_c.sub hz_c).norm.pow 2)
    exact (hc1.smul (hζ_c.sub hz_c)).sub (hc2.smul hz_c)

private lemma enorm_rpow_addCircle_diff_le_two_rpow {p : ℝ} (hp : 0 < p)
    {f : AddCircle (2 * Real.pi) → ℝ} (θ t : AddCircle (2 * Real.pi)) :
    ‖f (θ - t) - f θ‖ₑ ^ p ≤
      ENNReal.ofReal (2 ^ p) *
        (‖f (θ - t) - f θ‖ₑ ^ p * ENNReal.ofReal (‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [ENNReal.zero_rpow_of_pos hp]
  · have hpos : 0 < ‖(AddCircle.toCircle t : ℂ) - 1‖ := by
      have h0 := (_root_.Complex.circleChordDist_eq_zero_iff t 0).not.mpr ht
      rw [_root_.Complex.circleChordDist_def] at h0
      simpa [norm_pos_iff] using h0
    have hle2 : ‖(AddCircle.toCircle t : ℂ) - 1‖ ≤ 2 := by
      simpa [_root_.Complex.circleChordDist_def] using _root_.Complex.circleChordDist_le_two t 0
    have hmul_ge : 1 ≤ 2 ^ p * ‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p) := by
      rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hpos _)]
      exact Real.rpow_le_rpow hpos.le hle2 hp.le
    calc ‖f (θ - t) - f θ‖ₑ ^ p
        = 1 * ‖f (θ - t) - f θ‖ₑ ^ p := (one_mul _).symm
      _ ≤ ENNReal.ofReal (2 ^ p * ‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p)) *
            ‖f (θ - t) - f θ‖ₑ ^ p :=
          mul_le_mul_of_nonneg_right (by simpa using ENNReal.ofReal_le_ofReal hmul_ge)
            (by positivity)
      _ = ENNReal.ofReal (2 ^ p) *
            (‖f (θ - t) - f θ‖ₑ ^ p *
              ENNReal.ofReal (‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p))) := by
          rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- Quantitative `L^p(𝔻)` gradient `ℝ≥0∞`-estimate for `diskPoissonIntegral f` (`1 < p < ∞`):
`∫⁻ z in ball 0 1, ‖∇ P[f](z)‖ₑ^p ≤ C_p * [f]_{W^{1-1/p, p}(𝕋_{2π})}^p`. -/
theorem lintegral_enorm_rpow_diskPoissonGrad_le {p : ℝ} (hp : 1 < p)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖diskPoissonGrad f z‖ₑ ^ p ≤
      ENNReal.ofReal (dgtGradConst p) *
        _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  set γ : ℝ := (2 * p - 1) / (4 * p)
  have hc_grad : ContinuousOn (fun z : ℂ ↦ ‖diskPoissonGrad f z‖ₑ ^ p)
      (Metric.ball (0 : ℂ) 1) := by
    have hc_fd : ContinuousOn (fderiv ℝ (diskPoissonIntegral f)) (Metric.ball (0 : ℂ) 1) :=
      (contDiffOn_diskPoissonIntegral hf ⊤).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
    refine (continuousOn_eNorm_rpow hp0 hc_fd).congr fun z hz ↦ ?_
    congr 1
    rw [← ofReal_norm, ← ofReal_norm, norm_fderiv_diskPoissonIntegral hf hz]
  rw [lintegral_ball_eq_polar_addCircle hc_grad]
  refine (lintegral_Ioo_split_half _).trans ?_
  have h_inner_slice : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∫⁻ θ : AddCircle (2 * Real.pi),
          ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
        ENNReal.ofReal (48 ^ p / (2 * Real.pi)) *
          _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f := by
    intro r hr
    have h_pt : ∀ θ : AddCircle (2 * Real.pi),
        ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
          ENNReal.ofReal (24 ^ p / (2 * Real.pi)) *
            ∫⁻ t : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p := by
      intro θ
      have hz_norm : ‖(r : ℂ) * (AddCircle.toCircle θ : ℂ)‖ < 1 / 2 := by
        simpa [abs_of_pos hr.1] using hr.2
      have hz_ball : (r : ℂ) * (AddCircle.toCircle θ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]; exact hz_norm.trans (by norm_num)
      have h_le1 := norm_diskPoissonGrad_le_integral_addCircle hf hz_ball θ
      have h_cont : Continuous fun t : AddCircle (2 * Real.pi) ↦ |f (θ - t) - f θ| :=
        ((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).abs
      have hk_cont := continuous_cartesianPoissonKernelGrad_polar_addCircle hr.1.le
        (hr.2.trans (by norm_num)) θ
      have h_int1 : Integrable (fun t : AddCircle (2 * Real.pi) ↦
          ‖cartesianPoissonKernelGrad ((r : ℂ) * (AddCircle.toCircle θ : ℂ))
              (AddCircle.toCircle (θ - t) : ℂ)‖ * |f (θ - t) - f θ|) volume :=
        (hk_cont.mul h_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h_int2 : Integrable (fun t : AddCircle (2 * Real.pi) ↦ 24 * |f (θ - t) - f θ|)
          volume :=
        (continuous_const.mul h_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h_le2 : ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ ≤
          (24 / (2 * Real.pi)) * ∫ t : AddCircle (2 * Real.pi), |f (θ - t) - f θ| := by
        refine h_le1.trans ?_
        rw [div_eq_mul_inv, mul_comm (24 : ℝ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
        rw [← integral_const_mul 24]
        refine integral_mono h_int1 h_int2 fun t ↦ ?_
        have hζ_sp : (AddCircle.toCircle (θ - t) : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
          simp [Circle.norm_coe]
        exact mul_le_mul_of_nonneg_right
          (norm_cartesianPoissonKernelGrad_le_of_norm_lt_half hz_norm hζ_sp) (abs_nonneg _)
      have h_en :
          ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ≤
            ENNReal.ofReal (24 / (2 * Real.pi)) *
              ∫⁻ t : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ := by
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal h_le2).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal
            (h_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
        congr 1
        refine lintegral_congr fun t ↦ ?_
        rw [← ofReal_norm, Real.norm_eq_abs]
      have h_holder_meas : AEMeasurable
          (fun t : AddCircle (2 * Real.pi) ↦ ‖f (θ - t) - f θ‖ₑ) volume :=
        ((hf.comp (continuous_const.sub continuous_id)).sub
          continuous_const).measurable.eNorm.aemeasurable
      have h_holder := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (volume : Measure (AddCircle (2 * Real.pi))) hpq h_holder_meas
        (aemeasurable_const : AEMeasurable (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ≥0∞)) volume)
      have h_holder_p :
          (∫⁻ t : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ) ^ p ≤
            (∫⁻ t : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p) *
              (ENNReal.ofReal (2 * Real.pi)) ^ (p - 1) := by
        have h_pow := ENNReal.rpow_le_rpow (by simpa using h_holder) hp0.le
        have h1q : q⁻¹ * p = p - 1 := by simp only [q]; field_simp
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one, h1q] at h_pow
        simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using h_pow
      calc ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p
          ≤ (ENNReal.ofReal (24 / (2 * Real.pi)) *
              ∫⁻ t : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ) ^ p :=
            ENNReal.rpow_le_rpow h_en hp0.le
        _ = ENNReal.ofReal ((24 / (2 * Real.pi)) ^ p) *
              (∫⁻ t : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ) ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg (by positivity)
              hp0.le]
        _ ≤ ENNReal.ofReal ((24 / (2 * Real.pi)) ^ p) *
              ((∫⁻ t : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p) *
                (ENNReal.ofReal (2 * Real.pi)) ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left h_holder_p (by positivity)
        _ = ENNReal.ofReal (24 ^ p / (2 * Real.pi)) *
              ∫⁻ t : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p := by
            rw [ENNReal.ofReal_rpow_of_pos Real.two_pi_pos, mul_left_comm,
              ← ENNReal.ofReal_mul (by positivity),
              mul_comm (∫⁻ t : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p)]
            congr 2
            rw [Real.div_rpow (by norm_num) Real.two_pi_pos.le,
              Real.rpow_sub Real.two_pi_pos, Real.rpow_one]
            field_simp
    have hm_joint : Measurable fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        ‖f (z.1 - z.2) - f z.1‖ₑ ^ p *
          ENNReal.ofReal (‖(AddCircle.toCircle z.2 : ℂ) - 1‖ ^ (-p)) := by
      refine ((((hf.comp (continuous_fst.sub continuous_snd)).sub
        (hf.comp continuous_fst)).measurable.eNorm).pow_const p).mul ?_
      exact ENNReal.continuous_ofReal.measurable.comp ((((continuous_subtype_val.comp
        (AddCircle.continuous_toCircle.comp continuous_snd)).sub
          continuous_const).norm.measurable).pow_const _)
    calc ∫⁻ θ : AddCircle (2 * Real.pi),
            ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p
        ≤ ∫⁻ θ : AddCircle (2 * Real.pi), ENNReal.ofReal (24 ^ p / (2 * Real.pi)) *
            ∫⁻ t : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p := lintegral_mono h_pt
      _ = ENNReal.ofReal (24 ^ p / (2 * Real.pi)) *
            ∫⁻ θ : AddCircle (2 * Real.pi), ∫⁻ t : AddCircle (2 * Real.pi),
              ‖f (θ - t) - f θ‖ₑ ^ p :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (24 ^ p / (2 * Real.pi)) *
            ∫⁻ θ : AddCircle (2 * Real.pi), ∫⁻ t : AddCircle (2 * Real.pi),
              ENNReal.ofReal (2 ^ p) *
                (‖f (θ - t) - f θ‖ₑ ^ p *
                  ENNReal.ofReal (‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p))) :=
          mul_le_mul_of_nonneg_left (lintegral_mono fun θ ↦ lintegral_mono fun t ↦
            enorm_rpow_addCircle_diff_le_two_rpow hp0 θ t) (by positivity)
      _ = ENNReal.ofReal (48 ^ p / (2 * Real.pi)) *
            _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f := by
          have h_pull1 : ∀ θ : AddCircle (2 * Real.pi),
              ∫⁻ t : AddCircle (2 * Real.pi), ENNReal.ofReal (2 ^ p) *
                  (‖f (θ - t) - f θ‖ₑ ^ p *
                    ENNReal.ofReal (‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p))) =
                ENNReal.ofReal (2 ^ p) * ∫⁻ t : AddCircle (2 * Real.pi),
                  ‖f (θ - t) - f θ‖ₑ ^ p *
                    ENNReal.ofReal (‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p)) :=
            fun θ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          simp_rw [h_pull1]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), lintegral_lintegral_swap hm_joint.aemeasurable]
          have h_swap_rhs :
              ∫⁻ t : AddCircle (2 * Real.pi), ∫⁻ θ : AddCircle (2 * Real.pi),
                  ‖f (θ - t) - f θ‖ₑ ^ p *
                    ENNReal.ofReal (‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p)) =
                _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f := by
            rw [← lintegral_diff_div_chord_eq_gagliardoCircleESeminorm hp0 hf]
            refine lintegral_congr fun t ↦ ?_
            exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
          rw [h_swap_rhs, show 24 ^ p / (2 * Real.pi) * 2 ^ p = 48 ^ p / (2 * Real.pi) by
            rw [div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
  have h_inner :
      ∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal r *
          ∫⁻ θ : AddCircle (2 * Real.pi),
            ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
        ENNReal.ofReal (48 ^ p / (16 * Real.pi)) *
          _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f := by
    have h1 :
        ∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal r *
            ∫⁻ θ : AddCircle (2 * Real.pi),
              ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
          ∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal r *
            (ENNReal.ofReal (48 ^ p / (2 * Real.pi)) *
              _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f) :=
      setLIntegral_mono' measurableSet_Ioo fun r hr ↦
        mul_le_mul_of_nonneg_left (h_inner_slice r hr) (by positivity)
    refine h1.trans_eq ?_
    rw [lintegral_mul_const _ ENNReal.continuous_ofReal.measurable]
    have hr_half : ∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal r = ENNReal.ofReal (1 / 8) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hint : IntegrableOn (fun r : ℝ ↦ r) (Set.Ioc 0 (1 / 2)) volume :=
        continuous_id.integrableOn_Ioc
      have hint_ii : IntervalIntegrable (fun r : ℝ ↦ r) volume 0 (1 / 2) :=
        continuous_id.intervalIntegrable 0 (1 / 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ hr.1.le),
        ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦ r ^ 2 / 2)
          (f' := fun r : ℝ ↦ r) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
          (fun r _ ↦ ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)) hint_ii]
      congr 1; norm_num
    rw [hr_half, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2; ring
  have h_collar_slice : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 →
      ∫⁻ θ : AddCircle (2 * Real.pi),
          ‖diskPoissonGrad f (((1 - δ : ℝ) : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
        ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1)) *
          ∫⁻ t : AddCircle (2 * Real.pi),
            ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) *
              (δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) *
              ∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p := by
    intro δ hδ0 hδ1
    set r : ℝ := 1 - δ
    have hr0 : 1 / 2 ≤ r := by simp only [r]; linarith
    have hr1 : r < 1 := by simp only [r]; linarith
    have hr_pos : 0 < r := by linarith
    have h_pt : ∀ θ : AddCircle (2 * Real.pi),
        ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
          ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) *
              δ ^ (-(1 / 2 : ℝ))) *
            ∫⁻ t : AddCircle (2 * Real.pi),
              ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) * ‖f (θ - t) - f θ‖ₑ ^ p := by
      intro θ
      have hz_ball : (r : ℂ) * (AddCircle.toCircle θ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [abs_of_pos hr_pos] using hr1
      have h_le1 := norm_diskPoissonGrad_le_integral_addCircle hf hz_ball θ
      have h_cont : Continuous fun t : AddCircle (2 * Real.pi) ↦ |f (θ - t) - f θ| :=
        ((hf.comp (continuous_const.sub continuous_id)).sub continuous_const).abs
      have hk_cont := continuous_cartesianPoissonKernelGrad_polar_addCircle hr_pos.le hr1 θ
      have h_int1 : Integrable (fun t : AddCircle (2 * Real.pi) ↦
          ‖cartesianPoissonKernelGrad ((r : ℂ) * (AddCircle.toCircle θ : ℂ))
              (AddCircle.toCircle (θ - t) : ℂ)‖ * |f (θ - t) - f θ|) volume :=
        (hk_cont.mul h_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h_denom_cont : Continuous fun t : AddCircle (2 * Real.pi) ↦
          (δ ^ 2 + ‖t‖ ^ 2)⁻¹ :=
        (continuous_const.add (continuous_norm.pow 2)).inv₀ fun t ↦
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ0) (sq_nonneg _)).ne'
      have h_int2 : Integrable (fun t : AddCircle (2 * Real.pi) ↦
          3 * Real.pi ^ 2 * (δ ^ 2 + ‖t‖ ^ 2)⁻¹ * |f (θ - t) - f θ|) volume :=
        ((continuous_const.mul h_denom_cont).mul h_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h_le2 : ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ ≤
          (3 * Real.pi / 2) * ∫ t : AddCircle (2 * Real.pi),
            (δ ^ 2 + ‖t‖ ^ 2)⁻¹ * |f (θ - t) - f θ| := by
        refine h_le1.trans ?_
        have hmono : ∫ t : AddCircle (2 * Real.pi),
              ‖cartesianPoissonKernelGrad ((r : ℂ) * (AddCircle.toCircle θ : ℂ))
                  (AddCircle.toCircle (θ - t) : ℂ)‖ * |f (θ - t) - f θ| ≤
            ∫ t : AddCircle (2 * Real.pi),
              (3 * Real.pi ^ 2) * (δ ^ 2 + ‖t‖ ^ 2)⁻¹ * |f (θ - t) - f θ| := by
          refine integral_mono h_int1 h_int2 fun t ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          simpa [r, div_eq_mul_inv] using
            norm_cartesianPoissonKernelGrad_polar_addCircle_le hr0 hr1 θ t
        refine (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq ?_
        simp_rw [mul_assoc, integral_const_mul, ← mul_assoc]
        congr 1; field_simp
      have h_en : ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ≤
          ENNReal.ofReal (3 * Real.pi / 2) * ∫⁻ t : AddCircle (2 * Real.pi),
            ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-γ)) *
              (ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-(1 - γ))) * ‖f (θ - t) - f θ‖ₑ) := by
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal h_le2).trans_eq ?_
        have h_int3 : Integrable (fun t : AddCircle (2 * Real.pi) ↦
            (δ ^ 2 + ‖t‖ ^ 2)⁻¹ * |f (θ - t) - f θ|) volume :=
          (h_denom_cont.mul h_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal h_int3 (Filter.Eventually.of_forall fun t ↦
            mul_nonneg (inv_nonneg.mpr (by positivity)) (abs_nonneg _))]
        congr 1
        refine lintegral_congr fun t ↦ ?_
        have hpos_d : 0 < δ ^ 2 + ‖t‖ ^ 2 :=
          add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ0) (sq_nonneg _)
        rw [← ofReal_norm, Real.norm_eq_abs, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos_d.le _),
          ← Real.rpow_add hpos_d, show -γ + -(1 - γ) = -1 by ring, Real.rpow_neg_one,
          ENNReal.ofReal_mul (inv_nonneg.mpr hpos_d.le)]
      have hm1 : AEMeasurable (fun t : AddCircle (2 * Real.pi) ↦
          ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-γ))) volume :=
        (ENNReal.continuous_ofReal.measurable.comp
          ((continuous_const.add (continuous_norm.pow 2)).measurable.pow_const _)).aemeasurable
      have hm2 : AEMeasurable (fun t : AddCircle (2 * Real.pi) ↦
          ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-(1 - γ))) * ‖f (θ - t) - f θ‖ₑ) volume :=
        ((ENNReal.continuous_ofReal.measurable.comp
          ((continuous_const.add (continuous_norm.pow 2)).measurable.pow_const _)).mul
          ((hf.comp (continuous_const.sub continuous_id)).sub
            continuous_const).measurable.eNorm).aemeasurable
      have h_holder := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (volume : Measure (AddCircle (2 * Real.pi))) hpq.symm hm1 hm2
      have h_holder_p :
          (∫⁻ t : AddCircle (2 * Real.pi), ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-γ)) *
              (ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-(1 - γ))) * ‖f (θ - t) - f θ‖ₑ)) ^ p ≤
            (∫⁻ t : AddCircle (2 * Real.pi),
                ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-(γ * q)))) ^ (p - 1) *
              ∫⁻ t : AddCircle (2 * Real.pi),
                ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) * ‖f (θ - t) - f θ‖ₑ ^ p := by
        have h_pow := ENNReal.rpow_le_rpow (by simpa only [Pi.mul_apply] using h_holder) hp0.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h_pow
        have h1q : 1 / q * p = p - 1 := by simp only [q]; field_simp
        rw [h1q] at h_pow
        refine h_pow.trans_eq ?_
        congr 1
        · congr 1; refine lintegral_congr fun t ↦ ?_
          have hpos_d : 0 < δ ^ 2 + ‖t‖ ^ 2 :=
            add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ0) (sq_nonneg _)
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hpos_d _),
            ← Real.rpow_mul hpos_d.le, neg_mul]
        · refine lintegral_congr fun t ↦ ?_
          have hpos_d : 0 < δ ^ 2 + ‖t‖ ^ 2 :=
            add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ0) (sq_nonneg _)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hpos_d _),
            ← Real.rpow_mul hpos_d.le, neg_mul]
      have h_ang := lintegral_addCircle_sq_add_norm_sq_rpow_pow_le hp hδ0 hδ1.le
      calc ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p
          ≤ (ENNReal.ofReal (3 * Real.pi / 2) * _ ) ^ p := ENNReal.rpow_le_rpow h_en hp0.le
        _ = ENNReal.ofReal ((3 * Real.pi / 2) ^ p) * _ ^ p := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
        _ ≤ ENNReal.ofReal ((3 * Real.pi / 2) ^ p) *
              ((∫⁻ t : AddCircle (2 * Real.pi),
                  ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-(γ * q)))) ^ (p - 1) *
                ∫⁻ t : AddCircle (2 * Real.pi),
                  ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) *
                    ‖f (θ - t) - f θ‖ₑ ^ p) :=
            mul_le_mul_of_nonneg_left h_holder_p (by positivity)
        _ ≤ ENNReal.ofReal ((3 * Real.pi / 2) ^ p) *
              (ENNReal.ofReal ((2 * (2 * p - 1)) ^ (p - 1) * δ ^ (-(1 / 2 : ℝ))) *
                ∫⁻ t : AddCircle (2 * Real.pi),
                  ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) *
                    ‖f (θ - t) - f θ‖ₑ ^ p) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_ang (by positivity))
              (by positivity)
        _ = ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) *
                δ ^ (-(1 / 2 : ℝ))) *
              ∫⁻ t : AddCircle (2 * Real.pi),
                ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) *
                  ‖f (θ - t) - f θ‖ₑ ^ p := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    have hm_t : Measurable fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        ENNReal.ofReal ((δ ^ 2 + ‖z.2‖ ^ 2) ^ (-((1 - γ) * p))) *
          ‖f (z.1 - z.2) - f z.1‖ₑ ^ p := by
      refine (ENNReal.continuous_ofReal.measurable.comp ?_).mul
        ((((hf.comp (continuous_fst.sub continuous_snd)).sub
          (hf.comp continuous_fst)).measurable.eNorm).pow_const p)
      exact ((continuous_const.add
        (continuous_norm.comp continuous_snd |>.pow 2)).measurable.pow_const _)
    have hconst_pos : 0 ≤ (3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
    calc ∫⁻ θ : AddCircle (2 * Real.pi),
            ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p
        ≤ ∫⁻ θ : AddCircle (2 * Real.pi),
            ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) *
                δ ^ (-(1 / 2 : ℝ))) *
              ∫⁻ t : AddCircle (2 * Real.pi),
                ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) *
                  ‖f (θ - t) - f θ‖ₑ ^ p := lintegral_mono h_pt
      _ = ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1)) *
            (ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ))) *
              ∫⁻ θ : AddCircle (2 * Real.pi), ∫⁻ t : AddCircle (2 * Real.pi),
                ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) *
                  ‖f (θ - t) - f θ‖ₑ ^ p) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ENNReal.ofReal_mul hconst_pos, mul_assoc]
      _ = ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1)) *
            ∫⁻ t : AddCircle (2 * Real.pi),
              ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) * (δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) *
                ∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p := by
          congr 1
          rw [lintegral_lintegral_swap hm_t.aemeasurable,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun t ↦ ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ0.le _)]
  have h_collar :
      ∫⁻ r in Set.Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal r *
          ∫⁻ θ : AddCircle (2 * Real.pi),
            ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
        ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) * (2 + 1 / p)) *
          _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f := by
    have h_drop_r :
        ∫⁻ r in Set.Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal r *
            ∫⁻ θ : AddCircle (2 * Real.pi),
              ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
          ∫⁻ r in Set.Ioo (1 / 2 : ℝ) 1,
            ∫⁻ θ : AddCircle (2 * Real.pi),
              ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p := by
      refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
      exact mul_le_of_le_one_left (by positivity) (ENNReal.ofReal_le_one.mpr hr.2.le)
    have h_sub :
        ∫⁻ r in Set.Ioo (1 / 2 : ℝ) 1,
            ∫⁻ θ : AddCircle (2 * Real.pi),
              ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p =
          ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2),
            ∫⁻ θ : AddCircle (2 * Real.pi),
              ‖diskPoissonGrad f (((1 - δ : ℝ) : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p := by
      have hmp : MeasurePreserving (fun x : ℝ ↦ 1 - x) (volume : Measure ℝ) (volume : Measure ℝ) :=
        Measure.measurePreserving_sub_left volume 1
      have hset : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Ioo (1 / 2 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      have h1 := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft 1).measurableEmbedding
        (fun r : ℝ ↦ ∫⁻ θ : AddCircle (2 * Real.pi),
          ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p)
        (Set.Ioo (1 / 2 : ℝ) 1)
      rw [hset] at h1
      exact h1.symm
    have h_bound_δ :
        ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2),
            ∫⁻ θ : AddCircle (2 * Real.pi),
              ‖diskPoissonGrad f (((1 - δ : ℝ) : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p ≤
          ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1)) *
            ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2), ∫⁻ t : AddCircle (2 * Real.pi),
              ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) * (δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) *
                ∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' measurableSet_Ioo fun δ hδ ↦ h_collar_slice hδ.1 hδ.2
    have hm_swap : Measurable fun z : ℝ × AddCircle (2 * Real.pi) ↦
        ENNReal.ofReal (z.1 ^ (-(1 / 2 : ℝ)) * (z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (-((1 - γ) * p))) *
          ∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - z.2) - f θ‖ₑ ^ p := by
      refine (ENNReal.continuous_ofReal.measurable.comp ?_).mul ?_
      · exact (continuous_fst.measurable.pow_const _).mul
          (((continuous_fst.pow 2).add
            (continuous_norm.comp continuous_snd |>.pow 2)).measurable.pow_const _)
      · exact ((((hf.comp (continuous_fst.sub (continuous_snd.comp continuous_snd))).sub
          (hf.comp continuous_fst)).measurable.eNorm).pow_const p).lintegral_prod_left'
    have h_tonelli :
        ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2), ∫⁻ t : AddCircle (2 * Real.pi),
            ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) * (δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) *
              ∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p =
          ∫⁻ t : AddCircle (2 * Real.pi),
            (∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p) *
              ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2),
                ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) * (δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) := by
      rw [lintegral_lintegral_swap hm_swap.aemeasurable]
      refine lintegral_congr fun t ↦ ?_
      have hne : ∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p ≠ ⊤ := by
        have h_cont_diff : Continuous fun θ : AddCircle (2 * Real.pi) ↦ f (θ - t) - f θ :=
          (hf.comp (continuous_id.sub continuous_const)).sub hf
        have hmem_diff : MemLp (fun θ : AddCircle (2 * Real.pi) ↦ f (θ - t) - f θ)
            (ENNReal.ofReal p) volume :=
          h_cont_diff.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hlt := (ENNReal.rpow_lt_top_iff_of_pos hp0).mpr hmem_diff.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top h_cont_diff.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
          ENNReal.rpow_one] at hlt
        exact hlt.ne
      rw [lintegral_mul_const' _ _ hne, mul_comm]
    have h_rad :
        ∫⁻ t : AddCircle (2 * Real.pi),
            (∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p) *
              ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2),
                ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) * (δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) ≤
          ENNReal.ofReal (2 + 1 / p) *
            _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f := by
      rw [← lintegral_diff_div_chord_eq_gagliardoCircleESeminorm hp0 hf,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun t ↦ ?_
      rcases eq_or_ne t 0 with rfl | ht
      · simp [ENNReal.zero_rpow_of_pos hp0]
      · have hrad := lintegral_radial_delta_rpow_le hp ht
        have h_le : ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2),
              ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) * (δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) ≤
            ENNReal.ofReal (2 + 1 / p) *
              ENNReal.ofReal (‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p)) := by
          refine (hrad.1.trans hrad.2).trans_eq ?_
          rw [ENNReal.ofReal_mul (by positivity)]
        calc (∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p) *
                ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2),
                  ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) * (δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p)))
            ≤ (∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p) *
                (ENNReal.ofReal (2 + 1 / p) *
                  ENNReal.ofReal (‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p))) :=
              mul_le_mul_of_nonneg_left h_le (by positivity)
          _ = ENNReal.ofReal (2 + 1 / p) *
                ((∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p) *
                  ENNReal.ofReal (‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p))) := by ring
    have hconst_c : 0 ≤ (3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
    calc ∫⁻ r in Set.Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal r *
            ∫⁻ θ : AddCircle (2 * Real.pi),
              ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p
        ≤ ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2), ∫⁻ θ : AddCircle (2 * Real.pi),
            ‖diskPoissonGrad f (((1 - δ : ℝ) : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p :=
          h_drop_r.trans_eq h_sub
      _ ≤ ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1)) *
            ∫⁻ t : AddCircle (2 * Real.pi),
              (∫⁻ θ : AddCircle (2 * Real.pi), ‖f (θ - t) - f θ‖ₑ ^ p) *
                ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2),
                  ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) * (δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - γ) * p))) := by
          rw [← h_tonelli]; exact h_bound_δ
      _ ≤ ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1)) *
            (ENNReal.ofReal (2 + 1 / p) *
              _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f) :=
          mul_le_mul_of_nonneg_left h_rad (by positivity)
      _ = ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) * (2 + 1 / p)) *
            _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hconst_c]
  have h1_pos : 0 ≤ 48 ^ p / (16 * Real.pi) :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)
  have h2_pos : 0 ≤ (3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) * (2 + 1 / p) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by linarith) _)) (by positivity)
  calc (∫⁻ r in Set.Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal r *
          ∫⁻ θ : AddCircle (2 * Real.pi),
            ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p) +
        ∫⁻ r in Set.Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal r *
          ∫⁻ θ : AddCircle (2 * Real.pi),
            ‖diskPoissonGrad f ((r : ℂ) * (AddCircle.toCircle θ : ℂ))‖ₑ ^ p
      ≤ ENNReal.ofReal (48 ^ p / (16 * Real.pi)) *
          _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f +
        ENNReal.ofReal ((3 * Real.pi / 2) ^ p * (2 * (2 * p - 1)) ^ (p - 1) * (2 + 1 / p)) *
          _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f :=
        add_le_add h_inner h_collar
    _ = ENNReal.ofReal (dgtGradConst p) *
          _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f := by
        rw [← add_mul, dgtGradConst_def, ENNReal.ofReal_add h1_pos h2_pos]

/-- `diskPoissonGrad f` belongs to `L^p(𝔻; ℂ)` whenever `1 < p < ∞`, `f ∈ C(𝕋_{2π}; ℝ)`, and
`[f]_{W^{1-1/p, p}(𝕋_{2π})} < ∞`. -/
theorem memLp_diskPoissonGrad_ball {p : ℝ} (hp : 1 < p)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f)
    (hfin : _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f < ⊤) :
    MemLp (diskPoissonGrad f) (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have haesm : AEStronglyMeasurable (diskPoissonGrad f)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    have hc_fd : ContinuousOn (fderiv ℝ (diskPoissonIntegral f)) (Metric.ball (0 : ℂ) 1) :=
      (contDiffOn_diskPoissonIntegral hf ⊤).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
    have hc_grad : ContinuousOn (fun z : ℂ ↦ (InnerProductSpace.toDual ℝ ℂ).symm
        (fderiv ℝ (diskPoissonIntegral f) z)) (Metric.ball (0 : ℂ) 1) :=
      (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn hc_fd
    have hae := hc_grad.aestronglyMeasurable (μ := volume) isOpen_ball.measurableSet
    refine hae.congr (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ ?_)
    dsimp only
    rw [fderiv_diskPoissonIntegral hf hz]
    exact (InnerProductSpace.toDual ℝ ℂ).symm_apply_apply _
  change eLpNorm (diskPoissonGrad f) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) < ⊤
  rw [← ENNReal.rpow_lt_top_iff_of_pos hp0,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top haesm,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one]
  exact (lintegral_enorm_rpow_diskPoissonGrad_le hp hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- Quantitative `L^p(𝔻)` gradient Bochner integral bound for `diskPoissonIntegral f`
(`1 < p < ∞`). -/
theorem integral_norm_rpow_diskPoissonGrad_le {p : ℝ} (hp : 1 < p)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f)
    (hfin : _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f < ⊤) :
    ∫ z in Metric.ball (0 : ℂ) 1, ‖diskPoissonGrad f z‖ ^ p ≤
      dgtGradConst p * (_root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmem := memLp_diskPoissonGrad_ball hp hf hfin
  have hint : Integrable (fun z : ℂ ↦ ‖diskPoissonGrad f z‖ ^ p)
      (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (dgtGradConst_pos hp).le ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_mul (dgtGradConst_pos hp).le, ENNReal.ofReal_toReal hfin.ne]
  calc ∫⁻ z in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (‖diskPoissonGrad f z‖ ^ p)
      = ∫⁻ z in Metric.ball (0 : ℂ) 1, ‖diskPoissonGrad f z‖ₑ ^ p := by
        refine lintegral_congr fun z ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    _ ≤ ENNReal.ofReal (dgtGradConst p) *
          _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f :=
        lintegral_enorm_rpow_diskPoissonGrad_le hp hf

/-- Quantitative `L^p(𝔻)` Fréchet-derivative operator-norm bound for `diskPoissonIntegral f`. -/
theorem integral_opNorm_fderiv_rpow_diskPoissonIntegral_le {p : ℝ} (hp : 1 < p)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f)
    (hfin : _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f < ⊤) :
    ∫ z in Metric.ball (0 : ℂ) 1, ‖fderiv ℝ (diskPoissonIntegral f) z‖ ^ p ≤
      dgtGradConst p * (_root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f).toReal := by
  have h_congr :
      ∫ z in Metric.ball (0 : ℂ) 1, ‖fderiv ℝ (diskPoissonIntegral f) z‖ ^ p =
        ∫ z in Metric.ball (0 : ℂ) 1, ‖diskPoissonGrad f z‖ ^ p := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
    rw [norm_fderiv_diskPoissonIntegral hf hz]
  rw [h_congr]
  exact integral_norm_rpow_diskPoissonGrad_le hp hf hfin

/-- `diskPoissonIntegral f` has weak gradient `diskPoissonGrad f` on `𝔻` (`f ∈ C(𝕋_{2π}; ℝ)`). -/
theorem hasWeakFDerivOn_diskPoissonIntegral
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f) :
    TauCeti.HasWeakFDerivOn volume unitDisk (diskPoissonIntegral f)
      (fun z ↦ innerSL ℝ (diskPoissonGrad f z)) := by
  have hcd_u : ContinuousOn (diskPoissonIntegral f) (unitDisk : Set ℂ) :=
    (continuousOn_diskPoissonIntegral hf).mono Metric.ball_subset_closedBall
  have hloc_u : LocallyIntegrableOn (diskPoissonIntegral f) (unitDisk : Set ℂ) volume :=
    hcd_u.locallyIntegrableOn isOpen_ball.measurableSet
  have hcd : ContinuousOn (fderiv ℝ (diskPoissonIntegral f)) (unitDisk : Set ℂ) :=
    (contDiffOn_diskPoissonIntegral hf ⊤).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hloc : LocallyIntegrableOn (fderiv ℝ (diskPoissonIntegral f)) (unitDisk : Set ℂ) volume :=
    hcd.locallyIntegrableOn isOpen_ball.measurableSet
  have hdiff : ∀ z ∈ (unitDisk : Set ℂ), DifferentiableAt ℝ (diskPoissonIntegral f) z :=
    fun z hz ↦ (hasFDerivAt_diskPoissonIntegral hf hz).differentiableAt
  have hw := TauCeti.hasWeakFDerivOn_of_differentiableOn hloc hdiff
  rw [TauCeti.hasWeakFDerivOn_iff] at hw ⊢
  intro v
  have hv := hw v
  have hcd_v : ContinuousOn (fun z ↦ fderiv ℝ (diskPoissonIntegral f) z v) (unitDisk : Set ℂ) :=
    hcd.clm_apply (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ v) (unitDisk : Set ℂ))
  have hloc_fd : LocallyIntegrableOn (fun z ↦ fderiv ℝ (diskPoissonIntegral f) z v)
      (unitDisk : Set ℂ) volume :=
    hcd_v.locallyIntegrableOn isOpen_ball.measurableSet
  have hloc_g : LocallyIntegrableOn (fun z ↦ innerSL ℝ (diskPoissonGrad f z) v)
      (unitDisk : Set ℂ) volume :=
    (hcd_v.congr fun z hz ↦ by rw [fderiv_diskPoissonIntegral hf hz]).locallyIntegrableOn
      isOpen_ball.measurableSet
  rw [TauCeti.hasWeakLineDerivOn_iff hloc_u hloc_g]
  rw [TauCeti.hasWeakLineDerivOn_iff hloc_u hloc_fd] at hv
  intro φ hφ hsupp htsupp
  have h_eq := hv φ hφ hsupp htsupp
  rw [h_eq]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ (unitDisk : Set ℂ)
  · dsimp only; rw [fderiv_diskPoissonIntegral hf hz]
  · have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hz (htsupp ht)
    simp [hφ0]

/-- `diskPoissonIntegral f` defines an element of `TauCeti.W1p (volume : Measure ℂ) unitDisk p`
for `1 < p < ∞`, `f ∈ C(𝕋_{2π}; ℝ)`, and `[f]_{W^{1-1/p, p}(𝕋_{2π})} < ∞`. -/
theorem exists_w1p_diskPoissonIntegral {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f)
    (hfin : _root_.Complex.gagliardoCircleESeminorm (1 - 1 / p) p f < ⊤) :
    ∃ w : TauCeti.W1p (volume : Measure ℂ) unitDisk (ENNReal.ofReal p),
      (TauCeti.W1p.value w : ℂ → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)]
        diskPoissonIntegral f ∧
      (TauCeti.W1p.gradient w : ℂ → ℂ) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)]
        diskPoissonGrad f := by
  have hmem_u := memLp_diskPoissonIntegral_ball hp.le hf
  have hmem_g := memLp_diskPoissonGrad_ball hp hf hfin
  set uLp : Lp ℝ (ENNReal.ofReal p) (volume.restrict (unitDisk : Set ℂ)) :=
    hmem_u.toLp (diskPoissonIntegral f)
  set gLp : Lp ℂ (ENNReal.ofReal p) (volume.restrict (unitDisk : Set ℂ)) :=
    hmem_g.toLp (diskPoissonGrad f)
  have hu_ae : (uLp : ℂ → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)]
      diskPoissonIntegral f := hmem_u.coeFn_toLp
  have hg_ae : (gLp : ℂ → ℂ) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)]
      diskPoissonGrad f := hmem_g.coeFn_toLp
  have hw := hasWeakFDerivOn_diskPoissonIntegral hf
  have hweak : TauCeti.HasWeakFDerivOn volume unitDisk (uLp : ℂ → ℝ)
      (fun z ↦ innerSL ℝ ((gLp : ℂ → ℂ) z)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv := (hw.congr_ae hu_ae.symm).hasWeakLineDerivOn v
    have hfin_ball : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hfin_meas : IsFiniteMeasure (volume.restrict (unitDisk : Set ℂ)) := hfin_ball
    have hloc_u : LocallyIntegrableOn (uLp : ℂ → ℝ) (unitDisk : Set ℂ) volume :=
      IntegrableOn.locallyIntegrableOn
        ((hmem_u.ae_eq hu_ae.symm).mono_exponent Fact.out |>.integrable le_rfl)
    have hint_g1 : IntegrableOn (diskPoissonGrad f) (unitDisk : Set ℂ) volume :=
      (hmem_g.mono_exponent Fact.out).integrable le_rfl
    have hint_g2 : IntegrableOn (gLp : ℂ → ℂ) (unitDisk : Set ℂ) volume :=
      ((Lp.memLp gLp).mono_exponent Fact.out).integrable le_rfl
    have hloc_g1 : LocallyIntegrableOn (fun z ↦ innerSL ℝ (diskPoissonGrad f z) v)
        (unitDisk : Set ℂ) volume :=
      IntegrableOn.locallyIntegrableOn
        (ContinuousLinearMap.integrable_comp ((innerSL ℝ (E := ℂ)).flip v) hint_g1)
    have hloc_g2 : LocallyIntegrableOn (fun z ↦ innerSL ℝ ((gLp : ℂ → ℂ) z) v)
        (unitDisk : Set ℂ) volume :=
      IntegrableOn.locallyIntegrableOn
        (ContinuousLinearMap.integrable_comp ((innerSL ℝ (E := ℂ)).flip v) hint_g2)
    rw [TauCeti.hasWeakLineDerivOn_iff hloc_u hloc_g2]
    rw [TauCeti.hasWeakLineDerivOn_iff hloc_u hloc_g1] at hv
    intro φ hφ hsupp htsupp
    rw [hv φ hφ hsupp htsupp]
    congr 1
    refine integral_congr_ae ?_
    have hae : ∀ᵐ x ∂volume, x ∈ (unitDisk : Set ℂ) →
        diskPoissonGrad f x = (gLp : ℂ → ℂ) x :=
      (ae_restrict_iff' isOpen_ball.measurableSet).mp hg_ae.symm
    filter_upwards [hae] with x hx
    by_cases hxΩ : x ∈ (unitDisk : Set ℂ)
    · rw [hx hxΩ]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hxΩ (htsupp ht)
      simp [hφ0]
  refine ⟨TauCeti.W1p.mk uLp gLp hweak, ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]; exact hu_ae
  · rw [TauCeti.W1p.gradient_mk]; exact hg_ae

end RealExtension

end

end PaperLib.Complex
