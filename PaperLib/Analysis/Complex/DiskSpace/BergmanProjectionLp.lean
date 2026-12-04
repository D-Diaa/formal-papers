/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
public import PaperLib.Analysis.Complex.DiskSpace.BergmanProjection
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.Complex.AnalyticBesov.Duality
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Forelli–Rudin Estimates and $L^p$ Boundedness of the Bergman Projection on the Unit Disc

Establishes the Forelli–Rudin area integral estimates on the open unit disc
`Metric.ball (0 : ℂ) 1` with respect to the normalized area probability measure
`Complex.diskAreaMeasure`, defines the positive Bergman operator `Complex.posBergmanOp`, proves
the Bergman reproducing formula for `Complex.bergmanProjL1Fun` on `Complex.DiskBergmanSpace 1`
(and hence `Complex.DiskBergmanSpace p` for `1 ≤ p`), and proves $L^p(\mathbb{D})$ boundedness of
both operators for all $1 < p < \infty$ via Schur's test, yielding bounded projections
`Complex.bergmanProjToBergmanCLM` and `Complex.bergmanProjCLM`.

## Main declarations

* `Complex.forelliRudin_disk_lintegral_le`, `Complex.integrable_forelliRudin_disk`,
  `Complex.forelliRudin_disk_integral_le`, `Complex.forelliRudin_disk_integral_ge`,
  `Complex.not_bddAbove_forelliRudin_disk_integral`:
  Forelli–Rudin upper, lower, and boundary-divergence area integral estimates on the unit disc.
* `Complex.posBergmanOp`, `Complex.enorm_bergmanProjL1Fun_le_posBergmanOp`,
  `Complex.bergmanProjL1Fun_pow`, `Complex.bergmanProjL1Fun_eq_self_of_diskBergman`,
  `Complex.bergmanProjL1Fun_eq_self_of_diskBergman_of_le`:
  the positive Bergman operator and the Bergman reproducing formula on `DiskBergmanSpace`.
* `Complex.exists_eLpNorm_posBergmanOp_le`, `Complex.exists_eLpNorm_posBergman_le`,
  `Complex.exists_eLpNorm_bergmanProjL1Fun_le`, `Complex.memLp_bergmanProjL1Fun`,
  `Complex.bergmanProjToBergmanCLM`, `Complex.bergmanProjToBergmanCLM_toLp`,
  `Complex.bergmanProjCLM`, `Complex.bergmanProjCLM_idem`:
  $L^p$ boundedness of `posBergmanOp` and `bergmanProjL1Fun` for `1 < p < ∞` and continuous linear
  projection operators.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### Forelli–Rudin Disk Integral Estimates -/

section ForelliRudin

private lemma norm_one_sub_mul_star_ge_sub_mul (z w : ℂ) :
    1 - ‖z‖ * ‖w‖ ≤ ‖1 - z * star w‖ := by
  have h1 := norm_sub_norm_le (1 : ℂ) (z * star w)
  rw [norm_one, norm_mul, norm_star] at h1
  exact h1

private lemma norm_one_sub_mul_star_pos {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    0 < ‖1 - z * star w‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hmul : ‖z‖ * ‖w‖ < 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
  exact lt_of_lt_of_le (sub_pos.mpr hmul) (norm_one_sub_mul_star_ge_sub_mul z w)

private lemma norm_one_sub_mul_star_ge_one_sub {z w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    1 - ‖z‖ ≤ ‖1 - z * star w‖ := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hmul : ‖z‖ * ‖w‖ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg z) hw1.le
  linarith [norm_one_sub_mul_star_ge_sub_mul z w]

private lemma norm_one_sub_mul_star_symm (z w : ℂ) :
    ‖1 - z * star w‖ = ‖1 - w * star z‖ := by
  calc
    ‖1 - z * star w‖ = ‖star (1 - z * star w)‖ := (norm_star _).symm
    _ = ‖1 - w * star z‖ := by rw [star_sub, star_one, star_mul, star_star]

private lemma setIntegral_Ioo_neg_pi_pi_forelliRudin_eq (z : ℂ) (ρ : ℝ) (p : ℝ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, ‖1 - z * star (circleMap 0 ρ θ)‖ ^ (-p) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - ((‖z‖ * ρ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) := by
  have hIoo : ∫ θ in Ioo (-Real.pi) Real.pi, ‖1 - z * star (circleMap 0 ρ θ)‖ ^ (-p) =
      ∫ θ in (-Real.pi)..Real.pi, ‖1 - z * star (circleMap 0 ρ θ)‖ ^ (-p) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let g : ℝ → ℝ := fun φ ↦
    ‖1 - ((‖z‖ * ρ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ ^ (-p)
  have hpt : ∀ θ : ℝ, ‖1 - z * star (circleMap 0 ρ θ)‖ ^ (-p) = g (z.arg - θ) := fun θ ↦ by
    dsimp only [g]
    congr 2
    have hstar_ρ : star (ρ : ℂ) = (ρ : ℂ) := by simp
    have hexp : star (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    have hz : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    conv_lhs => rw [hz]
    simp only [circleMap, zero_add, star_mul', hstar_ρ, hexp, Complex.ofReal_mul,
      Complex.ofReal_sub]
    rw [show (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) *
          ((ρ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I))) =
        ((‖z‖ : ℂ) * (ρ : ℂ)) *
          (Complex.exp ((z.arg : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I))) by ring,
      ← Complex.exp_add]
    congr 3
    ring
  have hper : Function.Periodic g (2 * Real.pi) := fun φ ↦ by
    dsimp only [g]
    rw [show Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (φ : ℂ) + (2 * Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hIoo]
  simp_rw [hpt]
  rw [intervalIntegral.integral_comp_sub_left g z.arg]
  have hshift := hper.intervalIntegral_add_eq (z.arg - Real.pi) 0
  rw [show z.arg - Real.pi + 2 * Real.pi = z.arg - (-Real.pi) by ring, zero_add] at hshift
  exact hshift

private lemma radial_one_sub_mul_ge {r ρ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 / 2 : ℝ) * ((1 - r) + (1 - ρ)) ≤ 1 - r * ρ := by
  nlinarith

private lemma setLIntegral_Ioo_rpow_mul_add_rpow_le {t c a : ℝ} (ht : -1 < t) (hc : 0 < c)
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫⁻ u in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (u ^ t * (a + u) ^ (-(1 + c + t))) ≤
      ENNReal.ofReal (((t + 1)⁻¹ + c⁻¹) * a ^ (-c)) := by
  have ht1 : 0 < t + 1 := by linarith
  have hsplit : Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) a ∪ Ico a 1 := (Ioo_union_Ico_eq_Ioo ha0 ha1).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) a) (Ico a 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  rw [hsplit, lintegral_union measurableSet_Ico hdisj]
  have h1 : ∫⁻ u in Ioo (0 : ℝ) a, ENNReal.ofReal (u ^ t * (a + u) ^ (-(1 + c + t))) ≤
      ENNReal.ofReal ((t + 1)⁻¹ * a ^ (-c)) := by
    have hmono : ∫⁻ u in Ioo (0 : ℝ) a, ENNReal.ofReal (u ^ t * (a + u) ^ (-(1 + c + t))) ≤
        ∫⁻ u in Ioo (0 : ℝ) a, ENNReal.ofReal (a ^ (-(1 + c + t)) * u ^ t) := by
      refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm (a ^ (-(1 + c + t)))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu.1.le _)
      exact Real.rpow_le_rpow_of_nonpos ha0 (by linarith [hu.1]) (by linarith)
    refine hmono.trans ?_
    have hint : IntegrableOn (fun u : ℝ ↦ u ^ t) (Ioo (0 : ℝ) a) volume :=
      (intervalIntegral.intervalIntegrable_rpow' ht).1.mono_set Ioo_subset_Ioc_self
    have heval : ∫ u in Ioo (0 : ℝ) a, u ^ t = a ^ (t + 1) / (t + 1) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ha0.le,
        integral_rpow (Or.inl ht), Real.zero_rpow ht1.ne', sub_zero]
    have hnn : ∀ u ∈ Ioo (0 : ℝ) a, 0 ≤ a ^ (-(1 + c + t)) * u ^ t := fun u hu ↦
      mul_nonneg (Real.rpow_nonneg ha0.le _) (Real.rpow_nonneg hu.1.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn)),
      integral_const_mul, heval]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [div_eq_mul_inv, mul_comm (a ^ (t + 1)), ← mul_assoc, mul_comm (a ^ (-(1 + c + t))),
      mul_assoc, ← Real.rpow_add ha0]
    congr 2; ring
  have h2 : ∫⁻ u in Ico a 1, ENNReal.ofReal (u ^ t * (a + u) ^ (-(1 + c + t))) ≤
      ENNReal.ofReal (c⁻¹ * a ^ (-c)) := by
    have hmono : ∫⁻ u in Ico a 1, ENNReal.ofReal (u ^ t * (a + u) ^ (-(1 + c + t))) ≤
        ∫⁻ u in Ico a 1, ENNReal.ofReal (u ^ (-(1 + c))) := by
      refine setLIntegral_mono' measurableSet_Ico fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
      have hu_pos : 0 < u := lt_of_lt_of_le ha0 hu.1
      calc
        u ^ t * (a + u) ^ (-(1 + c + t))
            ≤ u ^ t * u ^ (-(1 + c + t)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hu_pos (by linarith) (by linarith))
                (Real.rpow_nonneg hu_pos.le _)
        _ = u ^ (-(1 + c)) := by rw [← Real.rpow_add hu_pos]; congr 1; ring
    refine hmono.trans ?_
    have h0not : (0 : ℝ) ∉ uIcc a 1 := by
      rw [uIcc_of_le ha1]; rintro ⟨h0, _⟩; linarith
    have hint_ii : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 + c))) volume a 1 :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr h0not)
    have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 + c))) (Ico a 1) volume :=
      hint_ii.1.congr_set_ae Ico_ae_eq_Ioc
    have hnn : ∀ u ∈ Ico a 1, 0 ≤ u ^ (-(1 + c)) := fun u hu ↦
      Real.rpow_nonneg (ha0.le.trans hu.1) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ico).mpr (Eventually.of_forall hnn)),
      MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le ha1,
      integral_rpow (Or.inr ⟨by linarith, h0not⟩)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show -(1 + c) + 1 = -c by ring, Real.one_rpow]
    have hfrac : (1 - a ^ (-c)) / (-c) = c⁻¹ * a ^ (-c) - c⁻¹ := by
      field_simp [hc.ne']; ring
    rw [hfrac]
    linarith [inv_nonneg.mpr hc.le]
  calc
    (∫⁻ u in Ioo (0 : ℝ) a, ENNReal.ofReal (u ^ t * (a + u) ^ (-(1 + c + t)))) +
        ∫⁻ u in Ico a 1, ENNReal.ofReal (u ^ t * (a + u) ^ (-(1 + c + t)))
        ≤ ENNReal.ofReal ((t + 1)⁻¹ * a ^ (-c)) + ENNReal.ofReal (c⁻¹ * a ^ (-c)) :=
          add_le_add h1 h2
    _ = ENNReal.ofReal (((t + 1)⁻¹ + c⁻¹) * a ^ (-c)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

private lemma forelliRudin_disk_inner_le {t c C₀ : ℝ} (ht : -1 < t) (hc : 0 < c)
    (hC₀_pos : 0 < C₀)
    (hcircle : ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-(2 + c + t)) ≤
        C₀ * (1 - r) ^ (1 - (2 + c + t)))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal ρ *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((1 - ‖circleMap 0 ρ θ‖ ^ 2) ^ t /
            ‖1 - z * star (circleMap 0 ρ θ)‖ ^ (2 + c + t)) ≤
      ENNReal.ofReal (C₀ * max ((2 : ℝ) ^ t) 1 * (2 : ℝ) ^ (1 + c + t)) *
        ENNReal.ofReal ((1 - ρ) ^ t * ((1 - ‖z‖) + (1 - ρ)) ^ (-(1 + c + t))) := by
  let M : ℝ := max ((2 : ℝ) ^ t) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hnorm_cm : ∀ θ : ℝ, ‖circleMap 0 ρ θ‖ = ρ := fun θ ↦ by
    rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hρ.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcm_ball : ∀ θ : ℝ, circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, hnorm_cm θ]; exact hρ.2
  have hpt_eq : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal ((1 - ‖circleMap 0 ρ θ‖ ^ 2) ^ t /
          ‖1 - z * star (circleMap 0 ρ θ)‖ ^ (2 + c + t)) =
        ENNReal.ofReal ((1 - ρ ^ 2) ^ t) *
          ENNReal.ofReal (‖1 - z * star (circleMap 0 ρ θ)‖ ^ (-(2 + c + t))) := fun θ _ ↦ by
    rw [hnorm_cm θ, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1ρ2_pos.le _), div_eq_mul_inv,
      Real.rpow_neg (norm_nonneg _)]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt_eq,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hcont_θ : Continuous (fun θ : ℝ ↦
      ‖1 - z * star (circleMap 0 ρ θ)‖ ^ (-(2 + c + t))) :=
    (continuous_const.sub (continuous_const.mul
      ((continuous_circleMap 0 ρ).star))).norm.rpow_const fun θ ↦
        Or.inl (norm_one_sub_mul_star_pos hz (hcm_ball θ)).ne'
  have hint_θ : IntegrableOn (fun θ : ℝ ↦
      ‖1 - z * star (circleMap 0 ρ θ)‖ ^ (-(2 + c + t))) (Ioo (-Real.pi) Real.pi) volume :=
    (hcont_θ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_θ
      (Eventually.of_forall fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    setIntegral_Ioo_neg_pi_pi_forelliRudin_eq z ρ (2 + c + t)]
  have hzr : ‖z‖ * ρ ∈ Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg (norm_nonneg z) hρ.1.le, by nlinarith [norm_nonneg z, hρ.1, hρ.2]⟩
  have hc_le := hcircle (‖z‖ * ρ) hzr
  have h1ρ2_le : (1 - ρ ^ 2) ^ t ≤ M * (1 - ρ) ^ t := by
    have hfac : 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) := by ring
    rw [hfac, Real.mul_rpow (by linarith [hρ.1]) (sub_pos.mpr hρ.2).le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_pos.mpr hρ.2).le _)
    rcases le_or_gt 0 t with ht0 | ht0
    · exact (Real.rpow_le_rpow (by linarith [hρ.1]) (by linarith [hρ.2]) ht0).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hρ.1]) ht0.le).trans
        (le_max_right _ _)
  have hden_le : (1 - ‖z‖ * ρ) ^ (1 - (2 + c + t)) ≤
      (2 : ℝ) ^ (1 + c + t) * ((1 - ‖z‖) + (1 - ρ)) ^ (-(1 + c + t)) := by
    have hhalf := radial_one_sub_mul_ge (norm_nonneg z) hz1.le hρ.1.le hρ.2.le
    have hsum_pos : 0 < (1 - ‖z‖) + (1 - ρ) := by linarith [hρ.2]
    rw [show 1 - (2 + c + t) = -(1 + c + t) by ring]
    calc
      (1 - ‖z‖ * ρ) ^ (-(1 + c + t))
          ≤ ((1 / 2 : ℝ) * ((1 - ‖z‖) + (1 - ρ))) ^ (-(1 + c + t)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
      _ = (2 : ℝ) ^ (1 + c + t) * ((1 - ‖z‖) + (1 - ρ)) ^ (-(1 + c + t)) := by
            rw [Real.mul_rpow (by norm_num) hsum_pos.le,
              show (1 / 2 : ℝ) ^ (-(1 + c + t)) = (2 : ℝ) ^ (1 + c + t) by
                rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h1ρ2_pos.le _), ← ENNReal.ofReal_mul hρ.1.le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul_c := mul_le_mul_of_nonneg_left hc_le (Real.rpow_nonneg h1ρ2_pos.le t)
  have hprod1 : (1 - ρ ^ 2) ^ t * (C₀ * (1 - ‖z‖ * ρ) ^ (1 - (2 + c + t))) ≤
      C₀ * M * (2 : ℝ) ^ (1 + c + t) *
        ((1 - ρ) ^ t * ((1 - ‖z‖) + (1 - ρ)) ^ (-(1 + c + t))) := by
    have h1 := mul_le_mul h1ρ2_le hden_le (Real.rpow_nonneg (by linarith [hzr.2]) _)
      (mul_nonneg hM_pos.le (Real.rpow_nonneg (sub_pos.mpr hρ.2).le _))
    have h2 := mul_le_mul_of_nonneg_left h1 hC₀_pos.le
    nlinarith
  have hρ_le_one : ρ * ((1 - ρ ^ 2) ^ t *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - ((‖z‖ * ρ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-(2 + c + t))) ≤
      (1 - ρ ^ 2) ^ t *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖1 - ((‖z‖ * ρ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-(2 + c + t)) :=
    mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg h1ρ2_pos.le _)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)) hρ.2.le
  exact hρ_le_one.trans (hmul_c.trans hprod1)

/-- **Forelli–Rudin disk integral estimate (Lebesgue integral form)**: for `-1 < t` and `0 < c`,
there exists a constant `C > 0` such that for every `z ∈ Metric.ball (0 : ℂ) 1`,
`∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t)) ∂diskAreaMeasure`
is bounded above by `ENNReal.ofReal (C * (1 - ‖z‖ ^ 2) ^ (-c))`. -/
theorem forelliRudin_disk_lintegral_le {t c : ℝ} (ht : -1 < t) (hc : 0 < c) :
    ∃ C > 0, ∀ z ∈ ball (0 : ℂ) 1,
      ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t))
          ∂diskAreaMeasure ≤
        ENNReal.ofReal (C * (1 - ‖z‖ ^ 2) ^ (-c)) := by
  have hp : 1 < 2 + c + t := by linarith
  obtain ⟨C₀, hC₀_pos, hcircle⟩ := forelliRudin_circle_integral_le hp
  let M : ℝ := max ((2 : ℝ) ^ t) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : ℝ := Real.pi⁻¹ * C₀ * M * (2 : ℝ) ^ (1 + c + t) * ((t + 1)⁻¹ + c⁻¹) * (2 : ℝ) ^ c
  have hK_pos : 0 < K := by
    have ht1 : 0 < t + 1 := by linarith
    positivity
  refine ⟨K, hK_pos, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hmeas_g : Measurable (fun w : ℂ ↦
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t))) := by
    have hm1 : Measurable (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ t) :=
      (continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const t
    have hm2 : Measurable (fun w : ℂ ↦ ‖1 - z * star w‖ ^ (2 + c + t)) :=
      (continuous_const.sub (continuous_const.mul continuous_star)).norm.measurable.pow_const _
    exact ENNReal.measurable_ofReal.comp (hm1.div hm2)
  rw [lintegral_diskAreaMeasure_eq_polar _ hmeas_g]
  have houter :
      ∫⁻ ρ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ρ *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal ((1 - ‖circleMap 0 ρ θ‖ ^ 2) ^ t /
                ‖1 - z * star (circleMap 0 ρ θ)‖ ^ (2 + c + t)) ≤
        ENNReal.ofReal (C₀ * M * (2 : ℝ) ^ (1 + c + t)) *
          ∫⁻ ρ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - ρ) ^ t * ((1 - ‖z‖) + (1 - ρ)) ^ (-(1 + c + t))) :=
    (setLIntegral_mono' measurableSet_Ioo fun _ hρ ↦
        forelliRudin_disk_inner_le ht hc hC₀_pos hcircle hz hρ).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
  have hsubst : ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - ρ) ^ t * ((1 - ‖z‖) + (1 - ρ)) ^ (-(1 + c + t))) =
      ∫⁻ u in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (u ^ t * ((1 - ‖z‖) + u) ^ (-(1 + c + t))) := by
    have hmp := (Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage
      (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    have hpre : (fun ρ : ℝ ↦ 1 - ρ) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext ρ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
        linarith
    rw [hpre] at hmp
    exact (hmp.lintegral_comp_emb (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
      (fun u : ℝ ↦ ENNReal.ofReal (u ^ t * ((1 - ‖z‖) + u) ^ (-(1 + c + t)))))
  have h1z_le_one : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
  have hbound_u := setLIntegral_Ioo_rpow_mul_add_rpow_le ht hc h1z_pos h1z_le_one
  have hcomp_z : (1 - ‖z‖) ^ (-c) ≤ (2 : ℝ) ^ c * (1 - ‖z‖ ^ 2) ^ (-c) := by
    have h2 : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
    calc
      (1 - ‖z‖) ^ (-c) = (2 : ℝ) ^ c * (2 * (1 - ‖z‖)) ^ (-c) := by
        rw [Real.mul_rpow zero_le_two h1z_pos.le, ← mul_assoc, ← Real.rpow_add two_pos,
          add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ c * (1 - ‖z‖ ^ 2) ^ (-c) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos h1z2_pos h2 (by linarith)) (by positivity)
  calc
    ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ ρ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ρ *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal ((1 - ‖circleMap 0 ρ θ‖ ^ 2) ^ t /
                ‖1 - z * star (circleMap 0 ρ θ)‖ ^ (2 + c + t))
        ≤ ENNReal.ofReal Real.pi⁻¹ *
            (ENNReal.ofReal (C₀ * M * (2 : ℝ) ^ (1 + c + t)) *
              ∫⁻ ρ in Ioo (0 : ℝ) 1,
                ENNReal.ofReal ((1 - ρ) ^ t * ((1 - ‖z‖) + (1 - ρ)) ^ (-(1 + c + t)))) := by
          gcongr
    _ ≤ ENNReal.ofReal Real.pi⁻¹ *
          (ENNReal.ofReal (C₀ * M * (2 : ℝ) ^ (1 + c + t)) *
            ENNReal.ofReal (((t + 1)⁻¹ + c⁻¹) * (1 - ‖z‖) ^ (-c))) := by
          rw [hsubst]; gcongr
    _ ≤ ENNReal.ofReal (K * (1 - ‖z‖ ^ 2) ^ (-c)) := by
          have ht1 : 0 < t + 1 := by linarith
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [K]
          have hmul := mul_le_mul_of_nonneg_left hcomp_z
            (show 0 ≤ Real.pi⁻¹ * (C₀ * M * (2 : ℝ) ^ (1 + c + t) * ((t + 1)⁻¹ + c⁻¹)) by
              positivity)
          linarith

/-- Integrability of the Forelli–Rudin kernel on the open unit disc with respect to
`Complex.diskAreaMeasure` whenever `-1 < t` and `0 < c`. -/
theorem integrable_forelliRudin_disk {t c : ℝ} (ht : -1 < t) (hc : 0 < c) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun w ↦ (1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t)) diskAreaMeasure := by
  obtain ⟨C, _, hC⟩ := forelliRudin_disk_lintegral_le ht hc
  have hmeas : AEStronglyMeasurable
      (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t)) diskAreaMeasure := by
    have hcont : ContinuousOn (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t))
        (ball (0 : ℂ) 1) := by
      refine ContinuousOn.div ?_ ?_ fun w hw ↦
        (Real.rpow_pos_of_pos (norm_one_sub_mul_star_pos hz hw) _).ne'
      · exact ((continuous_const.sub (continuous_norm.pow 2)).continuousOn).rpow_const fun w hw ↦
          Or.inl (by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w] : 1 - ‖w‖ ^ 2 ≠ 0)
      · exact ((continuous_const.sub
          (continuous_const.mul continuous_star)).norm.continuousOn).rpow_const fun w hw ↦
          Or.inl (norm_one_sub_mul_star_pos hz hw).ne'
    exact aestronglyMeasurable_diskAreaMeasure_of_continuousOn hcont
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hae : ∀ᵐ w ∂diskAreaMeasure,
      ‖(1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t)‖ₑ =
        ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t)) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
    have hnn : 0 ≤ (1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t) :=
      div_nonneg (Real.rpow_nonneg (by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.eNorm_eq_ofReal hnn]
  rw [lintegral_congr_ae hae]
  exact (hC z hz).trans_lt ENNReal.ofReal_lt_top

/-- **Forelli–Rudin disk integral estimate**: for `-1 < t` and `0 < c`, there exists `C > 0` such
that for every `z ∈ Metric.ball (0 : ℂ) 1`,
`∫ w, (1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t) ∂diskAreaMeasure` is bounded above by
`C * (1 - ‖z‖ ^ 2) ^ (-c)`. -/
theorem forelliRudin_disk_integral_le {t c : ℝ} (ht : -1 < t) (hc : 0 < c) :
    ∃ C > 0, ∀ z ∈ ball (0 : ℂ) 1,
      ∫ w, (1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t) ∂diskAreaMeasure ≤
        C * (1 - ‖z‖ ^ 2) ^ (-c) := by
  obtain ⟨C, hC_pos, hC⟩ := forelliRudin_disk_lintegral_le ht hc
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  have hnn : 0 ≤ᵐ[diskAreaMeasure]
      fun w ↦ (1 - ‖w‖ ^ 2) ^ t / ‖1 - z * star w‖ ^ (2 + c + t) :=
    ae_mem_ball_diskAreaMeasure.mono fun w hw ↦
      div_nonneg (Real.rpow_nonneg (by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn (integrable_forelliRudin_disk ht hc hz).1]
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_pos.le (Real.rpow_nonneg h1z2.le _)) (hC z hz)

/-- **Forelli–Rudin lower bound**: for every `0 < c`, there exists `C > 0` such that for every
`z ∈ Metric.ball (0 : ℂ) 1`,
`C * (1 - ‖z‖ ^ 2) ^ (-c) ≤ ∫ w, ‖1 - z * star w‖ ^ (-(2 + c)) ∂diskAreaMeasure`. -/
theorem forelliRudin_disk_integral_ge {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ z ∈ ball (0 : ℂ) 1,
      C * (1 - ‖z‖ ^ 2) ^ (-c) ≤ ∫ w, ‖1 - z * star w‖ ^ (-(2 + c)) ∂diskAreaMeasure := by
  refine ⟨(3 / 2 : ℝ) ^ (-(2 + c)) / 16, by positivity, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  let r : ℝ := (1 - ‖z‖) / 2
  have hr_pos : 0 < r := half_pos h1z_pos
  have hsub : ball z r ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    have hdist : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
    calc
      ‖w‖ = ‖z + (w - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
      _ < ‖z‖ + r := by linarith
      _ < 1 := by dsimp only [r]; linarith
  have hint_all : Integrable (fun w ↦ ‖1 - z * star w‖ ^ (-(2 + c))) diskAreaMeasure := by
    have h0 := integrable_forelliRudin_disk (t := 0) (c := c) (by norm_num) hc hz
    refine h0.congr ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with w _
    rw [add_zero, Real.rpow_zero, one_div, ← Real.rpow_neg (norm_nonneg _)]
  have hset_le : ∫ w in ball z r, ‖1 - z * star w‖ ^ (-(2 + c)) ∂diskAreaMeasure ≤
      ∫ w, ‖1 - z * star w‖ ^ (-(2 + c)) ∂diskAreaMeasure :=
    setIntegral_le_integral hint_all
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hpt : ∀ w ∈ ball z r,
      ((3 / 2 : ℝ) * (1 - ‖z‖ ^ 2)) ^ (-(2 + c)) ≤ ‖1 - z * star w‖ ^ (-(2 + c)) := by
    intro w hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 := hsub hw
    have hdist : ‖z - w‖ < r := by simpa [dist_eq_norm, norm_sub_rev] using hw
    have hdecomp : 1 - z * star w = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + z * star (z - w) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← Complex.mul_conj',
        ← Complex.star_def, star_sub]
      ring
    have hup : ‖1 - z * star w‖ ≤ (3 / 2 : ℝ) * (1 - ‖z‖ ^ 2) := by
      rw [hdecomp]
      calc
        ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + z * star (z - w)‖
            ≤ ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ + ‖z * star (z - w)‖ := norm_add_le _ _
        _ = (1 - ‖z‖ ^ 2) + ‖z‖ * ‖z - w‖ := by
              rw [Complex.norm_of_nonneg h1z2_pos.le, norm_mul, norm_star]
        _ ≤ (1 - ‖z‖ ^ 2) + 1 * r := by
              nlinarith [norm_nonneg z, norm_nonneg (z - w), hz1, hdist]
        _ ≤ (3 / 2 : ℝ) * (1 - ‖z‖ ^ 2) := by
              dsimp only [r]; nlinarith [norm_nonneg z]
    exact Real.rpow_le_rpow_of_nonpos (norm_one_sub_mul_star_pos hz hw_ball) hup (by linarith)
  have hmeas_ball : diskAreaMeasure (ball z r) = ENNReal.ofReal (r ^ 2) := by
    rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr hsub,
      Complex.volume_ball, ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_pow hr_pos.le,
      ← ENNReal.ofReal_mul (sq_nonneg r),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
    congr 1; field_simp [Real.pi_pos.ne']
  have hconst_le : ((3 / 2 : ℝ) * (1 - ‖z‖ ^ 2)) ^ (-(2 + c)) * r ^ 2 ≤
      ∫ w in ball z r, ‖1 - z * star w‖ ^ (-(2 + c)) ∂diskAreaMeasure := by
    have hconst_eq : ∫ _ in ball z r, ((3 / 2 : ℝ) * (1 - ‖z‖ ^ 2)) ^ (-(2 + c)) ∂diskAreaMeasure =
        ((3 / 2 : ℝ) * (1 - ‖z‖ ^ 2)) ^ (-(2 + c)) * r ^ 2 := by
      rw [setIntegral_const, Measure.real_def, hmeas_ball, ENNReal.toReal_ofReal (sq_nonneg r),
        smul_eq_mul, mul_comm]
    rw [← hconst_eq]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hint_all.integrableOn
      isOpen_ball.measurableSet hpt
  have hr2_ge : (1 - ‖z‖ ^ 2) ^ 2 / 16 ≤ r ^ 2 := by
    have hle : (1 - ‖z‖ ^ 2) / 4 ≤ r := by dsimp only [r]; nlinarith [norm_nonneg z]
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    linarith
  have hfinal : (3 / 2 : ℝ) ^ (-(2 + c)) / 16 * (1 - ‖z‖ ^ 2) ^ (-c) ≤
      ((3 / 2 : ℝ) * (1 - ‖z‖ ^ 2)) ^ (-(2 + c)) * r ^ 2 := by
    rw [Real.mul_rpow (by norm_num) h1z2_pos.le]
    calc
      (3 / 2 : ℝ) ^ (-(2 + c)) / 16 * (1 - ‖z‖ ^ 2) ^ (-c)
          = (3 / 2 : ℝ) ^ (-(2 + c)) * (1 - ‖z‖ ^ 2) ^ (-(2 + c)) * ((1 - ‖z‖ ^ 2) ^ 2 / 16) := by
            have hpow : (1 - ‖z‖ ^ 2) ^ (-(2 + c)) * (1 - ‖z‖ ^ 2) ^ 2 = (1 - ‖z‖ ^ 2) ^ (-c) := by
              rw [← Real.rpow_natCast (1 - ‖z‖ ^ 2) 2, ← Real.rpow_add h1z2_pos]; congr 1; ring
            calc
              (3 / 2 : ℝ) ^ (-(2 + c)) / 16 * (1 - ‖z‖ ^ 2) ^ (-c)
                  = (3 / 2 : ℝ) ^ (-(2 + c)) *
                      ((1 - ‖z‖ ^ 2) ^ (-(2 + c)) * (1 - ‖z‖ ^ 2) ^ 2) / 16 := by
                    rw [hpow]; ring
              _ = (3 / 2 : ℝ) ^ (-(2 + c)) * (1 - ‖z‖ ^ 2) ^ (-(2 + c)) *
                    ((1 - ‖z‖ ^ 2) ^ 2 / 16) := by ring
      _ ≤ (3 / 2 : ℝ) ^ (-(2 + c)) * (1 - ‖z‖ ^ 2) ^ (-(2 + c)) * r ^ 2 :=
            mul_le_mul_of_nonneg_left hr2_ge (by positivity)
  exact hfinal.trans (hconst_le.trans hset_le)

/-- For every `1 < q`, the Forelli–Rudin integrals
`z ↦ ∫ w, ‖1 - z * star w‖ ^ (-(2 * q)) ∂diskAreaMeasure` are unbounded on
`Metric.ball (0 : ℂ) 1`. -/
theorem not_bddAbove_forelliRudin_disk_integral {q : ℝ} (hq : 1 < q) :
    ¬ BddAbove (Set.range fun z : ball (0 : ℂ) 1 ↦
      ∫ w, ‖1 - (z : ℂ) * star w‖ ^ (-(2 * q)) ∂diskAreaMeasure) := by
  intro ⟨M, hM⟩
  have hc : 0 < 2 * q - 2 := by linarith
  obtain ⟨C, hC_pos, hge⟩ := forelliRudin_disk_integral_ge hc
  let B : ℝ := max (M / C) 1 + 1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let δ : ℝ := (B ^ (-(2 * q - 2)⁻¹)) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_one : δ < 1 := by
    have hB_gt_one : 1 < B := by dsimp only [B]; linarith [le_max_right (M / C) 1]
    have hpow_le : B ^ (-(2 * q - 2)⁻¹) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hB_gt_one.le (neg_nonpos.mpr (inv_nonneg.mpr hc.le))
    dsimp only [δ]; linarith
  let z : ℂ := ((1 - δ : ℝ) : ℂ)
  have hz : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by linarith)]
    linarith
  have h1z2_le : 1 - ‖z‖ ^ 2 ≤ 2 * δ := by
    rw [Complex.norm_of_nonneg (by linarith : 0 ≤ 1 - δ)]
    nlinarith
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hpow_ge : B ≤ (1 - ‖z‖ ^ 2) ^ (-(2 * q - 2)) := by
    have hstep := Real.rpow_le_rpow_of_nonpos h1z2_pos h1z2_le (by linarith : -(2 * q - 2) ≤ 0)
    have h2δ : 2 * δ = B ^ (-(2 * q - 2)⁻¹) := by dsimp only [δ]; ring
    rw [h2δ, ← Real.rpow_mul hB_pos.le,
      show -(2 * q - 2)⁻¹ * -(2 * q - 2) = 1 by field_simp [hc.ne'], Real.rpow_one] at hstep
    exact hstep
  have hle_M : ∫ w, ‖1 - z * star w‖ ^ (-(2 * q)) ∂diskAreaMeasure ≤ M := hM ⟨⟨z, hz⟩, rfl⟩
  have hge_z := hge z hz
  rw [show 2 + (2 * q - 2) = 2 * q by ring] at hge_z
  have hCB : C * B ≤ M := (mul_le_mul_of_nonneg_left hpow_ge hC_pos.le).trans (hge_z.trans hle_M)
  have hB_gt : M / C < B := by dsimp only [B]; linarith [le_max_left (M / C) 1]
  have : M < C * B := (div_lt_iff₀ hC_pos).mp hB_gt |>.trans_eq (mul_comm _ _)
  linarith

end ForelliRudin

/-! ### Bergman Projection, Positive Bergman Operator, and Reproducing Formula -/

section BergmanProjection

/-- The positive Bergman operator on the open unit disc:
`(posBergmanOp f)(z) = ∫⁻ w, f w / ENNReal.ofReal (‖1 - z * star w‖ ^ 2) ∂diskAreaMeasure`. -/
def posBergmanOp (f : ℂ → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ w, f w / ENNReal.ofReal (‖1 - z * star w‖ ^ 2) ∂diskAreaMeasure

/-- Definitional unfolding of `Complex.posBergmanOp`. -/
theorem posBergmanOp_def (f : ℂ → ℝ≥0∞) (z : ℂ) :
    posBergmanOp f z = ∫⁻ w, f w / ENNReal.ofReal (‖1 - z * star w‖ ^ 2) ∂diskAreaMeasure :=
  rfl

@[simp, grind =]
theorem bergmanProjL1Fun_zero_fun (z : ℂ) : bergmanProjL1Fun 0 z = 0 := by
  simp [bergmanProjL1Fun_def]

@[simp, grind =]
theorem posBergmanOp_zero (z : ℂ) : posBergmanOp 0 z = 0 := by
  simp [posBergmanOp_def]

/-- Congruence of `Complex.bergmanProjL1Fun` under almost-everywhere equality on
`diskAreaMeasure`. -/
theorem bergmanProjL1Fun_congr_ae {f g : ℂ → ℂ} (h : f =ᵐ[diskAreaMeasure] g) (z : ℂ) :
    bergmanProjL1Fun f z = bergmanProjL1Fun g z :=
  integral_congr_ae (h.mono fun _ hw ↦ by dsimp only; rw [hw])

/-- Congruence of `Complex.posBergmanOp` under almost-everywhere equality on `diskAreaMeasure`. -/
theorem posBergmanOp_congr_ae {f g : ℂ → ℝ≥0∞} (h : f =ᵐ[diskAreaMeasure] g) (z : ℂ) :
    posBergmanOp f z = posBergmanOp g z :=
  lintegral_congr_ae (h.mono fun _ hw ↦ by dsimp only; rw [hw])

/-- Pointwise domination of `Complex.bergmanProjL1Fun` by `Complex.posBergmanOp`. -/
theorem enorm_bergmanProjL1Fun_le_posBergmanOp (f : ℂ → ℂ) (z : ℂ) :
    ‖bergmanProjL1Fun f z‖ₑ ≤ posBergmanOp (fun w ↦ ‖f w‖ₑ) z := by
  rw [bergmanProjL1Fun_def, posBergmanOp_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w ↦ ?_)
  by_cases h0 : (1 - z * star w) ^ 2 = 0
  · rw [h0, div_zero, eNorm_zero]; exact bot_le
  · have hpos : 0 < ‖1 - z * star w‖ ^ 2 := by
      have hne : 1 - z * star w ≠ 0 := fun h ↦ h0 (by rw [h]; simp)
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [← ofReal_norm, norm_div, norm_pow, ENNReal.ofReal_div_of_pos hpos, ofReal_norm]

/-- Additivity of `Complex.bergmanProjL1Fun` on `L¹(diskAreaMeasure)` inside the unit disc. -/
theorem bergmanProjL1Fun_add {f g : ℂ → ℂ} (hf : Integrable f diskAreaMeasure)
    (hg : Integrable g diskAreaMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanProjL1Fun (f + g) z = bergmanProjL1Fun f z + bergmanProjL1Fun g z := by
  simp only [bergmanProjL1Fun_def, Pi.add_apply, add_div]
  exact integral_add (integrable_bergmanKernel_div hf hz) (integrable_bergmanKernel_div hg hz)

/-- Complex scalar homogeneity of `Complex.bergmanProjL1Fun`. -/
theorem bergmanProjL1Fun_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    bergmanProjL1Fun (fun w ↦ c * f w) z = c * bergmanProjL1Fun f z := by
  simp only [bergmanProjL1Fun_def, mul_div_assoc, integral_const_mul]

/-- Pointwise bound on `Complex.bergmanProjL1Fun f z` for `f ∈ L¹(diskAreaMeasure)`. -/
theorem norm_bergmanProjL1Fun_le_of_integrable {f : ℂ → ℂ} (hf : Integrable f diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖bergmanProjL1Fun f z‖ ≤ ((1 - ‖z‖) ^ 2)⁻¹ * ∫ w, ‖f w‖ ∂diskAreaMeasure := by
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  rw [bergmanProjL1Fun_def, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae (integrable_bergmanKernel_div hf hz).norm (hf.norm.const_mul _) ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
  rw [norm_div, norm_pow, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (pow_pos h1z_pos 2)
      (pow_le_pow_left₀ h1z_pos.le (norm_one_sub_mul_star_ge_one_sub hw) 2))
    (norm_nonneg _)

/-- The Bergman projection reproduces every monomial `w ↦ w ^ k` on `Metric.ball (0 : ℂ) 1`. -/
theorem bergmanProjL1Fun_pow (k : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanProjL1Fun (fun w ↦ w ^ k) z = z ^ k := by
  have h := bergmanProjL1Fun_pow_mul_star_pow k 0 hz
  have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
  simpa [div_self hne] using h

/-- **Bergman reproducing formula on `DiskBergmanSpace 1`**: for every `f : DiskBergmanSpace 1` and
every `z ∈ Metric.ball (0 : ℂ) 1`, `bergmanProjL1Fun f z = f z`. -/
theorem bergmanProjL1Fun_eq_self_of_diskBergman {f : DiskBergmanSpace 1} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanProjL1Fun f z = f z := by
  have : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩
  have hf_int : ∀ g : DiskBergmanSpace 1, Integrable (g : ℂ → ℂ) diskAreaMeasure := fun g ↦
    g.memLp.integrable (by simp)
  let Pz : DiskBergmanSpace 1 →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ bergmanProjL1Fun g z
        map_add' := fun g₁ g₂ ↦ by
          change bergmanProjL1Fun (g₁ + g₂ : ℂ → ℂ) z =
            bergmanProjL1Fun g₁ z + bergmanProjL1Fun g₂ z
          exact bergmanProjL1Fun_add (hf_int g₁) (hf_int g₂) hz
        map_smul' := fun c g ↦ by
          change bergmanProjL1Fun (fun w ↦ c * g w) z = c * bergmanProjL1Fun g z
          exact bergmanProjL1Fun_const_mul c g z }
      ((1 - ‖z‖) ^ 2)⁻¹
      fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hnorm : ∫ w, ‖g w‖ ∂diskAreaMeasure = ‖g‖ := by
          simpa using (g.norm_rpow_eq_integral).symm
        simpa [hnorm] using norm_bergmanProjL1Fun_le_of_integrable (hf_int g) hz
  have heq : Pz = DiskBergmanSpace.evalCLM 1 z hz := by
    have hsub : Submodule.span ℂ (Set.range (DiskBergmanSpace.monomial 1)) ≤
        LinearMap.eqLocus Pz.toLinearMap (DiskBergmanSpace.evalCLM 1 z hz).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change bergmanProjL1Fun (DiskBergmanSpace.monomial 1 k) z = DiskBergmanSpace.monomial 1 k z
      rw [DiskBergmanSpace.monomial_apply_of_mem 1 k hz]
      have hcongr : (DiskBergmanSpace.monomial 1 k : ℂ → ℂ) =ᵐ[diskAreaMeasure]
          fun w ↦ w ^ k :=
        ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ DiskBergmanSpace.monomial_apply_of_mem 1 k hw
      rw [bergmanProjL1Fun_congr_ae hcongr z, bergmanProjL1Fun_pow k hz]
    have hclosed : IsClosed
        (LinearMap.eqLocus Pz.toLinearMap (DiskBergmanSpace.evalCLM 1 z hz).toLinearMap :
          Set (DiskBergmanSpace 1)) :=
      isClosed_eq Pz.continuous (DiskBergmanSpace.evalCLM 1 z hz).continuous
    have huniv : (LinearMap.eqLocus Pz.toLinearMap
        (DiskBergmanSpace.evalCLM 1 z hz).toLinearMap : Set (DiskBergmanSpace 1)) = univ :=
      Set.eq_univ_of_subset (closure_minimal hsub hclosed)
        (DiskBergmanSpace.dense_span_monomial (p := 1)).closure_eq
    ext g
    have hmem : g ∈ LinearMap.eqLocus Pz.toLinearMap
        (DiskBergmanSpace.evalCLM 1 z hz).toLinearMap := by
      change g ∈ (LinearMap.eqLocus Pz.toLinearMap
        (DiskBergmanSpace.evalCLM 1 z hz).toLinearMap : Set (DiskBergmanSpace 1))
      rw [huniv]; trivial
    exact hmem
  exact DFunLike.congr_fun heq f

/-- **Bergman reproducing formula on `DiskBergmanSpace p` (`1 ≤ p`)**: for every
`f : DiskBergmanSpace p` and every `z ∈ Metric.ball (0 : ℂ) 1`, `bergmanProjL1Fun f z = f z`. -/
theorem bergmanProjL1Fun_eq_self_of_diskBergman_of_le {p : ℝ} [Fact (1 ≤ p)]
    {f : DiskBergmanSpace p} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanProjL1Fun f z = f z := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (Fact.out : (1 : ℝ) ≤ p)
  have hf1 : MemLp (f : ℂ → ℂ) (ENNReal.ofReal 1) diskAreaMeasure := by
    simpa only [ENNReal.ofReal_one] using f.memLp.mono_exponent hp1
  let f₁ : DiskBergmanSpace 1 :=
    DiskBergmanSpace.mkOfDifferentiableOn 1 f f.differentiableOn hf1
  have hcongr : (f : ℂ → ℂ) =ᵐ[diskAreaMeasure] (f₁ : ℂ → ℂ) :=
    ae_mem_ball_diskAreaMeasure.mono fun w hw ↦
      (DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 1 f f.differentiableOn hf1 hw).symm
  rw [bergmanProjL1Fun_congr_ae hcongr z, bergmanProjL1Fun_eq_self_of_diskBergman hz,
    DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 1 f f.differentiableOn hf1 hz]

end BergmanProjection

/-! ### Weighted Schur Test and $L^p$ Boundedness of $P_+$ and $P$ -/

section BergmanProjectionLp

private lemma sigmaFinite_withDensity_ofReal_diskAreaMeasure {f : ℂ → ℝ} (hf : Measurable f) :
    SigmaFinite (diskAreaMeasure.withDensity fun z ↦ ENNReal.ofReal (f z)) := by
  refine ⟨⟨{
    set := fun n ↦ {z : ℂ | ENNReal.ofReal (f z) ≤ n}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      have hm : MeasurableSet {z : ℂ | ENNReal.ofReal (f z) ≤ (n : ℝ≥0∞)} :=
        measurableSet_le (ENNReal.measurable_ofReal.comp hf) measurable_const
      rw [withDensity_apply _ hm]
      calc
        ∫⁻ z in {z : ℂ | ENNReal.ofReal (f z) ≤ (n : ℝ≥0∞)},
            ENNReal.ofReal (f z) ∂diskAreaMeasure
            ≤ ∫⁻ _ in {z : ℂ | ENNReal.ofReal (f z) ≤ (n : ℝ≥0∞)},
                (n : ℝ≥0∞) ∂diskAreaMeasure :=
              setLIntegral_mono' hm fun _ hz ↦ hz
        _ = (n : ℝ≥0∞) * diskAreaMeasure {z : ℂ | ENNReal.ofReal (f z) ≤ (n : ℝ≥0∞)} := by
              rw [setLIntegral_const]
        _ ≤ (n : ℝ≥0∞) * 1 := by
              gcongr
              exact (measure_mono (subset_univ _)).trans_eq measure_univ
        _ < ∞ := by simp
    spanning := by
      ext z
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.ofReal_lt_top (r := f z)).ne
      exact ⟨n, hn.le⟩
  }⟩⟩

private def diskWeightPow (α : ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)

private lemma measurable_diskWeightPow (α : ℝ) : Measurable (diskWeightPow α) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α)

private lemma diskWeightPow_mul (α β : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskWeightPow α z * diskWeightPow β z = diskWeightPow (α + β) z := by
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  simp only [diskWeightPow, ← ENNReal.ofReal_mul (Real.rpow_nonneg h1z.le _), ← Real.rpow_add h1z]

private lemma diskWeightPow_rpow (α r : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (diskWeightPow α z) ^ r = diskWeightPow (α * r) z := by
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  simp only [diskWeightPow, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h1z _),
    ← Real.rpow_mul h1z.le]

private lemma diskWeightPow_zero {z : ℂ} : diskWeightPow 0 z = 1 := by
  simp [diskWeightPow]

private lemma diskWeightPow_ne_top (α : ℝ) (z : ℂ) : diskWeightPow α z ≠ ∞ :=
  ENNReal.ofReal_ne_top

private def bergmanSchurKernel (α β : ℝ) (z w : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal (‖1 - z * star w‖ ^ 2))⁻¹ * diskWeightPow α z * diskWeightPow β w

private lemma measurable_bergmanSchurKernel (α β : ℝ) :
    Measurable (Function.uncurry (bergmanSchurKernel α β)) := by
  have hm1 : Measurable (fun x : ℂ × ℂ ↦ ENNReal.ofReal (‖1 - x.1 * star x.2‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.sub (continuous_fst.mul continuous_snd.star)).norm.pow 2).measurable
  exact (hm1.inv.mul ((measurable_diskWeightPow α).comp measurable_fst)).mul
    ((measurable_diskWeightPow β).comp measurable_snd)

private lemma measurable_bergmanSchurKernel_right (α β : ℝ) (z : ℂ) :
    Measurable (fun w ↦ bergmanSchurKernel α β z w) := by
  have hm1 : Measurable (fun w : ℂ ↦ ENNReal.ofReal (‖1 - z * star w‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_const.sub (continuous_const.mul continuous_star)).norm.pow 2).measurable
  exact (hm1.inv.mul measurable_const).mul (measurable_diskWeightPow β)

private lemma bergmanSchurKernel_row_le {α β γ A : ℝ} (hsum : γ + β = -α) (hA_pos : 0 < A)
    (hA : ∀ z ∈ ball (0 : ℂ) 1,
      ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-α) / ‖1 - z * star w‖ ^ (2 + α + -α))
          ∂diskAreaMeasure ≤
        ENNReal.ofReal (A * (1 - ‖z‖ ^ 2) ^ (-α)))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫⁻ w, bergmanSchurKernel α β z w ∂(diskAreaMeasure.withDensity (diskWeightPow γ)) ≤
      ENNReal.ofReal A := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_diskWeightPow γ)
    (measurable_bergmanSchurKernel_right α β z)]
  have hpt : ∀ᵐ w ∂diskAreaMeasure,
      (diskWeightPow γ * fun w ↦ bergmanSchurKernel α β z w) w =
        diskWeightPow α z *
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-α) / ‖1 - z * star w‖ ^ 2) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
    have hden_pos : 0 < ‖1 - z * star w‖ ^ 2 := sq_pos_of_pos (norm_one_sub_mul_star_pos hz hw)
    have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    dsimp only [Pi.mul_apply, bergmanSchurKernel]
    calc
      diskWeightPow γ w *
          ((ENNReal.ofReal (‖1 - z * star w‖ ^ 2))⁻¹ * diskWeightPow α z * diskWeightPow β w)
          = diskWeightPow α z *
              ((diskWeightPow γ w * diskWeightPow β w) *
                (ENNReal.ofReal (‖1 - z * star w‖ ^ 2))⁻¹) := by ring
      _ = diskWeightPow α z *
            (diskWeightPow (-α) w * (ENNReal.ofReal (‖1 - z * star w‖ ^ 2))⁻¹) := by
          rw [diskWeightPow_mul _ _ hw, hsum]
      _ = diskWeightPow α z *
            ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-α) / ‖1 - z * star w‖ ^ 2) := by
          simp only [diskWeightPow, ← ENNReal.ofReal_inv_of_pos hden_pos,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg h1w_pos.le _), div_eq_mul_inv]
  rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ (diskWeightPow_ne_top α z)]
  have hAz := hA z hz
  simp_rw [show 2 + α + -α = (2 : ℝ) by ring, Real.rpow_two] at hAz
  calc
    diskWeightPow α z *
        ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-α) / ‖1 - z * star w‖ ^ 2) ∂diskAreaMeasure
        ≤ diskWeightPow α z * ENNReal.ofReal (A * (1 - ‖z‖ ^ 2) ^ (-α)) := by gcongr
    _ = ENNReal.ofReal A * (diskWeightPow α z * diskWeightPow (-α) z) := by
          rw [ENNReal.ofReal_mul hA_pos.le]; simp only [diskWeightPow]; ring
    _ = ENNReal.ofReal A := by
          rw [diskWeightPow_mul _ _ hz, add_neg_cancel, diskWeightPow_zero, mul_one]

private lemma eLpNorm_withDensity_diskWeightPow {p α γ : ℝ} (hp : 0 < p) (hγ : γ + α * p = 0)
    {h : ℂ → ℝ≥0∞} (hh : AEMeasurable h diskAreaMeasure) :
    eLpNorm (fun z ↦ diskWeightPow α z * h z) (ENNReal.ofReal p)
        (diskAreaMeasure.withDensity (diskWeightPow γ)) =
      eLpNorm h (ENNReal.ofReal p) diskAreaMeasure := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hm_prod : AEMeasurable (fun z ↦ diskWeightPow α z * h z) diskAreaMeasure :=
    (measurable_diskWeightPow α).aemeasurable.mul hh
  have hm_ν : AEMeasurable (fun z ↦ diskWeightPow α z * h z)
      (diskAreaMeasure.withDensity (diskWeightPow γ)) :=
    hm_prod.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hm_ν.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hh.aestronglyMeasurable, hp_toReal]
  simp only [eNorm_eq_self]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_diskWeightPow γ).aemeasurable
    (hm_prod.pow_const p)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  dsimp only [Pi.mul_apply]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, diskWeightPow_rpow _ _ hz, ← mul_assoc,
    diskWeightPow_mul _ _ hz, hγ, diskWeightPow_zero, one_mul]

private lemma bergmanSchur_apply_eq {α β γ : ℝ} (hsum : γ + β + α = 0) {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g diskAreaMeasure) (z : ℂ) :
    ∫⁻ w, bergmanSchurKernel α β z w * (diskWeightPow α w * g w)
        ∂(diskAreaMeasure.withDensity (diskWeightPow γ)) =
      diskWeightPow α z * posBergmanOp g z := by
  have hm_kw : AEMeasurable (fun w ↦ bergmanSchurKernel α β z w * (diskWeightPow α w * g w))
      diskAreaMeasure :=
    (measurable_bergmanSchurKernel_right α β z).aemeasurable.mul
      ((measurable_diskWeightPow α).aemeasurable.mul hg)
  rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_diskWeightPow γ).aemeasurable hm_kw,
    posBergmanOp_def]
  have hpt : ∀ᵐ w ∂diskAreaMeasure,
      (diskWeightPow γ * fun w ↦ bergmanSchurKernel α β z w * (diskWeightPow α w * g w)) w =
        diskWeightPow α z * (g w / ENNReal.ofReal (‖1 - z * star w‖ ^ 2)) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
    dsimp only [Pi.mul_apply, bergmanSchurKernel]
    have hcancel : diskWeightPow γ w * diskWeightPow β w * diskWeightPow α w = 1 := by
      rw [diskWeightPow_mul _ _ hw, diskWeightPow_mul _ _ hw, hsum, diskWeightPow_zero]
    calc
      diskWeightPow γ w *
          ((ENNReal.ofReal (‖1 - z * star w‖ ^ 2))⁻¹ * diskWeightPow α z * diskWeightPow β w *
            (diskWeightPow α w * g w))
          = diskWeightPow α z *
              ((diskWeightPow γ w * diskWeightPow β w * diskWeightPow α w) *
                (g w * (ENNReal.ofReal (‖1 - z * star w‖ ^ 2))⁻¹)) := by ring
      _ = diskWeightPow α z * (g w / ENNReal.ofReal (‖1 - z * star w‖ ^ 2)) := by
          rw [hcancel, one_mul, div_eq_mul_inv]
  rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ (diskWeightPow_ne_top α z)]

/-- **$L^p$ boundedness of the positive Bergman operator `Complex.posBergmanOp`**: for every
`1 < p`, there exists `C > 0` such that for all `AEMeasurable g diskAreaMeasure`,
`eLpNorm (posBergmanOp g) (ENNReal.ofReal p) diskAreaMeasure ≤
  ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) diskAreaMeasure`. -/
theorem exists_eLpNorm_posBergmanOp_le {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ g : ℂ → ℝ≥0∞, AEMeasurable g diskAreaMeasure →
      eLpNorm (posBergmanOp g) (ENNReal.ofReal p) diskAreaMeasure ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) diskAreaMeasure := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1_pos
  have hpq : p + q = p * q := by dsimp only [q]; field_simp [hp1_pos.ne']; ring
  let δ : ℝ := (1 / 2 : ℝ) * min p⁻¹ q⁻¹
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hpδ_pos : 0 < p * δ := mul_pos hp0 hδ_pos
  have hqδ_pos : 0 < q * δ := mul_pos hq0 hδ_pos
  have hpδ_lt : p * δ < 1 := by
    have h1 : δ ≤ (1 / 2 : ℝ) * p⁻¹ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have h2 : p * δ ≤ p * ((1 / 2 : ℝ) * p⁻¹) := mul_le_mul_of_nonneg_left h1 hp0.le
    rw [show p * ((1 / 2 : ℝ) * p⁻¹) = 1 / 2 by field_simp [hp0.ne']] at h2
    linarith
  have hqδ_lt : q * δ < 1 := by
    have h1 : δ ≤ (1 / 2 : ℝ) * q⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have h2 : q * δ ≤ q * ((1 / 2 : ℝ) * q⁻¹) := mul_le_mul_of_nonneg_left h1 hq0.le
    rw [show q * ((1 / 2 : ℝ) * q⁻¹) = 1 / 2 by field_simp [hq0.ne']] at h2
    linarith
  obtain ⟨A, hA_pos, hA⟩ := forelliRudin_disk_lintegral_le (t := -(q * δ)) (c := q * δ)
    (by linarith) hqδ_pos
  obtain ⟨B, hB_pos, hB⟩ := forelliRudin_disk_lintegral_le (t := -(p * δ)) (c := p * δ)
    (by linarith) hpδ_pos
  let C : ℝ := A ^ (1 - p⁻¹) * B ^ p⁻¹
  have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
  refine ⟨C, hC_pos, fun g hg ↦ ?_⟩
  let γ : ℝ := -(p * q * δ)
  let ν : Measure ℂ := diskAreaMeasure.withDensity (diskWeightPow γ)
  have : SigmaFinite ν := sigmaFinite_withDensity_ofReal_diskAreaMeasure
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const γ)
  have hae_ball_ν : ∀ᵐ z ∂ν, z ∈ ball (0 : ℂ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le ae_mem_ball_diskAreaMeasure
  have hG_meas : AEMeasurable (fun w ↦ diskWeightPow (q * δ) w * g w) ν :=
    ((measurable_diskWeightPow _).aemeasurable.mul hg).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hrow : ∀ᵐ z ∂ν, ∫⁻ w, bergmanSchurKernel (q * δ) (p * δ) z w ∂ν ≤ ENNReal.ofReal A :=
    hae_ball_ν.mono fun z hz ↦
      bergmanSchurKernel_row_le (by dsimp only [γ]; nlinarith [hpq]) hA_pos hA hz
  have hcol : ∀ᵐ w ∂ν, ∫⁻ z, bergmanSchurKernel (q * δ) (p * δ) z w ∂ν ≤ ENNReal.ofReal B := by
    refine hae_ball_ν.mono fun w hw ↦ ?_
    have hsymm : (fun z ↦ bergmanSchurKernel (q * δ) (p * δ) z w) =
        fun z ↦ bergmanSchurKernel (p * δ) (q * δ) w z := by
      ext z; dsimp only [bergmanSchurKernel]; rw [norm_one_sub_mul_star_symm z w]; ring
    rw [hsymm]
    exact bergmanSchurKernel_row_le (by dsimp only [γ]; nlinarith [hpq]) hB_pos hB hw
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp.le
  have hschur := TauCeti.eLpNorm_lintegral_mul_le
    (measurable_bergmanSchurKernel (q * δ) (p * δ)).aemeasurable hG_meas hp_enn hrow hcol
  have hpos_meas : AEMeasurable (posBergmanOp g) diskAreaMeasure := by
    have hm1 : Measurable (fun x : ℂ × ℂ ↦ ENNReal.ofReal (‖1 - x.1 * star x.2‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_const.sub (continuous_fst.mul continuous_snd.star)).norm.pow 2).measurable
    exact (hg.comp_snd.div hm1.aemeasurable).lintegral_prod_right'
  have hT_fun : (fun z ↦ ∫⁻ w, bergmanSchurKernel (q * δ) (p * δ) z w *
      (diskWeightPow (q * δ) w * g w) ∂ν) = fun z ↦ diskWeightPow (q * δ) z * posBergmanOp g z :=
    funext fun z ↦ bergmanSchur_apply_eq (by dsimp only [γ]; nlinarith [hpq]) hg z
  have hlhs : eLpNorm (fun z ↦ ∫⁻ w, bergmanSchurKernel (q * δ) (p * δ) z w *
        (diskWeightPow (q * δ) w * g w) ∂ν) (ENNReal.ofReal p) ν =
      eLpNorm (posBergmanOp g) (ENNReal.ofReal p) diskAreaMeasure := by
    rw [hT_fun]
    exact eLpNorm_withDensity_diskWeightPow hp0 (by dsimp only [γ]; ring) hpos_meas
  have hrhs : eLpNorm (fun w ↦ diskWeightPow (q * δ) w * g w) (ENNReal.ofReal p) ν =
      eLpNorm g (ENNReal.ofReal p) diskAreaMeasure :=
    eLpNorm_withDensity_diskWeightPow hp0 (by dsimp only [γ]; ring) hg
  have hconst_eq : (ENNReal.ofReal A) ^ (1 - (ENNReal.ofReal p).toReal⁻¹) *
        (ENNReal.ofReal B) ^ (ENNReal.ofReal p).toReal⁻¹ = ENNReal.ofReal C := by
    rw [ENNReal.toReal_ofReal hp0.le, ENNReal.ofReal_rpow_of_pos hA_pos,
      ENNReal.ofReal_rpow_of_pos hB_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg hA_pos.le _)]
  rw [hlhs, hrhs, hconst_eq] at hschur
  exact hschur

/-- **$L^p$ boundedness of the positive Bergman operator on `ℂ`-valued functions**: for every
`1 < p`, there exists `C > 0` such that for every `AEStronglyMeasurable f diskAreaMeasure`,
`eLpNorm (fun z ↦ ∫⁻ w, ‖f w‖ₑ / ENNReal.ofReal (‖1 - z * star w‖ ^ 2) ∂diskAreaMeasure)
  (ENNReal.ofReal p) diskAreaMeasure` is at most
`ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) diskAreaMeasure`. -/
theorem exists_eLpNorm_posBergman_le {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ f : ℂ → ℂ, AEStronglyMeasurable f diskAreaMeasure →
      eLpNorm (fun z ↦ ∫⁻ w, ‖f w‖ₑ / ENNReal.ofReal (‖1 - z * star w‖ ^ 2) ∂diskAreaMeasure)
          (ENNReal.ofReal p) diskAreaMeasure ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) diskAreaMeasure := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_posBergmanOp_le hp
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  have h := hC (fun w ↦ ‖f w‖ₑ) hf.eNorm
  have hnorm : eLpNorm (fun w ↦ ‖f w‖ₑ) (ENNReal.ofReal p) diskAreaMeasure =
      eLpNorm f (ENNReal.ofReal p) diskAreaMeasure :=
    eLpNorm_eNorm f hf
  have hfun : (fun z ↦ ∫⁻ w, ‖f w‖ₑ / ENNReal.ofReal (‖1 - z * star w‖ ^ 2) ∂diskAreaMeasure) =
      posBergmanOp (fun w ↦ ‖f w‖ₑ) := funext fun _ ↦ rfl
  rw [hfun, ← hnorm]
  exact h

/-- **$L^p$ boundedness of the Bergman projection**: for every `1 < p`, there exists `C > 0` such
that for every `AEStronglyMeasurable f diskAreaMeasure`,
`eLpNorm (bergmanProjL1Fun f) (ENNReal.ofReal p) diskAreaMeasure ≤
  ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) diskAreaMeasure`. -/
theorem exists_eLpNorm_bergmanProjL1Fun_le {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ f : ℂ → ℂ, AEStronglyMeasurable f diskAreaMeasure →
      eLpNorm (bergmanProjL1Fun f) (ENNReal.ofReal p) diskAreaMeasure ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) diskAreaMeasure := by
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_posBergman_le hp
  refine ⟨C, hC_pos, fun f hf ↦ ?_⟩
  by_cases htop : eLpNorm f (ENNReal.ofReal p) diskAreaMeasure = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  · have hmem : MemLp f (ENNReal.ofReal p) diskAreaMeasure := lt_top_iff_ne_top.mpr htop
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      simpa using ENNReal.ofReal_le_ofReal hp.le
    have hint : Integrable f diskAreaMeasure :=
      memLp_one_iff_integrable.mp (hmem.mono_exponent hp1)
    have hbp_meas : AEStronglyMeasurable (bergmanProjL1Fun f) diskAreaMeasure :=
      aestronglyMeasurable_diskAreaMeasure_of_continuousOn
        (differentiableOn_bergmanProjL1Fun hint).continuousOn
    refine (eLpNorm_mono_eNorm hbp_meas fun z ↦ ?_).trans (hC f hf)
    simpa [eNorm_eq_self, posBergmanOp_def] using enorm_bergmanProjL1Fun_le_posBergmanOp f z

/-- For every `1 < p`, the Bergman projection maps `L^p(diskAreaMeasure)` into itself. -/
theorem memLp_bergmanProjL1Fun {p : ℝ} (hp : 1 < p) {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) diskAreaMeasure) :
    MemLp (bergmanProjL1Fun f) (ENNReal.ofReal p) diskAreaMeasure := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_bergmanProjL1Fun_le hp
  exact (hC f hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- The Bergman projection as a bounded `ℂ`-linear operator from
`Lp ℂ (ENNReal.ofReal p) diskAreaMeasure` onto `DiskBergmanSpace p` for `1 < p`. -/
def bergmanProjToBergmanCLM (p : ℝ) (hp : 1 < p) [Fact (1 ≤ p)] :
    Lp ℂ (ENNReal.ofReal p) diskAreaMeasure →L[ℂ] DiskBergmanSpace p := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp.le
  have hint : ∀ f : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure,
      Integrable (f : ℂ → ℂ) diskAreaMeasure := fun f ↦
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent hp1)
  let hbound := exists_eLpNorm_bergmanProjL1Fun_le hp
  let C : ℝ := Classical.choose hbound
  have hC : 0 < C ∧ ∀ f : ℂ → ℂ, AEStronglyMeasurable f diskAreaMeasure →
      eLpNorm (bergmanProjL1Fun f) (ENNReal.ofReal p) diskAreaMeasure ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) diskAreaMeasure :=
    Classical.choose_spec hbound
  refine LinearMap.mkContinuous
    { toFun := fun f ↦
        DiskBergmanSpace.mkOfDifferentiableOn p (bergmanProjL1Fun f)
          (differentiableOn_bergmanProjL1Fun (hint f))
          (memLp_bergmanProjL1Fun hp (Lp.memLp f))
      map_add' := fun f g ↦ by
        apply DiskBergmanSpace.ext
        intro z hz
        rw [DiskBergmanSpace.add_apply,
          DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
          DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
          DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
          bergmanProjL1Fun_congr_ae (Lp.coeFn_add f g) z]
        exact bergmanProjL1Fun_add (hint f) (hint g) hz
      map_smul' := fun c f ↦ by
        apply DiskBergmanSpace.ext
        intro z hz
        rw [RingHom.id_apply, DiskBergmanSpace.smul_apply,
          DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
          DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
          bergmanProjL1Fun_congr_ae (Lp.coeFn_smul c f) z]
        exact bergmanProjL1Fun_const_mul c f z }
    C
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [DiskBergmanSpace.norm_eq_eLpNorm, Lp.norm_def]
      have hcongr : eLpNorm
          (DiskBergmanSpace.mkOfDifferentiableOn p (bergmanProjL1Fun f)
            (differentiableOn_bergmanProjL1Fun (hint f))
            (memLp_bergmanProjL1Fun hp (Lp.memLp f)) : ℂ → ℂ)
          (ENNReal.ofReal p) diskAreaMeasure =
          eLpNorm (bergmanProjL1Fun f) (ENNReal.ofReal p) diskAreaMeasure :=
        eLpNorm_congr_ae <| ae_mem_ball_diskAreaMeasure.mono fun z hz ↦
          DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz
      rw [hcongr]
      have hle := hC.2 f (Lp.aestronglyMeasurable f)
      have htoReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.1.le] using htoReal

/-- Pointwise evaluation of `Complex.bergmanProjToBergmanCLM` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem bergmanProjToBergmanCLM_apply_of_mem (p : ℝ) (hp : 1 < p) [Fact (1 ≤ p)]
    (f : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanProjToBergmanCLM p hp f z = bergmanProjL1Fun f z := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp.le
  have hint : Integrable (f : ℂ → ℂ) diskAreaMeasure :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent hp1)
  exact DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem p (bergmanProjL1Fun f)
    (differentiableOn_bergmanProjL1Fun hint) (memLp_bergmanProjL1Fun hp (Lp.memLp f)) hz

/-- `Complex.bergmanProjToBergmanCLM` is a left inverse to `Complex.DiskBergmanSpace.toLp`. -/
@[simp]
theorem bergmanProjToBergmanCLM_toLp (p : ℝ) (hp : 1 < p) [Fact (1 ≤ p)]
    (f : DiskBergmanSpace p) :
    bergmanProjToBergmanCLM p hp (DiskBergmanSpace.toLp p f) = f := by
  apply DiskBergmanSpace.ext
  intro z hz
  rw [bergmanProjToBergmanCLM_apply_of_mem p hp _ hz,
    bergmanProjL1Fun_congr_ae (DiskBergmanSpace.toLp_coeFn_ae f) z]
  exact bergmanProjL1Fun_eq_self_of_diskBergman_of_le hz

/-- The Bergman projection as a bounded `ℂ`-linear endomorphism of
`Lp ℂ (ENNReal.ofReal p) diskAreaMeasure` for `1 < p`. -/
def bergmanProjCLM (p : ℝ) (hp : 1 < p) [Fact (1 ≤ p)] :
    Lp ℂ (ENNReal.ofReal p) diskAreaMeasure →L[ℂ] Lp ℂ (ENNReal.ofReal p) diskAreaMeasure :=
  (DiskBergmanSpace.toLp p).toContinuousLinearMap.comp (bergmanProjToBergmanCLM p hp)

/-- Definitional expansion of `Complex.bergmanProjCLM`. -/
theorem bergmanProjCLM_def (p : ℝ) (hp : 1 < p) [Fact (1 ≤ p)] :
    bergmanProjCLM p hp =
      (DiskBergmanSpace.toLp p).toContinuousLinearMap.comp (bergmanProjToBergmanCLM p hp) :=
  rfl

/-- Almost-everywhere evaluation of `Complex.bergmanProjCLM`. -/
theorem bergmanProjCLM_coeFn_ae (p : ℝ) (hp : 1 < p) [Fact (1 ≤ p)]
    (f : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) :
    (bergmanProjCLM p hp f : ℂ → ℂ) =ᵐ[diskAreaMeasure] bergmanProjL1Fun f := by
  filter_upwards [DiskBergmanSpace.toLp_coeFn_ae (bergmanProjToBergmanCLM p hp f),
    ae_mem_ball_diskAreaMeasure] with z hz hball
  rw [bergmanProjCLM_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    hz, bergmanProjToBergmanCLM_apply_of_mem p hp f hball]

/-- Idempotence of `Complex.bergmanProjCLM`: `P (P f) = P f`. -/
@[simp]
theorem bergmanProjCLM_idem (p : ℝ) (hp : 1 < p) [Fact (1 ≤ p)]
    (f : Lp ℂ (ENNReal.ofReal p) diskAreaMeasure) :
    bergmanProjCLM p hp (bergmanProjCLM p hp f) = bergmanProjCLM p hp f := by
  simp only [bergmanProjCLM_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, bergmanProjToBergmanCLM_toLp]

end BergmanProjectionLp

end Complex
