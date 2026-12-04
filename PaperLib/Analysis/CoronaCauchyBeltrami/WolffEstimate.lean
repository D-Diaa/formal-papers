module

public import PaperLib.Analysis.CoronaCauchyBeltrami.PolarGreen
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Littlewood–Paley, Wolff Subharmonic Bounds, and Smooth Koszul Data

Helper module for Wolff's $\bar{\partial}$ proof of Carleson's corona theorem (`WolffCoronaH.lean`).

Provides:
- `Complex.littlewood_paley_le`: $4 \iint r \log(1/r) |h'|^2 \le \|h\|_{L^2(\mathbb{T})}^2$.
- `Complex.wolff_subharmonic_bound`:
  $4 \iint r \log(1/r) (\sum_l |f_l'|^2) |h|^2 \le 4 n \|h\|_{L^2(\mathbb{T})}^2$.
- `Complex.koszul_properties`: exact Wirtinger bounds
  $|G_{j,k}| \le 2 \delta^{-3} \sqrt{D}$ and $|\partial G_{j,k}| \le 6 \delta^{-4} D$
  for the Koszul 1-forms $G_{j,k} = \varphi_j \bar{\partial}\varphi_k$.
-/

@[expose] public section

open Set Metric Filter MeasureTheory Topology
open scoped ComplexConjugate Real

namespace Complex

section LittlewoodPaleyAndWolff

lemma contDiffOn_real_of_hol {h : ℂ → ℂ} {R : ℝ} {m : WithTop ℕ∞}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R)) :
    ContDiffOn ℝ m h (ball (0 : ℂ) R) :=
  (hh.contDiffOn isOpen_ball).restrict_scalars ℝ

private lemma wD_wDBar_norm_sq_hol {h : ℂ → ℂ} {R : ℝ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R)) :
    ContDiffOn ℝ 2 (fun z ↦ h z * conj (h z)) (ball (0 : ℂ) R) ∧
      ∀ z ∈ ball (0 : ℂ) R,
        wD (wDBar (fun w ↦ h w * conj (h w))) z = ((‖deriv h z‖ ^ 2 : ℝ) : ℂ) := by
  have hcd : ContDiffOn ℝ 2 h (ball (0 : ℂ) R) := contDiffOn_real_of_hol hh
  have hconj_cd : ContDiffOn ℝ 2 (fun z ↦ conj (h z)) (ball (0 : ℂ) R) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hcd
  refine ⟨hcd.mul hconj_cd, fun z hz ↦ ?_⟩
  have hbar_ev : wDBar (fun w ↦ h w * conj (h w)) =ᶠ[𝓝 z]
      fun w ↦ h w * conj (deriv h w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hhw : DifferentiableAt ℂ h w := hh.differentiableAt (isOpen_ball.mem_nhds hw)
    have hhwR : DifferentiableAt ℝ h w := hhw.restrictScalars ℝ
    have hcwR : DifferentiableAt ℝ (fun ζ ↦ conj (h ζ)) w :=
      Complex.conjCLE.differentiableAt.comp w hhwR
    rw [wDBar_mul hhwR hcwR, wDBar_conj hhwR, wD_of_differentiableAt hhw,
      wDBar_of_differentiableAt hhw, zero_mul, add_zero]
  rw [wD_congr_of_eventuallyEq hbar_ev]
  have hhz : DifferentiableAt ℂ h z := hh.differentiableAt (isOpen_ball.mem_nhds hz)
  have hdh : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) R) := hh.deriv isOpen_ball
  have hdhz : DifferentiableAt ℂ (deriv h) z := hdh.differentiableAt (isOpen_ball.mem_nhds hz)
  have hdhzR : DifferentiableAt ℝ (deriv h) z := hdhz.restrictScalars ℝ
  have hcdhzR : DifferentiableAt ℝ (fun ζ ↦ conj (deriv h ζ)) z :=
    Complex.conjCLE.differentiableAt.comp z hdhzR
  rw [wD_mul (hhz.restrictScalars ℝ) hcdhzR, wD_conj hdhzR, wDBar_of_differentiableAt hdhz,
    map_zero, mul_zero, zero_add, wD_of_differentiableAt hhz, Complex.mul_conj',
    ← Complex.ofReal_pow]

private lemma littlewood_paley_eq {h : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R)) :
    (∫ t in (0 : ℝ)..1, ‖h (circPt t)‖ ^ 2) - ‖h 0‖ ^ 2 =
      4 * ∫ r in (0 : ℝ)..1,
        r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1, ‖deriv h ((r : ℂ) * circPt t)‖ ^ 2 := by
  obtain ⟨hcd, hlap⟩ := wD_wDBar_norm_sq_hol hh
  have hpg := polar_green_identity hR hcd
  have hlhs : (∫ t in (0 : ℝ)..1, h (circPt t) * conj (h (circPt t))) - h 0 * conj (h 0) =
      (((∫ t in (0 : ℝ)..1, ‖h (circPt t)‖ ^ 2) - ‖h 0‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, intervalIntegral.integral_ofReal]
    push_cast; rfl
  have hrhs : 4 * ∫ r in (0 : ℝ)..1, (((r * Real.log (1 / r) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1, wD (wDBar (fun w ↦ h w * conj (h w))) ((r : ℂ) * circPt t)) =
      ((4 * ∫ r in (0 : ℝ)..1, r * Real.log (1 / r) *
        ∫ t in (0 : ℝ)..1, ‖deriv h ((r : ℂ) * circPt t)‖ ^ 2 : ℝ) : ℂ) := by
    have hcongr : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        (((r * Real.log (1 / r) : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..1, wD (wDBar (fun w ↦ h w * conj (h w))) ((r : ℂ) * circPt t)) =
        (((r * Real.log (1 / r) *
          ∫ t in (0 : ℝ)..1, ‖deriv h ((r : ℂ) * circPt t)‖ ^ 2 : ℝ) : ℂ)) := by
      intro r hr
      rw [Set.uIcc_of_le zero_le_one] at hr
      have hinner : ∫ t in (0 : ℝ)..1,
            wD (wDBar (fun w ↦ h w * conj (h w))) ((r : ℂ) * circPt t) =
          (((∫ t in (0 : ℝ)..1, ‖deriv h ((r : ℂ) * circPt t)‖ ^ 2 : ℝ) : ℂ)) := by
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun t _ ↦ hlap _ ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circPt,
          mul_one, abs_of_nonneg hr.1]
        exact hr.2.trans_lt hR
      rw [hinner]; push_cast; rfl
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal]
    push_cast; rfl
  rw [hlhs, hrhs] at hpg
  exact Complex.ofReal_injective hpg

lemma littlewood_paley_le {h : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R)) :
    4 * ∫ r in (0 : ℝ)..1,
        r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1, ‖deriv h ((r : ℂ) * circPt t)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖h (circPt t)‖ ^ 2 := by
  rw [← littlewood_paley_eq hR hh]
  linarith [sq_nonneg ‖h 0‖]

lemma r_mul_log_inv_nonneg {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ r * Real.log (1 / r) := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    have h1r : 1 ≤ 1 / r := (one_le_div hpos).mpr hr.2
    exact mul_nonneg hr.1 (Real.log_nonneg h1r)

private lemma cont_r_mul_log_inv :
    ContinuousOn (fun r : ℝ ↦ r * Real.log (1 / r)) (Set.Icc 0 1) := by
  have hlog_lim0 : Tendsto (fun x : ℝ ↦ x * Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x * x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simpa [one_div, Real.log_inv, mul_comm, mul_neg] using h1.neg
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0
    rw [ContinuousWithinAt, zero_mul, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlog_lim0 ε hε
    refine ⟨δ, hδ, fun x hx hdx ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simpa using hε
    · exact hlt (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hdx
  · have hpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
    exact (continuousAt_id.mul ((continuousAt_const.div continuousAt_id hpos.ne').log
      (div_pos one_pos hpos).ne')).continuousWithinAt

private lemma continuousOn_polar_avg {F : ℂ → ℝ} {R : ℝ} (hR : 1 < R)
    (hF : ContinuousOn F (ball (0 : ℂ) R)) :
    ContinuousOn (fun r : ℝ ↦ ∫ t in (0 : ℝ)..1, F ((r : ℂ) * circPt t))
      (Set.Icc 0 1) := by
  have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * circPt p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (continuous_circPt.comp continuous_snd)
  have hcont2 : ContinuousOn (fun p : ℝ × ℝ ↦ F ((p.1 : ℂ) * circPt p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hF.comp hmap.continuousOn fun p hp ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circPt,
        mul_one, abs_of_nonneg hp.1.1]
      exact hp.1.2.trans_lt hR
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont2
  intro r₀ hr₀
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ B) ?_ ?_ ?_ ?_
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
      ((hcont2.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
        ⟨hr, by rwa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht⟩).mono
          Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦
      Eventually.of_forall fun t ht ↦ by
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
          rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
        exact hB (r, t) ⟨hr, ht'⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t ht ↦ by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
      exact hcont2.comp (continuousOn_id.prodMk continuousOn_const)
        (fun r hr ↦ ⟨hr, ht'⟩) r₀ hr₀

lemma intervalIntegrable_polar_weight {F : ℂ → ℝ} {R : ℝ} (hR : 1 < R)
    (hF : ContinuousOn F (ball (0 : ℂ) R)) :
    IntervalIntegrable
      (fun r : ℝ ↦ r * Real.log (1 / r) * ∫ t in (0 : ℝ)..1, F ((r : ℂ) * circPt t))
      volume 0 1 :=
  ((cont_r_mul_log_inv.mul (continuousOn_polar_avg hR hF)).mono
    (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable

lemma continuousOn_polar_circle {F : ℂ → ℝ} {R : ℝ} (hR : 1 < R)
    (hF : ContinuousOn F (ball (0 : ℂ) R)) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun t : ℝ ↦ F ((r : ℂ) * circPt t)) :=
  hF.comp_continuous (continuous_const.mul continuous_circPt) fun t ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circPt,
      mul_one, abs_of_nonneg hr.1]
    exact hr.2.trans_lt hR

lemma wolff_subharmonic_bound {n : ℕ} {R : ℝ} (hR : 1 < R)
    {f : Fin n → ℂ → ℂ} (hf_hol : ∀ l, DifferentiableOn ℂ (f l) (ball (0 : ℂ) R))
    (hf_le : ∀ l, ∀ z ∈ ball (0 : ℂ) R, ‖f l z‖ ≤ 1)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) R)) :
    4 * ∫ r in (0 : ℝ)..1,
        r * Real.log (1 / r) *
          ∫ t in (0 : ℝ)..1,
            (∑ l : Fin n, ‖deriv (f l) ((r : ℂ) * circPt t)‖ ^ 2) *
              ‖h ((r : ℂ) * circPt t)‖ ^ 2 ≤
      4 * (n : ℝ) * ∫ t in (0 : ℝ)..1, ‖h (circPt t)‖ ^ 2 := by
  have hh_cont : ContinuousOn (fun z ↦ ‖deriv h z‖ ^ 2) (ball (0 : ℂ) R) :=
    ((hh.deriv isOpen_ball).continuousOn.norm).pow 2
  have hterm : ∀ l : Fin n,
      4 * ∫ r in (0 : ℝ)..1,
          r * Real.log (1 / r) *
            ∫ t in (0 : ℝ)..1,
              ‖deriv (f l) ((r : ℂ) * circPt t)‖ ^ 2 * ‖h ((r : ℂ) * circPt t)‖ ^ 2 ≤
        4 * ∫ t in (0 : ℝ)..1, ‖h (circPt t)‖ ^ 2 := by
    intro l
    have hfh : DifferentiableOn ℂ (fun z ↦ f l z * h z) (ball (0 : ℂ) R) :=
      (hf_hol l).mul hh
    have hlp1 := littlewood_paley_le hR hfh
    have hlp2 := littlewood_paley_le hR hh
    have hfl_c : ContinuousOn
        (fun z ↦ ‖deriv (f l) z‖ ^ 2 * ‖h z‖ ^ 2) (ball (0 : ℂ) R) :=
      (((hf_hol l).deriv isOpen_ball).continuousOn.norm.pow 2).mul (hh.continuousOn.norm.pow 2)
    have hfh_c : ContinuousOn
        (fun z ↦ ‖deriv (fun w ↦ f l w * h w) z‖ ^ 2) (ball (0 : ℂ) R) :=
      ((hfh.deriv isOpen_ball).continuousOn.norm).pow 2
    have hpt_int : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        (∫ t in (0 : ℝ)..1,
            ‖deriv (f l) ((r : ℂ) * circPt t)‖ ^ 2 * ‖h ((r : ℂ) * circPt t)‖ ^ 2) ≤
          2 * (∫ t in (0 : ℝ)..1,
                ‖deriv (fun w ↦ f l w * h w) ((r : ℂ) * circPt t)‖ ^ 2) +
            2 * (∫ t in (0 : ℝ)..1, ‖deriv h ((r : ℂ) * circPt t)‖ ^ 2) := by
      intro r hr
      have h1 := (continuousOn_polar_circle hR hfl_c hr).intervalIntegrable (μ := volume) 0 1
      have h2 := (continuousOn_polar_circle hR hfh_c hr).intervalIntegrable (μ := volume) 0 1
      have h3 := (continuousOn_polar_circle hR hh_cont hr).intervalIntegrable (μ := volume) 0 1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (h2.const_mul 2) (h3.const_mul 2)]
      refine intervalIntegral.integral_mono_on zero_le_one h1
        ((h2.const_mul 2).add (h3.const_mul 2)) fun t _ ↦ ?_
      set z : ℂ := (r : ℂ) * circPt t
      have hz : z ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circPt,
          mul_one, abs_of_nonneg hr.1]
        exact hr.2.trans_lt hR
      have hd_mul : deriv (fun w ↦ f l w * h w) z =
          deriv (f l) z * h z + f l z * deriv h z :=
        ((hf_hol l).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
          (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt |>.deriv
      have hsub : deriv (f l) z * h z =
          deriv (fun w ↦ f l w * h w) z - f l z * deriv h z := by
        rw [hd_mul]; ring
      have hnorm : ‖deriv (f l) z‖ * ‖h z‖ ≤
          ‖deriv (fun w ↦ f l w * h w) z‖ + ‖deriv h z‖ := by
        calc ‖deriv (f l) z‖ * ‖h z‖ = ‖deriv (f l) z * h z‖ := (norm_mul _ _).symm
          _ = ‖deriv (fun w ↦ f l w * h w) z - f l z * deriv h z‖ := by rw [hsub]
          _ ≤ ‖deriv (fun w ↦ f l w * h w) z‖ + ‖f l z * deriv h z‖ := norm_sub_le _ _
          _ = ‖deriv (fun w ↦ f l w * h w) z‖ + ‖f l z‖ * ‖deriv h z‖ := by
              rw [norm_mul]
          _ ≤ ‖deriv (fun w ↦ f l w * h w) z‖ + 1 * ‖deriv h z‖ := by
              gcongr; exact hf_le l z hz
          _ = ‖deriv (fun w ↦ f l w * h w) z‖ + ‖deriv h z‖ := by rw [one_mul]
      have hsq : (‖deriv (f l) z‖ * ‖h z‖) ^ 2 ≤
          2 * ‖deriv (fun w ↦ f l w * h w) z‖ ^ 2 + 2 * ‖deriv h z‖ ^ 2 := by
        nlinarith [mul_nonneg (norm_nonneg (deriv (f l) z)) (norm_nonneg (h z)),
          norm_nonneg (deriv (fun w ↦ f l w * h w) z), norm_nonneg (deriv h z),
          sq_nonneg (‖deriv (fun w ↦ f l w * h w) z‖ - ‖deriv h z‖)]
      simpa [mul_pow] using hsq
    have hint1 := intervalIntegrable_polar_weight hR hfl_c
    have hint2 := intervalIntegrable_polar_weight hR hfh_c
    have hint3 := intervalIntegrable_polar_weight hR hh_cont
    have houter :
        (∫ r in (0 : ℝ)..1,
            r * Real.log (1 / r) *
              ∫ t in (0 : ℝ)..1,
                ‖deriv (f l) ((r : ℂ) * circPt t)‖ ^ 2 *
                  ‖h ((r : ℂ) * circPt t)‖ ^ 2) ≤
          2 * (∫ r in (0 : ℝ)..1,
                r * Real.log (1 / r) *
                  ∫ t in (0 : ℝ)..1,
                    ‖deriv (fun w ↦ f l w * h w) ((r : ℂ) * circPt t)‖ ^ 2) +
            2 * (∫ r in (0 : ℝ)..1,
                r * Real.log (1 / r) *
                  ∫ t in (0 : ℝ)..1, ‖deriv h ((r : ℂ) * circPt t)‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint2.const_mul 2) (hint3.const_mul 2)]
      refine intervalIntegral.integral_mono_on zero_le_one hint1
        ((hint2.const_mul 2).add (hint3.const_mul 2)) fun r hr ↦ ?_
      have hw := r_mul_log_inv_nonneg hr
      have hle := mul_le_mul_of_nonneg_left (hpt_int r hr) hw
      linarith
    have hbdry : (∫ t in (0 : ℝ)..1, ‖f l (circPt t) * h (circPt t)‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..1, ‖h (circPt t)‖ ^ 2 := by
      have hc1 : Continuous (fun t : ℝ ↦ ‖f l (circPt t) * h (circPt t)‖ ^ 2) := by
        simpa using continuousOn_polar_circle hR (hfh.continuousOn.norm.pow 2)
          ⟨zero_le_one, le_rfl⟩
      have hc2 : Continuous (fun t : ℝ ↦ ‖h (circPt t)‖ ^ 2) := by
        simpa using continuousOn_polar_circle hR (hh.continuousOn.norm.pow 2)
          ⟨zero_le_one, le_rfl⟩
      refine intervalIntegral.integral_mono_on zero_le_one (hc1.intervalIntegrable 0 1)
        (hc2.intervalIntegrable 0 1) fun t _ ↦ ?_
      have hmem : circPt t ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, norm_circPt]; exact hR
      rw [norm_mul, mul_pow]
      have hf1 : ‖f l (circPt t)‖ ^ 2 ≤ 1 := by
        nlinarith [hf_le l (circPt t) hmem, norm_nonneg (f l (circPt t))]
      nlinarith [sq_nonneg ‖h (circPt t)‖]
    linarith
  have hsum_eq :
      (∫ r in (0 : ℝ)..1,
          r * Real.log (1 / r) *
            ∫ t in (0 : ℝ)..1,
              (∑ l : Fin n, ‖deriv (f l) ((r : ℂ) * circPt t)‖ ^ 2) *
                ‖h ((r : ℂ) * circPt t)‖ ^ 2) =
        ∑ l : Fin n, ∫ r in (0 : ℝ)..1,
          r * Real.log (1 / r) *
            ∫ t in (0 : ℝ)..1,
              ‖deriv (f l) ((r : ℂ) * circPt t)‖ ^ 2 *
                ‖h ((r : ℂ) * circPt t)‖ ^ 2 := by
    have hterm_int : ∀ l : Fin n, IntervalIntegrable
        (fun r : ℝ ↦ r * Real.log (1 / r) *
          ∫ t in (0 : ℝ)..1,
            ‖deriv (f l) ((r : ℂ) * circPt t)‖ ^ 2 * ‖h ((r : ℂ) * circPt t)‖ ^ 2)
        volume 0 1 := fun l ↦
      intervalIntegrable_polar_weight hR
        ((((hf_hol l).deriv isOpen_ball).continuousOn.norm.pow 2).mul (hh.continuousOn.norm.pow 2))
    rw [← intervalIntegral.integral_finsetSum fun l _ ↦ hterm_int l]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    rw [← Finset.mul_sum]
    congr 1
    have hinner_int : ∀ l : Fin n, IntervalIntegrable
        (fun t : ℝ ↦
          ‖deriv (f l) ((r : ℂ) * circPt t)‖ ^ 2 * ‖h ((r : ℂ) * circPt t)‖ ^ 2)
        volume 0 1 := fun l ↦
      (continuousOn_polar_circle hR
        ((((hf_hol l).deriv isOpen_ball).continuousOn.norm.pow 2).mul
          (hh.continuousOn.norm.pow 2)) hr).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_finsetSum fun l _ ↦ hinner_int l]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [Finset.sum_mul]
  rw [hsum_eq, Finset.mul_sum]
  calc ∑ l : Fin n,
        4 * ∫ r in (0 : ℝ)..1,
          r * Real.log (1 / r) *
            ∫ t in (0 : ℝ)..1,
              ‖deriv (f l) ((r : ℂ) * circPt t)‖ ^ 2 * ‖h ((r : ℂ) * circPt t)‖ ^ 2
      ≤ ∑ _l : Fin n, (4 * ∫ t in (0 : ℝ)..1, ‖h (circPt t)‖ ^ 2) :=
        Finset.sum_le_sum fun l _ ↦ hterm l
    _ = 4 * (n : ℝ) * ∫ t in (0 : ℝ)..1, ‖h (circPt t)‖ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

end LittlewoodPaleyAndWolff

/-! ### Smooth Koszul data and exact Wirtinger bounds -/

section SmoothKoszulData

/-- Sum of squared derivatives $D(z) = \sum_l |f_l'(z)|^2$. -/
noncomputable def gradSqSum {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) : ℝ :=
  ∑ l : Fin n, ‖deriv (f l) z‖ ^ 2

theorem gradSqSum_def {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) :
    gradSqSum f z = ∑ l : Fin n, ‖deriv (f l) z‖ ^ 2 := rfl

/-- Koszul denominator $S(z) = \sum_l |f_l(z)|^2$. -/
noncomputable def koszulDenom {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ l : Fin n, f l z * conj (f l z)

theorem koszulDenom_def {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) :
    koszulDenom f z = ∑ l : Fin n, f l z * conj (f l z) := rfl

/-- Smooth Koszul partition of unity $\varphi_j(z) = \overline{f_j(z)} / S(z)$. -/
noncomputable def koszulPhiH {n : ℕ} (f : Fin n → ℂ → ℂ) (j : Fin n) (z : ℂ) : ℂ :=
  conj (f j z) * (koszulDenom f z)⁻¹

theorem koszulPhi_def {n : ℕ} (f : Fin n → ℂ → ℂ) (j : Fin n) (z : ℂ) :
    koszulPhiH f j z = conj (f j z) * (koszulDenom f z)⁻¹ := rfl

/-- Koszul $(0,1)$-form $G_{j,k}(z) = \varphi_j(z) \bar{\partial}\varphi_k(z)$. -/
noncomputable def koszulForm {n : ℕ} (f : Fin n → ℂ → ℂ) (j k : Fin n) (z : ℂ) : ℂ :=
  koszulPhiH f j z * wDBar (koszulPhiH f k) z

theorem koszulForm_def {n : ℕ} (f : Fin n → ℂ → ℂ) (j k : Fin n) (z : ℂ) :
    koszulForm f j k z = koszulPhiH f j z * wDBar (koszulPhiH f k) z := rfl

@[simp]
lemma gradSqSum_zero (f : Fin 0 → ℂ → ℂ) (z : ℂ) : gradSqSum f z = 0 := by
  simp [gradSqSum_def]

@[simp]
lemma koszulDenom_zero (f : Fin 0 → ℂ → ℂ) (z : ℂ) : koszulDenom f z = 0 := by
  simp [koszulDenom_def]

lemma gradSqSum_nonneg {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) :
    0 ≤ gradSqSum f z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma koszulDenom_eq_ofReal {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) :
    koszulDenom f z = ((∑ l : Fin n, ‖f l z‖ ^ 2 : ℝ) : ℂ) := by
  simp [koszulDenom, Complex.mul_conj']

private lemma koszulDenom_ge_sq {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    {z : ℂ} (hlow : ∃ l : Fin n, δ ≤ ‖f l z‖) :
    δ ^ 2 ≤ ∑ l : Fin n, ‖f l z‖ ^ 2 := by
  rcases hlow with ⟨l, hl⟩
  have h1 : δ ^ 2 ≤ ‖f l z‖ ^ 2 := by nlinarith [norm_nonneg (f l z)]
  exact h1.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖f i z‖) (Finset.mem_univ l))

private lemma koszulDenom_ne_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    {z : ℂ} (hlow : ∃ l : Fin n, δ ≤ ‖f l z‖) :
    koszulDenom f z ≠ 0 := by
  rw [koszulDenom_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr
    (lt_of_lt_of_le (sq_pos_of_pos hδ) (koszulDenom_ge_sq hδ hlow)).ne'

private lemma norm_koszulDenom {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) :
    ‖koszulDenom f z‖ = ∑ l : Fin n, ‖f l z‖ ^ 2 := by
  rw [koszulDenom_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

lemma koszul_properties {n : ℕ} {δ R : ℝ} (hδ : 0 < δ)
    {f : Fin n → ℂ → ℂ} (hf_hol : ∀ l, DifferentiableOn ℂ (f l) (ball (0 : ℂ) R))
    (hf_low : ∀ z ∈ ball (0 : ℂ) R, ∃ l : Fin n, δ ≤ ‖f l z‖) :
    (∀ j, ContDiffOn ℝ 2 (koszulPhiH f j) (ball (0 : ℂ) R)) ∧
    (∀ j k, ContDiffOn ℝ 2 (koszulForm f j k) (ball (0 : ℂ) R)) ∧
    (∀ j, ∀ z ∈ ball (0 : ℂ) R, ‖koszulPhiH f j z‖ ≤ δ⁻¹) ∧
    (∀ j k, ∀ z ∈ ball (0 : ℂ) R,
      ‖koszulForm f j k z‖ ≤ 2 * δ⁻¹ ^ 3 * Real.sqrt (gradSqSum f z)) ∧
    (∀ j k, ∀ z ∈ ball (0 : ℂ) R,
      ‖wD (koszulForm f j k) z‖ ≤ 6 * δ⁻¹ ^ 4 * gradSqSum f z) ∧
    (∀ z ∈ ball (0 : ℂ) R, ∑ j : Fin n, f j z * koszulPhiH f j z = 1) ∧
    (∀ z ∈ ball (0 : ℂ) R, ∑ k : Fin n, wDBar (koszulPhiH f k) z * f k z = 0) := by
  have hf_cd : ∀ l, ContDiffOn ℝ 3 (f l) (ball (0 : ℂ) R) :=
    fun l ↦ contDiffOn_real_of_hol (hf_hol l)
  have hf_conj_cd : ∀ l, ContDiffOn ℝ 3 (fun z ↦ conj (f l z)) (ball (0 : ℂ) R) :=
    fun l ↦ Complex.conjCLE.contDiff.comp_contDiffOn (hf_cd l)
  have hS_cd : ContDiffOn ℝ 3 (koszulDenom f) (ball (0 : ℂ) R) :=
    ContDiffOn.sum fun l _ ↦ (hf_cd l).mul (hf_conj_cd l)
  have hS_inv_cd : ContDiffOn ℝ 3 (fun z ↦ (koszulDenom f z)⁻¹) (ball (0 : ℂ) R) :=
    hS_cd.inv fun z hz ↦ koszulDenom_ne_zero hδ (hf_low z hz)
  have hφ_cd3 : ∀ j, ContDiffOn ℝ 3 (koszulPhiH f j) (ball (0 : ℂ) R) :=
    fun j ↦ (hf_conj_cd j).mul hS_inv_cd
  have hφ_cd2 : ∀ j, ContDiffOn ℝ 2 (koszulPhiH f j) (ball (0 : ℂ) R) :=
    fun j ↦ (hφ_cd3 j).of_le (by norm_num)
  have hwDBar_φ_cd2 : ∀ k, ContDiffOn ℝ 2 (wDBar (koszulPhiH f k)) (ball (0 : ℂ) R) :=
    fun k z hz ↦ (contDiffAt_wDBar ((hφ_cd3 k).contDiffAt (isOpen_ball.mem_nhds hz))
      (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).contDiffWithinAt
  have hG_cd2 : ∀ j k, ContDiffOn ℝ 2 (koszulForm f j k) (ball (0 : ℂ) R) :=
    fun j k ↦ (hφ_cd2 j).mul (hwDBar_φ_cd2 k)
  have hwD_S : ∀ z ∈ ball (0 : ℂ) R,
      wD (koszulDenom f) z = ∑ l : Fin n, deriv (f l) z * conj (f l z) := by
    intro z hz
    have hdiff : ∀ l ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun w ↦ f l w * conj (f l w)) z := fun l _ ↦
      ((hf_cd l).mul (hf_conj_cd l)).differentiableOn (by norm_num) |>.differentiableAt
        (isOpen_ball.mem_nhds hz)
    rw [show koszulDenom f = fun w ↦ ∑ l : Fin n, f l w * conj (f l w) from rfl,
      wD_sum Finset.univ hdiff]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : DifferentiableAt ℂ (f l) z := (hf_hol l).differentiableAt (isOpen_ball.mem_nhds hz)
    have hlR : DifferentiableAt ℝ (f l) z := hl.restrictScalars ℝ
    have hclR : DifferentiableAt ℝ (fun w ↦ conj (f l w)) z :=
      Complex.conjCLE.differentiableAt.comp z hlR
    rw [wD_mul hlR hclR, wD_conj hlR, wDBar_of_differentiableAt hl, map_zero, mul_zero,
      zero_add, wD_of_differentiableAt hl]
  have hwDBar_S : ∀ z ∈ ball (0 : ℂ) R,
      wDBar (koszulDenom f) z = ∑ l : Fin n, f l z * conj (deriv (f l) z) := by
    intro z hz
    have hdiff : ∀ l ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun w ↦ f l w * conj (f l w)) z := fun l _ ↦
      ((hf_cd l).mul (hf_conj_cd l)).differentiableOn (by norm_num) |>.differentiableAt
        (isOpen_ball.mem_nhds hz)
    rw [show koszulDenom f = fun w ↦ ∑ l : Fin n, f l w * conj (f l w) from rfl,
      wDBar_sum Finset.univ hdiff]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : DifferentiableAt ℂ (f l) z := (hf_hol l).differentiableAt (isOpen_ball.mem_nhds hz)
    have hlR : DifferentiableAt ℝ (f l) z := hl.restrictScalars ℝ
    have hclR : DifferentiableAt ℝ (fun w ↦ conj (f l w)) z :=
      Complex.conjCLE.differentiableAt.comp z hlR
    rw [wDBar_mul hlR hclR, wDBar_conj hlR, wD_of_differentiableAt hl,
      wDBar_of_differentiableAt hl, zero_mul, add_zero]
  have hwD_φ : ∀ j, ∀ z ∈ ball (0 : ℂ) R,
      wD (koszulPhiH f j) z = -(conj (f j z) * wD (koszulDenom f) z / koszulDenom f z ^ 2) := by
    intro j z hz
    have hj : DifferentiableAt ℂ (f j) z := (hf_hol j).differentiableAt (isOpen_ball.mem_nhds hz)
    have hjR : DifferentiableAt ℝ (f j) z := hj.restrictScalars ℝ
    have hcjR : DifferentiableAt ℝ (fun w ↦ conj (f j w)) z :=
      Complex.conjCLE.differentiableAt.comp z hjR
    have hSR : DifferentiableAt ℝ (koszulDenom f) z :=
      (hS_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hS0 : koszulDenom f z ≠ 0 := koszulDenom_ne_zero hδ (hf_low z hz)
    have hSinvR : DifferentiableAt ℝ (fun w ↦ (koszulDenom f w)⁻¹) z := hSR.inv hS0
    rw [show koszulPhiH f j = fun w ↦ conj (f j w) * (koszulDenom f w)⁻¹ from rfl,
      wD_mul hcjR hSinvR, wD_inv hSR hS0, wD_conj hjR,
      wDBar_of_differentiableAt hj, map_zero, zero_mul, add_zero]
    ring
  have hwDBar_φ : ∀ k, ∀ z ∈ ball (0 : ℂ) R,
      wDBar (koszulPhiH f k) z =
        conj (deriv (f k) z) * (koszulDenom f z)⁻¹ -
          conj (f k z) * wDBar (koszulDenom f) z * (koszulDenom f z ^ 2)⁻¹ := by
    intro k z hz
    have hk : DifferentiableAt ℂ (f k) z := (hf_hol k).differentiableAt (isOpen_ball.mem_nhds hz)
    have hkR : DifferentiableAt ℝ (f k) z := hk.restrictScalars ℝ
    have hckR : DifferentiableAt ℝ (fun w ↦ conj (f k w)) z :=
      Complex.conjCLE.differentiableAt.comp z hkR
    have hSR : DifferentiableAt ℝ (koszulDenom f) z :=
      (hS_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hS0 : koszulDenom f z ≠ 0 := koszulDenom_ne_zero hδ (hf_low z hz)
    have hSinvR : DifferentiableAt ℝ (fun w ↦ (koszulDenom f w)⁻¹) z := hSR.inv hS0
    rw [show koszulPhiH f k = fun w ↦ conj (f k w) * (koszulDenom f w)⁻¹ from rfl,
      wDBar_mul hckR hSinvR, wDBar_inv hSR hS0, wDBar_conj hkR,
      wD_of_differentiableAt hk]
    ring
  have hnorm_wD_S : ∀ z ∈ ball (0 : ℂ) R,
      ‖wD (koszulDenom f) z‖ ≤
        Real.sqrt (gradSqSum f z) * Real.sqrt (∑ l : Fin n, ‖f l z‖ ^ 2) := by
    intro z hz
    rw [hwD_S z hz]
    have h1 : ‖∑ l : Fin n, deriv (f l) z * conj (f l z)‖ ≤
        ∑ l : Fin n, ‖deriv (f l) z‖ * ‖f l z‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, Complex.norm_conj]
    have hcs : (∑ l : Fin n, ‖deriv (f l) z‖ * ‖f l z‖) ^ 2 ≤
        gradSqSum f z * (∑ l : Fin n, ‖f l z‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun l ↦ ‖deriv (f l) z‖) (fun l ↦ ‖f l z‖)
    have hsum_nn : 0 ≤ ∑ l : Fin n, ‖deriv (f l) z‖ * ‖f l z‖ :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖∑ l : Fin n, deriv (f l) z * conj (f l z)‖
        ≤ ∑ l : Fin n, ‖deriv (f l) z‖ * ‖f l z‖ := h1
      _ = Real.sqrt ((∑ l : Fin n, ‖deriv (f l) z‖ * ‖f l z‖) ^ 2) :=
          (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt (gradSqSum f z * (∑ l : Fin n, ‖f l z‖ ^ 2)) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (gradSqSum f z) * Real.sqrt (∑ l : Fin n, ‖f l z‖ ^ 2) :=
          Real.sqrt_mul (gradSqSum_nonneg f z) _
  have hnorm_wDBar_S : ∀ z ∈ ball (0 : ℂ) R,
      ‖wDBar (koszulDenom f) z‖ ≤
        Real.sqrt (gradSqSum f z) * Real.sqrt (∑ l : Fin n, ‖f l z‖ ^ 2) := by
    intro z hz
    rw [hwDBar_S z hz]
    have h1 : ‖∑ l : Fin n, f l z * conj (deriv (f l) z)‖ ≤
        ∑ l : Fin n, ‖deriv (f l) z‖ * ‖f l z‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, Complex.norm_conj, mul_comm]
    have hcs : (∑ l : Fin n, ‖deriv (f l) z‖ * ‖f l z‖) ^ 2 ≤
        gradSqSum f z * (∑ l : Fin n, ‖f l z‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun l ↦ ‖deriv (f l) z‖) (fun l ↦ ‖f l z‖)
    have hsum_nn : 0 ≤ ∑ l : Fin n, ‖deriv (f l) z‖ * ‖f l z‖ :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖∑ l : Fin n, f l z * conj (deriv (f l) z)‖
        ≤ ∑ l : Fin n, ‖deriv (f l) z‖ * ‖f l z‖ := h1
      _ = Real.sqrt ((∑ l : Fin n, ‖deriv (f l) z‖ * ‖f l z‖) ^ 2) :=
          (Real.sqrt_sq hsum_nn).symm
      _ ≤ Real.sqrt (gradSqSum f z * (∑ l : Fin n, ‖f l z‖ ^ 2)) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (gradSqSum f z) * Real.sqrt (∑ l : Fin n, ‖f l z‖ ^ 2) :=
          Real.sqrt_mul (gradSqSum_nonneg f z) _
  have hnorm_φ : ∀ j, ∀ z ∈ ball (0 : ℂ) R, ‖koszulPhiH f j z‖ ≤ δ⁻¹ := by
    intro j z hz
    set Sr : ℝ := ∑ l : Fin n, ‖f l z‖ ^ 2
    have hSr_ge : δ ^ 2 ≤ Sr := koszulDenom_ge_sq hδ (hf_low z hz)
    have hSr_pos : 0 < Sr := lt_of_lt_of_le (sq_pos_of_pos hδ) hSr_ge
    have hsqrt_ge : δ ≤ Real.sqrt Sr := by
      rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt hSr_ge
    have hfj_le : ‖f j z‖ ≤ Real.sqrt Sr := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖f l z‖) (Finset.mem_univ j))
    rw [koszulPhiH, norm_mul, Complex.norm_conj, norm_inv, norm_koszulDenom]
    have h1 : ‖f j z‖ * Sr⁻¹ ≤ Real.sqrt Sr * Sr⁻¹ := by gcongr
    have h2 : Real.sqrt Sr * Sr⁻¹ = (Real.sqrt Sr)⁻¹ := by
      have hsq : Real.sqrt Sr * Real.sqrt Sr = Sr := Real.mul_self_sqrt hSr_pos.le
      have hpos : Real.sqrt Sr ≠ 0 := (Real.sqrt_pos.mpr hSr_pos).ne'
      field_simp [hpos, hSr_pos.ne']
      linarith
    exact h1.trans (h2.le.trans (inv_anti₀ hδ hsqrt_ge))
  have hnorm_wD_φ : ∀ j, ∀ z ∈ ball (0 : ℂ) R,
      ‖wD (koszulPhiH f j) z‖ ≤ δ⁻¹ ^ 2 * Real.sqrt (gradSqSum f z) := by
    intro j z hz
    set Sr : ℝ := ∑ l : Fin n, ‖f l z‖ ^ 2
    have hSr_ge : δ ^ 2 ≤ Sr := koszulDenom_ge_sq hδ (hf_low z hz)
    have hSr_pos : 0 < Sr := lt_of_lt_of_le (sq_pos_of_pos hδ) hSr_ge
    have hfj_le : ‖f j z‖ ≤ Real.sqrt Sr := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖f l z‖) (Finset.mem_univ j))
    rw [hwD_φ j z hz, norm_neg, norm_div, norm_mul, Complex.norm_conj, norm_pow, norm_koszulDenom]
    calc ‖f j z‖ * ‖wD (koszulDenom f) z‖ / Sr ^ 2
        ≤ Real.sqrt Sr * (Real.sqrt (gradSqSum f z) * Real.sqrt Sr) / Sr ^ 2 := by
          gcongr; exact hnorm_wD_S z hz
      _ = Real.sqrt (gradSqSum f z) / Sr := by
          have hsq : Real.sqrt Sr * Real.sqrt Sr = Sr := Real.mul_self_sqrt hSr_pos.le
          have hne : Sr ≠ 0 := hSr_pos.ne'
          field_simp [hne]; linear_combination Real.sqrt (gradSqSum f z) * hsq
      _ ≤ Real.sqrt (gradSqSum f z) / δ ^ 2 := by gcongr
      _ = δ⁻¹ ^ 2 * Real.sqrt (gradSqSum f z) := by rw [inv_pow, div_eq_inv_mul]
  have hnorm_wDBar_φ : ∀ k, ∀ z ∈ ball (0 : ℂ) R,
      ‖wDBar (koszulPhiH f k) z‖ ≤ 2 * δ⁻¹ ^ 2 * Real.sqrt (gradSqSum f z) := by
    intro k z hz
    set Sr : ℝ := ∑ l : Fin n, ‖f l z‖ ^ 2
    have hSr_ge : δ ^ 2 ≤ Sr := koszulDenom_ge_sq hδ (hf_low z hz)
    have hSr_pos : 0 < Sr := lt_of_lt_of_le (sq_pos_of_pos hδ) hSr_ge
    have hfk_le : ‖f k z‖ ≤ Real.sqrt Sr := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖f l z‖) (Finset.mem_univ k))
    have hdfk_le : ‖deriv (f k) z‖ ≤ Real.sqrt (gradSqSum f z) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖deriv (f l) z‖) (Finset.mem_univ k))
    rw [hwDBar_φ k z hz]
    have htri := norm_sub_le (conj (deriv (f k) z) * (koszulDenom f z)⁻¹)
      (conj (f k z) * wDBar (koszulDenom f) z * (koszulDenom f z ^ 2)⁻¹)
    simp only [norm_mul, Complex.norm_conj, norm_inv, norm_pow, norm_koszulDenom] at htri
    have ht1 : ‖deriv (f k) z‖ * Sr⁻¹ ≤ Real.sqrt (gradSqSum f z) * (δ ^ 2)⁻¹ :=
      mul_le_mul hdfk_le (inv_anti₀ (sq_pos_of_pos hδ) hSr_ge) (inv_nonneg.mpr hSr_pos.le)
        (Real.sqrt_nonneg _)
    have ht2 : ‖f k z‖ * ‖wDBar (koszulDenom f) z‖ * (Sr ^ 2)⁻¹ ≤
        Real.sqrt (gradSqSum f z) * (δ ^ 2)⁻¹ := by
      calc ‖f k z‖ * ‖wDBar (koszulDenom f) z‖ * (Sr ^ 2)⁻¹
          ≤ Real.sqrt Sr * (Real.sqrt (gradSqSum f z) * Real.sqrt Sr) * (Sr ^ 2)⁻¹ := by
            gcongr; exact hnorm_wDBar_S z hz
        _ = Real.sqrt (gradSqSum f z) * Sr⁻¹ := by
            have hsq : Real.sqrt Sr * Real.sqrt Sr = Sr := Real.mul_self_sqrt hSr_pos.le
            field_simp [hSr_pos.ne']; linear_combination Real.sqrt (gradSqSum f z) * hsq
        _ ≤ Real.sqrt (gradSqSum f z) * (δ ^ 2)⁻¹ := by gcongr
    have htot := htri.trans (add_le_add ht1 ht2)
    rw [inv_pow]
    linarith
  have hnorm_G : ∀ j k, ∀ z ∈ ball (0 : ℂ) R,
      ‖koszulForm f j k z‖ ≤ 2 * δ⁻¹ ^ 3 * Real.sqrt (gradSqSum f z) := by
    intro j k z hz
    rw [koszulForm, norm_mul]
    have h1 := mul_le_mul (hnorm_φ j z hz) (hnorm_wDBar_φ k z hz)
      (norm_nonneg _) (inv_nonneg.mpr hδ.le)
    linarith
  have hnorm_wD_wDBar_φ : ∀ k, ∀ z ∈ ball (0 : ℂ) R,
      ‖wD (wDBar (koszulPhiH f k)) z‖ ≤ 4 * δ⁻¹ ^ 3 * gradSqSum f z := by
    intro k z hz
    have hev : wDBar (koszulPhiH f k) =ᶠ[𝓝 z]
        fun w ↦ conj (deriv (f k) w) * (koszulDenom f w)⁻¹ -
          conj (f k w) * wDBar (koszulDenom f) w * (koszulDenom f w ^ 2)⁻¹ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hwDBar_φ k w hw
    rw [wD_congr_of_eventuallyEq hev]
    have hS0 : koszulDenom f z ≠ 0 := koszulDenom_ne_zero hδ (hf_low z hz)
    have hSR : DifferentiableAt ℝ (koszulDenom f) z :=
      (hS_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hS2R : DifferentiableAt ℝ (fun w ↦ koszulDenom f w ^ 2) z := hSR.pow 2
    have hdk : DifferentiableAt ℂ (deriv (f k)) z :=
      ((hf_hol k).deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
    have hcdkR : DifferentiableAt ℝ (fun w ↦ conj (deriv (f k) w)) z :=
      Complex.conjCLE.differentiableAt.comp z (hdk.restrictScalars ℝ)
    have hk : DifferentiableAt ℂ (f k) z := (hf_hol k).differentiableAt (isOpen_ball.mem_nhds hz)
    have hckR : DifferentiableAt ℝ (fun w ↦ conj (f k w)) z :=
      Complex.conjCLE.differentiableAt.comp z (hk.restrictScalars ℝ)
    have hwDB_SR : DifferentiableAt ℝ (wDBar (koszulDenom f)) z :=
      (contDiffAt_wDBar (hS_cd.contDiffAt (isOpen_ball.mem_nhds hz))
        (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt (by norm_num)
    have hwD_wDB_S : wD (wDBar (koszulDenom f)) z = ((gradSqSum f z : ℝ) : ℂ) := by
      have hevS : wDBar (koszulDenom f) =ᶠ[𝓝 z]
          fun w ↦ ∑ l : Fin n, f l w * conj (deriv (f l) w) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact hwDBar_S w hw
      rw [wD_congr_of_eventuallyEq hevS]
      have hd_terms : ∀ l ∈ (Finset.univ : Finset (Fin n)),
          DifferentiableAt ℝ (fun w ↦ f l w * conj (deriv (f l) w)) z := fun l _ ↦ by
        have hl := (hf_hol l).differentiableAt (isOpen_ball.mem_nhds hz)
        have hdl := ((hf_hol l).deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
        exact (hl.restrictScalars ℝ).mul
          (Complex.conjCLE.differentiableAt.comp z (hdl.restrictScalars ℝ))
      rw [wD_sum Finset.univ hd_terms]
      simp_rw [gradSqSum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hl := (hf_hol l).differentiableAt (isOpen_ball.mem_nhds hz)
      have hdl := ((hf_hol l).deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
      have hcdlR : DifferentiableAt ℝ (fun w ↦ conj (deriv (f l) w)) z :=
        Complex.conjCLE.differentiableAt.comp z (hdl.restrictScalars ℝ)
      rw [wD_mul (hl.restrictScalars ℝ) hcdlR,
        wD_conj (hdl.restrictScalars ℝ), wDBar_of_differentiableAt hdl, map_zero, mul_zero,
        zero_add, wD_of_differentiableAt hl, Complex.mul_conj', ← Complex.ofReal_pow]
    have hwD_S2 : wD (fun w ↦ koszulDenom f w ^ 2) z =
        2 * koszulDenom f z * wD (koszulDenom f) z := by
      have hsq : (fun w ↦ koszulDenom f w ^ 2) = fun w ↦ koszulDenom f w * koszulDenom f w := by
        ext w; ring
      rw [hsq, wD_mul hSR hSR]; ring
    have hwD_expr :
        wD (fun w ↦ conj (deriv (f k) w) * (koszulDenom f w)⁻¹ -
            conj (f k w) * wDBar (koszulDenom f) w * (koszulDenom f w ^ 2)⁻¹) z =
          -(conj (deriv (f k) z) * wD (koszulDenom f) z / koszulDenom f z ^ 2) -
          (conj (f k z) * ((gradSqSum f z : ℝ) : ℂ) / koszulDenom f z ^ 2) +
          2 * conj (f k z) * wDBar (koszulDenom f) z * wD (koszulDenom f) z /
            koszulDenom f z ^ 3 := by
      have hSinvR : DifferentiableAt ℝ (fun w ↦ (koszulDenom f w)⁻¹) z := hSR.inv hS0
      have hS2invR : DifferentiableAt ℝ (fun w ↦ (koszulDenom f w ^ 2)⁻¹) z :=
        hS2R.inv (pow_ne_zero 2 hS0)
      have hck_wDB : DifferentiableAt ℝ (fun w ↦ conj (f k w) * wDBar (koszulDenom f) w) z :=
        hckR.mul hwDB_SR
      have ht1_d : DifferentiableAt ℝ
          (fun w ↦ conj (deriv (f k) w) * (koszulDenom f w)⁻¹) z :=
        hcdkR.mul hSinvR
      have ht2_d : DifferentiableAt ℝ
          (fun w ↦ conj (f k w) * wDBar (koszulDenom f) w * (koszulDenom f w ^ 2)⁻¹) z :=
        hck_wDB.mul hS2invR
      rw [show (fun w ↦ conj (deriv (f k) w) * (koszulDenom f w)⁻¹ -
            conj (f k w) * wDBar (koszulDenom f) w * (koszulDenom f w ^ 2)⁻¹) =
          (fun w ↦ conj (deriv (f k) w) * (koszulDenom f w)⁻¹) -
            (fun w ↦ conj (f k w) * wDBar (koszulDenom f) w *
              (koszulDenom f w ^ 2)⁻¹) from rfl,
        wD_sub ht1_d ht2_d, wD_mul hcdkR hSinvR, wD_inv hSR hS0,
        wD_conj (hdk.restrictScalars ℝ), wDBar_of_differentiableAt hdk, map_zero, zero_mul,
        add_zero, wD_mul hck_wDB hS2invR,
        wD_inv hS2R (pow_ne_zero 2 hS0), hwD_S2, wD_mul hckR hwDB_SR,
        wD_conj (hk.restrictScalars ℝ), wDBar_of_differentiableAt hk, map_zero, zero_mul,
        add_zero, hwD_wDB_S]
      field_simp [hS0]
      ring
    rw [hwD_expr]
    set Sr : ℝ := ∑ l : Fin n, ‖f l z‖ ^ 2
    have hSr_ge : δ ^ 2 ≤ Sr := koszulDenom_ge_sq hδ (hf_low z hz)
    have hSr_pos : 0 < Sr := lt_of_lt_of_le (sq_pos_of_pos hδ) hSr_ge
    have hsqrt_ge : δ ≤ Real.sqrt Sr := by
      rw [← Real.sqrt_sq hδ.le]; exact Real.sqrt_le_sqrt hSr_ge
    have hfk_le : ‖f k z‖ ≤ Real.sqrt Sr := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖f l z‖) (Finset.mem_univ k))
    have hdfk_le : ‖deriv (f k) z‖ ≤ Real.sqrt (gradSqSum f z) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖deriv (f l) z‖) (Finset.mem_univ k))
    have hDnn : 0 ≤ gradSqSum f z := gradSqSum_nonneg f z
    have hS3 : δ ^ 3 ≤ Sr * Real.sqrt Sr := by
      have : δ ^ 2 * δ ≤ Sr * Real.sqrt Sr :=
        mul_le_mul hSr_ge hsqrt_ge hδ.le hSr_pos.le
      linarith [pow_succ δ 2]
    have hsq_S : Real.sqrt Sr ^ 2 = Sr := Real.sq_sqrt hSr_pos.le
    have hsq_D : Real.sqrt (gradSqSum f z) ^ 2 = gradSqSum f z := Real.sq_sqrt hDnn
    have hterm1 : ‖-(conj (deriv (f k) z) * wD (koszulDenom f) z / koszulDenom f z ^ 2)‖ ≤
        δ⁻¹ ^ 3 * gradSqSum f z := by
      rw [norm_neg, norm_div, norm_mul, Complex.norm_conj, norm_pow, norm_koszulDenom]
      calc ‖deriv (f k) z‖ * ‖wD (koszulDenom f) z‖ / Sr ^ 2
          ≤ Real.sqrt (gradSqSum f z) * (Real.sqrt (gradSqSum f z) * Real.sqrt Sr) / Sr ^ 2 := by
            gcongr; exact hnorm_wD_S z hz
        _ = gradSqSum f z / (Sr * Real.sqrt Sr) := by
            rw [← hsq_S, ← hsq_D]
            field_simp [(Real.sqrt_pos.mpr hSr_pos).ne']
            simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
        _ ≤ gradSqSum f z / δ ^ 3 := by gcongr
        _ = δ⁻¹ ^ 3 * gradSqSum f z := by rw [inv_pow, div_eq_inv_mul]
    have hterm2 : ‖conj (f k z) * ((gradSqSum f z : ℝ) : ℂ) / koszulDenom f z ^ 2‖ ≤
        δ⁻¹ ^ 3 * gradSqSum f z := by
      rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hDnn, norm_pow, norm_koszulDenom]
      calc ‖f k z‖ * gradSqSum f z / Sr ^ 2
          ≤ Real.sqrt Sr * gradSqSum f z / Sr ^ 2 := by gcongr
        _ = gradSqSum f z / (Sr * Real.sqrt Sr) := by
            rw [← hsq_S]
            field_simp [(Real.sqrt_pos.mpr hSr_pos).ne']
            simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
        _ ≤ gradSqSum f z / δ ^ 3 := by gcongr
        _ = δ⁻¹ ^ 3 * gradSqSum f z := by rw [inv_pow, div_eq_inv_mul]
    have hterm3 : ‖2 * conj (f k z) * wDBar (koszulDenom f) z * wD (koszulDenom f) z /
        koszulDenom f z ^ 3‖ ≤ 2 * δ⁻¹ ^ 3 * gradSqSum f z := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_conj,
        norm_pow, norm_koszulDenom]
      calc 2 * ‖f k z‖ * ‖wDBar (koszulDenom f) z‖ * ‖wD (koszulDenom f) z‖ / Sr ^ 3
          ≤ 2 * Real.sqrt Sr * (Real.sqrt (gradSqSum f z) * Real.sqrt Sr) *
              (Real.sqrt (gradSqSum f z) * Real.sqrt Sr) / Sr ^ 3 := by
            gcongr
            · exact hnorm_wDBar_S z hz
            · exact hnorm_wD_S z hz
        _ = 2 * gradSqSum f z / (Sr * Real.sqrt Sr) := by
            rw [← hsq_S, ← hsq_D]
            field_simp [(Real.sqrt_pos.mpr hSr_pos).ne']
            simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
        _ ≤ 2 * gradSqSum f z / δ ^ 3 := by gcongr
        _ = 2 * δ⁻¹ ^ 3 * gradSqSum f z := by rw [inv_pow, div_eq_inv_mul]; ring
    have h12 := norm_sub_le
      (-(conj (deriv (f k) z) * wD (koszulDenom f) z / koszulDenom f z ^ 2))
      (conj (f k z) * ((gradSqSum f z : ℝ) : ℂ) / koszulDenom f z ^ 2)
    have h123 := norm_add_le
      (-(conj (deriv (f k) z) * wD (koszulDenom f) z / koszulDenom f z ^ 2) -
        conj (f k z) * ((gradSqSum f z : ℝ) : ℂ) / koszulDenom f z ^ 2)
      (2 * conj (f k z) * wDBar (koszulDenom f) z * wD (koszulDenom f) z / koszulDenom f z ^ 3)
    linarith
  have hnorm_wD_G : ∀ j k, ∀ z ∈ ball (0 : ℂ) R,
      ‖wD (koszulForm f j k) z‖ ≤ 6 * δ⁻¹ ^ 4 * gradSqSum f z := by
    intro j k z hz
    have hφj_d : DifferentiableAt ℝ (koszulPhiH f j) z :=
      ((hφ_cd2 j).differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hbar_d : DifferentiableAt ℝ (wDBar (koszulPhiH f k)) z :=
      ((hwDBar_φ_cd2 k).differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz)
    rw [show koszulForm f j k = fun w ↦ koszulPhiH f j w * wDBar (koszulPhiH f k) w from rfl,
      wD_mul hφj_d hbar_d]
    have htri := norm_add_le (koszulPhiH f j z * wD (wDBar (koszulPhiH f k)) z)
      (wD (koszulPhiH f j) z * wDBar (koszulPhiH f k) z)
    rw [norm_mul, norm_mul] at htri
    have ht1 : ‖koszulPhiH f j z‖ * ‖wD (wDBar (koszulPhiH f k)) z‖ ≤
        4 * δ⁻¹ ^ 4 * gradSqSum f z := by
      have h1 := mul_le_mul (hnorm_φ j z hz) (hnorm_wD_wDBar_φ k z hz)
        (norm_nonneg _) (inv_nonneg.mpr hδ.le)
      linarith
    have ht2 : ‖wD (koszulPhiH f j) z‖ * ‖wDBar (koszulPhiH f k) z‖ ≤
        2 * δ⁻¹ ^ 4 * gradSqSum f z := by
      have h1 := mul_le_mul (hnorm_wD_φ j z hz) (hnorm_wDBar_φ k z hz)
        (norm_nonneg _) (by positivity)
      have hsq : Real.sqrt (gradSqSum f z) * Real.sqrt (gradSqSum f z) = gradSqSum f z :=
        Real.mul_self_sqrt (gradSqSum_nonneg f z)
      calc ‖wD (koszulPhiH f j) z‖ * ‖wDBar (koszulPhiH f k) z‖
          ≤ δ⁻¹ ^ 2 * Real.sqrt (gradSqSum f z) *
              (2 * δ⁻¹ ^ 2 * Real.sqrt (gradSqSum f z)) := h1
        _ = 2 * δ⁻¹ ^ 4 * (Real.sqrt (gradSqSum f z) * Real.sqrt (gradSqSum f z)) := by ring
        _ = 2 * δ⁻¹ ^ 4 * gradSqSum f z := by rw [hsq]
    linarith
  have hsum_one : ∀ z ∈ ball (0 : ℂ) R, ∑ j : Fin n, f j z * koszulPhiH f j z = 1 := by
    intro z hz
    have hS0 : koszulDenom f z ≠ 0 := koszulDenom_ne_zero hδ (hf_low z hz)
    simp_rw [koszulPhiH, ← mul_assoc, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hS0
  have hsum_dbar_zero : ∀ z ∈ ball (0 : ℂ) R,
      ∑ k : Fin n, wDBar (koszulPhiH f k) z * f k z = 0 := by
    intro z hz
    have hev : (fun w ↦ ∑ k : Fin n, f k w * koszulPhiH f k w) =ᶠ[𝓝 z]
        (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hsum_one w hw
    have h0 : wDBar (fun w ↦ ∑ k : Fin n, f k w * koszulPhiH f k w) z = 0 := by
      rw [wDBar_congr_of_eventuallyEq hev,
        wDBar_of_differentiableAt (differentiableAt_const (1 : ℂ))]
    have hd_terms : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun w ↦ f k w * koszulPhiH f k w) z := fun k _ ↦
      (((hf_hol k).differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ).mul
        (((hφ_cd2 k).differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz))
    rw [wDBar_sum Finset.univ hd_terms] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := (hf_hol k).differentiableAt (isOpen_ball.mem_nhds hz)
    have hφk := ((hφ_cd2 k).differentiableOn (by norm_num)).differentiableAt
      (isOpen_ball.mem_nhds hz)
    rw [wDBar_mul (hk.restrictScalars ℝ) hφk, wDBar_of_differentiableAt hk, zero_mul, add_zero,
      mul_comm]
  exact ⟨hφ_cd2, hG_cd2, hnorm_φ, hnorm_G, hnorm_wD_G, hsum_one, hsum_dbar_zero⟩

end SmoothKoszulData

end Complex
