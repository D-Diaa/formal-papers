module

public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import PaperLib.Analysis.Complex.HalfPlaneHardy.HardySpace
public import PaperLib.Analysis.FockSpace.ExponentialType
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

import PaperLib.Analysis.Complex.HalfPlaneHardy.SzegoJensen
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Cartwright–Levinson Logarithmic Integrability Theorem

Establishes the Cartwright–Levinson theorem (after Koosis, *The Logarithmic Integral I*,
Section III.G) for univariate entire functions of exponential type (`Complex.IsExponentialType1`)
that are bounded on the real axis:

1. **Phragmén–Lindelöf half-plane bound & Hardy transfer
   (`Complex.IsExponentialType1.isRightHalfPlaneHardy_exp_rotate`)**:
   if `g` has exponential type `≤ a` and `‖g x‖ ≤ M` on `ℝ`, then `z ↦ g z * exp (I * a * z)` is
   bounded by `max M C` on the closed upper half-plane (via `PhragmenLindelof.quadrant_I` and
   `quadrant_II`), so `s ↦ g (I * s) * exp (-a * s)` lies in `Complex.IsRightHalfPlaneHardy` at
   abscissa `0`.
2. **Cartwright–Levinson logarithmic integrability
   (`Complex.IsExponentialType1.integrable_log_norm_div_one_add_sq`)**:
   if `g` is entire of exponential type, bounded on `ℝ`, and not identically zero, then `g` is
   nonzero almost everywhere on `ℝ` and `(y ↦ Real.log ‖g y‖ / (1 + y ^ 2))` (as well as its
   `posLog` and `negLog` parts) is integrable on `ℝ`.
3. **Gaussian-decay uniqueness (`Complex.IsExponentialType1.eq_zero_of_le_exp_neg_sq`)**:
   any entire function of exponential type bounded by `C * Real.exp (-y ^ 2)` on `ℝ` vanishes
   identically.
4. **Sharpness and base-case witnesses**: `z ↦ Complex.exp (I * z)` realizes the hypothesis,
   while `z ↦ Complex.exp (-z ^ 2)` shows that the exponential-type hypothesis cannot be dropped.

## Main declarations

* `Complex.IsExponentialType1.norm_mul_exp_I_le_on_upperHalfPlane`: uniform upper-half-plane
  Phragmén–Lindelöf bound.
* `Complex.IsExponentialType1.isRightHalfPlaneHardy_exp_rotate`: membership in
  `Complex.IsRightHalfPlaneHardy`.
* `Complex.IsExponentialType1.ae_ne_zero_of_bounded_real`: almost-everywhere real nonvanishing.
* `Complex.IsExponentialType1.integrable_log_norm_div_one_add_sq`,
  `Complex.IsExponentialType1.integrable_posLog_norm_div_one_add_sq`,
  `Complex.IsExponentialType1.integrable_negLog_norm_div_one_add_sq`: Cartwright–Levinson
  logarithmic integrability.
* `Complex.IsExponentialType1.eq_zero_of_le_exp_neg_sq`: vanishing under Gaussian decay on `ℝ`.
* `Complex.exp_I_mul_isExponentialType1_witness`, `Complex.not_isExponentialType1_exp_neg_sq`:
  base-case and sharpness witnesses.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Complex

namespace IsExponentialType1

section UpperHalfPlane

/-- If `g : ℂ → ℂ` is entire with `‖g z‖ ≤ C * Real.exp (a * ‖z‖)` (`a > 0`) and
`‖g x‖ ≤ M` for all `x : ℝ`, then `‖g z * Complex.exp (Complex.I * (a : ℂ) * z)‖ ≤ max M C`
on the closed upper half-plane `{z : ℂ | 0 ≤ z.im}`. -/
theorem norm_mul_exp_I_le_on_upperHalfPlane {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {C a M : ℝ} (ha : 0 < a) (hgrowth : ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (a * ‖z‖))
    (hreal : ∀ x : ℝ, ‖g x‖ ≤ M) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖g z * Complex.exp (Complex.I * (a : ℂ) * z)‖ ≤ max M C := by
  let H : ℂ → ℂ := fun w ↦ g w * Complex.exp (Complex.I * (a : ℂ) * w)
  have hH_diff : Differentiable ℂ H :=
    hg.mul ((differentiable_const _ |>.mul differentiable_id).cexp)
  have hre_le : ∀ x : ℝ, ‖H (x : ℂ)‖ ≤ max M C := fun x ↦ by
    dsimp only [H]
    rw [norm_mul, Complex.norm_exp]
    have him : (Complex.I * (a : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [him, Real.exp_zero, mul_one]
    exact (hreal x).trans (le_max_left M C)
  have him_le : ∀ y : ℝ, 0 ≤ y → ‖H ((y : ℂ) * Complex.I)‖ ≤ max M C := fun y hy ↦ by
    dsimp only [H]
    rw [norm_mul, Complex.norm_exp]
    have hre_exp : (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.I)).re = -(a * y) := by
      have heq : Complex.I * (a : ℂ) * ((y : ℂ) * Complex.I) =
          (((a * y : ℝ) : ℂ)) * (Complex.I * Complex.I) := by
        push_cast; ring
      rw [heq, Complex.I_mul_I, mul_neg_one, ← Complex.ofReal_neg, Complex.ofReal_re]
    have hnorm_yI : ‖(y : ℂ) * Complex.I‖ = y := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
    rw [hre_exp]
    have hbound : ‖g ((y : ℂ) * Complex.I)‖ * Real.exp (-(a * y)) ≤
        (C * Real.exp (a * y)) * Real.exp (-(a * y)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      simpa only [hnorm_yI] using hgrowth ((y : ℂ) * Complex.I)
    have hprod : C * Real.exp (a * y) * Real.exp (-(a * y)) = C := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    exact hbound.trans (hprod.le.trans (le_max_right M C))
  have hO_UHP : ∀ w : ℂ, 0 ≤ w.im → ‖H w‖ ≤ C * Real.exp (a * ‖w‖ ^ (1 : ℝ)) := fun w hw ↦ by
    dsimp only [H]
    rw [Real.rpow_one, norm_mul, Complex.norm_exp]
    have hre_exp : (Complex.I * (a : ℂ) * w).re = -(a * w.im) := by simp
    rw [hre_exp]
    have hexp_le : Real.exp (-(a * w.im)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc ‖g w‖ * Real.exp (-(a * w.im))
        ≤ ‖g w‖ * 1 := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = ‖g w‖ := mul_one _
      _ ≤ C * Real.exp (a * ‖w‖) := hgrowth w
  change ‖H z‖ ≤ max M C
  rcases le_total 0 z.re with hz_re | hz_re
  · refine PhragmenLindelof.quadrant_I hH_diff.diffContOnCl ⟨1, by norm_num, a, ?_⟩
      (fun x _ ↦ hre_le x) him_le hz_re hz
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_inf_principal.mpr (.of_forall fun w (hw : w ∈ Ioi 0 ×ℂ Ioi 0) ↦
      hO_UHP w hw.2.le)] with w hw
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hw
  · refine PhragmenLindelof.quadrant_II hH_diff.diffContOnCl ⟨1, by norm_num, a, ?_⟩
      (fun x _ ↦ hre_le x) him_le hz_re hz
    refine IsBigO.of_bound C ?_
    filter_upwards [eventually_inf_principal.mpr (.of_forall fun w (hw : w ∈ Iio 0 ×ℂ Ioi 0) ↦
      hO_UHP w hw.2.le)] with w hw
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hw

/-- Rotating an entire function of exponential type bounded on `ℝ` via
`s ↦ g (I * s) * exp (-a * s)` produces a member of `Complex.IsRightHalfPlaneHardy`
at abscissa `0`. -/
theorem isRightHalfPlaneHardy_exp_rotate {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {C a M : ℝ} (ha : 0 < a) (hgrowth : ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (a * ‖z‖))
    (hreal : ∀ x : ℝ, ‖g x‖ ≤ M) :
    IsRightHalfPlaneHardy (fun s : ℂ ↦ g (Complex.I * s) * Complex.exp (-(a : ℂ) * s))
      (fun t : ℝ ↦ g (-t) * Complex.exp (-((a : ℂ) * ((t : ℂ) * Complex.I)))) 0 := by
  let F : ℂ → ℂ := fun s ↦ g (Complex.I * s) * Complex.exp (-(a : ℂ) * s)
  let f : ℝ → ℂ := fun t ↦ g (-t) * Complex.exp (-((a : ℂ) * ((t : ℂ) * Complex.I)))
  let B : ℝ := max M C
  have hF_diff : Differentiable ℂ F :=
    (hg.comp (differentiable_const _ |>.mul differentiable_id)).mul
      ((differentiable_const _ |>.mul differentiable_id).cexp)
  have hF_eq : ∀ s : ℂ,
      F s = g (Complex.I * s) * Complex.exp (Complex.I * (a : ℂ) * (Complex.I * s)) := fun s ↦ by
    dsimp only [F]
    congr 2
    calc -(a : ℂ) * s = (a : ℂ) * (Complex.I * Complex.I) * s := by
          rw [Complex.I_mul_I]; ring
      _ = Complex.I * (a : ℂ) * (Complex.I * s) := by ring
  have hF_bound : ∀ s : ℂ, 0 ≤ s.re → ‖F s‖ ≤ B := fun s hs ↦ by
    rw [hF_eq s]
    exact norm_mul_exp_I_le_on_upperHalfPlane hg ha hgrowth hreal (by simpa using hs)
  have hf_eq : ∀ t : ℝ, f t = F ((t : ℂ) * Complex.I) := fun t ↦ by
    dsimp only [f, F]
    have h1 : Complex.I * ((t : ℂ) * Complex.I) = -(t : ℂ) := by
      rw [mul_left_comm, Complex.I_mul_I]; ring
    rw [h1, neg_mul]
  have hf_bound : ∀ t : ℝ, ‖f t‖ ≤ B := fun t ↦ by
    rw [hf_eq t]
    exact hF_bound _ (by simp)
  have hf_cont : Continuous f :=
    (hg.continuous.comp continuous_ofReal.neg).mul (by fun_prop)
  rw [isRightHalfPlaneHardy_iff]
  refine ⟨hF_diff.differentiableOn.analyticOnNhd isOpen_univ |>.mono (Set.subset_univ _),
    hf_cont.aestronglyMeasurable, ?_, B ^ 2, sq_nonneg _, ?_, ?_⟩
  · intro x₀ x₁ hx
    by_cases heq : x₀ = x₁
    · subst heq; simp
    have hjoint : ContinuousOn
        (fun p : ℝ × ℝ ↦ ‖F ((0 + p.1 : ℝ) + (p.2 : ℂ) * Complex.I) - f p.2‖ ^ 2)
        (Set.Icc 0 1 ×ˢ Set.Icc x₀ x₁) := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦ F ((0 + p.1 : ℝ) + (p.2 : ℂ) * Complex.I)) :=
        hF_diff.continuous.comp (by fun_prop)
      exact ((h1.sub (hf_cont.comp continuous_snd)).norm.pow 2).continuousOn
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    have hpos_len : 0 < x₁ - x₀ := sub_pos.mpr (lt_of_le_of_ne hx heq)
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hjoint
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη_pos, hη⟩ := huc (δ / (2 * (x₁ - x₀))) (by positivity)
    refine ⟨min η 1, lt_min hη_pos zero_lt_one, fun ε hεmem hεdist ↦ ?_⟩
    have hε0 : 0 < ε := hεmem
    have hε_lt_min : ε < min η 1 :=
      (le_abs_self ε).trans_lt (by simpa [Real.dist_eq, sub_zero] using hεdist)
    have hε_lt_η : ε < η := hε_lt_min.trans_le (min_le_left _ _)
    have hε_le_one : ε ≤ 1 := hε_lt_min.le.trans (min_le_right _ _)
    have hpt : ∀ t ∈ Set.Icc x₀ x₁,
        ‖F (((0 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) - f t‖ ^ 2 ≤ δ / (2 * (x₁ - x₀)) := by
      intro t ht
      have h0 : ‖F (((0 + (0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) - f t‖ ^ 2 = 0 := by
        simp [hf_eq t]
      have hdist_p : dist (ε, t) (0, t) < η := by
        rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hε0, dist_self]
        exact max_lt hε_lt_η hη_pos
      have hbound := hη (ε, t) ⟨⟨hε0.le, hε_le_one⟩, ht⟩ (0, t)
        ⟨⟨le_rfl, zero_le_one⟩, ht⟩ hdist_p
      rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hbound
      exact hbound.le
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ ‖F (((0 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) - f t‖ ^ 2) volume x₀ x₁ :=
      ((hF_diff.continuous.comp (by fun_prop) |>.sub hf_cont).norm.pow 2).intervalIntegrable _ _
    have hmono : ∫ t in x₀..x₁, ‖F (((0 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) - f t‖ ^ 2 ≤
        ∫ _ in x₀..x₁, (δ / (2 * (x₁ - x₀))) :=
      intervalIntegral.integral_mono_on hx hint intervalIntegrable_const fun t ht ↦ hpt t ht
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show (x₁ - x₀) * (δ / (2 * (x₁ - x₀))) = δ / 2 by field_simp [hpos_len.ne']] at hmono
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hx
      fun _ _ ↦ sq_nonneg _)]
    linarith
  · intro x₀
    have hint : IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc x₀ (x₀ + 1)) volume :=
      (hf_cont.norm.pow 2).continuousOn.integrableOn_Icc
    refine ⟨hint, ?_⟩
    have hint' : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume x₀ (x₀ + 1) :=
      ((Set.uIcc_of_le (by linarith : x₀ ≤ x₀ + 1)).symm ▸ hint).intervalIntegrable
    have hmono : ∫ t in x₀..(x₀ + 1), ‖f t‖ ^ 2 ≤ ∫ _ in x₀..(x₀ + 1), B ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) hint'
        intervalIntegrable_const fun t _ ↦ by
          have := hf_bound t
          nlinarith [norm_nonneg (f t)]
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hmono
    exact hmono
  · intro ε hε x₀
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ ‖F (((0 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) volume x₀ (x₀ + 1) :=
      ((hF_diff.continuous.comp (by fun_prop)).norm.pow 2).intervalIntegrable _ _
    have hmono : ∫ t in x₀..(x₀ + 1), ‖F (((0 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        ∫ _ in x₀..(x₀ + 1), B ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const fun t _ ↦ by
        have hre : 0 ≤ (((0 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I).re := by
          simp [hε.le]
        have := hF_bound _ hre
        nlinarith [norm_nonneg (F (((0 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I))]
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hmono
    exact hmono

end UpperHalfPlane

section CartwrightLevinson

private lemma exists_re_pos_ne_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (a : ℝ) (hne : ∃ z₀ : ℂ, g z₀ ≠ 0) :
    ∃ s₀ : ℂ, 0 < s₀.re ∧
      g (Complex.I * s₀) * Complex.exp (-(a : ℂ) * s₀) ≠ 0 := by
  let F : ℂ → ℂ := fun s ↦ g (Complex.I * s) * Complex.exp (-(a : ℂ) * s)
  have hF_diff : Differentiable ℂ F :=
    (hg.comp (differentiable_const _ |>.mul differentiable_id)).mul
      ((differentiable_const _ |>.mul differentiable_id).cexp)
  by_contra hzero
  push Not at hzero
  have hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℂ), F s = 0 := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by simp : (0 : ℝ) < (1 : ℂ).re))] with s hs
    exact hzero s hs
  have hF_anal : AnalyticOnNhd ℂ F Set.univ := hF_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hF_all : Set.EqOn F 0 Set.univ :=
    hF_anal.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (1 : ℂ)) hfreq
  obtain ⟨z₀, hz₀⟩ := hne
  have hFz : F (z₀ / Complex.I) = 0 := hF_all (Set.mem_univ _)
  dsimp only [F] at hFz
  rw [mul_div_cancel₀ _ Complex.I_ne_zero, mul_eq_zero] at hFz
  exact hz₀ (hFz.resolve_right (Complex.exp_ne_zero _))

private lemma integrable_comp_neg_of_integrable {φ : ℝ → ℝ}
    (hφ : Integrable (fun t : ℝ ↦ φ (-t)) volume) : Integrable φ volume := by
  have heq : φ = (fun t : ℝ ↦ φ (-t)) ∘ (Neg.neg : ℝ → ℝ) := by
    ext y; simp
  rw [heq]
  exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hφ

private lemma szego_jensen_setup {g : ℂ → ℂ} (hg : IsExponentialType1 g)
    {M : ℝ} (hreal : ∀ x : ℝ, ‖g x‖ ≤ M) (hne : ∃ z₀ : ℂ, g z₀ ≠ 0) :
    ∃ D y₀ : ℝ, 0 < D ∧
      (∀ᵐ y : ℝ ∂volume, g y ≠ 0) ∧
      Integrable (fun y : ℝ ↦ Real.log ‖g y‖ * Real.poissonKernelRight D (-y - y₀)) volume ∧
      Integrable (fun y : ℝ ↦ Real.posLog ‖g y‖ * Real.poissonKernelRight D (-y - y₀)) volume ∧
      Integrable (fun y : ℝ ↦ Real.negLog ‖g y‖ * Real.poissonKernelRight D (-y - y₀)) volume := by
  obtain ⟨hg_diff, C, _, a, ha, hgrowth⟩ := (isExponentialType1_def g).mp hg
  have hhardy := isRightHalfPlaneHardy_exp_rotate hg_diff ha hgrowth hreal
  obtain ⟨s₀, hs₀_re, hs₀_ne⟩ := exists_re_pos_ne_zero hg_diff a hne
  let D : ℝ := s₀.re
  let y₀ : ℝ := s₀.im
  have hD : 0 < D := hs₀_re
  have hs₀_eq : ((0 + D : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I = s₀ := by
    rw [zero_add]
    exact Complex.re_add_im s₀
  have hval : g (Complex.I * (((0 + D : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I)) *
      Complex.exp (-(a : ℂ) * (((0 + D : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I)) ≠ 0 := by
    rwa [hs₀_eq]
  have hae_neg : ∀ᵐ t : ℝ ∂volume,
      g (-t) * Complex.exp (-((a : ℂ) * ((t : ℂ) * Complex.I))) ≠ 0 :=
    hhardy.ae_ne_zero ⟨s₀, hs₀_re, hs₀_ne⟩
  have hae_g : ∀ᵐ y : ℝ ∂volume, g y ≠ 0 := by
    have hae_neg' : ∀ᵐ t : ℝ ∂volume, g ((-t : ℝ) : ℂ) ≠ 0 :=
      hae_neg.mono fun t ht hgt ↦ ht (by rw [Complex.ofReal_neg] at hgt; simp [hgt])
    have hae_neg'' : ∀ᵐ y : ℝ ∂volume, g ((-(-y) : ℝ) : ℂ) ≠ 0 :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hae_neg'
    exact hae_neg''.mono fun y hy ↦ by simpa only [neg_neg] using hy
  obtain ⟨hlog, hpos, hneg, -⟩ := hhardy.szego_jensen_inequality hD y₀ hval
  have hnorm_eq : ∀ t : ℝ,
      ‖g (-t) * Complex.exp (-((a : ℂ) * ((t : ℂ) * Complex.I)))‖ = ‖g (-t)‖ := fun t ↦ by
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((a : ℂ) * ((t : ℂ) * Complex.I))).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]
  refine ⟨D, y₀, hD, hae_g, ?_, ?_, ?_⟩
  · refine integrable_comp_neg_of_integrable (hlog.congr (.of_forall fun t ↦ ?_))
    dsimp only; rw [hnorm_eq t, Complex.ofReal_neg, neg_neg]
  · refine integrable_comp_neg_of_integrable (hpos.congr (.of_forall fun t ↦ ?_))
    dsimp only; rw [hnorm_eq t, Complex.ofReal_neg, neg_neg]
  · refine integrable_comp_neg_of_integrable (hneg.congr (.of_forall fun t ↦ ?_))
    dsimp only; rw [hnorm_eq t, Complex.ofReal_neg, neg_neg]

private lemma integrable_div_one_add_sq_of_mul_poissonKernelRight {D y₀ : ℝ} (hD : 0 < D)
    {φ : ℝ → ℝ} (hφ : Integrable (fun y : ℝ ↦ φ y * Real.poissonKernelRight D (-y - y₀)) volume) :
    Integrable (fun y : ℝ ↦ φ y / (1 + y ^ 2)) volume := by
  let w : ℝ → ℝ := fun y ↦ (1 + y ^ 2)⁻¹ / Real.poissonKernelRight D (-y - y₀)
  have hw_cont : Continuous w := by
    have hnum : Continuous (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun y ↦ by positivity)
    have hden : Continuous (fun y : ℝ ↦ Real.poissonKernelRight D (-y - y₀)) :=
      (Real.continuous_poissonKernelRight hD.ne').comp (continuous_neg.sub continuous_const)
    exact hnum.div hden (fun y ↦ (Real.poissonKernelRight_pos hD _).ne')
  have hw_bound : ∀ y : ℝ, ‖w y‖ ≤ π * (D ^ 2 + 2 + 2 * y₀ ^ 2) / D := fun y ↦ by
    have hp_pos : 0 < Real.poissonKernelRight D (-y - y₀) := Real.poissonKernelRight_pos hD _
    have hw_nonneg : 0 ≤ w y := by
      dsimp only [w]
      exact div_nonneg (inv_nonneg.mpr (by positivity)) hp_pos.le
    rw [Real.norm_of_nonneg hw_nonneg]
    dsimp only [w]
    rw [Real.poissonKernelRight_apply]
    have hden_pos : 0 < D * (1 + y ^ 2) := by positivity
    have hnum_le : D ^ 2 + (-y - y₀) ^ 2 ≤ (D ^ 2 + 2 + 2 * y₀ ^ 2) * (1 + y ^ 2) := by
      have hsq : (-y - y₀) ^ 2 ≤ 2 * y ^ 2 + 2 * y₀ ^ 2 := by nlinarith [sq_nonneg (y - y₀)]
      nlinarith [sq_nonneg y, sq_nonneg y₀, sq_nonneg D]
    have heq : (1 + y ^ 2)⁻¹ / (D / (π * (D ^ 2 + (-y - y₀) ^ 2))) =
        π * (D ^ 2 + (-y - y₀) ^ 2) / (D * (1 + y ^ 2)) := by
      field_simp [hD.ne', (show 1 + y ^ 2 ≠ 0 by positivity), Real.pi_ne_zero]
    rw [heq, div_le_div_iff₀ hden_pos hD]
    have hscale : (D ^ 2 + (-y - y₀) ^ 2) * (π * D) ≤
        ((D ^ 2 + 2 + 2 * y₀ ^ 2) * (1 + y ^ 2)) * (π * D) :=
      mul_le_mul_of_nonneg_right hnum_le (mul_pos Real.pi_pos hD).le
    linarith
  have hmul := hφ.bdd_mul hw_cont.aestronglyMeasurable (.of_forall hw_bound)
  refine hmul.congr (.of_forall fun y ↦ ?_)
  have hp_ne : Real.poissonKernelRight D (-y - y₀) ≠ 0 :=
    (Real.poissonKernelRight_pos hD _).ne'
  dsimp only [w]
  field_simp [hp_ne, (show 1 + y ^ 2 ≠ 0 by positivity)]

/-- **Cartwright–Levinson real nonvanishing.** If `g : ℂ → ℂ` is entire of exponential type,
bounded on `ℝ`, and not identically zero, then `g y ≠ 0` for Lebesgue-almost every `y : ℝ`. -/
theorem ae_ne_zero_of_bounded_real {g : ℂ → ℂ} (hg : IsExponentialType1 g)
    {M : ℝ} (hreal : ∀ x : ℝ, ‖g x‖ ≤ M) (hne : ∃ z₀ : ℂ, g z₀ ≠ 0) :
    ∀ᵐ y : ℝ ∂volume, g y ≠ 0 := by
  obtain ⟨_, _, _, hae, -⟩ := szego_jensen_setup hg hreal hne
  exact hae

/-- **Cartwright–Levinson theorem (Koosis, *The Logarithmic Integral I*, Section III.G).**
If `g : ℂ → ℂ` is entire of exponential type, bounded on `ℝ`, and not identically zero, then
`y ↦ Real.log ‖g y‖ / (1 + y ^ 2)` is Lebesgue integrable on `ℝ` (and hence its integral is
strictly greater than `-∞`). -/
theorem integrable_log_norm_div_one_add_sq {g : ℂ → ℂ} (hg : IsExponentialType1 g)
    {M : ℝ} (hreal : ∀ x : ℝ, ‖g x‖ ≤ M) (hne : ∃ z₀ : ℂ, g z₀ ≠ 0) :
    Integrable (fun y : ℝ ↦ Real.log ‖g y‖ / (1 + y ^ 2)) volume := by
  obtain ⟨D, y₀, hD, _, hlog, -⟩ := szego_jensen_setup hg hreal hne
  exact integrable_div_one_add_sq_of_mul_poissonKernelRight hD hlog

/-- Positive logarithmic part `y ↦ Real.posLog ‖g y‖ / (1 + y ^ 2)` is Lebesgue integrable on `ℝ`
under the Cartwright–Levinson hypotheses. -/
theorem integrable_posLog_norm_div_one_add_sq {g : ℂ → ℂ} (hg : IsExponentialType1 g)
    {M : ℝ} (hreal : ∀ x : ℝ, ‖g x‖ ≤ M) (hne : ∃ z₀ : ℂ, g z₀ ≠ 0) :
    Integrable (fun y : ℝ ↦ Real.posLog ‖g y‖ / (1 + y ^ 2)) volume := by
  obtain ⟨D, y₀, hD, _, _, hpos, -⟩ := szego_jensen_setup hg hreal hne
  exact integrable_div_one_add_sq_of_mul_poissonKernelRight hD hpos

/-- Negative logarithmic part `y ↦ Real.negLog ‖g y‖ / (1 + y ^ 2)` is Lebesgue integrable on `ℝ`
under the Cartwright–Levinson hypotheses. -/
theorem integrable_negLog_norm_div_one_add_sq {g : ℂ → ℂ} (hg : IsExponentialType1 g)
    {M : ℝ} (hreal : ∀ x : ℝ, ‖g x‖ ≤ M) (hne : ∃ z₀ : ℂ, g z₀ ≠ 0) :
    Integrable (fun y : ℝ ↦ Real.negLog ‖g y‖ / (1 + y ^ 2)) volume := by
  obtain ⟨D, y₀, hD, _, _, _, hneg⟩ := szego_jensen_setup hg hreal hne
  exact integrable_div_one_add_sq_of_mul_poissonKernelRight hD hneg

/-- **Gaussian-decay uniqueness corollary.** If `g : ℂ → ℂ` is entire of exponential type and
satisfies `‖g y‖ ≤ C * Real.exp (-y ^ 2)` for all `y : ℝ`, then `g = 0`. -/
theorem eq_zero_of_le_exp_neg_sq {g : ℂ → ℂ} (hg : IsExponentialType1 g)
    {C : ℝ} (hbound : ∀ y : ℝ, ‖g y‖ ≤ C * Real.exp (-y ^ 2)) : g = 0 := by
  by_contra hne_fun
  have hne : ∃ z₀ : ℂ, g z₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne_fun (funext h0)
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_right C 1)
  have hbound' : ∀ y : ℝ, ‖g y‖ ≤ C' * Real.exp (-y ^ 2) := fun y ↦
    (hbound y).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)
  have hreal : ∀ y : ℝ, ‖g y‖ ≤ C' := fun y ↦ by
    have hexp : Real.exp (-y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
    exact (hbound' y).trans (by nlinarith)
  have hae := ae_ne_zero_of_bounded_real hg hreal hne
  have hlog := integrable_log_norm_div_one_add_sq hg hreal hne
  have hinv := integrable_inv_one_add_sq
  have hlogC : Integrable (fun y : ℝ ↦ Real.log C' / (1 + y ^ 2)) volume := by
    simpa only [div_eq_mul_inv] using hinv.const_mul (Real.log C')
  have hdiff : Integrable (fun y : ℝ ↦ Real.log C' / (1 + y ^ 2) -
      Real.log ‖g y‖ / (1 + y ^ 2)) volume := hlogC.sub hlog
  have hsq_meas : AEStronglyMeasurable (fun y : ℝ ↦ y ^ 2 / (1 + y ^ 2)) volume :=
    ((continuous_pow 2).div (by fun_prop) (fun y ↦ by positivity)).aestronglyMeasurable
  have hsq_int : Integrable (fun y : ℝ ↦ y ^ 2 / (1 + y ^ 2)) volume := by
    refine hdiff.mono' hsq_meas (hae.mono fun y hy ↦ ?_)
    have hnorm_pos : 0 < ‖g y‖ := norm_pos_iff.mpr hy
    have hlog_le : Real.log ‖g y‖ ≤ Real.log C' - y ^ 2 := by
      have h1 := Real.log_le_log hnorm_pos (hbound' y)
      rwa [Real.log_mul hC'_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have hden_pos : 0 < 1 + y ^ 2 := by positivity
    have h0 : 0 ≤ y ^ 2 / (1 + y ^ 2) := by positivity
    rw [Real.norm_of_nonneg h0]
    rw [← sub_div, div_le_div_iff_of_pos_right hden_pos]
    linarith
  have hinv' : Integrable (fun y : ℝ ↦ (1 : ℝ) / (1 + y ^ 2)) volume := by
    simpa only [one_div] using hinv
  have hone : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
    refine (hinv'.add hsq_int).congr (.of_forall fun y ↦ ?_)
    have hden : 1 + y ^ 2 ≠ 0 := by positivity
    dsimp only
    rw [Pi.add_apply, ← add_div, div_self hden]
  have hfin : volume (Set.univ : Set ℝ) < ⊤ := by
    simpa using (integrableOn_const_iff (C := (1 : ℝ)) (s := Set.univ)).mp hone.integrableOn
  simp at hfin

end CartwrightLevinson

end IsExponentialType1

section Witnesses

/-- Positive base-case witness: `z ↦ Complex.exp (I * z)` is entire of exponential type, bounded
on `ℝ`, and nonzero with integrable `log ‖exp (I * y)‖ / (1 + y ^ 2) = 0`. -/
theorem exp_I_mul_isExponentialType1_witness :
    IsExponentialType1 (fun z : ℂ ↦ Complex.exp (Complex.I * z)) ∧
      (∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ ≤ 1) ∧
      (∃ z₀ : ℂ, Complex.exp (Complex.I * z₀) ≠ 0) ∧
      Integrable (fun y : ℝ ↦
        Real.log ‖Complex.exp (Complex.I * (y : ℂ))‖ / (1 + y ^ 2)) volume := by
  have hexp : IsExponentialType1 (fun z : ℂ ↦ Complex.exp (Complex.I * z)) := by
    rw [isExponentialType1_def]
    refine ⟨(differentiable_const _ |>.mul differentiable_id).cexp, 1, zero_lt_one, 1,
      zero_lt_one, fun z ↦ ?_⟩
    rw [one_mul, Complex.norm_exp, one_mul, Real.exp_le_exp]
    have hre : (Complex.I * z).re = -z.im := by simp
    rw [hre]
    exact (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)
  have hreal : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ ≤ 1 := fun x ↦ by
    rw [Complex.norm_exp]
    simp
  have hne : ∃ z₀ : ℂ, Complex.exp (Complex.I * z₀) ≠ 0 := ⟨0, by simp⟩
  exact ⟨hexp, hreal, hne, hexp.integrable_log_norm_div_one_add_sq hreal hne⟩

/-- Sharpness witness: `z ↦ Complex.exp (-z ^ 2)` satisfies the Gaussian decay bound on `ℝ` and
is nonzero, so it fails `Complex.IsExponentialType1`. -/
theorem not_isExponentialType1_exp_neg_sq :
    (∀ y : ℝ, ‖Complex.exp (-(y : ℂ) ^ 2)‖ ≤ 1 * Real.exp (-y ^ 2)) ∧
      ¬ IsExponentialType1 (fun z : ℂ ↦ Complex.exp (-z ^ 2)) := by
  refine ⟨fun y ↦ ?_, fun hexp ↦ ?_⟩
  · rw [one_mul, Complex.norm_exp]
    have hre : (-(y : ℂ) ^ 2).re = -y ^ 2 := by
      have heq : -(y : ℂ) ^ 2 = ((-y ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.ofReal_re]
    rw [hre]
  · have h0 := IsExponentialType1.eq_zero_of_le_exp_neg_sq hexp fun y ↦ by
      rw [one_mul, Complex.norm_exp]
      have hre : (-(y : ℂ) ^ 2).re = -y ^ 2 := by
        have heq : -(y : ℂ) ^ 2 = ((-y ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.ofReal_re]
      rw [hre]
    have h1 : Complex.exp (-(0 : ℂ) ^ 2) = 0 := congrFun h0 0
    simp at h1

end Witnesses

end Complex
