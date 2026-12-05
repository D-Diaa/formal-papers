/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.OleinikRegularity
public import PaperLib.Analysis.NonlinearKineticDecoupling.CounterPropRiemann

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distributional Viscous Kružkov Entropy Inequality

Proves the space-time distributional viscous Kružkov entropy inequality for bounded classical
solutions of the one-dimensional scalar parabolic conservation law
$\partial_t u^\varepsilon + \partial_x f(u^\varepsilon) = \varepsilon \partial_{xx} u^\varepsilon$
on $(0, \infty) \times \mathbb{R}$ under standard Lean axioms.

## Main declarations

* `PaperLib.ConservationLaw.kruzkov_viscous_entropy_ineq`: for $f \in C^1(\mathbb{R})$,
  $\varepsilon > 0$,
  a uniformly bounded classical viscous solution $u^\varepsilon$, any $k \in \mathbb{R}$, and any
  non-negative test function $\varphi \in C^\infty_c((0, \infty) \times \mathbb{R})$,
  $\iint_{(0, \infty) \times \mathbb{R}} (|u^\varepsilon - k| \partial_t \varphi +
  q_k(u^\varepsilon) \partial_x \varphi + \varepsilon |u^\varepsilon - k| \partial_{xx} \varphi)
  \ge 0$.
-/

public section

noncomputable section

open ConservationLaw

namespace PaperLib.ConservationLaw

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

private lemma one_le_two_enat : (1 : WithTop ℕ∞) ≤ 2 := by norm_num

private lemma two_le_infty_enat : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp

private lemma one_le_infty_enat : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp

private lemma one_ne_zero_enat : (1 : WithTop ℕ∞) ≠ 0 := by norm_num

private lemma two_ne_zero_enat : (2 : WithTop ℕ∞) ≠ 0 := by norm_num

private lemma infty_ne_zero_enat : (∞ : WithTop ℕ∞) ≠ 0 := by simp

private def smoothAbs (α s : ℝ) : ℝ := Real.sqrt (s ^ 2 + α ^ 2) - α

private def smoothAbsDeriv (α s : ℝ) : ℝ := s / Real.sqrt (s ^ 2 + α ^ 2)

private def smoothAbsDeriv2 (α s : ℝ) : ℝ := α ^ 2 / (Real.sqrt (s ^ 2 + α ^ 2)) ^ 3

private lemma sqrt_sq_add_sq_pos {α : ℝ} (hα : 0 < α) (s : ℝ) :
    0 < Real.sqrt (s ^ 2 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)

private lemma smoothAbs_nonneg {α : ℝ} (hα : 0 < α) (s : ℝ) : 0 ≤ smoothAbs α s := by
  have : α ≤ Real.sqrt (s ^ 2 + α ^ 2) :=
    (Real.sqrt_sq hα.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  unfold smoothAbs; linarith

private lemma smoothAbs_le_abs {α : ℝ} (hα : 0 < α) (s : ℝ) : smoothAbs α s ≤ |s| := by
  have : Real.sqrt (s ^ 2 + α ^ 2) ≤ |s| + α :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs s, abs_nonneg s, hα]⟩
  unfold smoothAbs; linarith

private lemma hasDerivAt_sqrt_sq_add_sq {α : ℝ} (hα : 0 < α) (s : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 + α ^ 2)) (s / Real.sqrt (s ^ 2 + α ^ 2)) s := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + α ^ 2) (2 * s) s :=
    ((hasDerivAt_pow 2 s).add (hasDerivAt_const s (α ^ 2))).congr_deriv (by ring)
  exact (h1.sqrt (by positivity)).congr_deriv (by field_simp)

private lemma hasDerivAt_smoothAbs {α : ℝ} (hα : 0 < α) (s : ℝ) :
    HasDerivAt (smoothAbs α) (smoothAbsDeriv α s) s :=
  ((hasDerivAt_sqrt_sq_add_sq hα s).sub (hasDerivAt_const s α)).congr_deriv
    (by unfold smoothAbsDeriv; ring)

private lemma hasDerivAt_smoothAbsDeriv {α : ℝ} (hα : 0 < α) (s : ℝ) :
    HasDerivAt (smoothAbsDeriv α) (smoothAbsDeriv2 α s) s := by
  have hr : Real.sqrt (s ^ 2 + α ^ 2) ≠ 0 := (sqrt_sq_add_sq_pos hα s).ne'
  refine ((hasDerivAt_id s).div (hasDerivAt_sqrt_sq_add_sq hα s) hr).congr_deriv ?_
  have hsq : Real.sqrt (s ^ 2 + α ^ 2) ^ 2 = s ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  unfold smoothAbsDeriv2; dsimp only [id]; field_simp [hr]; rw [hsq]; ring

private lemma abs_smoothAbsDeriv_le_one {α : ℝ} (hα : 0 < α) (s : ℝ) :
    |smoothAbsDeriv α s| ≤ 1 := by
  unfold smoothAbsDeriv
  rw [abs_div, abs_of_pos (sqrt_sq_add_sq_pos hα s), div_le_one (sqrt_sq_add_sq_pos hα s)]
  exact (Real.sqrt_sq_eq_abs s).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))

private lemma smoothAbsDeriv2_nonneg {α : ℝ} (hα : 0 < α) (s : ℝ) : 0 ≤ smoothAbsDeriv2 α s := by
  unfold smoothAbsDeriv2; have := sqrt_sq_add_sq_pos hα s; positivity

private lemma contDiff_smoothAbs {α : ℝ} (hα : 0 < α) : ContDiff ℝ ∞ (smoothAbs α) :=
  (((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ by positivity).sub contDiff_const

private lemma contDiff_smoothAbsDeriv {α : ℝ} (hα : 0 < α) : ContDiff ℝ ∞ (smoothAbsDeriv α) :=
  contDiff_id.div (((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ by positivity)
    fun s ↦ (sqrt_sq_add_sq_pos hα s).ne'

private lemma contDiff_deriv_of_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g from hg)).2.2

private lemma contDiffOn_prod_const (x : ℝ) : ContDiffOn ℝ 2 (fun s : ℝ ↦ (s, x)) (Set.Ioi 0) :=
  contDiffOn_id.prodMk contDiffOn_const

private lemma hasDerivAt_of_cd1 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : ℝ) :
    HasDerivAt g (deriv g x) x := (hg.differentiable one_ne_zero_enat x).hasDerivAt

private lemma hasDerivAt_of_cd2 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ) :
    HasDerivAt g (deriv g x) x := (hg.differentiable two_ne_zero_enat x).hasDerivAt

private lemma hasDerivAt_prod_fst (p : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
  (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)

private lemma hasDerivAt_prod_snd (p : ℝ × ℝ) :
    HasDerivAt (fun w : ℝ ↦ (p.1, w)) ((0 : ℝ), (1 : ℝ)) p.2 :=
  (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)

private lemma hasDerivAt_fst_halfSpace {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ F (s, x)) (deriv (fun s ↦ F (s, x)) t) t :=
  (((hF.comp (contDiffOn_prod_const x) fun _ hs ↦ ⟨hs, trivial⟩).differentiableOn
    two_ne_zero_enat).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt

private lemma continuousOn_deriv_fst_halfSpace {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ F (s, p.2)) p.1) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
  ((hF.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) le_rfl).clm_apply
    continuousOn_const).congr fun p hp ↦ (((hF.differentiableOn one_ne_zero_enat).differentiableAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_prod_fst p)).deriv

private lemma continuousOn_deriv_snd_halfSpace {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun w ↦ F (p.1, w)) p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
  ((hF.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) le_rfl).clm_apply
    continuousOn_const).congr fun p hp ↦ (((hF.differentiableOn one_ne_zero_enat).differentiableAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).hasFDerivAt.comp_hasDerivAt p.2
      (hasDerivAt_prod_snd p)).deriv

private lemma integrableOn_halfSpace_of_compact {F : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hK_sub : K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    (hF_cont : ContinuousOn F (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    (hF_zero : ∀ p, p ∉ K → F p = 0) : IntegrableOn F (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
  refine ((integrable_indicator_iff hK.measurableSet).mpr
    ((hF_cont.mono hK_sub).integrableOn_compact hK)).integrableOn.congr
      (Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ K
  · rw [Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp, hF_zero p hp]

private lemma tendsto_one_div_nat_add_one :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
    fun n ↦ (one_div ((n : ℝ) + 1)).symm

private def smoothFlux (f : ℝ → ℝ) (k α s : ℝ) : ℝ :=
  ∫ r in k..s, smoothAbsDeriv α (r - k) * deriv f r

private lemma hasDerivAt_smoothFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (k : ℝ) {α : ℝ} (hα : 0 < α)
    (s : ℝ) : HasDerivAt (smoothFlux f k α) (smoothAbsDeriv α (s - k) * deriv f s) s := by
  have hcont : Continuous (fun r ↦ smoothAbsDeriv α (r - k) * deriv f r) :=
    ((contDiff_smoothAbsDeriv hα).continuous.comp (continuous_id.sub continuous_const)).mul
      (hf.continuous_deriv le_rfl)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable k s)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

private lemma contDiff_smoothFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (k : ℝ) {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ 1 (smoothFlux f k α) :=
  contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_smoothFlux hf k hα s).differentiableAt, by
    rw [show deriv (smoothFlux f k α) = fun r ↦ smoothAbsDeriv α (r - k) * deriv f r from
      funext fun r ↦ (hasDerivAt_smoothFlux hf k hα r).deriv]
    exact ((contDiff_smoothAbsDeriv hα).continuous.comp (continuous_id.sub continuous_const)).mul
      (hf.continuous_deriv le_rfl)⟩

private lemma tendsto_smoothFlux {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (k s : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothFlux f k (1 / ((n : ℝ) + 1)) s) atTop
      (𝓝 (TauCeti.PDE.kruzkovFlux f k s)) := by
  let αn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hα_pos : ∀ n : ℕ, 0 < αn n := fun _ ↦ by positivity
  have hf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hftc : ∀ {a b : ℝ}, a ≤ b → f b - f a = ∫ r in Set.Ioc a b, deriv f r := fun {a b} hab ↦ by
    rw [← intervalIntegral.integral_of_le hab]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_of_cd1 hf x) (hf_cont.intervalIntegrable a b)).symm
  have hsign : ∀ r : ℝ, r ≠ k → Tendsto (fun n : ℕ ↦ smoothAbsDeriv (αn n) (r - k)) atTop
      (𝓝 (if k ≤ r then (1 : ℝ) else -1)) := fun r hr ↦ by
    have hne : r - k ≠ 0 := sub_ne_zero.mpr hr
    have hlim : Tendsto (fun n : ℕ ↦ (r - k) / Real.sqrt ((r - k) ^ 2 + (αn n) ^ 2)) atTop
        (𝓝 ((r - k) / Real.sqrt ((r - k) ^ 2 + 0 ^ 2))) := tendsto_const_nhds.div
      ((tendsto_const_nhds.add (tendsto_one_div_nat_add_one.pow 2)).sqrt)
      (by simp [Real.sqrt_sq_eq_abs, hne])
    have htarget : (r - k) / Real.sqrt ((r - k) ^ 2 + 0 ^ 2) = if k ≤ r then (1 : ℝ) else -1 := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_sq_eq_abs]
      split_ifs with hkr
      · have hp : 0 < r - k := sub_pos.mpr (lt_of_le_of_ne hkr hr.symm)
        rw [abs_of_pos hp, div_self hp.ne']
      · have hn : r - k < 0 := sub_neg.mpr (lt_of_not_ge hkr)
        rw [abs_of_neg hn, div_neg, div_self hn.ne]
    rwa [htarget] at hlim
  have hdom : ∀ {a b c : ℝ}, (∀ᵐ r ∂(volume.restrict (Set.Ioc a b)),
      Tendsto (fun n : ℕ ↦ smoothAbsDeriv (αn n) (r - k) * deriv f r) atTop (𝓝 (c * deriv f r))) →
      Tendsto (fun n : ℕ ↦ ∫ r in Set.Ioc a b, smoothAbsDeriv (αn n) (r - k) * deriv f r) atTop
        (𝓝 (∫ r in Set.Ioc a b, c * deriv f r)) := fun hpt ↦
    tendsto_integral_of_dominated_convergence (fun r ↦ |deriv f r|)
      (fun n ↦ (((contDiff_smoothAbsDeriv (hα_pos n)).continuous.comp
        (continuous_id.sub continuous_const)).mul hf_cont).aestronglyMeasurable.restrict)
      ((hf_cont.abs.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self)
      (fun n ↦ Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_smoothAbsDeriv_le_one (hα_pos n) _)
          (abs_nonneg _)).trans (by simp)) hpt
  rcases lt_trichotomy k s with hks | rfl | hsk
  · rw [TauCeti.PDE.kruzkovFlux_apply, ite_eq_left_iff.mpr fun h ↦ absurd hks.le h, hftc hks.le]
    simp only [smoothFlux, intervalIntegral.integral_of_le hks.le]
    simpa only [one_mul] using hdom (c := 1) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have h1 := hsign r hr.1.ne'; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr.1.le h] at h1
      exact h1.mul_const (deriv f r))
  · simp [smoothFlux]
  · rw [TauCeti.PDE.kruzkovFlux_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hsk),
      hftc hsk.le, show (fun n : ℕ ↦ smoothFlux f k (αn n) s) = fun n : ℕ ↦
        -∫ r in Set.Ioc s k, smoothAbsDeriv (αn n) (r - k) * deriv f r from funext fun n ↦ by
          simp only [smoothFlux, intervalIntegral.integral_symm s k,
            intervalIntegral.integral_of_le hsk.le]]
    simpa only [neg_one_mul, integral_neg, neg_neg] using Tendsto.neg (hdom (c := -1) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (ae_iff.mpr (by simp : volume {r : ℝ | ¬ r ≠ k} = 0))] with r hr hne
      have h1 := hsign r hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (lt_of_le_of_ne hr.2 hne))] at h1
      exact h1.mul_const (deriv f r)))

private lemma kruzkov_viscous_smooth_ineq {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) {u₀ : ℝ → ℝ} {uε : ℝ → ℝ → ℝ}
    (hu : IsViscousConservationSolutionOn f ε u₀ uε) (k : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    (hφt : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) ∧
      ∀ p, p ∉ tsupport φ → deriv (fun s ↦ φ (s, p.2)) p.1 = 0)
    (hφx : Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) ∧
      ∀ p, p ∉ tsupport φ → deriv (fun w ↦ φ (p.1, w)) p.2 = 0)
    (hφxx : Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (fun w ↦ φ (p.1, w))) p.2) ∧
      ∀ p, p ∉ tsupport φ → deriv (deriv (fun w ↦ φ (p.1, w))) p.2 = 0) :
    0 ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (smoothAbs α (uε p.1 p.2 - k) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        smoothFlux f k α (uε p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2 +
        ε * smoothAbs α (uε p.1 p.2 - k) * deriv (deriv (fun w ↦ φ (p.1, w))) p.2) := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hΩ_meas : MeasurableSet Ω := measurableSet_Ioi.prod MeasurableSet.univ
  have hφ_cd := hφ.isSmoothCompactTestOn.contDiff
  have hφ_cs := hφ.isSmoothCompactTestOn.hasCompactSupport
  have hφ_sub := hφ.isSmoothCompactTestOn.tsupport_subset
  let η : ℝ → ℝ := fun s ↦ smoothAbs α (s - k); let q : ℝ → ℝ := smoothFlux f k α
  have hη_cd : ContDiff ℝ 2 η :=
    ((contDiff_smoothAbs hα).of_le two_le_infty_enat).comp (contDiff_id.sub contDiff_const)
  have hq_cd : ContDiff ℝ 1 q := contDiff_smoothFlux hf k hα
  let F_t : ℝ × ℝ → ℝ := fun p ↦
    deriv (fun s ↦ η (uε s p.2)) p.1 * φ p + η (uε p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1
  let F_s : ℝ × ℝ → ℝ := fun p ↦
    deriv (fun w ↦ q (uε p.1 w)) p.2 * φ p + q (uε p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2 -
      ε * (deriv (deriv (fun w ↦ η (uε p.1 w))) p.2 * φ p -
        η (uε p.1 p.2) * deriv (deriv (fun w ↦ φ (p.1, w))) p.2)
  let rhs_α : ℝ × ℝ → ℝ := fun p ↦ η (uε p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
    q (uε p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2 +
    ε * η (uε p.1 p.2) * deriv (deriv (fun w ↦ φ (p.1, w))) p.2
  let diss : ℝ × ℝ → ℝ := fun p ↦
    ε * smoothAbsDeriv2 α (uε p.1 p.2 - k) * (deriv (uε p.1) p.2) ^ 2 * φ p
  have hpointwise : ∀ p ∈ Ω, rhs_α p = F_t p + F_s p + diss p := fun p hp ↦ by
    have ht : 0 < p.1 := hp.1; have hu_t := hasDerivAt_fst_halfSpace hu.contDiffOn ht p.2
    have hu_x := hasDerivAt_of_cd2 (hu.contDiff_slice ht) p.2
    have hη_at : ∀ z, HasDerivAt η (smoothAbsDeriv α (z - k)) z := fun z ↦
      (HasDerivAt.comp (h := fun s : ℝ ↦ s - k) z (hasDerivAt_smoothAbs hα (z - k))
        ((hasDerivAt_id z).sub_const k)).congr_deriv (by ring)
    have hη_t : deriv (fun s ↦ η (uε s p.2)) p.1 =
        smoothAbsDeriv α (uε p.1 p.2 - k) * deriv (fun s ↦ uε s p.2) p.1 :=
      (HasDerivAt.comp (h := fun s ↦ uε s p.2) p.1 (hη_at (uε p.1 p.2)) hu_t).deriv
    have hq_x : deriv (fun w ↦ q (uε p.1 w)) p.2 =
        smoothAbsDeriv α (uε p.1 p.2 - k) * deriv (fun w ↦ f (uε p.1 w)) p.2 := by
      change deriv (q ∘ uε p.1) p.2 = smoothAbsDeriv α (uε p.1 p.2 - k) * deriv (f ∘ uε p.1) p.2
      rw [((hasDerivAt_smoothFlux hf k hα (uε p.1 p.2)).comp p.2 hu_x).deriv,
        ((hasDerivAt_of_cd1 hf _).comp p.2 hu_x).deriv]; ring
    have hη_xx : deriv (deriv (fun w ↦ η (uε p.1 w))) p.2 =
        smoothAbsDeriv2 α (uε p.1 p.2 - k) * (deriv (uε p.1) p.2) ^ 2 +
          smoothAbsDeriv α (uε p.1 p.2 - k) * deriv (deriv (uε p.1)) p.2 := by
      rw [show deriv (fun w ↦ η (uε p.1 w)) = fun w ↦ smoothAbsDeriv α (uε p.1 w - k) *
          deriv (uε p.1) w from funext fun w ↦ (HasDerivAt.comp (h := uε p.1) w
            (hη_at (uε p.1 w)) (hasDerivAt_of_cd2 (hu.contDiff_slice ht) w)).deriv]
      have hprod : HasDerivAt (fun w ↦ smoothAbsDeriv α (uε p.1 w - k) * deriv (uε p.1) w)
          (smoothAbsDeriv2 α (uε p.1 p.2 - k) * deriv (uε p.1) p.2 * deriv (uε p.1) p.2 +
            smoothAbsDeriv α (uε p.1 p.2 - k) * deriv (deriv (uε p.1)) p.2) p.2 :=
        (HasDerivAt.comp (h := fun w ↦ uε p.1 w - k) p.2
          (hasDerivAt_smoothAbsDeriv hα (uε p.1 p.2 - k)) (hu_x.sub_const k)).mul
          (hasDerivAt_of_cd1 (contDiff_deriv_of_two (hu.contDiff_slice ht)) p.2)
      rw [hprod.deriv]; ring
    have hpde := hu.pde_eq ht p.2; simp only [smul_eq_mul] at hpde
    simp only [rhs_α, F_t, F_s, diss, hη_t, hq_x, hη_xx]
    linarith [show smoothAbsDeriv α (uε p.1 p.2 - k) * (deriv (fun s ↦ uε s p.2) p.1 +
      deriv (fun w ↦ f (uε p.1 w)) p.2 - ε * deriv (deriv (uε p.1)) p.2) * φ p = 0 by
      rw [hpde, sub_self, mul_zero, zero_mul]]
  have hηu := hη_cd.continuous.comp_continuousOn hu.contDiffOn.continuousOn
  have hqu := hq_cd.continuous.comp_continuousOn hu.contDiffOn.continuousOn
  have hFt_cont : ContinuousOn F_t Ω := ((continuousOn_deriv_fst_halfSpace
    ((hη_cd.comp_contDiffOn hu.contDiffOn).of_le one_le_two_enat)).mul
    hφ_cd.continuous.continuousOn).add (hηu.mul hφt.1.continuousOn)
  have hrhs_cont : ContinuousOn rhs_α Ω := ((hηu.mul hφt.1.continuousOn).add
    (hqu.mul hφx.1.continuousOn)).add ((continuousOn_const.mul hηu).mul hφxx.1.continuousOn)
  have hdiss_cont : ContinuousOn diss Ω := ((continuousOn_const.mul ((continuous_const.div
    ((((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt.pow 3)
    fun s ↦ (pow_pos (sqrt_sq_add_sq_pos hα (s - k)) 3).ne').comp_continuousOn
    hu.contDiffOn.continuousOn)).mul
    ((continuousOn_deriv_snd_halfSpace (hu.contDiffOn.of_le one_le_two_enat)).pow 2)).mul
    hφ_cd.continuous.continuousOn
  have hFs_cont : ContinuousOn F_s Ω :=
    ((hrhs_cont.sub hFt_cont).sub hdiss_cont).congr fun p hp ↦ by
      simp only [Pi.sub_apply]; linarith [hpointwise p hp]
  have hFt_int := integrableOn_halfSpace_of_compact hφ_cs hφ_sub hFt_cont fun p hp ↦ by
    simp [F_t, eq_zero_of_notMem_tsupport hp, hφt.2 p hp]
  have hFs_int := integrableOn_halfSpace_of_compact hφ_cs hφ_sub hFs_cont fun p hp ↦ by
    simp [F_s, eq_zero_of_notMem_tsupport hp, hφx.2 p hp, hφxx.2 p hp]
  have hdiss_int := integrableOn_halfSpace_of_compact hφ_cs hφ_sub hdiss_cont fun p hp ↦ by
    simp [diss, eq_zero_of_notMem_tsupport hp]
  have hvol : (volume : Measure (ℝ × ℝ)).restrict Ω = (volume.restrict (Set.Ioi (0 : ℝ))).prod
      volume := by rw [Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hFt_zero : ∫ p in Ω, F_t p = 0 := by
    rw [hvol, MeasureTheory.integral_prod F_t (hvol ▸ hFt_int),
      MeasureTheory.integral_integral_swap (f := fun t x ↦ F_t (t, x)) (hvol ▸ hFt_int)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_); dsimp only [Pi.zero_apply]
    let h_x : ℝ → ℝ := fun s ↦ if 0 < s then η (uε s x) * φ (s, x) else 0
    have hev_pos : ∀ {s : ℝ}, 0 < s → h_x =ᶠ[𝓝 s] fun r ↦ η (uε r x) * φ (r, x) := fun hs ↦ by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ioi.mp hr) h
    have hev_nonpos : ∀ {s : ℝ}, ¬ 0 < s → h_x =ᶠ[𝓝 s] fun _ ↦ 0 := fun hs ↦ by
      have hopen : IsOpen {r : ℝ | (r, x) ∉ tsupport φ} :=
        (isClosed_tsupport φ).isOpen_compl.preimage (continuous_id.prodMk continuous_const)
      filter_upwards [hopen.mem_nhds (fun hm ↦ hs (hφ_sub hm).1)] with r hr
      simp [h_x, eq_zero_of_notMem_tsupport hr]
    have hcomp : ContDiffOn ℝ 2 (fun r ↦ η (uε r x)) (Set.Ioi 0) :=
      (hη_cd.comp_contDiffOn hu.contDiffOn).comp (contDiffOn_prod_const x) fun r hr ↦ ⟨hr, trivial⟩
    have hφx_d1 : ContDiff ℝ 1 (fun r ↦ φ (r, x)) :=
      (hφ_cd.of_le one_le_infty_enat).comp (contDiff_id.prodMk contDiff_const)
    have hh_cd : ContDiff ℝ 1 h_x := contDiff_iff_contDiffAt.mpr fun s ↦ by
      by_cases hs : 0 < s
      · exact (((hcomp.contDiffAt (isOpen_Ioi.mem_nhds hs)).of_le one_le_two_enat).mul
          hφx_d1.contDiffAt).congr_of_eventuallyEq (hev_pos hs)
      · exact contDiffAt_const.congr_of_eventuallyEq (hev_nonpos hs)
    have hderiv_eq : ∀ s : ℝ, deriv h_x s = (Set.Ioi (0 : ℝ)).indicator (fun r ↦ F_t (r, x)) s :=
      fun s ↦ by
        by_cases hs : 0 < s
        · rw [Set.indicator_of_mem hs, (hev_pos hs).deriv_eq]
          exact (((hcomp.differentiableOn two_ne_zero_enat).differentiableAt
            (isOpen_Ioi.mem_nhds hs)).hasDerivAt.mul (hasDerivAt_of_cd1 hφx_d1 s)).deriv
        · rw [Set.indicator_of_notMem hs, (hev_nonpos hs).deriv_eq, deriv_const]
    rw [← integral_indicator measurableSet_Ioi]
    simpa only [← hderiv_eq] using integral_deriv_eq_zero_of_hasCompactSupport hh_cd
      (HasCompactSupport.of_support_subset_isCompact (hφ_cs.image continuous_fst) fun s hs ↦ by
        by_contra hnot
        simp [h_x, eq_zero_of_notMem_tsupport fun hm ↦ hnot ⟨(s, x), hm, rfl⟩] at hs)
  have hFs_zero : ∫ p in Ω, F_s p = 0 := by
    rw [hvol, MeasureTheory.integral_prod F_s (hvol ▸ hFs_int)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) ↦ ?_
    have hφt_cs : HasCompactSupport (fun w : ℝ ↦ φ (t, w)) :=
      HasCompactSupport.of_support_subset_isCompact (hφ_cs.image continuous_snd) fun w hw ↦
        ⟨(t, w), subset_tsupport φ hw, rfl⟩
    have hφt_cd : ContDiff ℝ 2 (fun w : ℝ ↦ φ (t, w)) :=
      (hφ_cd.of_le two_le_infty_enat).comp (contDiff_const.prodMk contDiff_id)
    have hηt_cd : ContDiff ℝ 2 (fun w : ℝ ↦ η (uε t w)) := hη_cd.comp (hu.contDiff_slice ht)
    have hqt_cd : ContDiff ℝ 1 (fun w : ℝ ↦ q (uε t w)) :=
      hq_cd.comp ((hu.contDiff_slice ht).of_le one_le_two_enat)
    have hφt'_cd := contDiff_deriv_of_two hφt_cd; have hηt'_cd := contDiff_deriv_of_two hηt_cd
    let g : ℝ → ℝ := fun w ↦ q (uε t w) * φ (t, w) -
      ε * (deriv (fun z ↦ η (uε t z)) w * φ (t, w) - η (uε t w) * deriv (fun z ↦ φ (t, z)) w)
    have hg_cd : ContDiff ℝ 1 g := (hqt_cd.mul (hφt_cd.of_le one_le_two_enat)).sub
      (contDiff_const.mul ((hηt'_cd.mul (hφt_cd.of_le one_le_two_enat)).sub
        ((hηt_cd.of_le one_le_two_enat).mul hφt'_cd)))
    rw [← integral_deriv_eq_zero_of_hasCompactSupport hg_cd
      (hφt_cs.mul_left.sub (hφt_cs.mul_left.sub hφt_cs.deriv.mul_left).mul_left)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    have hd : HasDerivAt g (F_s (t, w)) w := (((hasDerivAt_of_cd1 hqt_cd w).mul
      (hasDerivAt_of_cd1 (hφt_cd.of_le one_le_two_enat) w)).sub
      ((((hasDerivAt_of_cd1 hηt'_cd w).mul (hasDerivAt_of_cd1 (hφt_cd.of_le one_le_two_enat) w)).sub
        ((hasDerivAt_of_cd1 (hηt_cd.of_le one_le_two_enat) w).mul
          (hasDerivAt_of_cd1 hφt'_cd w))).const_mul ε)).congr_deriv (by dsimp only [F_s]; ring)
    exact hd.deriv.symm
  have hFts_int : IntegrableOn (fun p ↦ F_t p + F_s p) Ω volume := hFt_int.add hFs_int
  change 0 ≤ ∫ p in Ω, rhs_α p
  rw [setIntegral_congr_fun hΩ_meas hpointwise,
    integral_add hFts_int hdiss_int, integral_add hFt_int hFs_int,
    hFt_zero, hFs_zero, add_zero, zero_add]
  refine setIntegral_nonneg hΩ_meas fun p _ ↦ ?_
  have := smoothAbsDeriv2_nonneg hα (uε p.1 p.2 - k); have := hφ.nonneg p; positivity

/-- Space-time distributional viscous Kružkov entropy inequality for a bounded classical viscous
solution against any non-negative smooth compactly supported test function on
$(0, \infty) \times \mathbb{R}$. -/
theorem kruzkov_viscous_entropy_ineq
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε M : ℝ} (hε : 0 < ε)
    {u₀ : ℝ → ℝ} {uε : ℝ → ℝ → ℝ}
    (hu : IsViscousConservationSolutionOn f ε u₀ uε)
    (hu_bdd : ∀ t > 0, ∀ x : ℝ, |uε t x| ≤ M)
    (k : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    0 ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (|uε p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        TauCeti.PDE.kruzkovFlux f k (uε p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2 +
        ε * |uε p.1 p.2 - k| * deriv (deriv (fun w ↦ φ (p.1, w))) p.2) := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ; let αn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let φt : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let φx : ℝ × ℝ → ℝ := fun p ↦ deriv (fun w ↦ φ (p.1, w)) p.2
  let φxx : ℝ × ℝ → ℝ := fun p ↦ deriv (deriv (fun w ↦ φ (p.1, w))) p.2
  have hφ_cd := hφ.isSmoothCompactTestOn.contDiff
  have hφ_cs := hφ.isSmoothCompactTestOn.hasCompactSupport
  have hφ_sub := hφ.isSmoothCompactTestOn.tsupport_subset
  have hφt_cont : Continuous φt := ((hφ_cd.continuous_fderiv infty_ne_zero_enat).clm_apply
    (continuous_const (y := ((1 : ℝ), (0 : ℝ))))).congr fun p ↦
      (deriv_fst_eq_fderiv (hφ_cd.of_le one_le_infty_enat) p).symm
  have hφx_eq : ∀ p : ℝ × ℝ, φx p = fderiv ℝ φ p (0, 1) := fun p ↦
    ((hφ_cd.differentiable infty_ne_zero_enat p).hasFDerivAt.comp_hasDerivAt p.2
      (hasDerivAt_prod_snd p)).deriv
  have hφx_cont : Continuous φx := ((hφ_cd.continuous_fderiv infty_ne_zero_enat).clm_apply
    (continuous_const (y := ((0 : ℝ), (1 : ℝ))))).congr fun p ↦ (hφx_eq p).symm
  have hφxx_cont : Continuous φxx := by
    have hφx_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1)) :=
      (hφ_cd.fderiv_right (by simp)).clm_apply contDiff_const
    refine ((hφx_cd.continuous_fderiv infty_ne_zero_enat).clm_apply
      (continuous_const (y := ((0 : ℝ), (1 : ℝ))))).congr fun p ↦ ?_
    dsimp only [φxx]
    rw [show deriv (fun w : ℝ ↦ φ (p.1, w)) = fun w ↦ fderiv ℝ φ (p.1, w) (0, 1) from
      funext fun w ↦ hφx_eq (p.1, w)]
    exact ((hφx_cd.differentiable infty_ne_zero_enat p).hasFDerivAt.comp_hasDerivAt p.2
      (hasDerivAt_prod_snd p)).deriv.symm
  have hφt_zero : ∀ p, p ∉ tsupport φ → φt p = 0 := fun p hp ↦ by
    rw [show φt p = fderiv ℝ φ p (1, 0) from deriv_fst_eq_fderiv (hφ_cd.of_le one_le_infty_enat) p,
      fderiv_eq_zero_of_notMem_tsupport hp]; simp
  have hφx_zero : ∀ p, p ∉ tsupport φ → φx p = 0 := fun p hp ↦ by
    rw [hφx_eq p, fderiv_eq_zero_of_notMem_tsupport hp]; simp
  have hφxx_zero : ∀ p, p ∉ tsupport φ → φxx p = 0 := fun p hp ↦ by
    have hopen : IsOpen {w : ℝ | (p.1, w) ∉ tsupport φ} :=
      (isClosed_tsupport φ).isOpen_compl.preimage (continuous_const.prodMk continuous_id)
    have hev : (fun w ↦ deriv (fun z ↦ φ (p.1, z)) w) =ᶠ[𝓝 p.2] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hp] with w hw; exact hφx_zero (p.1, w) hw
    rw [show φxx p = deriv (fun w ↦ deriv (fun z ↦ φ (p.1, z)) w) p.2 from rfl,
      hev.deriv_eq, deriv_const]
  obtain ⟨Cf, hCf⟩ := (isCompact_Icc (a := min (-M) k) (b := max M k)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  set Lf : ℝ := max 0 Cf; have hLf_nn : 0 ≤ Lf := le_max_left _ _
  have hLf_bd : ∀ r ∈ Set.Icc (min (-M) k) (max M k), |deriv f r| ≤ Lf := fun r hr ↦
    (by simpa [Real.norm_eq_abs] using hCf r hr : |deriv f r| ≤ Cf).trans (le_max_right _ _)
  let bound : ℝ × ℝ → ℝ := fun p ↦ (M + |k|) * |φt p| + (Lf * (M + |k|)) * |φx p| +
    (ε * (M + |k|)) * |φxx p|
  have hbound_int : IntegrableOn bound Ω volume := integrableOn_halfSpace_of_compact hφ_cs hφ_sub
    ((((continuous_const.mul hφt_cont.abs).add (continuous_const.mul hφx_cont.abs)).add
      (continuous_const.mul hφxx_cont.abs)).continuousOn)
    fun p hp ↦ by simp [bound, hφt_zero p hp, hφx_zero p hp, hφxx_zero p hp]
  have hα_pos : ∀ n : ℕ, 0 < αn n := fun _ ↦ by positivity
  have htend : Tendsto (fun n : ℕ ↦ ∫ p in Ω, (smoothAbs (αn n) (uε p.1 p.2 - k) * φt p +
        smoothFlux f k (αn n) (uε p.1 p.2) * φx p + ε * smoothAbs (αn n) (uε p.1 p.2 - k) * φxx p))
      atTop (𝓝 (∫ p in Ω, (|uε p.1 p.2 - k| * φt p +
        TauCeti.PDE.kruzkovFlux f k (uε p.1 p.2) * φx p + ε * |uε p.1 p.2 - k| * φxx p))) := by
    refine tendsto_integral_of_dominated_convergence bound (fun n ↦
      (((((contDiff_smoothAbs (hα_pos n)).continuous.comp_continuousOn
          (hu.contDiffOn.continuousOn.sub continuousOn_const)).mul hφt_cont.continuousOn).add
        (((contDiff_smoothFlux hf k (hα_pos n)).continuous.comp_continuousOn
          hu.contDiffOn.continuousOn).mul hφx_cont.continuousOn)).add
        ((continuousOn_const.mul ((contDiff_smoothAbs (hα_pos n)).continuous.comp_continuousOn
          (hu.contDiffOn.continuousOn.sub continuousOn_const))).mul
          hφxx_cont.continuousOn)).aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ))
      hbound_int (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
      have huk_le : |uε p.1 p.2 - k| ≤ M + |k| := by
        linarith [abs_sub (uε p.1 p.2) k, hu_bdd p.1 hp.1 p.2]
      have hη_le : |smoothAbs (αn n) (uε p.1 p.2 - k)| ≤ M + |k| := by
        rw [abs_of_nonneg (smoothAbs_nonneg (hα_pos n) _)]
        exact (smoothAbs_le_abs (hα_pos n) _).trans huk_le
      have hq_le : |smoothFlux f k (αn n) (uε p.1 p.2)| ≤ Lf * (M + |k|) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Lf)
          (f := fun r ↦ smoothAbsDeriv (αn n) (r - k) * deriv f r)
          (a := k) (b := uε p.1 p.2) fun r hr ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have hr_mem : r ∈ Set.Icc (min (-M) k) (max M k) := by
              have hu_icc := abs_le.mp (hu_bdd p.1 hp.1 p.2)
              rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hr) with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨(min_le_right _ _).trans h1, h2.trans (hu_icc.2.trans (le_max_left _ _))⟩
              · exact ⟨((min_le_left _ _).trans hu_icc.1).trans h1, h2.trans (le_max_right _ _)⟩
            exact (mul_le_mul (abs_smoothAbsDeriv_le_one (hα_pos n) _) (hLf_bd r hr_mem)
              (abs_nonneg _) zero_le_one).trans (by simp)
        rw [Real.norm_eq_abs] at h1; exact h1.trans (mul_le_mul_of_nonneg_left huk_le hLf_nn)
      rw [Real.norm_eq_abs]
      have htri := abs_add_le (smoothAbs (αn n) (uε p.1 p.2 - k) * φt p +
        smoothFlux f k (αn n) (uε p.1 p.2) * φx p) (ε * smoothAbs (αn n) (uε p.1 p.2 - k) * φxx p)
      have htri2 := abs_add_le (smoothAbs (αn n) (uε p.1 p.2 - k) * φt p)
        (smoothFlux f k (αn n) (uε p.1 p.2) * φx p)
      simp only [abs_mul, abs_of_pos hε] at htri htri2; dsimp only [bound]
      linarith [mul_le_mul_of_nonneg_right hη_le (abs_nonneg (φt p)),
        mul_le_mul_of_nonneg_right hq_le (abs_nonneg (φx p)),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hε.le) (abs_nonneg (φxx p))]
    · filter_upwards with p
      have hη_lim : Tendsto (fun n : ℕ ↦ smoothAbs (αn n) (uε p.1 p.2 - k)) atTop
          (𝓝 |uε p.1 p.2 - k|) := by
        have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt ((uε p.1 p.2 - k) ^ 2 + (αn n) ^ 2) - αn n) atTop
            (𝓝 (Real.sqrt ((uε p.1 p.2 - k) ^ 2 + 0 ^ 2) - 0)) :=
          ((tendsto_const_nhds.add (tendsto_one_div_nat_add_one.pow 2)).sqrt).sub
            tendsto_one_div_nat_add_one
        simpa [smoothAbs, Real.sqrt_sq_eq_abs] using h1
      exact ((hη_lim.mul_const _).add ((tendsto_smoothFlux hf k (uε p.1 p.2)).mul_const _)).add
        ((hη_lim.const_mul ε).mul_const _)
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ kruzkov_viscous_smooth_ineq hf hε
    (hα_pos n) hu k hφ ⟨hφt_cont, hφt_zero⟩ ⟨hφx_cont, hφx_zero⟩ ⟨hφxx_cont, hφxx_zero⟩)

end PaperLib.ConservationLaw
