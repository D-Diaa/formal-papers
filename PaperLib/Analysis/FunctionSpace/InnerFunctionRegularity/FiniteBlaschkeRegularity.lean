module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite Blaschke Regularity for Inner Functions Bounded Below Near the Boundary

Proves under standard Lean axioms that any inner function $\Theta$ on the open unit disc
`Metric.ball (0 : ℂ) 1` which is uniformly bounded away from zero on an outer annulus
$R \le \|z\| < 1$ is a finite Blaschke product, extends holomorphically across $\partial\mathbb{D}$,
and consequently belongs to every analytic Besov space $B_\alpha^{p, q}(\mathbb{D})$
($\alpha \ge 0$, $p, q > 0$).

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.exists_finite_blaschke_of_norm_ge_near_boundary`
- `PaperLib.Analysis.InnerFunctionRegularity.memAnalyticBesovSpace_of_norm_ge_near_boundary`

## References

- J. B. Garnett, *Bounded Analytic Functions*, rev. 1st ed., Graduate Texts in Mathematics 236,
  Springer, 2007, Ch. II, §2. DOI: `10.1007/0-387-49763-3`.
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Finite Blaschke Products and Their Connections*,
  Springer, 2018, Ch. 3. DOI: `10.1007/978-3-319-78247-8`.
- D. Girela, C. González, and M. Jevtić, *Inner functions in Lipschitz, Besov, and Sobolev spaces*,
  Abstr. Appl. Anal. 2011, Art. ID 626254. DOI: `10.1155/2011/626254`.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate

private noncomputable abbrev ray (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_ray {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖ray r θ‖ = r := by
  rw [ray, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma ray_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    ray r θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_ray hr0]; exact hr1

private lemma one_sub_star_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - star a * z ≠ 0 := by
  have h := norm_sub_norm_le (1 : ℂ) (star a * z)
  simp only [norm_one, norm_mul, norm_star] at h
  exact norm_pos_iff.mp (by nlinarith [norm_nonneg a, norm_nonneg z])

private lemma norm_diskBlaschkeFactor_eq_one_of_norm_eq_one {a z : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : ‖z‖ = 1) :
    ‖Complex.diskBlaschkeFactor a z‖ = 1 := by
  rw [Complex.norm_diskBlaschkeFactor, Complex.diskPseudoDist_def, Complex.diskMobiusSub_def,
    norm_div]
  have hd : 1 - star a * z ≠ 0 := by
    have h := norm_sub_norm_le (1 : ℂ) (star a * z)
    simp only [norm_one, norm_mul, norm_star, hz, mul_one] at h
    exact norm_pos_iff.mp (by linarith [mem_ball_zero_iff.mp ha])
  have hsq : ‖1 - star a * z‖ ^ 2 = ‖z - a‖ ^ 2 := by
    have h := Complex.norm_one_sub_star_mul_sq_sub_norm_sub_sq a z
    rw [hz, one_pow, sub_self, mul_zero] at h
    linarith
  have heq : ‖z - a‖ = ‖1 - star a * z‖ := by
    nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]
  rw [heq, div_self (norm_ne_zero_iff.mpr hd)]

private lemma norm_diskBlaschkeFactor_sq_le {a z : ℂ} {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) (ha : ‖a‖ ≤ R) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖Complex.diskBlaschkeFactor a z‖ ^ 2 ≤ 1 - (1 - R ^ 2) * (1 - ‖z‖ ^ 2) / 4 := by
  have ha1 : ‖a‖ < 1 := ha.trans_lt hR1
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hd : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero ha1 hz1
  have hd_pos : 0 < ‖1 - star a * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hd_le : ‖1 - star a * z‖ ≤ 2 := by
    calc ‖1 - star a * z‖ ≤ ‖(1 : ℂ)‖ + ‖star a * z‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * ‖z‖ := by simp
      _ ≤ 2 := by nlinarith [norm_nonneg a, norm_nonneg z]
  have hd_sq_le : ‖1 - star a * z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - star a * z)]
  have h1 : 1 - ‖Complex.diskBlaschkeFactor a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
    rw [Complex.norm_diskBlaschkeFactor, Complex.diskPseudoDist_def, Complex.diskMobiusSub_def,
      norm_div, div_pow, one_sub_div hd_pos.ne',
      Complex.norm_one_sub_star_mul_sq_sub_norm_sub_sq]
  have hnum_ge : (1 - R ^ 2) * (1 - ‖z‖ ^ 2) ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  have hdiv_ge : (1 - R ^ 2) * (1 - ‖z‖ ^ 2) / 4 ≤
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
    calc (1 - R ^ 2) * (1 - ‖z‖ ^ 2) / 4
        ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / 4 :=
          div_le_div_of_nonneg_right hnum_ge (by norm_num)
      _ ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖ ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (by nlinarith [norm_nonneg a])
            (by nlinarith [norm_nonneg z])) hd_pos hd_sq_le
  linarith

private lemma differentiableOn_diskBlaschkeFactor {a : ℂ} {Rext : ℝ}
    (ha : ‖a‖ * Rext < 1) :
    DifferentiableOn ℂ (Complex.diskBlaschkeFactor a) (Metric.ball 0 Rext) := by
  rw [show Complex.diskBlaschkeFactor a = fun z ↦
      if a = 0 then z else ((‖a‖ : ℂ) / a) * ((a - z) / (1 - star a * z)) from
    funext (Complex.diskBlaschkeFactor_def a)]
  by_cases ha0 : a = 0
  · subst ha0; simp only [↓reduceIte]; exact differentiableOn_id
  · simp only [ha0, ↓reduceIte]
    intro z hz
    have hden : 1 - star a * z ≠ 0 := by
      have h := norm_sub_norm_le (1 : ℂ) (star a * z)
      simp only [norm_one, norm_mul, norm_star] at h
      have hzR : ‖z‖ < Rext := mem_ball_zero_iff.mp hz
      have hmul : ‖a‖ * ‖z‖ ≤ ‖a‖ * Rext :=
        mul_le_mul_of_nonneg_left hzR.le (norm_nonneg a)
      exact norm_pos_iff.mp (by linarith)
    exact ((differentiableAt_const _).mul
      (((differentiableAt_const a).sub differentiableAt_id).div
        ((differentiableAt_const 1).sub ((differentiableAt_const (star a)).mul differentiableAt_id))
        hden)).differentiableWithinAt

private lemma continuousAt_diskBlaschkeFactor_of_norm_lt_one {a z : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : ‖z‖ ≤ 1) :
    ContinuousAt (Complex.diskBlaschkeFactor a) z := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hR : ∃ Rext : ℝ, 1 < Rext ∧ ‖a‖ * Rext < 1 := by
    by_cases ha0 : ‖a‖ = 0
    · exact ⟨2, by norm_num, by rw [ha0, zero_mul]; norm_num⟩
    · have hap : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
      refine ⟨(1 + ‖a‖⁻¹) / 2, ?_, ?_⟩
      · have h1 : 1 < ‖a‖⁻¹ := (one_lt_inv₀ hap).mpr ha1
        linarith
      · have h1 : ‖a‖ * ((1 + ‖a‖⁻¹) / 2) = (‖a‖ + 1) / 2 := by field_simp [hap.ne']
        linarith
  obtain ⟨Rext, hR1, hRa⟩ := hR
  exact ((differentiableOn_diskBlaschkeFactor hRa).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))).continuousAt

/-- Dividing an inner function `f` with a zero at `a ∈ 𝔻` by `diskBlaschkeFactor a` produces
another inner function `g` with `f z = diskBlaschkeFactor a z * g z` on `𝔻`. -/
private lemma exists_div_diskBlaschkeFactor {f : ℂ → ℂ} {a : ℂ}
    (hf : Complex.IsDiskInnerFunction f) (ha : a ∈ Metric.ball (0 : ℂ) 1) (hfa : f a = 0) :
    ∃ g : ℂ → ℂ, Complex.IsDiskInnerFunction g ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.diskBlaschkeFactor a z * g z) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let u : ℂ := if a = 0 then 1 else a / (‖a‖ : ℂ)
  let g : ℂ → ℂ := fun z ↦
    if a = 0 then dslope f 0 z else (-u) * (1 - star a * z) * dslope f a z
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    have hdsl : DifferentiableOn ℂ (dslope f a) (Metric.ball 0 1) :=
      (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds ha)).mpr hf.differentiableOn
    dsimp [g]; split_ifs with ha0
    · subst ha0; exact hdsl
    · exact DifferentiableOn.mul
        ((differentiableOn_const (-u)).mul
          ((differentiableOn_const 1).sub
            ((differentiableOn_const (star a)).mul differentiableOn_id)))
        hdsl
  have hfac : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.diskBlaschkeFactor a z * g z := by
    intro z hz
    have hslope := sub_smul_dslope f a z
    rw [hfa, sub_zero, smul_eq_mul] at hslope
    dsimp [g]
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte, Complex.diskBlaschkeFactor_zero_left]
      simpa using hslope.symm
    · simp only [ha0, ↓reduceIte, Complex.diskBlaschkeFactor_def]
      have hden : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero ha1 (mem_ball_zero_iff.mp hz)
      have ha_norm : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
      have hu_mul : ((‖a‖ : ℂ) / a) * u = 1 := by
        dsimp [u]; rw [ite_eq_right ha0]; field_simp [ha0, ha_norm]
      have h1 : ((‖a‖ : ℂ) / a) * ((a - z) / (1 - star a * z)) * (-u * (1 - star a * z)) =
          z - a := by
        calc ((‖a‖ : ℂ) / a) * ((a - z) / (1 - star a * z)) * (-u * (1 - star a * z))
            = -(((‖a‖ : ℂ) / a) * u) * (((a - z) / (1 - star a * z)) * (1 - star a * z)) := by
              ring
          _ = -(1 : ℂ) * (a - z) := by rw [hu_mul, div_mul_cancel₀ _ hden]
          _ = z - a := by ring
      calc f z = (z - a) * dslope f a z := hslope.symm
        _ = ((‖a‖ : ℂ) / a) * ((a - z) / (1 - star a * z)) *
              (-u * (1 - star a * z) * dslope f a z) := by
            linear_combination dslope f a z * h1.symm
  have hg_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hle_ev : ∀ᶠ r : ℝ in nhdsWithin 1 (Set.Iio 1),
        ‖g z‖ ≤ (1 - ‖a‖ * r) / (r - ‖a‖) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt hz1 ha1))] with r hr1 hr_gt
      have hr1' : r < 1 := hr1
      have hzr : ‖z‖ < r := (le_max_left _ _).trans_lt (mem_Ioi.mp hr_gt)
      have har : ‖a‖ < r := (le_max_right _ _).trans_lt (mem_Ioi.mp hr_gt)
      have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
      have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) r),
          ‖g w‖ ≤ (1 - ‖a‖ * r) / (r - ‖a‖) := by
        intro w hw
        rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hw
        have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw]; exact hr1'
        have hba_ge : (r - ‖a‖) / (1 - ‖a‖ * r) ≤ ‖Complex.diskBlaschkeFactor a w‖ := by
          rw [Complex.norm_diskBlaschkeFactor, Complex.diskPseudoDist_def,
            Complex.diskMobiusSub_def, norm_div]
          have hnum : r - ‖a‖ ≤ ‖w - a‖ := by
            have := norm_sub_norm_le w a; linarith
          have hden_pos : 0 < ‖1 - star a * w‖ :=
            norm_pos_iff.mpr (one_sub_star_mul_ne_zero ha1 (by rw [hw]; exact hr1'))
          have hq : 0 < 1 - ‖a‖ * r := by nlinarith [norm_nonneg a]
          have hba_sq : ((r - ‖a‖) / (1 - ‖a‖ * r)) ^ 2 ≤ (‖w - a‖ / ‖1 - star a * w‖) ^ 2 := by
            rw [div_pow, div_pow, div_le_div_iff₀ (sq_pos_of_pos hq) (sq_pos_of_pos hden_pos)]
            have hid := Complex.norm_one_sub_star_mul_sq_sub_norm_sub_sq a w
            rw [hw] at hid
            have hstep : ‖1 - star a * w‖ ^ 2 =
                ‖w - a‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - r ^ 2) := by linarith
            rw [hstep]
            have hdiff : (1 - ‖a‖ * r) ^ 2 - (r - ‖a‖) ^ 2 = (1 - ‖a‖ ^ 2) * (1 - r ^ 2) := by
              ring
            have hsq : (r - ‖a‖) ^ 2 ≤ ‖w - a‖ ^ 2 := by nlinarith
            have hprod : (r - ‖a‖) ^ 2 * ((1 - ‖a‖ ^ 2) * (1 - r ^ 2)) ≤
                ‖w - a‖ ^ 2 * ((1 - ‖a‖ ^ 2) * (1 - r ^ 2)) :=
              mul_le_mul_of_nonneg_right hsq
                (mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith))
            nlinarith
          have hpos_lhs : 0 ≤ (r - ‖a‖) / (1 - ‖a‖ * r) :=
            div_nonneg (by linarith) hq.le
          have hpos_rhs : 0 ≤ ‖w - a‖ / ‖1 - star a * w‖ :=
            div_nonneg (norm_nonneg _) hden_pos.le
          nlinarith
        have hba_pos : 0 < (r - ‖a‖) / (1 - ‖a‖ * r) :=
          div_pos (by linarith) (by nlinarith [norm_nonneg a])
        have hfw := hf.norm_le_one hw_ball
        rw [hfac w hw_ball, norm_mul] at hfw
        have hmul : (r - ‖a‖) / (1 - ‖a‖ * r) * ‖g w‖ ≤ 1 :=
          (mul_le_mul_of_nonneg_right hba_ge (norm_nonneg _)).trans hfw
        have hdiv := (le_div_iff₀' hba_pos).mpr hmul
        rwa [one_div_div] at hdiv
      have hdiff_cl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r) :=
        ⟨hg_diff.mono (Metric.ball_subset_ball hr1'.le), by
          rw [closure_ball (0 : ℂ) hr0.ne']
          exact (hg_diff.mono (Metric.closedBall_subset_ball hr1')).continuousOn⟩
      exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff_cl hfront
        (subset_closure (by rw [mem_ball_zero_iff]; exact hzr))
    have htend : Tendsto (fun r : ℝ ↦ (1 - ‖a‖ * r) / (r - ‖a‖))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ (1 - ‖a‖ * r) / (r - ‖a‖)) 1 :=
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
          (continuousAt_id.sub continuousAt_const) (by linarith))
      simpa [div_self (sub_ne_zero.mpr ha1.ne')] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend hle_ev
  refine ⟨g, ⟨hg_diff, hg_norm, ?_⟩, hfac⟩
  exact hf.ae_tendsto_norm_one.mono fun θ hθ ↦ by
    have hba_tend : Tendsto
        (fun r : ℝ ↦ ‖Complex.diskBlaschkeFactor a (ray r θ)‖)
        (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      have hcont := (continuousAt_diskBlaschkeFactor_of_norm_lt_one ha (by
        rw [Complex.norm_exp_ofReal_mul_I θ])).norm
      have hray_t : Tendsto (fun r : ℝ ↦ ray r θ) (nhdsWithin 1 (Set.Iio 1))
          (nhds (Complex.exp ((θ : ℂ) * Complex.I))) := by
        simpa [ray] using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul
          tendsto_const_nhds
      simpa [Function.comp_def, norm_diskBlaschkeFactor_eq_one_of_norm_eq_one ha
        (Complex.norm_exp_ofReal_mul_I θ)] using hcont.tendsto.comp hray_t
    have hdiv := hθ.div hba_tend one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show max (0 : ℝ) ‖a‖ < 1 from
        max_lt zero_lt_one ha1))] with r hr1 hr0
    have hr_pos : 0 ≤ r := (le_max_left 0 ‖a‖).trans (mem_Ioi.mp hr0).le
    have hr_gt_a : ‖a‖ < r := (le_max_right 0 ‖a‖).trans_lt (mem_Ioi.mp hr0)
    have hmem : ray r θ ∈ Metric.ball (0 : ℂ) 1 := ray_mem_ball hr_pos hr1 θ
    have hba_ne : ‖Complex.diskBlaschkeFactor a (ray r θ)‖ ≠ 0 := by
      rw [Complex.norm_diskBlaschkeFactor]
      refine (Complex.diskPseudoDist_pos_of_ne hmem ha ?_).ne'
      intro heq; rw [← heq, norm_ray hr_pos] at hr_gt_a; exact lt_irrefl _ hr_gt_a
    dsimp only [Pi.div_apply]
    change ‖f (ray r θ)‖ / ‖Complex.diskBlaschkeFactor a (ray r θ)‖ = ‖g (ray r θ)‖
    rw [hfac _ hmem, norm_mul, mul_div_cancel_left₀ _ hba_ne]

/-- A zero-free inner function uniformly bounded away from zero on `𝔻` is a unimodular constant. -/
private lemma eq_const_of_isDiskInnerFunction_of_norm_ge {S : ℂ → ℂ}
    (hS : Complex.IsDiskInnerFunction S) {δ : ℝ} (hδ : 0 < δ)
    (hge : ∀ z ∈ Metric.ball (0 : ℂ) 1, δ ≤ ‖S z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, S z = c := by
  let g : ℂ → ℂ := fun z ↦ (S z)⁻¹
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := fun z hz ↦
    (hS.differentiableOn z hz).inv (norm_pos_iff.mp (hδ.trans_le (hge z hz)))
  have hg_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ δ⁻¹ := fun z hz ↦ by
    rw [norm_inv]; exact inv_anti₀ hδ (hge z hz)
  have hg_mv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ‖g 0‖ ≤ (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g (ray r θ)‖ := by
    intro r hr
    have hdiff_cl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) |r|) := by
      rw [abs_of_pos hr.1]
      exact ⟨hg_diff.mono (Metric.ball_subset_ball hr.2.le), by
        rw [closure_ball (0 : ℂ) hr.1.ne']
        exact (hg_diff.mono (Metric.closedBall_subset_ball hr.2)).continuousOn⟩
    have havg : Real.circleAverage g 0 r = g 0 := hdiff_cl.circleAverage
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le] at havg
    calc ‖g 0‖ = ‖(2 * Real.pi)⁻¹ • ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 r θ)‖ := by
          rw [← havg]
      _ = (2 * Real.pi)⁻¹ * ‖∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 r θ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g (circleMap 0 r θ)‖ := by
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g (ray r θ)‖ := by
          congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
          simp [circleMap, ray]
  have hseq : ∀ n : ℕ, (1 - (2 : ℝ)⁻¹ ^ (n + 1)) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have h1 : 0 < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
    have h2 : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos n)
    exact ⟨by linarith, by linarith⟩
  have hrad_tend : Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ)⁻¹ ^ (n + 1)) atTop
      (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (hseq n).2)
    have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub h0
  have htend_int : Tendsto
      (fun n : ℕ ↦ ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖g (ray (1 - (2 : ℝ)⁻¹ ^ (n + 1)) θ)‖)
      atTop (nhds (∫ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), (1 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ δ⁻¹) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      have hcont : Continuous (fun θ : ℝ ↦ ‖g (ray (1 - (2 : ℝ)⁻¹ ^ (n + 1)) θ)‖) :=
        continuous_norm.comp <| hg_diff.continuousOn.comp_continuous (by fun_prop) fun θ ↦
          ray_mem_ball (hseq n).1.le (hseq n).2 θ
      exact hcont.aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hg_bound _ (ray_mem_ball (hseq n).1.le (hseq n).2 θ)
    · exact hS.ae_tendsto_norm_one.mono fun θ hθ ↦ by
        have hcomp := (hθ.comp hrad_tend).inv₀ one_ne_zero
        rw [inv_one] at hcomp
        simpa [g, ray, norm_inv, inv_pow] using hcomp
  have hg0_le : ‖g 0‖ ≤ 1 := by
    have hlim : Tendsto (fun n : ℕ ↦ (2 * Real.pi)⁻¹ *
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g (ray (1 - (2 : ℝ)⁻¹ ^ (n + 1)) θ)‖)
        atTop (nhds 1) := by
      have h1 := htend_int.const_mul (2 * Real.pi)⁻¹
      have hval : (2 * Real.pi)⁻¹ * ∫ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), (1 : ℝ) = 1 := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul, mul_one,
          inv_mul_cancel₀ Real.two_pi_pos.ne']
      rwa [hval] at h1
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hg_mv _ (hseq n))
  have hS0_ge : 1 ≤ ‖S 0‖ := by
    have hpos : 0 < ‖S 0‖ := hδ.trans_le (hge 0 (by simp))
    rw [norm_inv] at hg0_le
    exact (inv_le_one_iff₀.mp hg0_le).resolve_left hpos.not_ge
  have hS0_eq : ‖S 0‖ = 1 := le_antisymm (hS.norm_le_one (by simp)) hS0_ge
  have hmax : IsMaxOn (norm ∘ S) (Metric.ball (0 : ℂ) 1) 0 := fun z hz ↦ by
    simpa [hS0_eq] using hS.norm_le_one hz
  have hconst : EqOn S (fun _ ↦ S 0) (Metric.ball (0 : ℂ) 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      Metric.isOpen_ball hS.differentiableOn (by simp) hmax
  exact ⟨S 0, hS0_eq, fun z hz ↦ hconst hz⟩

/-- Any inner function bounded away from zero on an outer annulus `R ≤ ‖z‖ < 1` is a finite
Blaschke product on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_finite_blaschke_of_norm_ge_near_boundary {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ) {R δ : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hδ : 0 < δ)
    (hge : ∀ z ∈ Metric.ball (0 : ℂ) 1, R ≤ ‖z‖ → δ ≤ ‖Θ z‖) :
    ∃ (c : ℂ) (as : List ℂ), ‖c‖ = 1 ∧ (∀ a ∈ as, ‖a‖ ≤ R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Θ z = c * (as.map fun a ↦ Complex.diskBlaschkeFactor a z).prod := by
  let r₀ : ℝ := (R + 1) / 2
  have hr₀_ge : R ≤ r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  let z₀ : ℂ := (r₀ : ℂ)
  have hz₀_norm : ‖z₀‖ = r₀ := by
    dsimp [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz₀_norm]; exact hr₀_lt
  let qsq : ℝ := 1 - (1 - R ^ 2) * (1 - r₀ ^ 2) / 4
  have hqsq_lt : qsq < 1 := by
    dsimp [qsq]
    have h1 : 0 < (1 - R ^ 2) * (1 - r₀ ^ 2) / 4 := by
      have : 0 < 1 - R ^ 2 := by nlinarith
      have : 0 < 1 - r₀ ^ 2 := by nlinarith
      positivity
    linarith
  have hqsq_pos : 0 < qsq := by
    dsimp [qsq]
    have hR2 : 0 ≤ 1 - R ^ 2 := by nlinarith
    have hR2_le : 1 - R ^ 2 ≤ 1 := by nlinarith [sq_nonneg R]
    have hr2 : 0 ≤ 1 - r₀ ^ 2 := by nlinarith
    have hr2_le : 1 - r₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg r₀]
    have h1 : (1 - R ^ 2) * (1 - r₀ ^ 2) ≤ 1 := by nlinarith
    linarith
  let q : ℝ := Real.sqrt qsq
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hqsq_pos
  have hq_lt : q < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hqsq_pos.le hqsq_lt
  have hba_le_q : ∀ a : ℂ, ‖a‖ ≤ R → ‖Complex.diskBlaschkeFactor a z₀‖ ≤ q := fun a ha ↦ by
    have hsq := norm_diskBlaschkeFactor_sq_le hR0 hR1 ha hz₀_ball
    rw [hz₀_norm] at hsq
    exact (Real.le_sqrt_of_sq_le hsq)
  have hstep : ∀ (N : ℕ) (f : ℂ → ℂ), Complex.IsDiskInnerFunction f →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, R ≤ ‖z‖ → δ ≤ ‖f z‖) →
      q ^ N < ‖f z₀‖ →
      ∃ (c : ℂ) (as : List ℂ), ‖c‖ = 1 ∧ (∀ a ∈ as, ‖a‖ ≤ R) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          f z = c * (as.map fun a ↦ Complex.diskBlaschkeFactor a z).prod := by
    intro N
    induction N with
    | zero =>
      intro f hf _ hgt
      rw [pow_zero] at hgt
      exact absurd hgt (not_lt.mpr (hf.norm_le_one hz₀_ball))
    | succ N ih =>
      intro f hf hf_ge hf_z₀
      by_cases hzero : ∃ a ∈ Metric.ball (0 : ℂ) 1, f a = 0
      · obtain ⟨a, ha_ball, hfa⟩ := hzero
        have ha_le : ‖a‖ ≤ R := by
          by_contra hgt; push Not at hgt
          have h1 := hf_ge a ha_ball hgt.le
          rw [hfa, norm_zero] at h1; linarith
        obtain ⟨g, hg, hfac⟩ := exists_div_diskBlaschkeFactor hf ha_ball hfa
        have hg_ge : ∀ z ∈ Metric.ball (0 : ℂ) 1, R ≤ ‖z‖ → δ ≤ ‖g z‖ := fun z hz hzR ↦ by
          have h1 := hf_ge z hz hzR
          rw [hfac z hz, norm_mul] at h1
          have hba1 : ‖Complex.diskBlaschkeFactor a z‖ ≤ 1 := by
            rw [Complex.norm_diskBlaschkeFactor]
            exact (Complex.diskPseudoDist_lt_one hz ha_ball).le
          exact h1.trans ((mul_le_mul_of_nonneg_right hba1 (norm_nonneg _)).trans_eq (one_mul _))
        have hg_z₀ : q ^ N < ‖g z₀‖ := by
          have h1 := hfac z₀ hz₀_ball
          have hmul : ‖f z₀‖ ≤ q * ‖g z₀‖ := by
            rw [h1, norm_mul]
            exact mul_le_mul_of_nonneg_right (hba_le_q a ha_le) (norm_nonneg _)
          have h2 : q * q ^ N < q * ‖g z₀‖ := by
            calc q * q ^ N = q ^ (N + 1) := (pow_succ' q N).symm
              _ < ‖f z₀‖ := hf_z₀
              _ ≤ q * ‖g z₀‖ := hmul
          exact lt_of_mul_lt_mul_left h2 hq_pos.le
        obtain ⟨c, as, hc, has, heq⟩ := ih g hg hg_ge hg_z₀
        refine ⟨c, a :: as, hc, ?_, fun z hz ↦ ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ha_le
          · exact has x hx'
        · rw [hfac z hz, heq z hz, List.map_cons, List.prod_cons]; ring
      · push Not at hzero
        have hcomp_pos : ∃ δ₁ > (0 : ℝ), ∀ z ∈ Metric.closedBall (0 : ℂ) R, δ₁ ≤ ‖f z‖ := by
          have hcont : ContinuousOn (fun z : ℂ ↦ ‖f z‖) (Metric.closedBall (0 : ℂ) R) :=
            continuous_norm.comp_continuousOn
              (hf.differentiableOn.continuousOn.mono (Metric.closedBall_subset_ball hR1))
          obtain ⟨w, hw, hmin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
            (Metric.nonempty_closedBall.mpr hR0) hcont
          have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hR1 hw
          exact ⟨‖f w‖, norm_pos_iff.mpr (hzero w hw_ball), fun z hz ↦ hmin hz⟩
        obtain ⟨δ₁, hδ₁, hge₁⟩ := hcomp_pos
        have hge_all : ∀ z ∈ Metric.ball (0 : ℂ) 1, min δ δ₁ ≤ ‖f z‖ := fun z hz ↦ by
          by_cases hR : R ≤ ‖z‖
          · exact (min_le_left _ _).trans (hf_ge z hz hR)
          · push Not at hR
            exact (min_le_right _ _).trans (hge₁ z (by rw [mem_closedBall_zero_iff]; exact hR.le))
        obtain ⟨c, hc, hconst⟩ :=
          eq_const_of_isDiskInnerFunction_of_norm_ge hf (lt_min hδ hδ₁) hge_all
        exact ⟨c, [], hc, fun _ h ↦ by simp at h, fun z hz ↦ by simp [hconst z hz]⟩
  have hN : ∃ N : ℕ, q ^ N < ‖Θ z₀‖ := by
    have hpos : 0 < ‖Θ z₀‖ := hδ.trans_le (hge z₀ hz₀_ball (by rw [hz₀_norm]; exact hr₀_ge))
    exact exists_pow_lt_of_lt_one hpos hq_lt
  obtain ⟨N, hN⟩ := hN
  exact hstep N Θ hΘ hge hN

/-- Any inner function bounded away from zero on an outer annulus `R ≤ ‖z‖ < 1` belongs to every
analytic Besov space $B_\alpha^{p, q}(\mathbb{D})$ ($\alpha \ge 0$, $p, q > 0$). -/
theorem memAnalyticBesovSpace_of_norm_ge_near_boundary {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ) {R δ : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hδ : 0 < δ)
    (hge : ∀ z ∈ Metric.ball (0 : ℂ) 1, R ≤ ‖z‖ → δ ≤ ‖Θ z‖)
    {α p q : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (hq : 0 < q) :
    Complex.MemAnalyticBesovSpace Θ α p q := by
  obtain ⟨c, as, hc, has, hfac⟩ :=
    exists_finite_blaschke_of_norm_ge_near_boundary hΘ hR0 hR1 hδ hge
  let F : ℂ → ℂ := fun z ↦ c * (as.map fun a ↦ Complex.diskBlaschkeFactor a z).prod
  have hRext : ∃ Rext : ℝ, 1 < Rext ∧ R * Rext < 1 := by
    by_cases hR_eq : R = 0
    · exact ⟨2, by norm_num, by rw [hR_eq, zero_mul]; norm_num⟩
    · have hRp : 0 < R := lt_of_le_of_ne hR0 (Ne.symm hR_eq)
      refine ⟨(1 + R⁻¹) / 2, ?_, ?_⟩
      · have : 1 < R⁻¹ := (one_lt_inv₀ hRp).mpr hR1; linarith
      · have : R * ((1 + R⁻¹) / 2) = (R + 1) / 2 := by field_simp [hRp.ne']
        linarith
  obtain ⟨Rext, hRext1, hRRext⟩ := hRext
  have hprod_diff : ∀ l : List ℂ, (∀ a ∈ l, ‖a‖ ≤ R) →
      DifferentiableOn ℂ (fun z ↦ (l.map fun a ↦ Complex.diskBlaschkeFactor a z).prod)
        (Metric.ball (0 : ℂ) Rext) := by
    intro l
    induction l with
    | nil => intro _; simp [differentiableOn_const]
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.prod_cons]
      have ha_mul : ‖a‖ * Rext < 1 :=
        (mul_le_mul_of_nonneg_right (hl a (List.mem_cons_self ..))
          (by linarith)).trans_lt hRRext
      exact (differentiableOn_diskBlaschkeFactor ha_mul).mul
        (ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb))
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) Rext) :=
    (differentiableOn_const c).mul (hprod_diff as has)
  let ρ : ℝ := (1 + Rext) / 2
  have hρ1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < Rext := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := by linarith
  have hF_bdd : ∃ M ≥ (0 : ℝ), ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖F z‖ ≤ M := by
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖F z‖) (Metric.sphere (0 : ℂ) ρ) :=
      continuous_norm.comp_continuousOn
        (hF_diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans
          (Metric.closedBall_subset_ball hρ_lt)))
    obtain ⟨w, _, hmax⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr hρ_pos.le) hcont
    exact ⟨‖F w‖, norm_nonneg _, fun z hz ↦ hmax hz⟩
  obtain ⟨M, hM0, hM⟩ := hF_bdd
  have hcoeff_eq : ∀ n : ℕ, Complex.diskTaylorCoeff Θ n = Complex.diskTaylorCoeff F n := fun n ↦ by
    rw [Complex.diskTaylorCoeff_def, Complex.diskTaylorCoeff_def]
    congr 1
    exact Filter.EventuallyEq.iteratedDeriv_eq n
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (by simp : (0 : ℂ) ∈ Metric.ball 0 1))
        hfac)
  have hcoeff_le : ∀ n : ℕ, ‖Complex.diskTaylorCoeff Θ n‖ ≤ M * ρ⁻¹ ^ n := fun n ↦ by
    rw [hcoeff_eq n, Complex.diskTaylorCoeff_def, norm_div, Complex.norm_natCast]
    have hdiff_cl : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) ρ) :=
      ⟨hF_diff.mono (Metric.ball_subset_ball hρ_lt.le), by
        rw [closure_ball (0 : ℂ) hρ_pos.ne']
        exact (hF_diff.mono (Metric.closedBall_subset_ball hρ_lt)).continuousOn⟩
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ_pos hdiff_cl hM
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_le_iff₀ hfac_pos]
    calc ‖iteratedDeriv n F 0‖
        ≤ (Nat.factorial n : ℝ) * M / ρ ^ n := hcauchy
      _ = M * ρ⁻¹ ^ n * (Nat.factorial n : ℝ) := by rw [inv_pow]; ring
  let m : ℕ := Nat.ceil (1 + α)
  have hm_ge : 1 + α ≤ (m : ℝ) := Nat.le_ceil _
  have hsumm : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (1 + α)) * (M * ρ⁻¹ ^ n)) := by
    have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ m * ρ⁻¹ ^ n) := by
      have hρinv : ‖ρ⁻¹‖ < 1 := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
        exact inv_lt_one_of_one_lt₀ hρ1
      have hpow := summable_pow_mul_geometric_of_norm_lt_one m hρinv
      have hgeom := summable_geometric_of_lt_one (inv_nonneg.mpr hρ_pos.le)
        (inv_lt_one_of_one_lt₀ hρ1)
      refine ((hpow.mul_left ((2 : ℝ) ^ m)).add (hgeom.mul_left ((2 : ℝ) ^ m))).of_nonneg_of_le
        (fun _ ↦ by positivity) fun n ↦ ?_
      have h1 : ((n : ℝ) + 1) ^ m ≤ (2 : ℝ) ^ m * (n : ℝ) ^ m + (2 : ℝ) ^ m := by
        by_cases hn0 : n = 0
        · subst hn0; simp only [Nat.cast_zero, zero_add, one_pow]
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have hnonneg : 0 ≤ (2 : ℝ) ^ m * (0 : ℝ) ^ m := by positivity
          linarith
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
          have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
          have h2 : ((n : ℝ) + 1) ^ m ≤ (2 : ℝ) ^ m * (n : ℝ) ^ m := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle m
          linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr hρ_pos.le) n)
      linarith
    refine (hbase.mul_left M).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrpow : ((n : ℝ) + 1) ^ (1 + α) ≤ ((n : ℝ) + 1) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hge1 hm_ge
    have hmul := mul_le_mul_of_nonneg_right hrpow (mul_nonneg hM0 (pow_nonneg
      (inv_nonneg.mpr hρ_pos.le) n))
    linarith
  let B : ℝ := ∑' n : ℕ, ((n + 1 : ℝ) ^ (1 + α)) * (M * ρ⁻¹ ^ n)
  have hB0 : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  have hfd_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Complex.diskFractionalDeriv (1 + α) Θ z‖ ≤ B := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    rw [Complex.diskFractionalDeriv_def]
    have hterm : ∀ n : ℕ,
        ‖((((n + 1 : ℝ) ^ (1 + α) : ℝ) : ℂ) * Complex.diskTaylorCoeff Θ n * z ^ n)‖ ≤
          ((n + 1 : ℝ) ^ (1 + α)) * (M * ρ⁻¹ ^ n) := fun n ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
      have h1 : ‖Complex.diskTaylorCoeff Θ n‖ * ‖z‖ ^ n ≤ M * ρ⁻¹ ^ n :=
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz1) (norm_nonneg _)).trans
          ((mul_one _).le.trans (hcoeff_le n))
      calc ((n : ℝ) + 1) ^ (1 + α) * ‖Complex.diskTaylorCoeff Θ n‖ * ‖z‖ ^ n
          = ((n : ℝ) + 1) ^ (1 + α) * (‖Complex.diskTaylorCoeff Θ n‖ * ‖z‖ ^ n) := by ring
        _ ≤ ((n : ℝ) + 1) ^ (1 + α) * (M * ρ⁻¹ ^ n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    exact (norm_tsum_le_tsum_norm (hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
      ((hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hsumm)
  rw [Complex.memAnalyticBesovSpace_iff]
  refine ⟨hΘ.differentiableOn, hα, hp, hq, ?_⟩
  rw [Complex.analyticBesovNormRpow_def]
  have hqp : 0 < q / p := div_pos hq hp
  have hle : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      (Complex.diskCircleMeanRpow p r (Complex.diskFractionalDeriv (1 + α) Θ)) ^ (q / p) *
        ENNReal.ofReal ((1 - r) ^ (q - 1)) ≤
      ENNReal.ofReal (B ^ q) *
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ (q - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
    refine mul_le_mul_left ?_ _
    have hcm := Complex.diskCircleMeanRpow_le_of_norm_le_const hp.le hB0 fun θ _ ↦
      hfd_le _ (ray_mem_ball hr.1.le hr.2 θ)
    refine (ENNReal.rpow_le_rpow hcm hqp.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hB0 p) hqp.le, ← Real.rpow_mul hB0,
      mul_div_cancel₀ _ hp.ne']
  have hint_lt : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ (q - 1)) < ⊤ := by
    have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hint_sub : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (q - 1)) volume 0 1 := by
      simpa using (hint_u.comp_sub_left 1).symm
    have hint_on : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (q - 1)) (Set.Ioo 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint_sub
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)]
    exact ENNReal.ofReal_lt_top
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_lt)

end PaperLib.Analysis.InnerFunctionRegularity
