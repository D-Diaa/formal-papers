/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.OleinikRegularity
public import PaperLib.Analysis.NonlinearKineticDecoupling.CounterPropRiemann

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Weighted $L^1$ Viscous Stability, Uniqueness, Rescaling, and Initial-Trace Bounds

Weighted $L^1$ stability and uniqueness for uniformly bounded classical solutions of
$\partial_t u + \partial_x f(u) = \varepsilon \partial_{xx} u$ on $(0, \infty) \times \mathbb{R}$,
parabolic viscosity rescaling, and spatial-weight initial-trace bounds (under standard Lean
axioms).

## Main declarations

* `PaperLib.ConservationLaw.viscousWeight`: spatial weight $w(x) = e^{-\sqrt{1 + x^2}}$ with
  positivity,
  boundedness, smoothness, integrability, and derivative bounds $|w'| \le w$, $|w''| \le 2 w$.
* `PaperLib.ConservationLaw.integral_abs_sub_viscousWeight_le`,
  `PaperLib.ConservationLaw.viscousConservationSolutionOn_unique_of_bdd`: weighted $L^1$ Grönwall
  stability
  and uniqueness for uniformly bounded classical viscous solutions.
* `PaperLib.ConservationLaw.isViscousConservationSolutionOn_rescale_of_one`,
  `PaperLib.ConservationLaw.hasLowerOleinikBound_rescale`: parabolic viscosity rescaling from
  $\varepsilon=1$
  and preservation of lower Oleĭnik bounds.
* `PaperLib.ConservationLaw.integral_abs_sub_const_viscous_le`: spatial-weight initial-trace
  inequality
  against constant states.
-/

public section
noncomputable section
open ConservationLaw

namespace PaperLib.ConservationLaw

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

/-! ### Section 1: Exponential Spatial Weight -/

section ViscousWeight

/-- Exponential spatial weight $w(x) = \exp(-\sqrt{1 + x^2})$ for weighted $L^1$ estimates. -/
def viscousWeight (x : ℝ) : ℝ := Real.exp (-Real.sqrt (1 + x ^ 2))

/-- Definitional equation for `viscousWeight`. -/
theorem viscousWeight_def :
    viscousWeight = fun x ↦ Real.exp (-Real.sqrt (1 + x ^ 2)) := by rfl

/-- Pointwise evaluation of `viscousWeight`. -/
@[simp, grind =]
theorem viscousWeight_apply (x : ℝ) :
    viscousWeight x = Real.exp (-Real.sqrt (1 + x ^ 2)) := by rfl

/-- The weight `viscousWeight x` is strictly positive for all $x \in \mathbb{R}$. -/
theorem viscousWeight_pos (x : ℝ) : 0 < viscousWeight x := Real.exp_pos _

/-- The weight `viscousWeight x` is bounded above by $1$. -/
theorem viscousWeight_le_one (x : ℝ) : viscousWeight x ≤ 1 := by
  rw [viscousWeight_apply, Real.exp_le_one_iff]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)

private lemma one_le_sqrt_one_add_sq (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))

private lemma sqrt_one_add_sq_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  lt_of_lt_of_le zero_lt_one (one_le_sqrt_one_add_sq x)

private lemma abs_le_sqrt_one_add_sq (x : ℝ) : |x| ≤ Real.sqrt (1 + x ^ 2) :=
  (Real.sqrt_sq_eq_abs x).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))

private lemma hasDerivAt_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2)) (x / Real.sqrt (1 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  exact (h1.sqrt (by positivity)).congr_deriv (by field_simp)

private lemma hasDerivAt_viscousWeight (x : ℝ) :
    HasDerivAt viscousWeight (-(x / Real.sqrt (1 + x ^ 2)) * viscousWeight x) x := by
  rw [viscousWeight_def]
  exact (hasDerivAt_sqrt_one_add_sq x).neg.exp.congr_deriv (by simp [mul_comm])

private lemma hasDerivAt_deriv_viscousWeight (x : ℝ) :
    HasDerivAt (deriv viscousWeight)
      ((x ^ 2 / (1 + x ^ 2) - 1 / (Real.sqrt (1 + x ^ 2)) ^ 3) * viscousWeight x) x := by
  rw [show deriv viscousWeight = fun y ↦ -(y / Real.sqrt (1 + y ^ 2)) * viscousWeight y from
    funext fun y ↦ (hasDerivAt_viscousWeight y).deriv]
  have hr : Real.sqrt (1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hq : HasDerivAt (fun y : ℝ ↦ -(y / Real.sqrt (1 + y ^ 2)))
      (-((1 * Real.sqrt (1 + x ^ 2) - x * (x / Real.sqrt (1 + x ^ 2))) /
        (Real.sqrt (1 + x ^ 2)) ^ 2)) x :=
    ((hasDerivAt_id x).div (hasDerivAt_sqrt_one_add_sq x) hr).neg
  refine (hq.mul (hasDerivAt_viscousWeight x)).congr_deriv ?_
  have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  have hcube : Real.sqrt (1 + x ^ 2) ^ 3 = (1 + x ^ 2) * Real.sqrt (1 + x ^ 2) := by
    rw [pow_succ, hsq]
  field_simp [hr, hpos]; rw [hcube, hsq]; ring

/-- The exponential spatial weight `viscousWeight` is smooth ($C^\infty$). -/
theorem contDiff_viscousWeight : ContDiff ℝ ∞ viscousWeight := by
  rw [viscousWeight_def]
  exact (((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ by positivity).neg).exp

/-- The exponential spatial weight `viscousWeight` is integrable on $\mathbb{R}$. -/
theorem integrable_viscousWeight : Integrable viscousWeight volume := by
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := 1) (by norm_num) 0).congr_fun
      (fun x hx ↦ by simp [abs_of_nonpos hx]) measurableSet_Iic
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).congr_fun
      (fun x hx ↦ by simp [abs_of_pos hx]) measurableSet_Ioi
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) volume := by
    have hU := hneg.union hpos; rwa [Set.Iic_union_Ioi, integrableOn_univ] at hU
  refine hdom.mono contDiff_viscousWeight.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (viscousWeight_pos x).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    viscousWeight_apply, Real.exp_le_exp]; linarith [abs_le_sqrt_one_add_sq x]

/-- Pointwise first-derivative bound $|w'(x)| \le w(x)$ for `viscousWeight`. -/
theorem abs_deriv_viscousWeight_le (x : ℝ) : |deriv viscousWeight x| ≤ viscousWeight x := by
  rw [(hasDerivAt_viscousWeight x).deriv, abs_mul, abs_neg, abs_div,
    abs_of_pos (sqrt_one_add_sq_pos x), abs_of_pos (viscousWeight_pos x)]
  nlinarith [(div_le_one (sqrt_one_add_sq_pos x)).mpr (abs_le_sqrt_one_add_sq x),
    viscousWeight_pos x]

/-- Pointwise second-derivative bound $|w''(x)| \le 2 w(x)$ for `viscousWeight`. -/
theorem abs_deriv_deriv_viscousWeight_le (x : ℝ) :
    |deriv (deriv viscousWeight) x| ≤ 2 * viscousWeight x := by
  rw [(hasDerivAt_deriv_viscousWeight x).deriv, abs_mul, abs_of_pos (viscousWeight_pos x)]
  have h1 : 0 ≤ x ^ 2 / (1 + x ^ 2) := by positivity
  have h2 : x ^ 2 / (1 + x ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h3 : 0 ≤ 1 / (Real.sqrt (1 + x ^ 2)) ^ 3 := by positivity
  have h4 : 1 / (Real.sqrt (1 + x ^ 2)) ^ 3 ≤ 1 :=
    (div_le_one (pow_pos (sqrt_one_add_sq_pos x) 3)).mpr (one_le_pow₀ (one_le_sqrt_one_add_sq x))
  nlinarith [abs_le.mpr (show -2 ≤ x ^ 2 / (1 + x ^ 2) - 1 / (Real.sqrt (1 + x ^ 2)) ^ 3 ∧
    x ^ 2 / (1 + x ^ 2) - 1 / (Real.sqrt (1 + x ^ 2)) ^ 3 ≤ 2 from ⟨by linarith, by linarith⟩),
    viscousWeight_pos x]

end ViscousWeight

/-! ### Section 2: Smooth Convex Approximation and Compactly Supported Stability -/

section SmoothAbsAndCompactTest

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

private lemma abs_sub_smoothAbs_le {α : ℝ} (s : ℝ) : |s| - smoothAbs α s ≤ α := by
  have : |s| ≤ Real.sqrt (s ^ 2 + α ^ 2) :=
    (Real.sqrt_sq_eq_abs s).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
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

private lemma sq_mul_smoothAbsDeriv2_le {α : ℝ} (hα : 0 < α) (s : ℝ) :
    s ^ 2 * smoothAbsDeriv2 α s ≤ α := by
  unfold smoothAbsDeriv2; set r := Real.sqrt (s ^ 2 + α ^ 2)
  have hsq : r ^ 2 = s ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hαr : α ≤ r := (Real.sqrt_sq hα.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  rw [mul_div_assoc', div_le_iff₀ (pow_pos (sqrt_sq_add_sq_pos hα s) 3)]
  nlinarith [sq_nonneg s, sq_nonneg α, show s ^ 2 ≤ r ^ 2 by linarith [sq_nonneg α],
    show α ^ 2 ≤ α * r by nlinarith, show r ^ 2 * (α * r) = α * r ^ 3 by ring]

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

private lemma integral_mono_add {f g h : ℝ → ℝ} {μ : Measure ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) (hle : ∀ x, f x ≤ g x + h x) :
    ∫ x, f x ∂μ ≤ (∫ x, g x ∂μ) + ∫ x, h x ∂μ :=
  (integral_mono hf (hg.add hh) hle).trans_eq (integral_add hg hh)

private lemma exists_abs_bound_of_compactSupport {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_cs : HasCompactSupport g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M := by
  obtain ⟨C, hC⟩ := hg_cs.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (by simpa [Real.norm_eq_abs] using hC x hx : |g x| ≤ C).trans (le_max_right _ _)
  · rw [eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_left _ _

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

private lemma integrable_Ioc_prod_of_compact_x {g : ℝ × ℝ → ℝ} {t₀ T : ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hg_cont : ContinuousOn g (Set.Icc t₀ T ×ˢ Set.univ))
    (hg_zero : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc t₀ T → p.2 ∉ K → g p = 0) :
    Integrable g ((volume.restrict (Set.Ioc t₀ T)).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  refine (((integrable_indicator_iff (measurableSet_Icc.prod hK.measurableSet)).mpr
    ((hg_cont.mono (Set.prod_mono subset_rfl (Set.subset_univ _))).integrableOn_compact
      (isCompact_Icc.prod hK))).integrableOn).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
  by_cases hxp : p.2 ∈ K
  · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.Ioc_subset_Icc_self hp.1, hxp⟩)]
  · rw [Set.indicator_of_notMem (fun h ↦ hxp (Set.mem_prod.mp h).2),
      hg_zero p (Set.Ioc_subset_Icc_self hp.1) hxp]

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

private lemma isViscousConservationSolutionOn_locallyIntegrable {f : ℝ → ℝ} {ε : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ u) :
    LocallyIntegrable u₀ volume := by
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨t, ht_lt, ht_pos⟩ := (((hu.tendsto_zero hK).eventually
    (Iio_mem_nhds ENNReal.zero_lt_top)).and self_mem_nhdsWithin).exists
  exact (((hu.contDiff_slice ht_pos).continuous.continuousOn.integrableOn_compact hK).sub
    (memLp_one_iff_integrable.mp ht_lt)).congr (Eventually.of_forall fun x ↦ by simp [Pi.sub_apply])

private lemma tendsto_setIntegral_abs_sub_zero_of_viscous {f : ℝ → ℝ} {ε : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ u) {K : Set ℝ} (hK : IsCompact K) :
    Tendsto (fun t ↦ ∫ x in K, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0) := by
  have hu₀_loc := isViscousConservationSolutionOn_locallyIntegrable hu
  refine (by simpa [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu.tendsto_zero hK) :
    Tendsto (fun t ↦ (eLpNorm (fun x ↦ u t x - u₀ x) 1 (volume.restrict K)).toReal)
      (𝓝[>] 0) (𝓝 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hint : IntegrableOn (fun x ↦ u t x - u₀ x) K volume :=
    ((hu.contDiff_slice ht).continuous.continuousOn.integrableOn_compact hK).sub
      (hu₀_loc.integrableOn_isCompact hK)
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]; simp [Real.norm_eq_abs]

private lemma isViscousConservationSolutionOn_const (f : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    IsViscousConservationSolutionOn f ε (fun _ ↦ k) (fun _ _ ↦ k) :=
  ⟨hε, contDiffOn_const, EventuallyEq.rfl, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

private lemma abs_flux_sub_le_of_bdd {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {R L : ℝ}
    (hLip : ∀ s ∈ Set.Icc (-R) R, |deriv f s| ≤ L) {a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |f a - f b| ≤ L * |a - b| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (-R) R)
    (fun x _ ↦ (hf.differentiable one_ne_zero_enat).differentiableAt)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hLip x hx)
    (convex_Icc (-R) R) (abs_le.mp hb) (abs_le.mp ha)

private lemma deriv_sub_viscous_pde {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε : ℝ} {u₀ w₀ : ℝ → ℝ}
    {u w : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ w s x - u s x) t + deriv (fun y ↦ f (w t y) - f (u t y)) x =
      ε * deriv (deriv (fun y ↦ w t y - u t y)) x := by
  have hdt : deriv (fun s ↦ w s x - u s x) t = deriv (fun s ↦ w s x) t - deriv (fun s ↦ u s x) t :=
    ((hasDerivAt_fst_halfSpace hw.contDiffOn ht x).sub
      (hasDerivAt_fst_halfSpace hu.contDiffOn ht x)).deriv
  have hdx : deriv (fun y ↦ f (w t y) - f (u t y)) x =
      deriv (fun y ↦ f (w t y)) x - deriv (fun y ↦ f (u t y)) x :=
    ((hasDerivAt_of_cd1 (hf.comp ((hw.contDiff_slice ht).of_le one_le_two_enat)) x).sub
      (hasDerivAt_of_cd1 (hf.comp ((hu.contDiff_slice ht).of_le one_le_two_enat)) x)).deriv
  have hd2 : deriv (deriv (fun y ↦ w t y - u t y)) x =
      deriv (deriv (w t)) x - deriv (deriv (u t)) x := by
    rw [show deriv (fun y ↦ w t y - u t y) = fun y ↦ deriv (w t) y - deriv (u t) y from funext
      fun y ↦ ((hasDerivAt_of_cd2 (hw.contDiff_slice ht) y).sub
        (hasDerivAt_of_cd2 (hu.contDiff_slice ht) y)).deriv]
    exact ((hasDerivAt_of_cd1 (contDiff_deriv_of_two (hw.contDiff_slice ht)) x).sub
      (hasDerivAt_of_cd1 (contDiff_deriv_of_two (hu.contDiff_slice ht)) x)).deriv
  have hwpde := hw.pde_eq ht x; have hupde := hu.pde_eq ht x
  simp only [smul_eq_mul] at hwpde hupde; rw [hdt, hdx, hd2]; linarith

private lemma integrable_abs_mul_deriv_comb {v ψ : ℝ → ℝ} {ε L : ℝ} (hv : Continuous v)
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ) :
    Integrable (fun x ↦ |v x| * (ε * |deriv (deriv ψ) x| + L * |deriv ψ x|)) volume := by
  have hψ'_cd := contDiff_deriv_of_two hψ_cd
  have h1 : Integrable (fun x ↦ |v x| * (ε * |deriv (deriv ψ) x|)) volume :=
    (hv.abs.mul (continuous_const.mul
      (hψ'_cd.continuous_deriv le_rfl).abs)).integrable_of_hasCompactSupport
        (hψ_cs.deriv.deriv.comp_left abs_zero).mul_left.mul_left
  have h2 : Integrable (fun x ↦ |v x| * (L * |deriv ψ x|)) volume :=
    (hv.abs.mul (continuous_const.mul hψ'_cd.continuous.abs)).integrable_of_hasCompactSupport
      (hψ_cs.deriv.comp_left abs_zero).mul_left.mul_left
  exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring)

private lemma slice_smoothAbs_ibp_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε R L α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hLip : ∀ s ∈ Set.Icc (-R) R, |deriv f s| ≤ L)
    {u₀ w₀ : ℝ → ℝ} {u w : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w) {t : ℝ} (ht : 0 < t)
    (hu_bdd : ∀ x : ℝ, |u t x| ≤ R) (hw_bdd : ∀ x : ℝ, |w t x| ≤ R)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) :
    ∫ x, smoothAbsDeriv α (w t x - u t x) * deriv (fun s ↦ w s x - u s x) t * ψ x ≤
      α * (L ^ 2 / (4 * ε)) * (∫ x, ψ x) +
        ∫ x, |w t x - u t x| * (ε * |deriv (deriv ψ) x| + L * |deriv ψ x|) := by
  set v : ℝ → ℝ := fun x ↦ w t x - u t x; set F : ℝ → ℝ := fun x ↦ f (w t x) - f (u t x)
  have hv_cd : ContDiff ℝ 2 v := (hw.contDiff_slice ht).sub (hu.contDiff_slice ht)
  have hv_d1 := hv_cd.of_le one_le_two_enat; have hv'_cd := contDiff_deriv_of_two hv_cd
  have hF_cd : ContDiff ℝ 1 F := (hf.comp ((hw.contDiff_slice ht).of_le one_le_two_enat)).sub
    (hf.comp ((hu.contDiff_slice ht).of_le one_le_two_enat))
  have hη_cd := (contDiff_smoothAbs hα).of_le one_le_infty_enat
  have hη'_cd := (contDiff_smoothAbsDeriv hα).of_le one_le_infty_enat
  have hψ_d1 := hψ_cd.of_le one_le_two_enat; have hψ'_cd := contDiff_deriv_of_two hψ_cd
  let g : ℝ → ℝ := fun y ↦
    (-ε * smoothAbsDeriv α (v y) * deriv v y + F y * smoothAbsDeriv α (v y)) * ψ y +
      ε * smoothAbs α (v y) * deriv ψ y
  have hg_cd : ContDiff ℝ 1 g := ((((contDiff_const.mul (hη'_cd.comp hv_d1)).mul hv'_cd).add
    (hF_cd.mul (hη'_cd.comp hv_d1))).mul hψ_d1).add
      ((contDiff_const.mul (hη_cd.comp hv_d1)).mul hψ'_cd)
  have hg_cs : HasCompactSupport g := hψ_cs.mul_left.add hψ_cs.deriv.mul_left
  have hint_lhs : Integrable
      (fun x ↦ smoothAbsDeriv α (v x) * deriv (fun s ↦ w s x - u s x) t * ψ x) volume :=
    (((hη'_cd.continuous.comp hv_cd.continuous).mul ((continuousOn_deriv_fst_halfSpace
        ((hw.contDiffOn.sub hu.contDiffOn).of_le one_le_two_enat)).comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩)).mul
      hψ_cd.continuous).integrable_of_hasCompactSupport hψ_cs.mul_left
  let comb : ℝ → ℝ := fun x ↦ smoothAbsDeriv2 α (v x) * (F x * deriv v x - ε * (deriv v x) ^ 2) *
    ψ x + ε * smoothAbs α (v x) * deriv (deriv ψ) x + F x * smoothAbsDeriv α (v x) * deriv ψ x
  have hcomb_eq : ∀ x, smoothAbsDeriv α (v x) * deriv (fun s ↦ w s x - u s x) t * ψ x +
      deriv g x = comb x := fun x ↦ by
    have hvx := hasDerivAt_of_cd1 hv_d1 x; have hψx := hasDerivAt_of_cd1 hψ_d1 x
    have hη'x := (hasDerivAt_smoothAbsDeriv hα (v x)).comp x hvx
    have hdg : deriv g x =
        ((-ε * (smoothAbsDeriv2 α (v x) * deriv v x) * deriv v x +
            -ε * smoothAbsDeriv α (v x) * deriv (deriv v) x +
            (deriv F x * smoothAbsDeriv α (v x) +
              F x * (smoothAbsDeriv2 α (v x) * deriv v x))) * ψ x +
          (-ε * smoothAbsDeriv α (v x) * deriv v x + F x * smoothAbsDeriv α (v x)) * deriv ψ x) +
        (ε * (smoothAbsDeriv α (v x) * deriv v x) * deriv ψ x +
          ε * smoothAbs α (v x) * deriv (deriv ψ) x) :=
      ((((((hη'x.const_mul (-ε)).mul (hasDerivAt_of_cd1 hv'_cd x)).add
        ((hasDerivAt_of_cd1 hF_cd x).mul hη'x)).mul hψx).add
        ((((hasDerivAt_smoothAbs hα (v x)).comp x hvx).const_mul ε).mul
          (hasDerivAt_of_cd1 hψ'_cd x)))).deriv
    have hvt : deriv (fun s ↦ w s x - u s x) t = ε * deriv (deriv v) x - deriv F x := by
      linarith [deriv_sub_viscous_pde hf hu hw ht x]
    rw [hdg, hvt]; dsimp only [comb]; ring
  have hint_g : Integrable (deriv g) volume :=
    (hg_cd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hg_cs.deriv
  have hrewrite : ∫ x, smoothAbsDeriv α (v x) * deriv (fun s ↦ w s x - u s x) t * ψ x =
      ∫ x, comb x := by
    rw [integral_congr_ae (μ := volume) (Eventually.of_forall fun x ↦ (hcomb_eq x).symm),
      integral_add hint_lhs hint_g, integral_deriv_eq_zero_of_hasCompactSupport hg_cd hg_cs,
      add_zero]
  rw [hrewrite, ← integral_const_mul]
  refine integral_mono_add ((hint_lhs.add hint_g).congr (Eventually.of_forall hcomb_eq))
    ((hψ_cd.continuous.integrable_of_hasCompactSupport hψ_cs).const_mul (α * (L ^ 2 / (4 * ε))))
    (integrable_abs_mul_deriv_comb (ε := ε) (L := L) hv_cd.continuous hψ_cd hψ_cs) fun x ↦ ?_
  have hF_le := abs_flux_sub_le_of_bdd hf hLip (hw_bdd x) (hu_bdd x)
  have hsq_F : (F x) ^ 2 ≤ L ^ 2 * (v x) ^ 2 := by
    simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hF_le 2
  have hyoung : F x * deriv v x - ε * (deriv v x) ^ 2 ≤ (L ^ 2 / (4 * ε)) * (v x) ^ 2 := by
    have hsq0 : 0 ≤ ε * (deriv v x - F x / (2 * ε)) ^ 2 := by positivity
    have hid : F x * deriv v x - ε * (deriv v x) ^ 2 =
        (F x) ^ 2 / (4 * ε) - ε * (deriv v x - F x / (2 * ε)) ^ 2 := by field_simp [hε.ne']; ring
    linarith [div_le_div_of_nonneg_right hsq_F (by positivity : (0 : ℝ) ≤ 4 * ε),
      show (L ^ 2 * (v x) ^ 2) / (4 * ε) = (L ^ 2 / (4 * ε)) * (v x) ^ 2 by ring]
  have hterm1 : smoothAbsDeriv2 α (v x) * (F x * deriv v x - ε * (deriv v x) ^ 2) * ψ x ≤
      α * (L ^ 2 / (4 * ε)) * ψ x := mul_le_mul_of_nonneg_right (by
    linarith [mul_le_mul_of_nonneg_left hyoung (smoothAbsDeriv2_nonneg hα (v x)),
      mul_le_mul_of_nonneg_left (sq_mul_smoothAbsDeriv2_le hα (v x))
        (by positivity : (0 : ℝ) ≤ L ^ 2 / (4 * ε))]) (hψ_nn x)
  have hterm2 : ε * smoothAbs α (v x) * deriv (deriv ψ) x ≤ |v x| * (ε * |deriv (deriv ψ) x|) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hε.le (smoothAbs_nonneg hα _))).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (smoothAbs_le_abs hα _) hε.le)
        (abs_nonneg _)).trans_eq (by ring))
  have hterm3 : F x * smoothAbsDeriv α (v x) * deriv ψ x ≤ |v x| * (L * |deriv ψ x|) := by
    have h1 : F x * smoothAbsDeriv α (v x) * deriv ψ x ≤
        |F x| * |smoothAbsDeriv α (v x)| * |deriv ψ x| := by
      simpa [abs_mul] using le_abs_self (F x * smoothAbsDeriv α (v x) * deriv ψ x)
    have h2 : |F x| * |smoothAbsDeriv α (v x)| ≤ L * |v x| :=
      (mul_le_mul_of_nonneg_left (abs_smoothAbsDeriv_le_one hα _) (abs_nonneg _)).trans
        (by simpa using hF_le)
    linarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg (deriv ψ x))]
  dsimp only [comb]; linarith

private lemma integral_abs_sub_mul_le_of_compactSupport {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {ε R L : ℝ} (hε : 0 < ε) (hLip : ∀ s ∈ Set.Icc (-R) R, |deriv f s| ≤ L)
    {u₀ w₀ : ℝ → ℝ} {u w : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w) {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T)
    (hu_bdd : ∀ s ∈ Set.Ioc 0 T, ∀ x : ℝ, |u s x| ≤ R)
    (hw_bdd : ∀ s ∈ Set.Ioc 0 T, ∀ x : ℝ, |w s x| ≤ R)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) :
    ∫ x, |w T x - u T x| * ψ x ≤ (∫ x, |w t₀ x - u t₀ x| * ψ x) +
      ∫ t in t₀..T, ∫ x, |w t x - u t x| * (ε * |deriv (deriv ψ) x| + L * |deriv ψ x|) := by
  have hT_pos : 0 < T := lt_of_lt_of_le ht₀ hT
  have hψ_int : Integrable ψ volume := hψ_cd.continuous.integrable_of_hasCompactSupport hψ_cs
  have hsub_cd := hw.contDiffOn.sub hu.contDiffOn; have hψ'_cd := contDiff_deriv_of_two hψ_cd
  set C : ℝ := (1 + (T - t₀) * (L ^ 2 / (4 * ε))) * ∫ x, ψ x
  have hC_nn : 0 ≤ C :=
    mul_nonneg (by have : 0 ≤ T - t₀ := sub_nonneg.mpr hT; positivity) (integral_nonneg hψ_nn)
  suffices hα_bound : ∀ α > 0, ∫ x, |w T x - u T x| * ψ x ≤ (∫ x, |w t₀ x - u t₀ x| * ψ x) +
      (∫ t in t₀..T, ∫ x, |w t x - u t x| * (ε * |deriv (deriv ψ) x| + L * |deriv ψ x|)) +
      α * C by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hle : δ / (C + 1) * C ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith [hα_bound (δ / (C + 1)) (div_pos hδ (by linarith))]
  intro α hα
  let g : ℝ × ℝ → ℝ := fun p ↦
    smoothAbsDeriv α (w p.1 p.2 - u p.1 p.2) * deriv (fun s ↦ w s p.2 - u s p.2) p.1 * ψ p.2
  have hsub_Icc : Set.Icc t₀ T ×ˢ (Set.univ : Set ℝ) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ :=
    Set.prod_mono (fun s hs ↦ lt_of_lt_of_le ht₀ hs.1) subset_rfl
  have hsub_cont := hsub_cd.continuousOn.mono hsub_Icc
  have hg_cont : ContinuousOn g (Set.Icc t₀ T ×ˢ Set.univ) :=
    (((contDiff_smoothAbsDeriv hα).continuous.comp_continuousOn hsub_cont).mul
      ((continuousOn_deriv_fst_halfSpace (hsub_cd.of_le one_le_two_enat)).mono hsub_Icc)).mul
      (hψ_cd.continuous.comp_continuousOn continuousOn_snd)
  have hg_int := integrable_Ioc_prod_of_compact_x hψ_cs hg_cont fun p _ hp ↦ by
    simp [g, eq_zero_of_notMem_tsupport hp]
  have hη_int : ∀ {s : ℝ}, 0 < s →
      Integrable (fun x ↦ smoothAbs α (w s x - u s x) * ψ x) volume := fun {s} hs ↦
    (((contDiff_smoothAbs hα).continuous.comp ((hw.contDiff_slice hs).continuous.sub
      (hu.contDiff_slice hs).continuous)).mul hψ_cd.continuous).integrable_of_hasCompactSupport
      hψ_cs.mul_left
  have habs_int : ∀ {s : ℝ}, 0 < s → Integrable (fun x ↦ |w s x - u s x| * ψ x) volume :=
    fun {s} hs ↦ ((((hw.contDiff_slice hs).continuous.sub
      (hu.contDiff_slice hs).continuous).abs).mul hψ_cd.continuous).integrable_of_hasCompactSupport
      hψ_cs.mul_left
  have hfubini : (∫ x, smoothAbs α (w T x - u T x) * ψ x) -
      (∫ x, smoothAbs α (w t₀ x - u t₀ x) * ψ x) = ∫ t in Set.Ioc t₀ T, ∫ x, g (t, x) := by
    rw [← integral_sub (hη_int hT_pos) (hη_int ht₀),
      MeasureTheory.integral_integral_swap (f := fun t x ↦ g (t, x)) hg_int]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [← intervalIntegral.integral_of_le hT]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ smoothAbs α (w s x - u s x) * ψ x)
      (fun t ht ↦ ((hasDerivAt_smoothAbs hα _).comp t (hasDerivAt_fst_halfSpace hsub_cd
        (lt_of_lt_of_le ht₀ (Set.uIcc_of_le hT ▸ ht).1) x)).mul_const (ψ x))
      ((hg_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨ht, trivial⟩).intervalIntegrable_of_Icc hT)).symm
  let rhs_x : ℝ → ℝ → ℝ := fun t x ↦
    |w t x - u t x| * (ε * |deriv (deriv ψ) x| + L * |deriv ψ x|)
  have hrhs_int_prod : Integrable (Function.uncurry rhs_x)
      ((volume.restrict (Set.Ioc t₀ T)).prod volume) :=
    integrable_Ioc_prod_of_compact_x (hψ_cs.deriv.deriv.union hψ_cs.deriv)
      (hsub_cont.abs.mul (((continuous_const.mul (hψ'_cd.continuous_deriv le_rfl).abs).add
        (continuous_const.mul hψ'_cd.continuous.abs)).comp_continuousOn continuousOn_snd))
      fun p _ hp ↦ by
        simp only [Function.uncurry, rhs_x, eq_zero_of_notMem_tsupport (fun h ↦ hp (Or.inl h)),
          eq_zero_of_notMem_tsupport (fun h ↦ hp (Or.inr h)), abs_zero, mul_zero, add_zero]
  have htime_bound : ∫ t in Set.Ioc t₀ T, ∫ x, g (t, x) ≤
      (T - t₀) * (α * (L ^ 2 / (4 * ε)) * ∫ x, ψ x) + ∫ t in t₀..T, ∫ x, rhs_x t x := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ α * (L ^ 2 / (4 * ε)) * (∫ x, ψ x))
        (Set.Ioc t₀ T) volume := integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h1 := setIntegral_mono_on hg_int.integral_prod_left
      (hconst.add hrhs_int_prod.integral_prod_left) measurableSet_Ioc fun t ht ↦
        slice_smoothAbs_ibp_bound hf hε hα hLip hu hw (lt_of_lt_of_le ht₀ ht.1.le)
          (hu_bdd t ⟨lt_of_lt_of_le ht₀ ht.1.le, ht.2⟩)
          (hw_bdd t ⟨lt_of_lt_of_le ht₀ ht.1.le, ht.2⟩) hψ_cd hψ_cs hψ_nn
    rw [intervalIntegral.integral_of_le hT]
    have ha := integral_add hconst hrhs_int_prod.integral_prod_left
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT] at ha; exact h1.trans_eq ha
  have hT_cmp : ∫ x, |w T x - u T x| * ψ x ≤
      (∫ x, smoothAbs α (w T x - u T x) * ψ x) + α * ∫ x, ψ x := by
    rw [← integral_const_mul]
    exact integral_mono_add (habs_int hT_pos) (hη_int hT_pos) (hψ_int.const_mul α) fun x ↦ by
      nlinarith [abs_sub_smoothAbs_le (α := α) (w T x - u T x), hψ_nn x]
  have h0_cmp : ∫ x, smoothAbs α (w t₀ x - u t₀ x) * ψ x ≤ ∫ x, |w t₀ x - u t₀ x| * ψ x :=
    integral_mono (hη_int ht₀) (habs_int ht₀) fun x ↦
      mul_le_mul_of_nonneg_right (smoothAbs_le_abs hα _) (hψ_nn x)
  linarith [show α * (∫ x, ψ x) + (T - t₀) * (α * (L ^ 2 / (4 * ε)) * ∫ x, ψ x) = α * C by
    simp only [C]; ring]

end SmoothAbsAndCompactTest

/-! ### Section 3: Weighted $L^1$ Stability and Uniqueness -/

section WeightedStabilityAndUniqueness

private lemma tendsto_one_div_nat_add_one :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
    fun n ↦ (one_div ((n : ℝ) + 1)).symm

private lemma integrable_weighted_diff {f : ℝ → ℝ} {ε R : ℝ} (hR : 0 ≤ R) {u₀ w₀ : ℝ → ℝ}
    {u w : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w) {t : ℝ} (ht : 0 < t)
    (hu_bdd : ∀ x : ℝ, |u t x| ≤ R) (hw_bdd : ∀ x : ℝ, |w t x| ≤ R) :
    Integrable (fun x ↦ |w t x - u t x| * viscousWeight x) volume := by
  refine (integrable_viscousWeight.const_mul (2 * R)).mono
    ((((hw.contDiff_slice ht).continuous.sub (hu.contDiff_slice ht).continuous).abs).mul
      contDiff_viscousWeight.continuous).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le),
    Real.norm_of_nonneg (mul_nonneg (by positivity) (viscousWeight_pos x).le)]
  exact mul_le_mul_of_nonneg_right
    (by linarith [abs_sub (w t x) (u t x), hw_bdd x, hu_bdd x]) (viscousWeight_pos x).le

private lemma continuousOn_weighted_diff {f : ℝ → ℝ} {ε R T : ℝ} (hR : 0 ≤ R) {u₀ w₀ : ℝ → ℝ}
    {u w : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w)
    (hu_bdd : ∀ s ∈ Set.Ioc 0 T, ∀ x : ℝ, |u s x| ≤ R)
    (hw_bdd : ∀ s ∈ Set.Ioc 0 T, ∀ x : ℝ, |w s x| ≤ R) :
    ContinuousOn (fun t ↦ ∫ x, |w t x - u t x| * viscousWeight x) (Set.Ioc 0 T) :=
  continuousOn_of_dominated (bound := fun x ↦ (2 * R) * viscousWeight x)
    (fun s hs ↦ (integrable_weighted_diff hR hu hw hs.1
      (hu_bdd s hs) (hw_bdd s hs)).aestronglyMeasurable)
    (fun s hs ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le)]
      exact mul_le_mul_of_nonneg_right
        (by linarith [abs_sub (w s x) (u s x), hw_bdd s hs x, hu_bdd s hs x])
        (viscousWeight_pos x).le)
    (integrable_viscousWeight.const_mul (2 * R))
    (Eventually.of_forall fun x ↦ ((hw.contDiffOn.sub hu.contDiffOn).continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const)
      fun s (hs : s ∈ Set.Ioc 0 T) ↦ ⟨hs.1, trivial⟩).abs.mul continuousOn_const)

private lemma intervalIntegrable_abs_sub_deriv_comb {f : ℝ → ℝ} {ε R L : ℝ} (hε : 0 < ε)
    (hL : 0 ≤ L) {u₀ w₀ : ℝ → ℝ} {u w : ℝ → ℝ → ℝ}
    (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w) {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T)
    (hu_bdd : ∀ s ∈ Set.Ioc 0 T, ∀ x : ℝ, |u s x| ≤ R)
    (hw_bdd : ∀ s ∈ Set.Ioc 0 T, ∀ x : ℝ, |w s x| ≤ R) {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 2 ψ)
    (hψ_cs : HasCompactSupport ψ) :
    IntervalIntegrable
      (fun t ↦ ∫ x, |w t x - u t x| * (ε * |deriv (deriv ψ) x| + L * |deriv ψ x|)) volume t₀ T := by
  have hψ'_cd := contDiff_deriv_of_two hψ_cd
  have hcont : ContinuousOn
      (fun t ↦ ∫ x, |w t x - u t x| * (ε * |deriv (deriv ψ) x| + L * |deriv ψ x|))
      (Set.Icc t₀ T) := continuousOn_of_dominated (μ := volume)
    (bound := fun x ↦ (2 * R) * (ε * |deriv (deriv ψ) x| + L * |deriv ψ x|))
    (fun t ht ↦ ((((hw.contDiff_slice (lt_of_lt_of_le ht₀ ht.1)).continuous.sub
      (hu.contDiff_slice (lt_of_lt_of_le ht₀ ht.1)).continuous).abs).mul
      ((continuous_const.mul (hψ'_cd.continuous_deriv le_rfl).abs).add
        (continuous_const.mul hψ'_cd.continuous.abs))).aestronglyMeasurable)
    (fun t ht ↦ Eventually.of_forall fun x ↦ by
      have htp := lt_of_lt_of_le ht₀ ht.1
      have hnn : 0 ≤ ε * |deriv (deriv ψ) x| + L * |deriv ψ x| := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hnn)]
      exact mul_le_mul_of_nonneg_right
        (by linarith [abs_sub (w t x) (u t x), hw_bdd t ⟨htp, ht.2⟩ x, hu_bdd t ⟨htp, ht.2⟩ x]) hnn)
    ((((((hψ'_cd.continuous_deriv le_rfl).abs).integrable_of_hasCompactSupport
        (hψ_cs.deriv.deriv.comp_left abs_zero)).const_mul ε |>.const_mul (2 * R)).add
      ((hψ'_cd.continuous.abs.integrable_of_hasCompactSupport
        (hψ_cs.deriv.comp_left abs_zero)).const_mul L |>.const_mul (2 * R))).congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.add_apply]; ring))
    (Eventually.of_forall fun x ↦ ((hw.contDiffOn.sub hu.contDiffOn).continuousOn.comp
      (continuousOn_id.prodMk (continuousOn_const (c := x)))
      fun t (ht : t ∈ Set.Icc t₀ T) ↦ ⟨lt_of_lt_of_le ht₀ ht.1, trivial⟩).abs.mul
      continuousOn_const)
  exact hcont.intervalIntegrable_of_Icc hT

private lemma integrableOn_abs_sub_init {f : ℝ → ℝ} {ε : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsViscousConservationSolutionOn f ε u₀ u) {K : Set ℝ} (hK : IsCompact K) {t : ℝ}
    (ht : 0 < t) : IntegrableOn (fun x ↦ |u t x - u₀ x|) K volume :=
  (((hu.contDiff_slice ht).continuous.continuousOn.integrableOn_compact hK).sub
    ((isViscousConservationSolutionOn_locallyIntegrable hu).integrableOn_isCompact hK)).norm

private lemma weighted_integral_le_of_pos {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε R L : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hL : 0 ≤ L) (hLip : ∀ s ∈ Set.Icc (-R) R, |deriv f s| ≤ L)
    {u₀ w₀ : ℝ → ℝ} {u w : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w) {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T)
    (hu_bdd : ∀ s ∈ Set.Ioc 0 T, ∀ x : ℝ, |u s x| ≤ R)
    (hw_bdd : ∀ s ∈ Set.Ioc 0 T, ∀ x : ℝ, |w s x| ≤ R) :
    ∫ x, |w T x - u T x| * viscousWeight x ≤ (∫ x, |w t₀ x - u t₀ x| * viscousWeight x) +
      (2 * ε + L) * ∫ t in t₀..T, ∫ x, |w t x - u t x| * viscousWeight x := by
  have hT_pos : 0 < T := lt_of_lt_of_le ht₀ hT
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_d2 : ContDiff ℝ 2 (b : ℝ → ℝ) := b.contDiff (n := (2 : ℕ∞))
  have hb'_cd := contDiff_deriv_of_two hb_d2
  obtain ⟨M1, hM1_nn, hb'_le⟩ :=
    exists_abs_bound_of_compactSupport hb'_cd.continuous b.hasCompactSupport.deriv
  obtain ⟨M2, hM2_nn, hb''_le⟩ := exists_abs_bound_of_compactSupport
    (hb'_cd.continuous_deriv le_rfl) b.hasCompactSupport.deriv.deriv
  let ψ : ℕ → ℝ → ℝ := fun n x ↦ viscousWeight x * b (x / ((n : ℝ) + 1))
  have hr_pos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  have hψ_cd : ∀ n, ContDiff ℝ 2 (ψ n) := fun n ↦
    (contDiff_viscousWeight.of_le two_le_infty_enat).mul (hb_d2.comp (contDiff_id.div_const _))
  have hψ_cs : ∀ n, HasCompactSupport (ψ n) := fun n ↦ by
    have he := b.hasCompactSupport.comp_homeomorph
      (Homeomorph.mulLeft₀ _ (inv_ne_zero (hr_pos n).ne'))
    rw [show (b : ℝ → ℝ) ∘ (Homeomorph.mulLeft₀ (((n : ℝ) + 1)⁻¹) (inv_ne_zero (hr_pos n).ne')) =
        fun x : ℝ ↦ (b : ℝ → ℝ) (x / ((n : ℝ) + 1)) from funext fun x ↦ by simp [div_eq_inv_mul]]
      at he; exact he.mul_left
  have hψ_nn : ∀ n x, 0 ≤ ψ n x := fun n x ↦ mul_nonneg (viscousWeight_pos x).le b.nonneg
  have hψ_le_w : ∀ n x, ψ n x ≤ viscousWeight x := fun n x ↦
    mul_le_of_le_one_right (viscousWeight_pos x).le b.le_one
  have hdiv : ∀ (r x : ℝ), HasDerivAt (fun y : ℝ ↦ y / r) r⁻¹ x := fun r x ↦
    ((hasDerivAt_id x).div_const r).congr_deriv (one_div r)
  have hψ_d1 : ∀ n x, deriv (ψ n) x = deriv viscousWeight x * b (x / ((n : ℝ) + 1)) +
      ((n : ℝ) + 1)⁻¹ * (viscousWeight x * deriv (b : ℝ → ℝ) (x / ((n : ℝ) + 1))) := fun n x ↦ by
    set r : ℝ := (n : ℝ) + 1
    have hmul : HasDerivAt (ψ n) (deriv viscousWeight x * b (x / r) +
        viscousWeight x * (deriv (b : ℝ → ℝ) (x / r) * r⁻¹)) x :=
      (hasDerivAt_of_cd2 (contDiff_viscousWeight.of_le two_le_infty_enat) x).mul
        (((hb_d2.differentiable two_ne_zero_enat).differentiableAt.hasDerivAt).comp x (hdiv r x))
    rw [hmul.deriv]; ring
  have hψ'_bd : ∀ n x, |deriv (ψ n) x| ≤ (1 + M1 / ((n : ℝ) + 1)) * viscousWeight x := fun n x ↦ by
    set r : ℝ := (n : ℝ) + 1; have hr := hr_pos n; rw [hψ_d1 n x]
    have h1 : |deriv viscousWeight x * b (x / r)| ≤ viscousWeight x := by
      rw [abs_mul, abs_of_nonneg b.nonneg]
      nlinarith [b.le_one (x := x / r), abs_deriv_viscousWeight_le x,
        abs_nonneg (deriv viscousWeight x)]
    have h2 : |r⁻¹ * (viscousWeight x * deriv (b : ℝ → ℝ) (x / r))| ≤
        (M1 / r) * viscousWeight x := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr), abs_of_pos (viscousWeight_pos x)]
      have := mul_le_mul_of_nonneg_left (hb'_le (x / r))
        (mul_nonneg (inv_pos.mpr hr).le (viscousWeight_pos x).le)
      linarith [show r⁻¹ * (viscousWeight x * M1) = (M1 / r) * viscousWeight x by ring]
    linarith [abs_add_le (deriv viscousWeight x * b (x / r))
      (r⁻¹ * (viscousWeight x * deriv (b : ℝ → ℝ) (x / r)))]
  have hψ''_bd : ∀ n x, |deriv (deriv (ψ n)) x| ≤
      (2 + 2 * M1 / ((n : ℝ) + 1) + M2 / ((n : ℝ) + 1) ^ 2) * viscousWeight x := fun n x ↦ by
    set r : ℝ := (n : ℝ) + 1; have hr := hr_pos n
    rw [show deriv (ψ n) = fun y ↦ deriv viscousWeight y * b (y / r) +
        r⁻¹ * (viscousWeight y * deriv (b : ℝ → ℝ) (y / r)) from funext (hψ_d1 n)]
    have hw1 := hasDerivAt_of_cd2 (contDiff_viscousWeight.of_le two_le_infty_enat) x
    have hw2 := hasDerivAt_of_cd1 (contDiff_deriv_of_two
      (contDiff_viscousWeight.of_le two_le_infty_enat)) x
    have hb1 : HasDerivAt (fun y ↦ (b : ℝ → ℝ) (y / r)) (deriv (b : ℝ → ℝ) (x / r) * r⁻¹) x :=
      ((hb_d2.differentiable two_ne_zero_enat).differentiableAt.hasDerivAt).comp x (hdiv r x)
    have hb2 : HasDerivAt (fun y ↦ deriv (b : ℝ → ℝ) (y / r))
        (deriv (deriv (b : ℝ → ℝ)) (x / r) * r⁻¹) x :=
      ((hb'_cd.differentiable one_ne_zero_enat).differentiableAt.hasDerivAt).comp x (hdiv r x)
    have hd2 : HasDerivAt (fun y ↦ deriv viscousWeight y * b (y / r) +
          r⁻¹ * (viscousWeight y * deriv (b : ℝ → ℝ) (y / r)))
        (deriv (deriv viscousWeight) x * b (x / r) +
          2 * r⁻¹ * (deriv viscousWeight x * deriv (b : ℝ → ℝ) (x / r)) +
          r⁻¹ ^ 2 * (viscousWeight x * deriv (deriv (b : ℝ → ℝ)) (x / r))) x :=
      ((hw2.mul hb1).add ((hw1.mul hb2).const_mul r⁻¹)).congr_deriv (by ring)
    rw [hd2.deriv]
    have h1 : |deriv (deriv viscousWeight) x * b (x / r)| ≤ 2 * viscousWeight x := by
      rw [abs_mul, abs_of_nonneg b.nonneg]
      nlinarith [b.le_one (x := x / r), abs_deriv_deriv_viscousWeight_le x,
        abs_nonneg (deriv (deriv viscousWeight) x)]
    have h2 : |2 * r⁻¹ * (deriv viscousWeight x * deriv (b : ℝ → ℝ) (x / r))| ≤
        (2 * M1 / r) * viscousWeight x := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (inv_pos.mpr hr)]
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul (abs_deriv_viscousWeight_le x)
        (hb'_le (x / r)) (abs_nonneg _) (viscousWeight_pos x).le)
        (by positivity : (0 : ℝ) ≤ 2 * r⁻¹),
        show 2 * r⁻¹ * (viscousWeight x * M1) = (2 * M1 / r) * viscousWeight x by ring]
    have h3 : |r⁻¹ ^ 2 * (viscousWeight x * deriv (deriv (b : ℝ → ℝ)) (x / r))| ≤
        (M2 / r ^ 2) * viscousWeight x := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r⁻¹ ^ 2),
        abs_of_pos (viscousWeight_pos x)]
      linarith [mul_le_mul_of_nonneg_left (hb''_le (x / r))
        (mul_nonneg (by positivity : (0 : ℝ) ≤ r⁻¹ ^ 2) (viscousWeight_pos x).le),
        show r⁻¹ ^ 2 * (viscousWeight x * M2) = (M2 / r ^ 2) * viscousWeight x by
          field_simp [hr.ne']]
    linarith [abs_add_le (deriv (deriv viscousWeight) x * b (x / r) +
        2 * r⁻¹ * (deriv viscousWeight x * deriv (b : ℝ → ℝ) (x / r)))
        (r⁻¹ ^ 2 * (viscousWeight x * deriv (deriv (b : ℝ → ℝ)) (x / r))),
      abs_add_le (deriv (deriv viscousWeight) x * b (x / r))
        (2 * r⁻¹ * (deriv viscousWeight x * deriv (b : ℝ → ℝ) (x / r))),
      show 2 * viscousWeight x + (2 * M1 / r) * viscousWeight x +
        (M2 / r ^ 2) * viscousWeight x = (2 + 2 * M1 / r + M2 / r ^ 2) * viscousWeight x by ring]
  have hI_cont := (continuousOn_weighted_diff hR hu hw hu_bdd hw_bdd).mono
    fun s (hs : s ∈ Set.Icc t₀ T) ↦ ⟨lt_of_lt_of_le ht₀ hs.1, hs.2⟩
  set err : ℕ → ℝ := fun n ↦ (T - t₀) * (2 * R) * (((2 * ε + L) * M1 * (1 / ((n : ℝ) + 1)) +
    ε * M2 * (1 / ((n : ℝ) + 1)) ^ 2) * ∫ x, viscousWeight x)
  have hstep_n : ∀ n : ℕ, ∫ x, |w T x - u T x| * ψ n x ≤
      (∫ x, |w t₀ x - u t₀ x| * viscousWeight x) +
        (2 * ε + L) * (∫ t in t₀..T, ∫ x, |w t x - u t x| * viscousWeight x) + err n := fun n ↦ by
    have hmain := integral_abs_sub_mul_le_of_compactSupport hf hε hLip hu hw ht₀ hT hu_bdd hw_bdd
      (hψ_cd n) (hψ_cs n) (hψ_nn n)
    have h0_le : ∫ x, |w t₀ x - u t₀ x| * ψ n x ≤ ∫ x, |w t₀ x - u t₀ x| * viscousWeight x :=
      integral_mono (((((hw.contDiff_slice ht₀).continuous.sub
        (hu.contDiff_slice ht₀).continuous).abs).mul
        (hψ_cd n).continuous).integrable_of_hasCompactSupport (hψ_cs n).mul_left)
        (integrable_weighted_diff hR hu hw ht₀ (hu_bdd t₀ ⟨ht₀, hT⟩) (hw_bdd t₀ ⟨ht₀, hT⟩))
        fun x ↦ mul_le_mul_of_nonneg_left (hψ_le_w n x) (abs_nonneg _)
    set r : ℝ := (n : ℝ) + 1; set δn : ℝ := (2 * ε + L) * M1 / r + ε * M2 / r ^ 2
    have hδn_nn : 0 ≤ δn := by have := hr_pos n; positivity
    have hint_mono := intervalIntegral.integral_mono_on hT
      (intervalIntegrable_abs_sub_deriv_comb hε hL hu hw ht₀ hT hu_bdd hw_bdd
        (hψ_cd n) (hψ_cs n))
      (((hI_cont.intervalIntegrable_of_Icc hT).const_mul (2 * ε + L)).add
        (intervalIntegrable_const (c := (2 * R * δn) * ∫ x, viscousWeight x))) fun t ht ↦ by
      have htp := lt_of_lt_of_le ht₀ ht.1; rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono_add (integrable_abs_mul_deriv_comb (v := fun x ↦ w t x - u t x)
          (ε := ε) (L := L) ((hw.contDiff_slice htp).continuous.sub
            (hu.contDiff_slice htp).continuous) (hψ_cd n) (hψ_cs n))
        ((integrable_weighted_diff hR hu hw htp (hu_bdd t ⟨htp, ht.2⟩)
          (hw_bdd t ⟨htp, ht.2⟩)).const_mul (2 * ε + L))
        (integrable_viscousWeight.const_mul (2 * R * δn)) fun x ↦ by
          have hvle : |w t x - u t x| ≤ 2 * R := by
            linarith [abs_sub (w t x) (u t x), hw_bdd t ⟨htp, ht.2⟩ x, hu_bdd t ⟨htp, ht.2⟩ x]
          have hcomb : ε * |deriv (deriv (ψ n)) x| + L * |deriv (ψ n) x| ≤
              (2 * ε + L + δn) * viscousWeight x := by
            linarith [mul_le_mul_of_nonneg_left (hψ''_bd n x) hε.le,
              mul_le_mul_of_nonneg_left (hψ'_bd n x) hL,
              show ε * ((2 + 2 * M1 / r + M2 / r ^ 2) * viscousWeight x) +
                L * ((1 + M1 / r) * viscousWeight x) = (2 * ε + L + δn) * viscousWeight x by
                  simp only [δn]; ring]
          linarith [mul_le_mul_of_nonneg_left hcomb (abs_nonneg (w t x - u t x)),
            mul_le_mul_of_nonneg_right hvle (mul_nonneg hδn_nn (viscousWeight_pos x).le),
            show |w t x - u t x| * ((2 * ε + L + δn) * viscousWeight x) =
              (2 * ε + L) * (|w t x - u t x| * viscousWeight x) +
                |w t x - u t x| * (δn * viscousWeight x) by ring,
            show 2 * R * (δn * viscousWeight x) = (2 * R * δn) * viscousWeight x by ring]
    rw [intervalIntegral.integral_add ((hI_cont.intervalIntegrable_of_Icc hT).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hint_mono
    linarith [show (T - t₀) * (2 * R * δn * ∫ x, viscousWeight x) = err n by
      simp only [err, δn, r]; field_simp [(hr_pos n).ne']]
  have hlhs_tendsto : Tendsto (fun n : ℕ ↦ ∫ x, |w T x - u T x| * ψ n x) atTop
      (𝓝 (∫ x, |w T x - u T x| * viscousWeight x)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |w T x - u T x| * viscousWeight x)
      (fun n ↦ ((((hw.contDiff_slice hT_pos).continuous.sub
        (hu.contDiff_slice hT_pos).continuous).abs).mul (hψ_cd n).continuous).aestronglyMeasurable)
      (integrable_weighted_diff hR hu hw hT_pos (hu_bdd T ⟨hT_pos, le_rfl⟩)
        (hw_bdd T ⟨hT_pos, le_rfl⟩))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hψ_nn n x))]
        exact mul_le_mul_of_nonneg_left (hψ_le_w n x) (abs_nonneg _))
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |x|)] with n hn
        have hmem : x / ((n : ℝ) + 1) ∈ Metric.closedBall (0 : ℝ) b.rIn := by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos (hr_pos n),
            div_le_iff₀ (hr_pos n)]
          simpa [b] using (show |x| ≤ (n : ℝ) + 1 by
            linarith [(Nat.le_ceil |x|).trans (Nat.cast_le.mpr hn)])
        simp only [ψ, b.one_of_mem_closedBall hmem, mul_one])
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    simpa [err] using ((((tendsto_one_div_nat_add_one.const_mul ((2 * ε + L) * M1)).add
      ((tendsto_one_div_nat_add_one.pow 2).const_mul (ε * M2))).mul_const
      (∫ x, viscousWeight x)).const_mul ((T - t₀) * (2 * R)))
  exact le_of_tendsto_of_tendsto hlhs_tendsto (by simpa using tendsto_const_nhds.add herr_tendsto)
    (Eventually.of_forall hstep_n)

private lemma tendsto_weighted_integral_zero {f : ℝ → ℝ} {ε R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T)
    {u₀ w₀ : ℝ → ℝ} {u w : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w)
    (hu_bdd : ∀ s ∈ Set.Ioc 0 T, ∀ x : ℝ, |u s x| ≤ R)
    (hw_bdd : ∀ s ∈ Set.Ioc 0 T, ∀ x : ℝ, |w s x| ≤ R)
    (h0_int : Integrable (fun x ↦ |w₀ x - u₀ x| * viscousWeight x) volume) :
    Tendsto (fun t ↦ ∫ x, |w t x - u t x| * viscousWeight x) (𝓝[>] 0)
      (𝓝 (∫ x, |w₀ x - u₀ x| * viscousWeight x)) := by
  let tailFun : ℝ → ℝ := fun x ↦ (2 * R) * viscousWeight x + |w₀ x - u₀ x| * viscousWeight x
  have htail_int : Integrable tailFun volume :=
    (integrable_viscousWeight.const_mul (2 * R)).add h0_int
  rw [Metric.tendsto_nhds]; intro δ hδ
  have htail_lim : Tendsto (fun N : ℕ ↦ ∫ x in (Set.Icc (-(N : ℝ)) N)ᶜ, tailFun x) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence tailFun
      (fun N ↦ htail_int.aestronglyMeasurable.indicator measurableSet_Icc.compl) htail_int
      (fun N ↦ Eventually.of_forall fun x ↦ by
        have htnn : 0 ≤ tailFun x :=
          add_nonneg (mul_nonneg (by positivity) (viscousWeight_pos x).le)
            (mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le)
        by_cases hx : x ∈ (Set.Icc (-(N : ℝ)) N)ᶜ
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg htnn]
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact htnn)
      (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |x|)] with N hN
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr
          (abs_le.mp ((Nat.le_ceil |x|).trans (Nat.cast_le.mpr hN))))])
    rw [integral_zero] at h0; exact h0.congr fun N ↦ integral_indicator measurableSet_Icc.compl
  obtain ⟨N, hN⟩ := (htail_lim.eventually (Iio_mem_nhds (half_pos hδ))).exists
  let K : Set ℝ := Set.Icc (-(N : ℝ)) N
  have hsum_lim : Tendsto (fun t ↦ (∫ x in K, |w t x - w₀ x|) + ∫ x in K, |u t x - u₀ x|)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_setIntegral_abs_sub_zero_of_viscous hw isCompact_Icc).add
      (tendsto_setIntegral_abs_sub_zero_of_viscous hu isCompact_Icc)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT),
    hsum_lim.eventually (Iio_mem_nhds (half_pos hδ))] with t (ht : 0 < t) (htT : t < T) htsum
  have ht_int := integrable_weighted_diff hR hu hw ht
    (hu_bdd t ⟨ht, htT.le⟩) (hw_bdd t ⟨ht, htT.le⟩)
  have hdiff_int : Integrable (fun x ↦ |w t x - u t x| * viscousWeight x -
      |w₀ x - u₀ x| * viscousWeight x) volume := ht_int.sub h0_int
  rw [Real.dist_eq, ← integral_sub ht_int h0_int,
    ← integral_add_compl (measurableSet_Icc (a := -(N : ℝ)) (b := N)) hdiff_int]
  have hw_int := integrableOn_abs_sub_init hw (isCompact_Icc (a := -(N : ℝ)) (b := N)) ht
  have hu_int := integrableOn_abs_sub_init hu (isCompact_Icc (a := -(N : ℝ)) (b := N)) ht
  have hK_bd : |∫ x in K, (|w t x - u t x| * viscousWeight x - |w₀ x - u₀ x| * viscousWeight x)| ≤
      (∫ x in K, |w t x - w₀ x|) + ∫ x in K, |u t x - u₀ x| := by
    rw [← integral_add hw_int hu_int]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on hdiff_int.integrableOn.norm
      (hw_int.add hu_int) measurableSet_Icc fun x _ ↦ ?_)
    rw [← sub_mul, abs_mul, abs_of_pos (viscousWeight_pos x)]
    calc |(|w t x - u t x| - |w₀ x - u₀ x|)| * viscousWeight x
        ≤ |(|w t x - u t x| - |w₀ x - u₀ x|)| * 1 :=
          mul_le_mul_of_nonneg_left (viscousWeight_le_one x) (abs_nonneg _)
      _ ≤ |(w t x - u t x) - (w₀ x - u₀ x)| := by simpa using abs_abs_sub_abs_le _ _
      _ = |(w t x - w₀ x) - (u t x - u₀ x)| := by ring_nf
      _ ≤ |w t x - w₀ x| + |u t x - u₀ x| := abs_sub _ _
  have hKc_bd : |∫ x in Kᶜ, (|w t x - u t x| * viscousWeight x - |w₀ x - u₀ x| * viscousWeight x)| ≤
      ∫ x in Kᶜ, tailFun x := abs_integral_le_integral_abs.trans (setIntegral_mono_on
    hdiff_int.integrableOn.norm htail_int.integrableOn measurableSet_Icc.compl fun x _ ↦ by
      have hvle : |w t x - u t x| ≤ 2 * R := by
        linarith [abs_sub (w t x) (u t x), hw_bdd t ⟨ht, htT.le⟩ x, hu_bdd t ⟨ht, htT.le⟩ x]
      calc |(|w t x - u t x| * viscousWeight x - |w₀ x - u₀ x| * viscousWeight x)|
          ≤ |w t x - u t x| * viscousWeight x + |w₀ x - u₀ x| * viscousWeight x := by
            simpa [abs_of_nonneg (mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le)]
              using abs_sub (|w t x - u t x| * viscousWeight x) (|w₀ x - u₀ x| * viscousWeight x)
        _ ≤ tailFun x :=
            add_le_add_left (mul_le_mul_of_nonneg_right hvle (viscousWeight_pos x).le) _)
  linarith [abs_add_le
    (∫ x in K, (|w t x - u t x| * viscousWeight x - |w₀ x - u₀ x| * viscousWeight x))
    (∫ x in Kᶜ, (|w t x - u t x| * viscousWeight x - |w₀ x - u₀ x| * viscousWeight x))]

private lemma gronwall_of_integral_le {I : ℝ → ℝ} {I₀ K T : ℝ} (hK : 0 < K) (hT : 0 < T)
    (hI_cont : ContinuousOn I (Set.Icc 0 T))
    (hI_le : ∀ t ∈ Set.Icc 0 T, I t ≤ I₀ + K * ∫ s in (0 : ℝ)..t, I s) :
    I T ≤ Real.exp (K * T) * I₀ := by
  let J : ℝ → ℝ := fun s ↦ I (max 0 (min T s))
  have hJ_cont : Continuous J := hI_cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hJ_eq : ∀ s ∈ Set.Icc 0 T, J s = I s := fun s hs ↦ by
    simp [J, min_eq_right hs.2, max_eq_right hs.1]
  have hG_eq : ∀ t ∈ Set.Icc 0 T, ∫ s in (0 : ℝ)..t, J s = ∫ s in (0 : ℝ)..t, I s := fun t ht ↦
    intervalIntegral.integral_congr fun s hs ↦
      hJ_eq s ⟨(Set.uIcc_of_le ht.1 ▸ hs).1, (Set.uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, J s
  let H : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * (G t + I₀ / K)
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (Real.exp (-K * t) * (J t - K * G t - I₀)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -K * s) (-K) t :=
      ((hasDerivAt_id t).const_mul (-K)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t :=
      hlin.exp.congr_deriv (by ring)
    have hsum : HasDerivAt (fun s : ℝ ↦ G s + I₀ / K) (J t) t :=
      ((intervalIntegral.integral_hasDerivAt_right (hJ_cont.intervalIntegrable 0 t)
        hJ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hJ_cont.continuousAt).add
        (hasDerivAt_const t (I₀ / K))).congr_deriv (by ring)
    exact (hexp.mul hsum).congr_deriv (by field_simp [hK.ne']; ring)
  have hH_anti : AntitoneOn H (Set.Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun t _ ↦ (hH_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hH_deriv t).differentiableAt.differentiableWithinAt) (by
      rw [interior_Icc]; intro t ht; rw [(hH_deriv t).deriv]
      have hmem : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have hle := hI_le t hmem; rw [← hG_eq t hmem, ← hJ_eq t hmem] at hle
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
  have hmul := mul_le_mul_of_nonneg_left
    (by simpa [H, G] using hH_anti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le : H T ≤ I₀ / K)
    (mul_nonneg hK.le (Real.exp_pos (K * T)).le)
  have hexp_mul : Real.exp (K * T) * Real.exp (-K * T) = 1 := by rw [← Real.exp_add]; simp
  have hsimp1 : K * Real.exp (K * T) * H T = I₀ + K * G T := by
    calc K * Real.exp (K * T) * (Real.exp (-K * T) * (G T + I₀ / K))
        = (Real.exp (K * T) * Real.exp (-K * T)) * (K * (G T + I₀ / K)) := by ring
      _ = I₀ + K * G T := by rw [hexp_mul]; field_simp [hK.ne']; ring
  rw [hsimp1, show K * Real.exp (K * T) * (I₀ / K) = Real.exp (K * T) * I₀ by field_simp [hK.ne'],
    show G T = ∫ s in (0 : ℝ)..T, I s from hG_eq T ⟨hT.le, le_rfl⟩] at hmul
  exact (hI_le T ⟨hT.le, le_rfl⟩).trans hmul

private lemma integral_abs_sub_viscousWeight_le_of_integrable {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {ε R L : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc (-R) R, |deriv f s| ≤ L)
    {u₀ w₀ : ℝ → ℝ} {u w : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w) {t : ℝ} (ht : 0 < t)
    (hu_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ x : ℝ, |u s x| ≤ R)
    (hw_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ x : ℝ, |w s x| ≤ R)
    (h0_int : Integrable (fun x ↦ |w₀ x - u₀ x| * viscousWeight x) volume) :
    ∫ x, |w t x - u t x| * viscousWeight x ≤
      Real.exp ((2 * ε + L) * t) * ∫ x, |w₀ x - u₀ x| * viscousWeight x := by
  let I₀ : ℝ := ∫ x, |w₀ x - u₀ x| * viscousWeight x
  let I : ℝ → ℝ := fun s ↦ if s = 0 then I₀ else ∫ x, |w s x - u s x| * viscousWeight x
  have hI_pos_eq : ∀ s > 0, I s = ∫ x, |w s x - u s x| * viscousWeight x := fun s hs ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hs.ne'
  have hI_lim0 := tendsto_weighted_integral_zero hR ht hu hw hu_bdd hw_bdd h0_int
  have hI_cont : ContinuousOn I (Set.Icc 0 t) := fun s hs ↦ by
    by_cases hs0 : s = 0
    · subst hs0
      rw [ContinuousWithinAt, show I 0 = I₀ from ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ; obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hI_lim0 δ hδ
      refine ⟨r, hr_pos, fun y hy hyd ↦ ?_⟩
      by_cases hy0 : y = 0
      · subst hy0; simpa [I] using hδ
      · rw [hI_pos_eq y (lt_of_le_of_ne hy.1 (Ne.symm hy0))]
        exact hr (lt_of_le_of_ne hy.1 (Ne.symm hy0)) hyd
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hcw := continuousOn_weighted_diff hR hu hw hu_bdd hw_bdd s ⟨hs_pos, hs.2⟩
      refine ((hcw.congr fun r hr ↦ hI_pos_eq r hr.1)
        (hI_pos_eq s hs_pos)).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨Set.Ioi 0, isOpen_Ioi, hs_pos, fun r hr ↦ ⟨hr.1, hr.2.2⟩⟩
  have hI_le : ∀ s ∈ Set.Icc 0 t, I s ≤ I₀ + (2 * ε + L) * ∫ r in (0 : ℝ)..s, I r := fun s hs ↦ by
    by_cases hs0 : s = 0
    · subst hs0; simp [I]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0); rw [hI_pos_eq s hs_pos]
      have hI_int_s : IntervalIntegrable I volume 0 s :=
        (hI_cont.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs_pos.le
      have hIio_mem : Set.Iio s ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs_pos)
      have hprim_lim : Tendsto (fun t₀ ↦ ∫ r in t₀..s, I r) (𝓝[>] 0)
          (𝓝 (∫ r in (0 : ℝ)..s, I r)) := by
        have hc0' : Tendsto (fun t₀ ↦ ∫ r in (0 : ℝ)..t₀, I r) (𝓝[>] 0) (𝓝 0) := by
          have h := (intervalIntegral.continuousOn_primitive_interval' hI_int_s
            Set.left_mem_uIcc 0 Set.left_mem_uIcc).tendsto
          rw [intervalIntegral.integral_same] at h; refine h.mono_left (nhdsWithin_le_iff.mpr ?_)
          filter_upwards [self_mem_nhdsWithin, hIio_mem] with r (hr1 : 0 < r) (hr2 : r < s)
          rw [Set.uIcc_of_le hs_pos.le]; exact ⟨hr1.le, hr2.le⟩
        refine (by simpa using tendsto_const_nhds.sub hc0' :
          Tendsto (fun t₀ ↦ (∫ r in (0 : ℝ)..s, I r) - ∫ r in (0 : ℝ)..t₀, I r)
            (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..s, I r))).congr' ?_
        filter_upwards [self_mem_nhdsWithin, hIio_mem] with t₀ (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < s)
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hI_int_s.mono_set (by rw [Set.uIcc_of_le ht₀_pos.le, Set.uIcc_of_le hs_pos.le]
                                 exact Set.Icc_subset_Icc_right ht₀_lt.le))
          (hI_int_s.mono_set (by rw [Set.uIcc_of_le ht₀_lt.le, Set.uIcc_of_le hs_pos.le]
                                 exact Set.Icc_subset_Icc_left ht₀_pos.le))
        linarith
      refine ge_of_tendsto (hI_lim0.add (hprim_lim.const_mul (2 * ε + L))) ?_
      filter_upwards [self_mem_nhdsWithin, hIio_mem] with t₀ (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < s)
      rw [intervalIntegral.integral_congr fun r hr ↦
        hI_pos_eq r (lt_of_lt_of_le ht₀_pos (Set.uIcc_of_le ht₀_lt.le ▸ hr).1)]
      exact weighted_integral_le_of_pos hf hε hR hL hLip hu hw ht₀_pos ht₀_lt.le
        (fun r hr ↦ hu_bdd r ⟨hr.1, hr.2.trans hs.2⟩) (fun r hr ↦ hw_bdd r ⟨hr.1, hr.2.trans hs.2⟩)
  have hgron := gronwall_of_integral_le (by linarith) ht hI_cont hI_le
  rwa [hI_pos_eq t ht] at hgron

/-- Weighted $L^1$ Grönwall stability on a finite time strip `(0, t]` for classical solutions of
the scalar viscous conservation law $\partial_t u + \partial_x f(u) = \varepsilon \partial_{xx} u$
that are uniformly bounded on `(0, t] × ℝ`. -/
theorem integral_abs_sub_viscousWeight_le_on_Ioc
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε R L : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc (-R) R, |deriv f s| ≤ L)
    {u₀ w₀ : ℝ → ℝ} {u w : ℝ → ℝ → ℝ}
    (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w)
    {t : ℝ} (ht : 0 < t)
    (hu_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ x : ℝ, |u s x| ≤ R)
    (hw_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ x : ℝ, |w s x| ≤ R)
    (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ R) (hw₀_bdd : ∀ᵐ x ∂volume, |w₀ x| ≤ R) :
    ∫ x, |w t x - u t x| * viscousWeight x ≤
      Real.exp ((2 * ε + L) * t) * ∫ x, |w₀ x - u₀ x| * viscousWeight x := by
  refine integral_abs_sub_viscousWeight_le_of_integrable hf hε hR hL hLip hu hw ht hu_bdd hw_bdd ?_
  refine (integrable_viscousWeight.const_mul (2 * R)).mono
    ((((isViscousConservationSolutionOn_locallyIntegrable hw).aestronglyMeasurable.sub
      (isViscousConservationSolutionOn_locallyIntegrable hu).aestronglyMeasurable).norm).mul
      contDiff_viscousWeight.continuous.aestronglyMeasurable) ?_
  filter_upwards [hw₀_bdd, hu₀_bdd] with x hwx hux
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le),
    Real.norm_of_nonneg (mul_nonneg (by positivity) (viscousWeight_pos x).le)]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_sub (w₀ x) (u₀ x)]) (viscousWeight_pos x).le

/-- Weighted $L^1$ Grönwall stability for uniformly bounded classical solutions of the scalar
viscous conservation law $\partial_t u + \partial_x f(u) = \varepsilon \partial_{xx} u$. -/
theorem integral_abs_sub_viscousWeight_le
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε R L : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc (-R) R, |deriv f s| ≤ L)
    {u₀ w₀ : ℝ → ℝ} {u w : ℝ → ℝ → ℝ}
    (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε w₀ w)
    (hu_bdd : ∀ t > 0, ∀ x : ℝ, |u t x| ≤ R) (hw_bdd : ∀ t > 0, ∀ x : ℝ, |w t x| ≤ R)
    (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ R) (hw₀_bdd : ∀ᵐ x ∂volume, |w₀ x| ≤ R)
    {t : ℝ} (ht : 0 < t) :
    ∫ x, |w t x - u t x| * viscousWeight x ≤
      Real.exp ((2 * ε + L) * t) * ∫ x, |w₀ x - u₀ x| * viscousWeight x :=
  integral_abs_sub_viscousWeight_le_on_Ioc hf hε hR hL hLip hu hw ht
    (fun s hs ↦ hu_bdd s hs.1) (fun s hs ↦ hw_bdd s hs.1) hu₀_bdd hw₀_bdd

/-- Uniqueness of uniformly bounded classical solutions of the scalar viscous conservation law
sharing the same initial datum $u_0$. -/
theorem viscousConservationSolutionOn_unique_of_bdd
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε : ℝ} {u₀ : ℝ → ℝ} {u w : ℝ → ℝ → ℝ}
    (hu : IsViscousConservationSolutionOn f ε u₀ u)
    (hw : IsViscousConservationSolutionOn f ε u₀ w)
    (hu_bdd : ∃ C₁ : ℝ, ∀ t > 0, ∀ x : ℝ, |u t x| ≤ C₁)
    (hw_bdd : ∃ C₂ : ℝ, ∀ t > 0, ∀ x : ℝ, |w t x| ≤ C₂) :
    ∀ t > 0, ∀ x : ℝ, w t x = u t x := by
  obtain ⟨C₁, hC₁⟩ := hu_bdd; obtain ⟨C₂, hC₂⟩ := hw_bdd
  set R : ℝ := max 0 (max C₁ C₂); have hR : 0 ≤ R := le_max_left _ _
  have huR : ∀ t > 0, ∀ x : ℝ, |u t x| ≤ R := fun t ht x ↦
    (hC₁ t ht x).trans ((le_max_left C₁ C₂).trans (le_max_right 0 _))
  have hwR : ∀ t > 0, ∀ x : ℝ, |w t x| ≤ R := fun t ht x ↦
    (hC₂ t ht x).trans ((le_max_right C₁ C₂).trans (le_max_right 0 _))
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  have hLip : ∀ s ∈ Set.Icc (-R) R, |deriv f s| ≤ max 0 L₀ := fun s hs ↦
    (by simpa [Real.norm_eq_abs] using hL₀ s hs : |deriv f s| ≤ L₀).trans (le_max_right _ _)
  intro t ht
  have hle := integral_abs_sub_viscousWeight_le_of_integrable hf hu.epsilon_pos hR (le_max_left _ _)
    hLip hu hw ht (fun s hs ↦ huR s hs.1) (fun s hs ↦ hwR s hs.1) (by simp)
  simp only [sub_self, abs_zero, zero_mul, integral_zero, mul_zero] at hle
  have hnn : ∀ x, 0 ≤ |w t x - u t x| * viscousWeight x := fun x ↦
    mul_nonneg (abs_nonneg _) (viscousWeight_pos x).le
  have heq := Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg hnn
      (integrable_weighted_diff hR hu hw ht (huR t ht) (hwR t ht))).mp
        (le_antisymm hle (integral_nonneg hnn)))
    ((((hw.contDiff_slice ht).continuous.sub (hu.contDiff_slice ht).continuous).abs).mul
      contDiff_viscousWeight.continuous) continuous_const
  exact fun x ↦ sub_eq_zero.mp (abs_eq_zero.mp
    ((mul_eq_zero.mp (congr_fun heq x)).resolve_right (viscousWeight_pos x).ne'))

end WeightedStabilityAndUniqueness

/-! ### Section 4: Viscosity Rescaling Equivalence -/

section ViscosityRescaling

private lemma deriv_comp_div_const_uncond (g : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) :
    deriv (fun y ↦ g (y / ε)) x = ε⁻¹ * deriv g (x / ε) := by
  by_cases hd : DifferentiableAt ℝ g (x / ε)
  · have hdiv : HasDerivAt (fun y : ℝ ↦ y / ε) ε⁻¹ x :=
      ((hasDerivAt_id x).div_const ε).congr_deriv (one_div ε)
    have hcomp : HasDerivAt (fun y ↦ g (y / ε)) (deriv g (x / ε) * ε⁻¹) x :=
      hd.hasDerivAt.comp x hdiv
    rw [hcomp.deriv]; ring
  · have hnd : ¬ DifferentiableAt ℝ (fun y ↦ g (y / ε)) x := fun h ↦ by
      have hback := (show DifferentiableAt ℝ (fun y ↦ g (y / ε)) (ε * (x / ε)) by
        rwa [mul_div_cancel₀ x hε]).comp (x / ε) (differentiableAt_id.const_mul ε)
      rw [show ((fun y ↦ g (y / ε)) ∘ fun y ↦ ε * y) = g from
        funext fun y ↦ by simp [mul_div_cancel_left₀ y hε]] at hback; exact hd hback
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, mul_zero]

private lemma map_volume_div_const {ε : ℝ} (hε : 0 < ε) :
    Measure.map (fun x : ℝ ↦ x / ε) volume = ENNReal.ofReal ε • volume := by
  have hm : Measurable (fun x : ℝ ↦ x / ε) := measurable_id.div_const ε; ext s hs
  rw [Measure.map_apply hm hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    show (fun x : ℝ ↦ x / ε) ⁻¹' s = (fun x : ℝ ↦ ε⁻¹ * x) ⁻¹' s from
      Set.ext fun x ↦ by simp [div_eq_inv_mul],
    Real.volume_preimage_mul_left (inv_ne_zero hε.ne'), inv_inv, abs_of_pos hε]

/-- Parabolic viscosity rescaling from unit viscosity $\varepsilon = 1$ to arbitrary
$\varepsilon > 0$: if $v$ solves $\partial_t v + \partial_x f(v) = \partial_{xx} v$ with initial
datum $y \mapsto u_0(\varepsilon y)$, then $(t, x) \mapsto v(t / \varepsilon, x / \varepsilon)$
solves $\partial_t u + \partial_x f(u) = \varepsilon \partial_{xx} u$ with initial datum $u_0$. -/
theorem isViscousConservationSolutionOn_rescale_of_one
    {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {u₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsViscousConservationSolutionOn f 1 (fun y ↦ u₀ (ε * y)) v) :
    IsViscousConservationSolutionOn f ε u₀ (fun t x ↦ v (t / ε) (x / ε)) := by
  have hm : Measurable (fun x : ℝ ↦ x / ε) := measurable_id.div_const ε
  have hmap := map_volume_div_const hε
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ x / ε) volume volume :=
    ⟨hm.aemeasurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  refine ⟨hε, hv.contDiffOn.comp
      ((contDiff_fst.div_const ε).prodMk (contDiff_snd.div_const ε)).contDiffOn
      fun p hp ↦ ⟨div_pos hp.1 hε, trivial⟩,
    by filter_upwards [hqmp.ae hv.ae_eq_zero] with x hx
       simpa [zero_div, mul_div_cancel₀ _ hε.ne'] using hx, ?_, ?_⟩
  · intro K hK; let K' : Set ℝ := (fun x : ℝ ↦ x / ε) '' K
    have hK'_cpt : IsCompact K' := hK.image (continuous_id.div_const ε)
    have hv₀_meas := (isViscousConservationSolutionOn_locallyIntegrable hv).aestronglyMeasurable
    have hu₀_meas : AEStronglyMeasurable u₀ volume :=
      (hv₀_meas.comp_quasiMeasurePreserving hqmp).congr
        (Eventually.of_forall fun x ↦ by simp [mul_div_cancel₀ _ hε.ne'])
    have hdiv : Tendsto (fun t : ℝ ↦ t / ε) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [zero_div] using ((continuous_id.div_const ε).continuousAt (x := (0 : ℝ))).tendsto
            |>.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact div_pos ht hε⟩
    have htend : Tendsto (fun t ↦ ENNReal.ofReal ε *
        eLpNorm (fun y ↦ v (t / ε) y - u₀ (ε * y)) 1 (volume.restrict K')) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ((hv.tendsto_zero hK'_cpt).comp hdiv)
        (Or.inr ENNReal.ofReal_ne_top)
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmeas_l : AEStronglyMeasurable (fun x ↦ v (t / ε) (x / ε) - u₀ x) (volume.restrict K) :=
      (((hv.contDiff_slice (div_pos ht hε)).continuous.comp
        (continuous_id.div_const ε)).aestronglyMeasurable.sub hu₀_meas).restrict
    have hmeas_r : AEStronglyMeasurable (fun y ↦ v (t / ε) y - u₀ (ε * y)) (volume.restrict K') :=
      ((hv.contDiff_slice (div_pos ht hε)).continuous.aestronglyMeasurable.sub hv₀_meas).restrict
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas_l, eLpNorm_one_eq_lintegral_eNorm hmeas_r]
    have hpreK : (fun x : ℝ ↦ x / ε) ⁻¹' K' = K := Set.ext fun x ↦
      ⟨fun ⟨y, hyK, hyx⟩ ↦ by
        have : y = x := by simpa [mul_div_cancel₀ _ hε.ne'] using congr_arg (fun z ↦ ε * z) hyx
        rwa [← this], fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hset_l : ∫⁻ x in K, ‖v (t / ε) (x / ε) - u₀ x‖ₑ =
        ∫⁻ x, K'.indicator (fun y ↦ ‖v (t / ε) y - u₀ (ε * y)‖ₑ) (x / ε) := by
      rw [← lintegral_indicator hK.measurableSet]; congr 1; ext x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x / ε ∈ K' from ⟨x, hx, rfl⟩),
          mul_div_cancel₀ _ hε.ne']
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h ↦ hx (by rwa [← hpreK])]
    have hae_m : AEMeasurable (K'.indicator (fun y ↦ ‖v (t / ε) y - u₀ (ε * y)‖ₑ))
        (Measure.map (fun x : ℝ ↦ x / ε) volume) := by
      rw [hmap]
      exact ((aemeasurable_indicator_iff hK'_cpt.measurableSet).mpr hmeas_r.eNorm).mono_ac
        Measure.smul_absolutelyContinuous
    rw [hset_l, (lintegral_map' hae_m hm.aemeasurable).symm, hmap, lintegral_smul_measure,
      smul_eq_mul, lintegral_indicator hK'_cpt.measurableSet]
  · intro t ht x
    have hd2 : deriv (deriv (fun y ↦ v (t / ε) (y / ε))) x =
        ε⁻¹ * (ε⁻¹ * deriv (deriv (v (t / ε))) (x / ε)) := by
      rw [show deriv (fun y ↦ v (t / ε) (y / ε)) = fun y ↦ ε⁻¹ * deriv (v (t / ε)) (y / ε) from
          funext fun y ↦ deriv_comp_div_const_uncond (v (t / ε)) hε.ne' y,
        deriv_const_mul_field, deriv_comp_div_const_uncond (deriv (v (t / ε))) hε.ne' x]
    have hpde := hv.pde_eq (div_pos ht hε) (x / ε); simp only [one_smul] at hpde
    rw [deriv_comp_div_const_uncond (fun s ↦ v s (x / ε)) hε.ne' t,
      deriv_comp_div_const_uncond (fun y ↦ f (v (t / ε) y)) hε.ne' x, hd2, smul_eq_mul, ← mul_add,
      hpde]; field_simp [hε.ne']

/-- Preservation of the lower one-sided Oleĭnik bound under parabolic viscosity rescaling
$x \mapsto v(t / \varepsilon, x / \varepsilon)$. -/
theorem hasLowerOleinikBound_rescale {c ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) {v : ℝ → ℝ → ℝ}
    (hv : HasLowerOleinikBound (1 / (c * (t / ε))) (v (t / ε)) 0) :
    HasLowerOleinikBound (1 / (c * t)) (fun x ↦ v (t / ε) (x / ε)) 0 := fun x₁ x₂ hx ↦ by
  have hle := hv (x₁ / ε) (x₂ / ε) (div_lt_div_of_pos_right hx hε)
  have : 1 / (c * (t / ε)) * (x₂ / ε - x₁ / ε) = 1 / (c * t) * (x₂ - x₁) := by
    by_cases hc : c = 0
    · simp [hc]
    · field_simp [hc, hε.ne', ht.ne']
  linarith

end ViscosityRescaling

/-! ### Section 5: Viscous Kružkov Entropy Inequalities -/

section ViscousKruzkovEntropy

/-- Spatial-weight initial-trace inequality for a bounded classical viscous solution against any
constant state $k$ with $|k| \le M$ and non-negative $C^2_c$ weight $\psi$. -/
theorem integral_abs_sub_const_viscous_le
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε M L : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc (-M) M, |deriv f s| ≤ L)
    {u₀ : ℝ → ℝ} {uε : ℝ → ℝ → ℝ}
    (hu : IsViscousConservationSolutionOn f ε u₀ uε)
    (hu_bdd : ∀ t > 0, ∀ x : ℝ, |uε t x| ≤ M)
    {k : ℝ} (hk : |k| ≤ M)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) {t : ℝ} (ht : 0 < t) :
    ∫ x, |uε t x - k| * ψ x ≤
      (∫ x, |u₀ x - k| * ψ x) +
        t * (2 * M) * (L * (∫ x, |deriv ψ x|) + ε * (∫ x, |deriv (deriv ψ) x|)) := by
  have hk_sol := isViscousConservationSolutionOn_const f hε k
  have hk_bdd : ∀ s > 0, ∀ x : ℝ, |(fun _ _ : ℝ ↦ k) s x| ≤ M := fun _ _ _ ↦ hk
  have hψ'_cd := contDiff_deriv_of_two hψ_cd
  have hint_ψ' : Integrable (fun x ↦ |deriv ψ x|) volume :=
    hψ'_cd.continuous.abs.integrable_of_hasCompactSupport (hψ_cs.deriv.comp_left abs_zero)
  have hint_ψ'' : Integrable (fun x ↦ |deriv (deriv ψ) x|) volume :=
    (hψ'_cd.continuous_deriv le_rfl).abs.integrable_of_hasCompactSupport
      (hψ_cs.deriv.deriv.comp_left abs_zero)
  set C : ℝ := (2 * M) * (L * (∫ x, |deriv ψ x|) + ε * (∫ x, |deriv (deriv ψ) x|))
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg hL (integral_nonneg fun _ ↦ abs_nonneg _))
      (mul_nonneg hε.le (integral_nonneg fun _ ↦ abs_nonneg _)))
  obtain ⟨Mψ, hMψ_nn, hψ_le_Mψ⟩ := exists_abs_bound_of_compactSupport hψ_cd.continuous hψ_cs
  have hu₀k_int : Integrable (fun x ↦ |u₀ x - k| * ψ x) volume := by
    have hloc : IntegrableOn (fun x ↦ |u₀ x - k|) (tsupport ψ) volume :=
      (((isViscousConservationSolutionOn_locallyIntegrable hu).integrableOn_isCompact hψ_cs).sub
        (integrableOn_const (hs := hψ_cs.measure_lt_top.ne))).norm
    refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
      by_contra hnot; exact hx (by simp [eq_zero_of_notMem_tsupport hnot])).mp
      ((hloc.const_mul Mψ).mono
        (hloc.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hψ_nn x)),
      Real.norm_of_nonneg (mul_nonneg hMψ_nn (abs_nonneg _)), mul_comm Mψ]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hψ_le_Mψ x)) (abs_nonneg _)
  have hlim0 : Tendsto (fun t₀ ↦ ∫ x, |uε t₀ x - k| * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, |u₀ x - k| * ψ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_setIntegral_abs_sub_zero_of_viscous hu hψ_cs).const_mul Mψ)
    filter_upwards [self_mem_nhdsWithin] with t₀ (ht₀ : 0 < t₀)
    have hut0_int : Integrable (fun x ↦ |uε t₀ x - k| * ψ x) volume :=
      ((((hu.contDiff_slice ht₀).continuous.sub continuous_const).abs).mul
        hψ_cd.continuous).integrable_of_hasCompactSupport hψ_cs.mul_left
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, ← integral_sub hut0_int hu₀k_int,
      show ∫ x, (|uε t₀ x - k| * ψ x - |u₀ x - k| * ψ x) =
          ∫ x in tsupport ψ, (|uε t₀ x - k| * ψ x - |u₀ x - k| * ψ x) by
        rw [← integral_indicator (isClosed_tsupport ψ).measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
        by_cases hx : x ∈ tsupport ψ
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, eq_zero_of_notMem_tsupport hx]; ring,
      ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (hut0_int.sub hu₀k_int).integrableOn.norm
      ((integrableOn_abs_sub_init hu hψ_cs ht₀).const_mul Mψ)
      (isClosed_tsupport ψ).measurableSet fun x _ ↦ ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (hψ_nn x)]
    calc |(|uε t₀ x - k| - |u₀ x - k|)| * ψ x
        ≤ |(uε t₀ x - k) - (u₀ x - k)| * Mψ := mul_le_mul (abs_abs_sub_abs_le _ _)
          ((le_abs_self _).trans (hψ_le_Mψ x)) (hψ_nn x) (abs_nonneg _)
      _ = Mψ * |uε t₀ x - u₀ x| := by ring_nf
  refine ge_of_tendsto (hlim0.add tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
    with t₀ (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < t)
  have hmain := integral_abs_sub_mul_le_of_compactSupport hf hε hLip hk_sol hu ht₀_pos ht₀_lt.le
    (fun s hs ↦ hk_bdd s hs.1) (fun s hs ↦ hu_bdd s hs.1) hψ_cd hψ_cs hψ_nn
  have htime_le := intervalIntegral.integral_mono_on ht₀_lt.le
    (intervalIntegrable_abs_sub_deriv_comb hε hL hk_sol hu ht₀_pos ht₀_lt.le
      (fun s hs ↦ hk_bdd s hs.1) (fun s hs ↦ hu_bdd s hs.1) hψ_cd hψ_cs)
    (intervalIntegrable_const (c := C)) fun s hs ↦ by
    have hsp := lt_of_lt_of_le ht₀_pos hs.1
    have hle := integral_mono_add (integrable_abs_mul_deriv_comb (v := fun x ↦ uε s x - k)
        (ε := ε) (L := L) ((hu.contDiff_slice hsp).continuous.sub continuous_const) hψ_cd hψ_cs)
      ((hint_ψ''.const_mul ε).const_mul (2 * M)) ((hint_ψ'.const_mul L).const_mul (2 * M))
      fun x ↦ by
        have hv : |uε s x - k| ≤ 2 * M := by linarith [abs_sub (uε s x) k, hu_bdd s hsp x]
        linarith [mul_le_mul_of_nonneg_right hv
          (by positivity : (0 : ℝ) ≤ ε * |deriv (deriv ψ) x| + L * |deriv ψ x|)]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hle
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at htime_le
  linarith [mul_le_mul_of_nonneg_right (show t - t₀ ≤ t by linarith) hC_nn,
    show t * C = t * (2 * M) * (L * (∫ x, |deriv ψ x|) + ε * (∫ x, |deriv (deriv ψ) x|)) by
      simp only [C]; ring]

end ViscousKruzkovEntropy

end PaperLib.ConservationLaw
