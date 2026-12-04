module

public import PaperLib.Analysis.CompressibleNavierStokes.SmoothSlab
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall

/-!
# Analytical Tools for Smooth Slabs: Cutoffs, 1D Sobolev, Fubini, Grönwall, and Power Derivatives

This module provides reusable analytical lemmas for smooth bounded slab solutions on
$[t_0, t_1] \times \mathbb{R}$:

1. **Smooth end-state transition and spatial cutoff functions**: `transitionProfile` connecting
   asymptotic states $(a_-, a_+)$ on $[-1, 1]$ and `spatialCutoff R` supported on $[-2R, 2R]$ with
   uniform $O(1/R)$ gradient bounds.
2. **1D Sobolev / Agmon inequality and whole-line Fubini / Grönwall tools**: pointwise $L^\infty$
   control $f(x)^2 \le 2 \|f\|_{L^2} \|f'\|_{L^2}$, whole-line time-differentiation via Fubini
   (`integral_sub_eq_integral_time_deriv`), monotone-convergence passage from cutoffs to $L^2$, and
   both constant- and variable-coefficient integral Grönwall inequalities with dissipation.
3. **Uniform iterated-derivative bounds for real powers $v^p$**: quantitative $L^\infty$ and
   linear-in-derivatives bounds on $\partial_x^j(v^p)$ depending only on lower-order bounds.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff ENNReal

section ElementaryHelpers

/-- Elementary weighted Cauchy–Schwarz / Young inequality `2 x y ≤ ε x² + (1 / ε) y²`. -/
theorem two_mul_le_weighted_sq {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    2 * x * y ≤ ε * x ^ 2 + (1 / ε) * y ^ 2 := by
  have hsq : 0 ≤ (ε * x - y) ^ 2 := sq_nonneg _
  have hid : ε * (ε * x ^ 2 + (1 / ε) * y ^ 2 - 2 * x * y) = (ε * x - y) ^ 2 := by
    field_simp [hε.ne']; ring
  nlinarith

/-- Square of a compactly supported real function has compact support. -/
theorem hasCompactSupport_sq {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ f x ^ 2) := by
  have heq : (fun x ↦ f x ^ 2) = f * f := by ext x; simp [sq]
  rw [heq]
  exact hf.mul_left

end ElementaryHelpers

section TransitionAndCutoff

/-- Smooth transition profile interpolating monotonically from `a_minus` on `(-∞, -1]` to `a_plus`
on `[1, ∞)`. -/
@[expose] def transitionProfile (a_minus a_plus x : ℝ) : ℝ :=
  a_minus + (a_plus - a_minus) * Real.smoothTransition ((x + 1) / 2)

theorem contDiff_transitionProfile (a_minus a_plus : ℝ) :
    ContDiff ℝ ∞ (transitionProfile a_minus a_plus) := by
  unfold transitionProfile
  exact contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)))

theorem transitionProfile_of_le_neg_one (a_minus a_plus : ℝ) {x : ℝ} (hx : x ≤ -1) :
    transitionProfile a_minus a_plus x = a_minus := by
  unfold transitionProfile
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem transitionProfile_of_one_le (a_minus a_plus : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    transitionProfile a_minus a_plus x = a_plus := by
  unfold transitionProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  ring

theorem transitionProfile_mem_Icc (a_minus a_plus x : ℝ) :
    min a_minus a_plus ≤ transitionProfile a_minus a_plus x ∧
      transitionProfile a_minus a_plus x ≤ max a_minus a_plus := by
  unfold transitionProfile
  set s := Real.smoothTransition ((x + 1) / 2)
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  have h1 : a_minus + (a_plus - a_minus) * s = (1 - s) * a_minus + s * a_plus := by ring
  rw [h1]
  constructor
  · calc min a_minus a_plus
      _ = (1 - s) * min a_minus a_plus + s * min a_minus a_plus := by ring
      _ ≤ (1 - s) * a_minus + s * a_plus :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hs0)
  · calc (1 - s) * a_minus + s * a_plus
      _ ≤ (1 - s) * max a_minus a_plus + s * max a_minus a_plus :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hs0)
      _ = max a_minus a_plus := by ring

theorem abs_transitionProfile_le (a_minus a_plus x : ℝ) :
    |transitionProfile a_minus a_plus x| ≤ max |a_minus| |a_plus| := by
  have hm := transitionProfile_mem_Icc a_minus a_plus x
  refine abs_le.2 ⟨?_, ?_⟩
  · have h1 : -max |a_minus| |a_plus| ≤ a_minus := by
      linarith [neg_le_abs a_minus, le_max_left |a_minus| |a_plus|]
    have h2 : -max |a_minus| |a_plus| ≤ a_plus := by
      linarith [neg_le_abs a_plus, le_max_right |a_minus| |a_plus|]
    exact (le_min h1 h2).trans hm.1
  · have h1 : a_minus ≤ max |a_minus| |a_plus| :=
      (le_abs_self a_minus).trans (le_max_left _ _)
    have h2 : a_plus ≤ max |a_minus| |a_plus| :=
      (le_abs_self a_plus).trans (le_max_right _ _)
    exact hm.2.trans (max_le h1 h2)

theorem deriv_transitionProfile_eq_zero_of_lt_neg_one (a_minus a_plus : ℝ) {x : ℝ}
    (hx : x < -1) : deriv (transitionProfile a_minus a_plus) x = 0 := by
  have hev : transitionProfile a_minus a_plus =ᶠ[𝓝 x] fun _ ↦ a_minus := by
    filter_upwards [gt_mem_nhds hx] with y hy
    exact transitionProfile_of_le_neg_one a_minus a_plus hy.le
  rw [hev.deriv_eq, deriv_const]

theorem deriv_transitionProfile_eq_zero_of_one_lt (a_minus a_plus : ℝ) {x : ℝ}
    (hx : 1 < x) : deriv (transitionProfile a_minus a_plus) x = 0 := by
  have hev : transitionProfile a_minus a_plus =ᶠ[𝓝 x] fun _ ↦ a_plus := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact transitionProfile_of_one_le a_minus a_plus hy.le
  rw [hev.deriv_eq, deriv_const]

theorem deriv_transitionProfile_eq_zero_of_one_lt_abs (a_minus a_plus : ℝ) {x : ℝ}
    (hx : 1 < |x|) : deriv (transitionProfile a_minus a_plus) x = 0 := by
  rcases lt_abs.1 hx with h | h
  · exact deriv_transitionProfile_eq_zero_of_one_lt a_minus a_plus h
  · exact deriv_transitionProfile_eq_zero_of_lt_neg_one a_minus a_plus (by linarith)

theorem hasCompactSupport_deriv_transitionProfile (a_minus a_plus : ℝ) :
    HasCompactSupport (deriv (transitionProfile a_minus a_plus)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
    fun x hx ↦ ?_
  by_contra hnot
  have hgt : 1 < |x| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · exact lt_abs.2 (Or.inr (by linarith))
    · exact lt_abs.2 (Or.inl h)
  exact hx (deriv_transitionProfile_eq_zero_of_one_lt_abs a_minus a_plus hgt)

theorem exists_abs_deriv_transitionProfile_le (a_minus a_plus : ℝ) :
    ∃ M ≥ 0, ∀ x : ℝ, |deriv (transitionProfile a_minus a_plus) x| ≤ M := by
  have hcont : Continuous (deriv (transitionProfile a_minus a_plus)) :=
    ((contDiff_infty_iff_deriv.1 (contDiff_transitionProfile a_minus a_plus)).2).continuous
  obtain ⟨M, hM⟩ :=
    (hasCompactSupport_deriv_transitionProfile a_minus a_plus).exists_bound_of_continuous hcont
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  have hx := hM x
  rw [Real.norm_eq_abs] at hx
  exact hx.trans (le_max_left _ _)

theorem matchesHalfLineLp_two_transitionProfile (a_minus a_plus : ℝ) :
    MatchesHalfLineLp 2 a_minus a_plus (transitionProfile a_minus a_plus) := by
  have hcont : Continuous (transitionProfile a_minus a_plus) :=
    (contDiff_transitionProfile a_minus a_plus).continuous
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
      (f := fun x ↦ transitionProfile a_minus a_plus x - a_minus)
      (hcont.sub continuous_const).continuousOn
    have hfin : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 0)) :=
      ⟨by simp [Real.volume_Icc]⟩
    have hmem : MemLp (fun x ↦ transitionProfile a_minus a_plus x - a_minus) 2
        (volume.restrict (Icc (-1 : ℝ) 0)) :=
      MemLp.of_bound (hcont.sub continuous_const).aestronglyMeasurable M
        (ae_restrict_of_forall_mem measurableSet_Icc hM)
    rw [← memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet]
    have heq : (Iic (0 : ℝ)).indicator (fun x ↦ transitionProfile a_minus a_plus x - a_minus) =
        (Icc (-1 : ℝ) 0).indicator (fun x ↦ transitionProfile a_minus a_plus x - a_minus) := by
      ext x
      by_cases hx0 : x ≤ 0
      · by_cases hx1 : -1 ≤ x
        · simp [hx0, hx1]
        · have hle : x ≤ -1 := le_of_not_ge hx1
          simp [hx0, hx1, transitionProfile_of_le_neg_one a_minus a_plus hle]
      · simp [hx0]
    rw [heq, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    exact hmem
  · obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun x ↦ transitionProfile a_minus a_plus x - a_plus)
      (hcont.sub continuous_const).continuousOn
    have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    have hmem : MemLp (fun x ↦ transitionProfile a_minus a_plus x - a_plus) 2
        (volume.restrict (Icc (0 : ℝ) 1)) :=
      MemLp.of_bound (hcont.sub continuous_const).aestronglyMeasurable M
        (ae_restrict_of_forall_mem measurableSet_Icc hM)
    rw [← memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet]
    have heq : (Ici (0 : ℝ)).indicator (fun x ↦ transitionProfile a_minus a_plus x - a_plus) =
        (Icc (0 : ℝ) 1).indicator (fun x ↦ transitionProfile a_minus a_plus x - a_plus) := by
      ext x
      by_cases hx0 : 0 ≤ x
      · by_cases hx1 : x ≤ 1
        · simp [hx0, hx1]
        · have hge : 1 ≤ x := le_of_not_ge hx1
          simp [hx0, hx1, transitionProfile_of_one_le a_minus a_plus hge]
      · simp [hx0]
    rw [heq, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    exact hmem

theorem matchesHalfLineLp_two_iff_memLp_sub_transitionProfile {a_minus a_plus : ℝ} {f : ℝ → ℝ} :
    MatchesHalfLineLp 2 a_minus a_plus f ↔
      MemLp (fun x ↦ f x - transitionProfile a_minus a_plus x) 2 volume := by
  have ht := matchesHalfLineLp_two_transitionProfile a_minus a_plus
  constructor
  · intro hf
    exact memLp_sub_of_matchesHalfLineLp hf ht
  · intro hsub
    have hl : (fun x ↦ f x - a_minus) =
        (fun x ↦ f x - transitionProfile a_minus a_plus x) +
        (fun x ↦ transitionProfile a_minus a_plus x - a_minus) := by
      ext x; simp only [Pi.add_apply]; ring
    have hr : (fun x ↦ f x - a_plus) =
        (fun x ↦ f x - transitionProfile a_minus a_plus x) +
        (fun x ↦ transitionProfile a_minus a_plus x - a_plus) := by
      ext x; simp only [Pi.add_apply]; ring
    exact ⟨by rw [hl]; exact (hsub.restrict (Iic 0)).add ht.memLp_left,
      by rw [hr]; exact (hsub.restrict (Ici 0)).add ht.memLp_right⟩

/-- Smooth spatial cutoff `χ_R(x)` equal to `1` on `[-R, R]` and `0` outside `(-2R, 2R)`. -/
@[expose] def spatialCutoff (R x : ℝ) : ℝ :=
  Real.smoothTransition (2 - x / R) * Real.smoothTransition (2 + x / R)

theorem contDiff_spatialCutoff (R : ℝ) : ContDiff ℝ ∞ (spatialCutoff R) := by
  unfold spatialCutoff
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const R))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const R)))

theorem spatialCutoff_nonneg (R x : ℝ) : 0 ≤ spatialCutoff R x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem spatialCutoff_le_one (R x : ℝ) : spatialCutoff R x ≤ 1 := by
  unfold spatialCutoff
  calc Real.smoothTransition (2 - x / R) * Real.smoothTransition (2 + x / R)
    _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem spatialCutoff_eq_one_of_abs_le {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    spatialCutoff R x = 1 := by
  unfold spatialCutoff
  have hle : x ≤ R := (le_abs_self x).trans hx
  have hge : -R ≤ x := by linarith [(neg_le_abs x).trans hx]
  have h1 : 1 ≤ 2 - x / R := by
    have : x / R ≤ 1 := (div_le_one hR).2 hle
    linarith
  have h2 : 1 ≤ 2 + x / R := by
    have : -1 ≤ x / R := (le_div_iff₀ hR).2 (by linarith)
    linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

theorem spatialCutoff_eq_zero_of_two_mul_le_abs {R x : ℝ} (hR : 0 < R) (hx : 2 * R ≤ |x|) :
    spatialCutoff R x = 0 := by
  unfold spatialCutoff
  rcases le_abs.1 hx with h | h
  · have h1 : 2 - x / R ≤ 0 := by
      have : 2 ≤ x / R := (le_div_iff₀ hR).2 h
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
  · have h2 : 2 + x / R ≤ 0 := by
      have : x / R ≤ -2 := (div_le_iff₀ hR).2 (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

theorem hasCompactSupport_spatialCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (spatialCutoff R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(2 * R)) (b := 2 * R)) fun x hx ↦ ?_
  by_contra hnot
  have hge : 2 * R ≤ |x| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h | h
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl h.le)
  exact hx (spatialCutoff_eq_zero_of_two_mul_le_abs hR hge)

theorem exists_abs_deriv_spatialCutoff_le :
    ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → ∀ x : ℝ, |deriv (spatialCutoff R) x| ≤ C / R := by
  have hst_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hdst_cont : Continuous (deriv Real.smoothTransition) :=
    ((contDiff_infty_iff_deriv.1 hst_cd).2).continuous
  have hdst_zero : ∀ y : ℝ, y ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition y = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with h | h
    · have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [gt_mem_nhds h] with z hz
        exact Real.smoothTransition.zero_of_nonpos hz.le
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h] with z hz
        exact Real.smoothTransition.one_of_one_le hz.le
      rw [hev.deriv_eq, deriv_const]
  have hcs : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 1)) fun y hy ↦ by
      by_contra hnot; exact hy (hdst_zero y hnot)
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hdst_cont
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  refine ⟨2 * M', by positivity, fun {R} hR x ↦ ?_⟩
  have h1 : HasDerivAt (fun y ↦ Real.smoothTransition (2 - y / R))
      (deriv Real.smoothTransition (2 - x / R) * (-(1 / R))) x := by
    have ha : HasDerivAt (fun y ↦ 2 - y / R) (-(1 / R)) x := by
      have h := (hasDerivAt_const x (2 : ℝ)).fun_sub ((hasDerivAt_id x).div_const R)
      exact h.congr_deriv (by ring)
    exact (hst_cd.differentiable (by simp) _).hasDerivAt.comp x ha
  have h2 : HasDerivAt (fun y ↦ Real.smoothTransition (2 + y / R))
      (deriv Real.smoothTransition (2 + x / R) * (1 / R)) x := by
    have ha : HasDerivAt (fun y ↦ 2 + y / R) (1 / R) x := by
      have h := (hasDerivAt_const x (2 : ℝ)).fun_add ((hasDerivAt_id x).div_const R)
      exact h.congr_deriv (by ring)
    exact (hst_cd.differentiable (by simp) _).hasDerivAt.comp x ha
  have hprod : deriv (spatialCutoff R) x =
      (deriv Real.smoothTransition (2 - x / R) * (-(1 / R))) *
        Real.smoothTransition (2 + x / R) +
      Real.smoothTransition (2 - x / R) *
        (deriv Real.smoothTransition (2 + x / R) * (1 / R)) := (h1.fun_mul h2).deriv
  rw [hprod]
  have hb1 : |deriv Real.smoothTransition (2 - x / R)| ≤ M' := by
    have h := hM (2 - x / R); rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hb2 : |deriv Real.smoothTransition (2 + x / R)| ≤ M' := by
    have h := hM (2 + x / R); rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hs1 : |Real.smoothTransition (2 - x / R)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hs2 : |Real.smoothTransition (2 + x / R)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  calc |(deriv Real.smoothTransition (2 - x / R) * -(1 / R)) *
          Real.smoothTransition (2 + x / R) +
        Real.smoothTransition (2 - x / R) *
          (deriv Real.smoothTransition (2 + x / R) * (1 / R))|
    _ ≤ |(deriv Real.smoothTransition (2 - x / R) * -(1 / R)) *
          Real.smoothTransition (2 + x / R)| +
        |Real.smoothTransition (2 - x / R) *
          (deriv Real.smoothTransition (2 + x / R) * (1 / R))| := abs_add_le _ _
    _ = |deriv Real.smoothTransition (2 - x / R)| * (1 / R) *
          |Real.smoothTransition (2 + x / R)| +
        |Real.smoothTransition (2 - x / R)| *
          (|deriv Real.smoothTransition (2 + x / R)| * (1 / R)) := by
          simp only [abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hR)]
    _ ≤ M' * (1 / R) * 1 + 1 * (M' * (1 / R)) := by gcongr
    _ = 2 * M' / R := by ring

end TransitionAndCutoff

section SobolevAndFubiniTools

/-- Equivalence between `∫ f²` and `(eLpNorm f 2 volume).toReal²` for `f ∈ L²(ℝ)`. -/
theorem integral_sq_eq_eLpNorm_two_toReal_sq {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    (∫ x : ℝ, f x ^ 2) = (eLpNorm f 2 volume).toReal ^ 2 := by
  have hn := hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat] at hn
  have hnn : 0 ≤ ∫ x : ℝ, ‖f x‖ ^ (2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [hn, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
    ← Real.rpow_mul hnn]
  have hpow : (2 : ℝ)⁻¹ * (2 : ℕ) = 1 := by norm_num
  rw [hpow, Real.rpow_one]
  congr 1; ext x; simp [Real.norm_eq_abs]

/-- Quantitative `eLpNorm f 2 volume ≤ ENNReal.ofReal B` from `f ∈ L²` and `∫ f² ≤ B²`. -/
theorem eLpNorm_two_le_of_integral_sq_le {f : ℝ → ℝ} {B : ℝ} (hf : MemLp f 2 volume)
    (hB : 0 ≤ B) (hint : (∫ x : ℝ, f x ^ 2) ≤ B ^ 2) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : (eLpNorm f 2 volume).toReal ^ 2 ≤ B ^ 2 := by
    rw [← integral_sq_eq_eLpNorm_two_toReal_sq hf]; exact hint
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm f 2 volume)]

/-- Passage from uniform `spatialCutoff (n + 1)`-weighted $L^2$ bounds to whole-line
$L^2(\mathbb{R})$ membership and bound via monotone convergence. -/
theorem memLp_two_of_cutoff_integral_sq_le {f : ℝ → ℝ} {K : ℝ} (hf : Continuous f) (hK : 0 ≤ K)
    (hcut : ∀ n : ℕ, (∫ x : ℝ, spatialCutoff ((n : ℝ) + 1) x ^ 2 * f x ^ 2) ≤ K) :
    MemLp f 2 volume ∧ (∫ x : ℝ, f x ^ 2) ≤ K := by
  let S : ℕ → Set ℝ := fun n ↦ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hmono : Monotone fun n : ℕ ↦ (S n).indicator (fun x ↦ ENNReal.ofReal (f x ^ 2)) := by
    intro m n hmn x
    dsimp only
    by_cases hm : x ∈ S m
    · have hn : x ∈ S n := by
        have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
        exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hm]; exact bot_le
  have hsup : (fun x ↦ ENNReal.ofReal (f x ^ 2)) =
      fun x ↦ ⨆ n : ℕ, (S n).indicator (fun y ↦ ENNReal.ofReal (f y ^ 2)) x := by
    ext x
    refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ x)
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have hx : x ∈ S n := ⟨by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩
    exact le_iSup_of_le n (by rw [Set.indicator_of_mem hx])
  have hmeas : ∀ n : ℕ, Measurable ((S n).indicator (fun x ↦ ENNReal.ofReal (f x ^ 2))) :=
    fun n ↦ (ENNReal.continuous_ofReal.comp (hf.pow 2)).measurable.indicator measurableSet_Icc
  have hlint_le : (∫⁻ x : ℝ, ENNReal.ofReal (f x ^ 2)) ≤ ENNReal.ofReal K := by
    rw [hsup, lintegral_iSup hmeas hmono]
    refine iSup_le fun n ↦ ?_
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpt : ∀ x : ℝ, (S n).indicator (fun y ↦ ENNReal.ofReal (f y ^ 2)) x ≤
        ENNReal.ofReal (spatialCutoff ((n : ℝ) + 1) x ^ 2 * f x ^ 2) := fun x ↦ by
      by_cases hx : x ∈ S n
      · rw [Set.indicator_of_mem hx]
        have habs : |x| ≤ (n : ℝ) + 1 := abs_le.2 hx
        rw [spatialCutoff_eq_one_of_abs_le hR habs, one_pow, one_mul]
      · rw [Set.indicator_of_notMem hx]; exact bot_le
    refine (lintegral_mono hpt).trans ?_
    have hcont_c : Continuous (fun x ↦ spatialCutoff ((n : ℝ) + 1) x ^ 2 * f x ^ 2) :=
      ((contDiff_spatialCutoff _).continuous.pow 2).mul (hf.pow 2)
    have hcs_c : HasCompactSupport (fun x ↦ spatialCutoff ((n : ℝ) + 1) x ^ 2 * f x ^ 2) :=
      (hasCompactSupport_sq (hasCompactSupport_spatialCutoff hR)).mul_right
    have hint_c : Integrable (fun x ↦ spatialCutoff ((n : ℝ) + 1) x ^ 2 * f x ^ 2) volume :=
      hcont_c.integrable_of_hasCompactSupport hcs_c
    rw [← ofReal_integral_eq_lintegral_ofReal hint_c
      (Eventually.of_forall fun x ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hcut n)
  have hsnorm : eLpNorm f 2 volume < (⊤ : ℝ≥0∞) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hcast : (∫⁻ x : ℝ, ‖f x‖ₑ ^ (2 : ℝ)) = ∫⁻ x : ℝ, ENNReal.ofReal (f x ^ 2) := by
      congr 1; ext x
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hcast]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top).ne
  have hmem : MemLp f 2 volume := hsnorm
  refine ⟨hmem, ?_⟩
  have hint : Integrable (fun x ↦ f x ^ 2) volume := hmem.integrable_sq
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal hK] at hto
  exact hto

/-- **1D Sobolev / Agmon inequality**: for $f \in C^1(\mathbb{R})$ with $f, f' \in L^2(\mathbb{R})$,
every point satisfies $f(x)^2 \le 2 \|f\|_{L^2(\mathbb{R})} \|f'\|_{L^2(\mathbb{R})}$. -/
theorem abs_sq_le_two_mul_sqrt_integral_sq {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : MemLp f 2 volume) (hdf2 : MemLp (deriv f) 2 volume) (x : ℝ) :
    f x ^ 2 ≤ 2 * Real.sqrt (∫ y : ℝ, f y ^ 2) * Real.sqrt (∫ y : ℝ, deriv f y ^ 2) := by
  have hint_f : Integrable (fun y ↦ f y ^ 2) volume := hf2.integrable_sq
  have hint_df : Integrable (fun y ↦ deriv f y ^ 2) volume := hdf2.integrable_sq
  have hprod_int : Integrable (fun y ↦ |f y * deriv f y|) volume :=
    (hf2.integrable_mul hdf2).norm
  have hcs_bound : (∫ y : ℝ, |f y * deriv f y|) ≤
      Real.sqrt (∫ y : ℝ, f y ^ 2) * Real.sqrt (∫ y : ℝ, deriv f y ^ 2) := by
    have ha : 0 ≤ Real.sqrt (∫ y : ℝ, f y ^ 2) := Real.sqrt_nonneg _
    have hb : 0 ≤ Real.sqrt (∫ y : ℝ, deriv f y ^ 2) := Real.sqrt_nonneg _
    rcases ha.eq_or_lt with ha0 | ha_pos
    · have hf0 : (∫ y : ℝ, f y ^ 2) = 0 := by
        have hnn : 0 ≤ ∫ y : ℝ, f y ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        nlinarith [Real.sq_sqrt hnn]
      have hae : (fun y ↦ f y ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_f).1 hf0
      have hae0 : (fun y ↦ |f y * deriv f y|) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with y hy
        have hfy : f y = 0 := sq_eq_zero_iff.1 hy
        simp [hfy]
      rw [integral_congr_ae hae0, integral_zero, ← ha0, zero_mul]
    · rcases hb.eq_or_lt with hb0 | hb_pos
      · have hdf0 : (∫ y : ℝ, deriv f y ^ 2) = 0 := by
          have hnn : 0 ≤ ∫ y : ℝ, deriv f y ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
          nlinarith [Real.sq_sqrt hnn]
        have hae : (fun y ↦ deriv f y ^ 2) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_df).1 hdf0
        have hae0 : (fun y ↦ |f y * deriv f y|) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hae] with y hy
          have hdy : deriv f y = 0 := sq_eq_zero_iff.1 hy
          simp [hdy]
        rw [integral_congr_ae hae0, integral_zero, ← hb0, mul_zero]
      · set A := Real.sqrt (∫ y : ℝ, f y ^ 2)
        set B := Real.sqrt (∫ y : ℝ, deriv f y ^ 2)
        have hpt : ∀ y : ℝ, |f y * deriv f y| ≤
            (B / (2 * A)) * f y ^ 2 + (A / (2 * B)) * deriv f y ^ 2 := fun y ↦ by
          have h2 := two_mul_le_weighted_sq (div_pos hb_pos ha_pos) |f y| |deriv f y|
          rw [sq_abs, sq_abs] at h2
          rw [abs_mul]
          have hdiv : 1 / (B / A) = A / B := by field_simp [ha_pos.ne', hb_pos.ne']
          rw [hdiv] at h2
          have halg : B / A * f y ^ 2 + A / B * deriv f y ^ 2 =
              2 * (B / (2 * A) * f y ^ 2 + A / (2 * B) * deriv f y ^ 2) := by ring
          linarith
        calc (∫ y : ℝ, |f y * deriv f y|)
          _ ≤ ∫ y : ℝ, ((B / (2 * A)) * f y ^ 2 + (A / (2 * B)) * deriv f y ^ 2) :=
              integral_mono hprod_int
                ((hint_f.const_mul _).add (hint_df.const_mul _)) hpt
          _ = (B / (2 * A)) * (∫ y : ℝ, f y ^ 2) + (A / (2 * B)) * (∫ y : ℝ, deriv f y ^ 2) := by
              rw [integral_add (hint_f.const_mul _) (hint_df.const_mul _),
                integral_const_mul, integral_const_mul]
          _ = A * B := by
              have hA2 : (∫ y : ℝ, f y ^ 2) = A ^ 2 :=
                (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
              have hB2 : (∫ y : ℝ, deriv f y ^ 2) = B ^ 2 :=
                (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
              rw [hA2, hB2]; field_simp [ha_pos.ne', hb_pos.ne']; ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex : ∃ y ≥ x, f y ^ 2 ≤ ε := by
    by_contra hno
    push Not at hno
    set L : ℝ := (∫ y : ℝ, f y ^ 2) / ε + 1
    have hL : 0 < L := by
      have hnn : 0 ≤ ∫ y : ℝ, f y ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      positivity
    have hle : ε * L ≤ ∫ y in Icc x (x + L), f y ^ 2 := by
      calc ε * L
        _ = ∫ _ in Icc x (x + L), ε := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
            ring
        _ ≤ ∫ y in Icc x (x + L), f y ^ 2 :=
            setIntegral_mono_on (integrableOn_const (by simp)) hint_f.integrableOn
              measurableSet_Icc fun y hy ↦ (hno y hy.1).le
    have hsub : (∫ y in Icc x (x + L), f y ^ 2) ≤ ∫ y : ℝ, f y ^ 2 :=
      setIntegral_le_integral hint_f (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hcalc : ε * L = (∫ y : ℝ, f y ^ 2) + ε := by
      dsimp [L]; field_simp [hε.ne']
    linarith
  obtain ⟨y, hxy, hfy⟩ := hex
  have hftc : f y ^ 2 - f x ^ 2 = ∫ z in x..y, 2 * f z * deriv f z := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ f z ^ 2)
      (fun z _ ↦ ?_) ?_).symm
    · have hd := (hf.differentiable one_ne_zero z).hasDerivAt.pow 2
      exact hd.congr_deriv (by ring)
    · exact ((hf.continuous.const_mul 2).mul (hf.continuous_deriv le_rfl)).intervalIntegrable x y
  have hint_abs : |∫ z in x..y, 2 * f z * deriv f z| ≤
      2 * (∫ z : ℝ, |f z * deriv f z|) := by
    rw [intervalIntegral.integral_of_le hxy]
    calc |∫ z in Ioc x y, 2 * f z * deriv f z|
      _ ≤ ∫ z in Ioc x y, |2 * f z * deriv f z| := abs_integral_le_integral_abs
      _ = ∫ z in Ioc x y, 2 * |f z * deriv f z| := by
          congr 1; ext z; rw [mul_assoc, abs_mul, abs_of_pos two_pos]
      _ = 2 * ∫ z in Ioc x y, |f z * deriv f z| := integral_const_mul _ _
      _ ≤ 2 * ∫ z : ℝ, |f z * deriv f z| :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hprod_int (Eventually.of_forall fun _ ↦ abs_nonneg _))
            two_pos.le
  have hdiff : f x ^ 2 ≤ f y ^ 2 + |∫ z in x..y, 2 * f z * deriv f z| := by
    linarith [neg_abs_le (∫ z in x..y, 2 * f z * deriv f z)]
  linarith

/-- Linear consequence of 1D Agmon: `|f x| ≤ √(∫ f²) + √(∫ (f')²)`. -/
theorem abs_le_sqrt_integral_sq_add_sqrt_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : MemLp f 2 volume) (hdf2 : MemLp (deriv f) 2 volume) (x : ℝ) :
    |f x| ≤ Real.sqrt (∫ y : ℝ, f y ^ 2) + Real.sqrt (∫ y : ℝ, deriv f y ^ 2) := by
  have h1 := abs_sq_le_two_mul_sqrt_integral_sq hf hf2 hdf2 x
  set A := Real.sqrt (∫ y : ℝ, f y ^ 2)
  set B := Real.sqrt (∫ y : ℝ, deriv f y ^ 2)
  have hsq : |f x| ^ 2 ≤ (A + B) ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (A - B)]
  nlinarith [abs_nonneg (f x), Real.sqrt_nonneg (∫ y : ℝ, f y ^ 2),
    Real.sqrt_nonneg (∫ y : ℝ, deriv f y ^ 2)]

/-- Whole-line time-differentiation identity on a closed slab `[t₀, t₁] × ℝ` via Fubini's theorem:
produces both continuity of `t ↦ ∫ e(t, x) dx` and the exact integral identity
`(∫ e(t, x) dx) - (∫ e(t₀, x) dx) = ∫ s in t₀..t, ∫ et(s, x) dx`. -/
theorem integral_sub_eq_integral_time_deriv {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {e et : ℝ × ℝ → ℝ}
    (he_cont : ContinuousOn e (Icc t₀ t₁ ×ˢ univ))
    (het_cont : ContinuousOn et (Icc t₀ t₁ ×ˢ univ))
    (hdt : ∀ t ∈ Icc t₀ t₁, ∀ x, HasDerivWithinAt (fun s ↦ e (s, x)) (et (t, x)) (Icc t₀ t₁) t)
    (he_int : ∀ t ∈ Icc t₀ t₁, Integrable (fun x ↦ e (t, x)) volume)
    (het_int : ∀ t ∈ Icc t₀ t₁, Integrable (fun x ↦ et (t, x)) volume)
    (het_bd : ∃ M ≥ 0, ∀ t ∈ Icc t₀ t₁, (∫ x : ℝ, |et (t, x)|) ≤ M) :
    ContinuousOn (fun t ↦ ∫ x : ℝ, e (t, x)) (Icc t₀ t₁) ∧
      IntegrableOn (fun s ↦ ∫ x : ℝ, et (s, x)) (Icc t₀ t₁) volume ∧
      ∀ t ∈ Icc t₀ t₁,
        (∫ x : ℝ, e (t, x)) - (∫ x : ℝ, e (t₀, x)) = ∫ s in t₀..t, ∫ x : ℝ, et (s, x) := by
  obtain ⟨M, hM, hM_bd⟩ := het_bd
  have hprod_int : ∀ t ∈ Icc t₀ t₁,
      Integrable et ((volume.restrict (Icc t₀ t)).prod volume) := by
    intro t ht_m
    have hsub : Icc t₀ t ×ˢ (univ : Set ℝ) ⊆ Icc t₀ t₁ ×ˢ univ :=
      prod_mono (Icc_subset_Icc_right ht_m.2) Subset.rfl
    have hmeas_prod : AEStronglyMeasurable et ((volume.restrict (Icc t₀ t)).prod volume) := by
      have hpr : (volume.restrict (Icc t₀ t)).prod (volume : Measure ℝ) =
          (volume.prod volume).restrict (Icc t₀ t ×ˢ univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hpr]
      exact (het_cont.mono hsub).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    rw [integrable_prod_iff hmeas_prod]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact het_int s ⟨hs.1, hs.2.trans ht_m.2⟩
    · have hmeas_n : AEStronglyMeasurable (fun s ↦ ∫ x : ℝ, ‖et (s, x)‖)
          (volume.restrict (Icc t₀ t)) := hmeas_prod.norm.integral_prod_right'
      refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' hmeas_n ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simpa only [Real.norm_eq_abs] using hM_bd s ⟨hs.1, hs.2.trans ht_m.2⟩
  have hslice_int : IntegrableOn (fun s ↦ ∫ x : ℝ, et (s, x)) (Icc t₀ t₁) volume := by
    have hp := hprod_int t₁ (right_mem_Icc.2 ht.le)
    have hmeas_s : AEStronglyMeasurable (fun s ↦ ∫ x : ℝ, et (s, x))
        (volume.restrict (Icc t₀ t₁)) := hp.aestronglyMeasurable.integral_prod_right'
    refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' hmeas_s ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact (abs_integral_le_integral_abs).trans (hM_bd s hs)
  have hEq : ∀ t ∈ Icc t₀ t₁,
      (∫ x : ℝ, e (t, x)) - (∫ x : ℝ, e (t₀, x)) = ∫ s in t₀..t, ∫ x : ℝ, et (s, x) := by
    intro t ht_m
    have hswap := MeasureTheory.integral_integral_swap (f := fun s x ↦ et (s, x))
      (hprod_int t ht_m)
    have hleft : (∫ s in t₀..t, ∫ x : ℝ, et (s, x)) =
        ∫ s in Icc t₀ t, ∫ x : ℝ, et (s, x) := by
      rw [intervalIntegral.integral_of_le ht_m.1, integral_Icc_eq_integral_Ioc]
    rw [hleft, hswap, ← integral_sub (he_int t ht_m) (he_int t₀ (left_mem_Icc.2 ht.le))]
    congr 1; ext x
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht_m.1]
    have hcont_x : ContinuousOn (fun s ↦ e (s, x)) (Icc t₀ t) :=
      he_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht_m.2⟩, mem_univ x⟩)
    have hderiv_x : ∀ s ∈ Ioo t₀ t, HasDerivAt (fun r ↦ e (r, x)) (et (s, x)) s := fun s hs ↦
      (hdt s ⟨hs.1.le, hs.2.le.trans ht_m.2⟩ x).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht_m.2))
    have hint_x : IntervalIntegrable (fun s ↦ et (s, x)) volume t₀ t :=
      ContinuousOn.intervalIntegrable_of_Icc ht_m.1
        (het_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht_m.2⟩, mem_univ x⟩))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_m.1 hcont_x hderiv_x hint_x).symm
  have hcont_int : ContinuousOn (fun t ↦ ∫ x : ℝ, e (t, x)) (Icc t₀ t₁) := by
    have hprim : ContinuousOn (fun t ↦ (∫ x : ℝ, e (t₀, x)) +
        ∫ s in t₀..t, ∫ x : ℝ, et (s, x)) (Icc t₀ t₁) := by
      refine continuousOn_const.add ?_
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (a := t₀) (b := t₁) (by rwa [uIcc_of_le ht.le] : IntegrableOn _ (uIcc t₀ t₁))
      rwa [uIcc_of_le ht.le] at h
    refine hprim.congr fun t ht_m ↦ ?_
    linarith [hEq t ht_m]
  exact ⟨hcont_int, hslice_int, hEq⟩

/-- Integral Grönwall lemma with nonnegative dissipation: if `E` and `D ≥ 0` are continuous on
`[t₀, t₁]` and `E(t) + ∫_{t₀}^t D ≤ E₀ + B(t - t₀) + A ∫_{t₀}^t E`, then
`E(t) + ∫_{t₀}^t D ≤ (E₀ + B(t₁ - t₀)) exp(A(t - t₀))`. -/
theorem integral_gronwall_with_dissipation {t₀ t₁ E₀ A B : ℝ} (ht : t₀ ≤ t₁)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {E D : ℝ → ℝ}
    (hE : ContinuousOn E (Icc t₀ t₁)) (hD : ContinuousOn D (Icc t₀ t₁))
    (hD_nn : ∀ s ∈ Icc t₀ t₁, 0 ≤ D s)
    (hineq : ∀ t ∈ Icc t₀ t₁,
      E t + ∫ s in t₀..t, D s ≤ E₀ + B * (t - t₀) + A * ∫ s in t₀..t, E s) :
    ∀ t ∈ Icc t₀ t₁, E t + ∫ s in t₀..t, D s ≤ (E₀ + B * (t₁ - t₀)) * Real.exp (A * (t - t₀)) := by
  let φ : ℝ → ℝ := fun t ↦ E t + ∫ s in t₀..t, D s
  have hD_int : IntegrableOn D (Icc t₀ t₁) volume := hD.integrableOn_Icc
  have hprim_D : ContinuousOn (fun t ↦ ∫ s in t₀..t, D s) (Icc t₀ t₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := t₀) (b := t₁)
      (by rwa [uIcc_of_le ht])
    rwa [uIcc_of_le ht] at h
  have hφ : ContinuousOn φ (Icc t₀ t₁) := hE.add hprim_D
  have hφ_le : ∀ t ∈ Icc t₀ t₁, φ t ≤ (E₀ + B * (t₁ - t₀)) + A * ∫ s in t₀..t, φ s := by
    intro t ht_m
    have hE_le_φ : ∀ s ∈ Icc t₀ t, E s ≤ φ s := fun s hs ↦ by
      dsimp only [φ]
      have hnn : 0 ≤ ∫ r in t₀..s, D r :=
        intervalIntegral.integral_nonneg hs.1 fun r hr ↦
          hD_nn r ⟨hr.1, hr.2.trans (hs.2.trans ht_m.2)⟩
      linarith
    have hint_le : (∫ s in t₀..t, E s) ≤ ∫ s in t₀..t, φ s :=
      intervalIntegral.integral_mono_on ht_m.1
        (ContinuousOn.intervalIntegrable_of_Icc ht_m.1
          (hE.mono (Icc_subset_Icc_right ht_m.2)))
        (ContinuousOn.intervalIntegrable_of_Icc ht_m.1
          (hφ.mono (Icc_subset_Icc_right ht_m.2)))
        hE_le_φ
    have hB_le : B * (t - t₀) ≤ B * (t₁ - t₀) :=
      mul_le_mul_of_nonneg_left (by linarith [ht_m.2]) hB
    calc φ t
      _ ≤ E₀ + B * (t - t₀) + A * ∫ s in t₀..t, E s := hineq t ht_m
      _ ≤ (E₀ + B * (t₁ - t₀)) + A * ∫ s in t₀..t, φ s := by
          linarith [mul_le_mul_of_nonneg_left hint_le hA]
  exact TauCeti.le_mul_exp_of_le_add_mul_integral hφ hA hφ_le

/-- Variable-coefficient integral Grönwall inequality with nonnegative dissipation:
if `E(t) + ∫_{t₀}^t D ≤ E₀ + ∫_{t₀}^t (a s * E s + b s)` for continuous `E, D ≥ 0, a ≥ 0, b ≥ 0`,
then `E(t) + ∫_{t₀}^t D ≤ (E₀ + ∫_{t₀}^t b) * exp (∫_{t₀}^t a)`. -/
theorem integral_gronwall_var_coeff {t₀ t₁ E₀ : ℝ} (ht : t₀ ≤ t₁)
    {E D a b : ℝ → ℝ}
    (hE : ContinuousOn E (Icc t₀ t₁)) (hD : ContinuousOn D (Icc t₀ t₁))
    (ha : ContinuousOn a (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁))
    (hD_nn : ∀ s ∈ Icc t₀ t₁, 0 ≤ D s) (ha_nn : ∀ s ∈ Icc t₀ t₁, 0 ≤ a s)
    (hb_nn : ∀ s ∈ Icc t₀ t₁, 0 ≤ b s)
    (hineq : ∀ t ∈ Icc t₀ t₁,
      E t + ∫ s in t₀..t, D s ≤ E₀ + ∫ s in t₀..t, (a s * E s + b s)) :
    ∀ t ∈ Icc t₀ t₁,
      E t + ∫ s in t₀..t, D s ≤
        (E₀ + ∫ s in t₀..t, b s) * Real.exp (∫ s in t₀..t, a s) := by
  let φ : ℝ → ℝ := fun t ↦ E t + ∫ s in t₀..t, D s
  have hprim_D : ContinuousOn (fun t ↦ ∫ s in t₀..t, D s) (Icc t₀ t₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := t₀) (b := t₁)
      (by rw [uIcc_of_le ht]; exact hD.integrableOn_Icc)
    rwa [uIcc_of_le ht] at h
  have hφ : ContinuousOn φ (Icc t₀ t₁) := hE.add hprim_D
  let A : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, a s
  let B_int : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, b s
  let G : ℝ → ℝ := fun t ↦ E₀ + ∫ s in t₀..t, (a s * φ s + b s)
  have hA_cont : ContinuousOn A (Icc t₀ t₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := t₀) (b := t₁)
      (by rw [uIcc_of_le ht]; exact ha.integrableOn_Icc)
    rwa [uIcc_of_le ht] at h
  have hB_cont : ContinuousOn B_int (Icc t₀ t₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := t₀) (b := t₁)
      (by rw [uIcc_of_le ht]; exact hb.integrableOn_Icc)
    rwa [uIcc_of_le ht] at h
  have hG_integrand : ContinuousOn (fun s ↦ a s * φ s + b s) (Icc t₀ t₁) := (ha.mul hφ).add hb
  have hG_cont : ContinuousOn G (Icc t₀ t₁) := by
    refine continuousOn_const.add ?_
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := t₀) (b := t₁)
      (by rw [uIcc_of_le ht]; exact hG_integrand.integrableOn_Icc)
    rwa [uIcc_of_le ht] at h
  have hφ_le_G : ∀ t ∈ Icc t₀ t₁, φ t ≤ G t := by
    intro t ht_m
    have hpt : ∀ s ∈ Icc t₀ t, a s * E s + b s ≤ a s * φ s + b s := fun s hs ↦ by
      have hs_m : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht_m.2⟩
      have hnn : 0 ≤ ∫ r in t₀..s, D r :=
        intervalIntegral.integral_nonneg hs.1 fun r hr ↦ hD_nn r ⟨hr.1, hr.2.trans hs_m.2⟩
      have hE_le : E s ≤ φ s := by dsimp only [φ]; linarith
      linarith [mul_le_mul_of_nonneg_left hE_le (ha_nn s hs_m)]
    have hint_le : (∫ s in t₀..t, (a s * E s + b s)) ≤ ∫ s in t₀..t, (a s * φ s + b s) :=
      intervalIntegral.integral_mono_on ht_m.1
        (ContinuousOn.intervalIntegrable_of_Icc ht_m.1
          (((ha.mul hE).add hb).mono (Icc_subset_Icc_right ht_m.2)))
        (ContinuousOn.intervalIntegrable_of_Icc ht_m.1
          (hG_integrand.mono (Icc_subset_Icc_right ht_m.2)))
        hpt
    exact (hineq t ht_m).trans (by dsimp only [G]; linarith)
  let H : ℝ → ℝ := fun t ↦ Real.exp (-A t) * G t - B_int t
  have hH_cont : ContinuousOn H (Icc t₀ t₁) :=
    ((Real.continuous_exp.comp_continuousOn hA_cont.neg).mul hG_cont).sub hB_cont
  have hH_deriv : ∀ t ∈ interior (Icc t₀ t₁),
      HasDerivAt H (Real.exp (-A t) * (a t * (φ t - G t) + b t) - b t) t := by
    intro t ht_int
    rw [interior_Icc] at ht_int
    have ht_m : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht_int
    have hnhds : Icc t₀ t₁ ∈ 𝓝 t := Icc_mem_nhds ht_int.1 ht_int.2
    have hdA : HasDerivAt A (a t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (ContinuousOn.intervalIntegrable_of_Icc ht_m.1 (ha.mono (Icc_subset_Icc_right ht_m.2)))
        ((ha.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_int)
        (ha.continuousAt hnhds)
    have hdB : HasDerivAt B_int (b t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (ContinuousOn.intervalIntegrable_of_Icc ht_m.1 (hb.mono (Icc_subset_Icc_right ht_m.2)))
        ((hb.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_int)
        (hb.continuousAt hnhds)
    have hdG : HasDerivAt G (a t * φ t + b t) t := by
      have h := intervalIntegral.integral_hasDerivAt_right
        (ContinuousOn.intervalIntegrable_of_Icc ht_m.1
          (hG_integrand.mono (Icc_subset_Icc_right ht_m.2)))
        ((hG_integrand.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_int)
        (hG_integrand.continuousAt hnhds)
      simpa only [zero_add] using (hasDerivAt_const t E₀).fun_add h
    have hdE : HasDerivAt (fun s ↦ Real.exp (-A s)) (Real.exp (-A t) * (-a t)) t :=
      hdA.neg.exp
    have hprod := (hdE.fun_mul hdG).fun_sub hdB
    refine hprod.congr_deriv ?_
    ring
  have hH_anti : AntitoneOn H (Icc t₀ t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hH_cont
      (fun t ht_int ↦ (hH_deriv t ht_int).differentiableAt.differentiableWithinAt) fun t ht_int ↦ ?_
    rw [(hH_deriv t ht_int).deriv]
    have ht_m : t ∈ Icc t₀ t₁ := interior_subset ht_int
    have hA_nn : 0 ≤ A t :=
      intervalIntegral.integral_nonneg ht_m.1 fun s hs ↦ ha_nn s ⟨hs.1, hs.2.trans ht_m.2⟩
    have hexp_le : Real.exp (-A t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h1 : a t * (φ t - G t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (ha_nn t ht_m) (sub_nonpos.2 (hφ_le_G t ht_m))
    have h2 : Real.exp (-A t) * (a t * (φ t - G t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h1
    have h3 : Real.exp (-A t) * b t ≤ b t := by
      simpa using mul_le_mul_of_nonneg_right hexp_le (hb_nn t ht_m)
    linarith
  intro t ht_m
  have hle : H t ≤ H t₀ := hH_anti (left_mem_Icc.2 ht) ht_m ht_m.1
  have hH0 : H t₀ = E₀ := by simp [H, A, G, B_int]
  rw [hH0] at hle
  have hG_le : Real.exp (-A t) * G t ≤ E₀ + B_int t := by dsimp only [H] at hle; linarith
  have hmul := mul_le_mul_of_nonneg_right hG_le (Real.exp_pos (A t)).le
  have hexp_cancel : Real.exp (-A t) * G t * Real.exp (A t) = G t := by
    rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  exact (hφ_le_G t ht_m).trans hmul

end SobolevAndFubiniTools

section IteratedDerivRpowBounds

/-- Uniform pointwise `L^∞` and linear-in-derivatives bounds for iterated spatial derivatives of
real powers `x ↦ v(x)^p`. Crucially, for `j ≥ 1`, the linear-bound constant `K` depends only on
`(j, p, c, C)` and `L^∞` bounds on derivatives of order `< j`. -/
theorem exists_iteratedDeriv_rpow_bounds (j : ℕ) (p c C M : ℝ)
    (hc : 0 < c) (hM : 0 ≤ M) :
    (∃ K_inf ≥ 0, ∀ (v : ℝ → ℝ), ContDiff ℝ ∞ v →
      (∀ x, c ≤ v x ∧ v x ≤ C) →
      (∀ m ≤ j, ∀ x, |iteratedDeriv m v x| ≤ M) →
      ∀ x, |iteratedDeriv j (fun y ↦ v y ^ p) x| ≤ K_inf) ∧
    (1 ≤ j → ∃ K_lin ≥ 0, ∀ (v : ℝ → ℝ), ContDiff ℝ ∞ v →
      (∀ x, c ≤ v x ∧ v x ≤ C) →
      (∀ m < j, ∀ x, |iteratedDeriv m v x| ≤ M) →
      ∀ x, |iteratedDeriv j (fun y ↦ v y ^ p) x| ≤
        K_lin * ∑ m ∈ Finset.Icc 1 j, |iteratedDeriv m v x|) := by
  revert p
  refine Nat.strongRecOn j fun n ih p ↦ ?_
  cases n with
  | zero =>
    refine ⟨⟨max (c ^ p) (C ^ p),
        (Real.rpow_pos_of_pos hc p).le.trans (le_max_left _ _),
        fun v _ hv _ x ↦ ?_⟩, fun h ↦ absurd h (by omega)⟩
    simpa [iteratedDeriv_zero] using rpow_le_max_of_mem_Icc hc (hv x) p
  | succ j =>
    have hcoeff : ∀ i : Fin (j + 1), ∃ K_i ≥ 0, ∀ (v : ℝ → ℝ), ContDiff ℝ ∞ v →
        (∀ x, c ≤ v x ∧ v x ≤ C) →
        (∀ m ≤ j, ∀ x, |iteratedDeriv m v x| ≤ M) →
        ∀ x, |iteratedDeriv i.1 (fun y ↦ v y ^ (p - 1)) x| ≤ K_i := by
      intro i
      obtain ⟨⟨K_i, hK_i, hbd⟩, _⟩ := ih i.1 (Nat.lt_succ_of_le (Nat.le_of_lt_succ i.2)) (p - 1)
      exact ⟨K_i, hK_i, fun v hv hvc hM' x ↦
        hbd v hv hvc (fun m hm ↦ hM' m (hm.trans (Nat.le_of_lt_succ i.2))) x⟩
    choose K_i hK_i_nn hK_i_bd using hcoeff
    let K_lin : ℝ := ∑ i : Fin (j + 1), ((j.choose i.1 : ℝ) * |p| * K_i i)
    have hK_lin_nn : 0 ≤ K_lin :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg p)) (hK_i_nn i)
    have hlin_proof : ∀ (v : ℝ → ℝ), ContDiff ℝ ∞ v →
        (∀ x, c ≤ v x ∧ v x ≤ C) →
        (∀ m < j + 1, ∀ x, |iteratedDeriv m v x| ≤ M) →
        ∀ x, |iteratedDeriv (j + 1) (fun y ↦ v y ^ p) x| ≤
          K_lin * ∑ m ∈ Finset.Icc 1 (j + 1), |iteratedDeriv m v x| := by
      intro v hv hvc hM' x
      have hv_pos : ∀ y, 0 < v y := fun y ↦ hc.trans_le (hvc y).1
      have hderiv_pow : deriv (fun y ↦ v y ^ p) =
          fun y ↦ (p * v y ^ (p - 1)) * deriv v y := by
        ext y
        have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hv_pos y).ne')).comp y
          (hv.differentiable (by simp) y).hasDerivAt
        simpa only [Function.comp_def, mul_assoc] using hd.deriv
      have hcd1 : ContDiff ℝ ∞ (fun y ↦ p * v y ^ (p - 1)) :=
        contDiff_const.mul
          (contDiffOn_univ.1 (contDiffOn_rpow_of_pos hv.contDiffOn (fun y _ ↦ hv_pos y) (p - 1)))
      have hcd2 : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.1 hv).2
      rw [iteratedDeriv_succ', hderiv_pow,
        iteratedDeriv_fun_mul (hcd1.of_le (by simp)).contDiffAt (hcd2.of_le (by simp)).contDiffAt]
      calc |∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * iteratedDeriv i (fun y ↦ p * v y ^ (p - 1)) x *
                iteratedDeriv (j - i) (deriv v) x|
        _ ≤ ∑ i ∈ Finset.range (j + 1),
              |(j.choose i : ℝ) * iteratedDeriv i (fun y ↦ p * v y ^ (p - 1)) x *
                iteratedDeriv (j - i) (deriv v) x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin (j + 1),
              |(j.choose i.1 : ℝ) * iteratedDeriv i.1 (fun y ↦ p * v y ^ (p - 1)) x *
                iteratedDeriv (j - i.1) (deriv v) x| := (Fin.sum_univ_eq_sum_range _ _).symm
        _ ≤ ∑ i : Fin (j + 1), ((j.choose i.1 : ℝ) * |p| * K_i i) *
              (∑ m ∈ Finset.Icc 1 (j + 1), |iteratedDeriv m v x|) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [iteratedDeriv_const_mul_field, ← iteratedDeriv_succ', abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg _)]
            have hbi := hK_i_bd i v hv hvc (fun m hm ↦ hM' m (Nat.lt_succ_of_le hm)) x
            have hmem : j - i.1 + 1 ∈ Finset.Icc 1 (j + 1) := by
              simp only [Finset.mem_Icc]; omega
            have hsum_le : |iteratedDeriv (j - i.1 + 1) v x| ≤
                ∑ m ∈ Finset.Icc 1 (j + 1), |iteratedDeriv m v x| :=
              Finset.single_le_sum (f := fun m ↦ |iteratedDeriv m v x|)
                (fun _ _ ↦ abs_nonneg _) hmem
            have h1 : (j.choose i.1 : ℝ) * (|p| * |iteratedDeriv i.1 (fun y ↦ v y ^ (p - 1)) x|) ≤
                (j.choose i.1 : ℝ) * |p| * K_i i := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hbi (abs_nonneg p)) (Nat.cast_nonneg _)
            exact mul_le_mul h1 hsum_le (abs_nonneg _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg p)) (hK_i_nn i))
        _ = K_lin * ∑ m ∈ Finset.Icc 1 (j + 1), |iteratedDeriv m v x| :=
            (Finset.sum_mul _ _ _).symm
    refine ⟨⟨K_lin * ((j + 1 : ℕ) * M), by positivity, fun v hv hvc hM' x ↦ ?_⟩,
      fun _ ↦ ⟨K_lin, hK_lin_nn, hlin_proof⟩⟩
    have h1 := hlin_proof v hv hvc (fun m hm ↦ hM' m hm.le) x
    have h2 : ∑ m ∈ Finset.Icc 1 (j + 1), |iteratedDeriv m v x| ≤ (j + 1 : ℕ) * M := by
      calc ∑ m ∈ Finset.Icc 1 (j + 1), |iteratedDeriv m v x|
        _ ≤ ∑ _m ∈ Finset.Icc 1 (j + 1), M :=
            Finset.sum_le_sum fun m hm ↦ hM' m (Finset.mem_Icc.1 hm).2 x
        _ = (Finset.Icc 1 (j + 1)).card * M := by simp
        _ = (j + 1 : ℕ) * M := by simp
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK_lin_nn)

end IteratedDerivRpowBounds

end CompressibleNavierStokes

end
