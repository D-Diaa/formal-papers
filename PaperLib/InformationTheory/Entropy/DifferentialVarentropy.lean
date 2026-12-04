module

public import PaperLib.Geometry.IsotropicConvex.LogConcaveDensity
public import PaperLib.InformationTheory.Entropy.Euclidean

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Shannon Differential Varentropy and the Log-Concave Upper Bound

Continuous (differential) Shannon varentropy on finite-dimensional real inner product spaces,
nonnegativity and dilation invariance, interval truncation and exponential tail decay for
one-dimensional log-concave probability densities, Prékopa–Leindler concavity of the Rényi
partition function `s ↦ log (s * ∫ (f x) ^ s dx)`, the Fradelizi–Madiman–Wang (2016) sharp
upper bound `shannonDiffVarentropy f ≤ 1` for one-dimensional log-concave densities, and exact
evaluations on uniform and exponential densities.

## Main declarations

- **Differential varentropy and properties**: `InformationTheory.shannonDiffVarentropy`,
  `InformationTheory.shannonDiffVarentropy_def`, `InformationTheory.shannonDiffVarentropy_apply`,
  `InformationTheory.shannonDiffVarentropy_zero`,
  `InformationTheory.shannonDiffVarentropy_eq_integral_sub_sq`,
  `InformationTheory.shannonDiffVarentropy_nonneg`,
  `InformationTheory.shannonDiffVarentropy_dilateDensity`.
- **Truncation and exponential tails**: `InformationTheory.isLogConcaveDensity_trunc_Ioo`,
  `InformationTheory.exists_exp_decay_of_isLogConcaveDensity`,
  `InformationTheory.integrable_rpow_mul_log_pow_of_isLogConcaveDensity`.
- **Fradelizi–Madiman–Wang bound**:
  `InformationTheory.concaveOn_log_mul_integral_rpow_of_isLogConcaveDensity`,
  `InformationTheory.shannonDiffVarentropy_le_one_of_isLogConcaveDensity`.
- **Sharpness and benchmark evaluations**: `InformationTheory.isLogConcaveDensity_uniform_Ioo`,
  `InformationTheory.shannonDiffVarentropy_uniform_Ioo`,
  `InformationTheory.isLogConcaveDensity_exponential`,
  `InformationTheory.shannonDiffVarentropy_exponential`.

## References

- S. G. Bobkov and M. Madiman, *Concentration of the information in data with log-concave
  distributions*, Ann. Probab. **39** (2011), no. 4, 1528–1543.
- M. Fradelizi, M. Madiman, and L. Wang, *Optimal concentration of information content for
  log-concave densities*, in High Dimensional Probability VII, Progr. Probab. **71**,
  Birkhäuser, 2016, pp. 45–60, Theorem 2.3.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise Topology

noncomputable section

namespace InformationTheory

section EuclideanVarentropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Euclidean Shannon differential varentropy
`V(f) = ∫ x, f x * (log (f x)) ^ 2 - (h(f)) ^ 2` of `f : E → ℝ`. -/
@[expose] def shannonDiffVarentropy (f : E → ℝ) : ℝ :=
  (∫ x, f x * (Real.log (f x)) ^ 2) - (shannonDiffEntropy f) ^ 2

/-- Definitional unfolding of `shannonDiffVarentropy`. -/
theorem shannonDiffVarentropy_def (f : E → ℝ) :
    shannonDiffVarentropy f = (∫ x, f x * (Real.log (f x)) ^ 2) - (shannonDiffEntropy f) ^ 2 :=
  rfl

/-- Pointwise evaluation of `shannonDiffVarentropy`. -/
@[simp, grind =] theorem shannonDiffVarentropy_apply (f : E → ℝ) :
    shannonDiffVarentropy f = (∫ x, f x * (Real.log (f x)) ^ 2) - (shannonDiffEntropy f) ^ 2 :=
  rfl

/-- The differential varentropy of the zero function vanishes. -/
@[grind =] theorem shannonDiffVarentropy_zero :
    shannonDiffVarentropy (0 : E → ℝ) = 0 := by
  simp

/-- Centered second-moment representation of differential varentropy:
`V(f) = ∫ x, f x * (log (f x) + h(f)) ^ 2` for a probability density `f` with finite
first and second log-moments. -/
theorem shannonDiffVarentropy_eq_integral_sub_sq {f : E → ℝ}
    (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hlog2 : Integrable (fun x ↦ f x * (Real.log (f x)) ^ 2) volume) :
    shannonDiffVarentropy f = ∫ x, f x * (Real.log (f x) + shannonDiffEntropy f) ^ 2 := by
  set h : ℝ := shannonDiffEntropy f
  have h12 : Integrable (fun x ↦ f x * (Real.log (f x)) ^ 2 +
      2 * h * (f x * Real.log (f x))) volume :=
    hlog2.add (hlog.const_mul (2 * h))
  have hexp : (fun x : E ↦ f x * (Real.log (f x) + h) ^ 2) =
      fun x ↦ (f x * (Real.log (f x)) ^ 2 + 2 * h * (f x * Real.log (f x))) +
        h ^ 2 * f x := funext fun _ ↦ by ring
  rw [hexp, integral_add h12 (hf.integrable.const_mul (h ^ 2)), integral_add hlog2
      (hlog.const_mul (2 * h)), integral_const_mul, integral_const_mul,
    hf.integral_eq_one, mul_one]
  have hint_log : ∫ x, f x * Real.log (f x) = -h := by
    rw [show h = shannonDiffEntropy f from rfl, shannonDiffEntropy_def]; ring
  rw [hint_log, shannonDiffVarentropy_def]
  ring

/-- Differential varentropy is nonnegative for any probability density with finite first and
second log-moments. -/
theorem shannonDiffVarentropy_nonneg {f : E → ℝ}
    (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hlog2 : Integrable (fun x ↦ f x * (Real.log (f x)) ^ 2) volume) :
    0 ≤ shannonDiffVarentropy f := by
  rw [shannonDiffVarentropy_eq_integral_sub_sq hf hlog hlog2]
  exact integral_nonneg fun x ↦ mul_nonneg (hf.nonneg x) (sq_nonneg _)

/-- Scale invariance of differential varentropy under mass-preserving spatial dilation
(`l > 0`). -/
theorem shannonDiffVarentropy_dilateDensity {l : ℝ} (hl : 0 < l) {f : E → ℝ}
    (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume)
    (hlog2 : Integrable (fun x ↦ f x * (Real.log (f x)) ^ 2) volume) :
    shannonDiffVarentropy (dilateDensity l f) = shannonDiffVarentropy f := by
  set n : ℕ := Module.finrank ℝ E
  set c : ℝ := (n : ℝ) * Real.log l
  have hrew : ∀ x : E, dilateDensity l f x * (Real.log (dilateDensity l f x)) ^ 2 =
      (l ^ n * (f (l • x) * (Real.log (f (l • x))) ^ 2) +
        l ^ n * (2 * c * (f (l • x) * Real.log (f (l • x))))) +
      l ^ n * (c ^ 2 * f (l • x)) := fun x ↦ by
    rw [dilateDensity_of_pos hl]
    rcases (hf.nonneg (l • x)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hlog_pow : Real.log (l ^ n) = c := by rw [Real.log_pow]
      rw [Real.log_mul (pow_pos hl n).ne' hpos.ne', hlog_pow]
      ring
  have hi1 : Integrable (fun x : E ↦ l ^ n * (f (l • x) * (Real.log (f (l • x))) ^ 2)) volume :=
    (hlog2.comp_smul hl.ne').const_mul (l ^ n)
  have hi2 : Integrable (fun x : E ↦ l ^ n * (2 * c * (f (l • x) * Real.log (f (l • x)))))
      volume :=
    ((hlog.comp_smul hl.ne').const_mul (2 * c)).const_mul (l ^ n)
  have hi12 : Integrable (fun x : E ↦ l ^ n * (f (l • x) * (Real.log (f (l • x))) ^ 2) +
      l ^ n * (2 * c * (f (l • x) * Real.log (f (l • x))))) volume := hi1.add hi2
  have hi3 : Integrable (fun x : E ↦ l ^ n * (c ^ 2 * f (l • x))) volume :=
    ((hf.integrable.comp_smul hl.ne').const_mul (c ^ 2)).const_mul (l ^ n)
  rw [shannonDiffVarentropy_def, shannonDiffEntropy_dilateDensity hl hf hlog]
  simp_rw [hrew]
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun y ↦ f y * (Real.log (f y)) ^ 2) l
      (hR := hl.le),
    Measure.integral_comp_smul_of_nonneg volume (fun y ↦ f y * Real.log (f y)) l (hR := hl.le),
    Measure.integral_comp_smul_of_nonneg volume f l (hR := hl.le),
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hf.integral_eq_one, mul_one,
    ← mul_left_comm (2 * c), ← mul_left_comm (c ^ 2),
    mul_inv_cancel_left₀ (pow_pos hl n).ne', mul_inv_cancel_left₀ (pow_pos hl n).ne',
    mul_inv_cancel₀ (pow_pos hl n).ne', mul_one]
  have hint_log : ∫ y, f y * Real.log (f y) = -shannonDiffEntropy f := by
    rw [shannonDiffEntropy_def]; ring
  rw [hint_log, shannonDiffVarentropy_def]
  dsimp only [c, n]
  ring

end EuclideanVarentropy

section TruncationAndTails

/-- Restricting and renormalizing a one-dimensional log-concave density on an open interval
`(a, b)` of positive mass yields a log-concave probability density. -/
theorem isLogConcaveDensity_trunc_Ioo {f : ℝ → ℝ} (hf : MeasureTheory.IsLogConcaveDensity f)
    {a b : ℝ} (hab : a < b) (hm : 0 < ∫ x in Set.Ioo a b, f x) :
    MeasureTheory.IsLogConcaveDensity
      (fun x ↦ if x ∈ Set.Ioo a b then f x / ∫ u in Set.Ioo a b, f u else 0) := by
  have _ : (Set.Ioo a b).Nonempty := nonempty_Ioo.mpr hab
  set m : ℝ := ∫ u in Set.Ioo a b, f u
  let g : ℝ → ℝ := (Set.Ioo a b).indicator (fun x ↦ f x / m)
  have hg_eq : (fun x ↦ if x ∈ Set.Ioo a b then f x / m else 0) = g :=
    funext fun x ↦ by simp [g, Set.indicator_apply]
  rw [hg_eq]
  refine isLogConcaveDensity_iff.mpr
    ⟨⟨fun x ↦ indicator_nonneg (fun y _ ↦ div_nonneg (hf.isProbabilityDensity.nonneg y) hm.le) x,
      (integrable_indicator_iff measurableSet_Ioo).mpr
        (hf.isProbabilityDensity.integrable.integrableOn.div_const m), ?_⟩, ?_⟩
  · rw [integral_indicator measurableSet_Ioo, integral_div, div_self hm.ne']
  · have hprod : (fun x : ℝ ↦ ENNReal.ofReal (g x)) =
        (fun x ↦ ENNReal.ofReal (f x)) *
          (Set.Ioo a b).indicator (fun _ ↦ ENNReal.ofReal m⁻¹) := by
      ext x
      by_cases hx : x ∈ Set.Ioo a b
      · simp [g, hx, div_eq_mul_inv, ENNReal.ofReal_mul (hf.isProbabilityDensity.nonneg x)]
      · simp [g, hx]
    rw [hprod]
    exact hf.logConcave.mul ((convex_Ioo a b).logConcave_indicator (ENNReal.ofReal m⁻¹))

private lemma exists_interior_support_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) :
    ∃ x₀ : ℝ, x₀ ∈ interior (Function.support f) := by
  by_contra hne
  rw [not_exists] at hne
  have hemp : interior (Function.support f) = ∅ := eq_empty_of_forall_notMem hne
  have hS_null : volume (Function.support f) = 0 :=
    measure_mono_null (subset_affineSpan ℝ (Function.support f))
      (Measure.addHaar_affineSubspace volume (affineSpan ℝ (Function.support f)) fun htop ↦ by
        have hnonempty :=
          hf.convex_support.interior_nonempty_iff_affineSpan_eq_top.mpr htop
        rw [hemp] at hnonempty
        exact Set.not_nonempty_empty hnonempty)
  have hf_ae0 : f =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    refine ae_iff.mpr ?_
    convert hS_null using 2
    ext x
    simp
  linarith [hf.isProbabilityDensity.integral_eq_one,
    show ∫ x : ℝ, f x = 0 by rw [integral_congr_ae hf_ae0, integral_zero]]

private lemma exists_right_exp_decay_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) :
    ∃ C > 0, ∃ c > 0, ∀ x : ℝ, 0 ≤ x → f x ≤ C * Real.exp (-c * x) := by
  obtain ⟨x₀, hx₀_int⟩ := exists_interior_support_of_isLogConcaveDensity hf
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀_int)
  have hS_conv : Convex ℝ (Function.support f) := hf.convex_support
  have hconc : ConcaveOn ℝ (Function.support f) (Real.log ∘ f) :=
    (isLogConcaveDensity_iff_concaveOn_log.mp hf).2.2
  have hx₀S : x₀ ∈ Function.support f := interior_subset hx₀_int
  have hleftS : x₀ - δ / 2 ∈ Function.support f :=
    interior_subset (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
      abs_of_pos (half_pos hδ_pos)]; linarith))
  have hfx₀ : 0 < f x₀ :=
    lt_of_le_of_ne (hf.isProbabilityDensity.nonneg x₀) (Ne.symm (Function.mem_support.mp hx₀S))
  have hfleft : 0 < f (x₀ - δ / 2) :=
    lt_of_le_of_ne (hf.isProbabilityDensity.nonneg _) (Ne.symm (Function.mem_support.mp hleftS))
  set d : ℝ := δ / 2
  have hd_pos : 0 < d := half_pos hδ_pos
  set m₀ : ℝ := (Real.log (f x₀) - Real.log (f (x₀ - d))) / d
  have hbound_ge_x₀ : ∀ y : ℝ, x₀ ≤ y → f y ≤ f x₀ * Real.exp (m₀ * (y - x₀)) := by
    intro y hy
    by_cases hyS : y ∈ Function.support f
    · have hfy : 0 < f y :=
        lt_of_le_of_ne (hf.isProbabilityDensity.nonneg y) (Ne.symm (Function.mem_support.mp hyS))
      have hden : 0 < y - x₀ + d := by linarith
      set a : ℝ := (y - x₀) / (y - x₀ + d)
      set b : ℝ := d / (y - x₀ + d)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy) hden.le
      have hb : 0 ≤ b := div_nonneg hd_pos.le hden.le
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']
      have hc := hconc.2 hleftS hyS ha hb hab
      rw [show a • (x₀ - d) + b • y = x₀ by
          dsimp only [a, b]; simp only [smul_eq_mul]; field_simp [hden.ne']; ring] at hc
      simp only [Function.comp_apply, smul_eq_mul] at hc
      have hmul := mul_le_mul_of_nonneg_left hc hden.le
      dsimp only [a, b] at hmul
      field_simp [hden.ne'] at hmul
      have hlog_le : Real.log (f y) ≤ Real.log (f x₀) + m₀ * (y - x₀) := by
        dsimp only [m₀]
        rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hd_pos]
        linarith
      rw [← Real.exp_log hfy, ← Real.exp_log hfx₀, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hlog_le
    · rw [Function.notMem_support.mp hyS]
      exact mul_nonneg hfx₀.le (Real.exp_pos _).le
  have hbound_le_x₀ : ∀ y : ℝ, y ≤ x₀ →
      f y ≤ f x₀ * Real.exp (((Real.log (f (x₀ + d)) - Real.log (f x₀)) / d) * (y - x₀)) := by
    intro y hy
    have hrightS : x₀ + d ∈ Function.support f :=
      interior_subset (hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
        dsimp only [d]
        linarith))
    by_cases hyS : y ∈ Function.support f
    · have hfy : 0 < f y :=
        lt_of_le_of_ne (hf.isProbabilityDensity.nonneg y) (Ne.symm (Function.mem_support.mp hyS))
      have hden : 0 < x₀ - y + d := by linarith
      set a : ℝ := d / (x₀ - y + d)
      set b : ℝ := (x₀ - y) / (x₀ - y + d)
      have ha : 0 ≤ a := div_nonneg hd_pos.le hden.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hy) hden.le
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
      have hc := hconc.2 hyS hrightS ha hb hab
      rw [show a • y + b • (x₀ + d) = x₀ by
          dsimp only [a, b]; simp only [smul_eq_mul]; field_simp [hden.ne']; ring] at hc
      simp only [Function.comp_apply, smul_eq_mul] at hc
      have hmul := mul_le_mul_of_nonneg_left hc hden.le
      dsimp only [a, b] at hmul
      field_simp [hden.ne'] at hmul
      have hlog_le : Real.log (f y) ≤
          Real.log (f x₀) + ((Real.log (f (x₀ + d)) - Real.log (f x₀)) / d) * (y - x₀) := by
        rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hd_pos]
        linarith
      have h1 := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log hfy, Real.exp_add, Real.exp_log hfx₀] at h1
    · rw [Function.notMem_support.mp hyS]
      exact mul_nonneg hfx₀.le (Real.exp_pos _).le
  set mRight : ℝ := (Real.log (f (x₀ + d)) - Real.log (f x₀)) / d
  have hM_interval : ∀ A B : ℝ, A ≤ B → ∃ M > 0, ∀ y ∈ Icc A B, f y ≤ M := by
    intro A B _
    refine ⟨f x₀ * (Real.exp (|m₀| * (|B - x₀| + |A - x₀|)) +
      Real.exp (|mRight| * (|B - x₀| + |A - x₀|))), by positivity, fun y hy ↦ ?_⟩
    rcases le_total x₀ y with hge | hle
    · refine (hbound_ge_x₀ y hge).trans (mul_le_mul_of_nonneg_left ?_ hfx₀.le)
      refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      have h1 : |y - x₀| ≤ |B - x₀| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr (hge.trans hy.2))]
        linarith [hy.2]
      calc m₀ * (y - x₀) ≤ |m₀ * (y - x₀)| := le_abs_self _
        _ = |m₀| * |y - x₀| := abs_mul _ _
        _ ≤ |m₀| * (|B - x₀| + |A - x₀|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (A - x₀)]) (abs_nonneg m₀)
    · refine (hbound_le_x₀ y hle).trans (mul_le_mul_of_nonneg_left ?_ hfx₀.le)
      refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      have h1 : |y - x₀| ≤ |A - x₀| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr (hy.1.trans hle))]
        linarith [hy.1]
      calc mRight * (y - x₀) ≤ |mRight * (y - x₀)| := le_abs_self _
        _ = |mRight| * |y - x₀| := abs_mul _ _
        _ ≤ |mRight| * (|B - x₀| + |A - x₀|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (B - x₀)]) (abs_nonneg mRight)
  by_cases hdrop : ∃ x₁ ∈ Function.support f, x₀ < x₁ ∧ Real.log (f x₁) < Real.log (f x₀)
  · obtain ⟨x₁, hx₁S, hx₀₁, hlog_lt⟩ := hdrop
    set c : ℝ := (Real.log (f x₀) - Real.log (f x₁)) / (x₁ - x₀)
    have hc_pos : 0 < c := div_pos (sub_pos.mpr hlog_lt) (sub_pos.mpr hx₀₁)
    obtain ⟨M, hM_pos, hM⟩ := hM_interval (min 0 x₁) (max 0 x₁) (min_le_max)
    refine ⟨max (f x₀ * Real.exp (c * x₀)) (M * Real.exp (c * max 0 x₁)), by positivity,
      c, hc_pos, fun y hy0 ↦ ?_⟩
    rcases le_total y x₁ with hyx₁ | hx₁y
    · have hterm : M ≤ M * Real.exp (c * max 0 x₁) * Real.exp (-c * y) := by
        rw [mul_assoc, ← Real.exp_add]
        conv_lhs => rw [← mul_one M]
        refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [le_max_right 0 x₁])
      exact (hM y ⟨(min_le_left 0 x₁).trans hy0, hyx₁.trans (le_max_right 0 x₁)⟩).trans
        (hterm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
    · by_cases hyS : y ∈ Function.support f
      · have hfy : 0 < f y :=
          lt_of_le_of_ne (hf.isProbabilityDensity.nonneg y) (Ne.symm (Function.mem_support.mp hyS))
        have hden : 0 < y - x₀ := by linarith
        set a : ℝ := (y - x₁) / (y - x₀)
        set b : ℝ := (x₁ - x₀) / (y - x₀)
        have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx₁y) hden.le
        have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx₀₁.le) hden.le
        have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
        have hc_conc := hconc.2 hx₀S hyS ha hb hab
        rw [show a • x₀ + b • y = x₁ by
            dsimp only [a, b]; simp only [smul_eq_mul]; field_simp [hden.ne']; ring] at hc_conc
        simp only [Function.comp_apply, smul_eq_mul] at hc_conc
        have hmul := mul_le_mul_of_nonneg_left hc_conc hden.le
        dsimp only [a, b] at hmul
        field_simp [hden.ne'] at hmul
        have hlog_y : Real.log (f y) ≤ Real.log (f x₀) - c * (y - x₀) := by
          dsimp only [c]
          rw [div_mul_eq_mul_div, le_sub_iff_add_le, ← le_sub_iff_add_le',
            div_le_iff₀ (by linarith)]
          linarith
        have hterm : f y ≤ f x₀ * Real.exp (c * x₀) * Real.exp (-c * y) := by
          rw [← Real.exp_log hfy, ← Real.exp_log hfx₀, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        exact hterm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · rw [Function.notMem_support.mp hyS]
        positivity
  · push Not at hdrop
    have hbdd : BddAbove (Function.support f) := by
      by_contra hnot_bdd
      rw [not_bddAbove_iff] at hnot_bdd
      have hge_all : ∀ y ∈ Ici x₀, f x₀ ≤ f y := fun y hy ↦ by
        obtain ⟨x₁, hx₁S, hyx₁⟩ := hnot_bdd y
        have hx₀₁ : x₀ < x₁ := lt_of_le_of_lt (mem_Ici.mp hy) hyx₁
        have hyS : y ∈ Function.support f := by
          have hseg := hS_conv.segment_subset hx₀S hx₁S
          exact hseg ⟨(x₁ - y) / (x₁ - x₀), (y - x₀) / (x₁ - x₀),
            div_nonneg (sub_nonneg.mpr hyx₁.le) (sub_pos.mpr hx₀₁).le,
            div_nonneg (sub_nonneg.mpr (mem_Ici.mp hy)) (sub_pos.mpr hx₀₁).le,
            by field_simp [(sub_pos.mpr hx₀₁).ne']; ring,
            by simp only [smul_eq_mul]; field_simp [(sub_pos.mpr hx₀₁).ne']; ring⟩
        have hfy : 0 < f y :=
          lt_of_le_of_ne (hf.isProbabilityDensity.nonneg y) (Ne.symm (Function.mem_support.mp hyS))
        rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hlt
        · exact le_rfl
        · exact (Real.log_le_log_iff hfx₀ hfy).mp (hdrop y hyS hlt)
      have hint_Ioc : 2 ≤ ∫ y in Ioc x₀ (x₀ + 2 / f x₀), f y := by
        have hle_on : ∀ y ∈ Ioc x₀ (x₀ + 2 / f x₀), f x₀ ≤ f y := fun y hy ↦
          hge_all y hy.1.le
        have hmono := setIntegral_mono_on (integrableOn_const (by simp))
          hf.isProbabilityDensity.integrable.integrableOn measurableSet_Ioc hle_on
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [div_pos two_pos hfx₀]),
          smul_eq_mul, add_sub_cancel_left, div_mul_cancel₀ _ hfx₀.ne'] at hmono
        exact hmono
      have hle_one : ∫ y in Ioc x₀ (x₀ + 2 / f x₀), f y ≤ 1 :=
        (setIntegral_le_integral hf.isProbabilityDensity.integrable
          (ae_of_all _ hf.isProbabilityDensity.nonneg)).trans_eq
          hf.isProbabilityDensity.integral_eq_one
      linarith
    obtain ⟨R₀, hR₀⟩ := hbdd
    set R : ℝ := max (max 0 x₀) R₀
    obtain ⟨M, hM_pos, hM⟩ := hM_interval 0 R (le_trans (le_max_left 0 x₀) (le_max_left _ R₀))
    refine ⟨M * Real.exp R, by positivity, 1, one_pos, fun y hy0 ↦ ?_⟩
    rcases le_total y R with hyR | hRy
    · have hterm : M ≤ M * Real.exp R * Real.exp (-1 * y) := by
        rw [mul_assoc, ← Real.exp_add]
        conv_lhs => rw [← mul_one M]
        refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
        conv_lhs => rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      exact (hM y ⟨hy0, hyR⟩).trans hterm
    · by_cases hyS : y ∈ Function.support f
      · have hleR : y ≤ R := (hR₀ hyS).trans (le_max_right _ _)
        have hterm : M ≤ M * Real.exp R * Real.exp (-1 * y) := by
          rw [mul_assoc, ← Real.exp_add]
          conv_lhs => rw [← mul_one M]
          refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
          conv_lhs => rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith)
        exact (hM y ⟨hy0, hleR⟩).trans hterm
      · rw [Function.notMem_support.mp hyS]
        positivity

/-- Every one-dimensional log-concave probability density has two-sided exponential tail
decay `f x ≤ C * Real.exp (-c * |x|)` for some `C > 0` and `c > 0`. -/
theorem exists_exp_decay_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) :
    ∃ C > 0, ∃ c > 0, ∀ x : ℝ, f x ≤ C * Real.exp (-c * |x|) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, hpos⟩ := exists_right_exp_decay_of_isLogConcaveDensity hf
  have hf_neg : MeasureTheory.IsLogConcaveDensity
      (f ∘ LinearIsometryEquiv.neg ℝ (E := ℝ)) :=
    hf.comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ (E := ℝ))
  obtain ⟨C₂, hC₂, c₂, hc₂, hneg⟩ := exists_right_exp_decay_of_isLogConcaveDensity hf_neg
  refine ⟨max C₁ C₂, by positivity, min c₁ c₂, lt_min hc₁ hc₂, fun x ↦ ?_⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    refine (hpos x hx).trans (mul_le_mul (le_max_left C₁ C₂) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity))
    nlinarith [min_le_left c₁ c₂]
  · rw [abs_of_nonpos hx]
    have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have h1 : f x ≤ C₂ * Real.exp (-c₂ * -x) := by
      simpa using hneg (-x) hnx
    refine h1.trans (mul_le_mul (le_max_right C₁ C₂) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity))
    nlinarith [min_le_right c₁ c₂]

private lemma integrable_exp_neg_mul_abs {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x : ℝ ↦ Real.exp (-γ * |x|)) volume := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-γ * |x|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -γ < 0) 0).congr_fun
      (fun x hx ↦ by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-γ * |x|)) (Iio 0) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi 0) (f := fun x : ℝ ↦ Real.exp (-γ * x))
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext x; simp
    rw [hpre] at hmp
    exact (hmp.mpr (integrableOn_exp_mul_Ioi (by linarith : -γ < 0) 0)).congr_fun
      (fun x hx ↦ by
        dsimp only [Function.comp_apply]
        rw [abs_of_nonpos (mem_Iio.mp hx).le, neg_mul, mul_neg]) measurableSet_Iio
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact hneg.union (hpos.congr_set_ae Ioi_ae_eq_Ici.symm)

private lemma rpow_mul_abs_log_pow_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (m : ℕ)
    {u : ℝ} (hu : 0 ≤ u) {s : ℝ} (hsa : a ≤ s) (hsb : s ≤ b) :
    u ^ s * |Real.log u| ^ m ≤
      max 1 ((2 * (m : ℝ) / a) ^ m) * (u ^ (a / 2) + u ^ (b + (m : ℝ))) := by
  have hs_pos : 0 < s := ha.trans_le hsa
  set K : ℝ := max 1 ((2 * (m : ℝ) / a) ^ m)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hbm : (0 : ℝ) < b + (m : ℝ) :=
      add_pos_of_pos_of_nonneg (ha.trans_le hab) (Nat.cast_nonneg m)
    simp only [Real.zero_rpow hs_pos.ne', zero_mul, Real.zero_rpow (half_pos ha).ne',
      Real.zero_rpow hbm.ne', add_zero, mul_zero, le_refl]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hlog_nn : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu_pos.le hu1)
    have habs : |Real.log u| = -Real.log u := abs_of_nonpos (Real.log_nonpos hu_pos.le hu1)
    have hlog_pow : |Real.log u| ^ m ≤ K * u ^ (-(a / 2)) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [pow_zero]
        have hu_ge : 1 ≤ u ^ (-(a / 2)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu_pos hu1 (by linarith)
        nlinarith
      · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        set α : ℝ := a / (2 * (m : ℝ))
        have hα_pos : 0 < α := by positivity
        have hlin : α * (-Real.log u) ≤ Real.exp (α * (-Real.log u)) :=
          (Real.add_one_le_exp _).trans' (by linarith)
        have hpow := pow_le_pow_left₀ (mul_nonneg hα_pos.le hlog_nn) hlin m
        rw [mul_pow, ← Real.exp_nat_mul] at hpow
        have hexp_eq : (m : ℝ) * (α * (-Real.log u)) = -(a / 2) * Real.log u := by
          dsimp only [α]; field_simp [hm_pos.ne']
        rw [hexp_eq, mul_comm (-(a / 2)) (Real.log u), ← Real.rpow_def_of_pos hu_pos] at hpow
        have hα_inv : α⁻¹ ^ m ≤ K := (le_max_right _ _).trans' (by
          dsimp only [α]; rw [inv_div])
        have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg (inv_nonneg.mpr hα_pos.le) m)
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα_pos.ne', one_pow, one_mul, ← habs] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_right hα_inv (Real.rpow_nonneg hu_pos.le _))
    have hrpow_prod : u ^ s * u ^ (-(a / 2)) ≤ u ^ (a / 2) := by
      rw [← Real.rpow_add hu_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 (by linarith)
    calc u ^ s * |Real.log u| ^ m
        ≤ u ^ s * (K * u ^ (-(a / 2))) :=
          mul_le_mul_of_nonneg_left hlog_pow (Real.rpow_nonneg hu_pos.le _)
      _ = K * (u ^ s * u ^ (-(a / 2))) := by ring
      _ ≤ K * u ^ (a / 2) := mul_le_mul_of_nonneg_left hrpow_prod hK0
      _ ≤ K * (u ^ (a / 2) + u ^ (b + (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hu_pos.le _)) hK0
  · have hlog_pos : 0 < Real.log u := Real.log_pos hu1
    have habs : |Real.log u| = Real.log u := abs_of_pos hlog_pos
    have hlog_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have hlog_pow : |Real.log u| ^ m ≤ u ^ (m : ℝ) := by
      rw [habs, Real.rpow_natCast]
      exact pow_le_pow_left₀ hlog_pos.le hlog_le m
    have hrpow_prod : u ^ s * u ^ (m : ℝ) ≤ u ^ (b + (m : ℝ)) := by
      rw [← Real.rpow_add hu_pos]
      exact Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
    calc u ^ s * |Real.log u| ^ m
        ≤ u ^ s * u ^ (m : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_pow (Real.rpow_nonneg hu_pos.le _)
      _ ≤ u ^ (b + (m : ℝ)) := hrpow_prod
      _ ≤ 1 * (u ^ (a / 2) + u ^ (b + (m : ℝ))) := by
          linarith [Real.rpow_nonneg hu_pos.le (a / 2)]
      _ ≤ K * (u ^ (a / 2) + u ^ (b + (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hK1 (by positivity)

private lemma integrable_rpow_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ (f x) ^ r) volume := by
  obtain ⟨C, hC, c, hc, hdec⟩ := exists_exp_decay_of_isLogConcaveDensity hf
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (f x) ^ r) volume :=
    (hf.isProbabilityDensity.integrable.aemeasurable.pow_const r).aestronglyMeasurable
  refine ((integrable_exp_neg_mul_abs (mul_pos hc hr)).const_mul (C ^ r)).mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf.isProbabilityDensity.nonneg x) r)]
  calc (f x) ^ r ≤ (C * Real.exp (-c * |x|)) ^ r :=
        Real.rpow_le_rpow (hf.isProbabilityDensity.nonneg x) (hdec x) hr.le
    _ = C ^ r * (Real.exp (-c * |x|)) ^ r := Real.mul_rpow hC.le (Real.exp_pos _).le
    _ = C ^ r * Real.exp (-(c * r) * |x|) := by
        rw [← Real.exp_mul]; ring_nf

/-- For any one-dimensional log-concave probability density `f`, any positive exponent `s > 0`,
and any power `m : ℕ`, the function `x ↦ (f x) ^ s * (log (f x)) ^ m` is Lebesgue integrable. -/
theorem integrable_rpow_mul_log_pow_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) {s : ℝ} (hs : 0 < s) (m : ℕ) :
    Integrable (fun x : ℝ ↦ (f x) ^ s * (Real.log (f x)) ^ m) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (f x) ^ s * (Real.log (f x)) ^ m) volume :=
    ((hf.isProbabilityDensity.integrable.aemeasurable.pow_const s).mul
      ((hf.isProbabilityDensity.integrable.aemeasurable.log).pow_const m)).aestronglyMeasurable
  have hdom : Integrable (fun x : ℝ ↦
      max 1 ((2 * (m : ℝ) / s) ^ m) * ((f x) ^ (s / 2) + (f x) ^ (s + (m : ℝ)))) volume :=
    ((integrable_rpow_of_isLogConcaveDensity hf (half_pos hs)).add
      (integrable_rpow_of_isLogConcaveDensity hf (by positivity))).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (hf.isProbabilityDensity.nonneg x) s), abs_pow]
  exact rpow_mul_abs_log_pow_le hs le_rfl m (hf.isProbabilityDensity.nonneg x) le_rfl le_rfl

end TruncationAndTails

section FradeliziMadimanWang

private lemma integral_rpow_pos_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) {s : ℝ} (hs : 0 < s) :
    0 < ∫ x : ℝ, (f x) ^ s := by
  obtain ⟨x₀, hx₀_int⟩ := exists_interior_support_of_isLogConcaveDensity hf
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀_int)
  have hconc : ConcaveOn ℝ (Function.support f) (Real.log ∘ f) :=
    (isLogConcaveDensity_iff_concaveOn_log.mp hf).2.2
  have hx₀S : x₀ ∈ Function.support f := interior_subset hx₀_int
  have hfx₀ : 0 < f x₀ :=
    lt_of_le_of_ne (hf.isProbabilityDensity.nonneg x₀) (Ne.symm (Function.mem_support.mp hx₀S))
  set d : ℝ := δ / 2
  have hd_pos : 0 < d := half_pos hδ_pos
  have hleftS : x₀ - d ∈ Function.support f :=
    interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos]
      change δ / 2 < δ; linarith))
  have hrightS : x₀ + d ∈ Function.support f :=
    interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
      change δ / 2 < δ; linarith))
  have hfleft : 0 < f (x₀ - d) :=
    lt_of_le_of_ne (hf.isProbabilityDensity.nonneg _) (Ne.symm (Function.mem_support.mp hleftS))
  have hfright : 0 < f (x₀ + d) :=
    lt_of_le_of_ne (hf.isProbabilityDensity.nonneg _) (Ne.symm (Function.mem_support.mp hrightS))
  set m₀ : ℝ := min (f (x₀ - d)) (min (f x₀) (f (x₀ + d)))
  have hm₀_pos : 0 < m₀ := lt_min hfleft (lt_min hfx₀ hfright)
  have hge_Ioc : ∀ y ∈ Ioc (x₀ - d) (x₀ + d), m₀ ^ s ≤ (f y) ^ s := by
    intro y hy
    have hyS : y ∈ Function.support f :=
      hf.convex_support.segment_subset hleftS hrightS
        ⟨(x₀ + d - y) / (2 * d), (y - (x₀ - d)) / (2 * d),
          div_nonneg (by linarith [hy.2]) (by positivity),
          div_nonneg (by linarith [hy.1]) (by positivity),
          by field_simp [hd_pos.ne']; ring,
          by simp only [smul_eq_mul]; field_simp [hd_pos.ne']; ring⟩
    have hfy : 0 < f y :=
      lt_of_le_of_ne (hf.isProbabilityDensity.nonneg y) (Ne.symm (Function.mem_support.mp hyS))
    have hlog_ge : Real.log m₀ ≤ Real.log (f y) := by
      set a : ℝ := (x₀ + d - y) / (2 * d)
      set b : ℝ := (y - (x₀ - d)) / (2 * d)
      have ha : 0 ≤ a := div_nonneg (by linarith [hy.2]) (by positivity)
      have hb : 0 ≤ b := div_nonneg (by linarith [hy.1]) (by positivity)
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hd_pos.ne']; ring
      have hc := hconc.2 hleftS hrightS ha hb hab
      rw [show a • (x₀ - d) + b • (x₀ + d) = y by
          dsimp only [a, b]; simp only [smul_eq_mul]; field_simp [hd_pos.ne']; ring] at hc
      simp only [Function.comp_apply, smul_eq_mul] at hc
      have hl1 : Real.log m₀ ≤ Real.log (f (x₀ - d)) :=
        Real.log_le_log hm₀_pos (min_le_left _ _)
      have hl2 : Real.log m₀ ≤ Real.log (f (x₀ + d)) :=
        Real.log_le_log hm₀_pos ((min_le_right _ _).trans (min_le_right _ _))
      have hcomb_log : a * Real.log m₀ + b * Real.log m₀ = Real.log m₀ := by
        rw [← add_mul, hab, one_mul]
      nlinarith
    have hm₀_le : m₀ ≤ f y := (Real.log_le_log_iff hm₀_pos hfy).mp hlog_ge
    exact Real.rpow_le_rpow hm₀_pos.le hm₀_le hs.le
  have hint_pos : 0 < ∫ y in Ioc (x₀ - d) (x₀ + d), (f y) ^ s := by
    have hmono := setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_rpow_of_isLogConcaveDensity hf hs).integrableOn measurableSet_Ioc hge_Ioc
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at hmono
    exact lt_of_lt_of_le (mul_pos (by linarith) (Real.rpow_pos_of_pos hm₀_pos s)) hmono
  exact lt_of_lt_of_le hint_pos
    (setIntegral_le_integral (integrable_rpow_of_isLogConcaveDensity hf hs)
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (hf.isProbabilityDensity.nonneg x) s))

/-- Prékopa–Leindler concavity of the Rényi partition function `s ↦ log (s * ∫ x, (f x) ^ s)` on
`(0, ∞)` for any one-dimensional log-concave probability density `f` (Fradelizi–Madiman–Wang,
2016, Theorem 2.3). -/
theorem concaveOn_log_mul_integral_rpow_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun s ↦ Real.log (s * ∫ x : ℝ, (f x) ^ s)) := by
  refine ⟨convex_Ioi 0, fun s₀ hs₀ s₁ hs₁ a b ha hb hab ↦ ?_⟩
  rw [mem_Ioi] at hs₀ hs₁
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [show a = 1 by linarith]
  set sθ : ℝ := a * s₀ + b * s₁
  have hsθ : 0 < sθ := by positivity
  have ha_eq : a = 1 - b := by linarith
  have hb_lt1 : b < 1 := by linarith
  have hconc : ConcaveOn ℝ (Function.support f) (Real.log ∘ f) :=
    (isLogConcaveDensity_iff_concaveOn_log.mp hf).2.2
  have hf_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x)) :=
    measurable_of_Ioi fun r ↦ (hf.logConcave.convex_gt r).ordConnected.measurableSet
  let g : ℝ → ℝ → ℝ≥0∞ := fun s y ↦ ENNReal.ofReal ((f (y / s)) ^ s)
  have hg_meas : ∀ {s : ℝ}, 0 < s → Measurable (g s) := fun {s} _ ↦ by
    have h1 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (f (y / s))) :=
      hf_meas.comp (measurable_id.div_const s)
    convert h1.pow_const s using 1
    ext y
    exact (ENNReal.ofReal_rpow_of_nonneg (hf.isProbabilityDensity.nonneg _) (by positivity)).symm
  have hpoint : ∀ y₀ y₁ : ℝ,
      (g s₀ y₀) ^ (1 - b) * (g s₁ y₁) ^ b ≤ g sθ ((1 - b) • y₀ + b • y₁) := by
    intro y₀ y₁
    dsimp only [g]
    rw [ENNReal.ofReal_rpow_of_nonneg
        (Real.rpow_nonneg (hf.isProbabilityDensity.nonneg (y₀ / s₀)) s₀) (sub_nonneg.mpr hb_lt1.le),
      ENNReal.ofReal_rpow_of_nonneg
        (Real.rpow_nonneg (hf.isProbabilityDensity.nonneg (y₁ / s₁)) s₁) hb_pos.le,
      ← ENNReal.ofReal_mul
        (Real.rpow_nonneg (Real.rpow_nonneg (hf.isProbabilityDensity.nonneg _) _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy₀ : y₀ / s₀ ∈ Function.support f
    · by_cases hy₁ : y₁ / s₁ ∈ Function.support f
      · have hf₀ : 0 < f (y₀ / s₀) :=
          lt_of_le_of_ne (hf.isProbabilityDensity.nonneg _) (Ne.symm (Function.mem_support.mp hy₀))
        have hf₁ : 0 < f (y₁ / s₁) :=
          lt_of_le_of_ne (hf.isProbabilityDensity.nonneg _) (Ne.symm (Function.mem_support.mp hy₁))
        set lam : ℝ := a * s₀ / sθ
        set mu : ℝ := b * s₁ / sθ
        have hlam : 0 ≤ lam := by positivity
        have hmu : 0 ≤ mu := by positivity
        have hlam_mu : lam + mu = 1 := by
          dsimp only [lam, mu, sθ]; field_simp [hsθ.ne']
        have hcomb : lam • (y₀ / s₀) + mu • (y₁ / s₁) = ((1 - b) • y₀ + b • y₁) / sθ := by
          dsimp only [lam, mu]
          rw [← ha_eq]
          simp only [smul_eq_mul]
          field_simp [hs₀.ne', hs₁.ne', hsθ.ne']
        have hyθ : ((1 - b) • y₀ + b • y₁) / sθ ∈ Function.support f :=
          hcomb ▸ hf.convex_support.segment_subset hy₀ hy₁ ⟨lam, mu, hlam, hmu, hlam_mu, rfl⟩
        have hfθ : 0 < f (((1 - b) • y₀ + b • y₁) / sθ) :=
          lt_of_le_of_ne (hf.isProbabilityDensity.nonneg _) (Ne.symm (Function.mem_support.mp hyθ))
        have hc := hconc.2 hy₀ hy₁ hlam hmu hlam_mu
        rw [hcomb] at hc
        simp only [Function.comp_apply, smul_eq_mul] at hc
        rw [← Real.rpow_mul hf₀.le, ← Real.rpow_mul hf₁.le,
          Real.rpow_def_of_pos hf₀, Real.rpow_def_of_pos hf₁,
          Real.rpow_def_of_pos hfθ, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left hc hsθ.le
        dsimp only [lam, mu] at hmul
        rw [← ha_eq] at hmul
        field_simp [hsθ.ne'] at hmul
        simp only [smul_eq_mul]
        rw [← ha_eq]
        linarith
      · have h0 : f (y₁ / s₁) = 0 := Function.notMem_support.mp hy₁
        simp only [h0, Real.zero_rpow hs₁.ne', Real.zero_rpow hb_pos.ne', mul_zero]
        exact Real.rpow_nonneg (hf.isProbabilityDensity.nonneg _) _
    · have h0 : f (y₀ / s₀) = 0 := Function.notMem_support.mp hy₀
      simp only [h0, Real.zero_rpow hs₀.ne', Real.zero_rpow (sub_pos.mpr hb_lt1).ne', zero_mul]
      exact Real.rpow_nonneg (hf.isProbabilityDensity.nonneg _) _
  have hpl := (MeasureTheory.Measure.hasPrekopaLeindler_def (volume : Measure ℝ) b).mp
    (TauCeti.Real.hasPrekopaLeindler_volume hb_pos.le hb_lt1.le)
    (hg_meas hs₀) (hg_meas hs₁) (hg_meas hsθ) hpoint
  have hlint_eq : ∀ {s : ℝ}, 0 < s →
      ∫⁻ y : ℝ, g s y = ENNReal.ofReal (s * ∫ x : ℝ, (f x) ^ s) := by
    intro s hs
    have hint_s : Integrable (fun y : ℝ ↦ (f (y / s)) ^ s) volume :=
      (integrable_rpow_of_isLogConcaveDensity hf hs).comp_div hs.ne'
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (hf.isProbabilityDensity.nonneg _) _)]
    congr 1
    have hcomp := Measure.integral_comp_div (fun x : ℝ ↦ (f x) ^ s) s
    rw [hcomp, abs_of_pos hs, smul_eq_mul]
  rw [hlint_eq hs₀, hlint_eq hs₁, hlint_eq hsθ,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hs₀.le
      (integral_rpow_pos_of_isLogConcaveDensity hf hs₀).le) (sub_nonneg.mpr hb_lt1.le),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hs₁.le
      (integral_rpow_pos_of_isLogConcaveDensity hf hs₁).le) hb_pos.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hs₀.le
      (integral_rpow_pos_of_isLogConcaveDensity hf hs₀).le) _)] at hpl
  have hreal_pl : (s₀ * ∫ x : ℝ, (f x) ^ s₀) ^ (1 - b) * (s₁ * ∫ x : ℝ, (f x) ^ s₁) ^ b ≤
      sθ * ∫ x : ℝ, (f x) ^ sθ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hsθ.le
      (integral_rpow_pos_of_isLogConcaveDensity hf hsθ).le)).mp hpl
  have hp₀ : 0 < s₀ * ∫ x : ℝ, (f x) ^ s₀ :=
    mul_pos hs₀ (integral_rpow_pos_of_isLogConcaveDensity hf hs₀)
  have hp₁ : 0 < s₁ * ∫ x : ℝ, (f x) ^ s₁ :=
    mul_pos hs₁ (integral_rpow_pos_of_isLogConcaveDensity hf hs₁)
  have hlog_pl := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hp₀ _)
    (Real.rpow_pos_of_pos hp₁ _)) hreal_pl
  rw [Real.log_mul (Real.rpow_pos_of_pos hp₀ _).ne' (Real.rpow_pos_of_pos hp₁ _).ne',
    Real.log_rpow hp₀, Real.log_rpow hp₁, ← ha_eq] at hlog_pl
  simpa only [smul_eq_mul] using hlog_pl

private lemma hasDerivAt_integral_rpow_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, (f x) ^ s)
      (∫ x : ℝ, (f x) ^ s₀ * Real.log (f x)) s₀ := by
  set a : ℝ := s₀ / 2
  set b : ℝ := 2 * s₀
  have ha : 0 < a := half_pos hs₀
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  set K : ℝ := max 1 ((2 * (1 : ℝ) / a) ^ (1 : ℕ))
  let bound : ℝ → ℝ := fun x ↦ K * ((f x) ^ (a / 2) + (f x) ^ (b + (1 : ℕ)))
  have hbound_int : Integrable bound volume :=
    ((integrable_rpow_of_isLogConcaveDensity hf (half_pos ha)).add
      (integrable_rpow_of_isLogConcaveDensity hf (by positivity))).const_mul K
  have hnhds : Metric.ball s₀ (s₀ / 2) ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ (half_pos hs₀)
  have hF'_int : Integrable (fun x : ℝ ↦ (f x) ^ s₀ * Real.log (f x)) volume := by
    simpa [pow_one] using integrable_rpow_mul_log_pow_of_isLogConcaveDensity hf hs₀ 1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ (f x) ^ s) (F' := fun s x ↦ (f x) ^ s * Real.log (f x))
    hnhds ?_ (integrable_rpow_of_isLogConcaveDensity hf hs₀)
    hF'_int.aestronglyMeasurable ?_ hbound_int ?_).2
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    exact (hf.isProbabilityDensity.integrable.aemeasurable.pow_const s).aestronglyMeasurable
  · filter_upwards with x s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_pos : 0 < s := by linarith [abs_lt.mp hs]
    have hsa : a ≤ s := by dsimp only [a]; linarith [abs_lt.mp hs]
    have hsb : s ≤ b := by dsimp only [b]; linarith [abs_lt.mp hs]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (hf.isProbabilityDensity.nonneg x) s)]
    dsimp only [bound, K]
    simpa [pow_one] using
      rpow_mul_abs_log_pow_le ha hab 1 (hf.isProbabilityDensity.nonneg x) hsa hsb
  · filter_upwards with x s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_pos : 0 < s := by linarith [abs_lt.mp hs]
    rcases (hf.isProbabilityDensity.nonneg x).eq_or_lt with h0 | hpos
    · have hconst : (fun t : ℝ ↦ (f x) ^ t) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_ne.mem_nhds hs_pos.ne'] with t ht
        rw [← h0, Real.zero_rpow ht]
      convert (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hconst using 1
      rw [← h0, Real.zero_rpow hs_pos.ne', zero_mul]
    · simpa [mul_comm] using (HasDerivAt.const_rpow hpos (hasDerivAt_id s))

private lemma hasDerivAt_integral_rpow_mul_log_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, (f x) ^ s * Real.log (f x))
      (∫ x : ℝ, (f x) ^ s₀ * (Real.log (f x)) ^ 2) s₀ := by
  set a : ℝ := s₀ / 2
  set b : ℝ := 2 * s₀
  have ha : 0 < a := half_pos hs₀
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  set K : ℝ := max 1 ((2 * (2 : ℝ) / a) ^ (2 : ℕ))
  let bound : ℝ → ℝ := fun x ↦ K * ((f x) ^ (a / 2) + (f x) ^ (b + (2 : ℕ)))
  have hbound_int : Integrable bound volume :=
    ((integrable_rpow_of_isLogConcaveDensity hf (half_pos ha)).add
      (integrable_rpow_of_isLogConcaveDensity hf (by positivity))).const_mul K
  have hnhds : Metric.ball s₀ (s₀ / 2) ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ (half_pos hs₀)
  have hF_int : Integrable (fun x : ℝ ↦ (f x) ^ s₀ * Real.log (f x)) volume := by
    simpa [pow_one] using integrable_rpow_mul_log_pow_of_isLogConcaveDensity hf hs₀ 1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ (f x) ^ s * Real.log (f x))
    (F' := fun s x ↦ (f x) ^ s * (Real.log (f x)) ^ 2)
    hnhds ?_ hF_int
    (integrable_rpow_mul_log_pow_of_isLogConcaveDensity hf hs₀ 2).aestronglyMeasurable
    ?_ hbound_int ?_).2
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    exact ((hf.isProbabilityDensity.integrable.aemeasurable.pow_const s).mul
      hf.isProbabilityDensity.integrable.aemeasurable.log).aestronglyMeasurable
  · filter_upwards with x s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_pos : 0 < s := by linarith [abs_lt.mp hs]
    have hsa : a ≤ s := by dsimp only [a]; linarith [abs_lt.mp hs]
    have hsb : s ≤ b := by dsimp only [b]; linarith [abs_lt.mp hs]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (hf.isProbabilityDensity.nonneg x) s), abs_pow]
    exact rpow_mul_abs_log_pow_le ha hab 2 (hf.isProbabilityDensity.nonneg x) hsa hsb
  · filter_upwards with x s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_pos : 0 < s := by linarith [abs_lt.mp hs]
    rcases (hf.isProbabilityDensity.nonneg x).eq_or_lt with h0 | hpos
    · have hconst : (fun t : ℝ ↦ (f x) ^ t * Real.log (f x)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_ne.mem_nhds hs_pos.ne'] with t ht
        rw [← h0, Real.zero_rpow ht, zero_mul]
      convert (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hconst using 1
      rw [← h0, Real.zero_rpow hs_pos.ne', zero_mul]
    · simpa [mul_comm, mul_left_comm, mul_assoc, sq] using
        (HasDerivAt.const_rpow hpos (hasDerivAt_id s)).mul_const (Real.log (f x))

/-- **Fradelizi–Madiman–Wang Theorem 2.3 (2016)**: every one-dimensional log-concave probability
density `f : ℝ → ℝ` has Shannon differential varentropy at most `1`:
`shannonDiffVarentropy f ≤ 1`. -/
theorem shannonDiffVarentropy_le_one_of_isLogConcaveDensity {f : ℝ → ℝ}
    (hf : MeasureTheory.IsLogConcaveDensity f) :
    shannonDiffVarentropy f ≤ 1 := by
  let Z : ℝ → ℝ := fun s ↦ ∫ x : ℝ, (f x) ^ s
  let Z' : ℝ → ℝ := fun s ↦ ∫ x : ℝ, (f x) ^ s * Real.log (f x)
  let Z'' : ℝ → ℝ := fun s ↦ ∫ x : ℝ, (f x) ^ s * (Real.log (f x)) ^ 2
  let Φ : ℝ → ℝ := fun s ↦ Real.log (s * Z s)
  let Φ' : ℝ → ℝ := fun s ↦ s⁻¹ + Z' s / Z s
  have hZ_pos : ∀ {s : ℝ}, 0 < s → 0 < Z s := fun hs ↦
    integral_rpow_pos_of_isLogConcaveDensity hf hs
  have hΦ_deriv : ∀ {s : ℝ}, 0 < s → HasDerivAt Φ (Φ' s) s := by
    intro s hs
    have hZ := hasDerivAt_integral_rpow_of_isLogConcaveDensity hf hs
    have hmul : HasDerivAt (fun y : ℝ ↦ y * Z y) (1 * Z s + s * Z' s) s :=
      (hasDerivAt_id s).mul hZ
    have hlog := hmul.log (mul_pos hs (hZ_pos hs)).ne'
    convert hlog using 1
    change s⁻¹ + (∫ x, f x ^ s * Real.log (f x)) / (∫ x, f x ^ s) =
      (1 * (∫ x, f x ^ s) + s * ∫ x, f x ^ s * Real.log (f x)) * (s * ∫ x, f x ^ s)⁻¹
    field_simp [hs.ne', (hZ_pos hs).ne']
    rw [one_add_div (hZ_pos hs).ne']
  have hΦ'_deriv_one : HasDerivAt Φ' (-1 + (Z'' 1 * Z 1 - (Z' 1) ^ 2) / (Z 1) ^ 2) 1 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-1 : ℝ) 1 := by
      convert hasDerivAt_inv (one_ne_zero (α := ℝ)) using 1
      norm_num
    have hZ1 := hasDerivAt_integral_rpow_of_isLogConcaveDensity hf zero_lt_one
    have hZ'1 := hasDerivAt_integral_rpow_mul_log_of_isLogConcaveDensity hf zero_lt_one
    have hquot := hZ'1.div hZ1 (hZ_pos zero_lt_one).ne'
    convert h1.add hquot using 1
    ring
  have hconc := concaveOn_log_mul_integral_rpow_of_isLogConcaveDensity hf
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (-Φ) := hconc.neg
  have hmono : MonotoneOn (deriv (-Φ)) (Set.Ioi (0 : ℝ)) :=
    hconv.monotoneOn_deriv fun s hs ↦ ((hΦ_deriv hs).neg).differentiableAt
  have hanti : AntitoneOn Φ' (Set.Ioi (0 : ℝ)) := by
    intro s₁ hs₁ s₂ hs₂ h12
    have hm := hmono hs₁ hs₂ h12
    have hd1 : deriv (-Φ) s₁ = -Φ' s₁ := ((hΦ_deriv hs₁).neg).deriv
    have hd2 : deriv (-Φ) s₂ = -Φ' s₂ := ((hΦ_deriv hs₂).neg).deriv
    rw [hd1, hd2] at hm
    linarith
  have hnonpos : -1 + (Z'' 1 * Z 1 - (Z' 1) ^ 2) / (Z 1) ^ 2 ≤ 0 := by
    have htend := hΦ'_deriv_one.tendsto_slope_zero
    have htend_pos : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ' (1 + t) - Φ' 1)) (𝓝[>] 0)
        (𝓝 (-1 + (Z'' 1 * Z 1 - (Z' 1) ^ 2) / (Z 1) ^ 2)) :=
      htend.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
    refine le_of_tendsto htend_pos (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    rw [mem_Ioi] at ht
    have hle : Φ' (1 + t) ≤ Φ' 1 :=
      hanti (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (by linarith)) (by linarith)
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (sub_nonpos.mpr hle)
  have hZ1_eq : Z 1 = 1 := by
    dsimp only [Z]
    simp only [Real.rpow_one]
    exact hf.isProbabilityDensity.integral_eq_one
  have hZ'1_eq : Z' 1 = -shannonDiffEntropy f := by
    dsimp only [Z']
    simp only [Real.rpow_one, shannonDiffEntropy_def]
    ring
  have hZ''1_eq : Z'' 1 = ∫ x : ℝ, f x * (Real.log (f x)) ^ 2 := by
    dsimp only [Z'']
    simp only [Real.rpow_one]
  rw [hZ1_eq, hZ'1_eq, hZ''1_eq] at hnonpos
  rw [shannonDiffVarentropy_def]
  linarith [show (-shannonDiffEntropy f) ^ 2 = (shannonDiffEntropy f) ^ 2 by ring]

end FradeliziMadimanWang

section Examples

/-- The uniform density `(b - a)⁻¹` on `(a, b)` (`a < b`) is a log-concave probability density. -/
theorem isLogConcaveDensity_uniform_Ioo {a b : ℝ} (hab : a < b) :
    MeasureTheory.IsLogConcaveDensity
      (fun x : ℝ ↦ if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0) := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have heq : (fun x : ℝ ↦ if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0) =
      (Set.Ioo a b).indicator (fun _ ↦ (b - a)⁻¹) :=
    funext fun x ↦ by simp [Set.indicator_apply]
  rw [heq]
  refine isLogConcaveDensity_iff.mpr
    ⟨⟨fun x ↦ indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hlen.le) x,
      (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo, ?_⟩, ?_⟩
  · rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo_of_le hab.le,
      smul_eq_mul, mul_inv_cancel₀ hlen.ne']
  · have hof : (fun x : ℝ ↦ ENNReal.ofReal ((Set.Ioo a b).indicator (fun _ ↦ (b - a)⁻¹) x)) =
        (Set.Ioo a b).indicator (fun _ ↦ ENNReal.ofReal (b - a)⁻¹) := by
      ext x; by_cases hx : x ∈ Set.Ioo a b <;> simp [hx]
    rw [hof]
    exact (convex_Ioo a b).logConcave_indicator _

/-- The uniform density on `(a, b)` (`a < b`) has zero Shannon differential varentropy. -/
theorem shannonDiffVarentropy_uniform_Ioo {a b : ℝ} (hab : a < b) :
    shannonDiffVarentropy (fun x : ℝ ↦ if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0) = 0 := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  have h1 : (∫ x : ℝ, (if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0) *
      Real.log (if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0)) = -Real.log (b - a) := by
    have heq : (fun x : ℝ ↦ (if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0) *
        Real.log (if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0)) =
        (Set.Ioo a b).indicator (fun _ ↦ (b - a)⁻¹ * Real.log (b - a)⁻¹) := by
      ext x; by_cases hx : x ∈ Set.Ioo a b <;> simp [hx]
    rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo_of_le hab.le, smul_eq_mul, Real.log_inv]
    field_simp [hlen.ne']
  have h2 : (∫ x : ℝ, (if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0) *
      (Real.log (if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0)) ^ 2) = (Real.log (b - a)) ^ 2 := by
    have heq : (fun x : ℝ ↦ (if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0) *
        (Real.log (if x ∈ Set.Ioo a b then (b - a)⁻¹ else 0)) ^ 2) =
        (Set.Ioo a b).indicator (fun _ ↦ (b - a)⁻¹ * (Real.log (b - a)⁻¹) ^ 2) := by
      ext x; by_cases hx : x ∈ Set.Ioo a b <;> simp [hx]
    rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo_of_le hab.le, smul_eq_mul, Real.log_inv]
    field_simp [hlen.ne']
  rw [shannonDiffVarentropy_def, shannonDiffEntropy_def, h1, h2]
  ring

/-- The exponential density `x ↦ if 0 < x then r * exp (-r * x) else 0` (`r > 0`) is a
log-concave probability density. -/
theorem isLogConcaveDensity_exponential {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IsLogConcaveDensity
      (fun x : ℝ ↦ if 0 < x then r * Real.exp (-r * x) else 0) := by
  have hnn : ∀ x : ℝ, 0 ≤ if 0 < x then r * Real.exp (-r * x) else 0 := fun x ↦ by
    split_ifs <;> positivity
  have hint_ioi : IntegrableOn (fun x : ℝ ↦ r * Real.exp (-r * x)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -r < 0) 0).const_mul r
  have hint : Integrable (fun x : ℝ ↦ if 0 < x then r * Real.exp (-r * x) else 0) volume := by
    have heq : (fun x : ℝ ↦ if 0 < x then r * Real.exp (-r * x) else 0) =
        (Set.Ioi 0).indicator (fun x ↦ r * Real.exp (-r * x)) :=
      funext fun x ↦ by simp [Set.indicator_apply]
    rw [heq]
    exact hint_ioi.integrable_indicator measurableSet_Ioi
  have hmass : ∫ x : ℝ, (if 0 < x then r * Real.exp (-r * x) else 0) = 1 := by
    have heq : (fun x : ℝ ↦ if 0 < x then r * Real.exp (-r * x) else 0) =
        (Set.Ioi 0).indicator (fun x ↦ r * Real.exp (-r * x)) :=
      funext fun x ↦ by simp [Set.indicator_apply]
    rw [heq, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (by linarith : -r < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hr.ne']
  have hsupp : Function.support (fun x : ℝ ↦ if 0 < x then r * Real.exp (-r * x) else 0) =
      Set.Ioi 0 := by
    ext x; simp only [Function.mem_support, Set.mem_Ioi]
    split_ifs with hx <;> simp [hx, hr.ne', (Real.exp_pos _).ne']
  rw [isLogConcaveDensity_iff_concaveOn_log, hsupp]
  refine ⟨⟨hnn, hint, hmass⟩, convex_Ioi 0, ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩⟩
  rw [mem_Ioi] at hx hy
  have hxy : 0 < a * x + b * y := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · positivity
  simp only [Function.comp_apply, smul_eq_mul, hx, hy, hxy, ↓reduceIte,
    Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlin : a * (Real.log r + -r * x) + b * (Real.log r + -r * y) =
      (a + b) * Real.log r + -r * (a * x + b * y) := by ring
  rw [hlin, hab, one_mul]

/-- Sharpness of the Fradelizi–Madiman–Wang bound: every exponential probability density
`x ↦ if 0 < x then r * exp (-r * x) else 0` (`r > 0`) achieves `shannonDiffVarentropy = 1`. -/
theorem shannonDiffVarentropy_exponential {r : ℝ} (hr : 0 < r) :
    shannonDiffVarentropy (fun x : ℝ ↦ if 0 < x then r * Real.exp (-r * x) else 0) = 1 := by
  have ht_pow : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ (x ^ n) * Real.exp (-r * x)) atTop (𝓝 0) := by
    intro n
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_id.const_mul_atTop hr)
    have h1 := h0.const_mul (r⁻¹ ^ n)
    rw [mul_zero] at h1
    refine h1.congr fun x ↦ ?_
    simp only [Function.comp_apply, id_eq]
    calc r⁻¹ ^ n * ((r * x) ^ n * Real.exp (-(r * x)))
        = (r⁻¹ * r) ^ n * x ^ n * Real.exp (-r * x) := by
          simp only [mul_pow, mul_assoc, neg_mul]
      _ = x ^ n * Real.exp (-r * x) := by
          rw [inv_mul_cancel₀ hr.ne', one_pow, one_mul]
  have hlim1 : Tendsto (fun x : ℝ ↦ -(x / r + r⁻¹ ^ 2) * Real.exp (-r * x)) atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ -(x / r + r⁻¹ ^ 2) * Real.exp (-r * x)) =
        fun x ↦ (-r⁻¹) * (x ^ 1 * Real.exp (-r * x)) +
          (-r⁻¹ ^ 2) * (x ^ 0 * Real.exp (-r * x)) := by
      ext x; simp only [pow_one, pow_zero, one_mul]; ring
    rw [heq]
    convert ((ht_pow 1).const_mul (-r⁻¹)).add ((ht_pow 0).const_mul (-r⁻¹ ^ 2)) using 1
    simp
  have hderiv1 : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ ↦ -(y / r + r⁻¹ ^ 2) * Real.exp (-r * y))
        (x * Real.exp (-r * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y / r + r⁻¹ ^ 2)) (-r⁻¹) x := by
      have ha : HasDerivAt (fun y : ℝ ↦ y / r + r⁻¹ ^ 2) r⁻¹ x := by
        simpa using ((hasDerivAt_id x).div_const r).add_const (r⁻¹ ^ 2)
      exact ha.neg
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-r * y)) (Real.exp (-r * x) * (-r)) x := by
      have hm : HasDerivAt (fun y : ℝ ↦ -r * y) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      exact hm.exp
    convert h1.mul h2 using 1
    field_simp [hr.ne']
    ring
  have hint1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-r * x)) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (by fun_prop)
      (fun x hx ↦ hderiv1 x (Set.Ioi_subset_Ici_self hx))
      (fun x hx ↦ mul_nonneg (mem_Ioi.mp hx).le (Real.exp_pos _).le) hlim1
  have hint_x : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-r * x) = r⁻¹ ^ 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv1 hint1 hlim1
    simpa using h
  have hlim2 : Tendsto
      (fun x : ℝ ↦ -(x ^ 2 / r + 2 * x * r⁻¹ ^ 2 + 2 * r⁻¹ ^ 3) * Real.exp (-r * x))
      atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ -(x ^ 2 / r + 2 * x * r⁻¹ ^ 2 + 2 * r⁻¹ ^ 3) * Real.exp (-r * x)) =
        fun x ↦ ((-r⁻¹) * (x ^ 2 * Real.exp (-r * x)) +
          (-2 * r⁻¹ ^ 2) * (x ^ 1 * Real.exp (-r * x))) +
          (-2 * r⁻¹ ^ 3) * (x ^ 0 * Real.exp (-r * x)) := by
      ext x; simp only [pow_one, pow_zero, one_mul]; ring
    rw [heq]
    convert (((ht_pow 2).const_mul (-r⁻¹)).add
      ((ht_pow 1).const_mul (-2 * r⁻¹ ^ 2))).add ((ht_pow 0).const_mul (-2 * r⁻¹ ^ 3)) using 1
    simp
  have hderiv2 : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / r + 2 * y * r⁻¹ ^ 2 + 2 * r⁻¹ ^ 3) * Real.exp (-r * y))
        (x ^ 2 * Real.exp (-r * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / r + 2 * y * r⁻¹ ^ 2 + 2 * r⁻¹ ^ 3))
        (-(2 * x / r + 2 * r⁻¹ ^ 2)) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / r) (2 * x / r) x := by
        convert ((hasDerivAt_pow 2 x).div_const r) using 1
        ring
      have hl : HasDerivAt (fun y : ℝ ↦ 2 * y * r⁻¹ ^ 2) (2 * r⁻¹ ^ 2) x := by
        have hid : HasDerivAt (fun y : ℝ ↦ (2 * r⁻¹ ^ 2) * y) ((2 * r⁻¹ ^ 2) * 1) x :=
          (hasDerivAt_id x).const_mul (2 * r⁻¹ ^ 2)
        convert hid using 1
        · ext y; ring
        · ring
      exact ((hp.add hl).add_const (2 * r⁻¹ ^ 3)).neg
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-r * y)) (Real.exp (-r * x) * (-r)) x := by
      have hm : HasDerivAt (fun y : ℝ ↦ -r * y) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      exact hm.exp
    convert h1.mul h2 using 1
    field_simp [hr.ne']
    ring
  have hint2 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-r * x)) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg (by fun_prop)
      (fun x hx ↦ hderiv2 x (Set.Ioi_subset_Ici_self hx))
      (fun x _ ↦ mul_nonneg (sq_nonneg x) (Real.exp_pos _).le) hlim2
  have hint_x2 : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-r * x) = 2 * r⁻¹ ^ 3 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv2 hint2 hlim2
    simpa using h
  have hmass : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) = r⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith : -r < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hr.ne']
  have hint0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-r * x)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith : -r < 0) 0
  have hi_log1 : (∫ x : ℝ, (if 0 < x then r * Real.exp (-r * x) else 0) *
      Real.log (if 0 < x then r * Real.exp (-r * x) else 0)) = Real.log r - 1 := by
    have heq : (fun x : ℝ ↦ (if 0 < x then r * Real.exp (-r * x) else 0) *
        Real.log (if 0 < x then r * Real.exp (-r * x) else 0)) =
        (Set.Ioi 0).indicator (fun x ↦ (r * Real.log r) * Real.exp (-r * x) -
          r ^ 2 * (x * Real.exp (-r * x))) := by
      ext x
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte, Set.mem_Ioi, Set.indicator_of_mem,
          Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      · simp [hx]
    rw [heq, integral_indicator measurableSet_Ioi,
      integral_sub (hint0.const_mul _) (hint1.const_mul _),
      integral_const_mul, integral_const_mul, hmass, hint_x]
    field_simp [hr.ne']
  have hi_log2 : (∫ x : ℝ, (if 0 < x then r * Real.exp (-r * x) else 0) *
      (Real.log (if 0 < x then r * Real.exp (-r * x) else 0)) ^ 2) =
      (Real.log r) ^ 2 - 2 * Real.log r + 2 := by
    have heq : (fun x : ℝ ↦ (if 0 < x then r * Real.exp (-r * x) else 0) *
        (Real.log (if 0 < x then r * Real.exp (-r * x) else 0)) ^ 2) =
        (Set.Ioi 0).indicator (fun x ↦ ((r * (Real.log r) ^ 2) * Real.exp (-r * x) -
          (2 * r ^ 2 * Real.log r) * (x * Real.exp (-r * x))) +
          r ^ 3 * (x ^ 2 * Real.exp (-r * x))) := by
      ext x
      by_cases hx : 0 < x
      · simp only [hx, ↓reduceIte, Set.mem_Ioi, Set.indicator_of_mem,
          Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      · simp [hx]
    have h12 : IntegrableOn (fun x : ℝ ↦ (r * (Real.log r) ^ 2) * Real.exp (-r * x) -
        (2 * r ^ 2 * Real.log r) * (x * Real.exp (-r * x))) (Set.Ioi 0) volume :=
      (hint0.const_mul _).sub (hint1.const_mul _)
    have h3 : IntegrableOn (fun x : ℝ ↦ r ^ 3 * (x ^ 2 * Real.exp (-r * x))) (Set.Ioi 0) volume :=
      hint2.const_mul _
    rw [heq, integral_indicator measurableSet_Ioi]
    change ∫ x in Set.Ioi (0 : ℝ),
        (((r * (Real.log r) ^ 2) * Real.exp (-r * x) -
          (2 * r ^ 2 * Real.log r) * (x * Real.exp (-r * x))) +
          r ^ 3 * (x ^ 2 * Real.exp (-r * x))) = _
    rw [integral_add h12 h3,
      integral_sub (hint0.const_mul _) (hint1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hmass, hint_x, hint_x2]
    field_simp [hr.ne']
  rw [shannonDiffVarentropy_def, shannonDiffEntropy_def, hi_log1, hi_log2]
  ring

end Examples

end InformationTheory
