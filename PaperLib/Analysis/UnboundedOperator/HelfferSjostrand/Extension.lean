/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.HelfferSjostrand.Symbols
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Admissible Cutoffs, Almost-Analytic Extension, and Wedge Integrability

This module develops admissible Helffer–Sjöstrand cutoffs `LinearPMap.IsHelfferSjostrandCutoff`
(with the canonical smooth witness `LinearPMap.stdHelfferSjostrandCutoff`), the order-`q`
almost-analytic extension `LinearPMap.almostAnalyticExt` with bracket-rescaled vertical cutoff
`χ(y / ⟨x⟩)`, its Wirtinger derivative `LinearPMap.dbarAlmostAnalyticExt`, the partial
derivative formulas for Stokes/Cauchy–Green integration, and the uniform wedge bound yielding
2D `L¹(ℂ)` integrability of `‖∂̄ f̃(z)‖ * |z.im|⁻¹ ^ (p + 1)`.

## Main declarations

* **Cutoffs:** `LinearPMap.IsHelfferSjostrandCutoff`, `LinearPMap.isHelfferSjostrandCutoff_def`,
  `LinearPMap.IsHelfferSjostrandCutoff.exists_params`, `LinearPMap.stdHelfferSjostrandCutoff`,
  `LinearPMap.stdHelfferSjostrandCutoff_def`, `LinearPMap.stdHelfferSjostrandCutoff_of_abs_le_one`,
  `LinearPMap.stdHelfferSjostrandCutoff_of_two_le_abs`,
  `LinearPMap.isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff`.
* **Almost-analytic extension:** `LinearPMap.almostAnalyticExt`,
  `LinearPMap.almostAnalyticExt_def`, `LinearPMap.almostAnalyticExt_zero_y`,
  `LinearPMap.almostAnalyticExt_zero_f`, `LinearPMap.dbarAlmostAnalyticExt`,
  `LinearPMap.dbarAlmostAnalyticExt_def`, `LinearPMap.dbarAlmostAnalyticExt_zero_f`.
* **Derivatives, continuity, and Taylor bounds:** `LinearPMap.hasDerivAt_almostAnalyticExt_x`,
  `LinearPMap.hasDerivAt_almostAnalyticExt_y`, `LinearPMap.fx_add_I_mul_fy_eq_two_mul_dbar`,
  `LinearPMap.continuous_taylorSum`, `LinearPMap.continuous_almostAnalyticExt`,
  `LinearPMap.continuous_dbarAlmostAnalyticExt`, `LinearPMap.norm_taylorSum_le`.
* **Wedge bound and `L¹(ℂ)` integrability:**
  `LinearPMap.norm_dbarAlmostAnalyticExt_mul_abs_inv_pow_le`,
  `LinearPMap.integrable_dbarAlmostAnalyticExt_mul_abs_im_inv_pow`.

## References

* B. Helffer and J. Sjöstrand, *Équation de Schrödinger avec champ magnétique et équation de
  Harper*, in *Schrödinger Operators*, Lecture Notes in Phys. 345, Springer (1989), 118–197.
* E. B. Davies, *Spectral Theory and Differential Operators*, Cambridge Studies in Advanced
  Mathematics 42, Cambridge University Press (1995), Chapter 2.
* M. Dimassi and J. Sjöstrand, *Spectral Asymptotics in the Semi-Classical Limit*, London Math.
  Soc. Lecture Note Ser. 268, Cambridge University Press (1999), Chapter 8.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

namespace LinearPMap

section Cutoffs

/-- Admissible vertical cutoff for the Helffer–Sjöstrand extension: `C¹`, compactly supported,
and identically `1` on a neighborhood of `0`. -/
def IsHelfferSjostrandCutoff (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 0] 1

lemma isHelfferSjostrandCutoff_def (χ : ℝ → ℝ) :
    IsHelfferSjostrandCutoff χ ↔ ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ χ =ᶠ[𝓝 0] 1 := Iff.rfl

namespace IsHelfferSjostrandCutoff

lemma contDiff {χ : ℝ → ℝ} (hχ : IsHelfferSjostrandCutoff χ) : ContDiff ℝ 1 χ := hχ.1

lemma continuous {χ : ℝ → ℝ} (hχ : IsHelfferSjostrandCutoff χ) : Continuous χ := hχ.1.continuous

lemma continuous_deriv {χ : ℝ → ℝ} (hχ : IsHelfferSjostrandCutoff χ) : Continuous (deriv χ) :=
  hχ.1.continuous_deriv le_rfl

lemma differentiable {χ : ℝ → ℝ} (hχ : IsHelfferSjostrandCutoff χ) : Differentiable ℝ χ :=
  hχ.1.differentiable one_ne_zero

lemma hasCompactSupport {χ : ℝ → ℝ} (hχ : IsHelfferSjostrandCutoff χ) : HasCompactSupport χ :=
  hχ.2.1

lemma eventuallyEq_one_zero {χ : ℝ → ℝ} (hχ : IsHelfferSjostrandCutoff χ) : χ =ᶠ[𝓝 0] 1 := hχ.2.2

/-- Extract inner plateau radius `δ > 0`, outer support radius `R ≥ 1`, and uniform bound `M ≥ 0`
for an admissible cutoff `χ`. -/
lemma exists_params {χ : ℝ → ℝ} (hχ : IsHelfferSjostrandCutoff χ) :
    ∃ (δ R M : ℝ), 0 < δ ∧ 1 ≤ R ∧ 0 ≤ M ∧
      (∀ t, |t| ≤ δ → χ t = 1 ∧ deriv χ t = 0) ∧
      (∀ t, R ≤ |t| → χ t = 0 ∧ deriv χ t = 0) ∧
      (∀ t, |χ t| ≤ M ∧ |deriv χ t| ≤ M) := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hχ.eventuallyEq_one_zero
  obtain ⟨R₀, hR₀⟩ := (hχ.hasCompactSupport.image continuous_abs).bddAbove
  set R : ℝ := max 1 (R₀ + 1)
  obtain ⟨M₁, hM₁⟩ := hχ.continuous.bounded_above_of_compact_support hχ.hasCompactSupport
  obtain ⟨M₂, hM₂⟩ :=
    hχ.continuous_deriv.bounded_above_of_compact_support hχ.hasCompactSupport.deriv
  refine ⟨r / 2, R, max 0 (max M₁ M₂), half_pos hr_pos, le_max_left _ _, le_max_left _ _,
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have hmem : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
    have hev : χ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun s hs ↦ hr hs
    exact ⟨hr hmem, by rw [hev.deriv_eq, deriv_const']⟩
  · have hnot : t ∉ tsupport χ := fun hmem ↦ by
      have := hR₀ ⟨t, hmem, rfl⟩; linarith [le_max_right (1 : ℝ) (R₀ + 1)]
    have hev : χ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, by rw [hev.deriv_eq, deriv_const']⟩
  · exact ⟨(hM₁ t).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hM₂ t).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end IsHelfferSjostrandCutoff

/-- Canonical explicit smooth cutoff `t ↦ smoothTransition (2 - t) * smoothTransition (2 + t)`
equal to `1` on `[-1, 1]` and vanishing outside `(-2, 2)`. -/
@[expose] def stdHelfferSjostrandCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t)

lemma stdHelfferSjostrandCutoff_def (t : ℝ) :
    stdHelfferSjostrandCutoff t =
      Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t) := rfl

/-- On `[-1, 1]`, `stdHelfferSjostrandCutoff` is identically `1`. -/
lemma stdHelfferSjostrandCutoff_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    stdHelfferSjostrandCutoff t = 1 := by
  rw [stdHelfferSjostrandCutoff_def,
    Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp ht).2]),
    Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp ht).1]), mul_one]

/-- Outside `(-2, 2)`, `stdHelfferSjostrandCutoff` vanishes identically. -/
lemma stdHelfferSjostrandCutoff_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) :
    stdHelfferSjostrandCutoff t = 0 := by
  rw [stdHelfferSjostrandCutoff_def]
  rcases le_abs.mp ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - t ≤ 0), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 + t ≤ 0), mul_zero]

/-- `stdHelfferSjostrandCutoff` is an admissible Helffer–Sjöstrand cutoff. -/
theorem isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff :
    IsHelfferSjostrandCutoff stdHelfferSjostrandCutoff := by
  refine ⟨?_, ?_, ?_⟩
  · have hinf : ContDiff ℝ ∞ stdHelfferSjostrandCutoff :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
    exact hinf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  · refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) fun t ht ↦
      stdHelfferSjostrandCutoff_of_two_le_abs (by contrapose! ht; exact abs_le.mp ht.le)
  · refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      fun t ht ↦ stdHelfferSjostrandCutoff_of_abs_le_one
        (by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht.le)

end Cutoffs

section AlmostAnalytic

/-- Order-`q` almost-analytic extension with bracket-rescaled cutoff `χ(y / ⟨x⟩)`. -/
@[expose] def almostAnalyticExt (f χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) : ℂ :=
  (χ (y / realBracket x) : ℂ) * ∑ k ∈ Finset.range (q + 1),
    ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)

lemma almostAnalyticExt_def (f χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) :
    almostAnalyticExt f χ q x y =
      (χ (y / realBracket x) : ℂ) * ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ) := rfl

@[simp] lemma almostAnalyticExt_zero_y (f χ : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    almostAnalyticExt f χ q x 0 = (χ 0 : ℂ) * (f x : ℂ) := by
  rw [almostAnalyticExt_def, zero_div, Finset.sum_range_succ']; simp

@[simp] lemma almostAnalyticExt_zero_f (χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) :
    almostAnalyticExt 0 χ q x y = 0 := by
  simp [almostAnalyticExt_def, iteratedDeriv_const_zero]

/-- Wirtinger derivative `∂̄ = (1 / 2) * (∂_x + i ∂_y)` of `almostAnalyticExt f χ q`. -/
@[expose] def dbarAlmostAnalyticExt (f χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ *
    ((χ (y / realBracket x) : ℂ) *
        (((iteratedDeriv (q + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ q / (Nat.factorial q : ℂ)) +
      ((deriv χ (y / realBracket x) : ℝ) : ℂ) *
        ((-((x * y / realBracket x ^ 3 : ℝ) : ℂ)) + I * ((realBracket x)⁻¹ : ℂ)) *
        ∑ k ∈ Finset.range (q + 1),
          ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))

lemma dbarAlmostAnalyticExt_def (f χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) :
    dbarAlmostAnalyticExt f χ q x y =
      (2 : ℂ)⁻¹ *
        ((χ (y / realBracket x) : ℂ) *
            (((iteratedDeriv (q + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ q / (Nat.factorial q : ℂ)) +
          ((deriv χ (y / realBracket x) : ℝ) : ℂ) *
            ((-((x * y / realBracket x ^ 3 : ℝ) : ℂ)) + I * ((realBracket x)⁻¹ : ℂ)) *
            ∑ k ∈ Finset.range (q + 1),
              ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) := rfl

@[simp] lemma dbarAlmostAnalyticExt_zero_f (χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) :
    dbarAlmostAnalyticExt 0 χ q x y = 0 := by
  simp [dbarAlmostAnalyticExt_def, iteratedDeriv_const_zero]

/-- Horizontal partial derivative `∂_x (almostAnalyticExt f χ q)` for `f` of class `C^(q+1)` and
admissible `χ`. -/
lemma hasDerivAt_almostAnalyticExt_x {f χ : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1 : ℕ) f) (hχ : IsHelfferSjostrandCutoff χ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ almostAnalyticExt f χ q t y)
      (((deriv χ (y / realBracket x) * -(x * y / realBracket x ^ 3) : ℝ) : ℂ) *
          (∑ k ∈ Finset.range (q + 1),
            ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) +
        (χ (y / realBracket x) : ℂ) *
          ∑ k ∈ Finset.range (q + 1),
            ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
              (Nat.factorial k : ℂ)) x := by
  have hb : HasDerivAt (fun t : ℝ ↦ y / realBracket t) (-(x * y / realBracket x ^ 3)) x := by
    refine ((hasDerivAt_const x y).div (hasDerivAt_realBracket x)
      (realBracket_ne_zero x)).congr_deriv ?_
    field_simp [realBracket_ne_zero x]; ring
  have hχx := ((hχ.differentiable (y / realBracket x)).hasDerivAt.comp x hb).ofReal_comp
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f t : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))
      (∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) x :=
    HasDerivAt.fun_sum fun k hk ↦
      ((hasDerivAt_ofReal_iteratedDeriv hf (Finset.mem_range.mp hk) x).mul_const
        (((y : ℂ) * I) ^ k)).div_const (Nat.factorial k : ℂ)
  simpa only [almostAnalyticExt_def] using! hχx.mul hsum

/-- Vertical partial derivative `∂_y (almostAnalyticExt f χ q)` for an admissible cutoff `χ`. -/
lemma hasDerivAt_almostAnalyticExt_y {f χ : ℝ → ℝ} (hχ : IsHelfferSjostrandCutoff χ)
    (q : ℕ) (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ almostAnalyticExt f χ q x s)
      (((deriv χ (y / realBracket x) * (realBracket x)⁻¹ : ℝ) : ℂ) *
          (∑ k ∈ Finset.range (q + 1),
            ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) +
        (χ (y / realBracket x) : ℂ) *
          (I * ∑ k ∈ Finset.range q,
            ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
              (Nat.factorial k : ℂ))) y := by
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / realBracket x) (realBracket x)⁻¹ y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const (realBracket x)
  have hχy := ((hχ.differentiable (y / realBracket x)).hasDerivAt.comp y hdiv).ofReal_comp
  have hpoly : HasDerivAt
      (fun s : ℝ ↦ ∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f x : ℝ) : ℂ) * ((s : ℂ) * I) ^ k / (Nat.factorial k : ℂ))
      (I * ∑ k ∈ Finset.range q,
        ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) y := by
    have hterm : ∀ k ∈ Finset.range (q + 1),
        HasDerivAt (fun s : ℝ ↦ ((iteratedDeriv k f x : ℝ) : ℂ) * ((s : ℂ) * I) ^ k /
          (Nat.factorial k : ℂ))
          (if k = 0 then 0 else I * (((iteratedDeriv k f x : ℝ) : ℂ) *
            ((y : ℂ) * I) ^ (k - 1) / (Nat.factorial (k - 1) : ℂ))) y := fun k _ ↦ by
      rcases k with _ | k
      · simp [hasDerivAt_const]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hsI : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I y := by
          simpa using (hasDerivAt_id y).ofReal_comp.mul_const I
        have hmul := ((hsI.pow (k + 1)).const_mul ((iteratedDeriv (k + 1) f x : ℝ) : ℂ)).div_const
          (Nat.factorial (k + 1) : ℂ)
        refine hmul.congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    convert HasDerivAt.fun_sum hterm using 1
    rw [Finset.sum_range_succ', Finset.mul_sum]; simp
  simpa only [almostAnalyticExt_def] using! hχy.mul hpoly

/-- Algebraic Cauchy–Riemann identity `∂_x f̃ + i ∂_y f̃ = 2 ∂̄ f̃` connecting the partial
derivative formulas to `dbarAlmostAnalyticExt`. -/
lemma fx_add_I_mul_fy_eq_two_mul_dbar (f χ : ℝ → ℝ) (q : ℕ) (x y : ℝ) :
    (((deriv χ (y / realBracket x) * -(x * y / realBracket x ^ 3) : ℝ) : ℂ) *
          (∑ k ∈ Finset.range (q + 1),
            ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) +
        (χ (y / realBracket x) : ℂ) *
          ∑ k ∈ Finset.range (q + 1),
            ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
              (Nat.factorial k : ℂ)) +
      I * (((deriv χ (y / realBracket x) * (realBracket x)⁻¹ : ℝ) : ℂ) *
          (∑ k ∈ Finset.range (q + 1),
            ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) +
        (χ (y / realBracket x) : ℂ) *
          (I * ∑ k ∈ Finset.range q,
            ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k /
              (Nat.factorial k : ℂ))) =
      2 * dbarAlmostAnalyticExt f χ q x y := by
  have hsplit := Finset.sum_range_succ (fun k ↦
    ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) q
  rw [dbarAlmostAnalyticExt_def, hsplit]
  set S₁ := ∑ k ∈ Finset.range q,
    ((iteratedDeriv (k + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)
  set S₂ := ∑ k ∈ Finset.range (q + 1),
    ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)
  set Tq := ((iteratedDeriv (q + 1) f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ q / (Nat.factorial q : ℂ)
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv]
  calc _ = 2 * ((2 : ℂ)⁻¹ * ((χ (y / realBracket x) : ℂ) * Tq +
          ((deriv χ (y / realBracket x) : ℝ) : ℂ) *
            (-((x * y / realBracket x ^ 3 : ℝ) : ℂ) + I * ((realBracket x : ℂ))⁻¹) * S₂)) +
          (χ (y / realBracket x) : ℂ) * S₁ * (1 + I * I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- Joint continuity on `ℝ × ℝ` of the order-`m` complex Taylor polynomial when `f` is `C^n` and
`m ≤ n`. -/
lemma continuous_taylorSum {f : ℝ → ℝ} {n m : ℕ} (hf : ContDiff ℝ n f) (hm : m ≤ n) :
    Continuous (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range m,
      ((iteratedDeriv k f p.1 : ℝ) : ℂ) * ((p.2 : ℂ) * I) ^ k / (Nat.factorial k : ℂ)) :=
  continuous_finsetSum _ fun k hk ↦
    ((Complex.continuous_ofReal.comp ((hf.continuous_iteratedDeriv k (by
      exact_mod_cast (Finset.mem_range.mp hk).le.trans hm)).comp continuous_fst)).mul
      (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).pow k)).div_const _

/-- Joint continuity on `ℝ × ℝ` of the almost-analytic extension `almostAnalyticExt f χ q`. -/
@[fun_prop]
theorem continuous_almostAnalyticExt {f χ : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1 : ℕ) f) (hχ : IsHelfferSjostrandCutoff χ) :
    Continuous (fun p : ℝ × ℝ ↦ almostAnalyticExt f χ q p.1 p.2) :=
  (Complex.continuous_ofReal.comp (hχ.continuous.comp (continuous_snd.div
    (continuous_realBracket.comp continuous_fst) fun p ↦ realBracket_ne_zero p.1))).mul
    (continuous_taylorSum hf le_rfl)

/-- Joint continuity on `ℝ × ℝ` of `dbarAlmostAnalyticExt f χ q`. -/
@[fun_prop]
theorem continuous_dbarAlmostAnalyticExt {f χ : ℝ → ℝ} {q : ℕ}
    (hf : ContDiff ℝ (q + 1 : ℕ) f) (hχ : IsHelfferSjostrandCutoff χ) :
    Continuous (fun p : ℝ × ℝ ↦ dbarAlmostAnalyticExt f χ q p.1 p.2) := by
  simp_rw [dbarAlmostAnalyticExt_def]
  have hratio : Continuous (fun p : ℝ × ℝ ↦ p.2 / realBracket p.1) :=
    continuous_snd.div (continuous_realBracket.comp continuous_fst)
      fun p ↦ realBracket_ne_zero p.1
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (χ (p.2 / realBracket p.1) : ℂ) *
      (((iteratedDeriv (q + 1) f p.1 : ℝ) : ℂ) * ((p.2 : ℂ) * I) ^ q /
        (Nat.factorial q : ℂ))) :=
    (Complex.continuous_ofReal.comp (hχ.continuous.comp hratio)).mul
      (((Complex.continuous_ofReal.comp
        ((hf.continuous_iteratedDeriv (q + 1) le_rfl).comp continuous_fst)).mul
        (((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).pow q)).div_const _)
  have hcoeff : Continuous (fun p : ℝ × ℝ ↦
      (-((p.1 * p.2 / realBracket p.1 ^ 3 : ℝ) : ℂ)) + I * ((realBracket p.1)⁻¹ : ℂ)) :=
    (Complex.continuous_ofReal.comp ((continuous_fst.mul continuous_snd).div
      ((continuous_realBracket.comp continuous_fst).pow 3)
      fun p ↦ pow_ne_zero 3 (realBracket_ne_zero p.1))).neg.add
      (continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_realBracket.comp continuous_fst)).inv₀
        fun p ↦ Complex.ofReal_ne_zero.mpr (realBracket_ne_zero p.1)))
  exact continuous_const.mul (h1.add
    (((Complex.continuous_ofReal.comp (hχ.continuous_deriv.comp hratio)).mul hcoeff).mul
      (continuous_taylorSum hf le_rfl)))

/-- Norm bound on the order-`q` complex Taylor polynomial in a wedge `|y| ≤ R * B` (`B > 0`)
when `|f^(k)(x)| ≤ C * B^(ρ - k)`. -/
lemma norm_taylorSum_le {f : ℝ → ℝ} {ρ C R B x y : ℝ} {q : ℕ}
    (hC : ∀ k ≤ q, |iteratedDeriv k f x| ≤ C * B ^ (ρ - k))
    (hB0 : 0 < B) (hyR : |y| ≤ R * B) :
    ‖∑ k ∈ Finset.range (q + 1),
        ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ)‖ ≤
      (∑ k ∈ Finset.range (q + 1), C * R ^ k / (Nat.factorial k : ℝ)) * B ^ ρ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_I, mul_one, Complex.norm_natCast, Real.norm_eq_abs, Real.norm_eq_abs]
  have hk1 := hC k hkq
  have hk2 : |y| ^ k ≤ R ^ k * B ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hyR k
  have hpow : B ^ (ρ - k) * B ^ (k : ℝ) = B ^ ρ := by
    rw [← Real.rpow_add hB0, sub_add_cancel]
  have hnonneg : 0 ≤ C * B ^ (ρ - k) := (abs_nonneg _).trans hk1
  calc |iteratedDeriv k f x| * |y| ^ k / (Nat.factorial k : ℝ)
      ≤ (C * B ^ (ρ - k)) * (R ^ k * B ^ k) / (Nat.factorial k : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul hk1 hk2 (pow_nonneg (abs_nonneg y) k) hnonneg)
          (Nat.cast_nonneg _)
    _ = C * R ^ k / (Nat.factorial k : ℝ) * B ^ ρ := by
        rw [← Real.rpow_natCast B k, ← hpow]; ring

/-- Uniform wedge bound: for `p + 2 ≤ n`, `‖dbar f̃(x, y)‖ * |y|⁻¹^(p + 1)` vanishes outside
`|y| ≤ R ⟨x⟩` and is bounded inside the wedge by `K * ⟨x⟩^(ρ - p - 2)`. -/
theorem norm_dbarAlmostAnalyticExt_mul_abs_inv_pow_le {f χ : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hχ : IsHelfferSjostrandCutoff χ) (hp : p + 2 ≤ n) :
    ∃ (R K : ℝ), 1 ≤ R ∧ 0 ≤ K ∧
      (∀ x y : ℝ, R * realBracket x ≤ |y| → dbarAlmostAnalyticExt f χ (n - 1) x y = 0) ∧
      (∀ x y : ℝ, y ≠ 0 → |y| ≤ R * realBracket x →
        ‖dbarAlmostAnalyticExt f χ (n - 1) x y‖ * |y|⁻¹ ^ (p + 1) ≤
          K * realBracket x ^ (ρ - p - 2)) := by
  obtain ⟨δ, R, Mχ, hδ, hR1, hMχ, hinner, houter, hMbd⟩ := hχ.exists_params
  obtain ⟨C, hC0, hC⟩ := hf.exists_uniform_bound
  set q : ℕ := n - 1
  have hqn : q + 1 = n := by omega
  have hpq : p + 1 ≤ q := by omega
  set KA : ℝ := Mχ * C * R ^ (q - (p + 1)) / (Nat.factorial q : ℝ)
  set KB : ℝ := Mχ * (R + 1) * δ⁻¹ ^ (p + 1) *
    ∑ k ∈ Finset.range (q + 1), C * R ^ k / (Nat.factorial k : ℝ)
  refine ⟨R, 2⁻¹ * (KA + KB), hR1, by positivity, fun x y hy ↦ by
    have hr : R ≤ |y / realBracket x| := by
      rw [abs_div, abs_of_pos (realBracket_pos x)]; exact (le_div_iff₀ (realBracket_pos x)).mpr hy
    simp [dbarAlmostAnalyticExt_def, (houter _ hr).1, (houter _ hr).2], fun x y hy0 hyR ↦ ?_⟩
  have hbx_pos : 0 < realBracket x := realBracket_pos x
  have htermA :
      ‖(χ (y / realBracket x) : ℂ) * (((iteratedDeriv (q + 1) f x : ℝ) : ℂ) *
          ((y : ℂ) * I) ^ q / (Nat.factorial q : ℂ))‖ * |y|⁻¹ ^ (p + 1) ≤
        KA * realBracket x ^ (ρ - p - 2) := by
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_natCast, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |χ (y / realBracket x)| ≤ Mχ := (hMbd _).1
    have h2 : |iteratedDeriv (q + 1) f x| ≤ C * realBracket x ^ (ρ - n) := hqn ▸ hC n le_rfl x
    have h3 : |y| ^ q * |y|⁻¹ ^ (p + 1) = |y| ^ (q - (p + 1)) := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel hpq, pow_add]
      rw [inv_pow, ← div_eq_mul_inv, mul_div_cancel_right₀ _ (pow_ne_zero _ (abs_ne_zero.mpr hy0))]
    have h4 : |y| ^ (q - (p + 1)) ≤ R ^ (q - (p + 1)) * realBracket x ^ (q - (p + 1)) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg y) hyR _
    have hpow : realBracket x ^ (ρ - n) * realBracket x ^ ((q - (p + 1) : ℕ) : ℝ) =
        realBracket x ^ (ρ - p - 2) := by
      rw [← Real.rpow_add hbx_pos, Nat.cast_sub hpq]
      congr 1; push_cast; linarith [show (q : ℝ) + 1 = n by exact_mod_cast hqn]
    calc _ ≤ Mχ * ((C * realBracket x ^ (ρ - n)) * |y| ^ q / (Nat.factorial q : ℝ)) *
            |y|⁻¹ ^ (p + 1) := by gcongr
      _ = Mχ * C / (Nat.factorial q : ℝ) * realBracket x ^ (ρ - n) *
            (|y| ^ q * |y|⁻¹ ^ (p + 1)) := by ring
      _ ≤ Mχ * C / (Nat.factorial q : ℝ) * realBracket x ^ (ρ - n) *
            (R ^ (q - (p + 1)) * realBracket x ^ (q - (p + 1))) := by rw [h3]; gcongr
      _ = KA * (realBracket x ^ (ρ - n) * realBracket x ^ ((q - (p + 1) : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast]; simp only [KA]; ring
      _ = KA * realBracket x ^ (ρ - p - 2) := by rw [hpow]
  have htermB :
      ‖((deriv χ (y / realBracket x) : ℝ) : ℂ) *
          ((-((x * y / realBracket x ^ 3 : ℝ) : ℂ)) + I * ((realBracket x)⁻¹ : ℂ)) *
          (∑ k ∈ Finset.range (q + 1),
            ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))‖ *
          |y|⁻¹ ^ (p + 1) ≤ KB * realBracket x ^ (ρ - p - 2) := by
    by_cases hdy : |y / realBracket x| ≤ δ
    · rw [(hinner _ hdy).2, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero, zero_mul]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hbx_pos.le _)
    · push Not at hdy
      have hδy : δ * realBracket x ≤ |y| := by
        rw [abs_div, abs_of_pos hbx_pos] at hdy; exact ((lt_div_iff₀ hbx_pos).mp hdy).le
      have hinv_le : |y|⁻¹ ^ (p + 1) ≤ δ⁻¹ ^ (p + 1) * realBracket x ^ (-(p + 1 : ℝ)) := by
        have h1 : |y|⁻¹ ≤ δ⁻¹ * (realBracket x)⁻¹ := by
          rw [← mul_inv]; exact inv_anti₀ (mul_pos hδ hbx_pos) hδy
        calc |y|⁻¹ ^ (p + 1) ≤ (δ⁻¹ * (realBracket x)⁻¹) ^ (p + 1) :=
              pow_le_pow_left₀ (by positivity) h1 _
          _ = δ⁻¹ ^ (p + 1) * (realBracket x)⁻¹ ^ (p + 1) := mul_pow _ _ _
          _ = δ⁻¹ ^ (p + 1) * realBracket x ^ (-(p + 1 : ℝ)) := by
              rw [inv_pow (realBracket x) (p + 1), ← Real.rpow_natCast (realBracket x) (p + 1),
                ← Real.rpow_neg hbx_pos.le]; push_cast; rfl
      have hcoeff_le : ‖(-((x * y / realBracket x ^ 3 : ℝ) : ℂ)) + I * ((realBracket x)⁻¹ : ℂ)‖ ≤
          (R + 1) * (realBracket x)⁻¹ := by
        have hre : ‖-((x * y / realBracket x ^ 3 : ℝ) : ℂ)‖ ≤ R * (realBracket x)⁻¹ := by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
            abs_of_pos (pow_pos hbx_pos 3)]
          have hnum := mul_le_mul (abs_le_realBracket x) hyR (abs_nonneg y) hbx_pos.le
          calc |x| * |y| / realBracket x ^ 3
              ≤ (realBracket x * (R * realBracket x)) / realBracket x ^ 3 :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = R * (realBracket x)⁻¹ := by field_simp [hbx_pos.ne']
        have him : ‖I * ((realBracket x)⁻¹ : ℂ)‖ = (realBracket x)⁻¹ := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hbx_pos]
        exact (norm_add_le _ _).trans (by linarith)
      have hsum_le := norm_taylorSum_le (q := q) (fun k hk ↦ hC k (by omega) x) hbx_pos hyR
      have hpow_tot : (realBracket x)⁻¹ * realBracket x ^ ρ * realBracket x ^ (-(p + 1 : ℝ)) =
          realBracket x ^ (ρ - p - 2) := by
        rw [← Real.rpow_neg_one (realBracket x), ← Real.rpow_add hbx_pos, ← Real.rpow_add hbx_pos]
        congr 1; ring
      have hd_bd : ‖((deriv χ (y / realBracket x) : ℝ) : ℂ)‖ ≤ Mχ := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using (hMbd _).2
      have hnorm_prod :
          ‖((deriv χ (y / realBracket x) : ℝ) : ℂ) *
              ((-((x * y / realBracket x ^ 3 : ℝ) : ℂ)) + I * ((realBracket x)⁻¹ : ℂ)) *
              (∑ k ∈ Finset.range (q + 1),
                ((iteratedDeriv k f x : ℝ) : ℂ) * ((y : ℂ) * I) ^ k / (Nat.factorial k : ℂ))‖ ≤
            (Mχ * ((R + 1) * (realBracket x)⁻¹)) *
              ((∑ k ∈ Finset.range (q + 1), C * R ^ k / (Nat.factorial k : ℝ)) *
                realBracket x ^ ρ) :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul hd_bd hcoeff_le (norm_nonneg _) hMχ)) hsum_le (norm_nonneg _) (by positivity))
      refine (mul_le_mul hnorm_prod hinv_le (by positivity) (by positivity)).trans_eq ?_
      rw [← hpow_tot]; simp only [KB]; ring
  rw [dbarAlmostAnalyticExt_def, norm_mul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num,
    mul_assoc, mul_assoc (2 : ℝ)⁻¹ (KA + KB)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hadd := add_le_add htermA htermB
  rw [← add_mul] at hadd
  refine le_trans ?_
    (hadd.trans_eq (show _ = (KA + KB) * realBracket x ^ (ρ - p - 2) from by ring))
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

private lemma integrable_wedge_majorant {R K ρ : ℝ} {p : ℕ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hρ : ρ < 0) :
    Integrable (fun q : ℝ × ℝ ↦
      if |q.2| ≤ R * realBracket q.1 then K * realBracket q.1 ^ (ρ - p - 2) else 0) := by
  let M : ℝ × ℝ → ℝ := fun q ↦
    if |q.2| ≤ R * realBracket q.1 then K * realBracket q.1 ^ (ρ - p - 2) else 0
  have hS : MeasurableSet {q : ℝ × ℝ | |q.2| ≤ R * realBracket q.1} :=
    (isClosed_le continuous_snd.abs (continuous_const.mul
      (continuous_realBracket.comp continuous_fst))).measurableSet
  have hM_meas : Measurable M := Measurable.ite hS
    (measurable_const.mul ((measurable_realBracket.comp measurable_fst).pow_const _))
    measurable_const
  refine ⟨hM_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, Measure.volume_eq_prod]
  have hlen (x : ℝ) :
      ∫⁻ y : ℝ, ‖M (x, y)‖ₑ = ENNReal.ofReal (2 * R * K * realBracket x ^ (ρ - p - 1)) := by
    have heq : (fun y : ℝ ↦ ‖M (x, y)‖ₑ) =
        (Icc (-(R * realBracket x)) (R * realBracket x)).indicator
          (fun _ ↦ ENNReal.ofReal (K * realBracket x ^ (ρ - p - 2))) := by
      ext y; simp only [M, Set.indicator_apply, Set.mem_Icc, abs_le]
      by_cases h1 : -(R * realBracket x) ≤ y ∧ y ≤ R * realBracket x
      · simp [h1, Real.eNorm_of_nonneg (mul_nonneg hK (Real.rpow_nonneg (realBracket_pos x).le _))]
      · simp [h1]
    rw [heq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      show R * realBracket x - -(R * realBracket x) = 2 * R * realBracket x by ring,
      ← ENNReal.ofReal_mul (mul_nonneg hK (Real.rpow_nonneg (realBracket_pos x).le _))]
    congr 1
    have hpow : realBracket x ^ (ρ - p - 2) * realBracket x = realBracket x ^ (ρ - p - 1) := by
      conv_lhs => rhs; rw [← Real.rpow_one (realBracket x)]
      rw [← Real.rpow_add (realBracket_pos x)]; congr 1; ring
    calc K * realBracket x ^ (ρ - p - 2) * (2 * R * realBracket x)
        = 2 * R * K * (realBracket x ^ (ρ - p - 2) * realBracket x) := by ring
      _ = 2 * R * K * realBracket x ^ (ρ - p - 1) := by rw [hpow]
  rw [lintegral_prod _ hM_meas.eNorm.aemeasurable]; simp_rw [hlen]
  have hint_x := (integrable_realBracket_rpow (by linarith : ρ - p - 1 < -1)).const_mul (2 * R * K)
  have heq_x : (fun x : ℝ ↦ ENNReal.ofReal (2 * R * K * realBracket x ^ (ρ - p - 1))) =
      fun x : ℝ ↦ ‖2 * R * K * realBracket x ^ (ρ - p - 1)‖ₑ :=
    funext fun x ↦ (Real.eNorm_of_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (realBracket_pos x).le _))).symm
  rw [heq_x, ← hasFiniteIntegral_iff_eNorm]; exact hint_x.hasFiniteIntegral

/-- 2D `L¹(ℂ)` integrability of `‖dbar f̃(z)‖ * |z.im|⁻¹ ^ (p + 1)` when `p + 2 ≤ n` and
`ρ < 0`. -/
theorem integrable_dbarAlmostAnalyticExt_mul_abs_im_inv_pow {f χ : ℝ → ℝ} {ρ : ℝ} {n p : ℕ}
    (hf : IsHelfferSjostrandSymbol f ρ n) (hρ : ρ < 0) (hχ : IsHelfferSjostrandCutoff χ)
    (hp : p + 2 ≤ n) :
    Integrable
      (fun z : ℂ ↦ ‖dbarAlmostAnalyticExt f χ (n - 1) z.re z.im‖ * |z.im|⁻¹ ^ (p + 1)) := by
  obtain ⟨R, K, hR1, hK, hout, hbd⟩ := norm_dbarAlmostAnalyticExt_mul_abs_inv_pow_le hf hχ hp
  have hmaj_C : Integrable (fun z : ℂ ↦
      if |z.im| ≤ R * realBracket z.re then K * realBracket z.re ^ (ρ - p - 2) else 0) :=
    (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (g := fun q : ℝ × ℝ ↦
        if |q.2| ≤ R * realBracket q.1 then K * realBracket q.1 ^ (ρ - p - 2) else 0)).mpr
      (integrable_wedge_majorant (p := p) (zero_le_one.trans hR1) hK hρ)
  have hm_cont : ContinuousOn
      (fun z : ℂ ↦ ‖dbarAlmostAnalyticExt f χ (n - 1) z.re z.im‖ * |z.im|⁻¹ ^ (p + 1))
      {z : ℂ | z.im ≠ 0} :=
    (((continuous_dbarAlmostAnalyticExt (hf.contDiff.of_le (by exact_mod_cast (by omega :
      (n - 1 + 1 : ℕ) ≤ n))) hχ).comp
        (Complex.continuous_re.prodMk Complex.continuous_im)).norm.continuousOn).mul
      ((Complex.continuous_im.abs.continuousOn.inv₀ fun z hz ↦ abs_ne_zero.mpr hz).pow (p + 1))
  have hae_im : ∀ᵐ z : ℂ ∂volume, z ∈ {z : ℂ | z.im ≠ 0} :=
    ae_iff.mpr (by simpa using Complex.volume_setOf_im_eq 0)
  have haes : AEStronglyMeasurable
      (fun z : ℂ ↦ ‖dbarAlmostAnalyticExt f χ (n - 1) z.re z.im‖ * |z.im|⁻¹ ^ (p + 1)) volume := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_im]
    exact hm_cont.aestronglyMeasurable (isOpen_ne.preimage Complex.continuous_im).measurableSet
  refine hmaj_C.mono' haes ?_
  filter_upwards [hae_im] with z hz
  change z.im ≠ 0 at hz
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hle : |z.im| ≤ R * realBracket z.re
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]; exact hbd z.re z.im hz hle
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, hout z.re z.im (not_le.mp hle).le,
      norm_zero, zero_mul]

end AlmostAnalytic
end LinearPMap
end
