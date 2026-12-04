/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Van Leer's MC Slope Limiter and Jin–Xin MUSCL TVD Theory

Reusable second-order finite-volume slope-limiting and total-variation-diminishing (TVD)
infrastructure directly on `ℝ` and `ℤ → ℝ`. This module formalizes van Leer's Monotonized Central
(MC) slope limiter, Sweby TVD slope admissibility, the Jin–Xin characteristic decomposition and
second-order MUSCL conservative flux and time update, Harten's incremental representation, total
variation diminishing stability under $\lambda\,\Delta t \le \Delta x / 2$, the discrete maximum
principle under $\lambda\,\Delta t \le \Delta x / 4$, and non-vacuity and separation witnesses. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `NumericalAnalysis.FiniteVolume.mcLimiterSlope`: van Leer's Monotonized Central (MC) slope
  limiter via iterated two-argument `minmod`.
* `NumericalAnalysis.FiniteVolume.IsSwebyAdmissibleSlope`: Sweby TVD admissibility predicate for a
  cell slope in terms of $[0, 2]$-ratios against backward and forward differences.
* `NumericalAnalysis.FiniteVolume.jinXinCharPlus`,
  `NumericalAnalysis.FiniteVolume.jinXinCharMinus`: forward and backward Jin–Xin characteristic
  variables $(f(u) \pm \lambda u) / 2$ at local equilibrium.
* `NumericalAnalysis.FiniteVolume.jinXinMusclFlux`: second-order Jin–Xin MUSCL interface flux.
* `NumericalAnalysis.FiniteVolume.jinXinMusclStep`: explicit conservative second-order Jin–Xin
  MUSCL time update on `ℤ → ℝ`.

## Main results

* **MC limiter and Sweby admissibility**: `NumericalAnalysis.FiniteVolume.minmod_nest_eq_ite`,
  `NumericalAnalysis.FiniteVolume.dx_mul_mcLimiterSlope`,
  `NumericalAnalysis.FiniteVolume.mcLimiterSlope_const`,
  `NumericalAnalysis.FiniteVolume.mcLimiterSlope_affine`,
  `NumericalAnalysis.FiniteVolume.mcLimiterSlope_eq_zero_of_extremum`,
  `NumericalAnalysis.FiniteVolume.isSwebyAdmissibleSlope_zero`,
  `NumericalAnalysis.FiniteVolume.isSwebyAdmissibleSlope_mcLimiterSlope`.
* **Characteristic monotonicity and MUSCL flux properties**:
  `NumericalAnalysis.FiniteVolume.jinXinCharPlus_add_jinXinCharMinus`,
  `NumericalAnalysis.FiniteVolume.jinXinCharPlus_sub_jinXinCharMinus`,
  `NumericalAnalysis.FiniteVolume.lipschitz_of_subcharacteristic`,
  `NumericalAnalysis.FiniteVolume.jinXinCharPlus_mono`,
  `NumericalAnalysis.FiniteVolume.jinXinCharMinus_anti`,
  `NumericalAnalysis.FiniteVolume.abs_jinXinCharPlus_sub_add_abs_jinXinCharMinus_sub`,
  `NumericalAnalysis.FiniteVolume.jinXinMusclFlux_const`,
  `NumericalAnalysis.FiniteVolume.jinXinMusclFlux_zero_slopes`,
  `NumericalAnalysis.FiniteVolume.jinXinMusclStep_eq_conservativeUpdate`,
  `NumericalAnalysis.FiniteVolume.jinXinMusclStep_mc_const`,
  `NumericalAnalysis.FiniteVolume.abs_jinXinMusclFlux_sub_le`.
* **Harten incremental TVD and maximum principle**:
  `NumericalAnalysis.FiniteVolume.jinXinMusclStep_eq_char_increments`,
  `NumericalAnalysis.FiniteVolume.jinXinMusclStep_hartenIncremental`,
  `NumericalAnalysis.FiniteVolume.hasBoundedDiscreteTV_jinXinMusclStep`,
  `NumericalAnalysis.FiniteVolume.discreteTotalVariation_jinXinMusclStep_le`,
  `NumericalAnalysis.FiniteVolume.jinXinMusclStep_bounds`.
* **Non-vacuity and separation witnesses**:
  `NumericalAnalysis.FiniteVolume.isSwebyAdmissibleSlope_witness_affine`,
  `NumericalAnalysis.FiniteVolume.not_isSwebyAdmissibleSlope_unlimited_jump`.

## References

* B. van Leer, *Towards the ultimate conservative difference scheme. IV. A new approach to numerical
  convection*, J. Comput. Phys. **23** (1977), 276–299, `doi:10.1016/0021-9991(77)90095-x`.
* B. van Leer, *Towards the ultimate conservative difference scheme. V. A second-order sequel to
  Godunov's method*, J. Comput. Phys. **32** (1979), 101–136,
  `doi:10.1016/0021-9991(79)90145-1`.
* A. Harten, *High resolution schemes for hyperbolic conservation laws*, J. Comput. Phys. **49**
  (1983), 357–393, `doi:10.1016/0021-9991(83)90136-5`.
* P. K. Sweby, *High resolution schemes using flux limiters for hyperbolic conservation laws*,
  SIAM J. Numer. Anal. **21** (1984), 995–1011, `doi:10.1137/0721062`.
* S. Jin and Z. Xin, *The relaxation schemes for systems of conservation laws in arbitrary space
  dimensions*, Comm. Pure Appl. Math. **48** (1995), 235–276, `doi:10.1002/cpa.3160480303`.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press, 2002,
  `doi:10.1017/cbo9780511791253`.
* F. Bouchut, *Nonlinear Stability of Finite Volume Methods for Hyperbolic Conservation Laws*,
  Birkhäuser Basel, 2004, `doi:10.1007/b93802`.

## Tags

finite volume, MUSCL, TVD, MC slope limiter, Sweby admissibility, Jin–Xin relaxation,
Harten incremental form
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Nested Three-Argument Minmod Characterization and Van Leer MC Slope Limiter -/

section MCLimiter

/-- Piecewise sign-matching characterization of iterated two-argument `minmod`:
`minmod a (minmod b c)` returns $\min(a, b, c)$ if $a, b, c > 0$, $\max(a, b, c)$ if
$a, b, c < 0$, and $0$ otherwise. -/
theorem minmod_nest_eq_ite (a b c : ℝ) :
    minmod a (minmod b c) =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 := by
  rw [minmod_def, minmod_def]
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c
  · have hmin : 0 < min b c := lt_min hp.2.1 hp.2.2
    simp [hp.1, hp.2.1, hp.2.2, hmin]
  · by_cases hn : a < 0 ∧ b < 0 ∧ c < 0
    · have hmax : max b c < 0 := max_lt hn.2.1 hn.2.2
      have ha_pos : ¬ (0 < a) := by linarith [hn.1]
      have hb_pos : ¬ (0 < b) := by linarith [hn.2.1]
      have hc_pos : ¬ (0 < c) := by linarith [hn.2.2]
      have hm_pos : ¬ (0 < max b c) := by linarith
      simp [ha_pos, hb_pos, hc_pos, hn.1, hn.2.1, hn.2.2, hmax, hm_pos]
    · simp only [hp, ↓reduceIte, hn]
      by_cases hbc_p : 0 < b ∧ 0 < c
      · have ha : ¬ (0 < a) := fun h ↦ hp ⟨h, hbc_p.1, hbc_p.2⟩
        have hmin_n : ¬ (min b c < 0) := not_lt.mpr (lt_min hbc_p.1 hbc_p.2).le
        simp [hbc_p, ha, hmin_n]
      · by_cases hbc_n : b < 0 ∧ c < 0
        · have ha : ¬ (a < 0) := fun h ↦ hn ⟨h, hbc_n.1, hbc_n.2⟩
          have hmax_p : ¬ (0 < max b c) := not_lt.mpr (max_lt hbc_n.1 hbc_n.2).le
          simp [hbc_p, hbc_n, ha, hmax_p]
        · simp [hbc_p, hbc_n]

/-- Van Leer's (1979) Monotonized Central (MC) slope limiter on uniform spacing `dx`:
$$s_{\mathrm{MC}} = \mathrm{minmod}\Bigl(2\,\frac{w_C - w_L}{\Delta x},\;
  \mathrm{minmod}\Bigl(\frac{w_R - w_L}{2\,\Delta x},\;
  2\,\frac{w_R - w_C}{\Delta x}\Bigr)\Bigr).$$ -/
@[expose]
noncomputable def mcLimiterSlope (dx wL wC wR : ℝ) : ℝ :=
  minmod (2 * (wC - wL) / dx) (minmod ((wR - wL) / (2 * dx)) (2 * (wR - wC) / dx))

/-- Definitional unfolding of `mcLimiterSlope`. -/
theorem mcLimiterSlope_def (dx wL wC wR : ℝ) :
    mcLimiterSlope dx wL wC wR =
      minmod (2 * (wC - wL) / dx) (minmod ((wR - wL) / (2 * dx)) (2 * (wR - wC) / dx)) := rfl

/-- Scaling `mcLimiterSlope` by $\Delta x > 0$ expresses the cell slope increment directly in terms
of one-sided differences $d_- = w_C - w_L$ and $d_+ = w_R - w_C$. -/
theorem dx_mul_mcLimiterSlope {dx : ℝ} (hdx : 0 < dx) (wL wC wR : ℝ) :
    dx * mcLimiterSlope dx wL wC wR =
      minmod (2 * (wC - wL)) (minmod ((wR - wL) / 2) (2 * (wR - wC))) := by
  rw [mcLimiterSlope_def,
    show 2 * (wC - wL) / dx = (2 * (wC - wL)) / dx by ring,
    show (wR - wL) / (2 * dx) = ((wR - wL) / 2) / dx by ring,
    show 2 * (wR - wC) / dx = (2 * (wR - wC)) / dx by ring,
    minmod_div_of_pos hdx, minmod_div_of_pos hdx, mul_div_cancel₀ _ hdx.ne']

/-- Vanishing of `mcLimiterSlope` on constant states. -/
@[simp, grind =]
theorem mcLimiterSlope_const (dx w : ℝ) : mcLimiterSlope dx w w w = 0 := by
  simp [mcLimiterSlope]

/-- Second-order exactness of `mcLimiterSlope` on affine states for $\Delta x > 0$. -/
theorem mcLimiterSlope_affine {dx : ℝ} (hdx : 0 < dx) (a s : ℝ) :
    mcLimiterSlope dx (a - s * dx) a (a + s * dx) = s := by
  rw [mcLimiterSlope_def,
    show 2 * (a - (a - s * dx)) / dx = 2 * s by field_simp [hdx.ne']; ring,
    show (a + s * dx - (a - s * dx)) / (2 * dx) = s by field_simp [hdx.ne']; ring,
    show 2 * (a + s * dx - a) / dx = 2 * s by field_simp [hdx.ne']; ring]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [minmod_nest_eq_ite]
    split_ifs with h1 h2
    · linarith [h1.2.1]
    · rw [max_eq_left (by linarith : 2 * s ≤ s), max_eq_right (by linarith : 2 * s ≤ s)]
    · exfalso; exact h2 ⟨by linarith, hs, by linarith⟩
  · simp
  · rw [minmod_nest_eq_ite]
    split_ifs with h1 h2
    · rw [min_eq_left (by linarith : s ≤ 2 * s), min_eq_right (by linarith : s ≤ 2 * s)]
    · linarith [h2.2.1]
    · exfalso; exact h1 ⟨by linarith, hs, by linarith⟩

/-- Extremum clipping: `mcLimiterSlope` vanishes whenever $(w_C - w_L)(w_R - w_C) \le 0$. -/
theorem mcLimiterSlope_eq_zero_of_extremum (dx : ℝ) {wL wC wR : ℝ}
    (hext : (wC - wL) * (wR - wC) ≤ 0) : mcLimiterSlope dx wL wC wR = 0 := by
  rw [mcLimiterSlope_def, minmod_nest_eq_ite]
  have hprod : (2 * (wC - wL) / dx) * (2 * (wR - wC) / dx) ≤ 0 := by
    rw [show (2 * (wC - wL) / dx) * (2 * (wR - wC) / dx) =
      4 * ((wC - wL) * (wR - wC)) / dx ^ 2 by ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg dx)
  split_ifs with hp hn
  · linarith [mul_pos hp.1 hp.2.2]
  · linarith [mul_pos_of_neg_of_neg hn.1 hn.2.2]
  · rfl

/-- Sweby (1984) TVD slope admissibility predicate for a reconstructed cell slope `s` on uniform
spacing `dx` with left, center, and right values `wL`, `wC`, `wR`: the slope increment
$\Delta x\,s$ is simultaneously a $[0, 2]$-multiple of the forward difference $w_R - w_C$ and of the
backward difference $w_C - w_L$. This formulation avoids ratio divisions at zero differences and
accommodates both interior limited slopes and zeroed boundary slopes. -/
@[expose]
def IsSwebyAdmissibleSlope (dx wL wC wR s : ℝ) : Prop :=
  (∃ φ ∈ Set.Icc (0 : ℝ) 2, dx * s = φ * (wR - wC)) ∧
    (∃ ψ ∈ Set.Icc (0 : ℝ) 2, dx * s = ψ * (wC - wL))

/-- Definitional unfolding of `IsSwebyAdmissibleSlope`. -/
@[grind =]
theorem isSwebyAdmissibleSlope_iff (dx wL wC wR s : ℝ) :
    IsSwebyAdmissibleSlope dx wL wC wR s ↔
      (∃ φ ∈ Set.Icc (0 : ℝ) 2, dx * s = φ * (wR - wC)) ∧
        (∃ ψ ∈ Set.Icc (0 : ℝ) 2, dx * s = ψ * (wC - wL)) := Iff.rfl

/-- Zero slope $s = 0$ (as used at domain/coupling boundaries) is always Sweby TVD admissible. -/
theorem isSwebyAdmissibleSlope_zero (dx wL wC wR : ℝ) :
    IsSwebyAdmissibleSlope dx wL wC wR 0 :=
  ⟨⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩, ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩⟩

/-- Van Leer's MC slope limiter `mcLimiterSlope` is Sweby TVD admissible for every $\Delta x > 0$.
-/
theorem isSwebyAdmissibleSlope_mcLimiterSlope {dx : ℝ} (hdx : 0 < dx) (wL wC wR : ℝ) :
    IsSwebyAdmissibleSlope dx wL wC wR (mcLimiterSlope dx wL wC wR) := by
  -- Step 1: Scale `dx * mcLimiterSlope` and handle positive, negative, and mixed-sign regimes.
  rw [isSwebyAdmissibleSlope_iff, dx_mul_mcLimiterSlope hdx]
  set dL : ℝ := wC - wL
  set dR : ℝ := wR - wC
  set m : ℝ := minmod (2 * dL) (minmod ((wR - wL) / 2) (2 * dR))
  by_cases hp : 0 < dL ∧ 0 < dR
  · have hm_val : m = min (2 * dL) (min ((wR - wL) / 2) (2 * dR)) := by
      dsimp only [m]; rw [minmod_nest_eq_ite]
      split_ifs with h1 h2
      · rfl
      · exfalso; linarith [h2.1, hp.1]
      · exfalso; exact h1 ⟨by linarith, by linarith, by linarith⟩
    have hm_pos : 0 < m := by
      rw [hm_val]; exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hm_le_dR : m ≤ 2 * dR := by
      rw [hm_val]; exact (min_le_right _ _).trans (min_le_right _ _)
    have hm_le_dL : m ≤ 2 * dL := by
      rw [hm_val]; exact min_le_left _ _
    refine ⟨⟨m / dR, ⟨div_nonneg hm_pos.le hp.2.le, (div_le_iff₀ hp.2).mpr hm_le_dR⟩,
        (div_mul_cancel₀ m hp.2.ne').symm⟩,
      ⟨m / dL, ⟨div_nonneg hm_pos.le hp.1.le, (div_le_iff₀ hp.1).mpr hm_le_dL⟩,
        (div_mul_cancel₀ m hp.1.ne').symm⟩⟩
  · by_cases hn : dL < 0 ∧ dR < 0
    · have hm_val : m = max (2 * dL) (max ((wR - wL) / 2) (2 * dR)) := by
        dsimp only [m]; rw [minmod_nest_eq_ite]
        split_ifs with h1 h2
        · exfalso; linarith [h1.1, hn.1]
        · rfl
        · exfalso; exact h2 ⟨by linarith, by linarith, by linarith⟩
      have hm_neg : m < 0 := by
        rw [hm_val]; exact max_lt (by linarith) (max_lt (by linarith) (by linarith))
      have hdR_le_m : 2 * dR ≤ m := by
        rw [hm_val]; exact (le_max_right _ _).trans (le_max_right _ _)
      have hdL_le_m : 2 * dL ≤ m := by
        rw [hm_val]; exact le_max_left _ _
      refine ⟨⟨m / dR, ⟨div_nonneg_of_nonpos hm_neg.le hn.2.le,
          (div_le_iff_of_neg hn.2).mpr hdR_le_m⟩, (div_mul_cancel₀ m hn.2.ne).symm⟩,
        ⟨m / dL, ⟨div_nonneg_of_nonpos hm_neg.le hn.1.le,
          (div_le_iff_of_neg hn.1).mpr hdL_le_m⟩, (div_mul_cancel₀ m hn.1.ne).symm⟩⟩
    · have hm_zero : m = 0 := by
        dsimp only [m]; rw [minmod_nest_eq_ite]
        split_ifs with h1 h2
        · exact False.elim (hp ⟨by linarith [h1.1], by linarith [h1.2.2]⟩)
        · exact False.elim (hn ⟨by linarith [h2.1], by linarith [h2.2.2]⟩)
        · rfl
      rw [hm_zero]
      exact ⟨⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩, ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩⟩

end MCLimiter

/-! ### 2. Jin–Xin Characteristic Variables and Second-Order MUSCL Scheme -/

section JinXinMuscl

/-- Forward Jin–Xin characteristic variable $w^+(u) = \frac{1}{2}(f(u) + \lambda u)$ at local
equilibrium $v = f(u)$. -/
@[expose]
noncomputable def jinXinCharPlus (f : ℝ → ℝ) (lam u : ℝ) : ℝ :=
  (f u + lam * u) / 2

/-- Backward Jin–Xin characteristic variable $w^-(u) = \frac{1}{2}(f(u) - \lambda u)$ at local
equilibrium $v = f(u)$. -/
@[expose]
noncomputable def jinXinCharMinus (f : ℝ → ℝ) (lam u : ℝ) : ℝ :=
  (f u - lam * u) / 2

/-- Definitional unfolding of `jinXinCharPlus`. -/
theorem jinXinCharPlus_def (f : ℝ → ℝ) (lam u : ℝ) :
    jinXinCharPlus f lam u = (f u + lam * u) / 2 := rfl

/-- Definitional unfolding of `jinXinCharMinus`. -/
theorem jinXinCharMinus_def (f : ℝ → ℝ) (lam u : ℝ) :
    jinXinCharMinus f lam u = (f u - lam * u) / 2 := rfl

/-- Sum identity $w^+(u) + w^-(u) = f(u)$. -/
@[simp, grind =]
theorem jinXinCharPlus_add_jinXinCharMinus (f : ℝ → ℝ) (lam u : ℝ) :
    jinXinCharPlus f lam u + jinXinCharMinus f lam u = f u := by
  rw [jinXinCharPlus_def, jinXinCharMinus_def]; ring

/-- Difference identity $w^+(u) - w^-(u) = \lambda u$. -/
@[simp, grind =]
theorem jinXinCharPlus_sub_jinXinCharMinus (f : ℝ → ℝ) (lam u : ℝ) :
    jinXinCharPlus f lam u - jinXinCharMinus f lam u = lam * u := by
  rw [jinXinCharPlus_def, jinXinCharMinus_def]; ring

/-- Subcharacteristic Lipschitz condition from derivative bounds $-\lambda \le f'(u) \le \lambda$.
-/
theorem lipschitz_of_subcharacteristic {f : ℝ → ℝ} {lam : ℝ}
    (hf_diff : Differentiable ℝ f) (hsub : ∀ u : ℝ, -lam ≤ deriv f u ∧ deriv f u ≤ lam) :
    ∀ a b : ℝ, |f b - f a| ≤ lam * |b - a| := by
  intro a b
  have hbd : ∀ u ∈ Set.univ, ‖deriv f u‖ ≤ lam := fun u _ ↦ by
    rw [Real.norm_eq_abs, abs_le]; exact hsub u
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ ↦ hf_diff u) hbd convex_univ
      (Set.mem_univ a) (Set.mem_univ b)

/-- Under the subcharacteristic bound $|f(b) - f(a)| \le \lambda |b - a|$, the forward
characteristic map $u \mapsto w^+(u) = \frac{1}{2}(f(u) + \lambda u)$ is monotone nondecreasing. -/
theorem jinXinCharPlus_mono {f : ℝ → ℝ} {lam : ℝ}
    (hsub : ∀ a b : ℝ, |f b - f a| ≤ lam * |b - a|) {a b : ℝ} (hab : a ≤ b) :
    jinXinCharPlus f lam a ≤ jinXinCharPlus f lam b := by
  have hlip := abs_le.mp ((hsub a b).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]))
  rw [jinXinCharPlus_def, jinXinCharPlus_def]
  linarith [hlip.1]

/-- Under the subcharacteristic bound $|f(b) - f(a)| \le \lambda |b - a|$, the backward
characteristic map $u \mapsto w^-(u) = \frac{1}{2}(f(u) - \lambda u)$ is antitone (monotone
nonincreasing). -/
theorem jinXinCharMinus_anti {f : ℝ → ℝ} {lam : ℝ}
    (hsub : ∀ a b : ℝ, |f b - f a| ≤ lam * |b - a|) {a b : ℝ} (hab : a ≤ b) :
    jinXinCharMinus f lam b ≤ jinXinCharMinus f lam a := by
  have hlip := abs_le.mp ((hsub a b).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]))
  rw [jinXinCharMinus_def, jinXinCharMinus_def]
  linarith [hlip.2]

/-- Exact total-variation splitting across characteristic variables under the subcharacteristic
condition: $|w^+(b) - w^+(a)| + |w^-(b) - w^-(a)| = \lambda |b - a|$. -/
theorem abs_jinXinCharPlus_sub_add_abs_jinXinCharMinus_sub {f : ℝ → ℝ} {lam : ℝ}
    (hsub : ∀ a b : ℝ, |f b - f a| ≤ lam * |b - a|) (a b : ℝ) :
    |jinXinCharPlus f lam b - jinXinCharPlus f lam a| +
      |jinXinCharMinus f lam b - jinXinCharMinus f lam a| = lam * |b - a| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (jinXinCharPlus_mono hsub hab)),
      abs_of_nonpos (sub_nonpos.mpr (jinXinCharMinus_anti hsub hab)),
      abs_of_nonneg (sub_nonneg.mpr hab), jinXinCharPlus_def, jinXinCharPlus_def,
      jinXinCharMinus_def, jinXinCharMinus_def]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (jinXinCharPlus_mono hsub hba)),
      abs_of_nonneg (sub_nonneg.mpr (jinXinCharMinus_anti hsub hba)),
      abs_of_nonpos (sub_nonpos.mpr hba), jinXinCharPlus_def, jinXinCharPlus_def,
      jinXinCharMinus_def, jinXinCharMinus_def]
    ring

/-- Second-order Jin–Xin MUSCL numerical flux at a cell interface:
$$F^{\mathrm{MUSCL}}_{j + 1/2} = \frac{1}{2}(f(u_L) + f(u_R)) - \frac{\lambda}{2}(u_R - u_L) -
  \frac{\Delta x}{2}(s^-_R - s^+_L).$$ -/
@[expose]
noncomputable def jinXinMusclFlux (f : ℝ → ℝ) (lam dx uL uR sPlusL sMinusR : ℝ) : ℝ :=
  (f uL + f uR) / 2 - (lam / 2) * (uR - uL) - (dx / 2) * (sMinusR - sPlusL)

/-- Definitional unfolding of `jinXinMusclFlux`. -/
theorem jinXinMusclFlux_def (f : ℝ → ℝ) (lam dx uL uR sPlusL sMinusR : ℝ) :
    jinXinMusclFlux f lam dx uL uR sPlusL sMinusR =
      (f uL + f uR) / 2 - (lam / 2) * (uR - uL) - (dx / 2) * (sMinusR - sPlusL) := rfl

/-- Consistency of `jinXinMusclFlux` on constant states (where reconstructed slopes vanish). -/
@[simp, grind =]
theorem jinXinMusclFlux_const (f : ℝ → ℝ) (lam dx u : ℝ) :
    jinXinMusclFlux f lam dx u u 0 0 = f u := by
  rw [jinXinMusclFlux_def]; ring

/-- Reduction of `jinXinMusclFlux` to `laxFriedrichsFlux` when slopes vanish. -/
theorem jinXinMusclFlux_zero_slopes (f : ℝ → ℝ) (lam dx uL uR : ℝ) :
    jinXinMusclFlux f lam dx uL uR 0 0 = laxFriedrichsFlux f lam uL uR := by
  rw [jinXinMusclFlux_def, laxFriedrichsFlux_def, smul_eq_mul, smul_eq_mul]; ring

/-- Second-order Jin–Xin MUSCL explicit time update on $\mathbb{Z}$:
$$u_j^{n+1} = u_j^n - \frac{\Delta t}{2\,\Delta x}\bigl(f(u_{j+1}^n) - f(u_{j-1}^n)\bigr) +
  \frac{\lambda\,\Delta t}{2\,\Delta x}\bigl(u_{j+1}^n - 2 u_j^n + u_{j-1}^n\bigr) +
  \frac{\Delta t}{2}\bigl(s_{j+1}^{n-} - (s_j^{n+} + s_j^{n-}) + s_{j-1}^{n+}\bigr).$$ -/
@[expose]
noncomputable def jinXinMusclStep (f : ℝ → ℝ) (lam dt dx : ℝ)
    (sPlus sMinus u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j - (dt / (2 * dx)) * (f (u (j + 1)) - f (u (j - 1))) +
    (lam * dt / (2 * dx)) * (u (j + 1) - 2 * u j + u (j - 1)) +
    (dt / 2) * (sMinus (j + 1) - (sPlus j + sMinus j) + sPlus (j - 1))

/-- Definitional unfolding of `jinXinMusclStep`. -/
theorem jinXinMusclStep_def (f : ℝ → ℝ) (lam dt dx : ℝ) (sPlus sMinus u : ℤ → ℝ) (j : ℤ) :
    jinXinMusclStep f lam dt dx sPlus sMinus u j =
      u j - (dt / (2 * dx)) * (f (u (j + 1)) - f (u (j - 1))) +
        (lam * dt / (2 * dx)) * (u (j + 1) - 2 * u j + u (j - 1)) +
        (dt / 2) * (sMinus (j + 1) - (sPlus j + sMinus j) + sPlus (j - 1)) := rfl

/-- Exact conservative form of `jinXinMusclStep` for $\Delta x \neq 0$. -/
theorem jinXinMusclStep_eq_conservativeUpdate (f : ℝ → ℝ) (lam dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (sPlus sMinus u : ℤ → ℝ) (j : ℤ) :
    jinXinMusclStep f lam dt dx sPlus sMinus u j =
      conservativeUpdate dt dx u
        (fun k ↦ jinXinMusclFlux f lam dx (u k) (u (k + 1)) (sPlus k) (sMinus (k + 1))) j := by
  rw [jinXinMusclStep_def, conservativeUpdate_def, smul_eq_mul,
    jinXinMusclFlux_def, jinXinMusclFlux_def, sub_add_cancel]
  field_simp [hdx]
  ring

/-- Constant-state preservation for `jinXinMusclStep` with MC slopes. -/
theorem jinXinMusclStep_mc_const (f : ℝ → ℝ) (lam dt dx c : ℝ) (j : ℤ) :
    jinXinMusclStep f lam dt dx
      (fun _ ↦ mcLimiterSlope dx (jinXinCharPlus f lam c) (jinXinCharPlus f lam c)
        (jinXinCharPlus f lam c))
      (fun _ ↦ mcLimiterSlope dx (jinXinCharMinus f lam c) (jinXinCharMinus f lam c)
        (jinXinCharMinus f lam c))
      (fun _ ↦ c) j = c := by
  rw [jinXinMusclStep_def]
  simp only [mcLimiterSlope_const, sub_self, mul_zero, add_zero, sub_zero]
  ring

/-- Local oscillation bound for `jinXinMusclFlux` with Sweby-admissible slopes under the
subcharacteristic condition: $|F^{\mathrm{MUSCL}}_{j - 1/2} - f(u_j)| \le
2\lambda(|u_{j+1} - u_j| + |u_j - u_{j-1}|)$. -/
theorem abs_jinXinMusclFlux_sub_le {f : ℝ → ℝ} {lam dx : ℝ} (hlam : 0 ≤ lam)
    (hsub : ∀ a b : ℝ, |f b - f a| ≤ lam * |b - a|) (sPlus sMinus u : ℤ → ℝ)
    (hsPlus : ∀ j : ℤ, IsSwebyAdmissibleSlope dx
      (jinXinCharPlus f lam (u (j - 1))) (jinXinCharPlus f lam (u j))
      (jinXinCharPlus f lam (u (j + 1))) (sPlus j))
    (hsMinus : ∀ j : ℤ, IsSwebyAdmissibleSlope dx
      (jinXinCharMinus f lam (u (j - 1))) (jinXinCharMinus f lam (u j))
      (jinXinCharMinus f lam (u (j + 1))) (sMinus j))
    (j : ℤ) :
    |jinXinMusclFlux f lam dx (u (j - 1)) (u j) (sPlus (j - 1)) (sMinus j) - f (u j)| ≤
      2 * lam * (|u (j + 1) - u j| + |u j - u (j - 1)|) := by
  -- Step 1: Rewrite the flux difference using Sweby admissibility of `sPlus (j - 1)` and
  -- `sMinus j`.
  obtain ⟨⟨φ, hφ, hφ_eq⟩, _⟩ := hsPlus (j - 1)
  rw [sub_add_cancel] at hφ_eq
  obtain ⟨⟨ψ, hψ, hψ_eq⟩, _⟩ := hsMinus j
  have hrew : jinXinMusclFlux f lam dx (u (j - 1)) (u j) (sPlus (j - 1)) (sMinus j) - f (u j) =
      (f (u (j - 1)) - f (u j)) / 2 - (lam / 2) * (u j - u (j - 1)) -
        (dx * sMinus j - dx * sPlus (j - 1)) / 2 := by
    rw [jinXinMusclFlux_def]; ring
  rw [hrew, hφ_eq, hψ_eq]
  -- Step 2: Bound the Lax–Friedrichs terms and Sweby-limited characteristic slope terms.
  have hf_bd : |(f (u (j - 1)) - f (u j)) / 2| ≤ (lam / 2) * |u j - u (j - 1)| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm (u j) (u (j - 1))]
    linarith [hsub (u j) (u (j - 1))]
  have hlam_bd : |(lam / 2) * (u j - u (j - 1))| = (lam / 2) * |u j - u (j - 1)| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hlam zero_le_two)]
  have hφ_bd : |φ * (jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1)))| ≤
      2 * (lam * |u j - u (j - 1)|) := by
    rw [abs_mul, abs_of_nonneg hφ.1]
    have h1 : φ * |jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1))| ≤
        2 * |jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1))| :=
      mul_le_mul_of_nonneg_right hφ.2 (abs_nonneg _)
    have h2 : |jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1))| ≤
        lam * |u j - u (j - 1)| := by
      linarith [abs_jinXinCharPlus_sub_add_abs_jinXinCharMinus_sub hsub (u (j - 1)) (u j),
        abs_nonneg (jinXinCharMinus f lam (u j) - jinXinCharMinus f lam (u (j - 1)))]
    linarith
  have hψ_bd : |ψ * (jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j))| ≤
      2 * (lam * |u (j + 1) - u j|) := by
    rw [abs_mul, abs_of_nonneg hψ.1]
    have h1 : ψ * |jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j)| ≤
        2 * |jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j)| :=
      mul_le_mul_of_nonneg_right hψ.2 (abs_nonneg _)
    have h2 : |jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j)| ≤
        lam * |u (j + 1) - u j| := by
      linarith [abs_jinXinCharPlus_sub_add_abs_jinXinCharMinus_sub hsub (u j) (u (j + 1)),
        abs_nonneg (jinXinCharPlus f lam (u (j + 1)) - jinXinCharPlus f lam (u j))]
    linarith
  -- Step 3: Combine the four term bounds via the triangle inequality.
  have htri1 : |(f (u (j - 1)) - f (u j)) / 2 - (lam / 2) * (u j - u (j - 1)) -
      (ψ * (jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j)) -
        φ * (jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1)))) / 2| ≤
      |(f (u (j - 1)) - f (u j)) / 2| + |(lam / 2) * (u j - u (j - 1))| +
        (|ψ * (jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j))| +
          |φ * (jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1)))|) / 2 := by
    have ha := abs_sub ((f (u (j - 1)) - f (u j)) / 2 - (lam / 2) * (u j - u (j - 1)))
      ((ψ * (jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j)) -
        φ * (jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1)))) / 2)
    have hb := abs_sub ((f (u (j - 1)) - f (u j)) / 2) ((lam / 2) * (u j - u (j - 1)))
    have hc := abs_sub (ψ * (jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j)))
      (φ * (jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1))))
    have hhalf : |((ψ * (jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j)) -
        φ * (jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1)))) / 2)| =
        |ψ * (jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j)) -
          φ * (jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1)))| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlam_nonneg : 0 ≤ lam * |u (j + 1) - u j| := mul_nonneg hlam (abs_nonneg _)
  linarith

end JinXinMuscl

/-! ### 3. Harten Incremental TVD and Maximum Principle for Second-Order MUSCL -/

section HartenMusclTVD

/-- Characteristic-variable rewrite of `jinXinMusclStep`:
$$u_j^{n+1} = u_j^n - \frac{\Delta t}{\Delta x}\Bigl[(w_j^+ - w_{j-1}^+) +
  \frac{\Delta x}{2}(s_j^+ - s_{j-1}^+)\Bigr] -
  \frac{\Delta t}{\Delta x}\Bigl[(w_{j+1}^- - w_j^-) -
  \frac{\Delta x}{2}(s_{j+1}^- - s_j^-)\Bigr].$$ -/
theorem jinXinMusclStep_eq_char_increments (f : ℝ → ℝ) (lam dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0)
    (sPlus sMinus u : ℤ → ℝ) (j : ℤ) :
    jinXinMusclStep f lam dt dx sPlus sMinus u j =
      u j - (dt / dx) * ((jinXinCharPlus f lam (u j) - jinXinCharPlus f lam (u (j - 1))) +
        (dx / 2) * (sPlus j - sPlus (j - 1))) -
        (dt / dx) * ((jinXinCharMinus f lam (u (j + 1)) - jinXinCharMinus f lam (u j)) -
          (dx / 2) * (sMinus (j + 1) - sMinus j)) := by
  rw [jinXinMusclStep_def, jinXinCharPlus_def, jinXinCharPlus_def,
    jinXinCharMinus_def, jinXinCharMinus_def]
  field_simp [hdx]
  ring

/-- **Harten Incremental Decomposition for Second-Order Jin–Xin MUSCL**: under the
subcharacteristic bound $|f(b) - f(a)| \le \lambda |b - a|$, Sweby-admissible characteristic
slopes, and $\Delta x > 0$, $\Delta t \ge 0$, `jinXinMusclStep` admits Harten's incremental form
$u_j^{n+1} = u_j^n + C_j (u_{j+1}^n - u_j^n) - D_{j-1}(u_j^n - u_{j-1}^n)$ with
$C_j \ge 0$, $D_j \ge 0$, $C_j + D_j \le 2\lambda\,\Delta t / \Delta x$, and
$C_j + D_{j-1} \le 4\lambda\,\Delta t / \Delta x$. -/
theorem jinXinMusclStep_hartenIncremental {f : ℝ → ℝ} {lam dt dx : ℝ}
    (hlam : 0 < lam) (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hsub : ∀ a b : ℝ, |f b - f a| ≤ lam * |b - a|)
    (sPlus sMinus u : ℤ → ℝ)
    (hsPlus : ∀ j : ℤ, IsSwebyAdmissibleSlope dx
      (jinXinCharPlus f lam (u (j - 1))) (jinXinCharPlus f lam (u j))
      (jinXinCharPlus f lam (u (j + 1))) (sPlus j))
    (hsMinus : ∀ j : ℤ, IsSwebyAdmissibleSlope dx
      (jinXinCharMinus f lam (u (j - 1))) (jinXinCharMinus f lam (u j))
      (jinXinCharMinus f lam (u (j + 1))) (sMinus j)) :
    ∃ C D : ℤ → ℝ,
      (∀ j : ℤ, jinXinMusclStep f lam dt dx sPlus sMinus u j =
        u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1))) ∧
      (∀ j : ℤ, 0 ≤ C j) ∧ (∀ j : ℤ, 0 ≤ D j) ∧
      (∀ j : ℤ, C j + D j ≤ 2 * (lam * dt / dx)) ∧
      (∀ j : ℤ, C j + D (j - 1) ≤ 4 * (lam * dt / dx)) := by
  -- Step 1: Extract Sweby ratio multipliers and bound the characteristic limiting factors `aP, bM`.
  let wP : ℤ → ℝ := fun k ↦ jinXinCharPlus f lam (u k)
  let wM : ℤ → ℝ := fun k ↦ jinXinCharMinus f lam (u k)
  let φP : ℤ → ℝ := fun j ↦ Classical.choose (hsPlus j).1
  let ψP : ℤ → ℝ := fun j ↦ Classical.choose (hsPlus j).2
  let φM : ℤ → ℝ := fun j ↦ Classical.choose (hsMinus j).1
  let ψM : ℤ → ℝ := fun j ↦ Classical.choose (hsMinus j).2
  have hφP_mem : ∀ j, φP j ∈ Set.Icc (0 : ℝ) 2 := fun j ↦ (Classical.choose_spec (hsPlus j).1).1
  have hφP_eq : ∀ j, dx * sPlus j = φP j * (wP (j + 1) - wP j) :=
    fun j ↦ (Classical.choose_spec (hsPlus j).1).2
  have hψP_mem : ∀ j, ψP j ∈ Set.Icc (0 : ℝ) 2 := fun j ↦ (Classical.choose_spec (hsPlus j).2).1
  have hψP_eq : ∀ j, dx * sPlus j = ψP j * (wP j - wP (j - 1)) :=
    fun j ↦ (Classical.choose_spec (hsPlus j).2).2
  have hφM_mem : ∀ j, φM j ∈ Set.Icc (0 : ℝ) 2 := fun j ↦ (Classical.choose_spec (hsMinus j).1).1
  have hφM_eq : ∀ j, dx * sMinus j = φM j * (wM (j + 1) - wM j) :=
    fun j ↦ (Classical.choose_spec (hsMinus j).1).2
  have hψM_mem : ∀ j, ψM j ∈ Set.Icc (0 : ℝ) 2 := fun j ↦ (Classical.choose_spec (hsMinus j).2).1
  have hψM_eq : ∀ j, dx * sMinus j = ψM j * (wM j - wM (j - 1)) :=
    fun j ↦ (Classical.choose_spec (hsMinus j).2).2
  let aP : ℤ → ℝ := fun j ↦ 1 + (1 / 2 : ℝ) * ψP j - (1 / 2 : ℝ) * φP (j - 1)
  let bM : ℤ → ℝ := fun j ↦ 1 - (1 / 2 : ℝ) * ψM (j + 1) + (1 / 2 : ℝ) * φM j
  have haP_bd : ∀ j, 0 ≤ aP j ∧ aP j ≤ 2 := fun j ↦
    ⟨by dsimp only [aP]; linarith [(hψP_mem j).1, (hφP_mem (j - 1)).2],
      by dsimp only [aP]; linarith [(hψP_mem j).2, (hφP_mem (j - 1)).1]⟩
  have hbM_bd : ∀ j, 0 ≤ bM j ∧ bM j ≤ 2 := fun j ↦
    ⟨by dsimp only [bM]; linarith [(hψM_mem (j + 1)).2, (hφM_mem j).1],
      by dsimp only [bM]; linarith [(hψM_mem (j + 1)).1, (hφM_mem j).2]⟩
  -- Step 2: Introduce the secant flux speed `q j` with `|q j| ≤ lam` and define `C`, `D`.
  let q : ℤ → ℝ := fun j ↦
    if u (j + 1) = u j then 0 else (f (u (j + 1)) - f (u j)) / (u (j + 1) - u j)
  have hq_mul : ∀ j, f (u (j + 1)) - f (u j) = q j * (u (j + 1) - u j) := fun j ↦ by
    dsimp only [q]; split_ifs with heq
    · simp [heq]
    · exact (div_mul_cancel₀ _ (sub_ne_zero.mpr heq)).symm
  have hq_abs : ∀ j, |q j| ≤ lam := fun j ↦ by
    dsimp only [q]; split_ifs with heq
    · simp [hlam.le]
    · have hpos : 0 < |u (j + 1) - u j| := abs_pos.mpr (sub_ne_zero.mpr heq)
      rw [abs_div, div_le_iff₀ hpos]
      exact hsub (u j) (u (j + 1))
  let C : ℤ → ℝ := fun j ↦ (dt / (2 * dx)) * bM j * (lam - q j)
  let D : ℤ → ℝ := fun j ↦ (dt / (2 * dx)) * aP (j + 1) * (lam + q j)
  refine ⟨C, D, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  -- Step 3: Verify the exact Harten incremental decomposition via characteristic differences.
  · have hP_br : (wP j - wP (j - 1)) + (dx / 2) * (sPlus j - sPlus (j - 1)) =
        aP j * (wP j - wP (j - 1)) := by
      have h1 : (dx / 2) * (sPlus j - sPlus (j - 1)) = (dx * sPlus j - dx * sPlus (j - 1)) / 2 := by
        ring
      have h2 := hφP_eq (j - 1)
      rw [sub_add_cancel] at h2
      rw [h1, hψP_eq j, h2]
      dsimp only [aP]
      ring
    have hM_br : (wM (j + 1) - wM j) - (dx / 2) * (sMinus (j + 1) - sMinus j) =
        bM j * (wM (j + 1) - wM j) := by
      have h1 : (dx / 2) * (sMinus (j + 1) - sMinus j) =
          (dx * sMinus (j + 1) - dx * sMinus j) / 2 := by ring
      have h2 := hψM_eq (j + 1)
      rw [add_sub_cancel_right] at h2
      rw [h1, h2, hφM_eq j]
      dsimp only [bM]
      ring
    have hwP_diff : wP j - wP (j - 1) = ((lam + q (j - 1)) / 2) * (u j - u (j - 1)) := by
      have hq1 := hq_mul (j - 1)
      rw [sub_add_cancel] at hq1
      dsimp only [wP]; rw [jinXinCharPlus_def, jinXinCharPlus_def]
      linarith
    have hwM_diff : wM (j + 1) - wM j = -(((lam - q j) / 2) * (u (j + 1) - u j)) := by
      have hq0 := hq_mul j
      dsimp only [wM]; rw [jinXinCharMinus_def, jinXinCharMinus_def]
      linarith
    rw [jinXinMusclStep_eq_char_increments f lam dt hdx.ne' sPlus sMinus u j]
    change u j - (dt / dx) * ((wP j - wP (j - 1)) + (dx / 2) * (sPlus j - sPlus (j - 1))) -
      (dt / dx) * ((wM (j + 1) - wM j) - (dx / 2) * (sMinus (j + 1) - sMinus j)) =
      u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1))
    rw [hP_br, hM_br, hwP_diff, hwM_diff]
    dsimp only [C, D]
    rw [sub_add_cancel]
    ring
  -- Step 4: Verify nonnegativity of `C j` and `D j`, and bound `C j + D j` and `C j + D (j - 1)`.
  · exact mul_nonneg (mul_nonneg (div_nonneg hdt (by positivity)) (hbM_bd j).1)
      (by linarith [(abs_le.mp (hq_abs j)).2])
  · exact mul_nonneg (mul_nonneg (div_nonneg hdt (by positivity)) (haP_bd (j + 1)).1)
      (by linarith [(abs_le.mp (hq_abs j)).1])
  · have h1 : bM j * (lam - q j) ≤ 2 * (lam - q j) :=
      mul_le_mul_of_nonneg_right (hbM_bd j).2 (by linarith [(abs_le.mp (hq_abs j)).2])
    have h2 : aP (j + 1) * (lam + q j) ≤ 2 * (lam + q j) :=
      mul_le_mul_of_nonneg_right (haP_bd (j + 1)).2 (by linarith [(abs_le.mp (hq_abs j)).1])
    have hcoeff : 0 ≤ dt / (2 * dx) := div_nonneg hdt (by positivity)
    calc C j + D j
        = (dt / (2 * dx)) * (bM j * (lam - q j) + aP (j + 1) * (lam + q j)) := by
            dsimp only [C, D]; ring
      _ ≤ (dt / (2 * dx)) * (2 * (lam - q j) + 2 * (lam + q j)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hcoeff
      _ = 2 * (lam * dt / dx) := by ring
  · have h1 : bM j * (lam - q j) ≤ 2 * (2 * lam) := by
      have ha : 0 ≤ lam - q j := by linarith [(abs_le.mp (hq_abs j)).2]
      have hb : lam - q j ≤ 2 * lam := by linarith [(abs_le.mp (hq_abs j)).1]
      exact mul_le_mul (hbM_bd j).2 hb ha zero_le_two
    have h2 : aP j * (lam + q (j - 1)) ≤ 2 * (2 * lam) := by
      have ha : 0 ≤ lam + q (j - 1) := by linarith [(abs_le.mp (hq_abs (j - 1))).1]
      have hb : lam + q (j - 1) ≤ 2 * lam := by linarith [(abs_le.mp (hq_abs (j - 1))).2]
      exact mul_le_mul (haP_bd j).2 hb ha zero_le_two
    have hcoeff : 0 ≤ dt / (2 * dx) := div_nonneg hdt (by positivity)
    calc C j + D (j - 1)
        = (dt / (2 * dx)) * (bM j * (lam - q j) + aP j * (lam + q (j - 1))) := by
            dsimp only [C, D]; rw [sub_add_cancel]; ring
      _ ≤ (dt / (2 * dx)) * (2 * (2 * lam) + 2 * (2 * lam)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hcoeff
      _ = 4 * (lam * dt / dx) := by ring

/-- **TV Summability for Second-Order Jin–Xin MUSCL** under the subcharacteristic condition,
Sweby-admissible slopes, and CFL $\lambda\,\Delta t \le \Delta x / 2$. -/
theorem hasBoundedDiscreteTV_jinXinMusclStep {f : ℝ → ℝ} {lam dt dx : ℝ}
    (hlam : 0 < lam) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : lam * dt ≤ dx / 2)
    (hsub : ∀ a b : ℝ, |f b - f a| ≤ lam * |b - a|)
    {sPlus sMinus u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u)
    (hsPlus : ∀ j : ℤ, IsSwebyAdmissibleSlope dx
      (jinXinCharPlus f lam (u (j - 1))) (jinXinCharPlus f lam (u j))
      (jinXinCharPlus f lam (u (j + 1))) (sPlus j))
    (hsMinus : ∀ j : ℤ, IsSwebyAdmissibleSlope dx
      (jinXinCharMinus f lam (u (j - 1))) (jinXinCharMinus f lam (u j))
      (jinXinCharMinus f lam (u (j + 1))) (sMinus j)) :
    HasBoundedDiscreteTV (jinXinMusclStep f lam dt dx sPlus sMinus u) := by
  obtain ⟨C, D, hinc, hC, hD, hCD, _⟩ :=
    jinXinMusclStep_hartenIncremental hlam hdt hdx hsub sPlus sMinus u hsPlus hsMinus
  refine hasBoundedDiscreteTV_of_hartenIncremental hu hinc hC hD fun j ↦ ?_
  calc C j + D j ≤ 2 * (lam * dt / dx) := hCD j
    _ ≤ 2 * ((dx / 2) / dx) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcfl hdx.le) zero_le_two
    _ = 1 := by field_simp [hdx.ne']

/-- **Harten's TVD Theorem for Second-Order Jin–Xin MUSCL**: under the subcharacteristic bound
$|f(b) - f(a)| \le \lambda |b - a|$, Sweby-admissible characteristic slopes (such as van Leer's MC
limiter `mcLimiterSlope`, optionally zeroed at coupling interfaces), and the half-unit CFL condition
$\lambda\,\Delta t \le \Delta x / 2$, the discrete total variation does not increase:
$\mathrm{TV}(u^{n+1}) \le \mathrm{TV}(u^n)$. -/
theorem discreteTotalVariation_jinXinMusclStep_le {f : ℝ → ℝ} {lam dt dx : ℝ}
    (hlam : 0 < lam) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : lam * dt ≤ dx / 2)
    (hsub : ∀ a b : ℝ, |f b - f a| ≤ lam * |b - a|)
    {sPlus sMinus u : ℤ → ℝ} (hu : HasBoundedDiscreteTV u)
    (hsPlus : ∀ j : ℤ, IsSwebyAdmissibleSlope dx
      (jinXinCharPlus f lam (u (j - 1))) (jinXinCharPlus f lam (u j))
      (jinXinCharPlus f lam (u (j + 1))) (sPlus j))
    (hsMinus : ∀ j : ℤ, IsSwebyAdmissibleSlope dx
      (jinXinCharMinus f lam (u (j - 1))) (jinXinCharMinus f lam (u j))
      (jinXinCharMinus f lam (u (j + 1))) (sMinus j)) :
    discreteTotalVariation (jinXinMusclStep f lam dt dx sPlus sMinus u) ≤
      discreteTotalVariation u := by
  obtain ⟨C, D, hinc, hC, hD, hCD, _⟩ :=
    jinXinMusclStep_hartenIncremental hlam hdt hdx hsub sPlus sMinus u hsPlus hsMinus
  refine discreteTotalVariation_le_of_hartenIncremental hu hinc hC hD fun j ↦ ?_
  calc C j + D j ≤ 2 * (lam * dt / dx) := hCD j
    _ ≤ 2 * ((dx / 2) / dx) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcfl hdx.le) zero_le_two
    _ = 1 := by field_simp [hdx.ne']

/-- **Discrete Maximum Principle for Second-Order Jin–Xin MUSCL**: under the subcharacteristic
condition, Sweby-admissible slopes, and $\lambda\,\Delta t \le \Delta x / 4$, any global range bound
$m \le u_k^n \le M$ is preserved at $u_j^{n+1}$. -/
theorem jinXinMusclStep_bounds {f : ℝ → ℝ} {lam dt dx m M : ℝ}
    (hlam : 0 < lam) (hdt : 0 ≤ dt) (hdx : 0 < dx) (hcfl : lam * dt ≤ dx / 4)
    (hsub : ∀ a b : ℝ, |f b - f a| ≤ lam * |b - a|)
    {sPlus sMinus u : ℤ → ℝ}
    (hsPlus : ∀ j : ℤ, IsSwebyAdmissibleSlope dx
      (jinXinCharPlus f lam (u (j - 1))) (jinXinCharPlus f lam (u j))
      (jinXinCharPlus f lam (u (j + 1))) (sPlus j))
    (hsMinus : ∀ j : ℤ, IsSwebyAdmissibleSlope dx
      (jinXinCharMinus f lam (u (j - 1))) (jinXinCharMinus f lam (u j))
      (jinXinCharMinus f lam (u (j + 1))) (sMinus j))
    (hu_bdd : ∀ k : ℤ, m ≤ u k ∧ u k ≤ M) (j : ℤ) :
    m ≤ jinXinMusclStep f lam dt dx sPlus sMinus u j ∧
      jinXinMusclStep f lam dt dx sPlus sMinus u j ≤ M := by
  obtain ⟨C, D, hinc, hC, hD, _, hCD_shift⟩ :=
    jinXinMusclStep_hartenIncremental hlam hdt hdx hsub sPlus sMinus u hsPlus hsMinus
  refine mem_Icc_of_hartenIncremental hinc hC hD (fun k ↦ ?_) hu_bdd j
  calc C k + D (k - 1) ≤ 4 * (lam * dt / dx) := hCD_shift k
    _ ≤ 4 * ((dx / 4) / dx) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcfl hdx.le) (by norm_num)
    _ = 1 := by field_simp [hdx.ne']

/-- Positive non-vacuity witness: `IsSwebyAdmissibleSlope` is inhabited on strictly monotone affine
data with `mcLimiterSlope = 1`. -/
theorem isSwebyAdmissibleSlope_witness_affine :
    IsSwebyAdmissibleSlope 1 (-1) 0 1 (mcLimiterSlope 1 (-1) 0 1) :=
  isSwebyAdmissibleSlope_mcLimiterSlope one_pos (-1) 0 1

/-- Negative separation witness: an unlimited central slope $s = 1$ across a jump
$(w_L, w_C, w_R) = (0, 0, 1)$ violates `IsSwebyAdmissibleSlope` (since $1 \cdot 1 = \psi \cdot 0$
has no solution). -/
theorem not_isSwebyAdmissibleSlope_unlimited_jump :
    ¬ IsSwebyAdmissibleSlope 1 0 0 1 1 := by
  rintro ⟨_, ⟨ψ, _, hψ⟩⟩
  norm_num at hψ

end HartenMusclTVD

end NumericalAnalysis.FiniteVolume
