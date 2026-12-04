module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedSine
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Two-Parameter Generalized Trigonometric Functions

This module develops the two-parameter generalized trigonometric functions $\pi_{p,q}$,
$\arcsin_{p,q}$, $\sin_{p,q}$, and $\cos_{p,q}$ for real exponents $p > 1$ and $q > 1$, which
parametrize the unit $(p, q)$-curve $\{ (u, v) \in \mathbb{R}^2 : |u|^p + |v|^q = 1 \}$ by arc
parameter and govern the half-linear $(p, q)$-Laplacian eigenvalue equation
$|y'|^{p-2} y'' + \frac{q}{p}\,|y|^{q-2} y = 0$.

Starting from the generalized half-period $\pi_{p,q} = \frac{2}{q}\mathrm{B}(1 - 1/p, 1/q)$ and the
improper integral $\arcsin_{p,q}(y) = \int_0^y (1 - |s|^q)^{-1/p}\,ds$, we establish the Euler
Beta integral representations $\pi_{p,q}/2 = \int_0^1 (1 - s^q)^{-1/p}\,ds$ and
$\pi_{p,q} = \int_{-1}^1 (1 - |s|^q)^{-1/p}\,ds$, specialize to the diagonal $p = q$ and the
Euclidean case $(p, q) = (2, 2)$, invert $\arcsin_{p,q}$ on $[-1, 1]$ onto
$[-\pi_{p,q}/2, \pi_{p,q}/2]$, and extend $\sin_{p,q}$ globally to $\mathbb{R}$ by reflection and
$2\pi_{p,q}$-periodicity via the continuous triangle-wave fold
$x \mapsto (\pi_{p,q} / \pi) \arcsin(\sin(\pi x / \pi_{p,q}))$. Setting
$\cos_{p,q}(x) = \sin_{p,q}'(x)$, we prove the $(p, q)$-Pythagorean identity
$|\cos_{p,q}(x)|^p + |\sin_{p,q}(x)|^q = 1$, global $C^1$ regularity of $\sin_{p,q}$, the sharp
sub-identity inequality $\sin_{p,q}(x) < x$ for $x > 0$, the explicit second-derivative formulas
on $(0, \pi_{p,q}/2)$ and $(\pi_{p,q}/2, \pi_{p,q})$, differentiability of $\cos_{p,q}$ at $0$
with $\cos_{p,q}'(0) = 0$ for $q \ge 2$, and $C^2$ regularity of $\sin_{p,q}$ on
$[0, \pi_{p,q}) \setminus \{\pi_{p,q}/2\}$ for $q \ge 2$.

## Main declarations

* `Real.piPQ`, `Real.piPQ_def`, `Real.piPQ_pos`, `Real.piPQ_self`, `Real.piPQ_two_two`,
  `Real.piPQ_div_two_eq_integral`, `Real.piPQ_eq_integral`: two-parameter generalized constant
  $\pi_{p,q}$, diagonal and Euclidean specializations, and Euler Beta integral representations.
* `Real.arcsinPQ`, `Real.arcsinPQ_def`, `Real.arcsinPQ_zero`, `Real.arcsinPQ_neg`,
  `Real.arcsinPQ_one`, `Real.arcsinPQ_neg_one`, `Real.arcsinPQ_self`, `Real.arcsinPQ_two_two`,
  `Real.continuousOn_arcsinPQ`, `Real.hasDerivAt_arcsinPQ`, `Real.strictMonoOn_arcsinPQ`,
  `Real.bijOn_arcsinPQ`: two-parameter generalized arcsine and its analytic and order-bijective
  properties.
* `Real.sinPQ`, `Real.sinPQ_def`, `Real.cosPQ`, `Real.cosPQ_def`: global two-parameter generalized
  sine and cosine functions on $\mathbb{R}$.
* `Real.sinPQ_self`, `Real.cosPQ_self`, `Real.sinPQ_two_two`, `Real.cosPQ_two_two`,
  `Real.sinPQ_zero`, `Real.cosPQ_zero`, `Real.sinPQ_piPQ_div_two`, `Real.sinPQ_neg_piPQ_div_two`,
  `Real.cosPQ_piPQ_div_two`, `Real.cosPQ_neg_piPQ_div_two`, `Real.sinPQ_piPQ`,
  `Real.cosPQ_piPQ`: diagonal and Euclidean specializations and special values.
* `Real.sinPQ_neg`, `Real.cosPQ_neg`, `Real.sinPQ_piPQ_sub`, `Real.cosPQ_piPQ_sub`,
  `Real.sinPQ_add_piPQ`, `Real.cosPQ_add_piPQ`, `Real.sinPQ_add_two_piPQ`,
  `Real.cosPQ_add_two_piPQ`: parity, reflection, half-period antiperiodicity, and
  $2\pi_{p,q}$-periodicity.
* `Real.continuous_sinPQ`, `Real.abs_sinPQ_le_one`, `Real.abs_cosPQ_le_one`,
  `Real.abs_cosPQ_rpow_add_abs_sinPQ_rpow`, `Real.arcsinPQ_sinPQ`, `Real.sinPQ_arcsinPQ`,
  `Real.strictMonoOn_sinPQ`, `Real.sinPQ_pos_of_mem_Ioo`, `Real.sinPQ_neg_of_mem_Ioo`,
  `Real.cosPQ_pos_of_mem_Ioo`: range bounds, $(p, q)$-Pythagorean identity, inverse laws,
  monotonicity, and sign intervals.
* `Real.hasDerivAt_sinPQ`, `Real.continuous_cosPQ`, `Real.contDiff_one_sinPQ`,
  `Real.sinPQ_lt_id_of_pos`, `Real.sinPQ_le_id_of_nonneg`: global $C^1$ calculus and strict
  sub-identity bound on $(0, \infty)$.
* `Real.hasDerivAt_cosPQ_of_mem_Ioo_half`, `Real.hasDerivAt_cosPQ_of_mem_Ioo_upper`,
  `Real.hasDerivAt_cosPQ_zero_of_two_le`, `Real.contDiffOn_two_sinPQ_of_two_le`: second-derivative
  formulas on the lower and upper half-periods and $C^2$ regularity away from $\pi_{p,q}/2$
  for $q \ge 2$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Real

/-! ### Private calculus helpers -/

/-- If `F` is continuous on `ℝ`, has derivative `g t` for every `t` with `0 < |t - x₀| < δ`,
and `g` is continuous at `x₀`, then `F` has derivative `g x₀` at `x₀`. -/
private lemma hasDerivAt_of_continuousAt_deriv_pq {F g : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hF : Continuous F)
    (hderiv : ∀ t, 0 < |t - x₀| → |t - x₀| < δ → HasDerivAt F (g t) t)
    (hg : ContinuousAt g x₀) :
    HasDerivAt F (g x₀) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨min δ η, lt_min hδ hη_pos, fun t ht hdist ↦ ?_⟩
  rw [mem_compl_singleton_iff] at ht
  rw [Real.dist_eq] at hdist ⊢
  have hdist_δ : |t - x₀| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_η : |t - x₀| < η := lt_of_lt_of_le hdist (min_le_right _ _)
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F g hlt hF.continuousOn
      (fun y hy ↦ hderiv y (abs_pos.mpr (sub_ne_zero.mpr hy.2.ne)) (by
        rw [abs_of_neg (sub_neg.mpr hy.2)]
        rw [abs_of_neg (sub_neg.mpr hlt)] at hdist_δ
        linarith [hy.1]))
    have hslope' : slope F x₀ t = g c := by
      rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub, hslope]
    rw [hslope']
    have hc_dist : dist c x₀ < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      rw [abs_of_neg (sub_neg.mpr hlt)] at hdist_η
      linarith [hc.1]
    simpa [Real.dist_eq] using hη hc_dist
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F g hgt hF.continuousOn
      (fun y hy ↦ hderiv y (abs_pos.mpr (sub_ne_zero.mpr hy.1.ne')) (by
        rw [abs_of_pos (sub_pos.mpr hy.1)]
        rw [abs_of_pos (sub_pos.mpr hgt)] at hdist_δ
        linarith [hy.2]))
    rw [slope_def_field, ← hslope]
    have hc_dist : dist c x₀ < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      rw [abs_of_pos (sub_pos.mpr hgt)] at hdist_η
      linarith [hc.2]
    simpa [Real.dist_eq] using hη hc_dist

/-! ### The two-parameter generalized constant `π_{p,q}` and its Beta integral -/

/-- The two-parameter generalized circular constant
$\pi_{p,q} = \frac{2}{q}\mathrm{B}(1 - 1/p, 1/q)$ for $p, q \in \mathbb{R}$. -/
def piPQ (p q : ℝ) : ℝ := (2 / q) * ProbabilityTheory.beta (1 - 1 / p) (1 / q)

/-- Definitional unfolding of `Real.piPQ`. -/
theorem piPQ_def (p q : ℝ) :
    piPQ p q = (2 / q) * ProbabilityTheory.beta (1 - 1 / p) (1 / q) := by
  rw [piPQ]

/-- For every $p > 1$ and $q > 1$, the generalized constant $\pi_{p,q}$ is strictly positive. -/
theorem piPQ_pos {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : 0 < piPQ p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have ha : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hb : 0 < 1 / q := one_div_pos.mpr hq0
  rw [piPQ_def]
  exact mul_pos (div_pos two_pos hq0) (ProbabilityTheory.beta_pos ha hb)

/-- On the diagonal $p = q > 1$, $\pi_{p,p}$ reduces to the single-parameter constant $\pi_p$. -/
theorem piPQ_self {p : ℝ} (hp : 1 < p) : piPQ p p = piP p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [piPQ_def, ProbabilityTheory.beta_comm, ProbabilityTheory.beta, one_div]
  have hadd : p⁻¹ + (1 - p⁻¹) = 1 := by ring
  rw [hadd, Gamma_one, div_one, Gamma_mul_Gamma_one_sub, piP_def]
  rw [show π * p⁻¹ = π / p from (div_eq_mul_inv π p).symm]
  ring

/-- At $(p, q) = (2, 2)$, the generalized constant $\pi_{2,2}$ equals $\pi$. -/
@[simp, grind =]
theorem piPQ_two_two : piPQ 2 2 = π := by
  rw [piPQ_self one_lt_two, piP_two]

/-- For $p > 1$ and $q > 1$, the improper integrand $(1 - |s|^q)^{-1/p}$ is interval-integrable
on $[-1, 1]$. -/
private lemma intervalIntegrable_one_sub_abs_rpow_q_Icc {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume (-1) 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hb : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have h01_raw : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ q) ^ (-(1 / p))) volume 0 1 := by
    convert TauCeti.intervalIntegrable_one_sub_rpow_rpow hq0 hb using 1
    ext s; ring_nf
  have h01 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume 0 1 := by
    refine h01_raw.congr fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    rw [abs_of_pos hs.1]
  have hm10 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume (-1) 0 := by
    have h := (h01.comp_sub_left 0).symm
    simpa only [zero_sub, abs_neg, sub_zero] using h
  exact hm10.trans h01

/-- Half-period integral representation: for $p > 1$ and $q > 1$,
$\pi_{p,q} / 2 = \int_0^1 (1 - s^q)^{-1/p}\,ds$. -/
theorem piPQ_div_two_eq_integral {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    piPQ p q / 2 = ∫ s in (0 : ℝ)..1, (1 - s ^ q) ^ (-(1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hb : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hbeta := TauCeti.integral_one_sub_rpow_rpow hq0 hb
  have hexp : (1 - 1 / p) - 1 = -(1 / p) := by ring
  rw [hexp] at hbeta
  rw [hbeta, ProbabilityTheory.beta_comm, piPQ_def, one_div]
  ring_nf

/-- Full-period integral representation: for $p > 1$ and $q > 1$,
$\pi_{p,q} = \int_{-1}^1 (1 - |s|^q)^{-1/p}\,ds$. -/
theorem piPQ_eq_integral {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    piPQ p q = ∫ s in (-1 : ℝ)..1, (1 - |s| ^ q) ^ (-(1 / p)) := by
  have hI := intervalIntegrable_one_sub_abs_rpow_q_Icc hp hq
  have h01 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume 0 1 :=
    hI.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; norm_num) right_mem_uIcc)
  have hm10 : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume (-1) 0 :=
    hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le (by norm_num)]; norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hm10 h01]
  have hsym : (∫ s in (-1 : ℝ)..0, (1 - |s| ^ q) ^ (-(1 / p))) =
      ∫ s in (0 : ℝ)..1, (1 - |s| ^ q) ^ (-(1 / p)) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p)))
    simpa only [neg_zero, abs_neg] using h.symm
  have hpos : (∫ s in (0 : ℝ)..1, (1 - |s| ^ q) ^ (-(1 / p))) =
      ∫ s in (0 : ℝ)..1, (1 - s ^ q) ^ (-(1 / p)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [abs_of_nonneg hs.1]
  rw [hsym, hpos, ← piPQ_div_two_eq_integral hp hq]
  ring

/-! ### The two-parameter generalized arcsine `arcsin_{p,q}` -/

/-- The two-parameter generalized arcsine function
$\arcsin_{p,q}(y) = \int_0^y (1 - |s|^q)^{-1/p}\,ds$. -/
def arcsinPQ (p q y : ℝ) : ℝ := ∫ s in (0 : ℝ)..y, (1 - |s| ^ q) ^ (-(1 / p))

/-- Definitional unfolding of `Real.arcsinPQ`. -/
theorem arcsinPQ_def (p q y : ℝ) :
    arcsinPQ p q y = ∫ s in (0 : ℝ)..y, (1 - |s| ^ q) ^ (-(1 / p)) := by
  rw [arcsinPQ]

@[simp, grind =]
theorem arcsinPQ_zero (p q : ℝ) : arcsinPQ p q 0 = 0 := by
  simp [arcsinPQ_def]

@[simp, grind =]
theorem arcsinPQ_neg (p q y : ℝ) : arcsinPQ p q (-y) = -arcsinPQ p q y := by
  rw [arcsinPQ_def, arcsinPQ_def]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := y)
    (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p)))
  simp only [neg_zero, abs_neg] at h
  rw [intervalIntegral.integral_symm (-y) 0, h]

/-- Value of $\arcsin_{p,q}$ at $1$: for $p > 1$ and $q > 1$,
$\arcsin_{p,q}(1) = \pi_{p,q} / 2$. -/
theorem arcsinPQ_one {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : arcsinPQ p q 1 = piPQ p q / 2 := by
  rw [arcsinPQ_def, piPQ_div_two_eq_integral hp hq]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [abs_of_nonneg hs.1]

/-- Value of $\arcsin_{p,q}$ at $-1$: for $p > 1$ and $q > 1$,
$\arcsin_{p,q}(-1) = -\pi_{p,q} / 2$. -/
theorem arcsinPQ_neg_one {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    arcsinPQ p q (-1) = -(piPQ p q / 2) := by
  rw [arcsinPQ_neg, arcsinPQ_one hp hq]

/-- On the diagonal $p = q > 1$, $\arcsin_{p,p}$ agrees with $\arcsin_p$. -/
theorem arcsinPQ_self {p : ℝ} (hp : 1 < p) (y : ℝ) : arcsinPQ p p y = arcsinP p y := by
  have _ := hp
  rw [arcsinPQ_def, arcsinP_def]

/-- At $(p, q) = (2, 2)$, $\arcsin_{2,2}$ agrees with the classical $\arcsin$ on $[-1, 1]$. -/
theorem arcsinPQ_two_two {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : arcsinPQ 2 2 y = arcsin y := by
  rw [arcsinPQ_self one_lt_two y, arcsinP_two hy]

/-- For $p > 1$ and $q > 1$, $\arcsin_{p,q}$ is continuous on $[-1, 1]$. -/
theorem continuousOn_arcsinPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ContinuousOn (arcsinPQ p q) (Icc (-1) 1) := by
  have hI := intervalIntegrable_one_sub_abs_rpow_q_Icc hp hq
  have h0 : (0 : ℝ) ∈ uIcc (-1 : ℝ) 1 := by rw [uIcc_of_le (by norm_num)]; norm_num
  have hcont := intervalIntegral.continuousOn_primitive_interval' hI h0
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hcont
  simpa only [← arcsinPQ_def] using hcont

/-- For $p > 1$, $q > 1$, and $y \in (-1, 1)$, $\arcsin_{p,q}$ is differentiable at $y$ with
derivative $(1 - |y|^q)^{-1/p}$. -/
theorem hasDerivAt_arcsinPQ {p q y : ℝ} (hp : 1 < p) (hq : 1 < q) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (arcsinPQ p q) ((1 - |y| ^ q) ^ (-(1 / p))) y := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hI := intervalIntegrable_one_sub_abs_rpow_q_Icc hp hq
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) volume 0 y := by
    refine hI.mono_set (uIcc_subset_uIcc ?_ ?_) <;>
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    · norm_num
    · exact Ioo_subset_Icc_self hy
  have hcontOn : ContinuousOn (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) (Ioo (-1) 1) := by
    refine (continuousOn_const.sub (continuous_abs.continuousOn.rpow_const fun s _ ↦
      Or.inr hq0.le)).rpow_const fun s hs ↦ Or.inl ?_
    have habs : |s| < 1 := abs_lt.mpr hs
    have hpow : |s| ^ q < 1 := by
      calc |s| ^ q < 1 ^ q := rpow_lt_rpow (abs_nonneg s) habs hq0
        _ = 1 := one_rpow q
    exact sub_ne_zero.mpr hpow.ne'
  have hcontAt : ContinuousAt (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) y :=
    hcontOn.continuousAt (Ioo_mem_nhds hy.1 hy.2)
  have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ (1 - |s| ^ q) ^ (-(1 / p))) (𝓝 y) volume :=
    hcontOn.stronglyMeasurableAtFilter isOpen_Ioo y hy
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  simpa only [← arcsinPQ_def] using hderiv

/-- For $p > 1$ and $q > 1$, $\arcsin_{p,q}$ is strictly increasing on $[-1, 1]$. -/
theorem strictMonoOn_arcsinPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    StrictMonoOn (arcsinPQ p q) (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) (continuousOn_arcsinPQ hp hq) fun y hy ↦ ?_
  rw [interior_Icc] at hy
  rw [(hasDerivAt_arcsinPQ hp hq hy).deriv]
  have hq0 : 0 < q := zero_lt_one.trans hq
  have habs : |y| < 1 := abs_lt.mpr hy
  have h1 : 0 < 1 - |y| ^ q := by
    have hpow : |y| ^ q < 1 := by
      calc |y| ^ q < 1 ^ q := rpow_lt_rpow (abs_nonneg y) habs hq0
        _ = 1 := one_rpow q
    linarith
  exact rpow_pos_of_pos h1 _

/-- For $p > 1$ and $q > 1$, $\arcsin_{p,q}$ maps $[-1, 1]$ bijectively onto
$[-\pi_{p,q} / 2, \pi_{p,q} / 2]$. -/
theorem bijOn_arcsinPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    BijOn (arcsinPQ p q) (Icc (-1) 1) (Icc (-(piPQ p q / 2)) (piPQ p q / 2)) := by
  refine ⟨fun y hy ↦ ?_, (strictMonoOn_arcsinPQ hp hq).injOn, fun x hx ↦ ?_⟩
  · constructor
    · rw [← arcsinPQ_neg_one hp hq]
      exact (strictMonoOn_arcsinPQ hp hq).monotoneOn (by norm_num) hy hy.1
    · rw [← arcsinPQ_one hp hq]
      exact (strictMonoOn_arcsinPQ hp hq).monotoneOn hy (by norm_num) hy.2
  · have hx' : x ∈ Icc (arcsinPQ p q (-1)) (arcsinPQ p q 1) := by
      rwa [arcsinPQ_neg_one hp hq, arcsinPQ_one hp hq]
    exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (continuousOn_arcsinPQ hp hq) hx'

/-! ### Private folding and principal-branch properties -/

/-- The triangle-wave fold `(piPQ p q / π) * arcsin (sin (π * x / piPQ p q))` lands in
`[-piPQ p q / 2, piPQ p q / 2]` for `1 < p` and `1 < q`. -/
private lemma foldPiPQ_mem_Icc {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    (piPQ p q / π) * arcsin (sin (π * x / piPQ p q)) ∈
      Icc (-(piPQ p q / 2)) (piPQ p q / 2) := by
  have hpos : 0 < piPQ p q / π := div_pos (piPQ_pos hp hq) pi_pos
  have hlo := neg_pi_div_two_le_arcsin (sin (π * x / piPQ p q))
  have hhi := arcsin_le_pi_div_two (sin (π * x / piPQ p q))
  constructor
  · calc -(piPQ p q / 2) = (piPQ p q / π) * (-(π / 2)) := by field_simp [pi_ne_zero]
      _ ≤ (piPQ p q / π) * arcsin (sin (π * x / piPQ p q)) :=
        mul_le_mul_of_nonneg_left hlo hpos.le
  · calc (piPQ p q / π) * arcsin (sin (π * x / piPQ p q))
        ≤ (piPQ p q / π) * (π / 2) := mul_le_mul_of_nonneg_left hhi hpos.le
      _ = piPQ p q / 2 := by field_simp [pi_ne_zero]

/-- On `[-piPQ p q / 2, piPQ p q / 2]`, the triangle-wave fold is the identity. -/
private lemma foldPiPQ_eq_self {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hx : x ∈ Icc (-(piPQ p q / 2)) (piPQ p q / 2)) :
    (piPQ p q / π) * arcsin (sin (π * x / piPQ p q)) = x := by
  have hT : 0 < piPQ p q := piPQ_pos hp hq
  have hlo : -(π / 2) ≤ π * x / piPQ p q := by
    rw [le_div_iff₀ hT]
    have := mul_le_mul_of_nonneg_left hx.1 pi_pos.le
    linarith
  have hhi : π * x / piPQ p q ≤ π / 2 := by
    rw [div_le_iff₀ hT]
    have := mul_le_mul_of_nonneg_left hx.2 pi_pos.le
    linarith
  rw [arcsin_sin hlo hhi]
  field_simp [pi_ne_zero, hT.ne']

/-- When `cos (π * x / piPQ p q) ≠ 0`, the triangle-wave fold lands strictly inside
`(-piPQ p q / 2, piPQ p q / 2)`. -/
private lemma foldPiPQ_mem_Ioo_of_cos_ne_zero {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hcos : cos (π * x / piPQ p q) ≠ 0) :
    (piPQ p q / π) * arcsin (sin (π * x / piPQ p q)) ∈
      Ioo (-(piPQ p q / 2)) (piPQ p q / 2) := by
  have hpos : 0 < piPQ p q / π := div_pos (piPQ_pos hp hq) pi_pos
  have hsq : sin (π * x / piPQ p q) ^ 2 < 1 := by
    have hpyth := sin_sq_add_cos_sq (π * x / piPQ p q)
    have hcpos : 0 < cos (π * x / piPQ p q) ^ 2 := sq_pos_of_ne_zero hcos
    linarith
  have habs : |sin (π * x / piPQ p q)| < 1 := by
    have hlt : |sin (π * x / piPQ p q)| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (sin (π * x / piPQ p q))]
  have hlo : -(π / 2) < arcsin (sin (π * x / piPQ p q)) :=
    neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp habs).1
  have hhi : arcsin (sin (π * x / piPQ p q)) < π / 2 :=
    arcsin_lt_pi_div_two.mpr (abs_lt.mp habs).2
  constructor
  · calc -(piPQ p q / 2) = (piPQ p q / π) * (-(π / 2)) := by field_simp [pi_ne_zero]
      _ < (piPQ p q / π) * arcsin (sin (π * x / piPQ p q)) :=
        mul_lt_mul_of_pos_left hlo hpos
  · calc (piPQ p q / π) * arcsin (sin (π * x / piPQ p q))
        < (piPQ p q / π) * (π / 2) := mul_lt_mul_of_pos_left hhi hpos
      _ = piPQ p q / 2 := by field_simp [pi_ne_zero]

/-- Derivative of the triangle-wave fold wherever `cos (π * x / piPQ p q) ≠ 0`. -/
private lemma hasDerivAt_foldPiPQ {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hcos : cos (π * x / piPQ p q) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (piPQ p q / π) * arcsin (sin (π * t / piPQ p q)))
      (if 0 ≤ cos (π * x / piPQ p q) then 1 else -1) x := by
  have hT : 0 < piPQ p q := piPQ_pos hp hq
  have hsq : sin (π * x / piPQ p q) ^ 2 < 1 := by
    have hpyth := sin_sq_add_cos_sq (π * x / piPQ p q)
    have hcpos : 0 < cos (π * x / piPQ p q) ^ 2 := sq_pos_of_ne_zero hcos
    linarith
  have habs : |sin (π * x / piPQ p q)| < 1 := by
    have hlt : |sin (π * x / piPQ p q)| ^ 2 < 1 ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (sin (π * x / piPQ p q))]
  have hlin : HasDerivAt (fun t : ℝ ↦ π * t / piPQ p q) (π / piPQ p q) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul π).div_const (piPQ p q))
  have hsin : HasDerivAt (fun t : ℝ ↦ sin (π * t / piPQ p q))
      (cos (π * x / piPQ p q) * (π / piPQ p q)) x :=
    (hasDerivAt_sin _).comp x hlin
  have harcsin : HasDerivAt arcsin (1 / √(1 - sin (π * x / piPQ p q) ^ 2))
      (sin (π * x / piPQ p q)) :=
    hasDerivAt_arcsin (x := sin (π * x / piPQ p q))
      (by linarith [(abs_lt.mp habs).1]) (by linarith [(abs_lt.mp habs).2])
  have hcomp := (harcsin.comp x hsin).const_mul (piPQ p q / π)
  refine hcomp.congr_deriv ?_
  have hsqrt : √(1 - sin (π * x / piPQ p q) ^ 2) = |cos (π * x / piPQ p q)| := by
    have hpyth : 1 - sin (π * x / piPQ p q) ^ 2 = cos (π * x / piPQ p q) ^ 2 := by
      linarith [sin_sq_add_cos_sq (π * x / piPQ p q)]
    rw [hpyth, sqrt_sq_eq_abs]
  rw [hsqrt]
  split_ifs with hge
  · have hcpos : 0 < cos (π * x / piPQ p q) := lt_of_le_of_ne hge (Ne.symm hcos)
    rw [abs_of_pos hcpos]
    field_simp [pi_ne_zero, hT.ne', hcpos.ne']
  · have hcneg : cos (π * x / piPQ p q) < 0 := not_le.mp hge
    rw [abs_of_neg hcneg]
    field_simp [pi_ne_zero, hT.ne', hcneg.ne]

/-- Isolation of zeros of `t ↦ cos (π * t / piPQ p q)`: if `cos (π * x / piPQ p q) = 0` and
`0 < |t - x| < piPQ p q / 2`, then `cos (π * t / piPQ p q) ≠ 0`. -/
private lemma cos_ne_zero_of_abs_sub_lt_pq {p q x t : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hcos : cos (π * x / piPQ p q) = 0) (hpos : 0 < |t - x|) (hlt : |t - x| < piPQ p q / 2) :
    cos (π * t / piPQ p q) ≠ 0 := by
  have hT : 0 < piPQ p q := piPQ_pos hp hq
  intro hcost
  rw [cos_eq_zero_iff] at hcos hcost
  obtain ⟨k, hk⟩ := hcos
  obtain ⟨m, hm⟩ := hcost
  have hsub : π * (t - x) / piPQ p q = ((m : ℝ) - k) * π := by
    have : π * t / piPQ p q - π * x / piPQ p q = ((m : ℝ) - k) * π := by linarith
    linarith [show π * (t - x) / piPQ p q = π * t / piPQ p q - π * x / piPQ p q by ring]
  have hmk : |((m : ℝ) - k)| * π < π / 2 := by
    have h1 : |π * (t - x) / piPQ p q| = |((m : ℝ) - k)| * π := by
      rw [hsub, abs_mul, abs_of_pos pi_pos]
    rw [← h1, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hT]
    have := mul_lt_mul_of_pos_left hlt pi_pos
    rw [div_lt_iff₀ hT]
    linarith
  have hlt_half : |((m - k : ℤ) : ℝ)| < 1 / 2 := by
    push_cast
    nlinarith [pi_pos]
  have hzero : m - k = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  have htx : t - x = 0 := by
    have hm_eq : (m : ℝ) = k := by exact_mod_cast sub_eq_zero.mp hzero
    rw [hm_eq, sub_self, zero_mul] at hsub
    have hmul : π * (t - x) = 0 := by
      have := congrArg (· * piPQ p q) hsub
      simpa [div_mul_cancel₀ _ hT.ne'] using this
    exact (mul_eq_zero.mp hmul).resolve_left pi_ne_zero
  rw [htx, abs_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Order isomorphism `Icc (-1) 1 ≃o Icc (-(piPQ p q / 2)) (piPQ p q / 2)` given by
`arcsinPQ p q`. -/
private def arcsinPQOrderIso {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    Icc (-1 : ℝ) 1 ≃o Icc (-(piPQ p q / 2)) (piPQ p q / 2) where
  toFun y := ⟨arcsinPQ p q y.1, (bijOn_arcsinPQ hp hq).mapsTo y.2⟩
  invFun u := ⟨Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) u.1,
    Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn u.2)⟩
  left_inv y := Subtype.ext <|
    (bijOn_arcsinPQ hp hq).injOn
      (Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn ((bijOn_arcsinPQ hp hq).mapsTo y.2)))
      y.2 (Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn ((bijOn_arcsinPQ hp hq).mapsTo y.2)))
  right_inv u := Subtype.ext <| Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn u.2)
  map_rel_iff' {y₁ y₂} := by
    change arcsinPQ p q y₁.1 ≤ arcsinPQ p q y₂.1 ↔ y₁.1 ≤ y₂.1
    exact (strictMonoOn_arcsinPQ hp hq).le_iff_le y₁.2 y₂.2

/-- Continuity of the principal inverse of `arcsinPQ p q` on `[-piPQ p q / 2, piPQ p q / 2]`. -/
private lemma continuousOn_invFunOn_arcsinPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ContinuousOn (Function.invFunOn (arcsinPQ p q) (Icc (-1) 1))
      (Icc (-(piPQ p q / 2)) (piPQ p q / 2)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (arcsinPQOrderIso hp hq).toHomeomorph.symm.continuous

/-- Oddness of the principal inverse of `arcsinPQ p q` on `[-piPQ p q / 2, piPQ p q / 2]`. -/
private lemma invFunOn_arcsinPQ_neg {p q u : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hu : u ∈ Icc (-(piPQ p q / 2)) (piPQ p q / 2)) :
    Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) (-u) =
      -Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) u := by
  have hnegu : -u ∈ Icc (-(piPQ p q / 2)) (piPQ p q / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hy_mem := Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn hu)
  have hnegy_mem : -Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) u ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
  have h1 := Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn hnegu)
  have h2 : arcsinPQ p q (-Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) u) = -u := by
    rw [arcsinPQ_neg, Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn hu)]
  exact (bijOn_arcsinPQ hp hq).injOn
    (Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn hnegu)) hnegy_mem (h1.trans h2.symm)

/-- Derivative of the principal inverse of `arcsinPQ p q` on `(-piPQ p q / 2, piPQ p q / 2)`. -/
private lemma hasDerivAt_invFunOn_arcsinPQ {p q u : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hu : u ∈ Ioo (-(piPQ p q / 2)) (piPQ p q / 2)) :
    HasDerivAt (Function.invFunOn (arcsinPQ p q) (Icc (-1) 1))
      ((1 - |Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) u| ^ q) ^ (1 / p)) u := by
  set y := Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) u
  have huIcc : u ∈ Icc (-(piPQ p q / 2)) (piPQ p q / 2) := Ioo_subset_Icc_self hu
  have hyIcc : y ∈ Icc (-1 : ℝ) 1 := Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn huIcc)
  have hy_eq : arcsinPQ p q y = u := Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn huIcc)
  have hyIoo : y ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · refine lt_of_le_of_ne hyIcc.1 ?_
      rintro heq
      rw [← heq, arcsinPQ_neg_one hp hq] at hy_eq
      linarith [hu.1]
    · refine lt_of_le_of_ne hyIcc.2 ?_
      rintro heq
      rw [heq, arcsinPQ_one hp hq] at hy_eq
      linarith [hu.2]
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h1y : 0 < 1 - |y| ^ q := by
    have habs : |y| < 1 := abs_lt.mpr hyIoo
    have hpow : |y| ^ q < 1 := by
      calc |y| ^ q < 1 ^ q := rpow_lt_rpow (abs_nonneg y) habs hq0
        _ = 1 := one_rpow q
    linarith
  have hd_pos : 0 < (1 - |y| ^ q) ^ (-(1 / p)) := rpow_pos_of_pos h1y _
  have hcont : ContinuousAt (Function.invFunOn (arcsinPQ p q) (Icc (-1) 1)) u :=
    (continuousOn_invFunOn_arcsinPQ hp hq).continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hfg : ∀ᶠ t in 𝓝 u,
      arcsinPQ p q (Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) t) = t := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with t ht
    exact Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn ht)
  have hinv := (hasDerivAt_arcsinPQ hp hq hyIoo).of_local_left_inverse hcont hd_pos.ne' hfg
  refine hinv.congr_deriv ?_
  rw [rpow_neg h1y.le, inv_inv]

/-! ### Two-parameter generalized sine and cosine: definitions, symmetries, and calculus -/

/-- The two-parameter generalized sine function $\sin_{p,q} : \mathbb{R} \to [-1, 1]$, inverting
$\arcsin_{p,q}$ on $[-\pi_{p,q} / 2, \pi_{p,q} / 2]$ and extended to $\mathbb{R}$ by reflection
across $\pi_{p,q} / 2$ and $2\pi_{p,q}$-periodicity. -/
def sinPQ (p q x : ℝ) : ℝ :=
  Function.invFunOn (arcsinPQ p q) (Icc (-1) 1)
    ((piPQ p q / π) * arcsin (sin (π * x / piPQ p q)))

/-- Definitional unfolding of `Real.sinPQ`. -/
theorem sinPQ_def (p q x : ℝ) :
    sinPQ p q x =
      Function.invFunOn (arcsinPQ p q) (Icc (-1) 1)
        ((piPQ p q / π) * arcsin (sin (π * x / piPQ p q))) := by
  rw [sinPQ]

/-- The two-parameter generalized cosine function
$\cos_{p,q}(x) = \frac{d}{dx} \sin_{p,q}(x)$. -/
def cosPQ (p q x : ℝ) : ℝ := deriv (sinPQ p q) x

/-- Definitional unfolding of `Real.cosPQ`. -/
theorem cosPQ_def (p q x : ℝ) : cosPQ p q x = deriv (sinPQ p q) x := by
  rw [cosPQ]

/-- On the diagonal $p = q > 1$, $\sin_{p,p}$ coincides with $\sin_p$. -/
theorem sinPQ_self {p : ℝ} (hp : 1 < p) (x : ℝ) : sinPQ p p x = sinP p x := by
  simp only [sinPQ_def, sinP_def, piPQ_self hp,
    show arcsinPQ p p = arcsinP p from funext (arcsinPQ_self hp)]

/-- On the diagonal $p = q > 1$, $\cos_{p,p}$ coincides with $\cos_p$. -/
theorem cosPQ_self {p : ℝ} (hp : 1 < p) (x : ℝ) : cosPQ p p x = cosP p x := by
  rw [cosPQ_def, cosP_def, show sinPQ p p = sinP p from funext (sinPQ_self hp)]

/-- At $(p, q) = (2, 2)$, $\sin_{2,2}$ coincides with the classical sine function on
$\mathbb{R}$. -/
@[simp, grind =]
theorem sinPQ_two_two (x : ℝ) : sinPQ 2 2 x = sin x := by
  rw [sinPQ_self one_lt_two x, sinP_two x]

/-- At $(p, q) = (2, 2)$, $\cos_{2,2}$ coincides with the classical cosine function on
$\mathbb{R}$. -/
@[simp, grind =]
theorem cosPQ_two_two (x : ℝ) : cosPQ 2 2 x = cos x := by
  rw [cosPQ_self one_lt_two x, cosP_two x]

/-- For $p > 1$ and $q > 1$, $\sin_{p,q}$ is continuous on $\mathbb{R}$. -/
theorem continuous_sinPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : Continuous (sinPQ p q) := by
  have hfold : Continuous (fun x : ℝ ↦ (piPQ p q / π) * arcsin (sin (π * x / piPQ p q))) := by
    fun_prop
  have hcomp := (continuousOn_invFunOn_arcsinPQ hp hq).comp_continuous hfold
    (foldPiPQ_mem_Icc hp hq)
  have hfun : (Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) ∘
      fun x : ℝ ↦ (piPQ p q / π) * arcsin (sin (π * x / piPQ p q))) = sinPQ p q :=
    funext fun x ↦ (sinPQ_def p q x).symm
  rwa [hfun] at hcomp

/-- Range bound for $\sin_{p,q}$: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$|\sin_{p,q}(x)| \le 1$. -/
theorem abs_sinPQ_le_one {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) : |sinPQ p q x| ≤ 1 :=
  abs_le.mpr (Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn (foldPiPQ_mem_Icc hp hq x)))

/-- Right-inverse identity: for $p > 1$, $q > 1$, and
$x \in [-\pi_{p,q} / 2, \pi_{p,q} / 2]$, $\arcsin_{p,q}(\sin_{p,q}(x)) = x$. -/
theorem arcsinPQ_sinPQ {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hx : x ∈ Icc (-(piPQ p q / 2)) (piPQ p q / 2)) :
    arcsinPQ p q (sinPQ p q x) = x := by
  rw [sinPQ_def, foldPiPQ_eq_self hp hq hx]
  exact Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn hx)

/-- Left-inverse identity: for $p > 1$, $q > 1$, and $y \in [-1, 1]$,
$\sin_{p,q}(\arcsin_{p,q}(y)) = y$. -/
theorem sinPQ_arcsinPQ {p q y : ℝ} (hp : 1 < p) (hq : 1 < q) (hy : y ∈ Icc (-1 : ℝ) 1) :
    sinPQ p q (arcsinPQ p q y) = y := by
  have hmem := (bijOn_arcsinPQ hp hq).mapsTo hy
  rw [sinPQ_def, foldPiPQ_eq_self hp hq hmem]
  exact (bijOn_arcsinPQ hp hq).injOn
    (Function.invFunOn_mem ((bijOn_arcsinPQ hp hq).surjOn hmem)) hy
    (Function.invFunOn_eq ((bijOn_arcsinPQ hp hq).surjOn hmem))

/-- Oddness of $\sin_{p,q}$: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$\sin_{p,q}(-x) = -\sin_{p,q}(x)$. -/
theorem sinPQ_neg {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    sinPQ p q (-x) = -sinPQ p q x := by
  rw [sinPQ_def, sinPQ_def, show π * (-x) / piPQ p q = -(π * x / piPQ p q) by ring,
    sin_neg, arcsin_neg, mul_neg]
  exact invFunOn_arcsinPQ_neg hp hq (foldPiPQ_mem_Icc hp hq x)

/-- Reflection symmetry of $\sin_{p,q}$: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$\sin_{p,q}(\pi_{p,q} - x) = \sin_{p,q}(x)$. -/
theorem sinPQ_piPQ_sub {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    sinPQ p q (piPQ p q - x) = sinPQ p q x := by
  have hT : piPQ p q ≠ 0 := (piPQ_pos hp hq).ne'
  rw [sinPQ_def, sinPQ_def,
    show π * (piPQ p q - x) / piPQ p q = π - π * x / piPQ p q by field_simp [hT], sin_pi_sub]

/-- Half-period antiperiodicity of $\sin_{p,q}$: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$\sin_{p,q}(x + \pi_{p,q}) = -\sin_{p,q}(x)$. -/
theorem sinPQ_add_piPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    sinPQ p q (x + piPQ p q) = -sinPQ p q x := by
  have hT : piPQ p q ≠ 0 := (piPQ_pos hp hq).ne'
  rw [sinPQ_def, sinPQ_def,
    show π * (x + piPQ p q) / piPQ p q = π * x / piPQ p q + π by field_simp [hT],
    sin_add_pi, arcsin_neg, mul_neg]
  exact invFunOn_arcsinPQ_neg hp hq (foldPiPQ_mem_Icc hp hq x)

/-- Full-period periodicity of $\sin_{p,q}$: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$\sin_{p,q}(x + 2\pi_{p,q}) = \sin_{p,q}(x)$. -/
theorem sinPQ_add_two_piPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    sinPQ p q (x + 2 * piPQ p q) = sinPQ p q x := by
  rw [show x + 2 * piPQ p q = (x + piPQ p q) + piPQ p q by ring,
    sinPQ_add_piPQ hp hq, sinPQ_add_piPQ hp hq, neg_neg]

/-- Value of $\sin_{p,q}$ at $0$: for $p > 1$ and $q > 1$, $\sin_{p,q}(0) = 0$. -/
theorem sinPQ_zero {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : sinPQ p q 0 = 0 := by
  simpa only [arcsinPQ_zero] using sinPQ_arcsinPQ hp hq (y := 0) (by norm_num)

/-- Value of $\sin_{p,q}$ at $\pi_{p,q} / 2$: for $p > 1$ and $q > 1$,
$\sin_{p,q}(\pi_{p,q} / 2) = 1$. -/
theorem sinPQ_piPQ_div_two {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    sinPQ p q (piPQ p q / 2) = 1 := by
  simpa only [arcsinPQ_one hp hq] using sinPQ_arcsinPQ hp hq (y := 1) (by norm_num)

/-- Value of $\sin_{p,q}$ at $-\pi_{p,q} / 2$: for $p > 1$ and $q > 1$,
$\sin_{p,q}(-\pi_{p,q} / 2) = -1$. -/
theorem sinPQ_neg_piPQ_div_two {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    sinPQ p q (-(piPQ p q / 2)) = -1 := by
  rw [sinPQ_neg hp hq, sinPQ_piPQ_div_two hp hq]

/-- Value of $\sin_{p,q}$ at $\pi_{p,q}$: for $p > 1$ and $q > 1$,
$\sin_{p,q}(\pi_{p,q}) = 0$. -/
theorem sinPQ_piPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : sinPQ p q (piPQ p q) = 0 := by
  simpa only [zero_add, neg_zero] using
    (sinPQ_add_piPQ hp hq 0).trans (by rw [sinPQ_zero hp hq, neg_zero])

/-- For $p > 1$ and $q > 1$, $\sin_{p,q}$ is strictly increasing on
$[-\pi_{p,q} / 2, \pi_{p,q} / 2]$. -/
theorem strictMonoOn_sinPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    StrictMonoOn (sinPQ p q) (Icc (-(piPQ p q / 2)) (piPQ p q / 2)) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hmono : arcsinPQ p q (sinPQ p q y) ≤ arcsinPQ p q (sinPQ p q x) :=
    (strictMonoOn_arcsinPQ hp hq).monotoneOn
      (abs_le.mp (abs_sinPQ_le_one hp hq y)) (abs_le.mp (abs_sinPQ_le_one hp hq x)) hle
  rw [arcsinPQ_sinPQ hp hq hy, arcsinPQ_sinPQ hp hq hx] at hmono
  linarith

/-- For $p > 1$, $q > 1$, and $x \in (0, \pi_{p,q})$, $\sin_{p,q}(x) > 0$. -/
theorem sinPQ_pos_of_mem_Ioo {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hx : x ∈ Ioo 0 (piPQ p q)) : 0 < sinPQ p q x := by
  have hT : 0 < piPQ p q := piPQ_pos hp hq
  rcases le_or_gt x (piPQ p q / 2) with hle | hgt
  · rw [← sinPQ_zero hp hq]
    exact strictMonoOn_sinPQ hp hq ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], hle⟩ hx.1
  · rw [← sinPQ_piPQ_sub hp hq, ← sinPQ_zero hp hq]
    exact strictMonoOn_sinPQ hp hq ⟨by linarith, by linarith⟩
      ⟨by linarith [hx.2], by linarith⟩ (sub_pos.mpr hx.2)

/-- For $p > 1$, $q > 1$, and $x \in (-\pi_{p,q}, 0)$, $\sin_{p,q}(x) < 0$. -/
theorem sinPQ_neg_of_mem_Ioo {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hx : x ∈ Ioo (-piPQ p q) 0) : sinPQ p q x < 0 := by
  have hneg : -x ∈ Ioo 0 (piPQ p q) := ⟨neg_pos.mpr hx.2, neg_lt.mp hx.1⟩
  have hpos := sinPQ_pos_of_mem_Ioo hp hq hneg
  rw [sinPQ_neg hp hq] at hpos
  linarith

/-- When `cos (π * x / piPQ p q) = 0`, we have `|sinPQ p q x| = 1`. -/
private lemma abs_sinPQ_eq_one_of_cos_eq_zero {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hcos : cos (π * x / piPQ p q) = 0) : |sinPQ p q x| = 1 := by
  have habs_sin : |sin (π * x / piPQ p q)| = 1 := by
    have hpyth := sin_sq_add_cos_sq (π * x / piPQ p q)
    rw [hcos, zero_pow two_ne_zero, add_zero] at hpyth
    have hsq : |sin (π * x / piPQ p q)| ^ 2 = 1 := by simpa [sq_abs] using hpyth
    nlinarith [abs_nonneg (sin (π * x / piPQ p q))]
  rcases eq_or_eq_neg_of_abs_eq habs_sin with h1 | hm1
  · have hval : sinPQ p q x = 1 := by
      rw [sinPQ_def, h1, arcsin_one,
        show (piPQ p q / π) * (π / 2) = piPQ p q / 2 by field_simp [pi_ne_zero]]
      have h := sinPQ_piPQ_div_two hp hq
      rw [sinPQ_def, foldPiPQ_eq_self hp hq ⟨by linarith [piPQ_pos hp hq], le_rfl⟩] at h
      exact h
    simp [hval]
  · have hval : sinPQ p q x = -1 := by
      rw [sinPQ_def, hm1, arcsin_neg_one,
        show (piPQ p q / π) * (-(π / 2)) = -(piPQ p q / 2) by field_simp [pi_ne_zero]]
      have h := sinPQ_neg_piPQ_div_two hp hq
      rw [sinPQ_def, foldPiPQ_eq_self hp hq ⟨le_rfl, by linarith [piPQ_pos hp hq]⟩] at h
      exact h
    simp [hval]

/-- Explicit formula for the derivative of `sinPQ p q` at every point `x : ℝ`. -/
private lemma hasDerivAt_sinPQ_explicit {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    HasDerivAt (sinPQ p q)
      ((if 0 ≤ cos (π * x / piPQ p q) then (1 : ℝ) else -1) *
        (1 - |sinPQ p q x| ^ q) ^ (1 / p)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hT : 0 < piPQ p q := piPQ_pos hp hq
  let g : ℝ → ℝ := fun t ↦
    (if 0 ≤ cos (π * t / piPQ p q) then (1 : ℝ) else -1) * (1 - |sinPQ p q t| ^ q) ^ (1 / p)
  have haway : ∀ t, cos (π * t / piPQ p q) ≠ 0 → HasDerivAt (sinPQ p q) (g t) t := by
    intro t hcos
    have hu := foldPiPQ_mem_Ioo_of_cos_ne_zero hp hq hcos
    have h1 := hasDerivAt_invFunOn_arcsinPQ hp hq hu
    have h2 := hasDerivAt_foldPiPQ hp hq hcos
    have hcomp := h1.comp t h2
    have hfun : (Function.invFunOn (arcsinPQ p q) (Icc (-1) 1) ∘
        fun s : ℝ ↦ (piPQ p q / π) * arcsin (sin (π * s / piPQ p q))) = sinPQ p q :=
      funext fun s ↦ (sinPQ_def p q s).symm
    rw [hfun] at hcomp
    exact hcomp.congr_deriv (by rw [← sinPQ_def, mul_comm])
  by_cases hcos : cos (π * x / piPQ p q) = 0
  · have habs_sinPQ : |sinPQ p q x| = 1 := abs_sinPQ_eq_one_of_cos_eq_zero hp hq hcos
    have hgx : g x = 0 := by
      simp [g, habs_sinPQ, one_rpow, Real.zero_rpow (inv_pos.mpr hp0).ne']
    have hg_cont : ContinuousAt g x := by
      rw [ContinuousAt, hgx, tendsto_zero_iff_norm_tendsto_zero]
      have hrad : ContinuousAt (fun t : ℝ ↦ (1 - |sinPQ p q t| ^ q) ^ (1 / p)) x :=
        ((continuous_const.sub ((continuous_sinPQ hp hq).abs.rpow_const fun _ ↦
          Or.inr hq0.le)).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp0).le).continuousAt
      have hrad0 : (1 - |sinPQ p q x| ^ q) ^ (1 / p) = 0 := by
        rw [habs_sinPQ, one_rpow, sub_self, Real.zero_rpow (one_div_pos.mpr hp0).ne']
      have hrad_tend : Tendsto (fun t : ℝ ↦ (1 - |sinPQ p q t| ^ q) ^ (1 / p)) (𝓝 x) (𝓝 0) := by
        simpa only [hrad0] using hrad.tendsto
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hrad_tend
      have habs_if : |(if 0 ≤ cos (π * t / piPQ p q) then (1 : ℝ) else -1)| = 1 := by
        split_ifs <;> norm_num
      have h1nonneg : 0 ≤ 1 - |sinPQ p q t| ^ q := by
        have hle : |sinPQ p q t| ^ q ≤ 1 := by
          calc |sinPQ p q t| ^ q ≤ 1 ^ q :=
                rpow_le_rpow (abs_nonneg _) (abs_sinPQ_le_one hp hq t) hq0.le
            _ = 1 := one_rpow q
        linarith
      simp only [g, Real.norm_eq_abs, abs_mul, habs_if, one_mul,
        abs_of_nonneg (rpow_nonneg h1nonneg _), le_rfl]
    refine hasDerivAt_of_continuousAt_deriv_pq (half_pos hT) (continuous_sinPQ hp hq)
      (fun t hpos hlt ↦ ?_) hg_cont
    exact haway t (cos_ne_zero_of_abs_sub_lt_pq hp hq hcos hpos hlt)
  · exact haway x hcos

/-- For $p > 1$ and $q > 1$, $\sin_{p,q}$ is differentiable everywhere on $\mathbb{R}$ with
derivative $\cos_{p,q}$. -/
theorem hasDerivAt_sinPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    HasDerivAt (sinPQ p q) (cosPQ p q x) x := by
  have h := hasDerivAt_sinPQ_explicit hp hq x
  rwa [cosPQ_def, h.deriv]

/-- Explicit representation of $\cos_{p,q}(x)$ in terms of $\sin_{p,q}(x)$ and the sign of
$\cos(\pi x / \pi_{p,q})$. -/
private lemma cosPQ_eq_sign_mul {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    cosPQ p q x =
      (if 0 ≤ cos (π * x / piPQ p q) then (1 : ℝ) else -1) *
        (1 - |sinPQ p q x| ^ q) ^ (1 / p) := by
  rw [cosPQ_def, (hasDerivAt_sinPQ_explicit hp hq x).deriv]

/-- $(p, q)$-Pythagorean identity: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$|\cos_{p,q}(x)|^p + |\sin_{p,q}(x)|^q = 1$. -/
theorem abs_cosPQ_rpow_add_abs_sinPQ_rpow {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    |cosPQ p q x| ^ p + |sinPQ p q x| ^ q = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h1nonneg : 0 ≤ 1 - |sinPQ p q x| ^ q := by
    have hle : |sinPQ p q x| ^ q ≤ 1 := by
      calc |sinPQ p q x| ^ q ≤ 1 ^ q :=
            rpow_le_rpow (abs_nonneg _) (abs_sinPQ_le_one hp hq x) hq0.le
        _ = 1 := one_rpow q
    linarith
  have habs_cos : |cosPQ p q x| = (1 - |sinPQ p q x| ^ q) ^ (1 / p) := by
    rw [cosPQ_eq_sign_mul hp hq x, abs_mul]
    have habs_if : |(if 0 ≤ cos (π * x / piPQ p q) then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> norm_num
    rw [habs_if, one_mul, abs_of_nonneg (rpow_nonneg h1nonneg _)]
  rw [habs_cos, ← rpow_mul h1nonneg, one_div_mul_cancel hp0.ne', rpow_one]
  ring

/-- Range bound for $\cos_{p,q}$: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$|\cos_{p,q}(x)| \le 1$. -/
theorem abs_cosPQ_le_one {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) : |cosPQ p q x| ≤ 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hle : |cosPQ p q x| ^ p ≤ 1 ^ p := by
    rw [one_rpow]
    linarith [abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq x, rpow_nonneg (abs_nonneg (sinPQ p q x)) q]
  by_contra hgt
  push Not at hgt
  have := rpow_lt_rpow zero_le_one hgt hp0
  linarith

/-- Evenness of $\cos_{p,q}$: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$\cos_{p,q}(-x) = \cos_{p,q}(x)$. -/
theorem cosPQ_neg {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    cosPQ p q (-x) = cosPQ p q x := by
  have h1 : HasDerivAt (fun t ↦ sinPQ p q (-t)) (cosPQ p q (-x) * (-1)) x :=
    (hasDerivAt_sinPQ hp hq (-x)).comp x (hasDerivAt_id x).neg
  have h2 : HasDerivAt (fun t ↦ sinPQ p q (-t)) (-cosPQ p q x) x := by
    have heq : (fun t ↦ sinPQ p q (-t)) = fun t ↦ -sinPQ p q t := funext (sinPQ_neg hp hq)
    rw [heq]
    exact (hasDerivAt_sinPQ hp hq x).neg
  linarith [h1.unique h2]

/-- Reflection antisymmetry of $\cos_{p,q}$: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$\cos_{p,q}(\pi_{p,q} - x) = -\cos_{p,q}(x)$. -/
theorem cosPQ_piPQ_sub {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    cosPQ p q (piPQ p q - x) = -cosPQ p q x := by
  have h1 : HasDerivAt (fun t ↦ sinPQ p q (piPQ p q - t)) (cosPQ p q (piPQ p q - x) * (-1)) x :=
    (hasDerivAt_sinPQ hp hq (piPQ p q - x)).comp x
      ((hasDerivAt_const x (piPQ p q)).sub (hasDerivAt_id x) |>.congr_deriv (by ring))
  have h2 : HasDerivAt (fun t ↦ sinPQ p q (piPQ p q - t)) (cosPQ p q x) x := by
    have heq : (fun t ↦ sinPQ p q (piPQ p q - t)) = sinPQ p q := funext (sinPQ_piPQ_sub hp hq)
    rw [heq]
    exact hasDerivAt_sinPQ hp hq x
  linarith [h1.unique h2]

/-- Half-period antiperiodicity of $\cos_{p,q}$: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$\cos_{p,q}(x + \pi_{p,q}) = -\cos_{p,q}(x)$. -/
theorem cosPQ_add_piPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    cosPQ p q (x + piPQ p q) = -cosPQ p q x := by
  have h1 : HasDerivAt (fun t ↦ sinPQ p q (t + piPQ p q)) (cosPQ p q (x + piPQ p q)) x := by
    have h := (hasDerivAt_sinPQ hp hq (x + piPQ p q)).comp x
      ((hasDerivAt_id x).add_const (piPQ p q))
    exact h.congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun t ↦ sinPQ p q (t + piPQ p q)) (-cosPQ p q x) x := by
    have heq : (fun t ↦ sinPQ p q (t + piPQ p q)) = fun t ↦ -sinPQ p q t :=
      funext (sinPQ_add_piPQ hp hq)
    rw [heq]
    exact (hasDerivAt_sinPQ hp hq x).neg
  exact h1.unique h2

/-- Full-period periodicity of $\cos_{p,q}$: for $p > 1$, $q > 1$, and $x \in \mathbb{R}$,
$\cos_{p,q}(x + 2\pi_{p,q}) = \cos_{p,q}(x)$. -/
theorem cosPQ_add_two_piPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (x : ℝ) :
    cosPQ p q (x + 2 * piPQ p q) = cosPQ p q x := by
  rw [show x + 2 * piPQ p q = (x + piPQ p q) + piPQ p q by ring,
    cosPQ_add_piPQ hp hq, cosPQ_add_piPQ hp hq, neg_neg]

/-- Value of $\cos_{p,q}$ at $0$: for $p > 1$ and $q > 1$, $\cos_{p,q}(0) = 1$. -/
theorem cosPQ_zero {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : cosPQ p q 0 = 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [cosPQ_eq_sign_mul hp hq 0]
  simp [sinPQ_zero hp hq, Real.zero_rpow hq0.ne']

/-- Value of $\cos_{p,q}$ at $\pi_{p,q} / 2$: for $p > 1$ and $q > 1$,
$\cos_{p,q}(\pi_{p,q} / 2) = 0$. -/
theorem cosPQ_piPQ_div_two {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    cosPQ p q (piPQ p q / 2) = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [cosPQ_eq_sign_mul hp hq (piPQ p q / 2), sinPQ_piPQ_div_two hp hq]
  simp [Real.zero_rpow (inv_pos.mpr hp0).ne']

/-- Value of $\cos_{p,q}$ at $-\pi_{p,q} / 2$: for $p > 1$ and $q > 1$,
$\cos_{p,q}(-\pi_{p,q} / 2) = 0$. -/
theorem cosPQ_neg_piPQ_div_two {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    cosPQ p q (-(piPQ p q / 2)) = 0 := by
  rw [cosPQ_neg hp hq, cosPQ_piPQ_div_two hp hq]

/-- Value of $\cos_{p,q}$ at $\pi_{p,q}$: for $p > 1$ and $q > 1$,
$\cos_{p,q}(\pi_{p,q}) = -1$. -/
theorem cosPQ_piPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : cosPQ p q (piPQ p q) = -1 := by
  simpa only [zero_add] using (cosPQ_add_piPQ hp hq 0).trans (by rw [cosPQ_zero hp hq])

/-- For $p > 1$, $q > 1$, and $x \in (-\pi_{p,q} / 2, \pi_{p,q} / 2)$, $\cos_{p,q}(x) > 0$. -/
theorem cosPQ_pos_of_mem_Ioo {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hx : x ∈ Ioo (-(piPQ p q / 2)) (piPQ p q / 2)) : 0 < cosPQ p q x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hT : 0 < piPQ p q := piPQ_pos hp hq
  have hθ1 : -(π / 2) < π * x / piPQ p q := by
    rw [lt_div_iff₀ hT]
    have := mul_lt_mul_of_pos_left hx.1 pi_pos
    linarith
  have hθ2 : π * x / piPQ p q < π / 2 := by
    rw [div_lt_iff₀ hT]
    have := mul_lt_mul_of_pos_left hx.2 pi_pos
    linarith
  have hcos : 0 < cos (π * x / piPQ p q) := cos_pos_of_mem_Ioo ⟨hθ1, hθ2⟩
  have hlt1 : sinPQ p q x < 1 := by
    rw [← sinPQ_piPQ_div_two hp hq]
    exact strictMonoOn_sinPQ hp hq (Ioo_subset_Icc_self hx) ⟨by linarith, le_rfl⟩ hx.2
  have hgt_m1 : -1 < sinPQ p q x := by
    rw [← sinPQ_neg_piPQ_div_two hp hq]
    exact strictMonoOn_sinPQ hp hq ⟨le_rfl, by linarith⟩ (Ioo_subset_Icc_self hx) hx.1
  have habs : |sinPQ p q x| < 1 := abs_lt.mpr ⟨hgt_m1, hlt1⟩
  have h1 : 0 < 1 - |sinPQ p q x| ^ q := by
    have hpow : |sinPQ p q x| ^ q < 1 := by
      calc |sinPQ p q x| ^ q < 1 ^ q := rpow_lt_rpow (abs_nonneg _) habs hq0
        _ = 1 := one_rpow q
    linarith
  rw [cosPQ_eq_sign_mul hp hq x]
  simp only [hcos.le, ↓reduceIte, one_mul]
  exact rpow_pos_of_pos h1 _

/-- For $p > 1$ and $q > 1$, $\cos_{p,q}$ is continuous on $\mathbb{R}$. -/
theorem continuous_cosPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : Continuous (cosPQ p q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrad : Continuous (fun t : ℝ ↦ (1 - |sinPQ p q t| ^ q) ^ (1 / p)) :=
    (continuous_const.sub ((continuous_sinPQ hp hq).abs.rpow_const fun _ ↦
      Or.inr hq0.le)).rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp0).le
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy (cos (π * x / piPQ p q)) 0 with hneg | hzero | hpos
  · have hcont_cos : ContinuousAt (fun t : ℝ ↦ cos (π * t / piPQ p q)) x := by fun_prop
    have hev : cosPQ p q =ᶠ[𝓝 x] fun t ↦ -(1 - |sinPQ p q t| ^ q) ^ (1 / p) := by
      filter_upwards [hcont_cos.eventually (gt_mem_nhds hneg)] with t ht
      rw [cosPQ_eq_sign_mul hp hq t]
      simp only [ht.not_ge, ↓reduceIte, neg_mul, one_mul]
    exact hrad.continuousAt.neg.congr hev.symm
  · have habs_sinPQ : |sinPQ p q x| = 1 := abs_sinPQ_eq_one_of_cos_eq_zero hp hq hzero
    have hcosx : cosPQ p q x = 0 := by
      rw [cosPQ_eq_sign_mul hp hq x, habs_sinPQ]
      simp [Real.zero_rpow (inv_pos.mpr hp0).ne']
    rw [ContinuousAt, hcosx, tendsto_zero_iff_norm_tendsto_zero]
    have hrad0 : (1 - |sinPQ p q x| ^ q) ^ (1 / p) = 0 := by
      rw [habs_sinPQ, one_rpow, sub_self, Real.zero_rpow (one_div_pos.mpr hp0).ne']
    have htend : Tendsto (fun t : ℝ ↦ (1 - |sinPQ p q t| ^ q) ^ (1 / p)) (𝓝 x) (𝓝 0) := by
      simpa only [hrad0] using (hrad.continuousAt (x := x)).tendsto
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) htend
    have h1nonneg : 0 ≤ 1 - |sinPQ p q t| ^ q := by
      have hle : |sinPQ p q t| ^ q ≤ 1 := by
        calc |sinPQ p q t| ^ q ≤ 1 ^ q :=
              rpow_le_rpow (abs_nonneg _) (abs_sinPQ_le_one hp hq t) hq0.le
          _ = 1 := one_rpow q
      linarith
    have habs_if : |(if 0 ≤ cos (π * t / piPQ p q) then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> norm_num
    rw [cosPQ_eq_sign_mul hp hq t, Real.norm_eq_abs, abs_mul, habs_if, one_mul,
      abs_of_nonneg (rpow_nonneg h1nonneg _)]
  · have hcont_cos : ContinuousAt (fun t : ℝ ↦ cos (π * t / piPQ p q)) x := by fun_prop
    have hev : cosPQ p q =ᶠ[𝓝 x] fun t ↦ (1 - |sinPQ p q t| ^ q) ^ (1 / p) := by
      filter_upwards [hcont_cos.eventually (lt_mem_nhds hpos)] with t ht
      rw [cosPQ_eq_sign_mul hp hq t]
      simp only [ht.le, ↓reduceIte, one_mul]
    exact hrad.continuousAt.congr hev.symm

/-- For $p > 1$ and $q > 1$, $\sin_{p,q}$ is continuously differentiable ($C^1$) on
$\mathbb{R}$. -/
theorem contDiff_one_sinPQ {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : ContDiff ℝ 1 (sinPQ p q) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_sinPQ hp hq x).differentiableAt, ?_⟩
  have hderiv : deriv (sinPQ p q) = cosPQ p q := funext fun x ↦ (hasDerivAt_sinPQ hp hq x).deriv
  rw [hderiv]
  exact continuous_cosPQ hp hq

/-! ### Sub-identity inequality and second-derivative regularity -/

/-- Strict sub-identity inequality: for $p > 1$, $q > 1$, and $x > 0$,
$\sin_{p,q}(x) < x$. -/
theorem sinPQ_lt_id_of_pos {p q x : ℝ} (hp : 1 < p) (hq : 1 < q) (hx : 0 < x) :
    sinPQ p q x < x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hT : 0 < piPQ p q := piPQ_pos hp hq
  set u : ℝ := min (x / 2) (piPQ p q / 4)
  have hu_pos : 0 < u := lt_min (half_pos hx) (by linarith)
  have hu_lt_x : u < x := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hx)
  have hu_lt_half : u < piPQ p q / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsin_u : 0 < sinPQ p q u :=
    sinPQ_pos_of_mem_Ioo hp hq ⟨hu_pos, lt_trans hu_lt_half (half_lt_self hT)⟩
  have hcos_u_lt : cosPQ p q u < 1 := by
    have hsp : 0 < |sinPQ p q u| ^ q := rpow_pos_of_pos (abs_pos.mpr hsin_u.ne') q
    have hpyth := abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq u
    have hcp_lt : |cosPQ p q u| ^ p < 1 ^ p := by rw [one_rpow]; linarith
    have habs_lt : |cosPQ p q u| < 1 := by
      by_contra hge
      push Not at hge
      linarith [rpow_le_rpow zero_le_one hge hp0.le]
    exact lt_of_le_of_lt (le_abs_self _) habs_lt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (sinPQ p q) (cosPQ p q) hu_pos
    (continuous_sinPQ hp hq).continuousOn (fun t _ ↦ hasDerivAt_sinPQ hp hq t)
  have hsin_c_pos : 0 < sinPQ p q c :=
    sinPQ_pos_of_mem_Ioo hp hq ⟨hc.1, lt_trans hc.2 (lt_trans hu_lt_half (half_lt_self hT))⟩
  have hcos_c_lt : cosPQ p q c < 1 := by
    have hsp : 0 < |sinPQ p q c| ^ q := rpow_pos_of_pos (abs_pos.mpr hsin_c_pos.ne') q
    have hpyth := abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq c
    have hcp_lt : |cosPQ p q c| ^ p < 1 ^ p := by rw [one_rpow]; linarith
    have habs_lt : |cosPQ p q c| < 1 := by
      by_contra hge
      push Not at hge
      linarith [rpow_le_rpow zero_le_one hge hp0.le]
    exact lt_of_le_of_lt (le_abs_self _) habs_lt
  have hsin_u_lt : sinPQ p q u < u := by
    rw [sinPQ_zero hp hq, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hslope
    nlinarith
  have hmono : Monotone (fun t : ℝ ↦ t - sinPQ p q t) := by
    refine monotone_of_deriv_nonneg
      (fun t ↦ ((hasDerivAt_id t).sub (hasDerivAt_sinPQ hp hq t)).differentiableAt)
      fun t ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ s - sinPQ p q s) (1 - cosPQ p q t) t :=
      (hasDerivAt_id t).sub (hasDerivAt_sinPQ hp hq t)
    rw [hd.deriv]
    have hle : cosPQ p q t ≤ 1 := le_trans (le_abs_self _) (abs_cosPQ_le_one hp hq t)
    linarith
  have hle_diff := hmono hu_lt_x.le
  dsimp only at hle_diff
  linarith

/-- Non-strict sub-identity inequality: for $p > 1$, $q > 1$, and $x \ge 0$,
$\sin_{p,q}(x) \le x$. -/
theorem sinPQ_le_id_of_nonneg {p q x : ℝ} (hp : 1 < p) (hq : 1 < q) (hx : 0 ≤ x) :
    sinPQ p q x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [sinPQ_zero hp hq]
  · exact (sinPQ_lt_id_of_pos hp hq hpos).le

/-- Second-derivative formula on the lower half-period: for $p > 1$, $q > 1$, and
$x \in (0, \pi_{p,q} / 2)$,
$\cos_{p,q}'(x) = -\frac{q}{p}\,\sin_{p,q}(x)^{q - 1}\,\cos_{p,q}(x)^{2 - p}$. -/
theorem hasDerivAt_cosPQ_of_mem_Ioo_half {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hx : x ∈ Ioo 0 (piPQ p q / 2)) :
    HasDerivAt (cosPQ p q)
      (-(q / p) * sinPQ p q x ^ (q - 1) * cosPQ p q x ^ (2 - p)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hT : 0 < piPQ p q := piPQ_pos hp hq
  have hsin_pos : 0 < sinPQ p q x :=
    sinPQ_pos_of_mem_Ioo hp hq ⟨hx.1, lt_trans hx.2 (half_lt_self hT)⟩
  have hcos_pos : 0 < cosPQ p q x :=
    cosPQ_pos_of_mem_Ioo hp hq ⟨by linarith [hx.1], hx.2⟩
  have hq_pos : 0 < 1 - sinPQ p q x ^ q := by
    have hpyth := abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq x
    rw [abs_of_pos hcos_pos, abs_of_pos hsin_pos] at hpyth
    have hcp : 0 < cosPQ p q x ^ p := rpow_pos_of_pos hcos_pos p
    linarith
  have hev : cosPQ p q =ᶠ[𝓝 x] fun t ↦ (1 - sinPQ p q t ^ q) ^ (1 / p) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have hst : 0 < sinPQ p q t :=
      sinPQ_pos_of_mem_Ioo hp hq ⟨ht.1, lt_trans ht.2 (half_lt_self hT)⟩
    have hct : 0 < cosPQ p q t :=
      cosPQ_pos_of_mem_Ioo hp hq ⟨by linarith [ht.1], ht.2⟩
    have hpyth := abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq t
    rw [abs_of_pos hct, abs_of_pos hst] at hpyth
    have hcs : cosPQ p q t ^ p = 1 - sinPQ p q t ^ q := by linarith
    rw [← hcs, ← rpow_mul hct.le, mul_one_div_cancel hp0.ne', rpow_one]
  have hsin_rpow : HasDerivAt (fun t ↦ sinPQ p q t ^ q)
      (q * sinPQ p q x ^ (q - 1) * cosPQ p q x) x :=
    (hasDerivAt_rpow_const (Or.inl hsin_pos.ne')).comp x (hasDerivAt_sinPQ hp hq x)
  have hbase : HasDerivAt (fun t ↦ 1 - sinPQ p q t ^ q)
      (-(q * sinPQ p q x ^ (q - 1) * cosPQ p q x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub hsin_rpow).congr_deriv (by ring)
  have hout : HasDerivAt (fun u : ℝ ↦ u ^ (1 / p))
      ((1 / p) * (1 - sinPQ p q x ^ q) ^ (1 / p - 1)) (1 - sinPQ p q x ^ q) :=
    hasDerivAt_rpow_const (Or.inl hq_pos.ne')
  refine (hout.comp x hbase).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hq_eq : 1 - sinPQ p q x ^ q = cosPQ p q x ^ p := by
    have hpyth := abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq x
    rw [abs_of_pos hcos_pos, abs_of_pos hsin_pos] at hpyth
    linarith
  have hpow : (1 - sinPQ p q x ^ q) ^ (1 / p - 1) * cosPQ p q x = cosPQ p q x ^ (2 - p) := by
    rw [hq_eq, ← rpow_mul hcos_pos.le]
    have hexp : p * (1 / p - 1) = 1 - p := by field_simp [hp0.ne']
    rw [hexp, ← rpow_add_one hcos_pos.ne']
    congr 1
    ring
  calc (1 / p) * (1 - sinPQ p q x ^ q) ^ (1 / p - 1) *
        -(q * sinPQ p q x ^ (q - 1) * cosPQ p q x)
      = -(q / p) * sinPQ p q x ^ (q - 1) *
          ((1 - sinPQ p q x ^ q) ^ (1 / p - 1) * cosPQ p q x) := by ring
    _ = -(q / p) * sinPQ p q x ^ (q - 1) * cosPQ p q x ^ (2 - p) := by rw [hpow]

/-- Second-derivative formula on the upper half-period: for $p > 1$, $q > 1$, and
$x \in (\pi_{p,q} / 2, \pi_{p,q})$,
$\cos_{p,q}'(x) = -\frac{q}{p}\,\sin_{p,q}(x)^{q - 1}\,(-\cos_{p,q}(x))^{2 - p}$. -/
theorem hasDerivAt_cosPQ_of_mem_Ioo_upper {p q x : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hx : x ∈ Ioo (piPQ p q / 2) (piPQ p q)) :
    HasDerivAt (cosPQ p q)
      (-(q / p) * sinPQ p q x ^ (q - 1) * (-cosPQ p q x) ^ (2 - p)) x := by
  have hy : piPQ p q - x ∈ Ioo 0 (piPQ p q / 2) := ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩
  have h1 := hasDerivAt_cosPQ_of_mem_Ioo_half hp hq hy
  have hcomp := (h1.comp x ((hasDerivAt_const x (piPQ p q)).sub (hasDerivAt_id x))).neg
  have heq : (-cosPQ p q ∘ HSub.hSub (piPQ p q)) = cosPQ p q := by
    ext t
    simp [cosPQ_piPQ_sub hp hq]
  rw [heq] at hcomp
  refine hcomp.congr_deriv ?_
  rw [sinPQ_piPQ_sub hp hq, cosPQ_piPQ_sub hp hq]
  ring

/-- Differentiability of $\cos_{p,q}$ at $0$ for $q \ge 2$: for $p > 1$ and $q \ge 2$,
$\cos_{p,q}$ is differentiable at $0$ with derivative $0$. -/
theorem hasDerivAt_cosPQ_zero_of_two_le {p q : ℝ} (hp : 1 < p) (hq : 2 ≤ q) :
    HasDerivAt (cosPQ p q) 0 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hT : 0 < piPQ p q := piPQ_pos hp hq1
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hq1_pos : 0 < q - 1 := by linarith
  have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (q - 1)) 0 :=
    continuousAt_id.abs.rpow_const (Or.inr hq1_pos.le)
  have h0 : |(0 : ℝ)| ^ (q - 1) = 0 := by
    rw [abs_zero, Real.zero_rpow hq1_pos.ne']
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨min (piPQ p q / 2) η, lt_min (half_pos hT) hη_pos, fun t ht hdist ↦ ?_⟩
  rw [mem_compl_singleton_iff] at ht
  rw [Real.dist_eq, sub_zero] at hdist ⊢
  have hdist_half : |t| < piPQ p q / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_η : |t| < η := lt_of_lt_of_le hdist (min_le_right _ _)
  have habs_pos : 0 < |t| := abs_pos.mpr ht
  have hsin_abs : |sinPQ p q t| ≤ |t| := by
    rcases le_or_gt 0 t with hnonneg | hneg
    · have h0s : 0 ≤ sinPQ p q t := by
        rw [← sinPQ_zero hp hq1]
        exact (strictMonoOn_sinPQ hp hq1).monotoneOn
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [abs_of_nonneg hnonneg]⟩ hnonneg
      rw [abs_of_nonneg h0s, abs_of_nonneg hnonneg]
      exact sinPQ_le_id_of_nonneg hp hq1 hnonneg
    · have h0s : sinPQ p q t ≤ 0 := by
        have h := sinPQ_neg_of_mem_Ioo hp hq1 ⟨by linarith [abs_of_neg hneg], hneg⟩
        exact h.le
      rw [abs_of_nonpos h0s, abs_of_neg hneg, ← sinPQ_neg hp hq1]
      exact sinPQ_le_id_of_nonneg hp hq1 (neg_nonneg.mpr hneg.le)
  have hsin_pow : |sinPQ p q t| ^ q ≤ |t| ^ q :=
    rpow_le_rpow (abs_nonneg _) hsin_abs hq0.le
  have hcos_pos : 0 < cosPQ p q t :=
    cosPQ_pos_of_mem_Ioo hp hq1 (abs_lt.mp hdist_half)
  have h1sub_pos : 0 < 1 - |sinPQ p q t| ^ q := by
    have hpyth := abs_cosPQ_rpow_add_abs_sinPQ_rpow hp hq1 t
    have hcp : 0 < |cosPQ p q t| ^ p := rpow_pos_of_pos (abs_pos.mpr hcos_pos.ne') p
    linarith
  have h1sub_le : 1 - |sinPQ p q t| ^ q ≤ 1 := by
    linarith [rpow_nonneg (abs_nonneg (sinPQ p q t)) q]
  have habs_cos : |cosPQ p q t| = (1 - |sinPQ p q t| ^ q) ^ (1 / p) := by
    rw [cosPQ_eq_sign_mul hp hq1 t, abs_mul]
    have habs_if : |(if 0 ≤ cos (π * t / piPQ p q) then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> norm_num
    rw [habs_if, one_mul, abs_of_nonneg (rpow_nonneg h1sub_pos.le _)]
  have hcos_eq : cosPQ p q t = (1 - |sinPQ p q t| ^ q) ^ (1 / p) := by
    rw [← abs_of_pos hcos_pos, habs_cos]
  have hcos_le1 : cosPQ p q t ≤ 1 := le_trans (le_abs_self _) (abs_cosPQ_le_one hp hq1 t)
  have hbern : 1 - |sinPQ p q t| ^ q ≤ cosPQ p q t := by
    rw [hcos_eq]
    have h1p : 1 / p ≤ 1 := (div_le_one hp0).mpr hp.le
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge h1sub_pos h1sub_le h1p
  have hslope_bound : |slope (cosPQ p q) 0 t| ≤ |t| ^ (q - 1) := by
    rw [slope_def_field, sub_zero, cosPQ_zero hp hq1, abs_div,
      abs_of_nonpos (by linarith), neg_sub]
    calc (1 - cosPQ p q t) / |t| ≤ |sinPQ p q t| ^ q / |t| :=
          div_le_div_of_nonneg_right (by linarith) habs_pos.le
      _ ≤ |t| ^ q / |t| := div_le_div_of_nonneg_right hsin_pow habs_pos.le
      _ = |t| ^ (q - 1 + 1) / |t| := by ring_nf
      _ = |t| ^ (q - 1) * |t| / |t| := by rw [rpow_add_one habs_pos.ne']
      _ = |t| ^ (q - 1) := mul_div_cancel_right₀ _ habs_pos.ne'
  have hη' := hη (by simpa [Real.dist_eq] using hdist_η)
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (rpow_nonneg habs_pos.le _)] at hη'
  exact lt_of_le_of_lt hslope_bound hη'

/-- For $p > 1$ and $q \ge 2$, $\sin_{p,q}$ is twice continuously differentiable ($C^2$) on
$[0, \pi_{p,q}) \setminus \{\pi_{p,q} / 2\}$. -/
theorem contDiffOn_two_sinPQ_of_two_le {p q : ℝ} (hp : 1 < p) (hq : 2 ≤ q) :
    ContDiffOn ℝ 2 (sinPQ p q) (Ico 0 (piPQ p q) \ {piPQ p q / 2}) := by
  have hq1 : 1 < q := by linarith
  have hT : 0 < piPQ p q := piPQ_pos hp hq1
  have hq1_pos : 0 < q - 1 := by linarith
  let S : Set ℝ := Ico 0 (piPQ p q) \ {piPQ p q / 2}
  have hS_eq : S = Ico 0 (piPQ p q / 2) ∪ Ioo (piPQ p q / 2) (piPQ p q) := by
    ext x
    simp only [S, Set.mem_sdiff, mem_Ico, mem_union, mem_Ioo]
    constructor
    · rintro ⟨⟨h0, hpi⟩, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h0, hlt⟩
      · exact Or.inr ⟨hgt, hpi⟩
    · rintro (⟨h0, hlt⟩ | ⟨hgt, hpi⟩)
      · exact ⟨⟨h0, lt_trans hlt (half_lt_self hT)⟩, hlt.ne⟩
      · exact ⟨⟨(lt_trans (half_pos hT) hgt).le, hpi⟩, hgt.ne'⟩
  have hS_uniq : UniqueDiffOn ℝ S := by
    rw [hS_eq]
    rintro x (hx | hx)
    · exact ((uniqueDiffOn_Ico (a := 0) (b := piPQ p q / 2)) x hx).mono subset_union_left
    · exact (isOpen_Ioo.uniqueDiffOn x hx).mono subset_union_right
  let g : ℝ → ℝ := fun x ↦
    if x = 0 then 0
    else if x < piPQ p q / 2 then -(q / p) * sinPQ p q x ^ (q - 1) * cosPQ p q x ^ (2 - p)
    else -(q / p) * sinPQ p q x ^ (q - 1) * (-cosPQ p q x) ^ (2 - p)
  have hcos_deriv : ∀ x ∈ S, HasDerivWithinAt (cosPQ p q) (g x) S x := by
    intro x hx
    rw [hS_eq] at hx
    rcases hx with ⟨h0, hlt⟩ | ⟨hgt, hpi⟩
    · rcases eq_or_lt_of_le h0 with rfl | hpos
      · dsimp only [g]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact (hasDerivAt_cosPQ_zero_of_two_le hp hq).hasDerivWithinAt
      · dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne',
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact (hasDerivAt_cosPQ_of_mem_Ioo_half hp hq1 ⟨hpos, hlt⟩).hasDerivWithinAt
    · have hne : x ≠ 0 := (lt_trans (half_pos hT) hgt).ne'
      have hnlt : ¬ x < piPQ p q / 2 := not_lt.mpr hgt.le
      dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]
      exact (hasDerivAt_cosPQ_of_mem_Ioo_upper hp hq1 ⟨hgt, hpi⟩).hasDerivWithinAt
  have hg_cont : ContinuousOn g S := by
    intro x hx
    rw [hS_eq] at hx
    rcases hx with ⟨h0, hlt⟩ | ⟨hgt, hpi⟩
    · rcases eq_or_lt_of_le h0 with rfl | hpos
      · rw [ContinuousWithinAt]
        dsimp only [g]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hlim_sin : Tendsto (fun t ↦ sinPQ p q t ^ (q - 1)) (𝓝[S] 0) (𝓝 0) := by
          have h1 : ContinuousAt (fun t ↦ sinPQ p q t ^ (q - 1)) 0 :=
            ((continuous_sinPQ hp hq1).continuousAt).rpow_const (Or.inr hq1_pos.le)
          have h0_val : sinPQ p q 0 ^ (q - 1) = 0 := by
            rw [sinPQ_zero hp hq1, Real.zero_rpow hq1_pos.ne']
          rw [ContinuousAt, h0_val] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        have hlim_cos : Tendsto (fun t ↦ cosPQ p q t ^ (2 - p)) (𝓝[S] 0) (𝓝 1) := by
          have h1 : ContinuousAt (fun t ↦ cosPQ p q t ^ (2 - p)) 0 :=
            ((continuous_cosPQ hp hq1).continuousAt).rpow_const
              (Or.inl (by rw [cosPQ_zero hp hq1]; exact one_ne_zero))
          have h0_val : cosPQ p q 0 ^ (2 - p) = 1 := by
            rw [cosPQ_zero hp hq1, one_rpow]
          rw [ContinuousAt, h0_val] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        have hprod : Tendsto
            (fun t ↦ -(q / p) * sinPQ p q t ^ (q - 1) * cosPQ p q t ^ (2 - p))
            (𝓝[S] 0) (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := -(q / p))).mul hlim_sin).mul hlim_cos
        refine hprod.congr' ?_
        have hmem_nhds : Iio (piPQ p q / 2) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (half_pos hT)
        filter_upwards [nhdsWithin_le_nhds hmem_nhds] with t ht_lt
        by_cases ht0 : t = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h, ht0, sinPQ_zero hp hq1,
            Real.zero_rpow hq1_pos.ne', mul_zero, zero_mul]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0,
            ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp ht_lt) h]
      · have hopen : Ioo 0 (piPQ p q / 2) ∈ 𝓝 x := Ioo_mem_nhds hpos hlt
        have hcont_loc : ContinuousAt
            (fun t ↦ -(q / p) * sinPQ p q t ^ (q - 1) * cosPQ p q t ^ (2 - p)) x := by
          have hsin_pos : 0 < sinPQ p q x :=
            sinPQ_pos_of_mem_Ioo hp hq1 ⟨hpos, lt_trans hlt (half_lt_self hT)⟩
          have hcos_pos : 0 < cosPQ p q x :=
            cosPQ_pos_of_mem_Ioo hp hq1 ⟨by linarith, hlt⟩
          refine ((continuousAt_const.mul ((continuous_sinPQ hp hq1).continuousAt.rpow_const
            (Or.inl hsin_pos.ne'))).mul ((continuous_cosPQ hp hq1).continuousAt.rpow_const
            (Or.inl hcos_pos.ne')))
        refine (hcont_loc.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds hopen] with t ht
          dsimp only [g]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht.1.ne',
            ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
        · dsimp only [g]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne',
            ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    · have hopen : Ioo (piPQ p q / 2) (piPQ p q) ∈ 𝓝 x := Ioo_mem_nhds hgt hpi
      have hcont_loc : ContinuousAt
          (fun t ↦ -(q / p) * sinPQ p q t ^ (q - 1) * (-cosPQ p q t) ^ (2 - p)) x := by
        have hsin_pos : 0 < sinPQ p q x :=
          sinPQ_pos_of_mem_Ioo hp hq1 ⟨lt_trans (half_pos hT) hgt, hpi⟩
        have hneg_cos_pos : 0 < -cosPQ p q x := by
          have hy : piPQ p q - x ∈ Ioo (-(piPQ p q / 2)) (piPQ p q / 2) :=
            ⟨by linarith [hpi, hT], by linarith⟩
          have hc := cosPQ_pos_of_mem_Ioo hp hq1 hy
          rw [cosPQ_piPQ_sub hp hq1] at hc
          linarith
        refine ((continuousAt_const.mul ((continuous_sinPQ hp hq1).continuousAt.rpow_const
          (Or.inl hsin_pos.ne'))).mul ((continuous_cosPQ hp hq1).continuousAt.neg.rpow_const
          (Or.inl hneg_cos_pos.ne')))
      refine (hcont_loc.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds hopen] with t ht
        have ht0 : t ≠ 0 := (lt_trans (half_pos hT) ht.1).ne'
        have htnlt : ¬ t < piPQ p q / 2 := not_lt.mpr ht.1.le
        dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0,
          ite_eq_right_iff.mpr fun h ↦ absurd h htnlt]
      · have hx0 : x ≠ 0 := (lt_trans (half_pos hT) hgt).ne'
        have hxnlt : ¬ x < piPQ p q / 2 := not_lt.mpr hgt.le
        dsimp only [g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hxnlt]
  have hcos_c1 : ContDiffOn ℝ 1 (cosPQ p q) S := by
    rw [contDiffOn_one_iff_derivWithin hS_uniq]
    refine ⟨fun x hx ↦ (hcos_deriv x hx).differentiableWithinAt, ?_⟩
    refine hg_cont.congr fun x hx ↦ ?_
    exact (hcos_deriv x hx).derivWithin (hS_uniq x hx)
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
  rw [h2, contDiffOn_succ_iff_derivWithin hS_uniq]
  refine ⟨fun x hx ↦ (hasDerivAt_sinPQ hp hq1 x).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  refine hcos_c1.congr fun x hx ↦ ?_
  have hd : HasDerivWithinAt (sinPQ p q) (cosPQ p q x) S x :=
    (hasDerivAt_sinPQ hp hq1 x).hasDerivWithinAt
  exact hd.derivWithin (hS_uniq x hx)

end Real

end
