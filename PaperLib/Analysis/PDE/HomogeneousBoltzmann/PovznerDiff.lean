/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HomogeneousBoltzmann.PovznerWeight

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatially Homogeneous 3D Boltzmann Equation: Azimuthal Second-Difference Estimates

Azimuthal symmetric second-difference bounds for the truncated convex Povzner energy weights
`PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerTruncWeight` ($p > 2$), providing both:
1. the truncation-uniform inductive moment-bootstrap gain estimate ($L^1_q \to L^1_p$ for
   $q \ge 2$, $p \le q + 1$, and $q \ge 3$ when $p > 3$); and
2. the $A$-independent sublinear gain estimate with exponent $\frac{p}{2} - \eta_p < \frac{p}{2}$
   together with Young-type polynomial moment absorption.

## Main declarations

* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerSymmSecondDiff`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerSymmSecondDiff_nonneg`: symmetric second
  difference $\frac{1}{2}(\psi(y + d) + \psi(y - d)) - \psi(y)$ and its nonnegativity on
  `povznerTruncWeight`.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerBootstrapConst`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerSymmSecondDiff_bootstrap_le`:
  truncation-uniform gain estimate for finite-time moment bootstrapping.
* `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerSublinearExp`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerSublinearConst`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.povznerSymmSecondDiff_sublinear_le`,
  `PaperLib.Analysis.PDE.HomogeneousBoltzmann.velPolyWeight_sub_le_mul_add`: sublinear gain
  estimate and high-moment absorption inequality.

## References

* C. Cercignani, *The Boltzmann Equation and Its Applications*, Springer, 1988,
  `doi:10.1007/978-1-4612-1039-9`.
* C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  Springer, 1994, `doi:10.1007/978-1-4419-8524-8`.
* L. Desvillettes, *Some applications of the method of moments for the homogeneous Boltzmann and
  Kac equations*, Arch. Ration. Mech. Anal. (1993), `doi:10.1007/bf00375586`.
* T. Elmroth, *Global boundedness of moments of solutions of the Boltzmann equation for forces
  of infinite range*, Arch. Ration. Mech. Anal. (1983), `doi:10.1007/bf00251722`.
* X. Lu and C. Mouhot, *On measure solutions of the Boltzmann equation, part I: Moment
  production and stability estimates*, J. Differential Equations 252 (2012), no. 4, 3305–3363,
  `doi:10.1016/j.jde.2011.10.021`.
* A. Ya. Povzner, *On the Boltzmann equation in the kinetic theory of gases*, Mat. Sb. (1962).
* C. Villani, *On a new class of weak solutions to the spatially homogeneous Boltzmann and Landau
  equations*, Arch. Ration. Mech. Anal. 143 (1998), 273–307, `doi:10.1007/s002050050106`.
* C. Villani, *A Review of Mathematical Topics in Collisional Kinetic Theory*, Handbook of
  Mathematical Fluid Dynamics, Vol. I, Elsevier, 2002, `doi:10.1016/s1874-5792(02)80004-0`.
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace PaperLib.Analysis.PDE.HomogeneousBoltzmann

/-! ### 1. Symmetric second difference of `povznerTruncWeight` -/

private def povznerTruncSlopeDiff (p A s : ℝ) : ℝ :=
  (p / 2) * (min (1 + A) (1 + max 0 s)) ^ (p / 2 - 1)

private lemma min_one_add_pos_diff {A s : ℝ} (hA : 0 ≤ A) :
    0 < min (1 + A) (1 + max 0 s) :=
  lt_min (by linarith) (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (le_max_left 0 s)))

private lemma one_le_min_one_add_diff {A s : ℝ} (hA : 0 ≤ A) :
    1 ≤ min (1 + A) (1 + max 0 s) :=
  le_min (by linarith) (le_add_of_nonneg_right (le_max_left 0 s))

private lemma continuous_povznerTruncSlopeDiff {p A : ℝ} (hA : 0 ≤ A) :
    Continuous (povznerTruncSlopeDiff p A) := by
  unfold povznerTruncSlopeDiff
  exact continuous_const.mul (Continuous.rpow_const
    (continuous_const.min (continuous_const.add (continuous_const.max continuous_id)))
    fun s ↦ Or.inl (min_one_add_pos_diff hA).ne')

private lemma monotone_povznerTruncSlopeDiff {p A : ℝ} (hp : 2 < p) (hA : 0 ≤ A) :
    Monotone (povznerTruncSlopeDiff p A) := by
  intro s₁ s₂ hs
  unfold povznerTruncSlopeDiff
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.rpow_le_rpow (min_one_add_pos_diff hA).le ?_ (by linarith)
  exact min_le_min_left (1 + A) (by linarith [max_le_max_left (0 : ℝ) hs])

private lemma povznerTruncSlopeDiff_of_ge {p A s : ℝ} (hA : 0 ≤ A) (hs : A ≤ s) :
    povznerTruncSlopeDiff p A s = (p / 2) * (1 + A) ^ (p / 2 - 1) := by
  unfold povznerTruncSlopeDiff
  rw [max_eq_right (hA.trans hs), min_eq_left (by linarith)]

private lemma povznerTruncWeight_eq_slopeDiff (p A s : ℝ) :
    povznerTruncWeight p A s = 1 + ∫ u in (0 : ℝ)..s, povznerTruncSlopeDiff p A u := by
  rw [povznerTruncWeight_def]
  rfl

private lemma rpow_half_mul_self {z : ℝ} (hz : 0 < z) :
    z ^ ((1 : ℝ) / 2) * z = z ^ ((3 : ℝ) / 2) := by
  rw [← Real.rpow_add_one hz.ne' ((1 : ℝ) / 2)]
  norm_num

/-- Symmetric second difference $\mathcal{E}_\psi(y, d) = \frac{1}{2}(\psi(y + d) + \psi(y - d)) -
\psi(y)$. -/
def povznerSymmSecondDiff (ψ : ℝ → ℝ) (y d : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (ψ (y + d) + ψ (y - d)) - ψ y

/-- Definitional unfolding of `povznerSymmSecondDiff`. -/
theorem povznerSymmSecondDiff_def (ψ : ℝ → ℝ) (y d : ℝ) :
    povznerSymmSecondDiff ψ y d = (2 : ℝ)⁻¹ * (ψ (y + d) + ψ (y - d)) - ψ y := by
  rw [povznerSymmSecondDiff]

/-- Vanishing of `povznerSymmSecondDiff ψ y 0`. -/
@[simp]
theorem povznerSymmSecondDiff_zero_right (ψ : ℝ → ℝ) (y : ℝ) :
    povznerSymmSecondDiff ψ y 0 = 0 := by
  rw [povznerSymmSecondDiff_def, add_zero, sub_zero]
  ring

/-- Vanishing of `povznerSymmSecondDiff 0 y d`. -/
@[simp]
theorem povznerSymmSecondDiff_zero_left (y d : ℝ) :
    povznerSymmSecondDiff 0 y d = 0 := by
  simp [povznerSymmSecondDiff_def]

private lemma povznerSymmSecondDiff_neg (ψ : ℝ → ℝ) (y d : ℝ) :
    povznerSymmSecondDiff ψ y (-d) = povznerSymmSecondDiff ψ y d := by
  rw [povznerSymmSecondDiff, povznerSymmSecondDiff]
  have h1 : y + -d = y - d := by ring
  have h2 : y - -d = y + d := by ring
  rw [h1, h2, add_comm (ψ (y - d))]

private lemma povznerSymmSecondDiff_abs (ψ : ℝ → ℝ) (y d : ℝ) :
    povznerSymmSecondDiff ψ y d = povznerSymmSecondDiff ψ y |d| := by
  rcases le_or_gt 0 d with hd | hd
  · rw [abs_of_nonneg hd]
  · rw [abs_of_neg hd, povznerSymmSecondDiff_neg]

private lemma povznerSymmSecondDiff_trunc_eq_integral {p A : ℝ} (hA : 0 ≤ A) (y : ℝ)
    {d : ℝ} (_hd : 0 ≤ d) :
    povznerSymmSecondDiff (povznerTruncWeight p A) y d =
      (2 : ℝ)⁻¹ * ∫ t in (0 : ℝ)..d,
        (povznerTruncSlopeDiff p A (y + t) - povznerTruncSlopeDiff p A (y - t)) := by
  have hcont := continuous_povznerTruncSlopeDiff (p := p) hA
  have h_plus : povznerTruncWeight p A (y + d) - povznerTruncWeight p A y =
      ∫ t in (0 : ℝ)..d, povznerTruncSlopeDiff p A (y + t) := by
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 y)
      (hcont.intervalIntegrable (μ := volume) y (y + d))
    have h_shift : (∫ u in y..(y + d), povznerTruncSlopeDiff p A u) =
        ∫ t in (0 : ℝ)..d, povznerTruncSlopeDiff p A (y + t) := by
      have hs := (intervalIntegral.integral_comp_add_right
        (fun u ↦ povznerTruncSlopeDiff p A u) y (a := 0) (b := d)).symm
      rw [zero_add, add_comm d y] at hs
      exact hs.trans (intervalIntegral.integral_congr fun t _ ↦ by rw [add_comm])
    rw [povznerTruncWeight_eq_slopeDiff, povznerTruncWeight_eq_slopeDiff, ← h_adj]
    linarith
  have h_minus : povznerTruncWeight p A y - povznerTruncWeight p A (y - d) =
      ∫ t in (0 : ℝ)..d, povznerTruncSlopeDiff p A (y - t) := by
    have h_adj := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (y - d))
      (hcont.intervalIntegrable (μ := volume) (y - d) y)
    have h_shift : (∫ u in (y - d)..y, povznerTruncSlopeDiff p A u) =
        ∫ t in (0 : ℝ)..d, povznerTruncSlopeDiff p A (y - t) := by
      have hs := (intervalIntegral.integral_comp_sub_left
        (fun u ↦ povznerTruncSlopeDiff p A u) y (a := 0) (b := d)).symm
      simpa only [sub_zero] using hs
    rw [povznerTruncWeight_eq_slopeDiff, povznerTruncWeight_eq_slopeDiff, ← h_adj]
    linarith
  have hi1 : IntervalIntegrable (fun t ↦ povznerTruncSlopeDiff p A (y + t)) volume 0 d :=
    (hcont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 d
  have hi2 : IntervalIntegrable (fun t ↦ povznerTruncSlopeDiff p A (y - t)) volume 0 d :=
    (hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 d
  rw [intervalIntegral.integral_sub hi1 hi2, ← h_plus, ← h_minus, povznerSymmSecondDiff]
  ring

private lemma povznerSymmSecondDiff_trunc_le_of_slope_bound {p A y δ B : ℝ}
    (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hB : ∀ t ∈ Icc (0 : ℝ) δ,
      povznerTruncSlopeDiff p A (y + t) - povznerTruncSlopeDiff p A (y - t) ≤ B) :
    povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤ (2 : ℝ)⁻¹ * B * δ := by
  rw [povznerSymmSecondDiff_trunc_eq_integral hA y hδ]
  have hc := continuous_povznerTruncSlopeDiff (p := p) hA
  have hint_sub : IntervalIntegrable
      (fun t ↦ povznerTruncSlopeDiff p A (y + t) - povznerTruncSlopeDiff p A (y - t))
      volume 0 δ :=
    ((hc.comp (continuous_const.add continuous_id)).sub
      (hc.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 δ
  calc
    (2 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..δ,
        (povznerTruncSlopeDiff p A (y + t) - povznerTruncSlopeDiff p A (y - t)))
        ≤ (2 : ℝ)⁻¹ * ∫ _ in (0 : ℝ)..δ, B :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on hδ hint_sub
              (intervalIntegrable_const (μ := volume)) hB) (by positivity)
    _ = (2 : ℝ)⁻¹ * B * δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma min_one_add_sub_le_two_mul {A y δ t : ℝ} (hy_sub_nn : 0 ≤ y - δ)
    (ht : t ∈ Icc (0 : ℝ) δ) :
    min (1 + A) (1 + max 0 (y + t)) - min (1 + A) (1 + max 0 (y - t)) ≤ 2 * δ := by
  have hy_mt : 0 ≤ y - t := by linarith only [hy_sub_nn, ht.2]
  have hy_pt : 0 ≤ y + t := by linarith only [hy_sub_nn, ht.1, ht.2]
  rw [max_eq_right hy_mt, max_eq_right hy_pt]
  rcases le_total (1 + A) (1 + (y - t)) with hA_le | h_le_A
  · rw [min_eq_left hA_le]
    linarith [min_le_left (1 + A) (1 + (y + t)), ht.1, ht.2]
  · rw [min_eq_right h_le_A]
    linarith [min_le_right (1 + A) (1 + (y + t)), ht.2]

/-- Nonnegativity of $\mathcal{E}_{\psi_{p, A}}(y, d)$ for $p > 2$ and $A \ge 0$. -/
theorem povznerSymmSecondDiff_nonneg {p A : ℝ} (hp : 2 < p) (hA : 0 ≤ A) (y d : ℝ) :
    0 ≤ povznerSymmSecondDiff (povznerTruncWeight p A) y d := by
  rw [povznerSymmSecondDiff_abs, povznerSymmSecondDiff_trunc_eq_integral hA y (abs_nonneg d)]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (abs_nonneg d) fun t ht ↦ ?_)
  exact sub_nonneg.mpr (monotone_povznerTruncSlopeDiff hp hA (by linarith [ht.1]))

private lemma povznerSymmSecondDiff_eq_zero_of_gt {p A y d : ℝ} (hA : 0 ≤ A)
    (hd : 0 ≤ d) (hy : A ≤ y - d) :
    povznerSymmSecondDiff (povznerTruncWeight p A) y d = 0 := by
  rw [povznerSymmSecondDiff_trunc_eq_integral hA y hd]
  have hz : (∫ t in (0 : ℝ)..d,
      (povznerTruncSlopeDiff p A (y + t) - povznerTruncSlopeDiff p A (y - t))) = 0 := by
    rw [intervalIntegral.integral_of_le hd]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [povznerTruncSlopeDiff_of_ge hA (by linarith [ht.1, ht.2]),
      povznerTruncSlopeDiff_of_ge hA (by linarith [ht.2]), sub_self]
  rw [hz, mul_zero]

private lemma rpow_sub_rpow_le_of_le_one {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ α - a ^ α ≤ (b - a) ^ α := by
  have h := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hα0.le hα1
  rw [add_sub_cancel] at h
  linarith

private lemma rpow_sub_rpow_le_mvt_pos {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 < a) (hab : a ≤ b) :
    b ^ r - a ^ r ≤ r * b ^ (r - 1) * (b - a) := by
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun x ↦ x ^ r) (r * u ^ (r - 1)) u := fun u hu ↦ by
    rw [uIcc_of_le hab] at hu
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    simpa using HasDerivAt.rpow_const hid (Or.inl (lt_of_lt_of_le ha hu.1).ne')
  have hint : IntervalIntegrable (fun u ↦ r * u ^ (r - 1)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun u hu ↦ Or.inl (lt_of_lt_of_le ha hu.1).ne')
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  calc
    (∫ u in a..b, r * u ^ (r - 1))
        ≤ ∫ _ in a..b, r * b ^ (r - 1) := by
          refine intervalIntegral.integral_mono_on hab hint (intervalIntegrable_const (μ := volume))
            fun u hu ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (ha.le.trans hu.1) hu.2 (by linarith)) (by linarith)
    _ = r * b ^ (r - 1) * (b - a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma rpow_sub_rpow_le_of_between_one_two {r a b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    b ^ r - a ^ r ≤ r * (b - a) := by
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun x ↦ x ^ r) (r * u ^ (r - 1)) u := fun u hu ↦ by
    rw [uIcc_of_le hab] at hu
    have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
    simpa using HasDerivAt.rpow_const hid
      (Or.inl (lt_of_lt_of_le zero_lt_one (ha.trans hu.1)).ne')
  have hint : IntervalIntegrable (fun u ↦ r * u ^ (r - 1)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun u hu ↦ Or.inl (lt_of_lt_of_le zero_lt_one (ha.trans hu.1)).ne')
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  calc
    (∫ u in a..b, r * u ^ (r - 1))
        ≤ ∫ _ in a..b, r := by
          refine intervalIntegral.integral_mono_on hab hint (intervalIntegrable_const (μ := volume))
            fun u hu ↦ ?_
          exact mul_le_of_le_one_right hr0.le
            (Real.rpow_le_one_of_one_le_of_nonpos (ha.trans hu.1) (by linarith))
    _ = r * (b - a) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-! ### 2. Inductive moment-bootstrap gain estimate -/

/-- Explicit constant governing the inductive $L^1_q \to L^1_p$ ($p \le q + 1$) moment bootstrap. -/
def povznerBootstrapConst (p : ℝ) : ℝ :=
  max (8 * p * Real.pi) (4 * p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi)

/-- Definitional unfolding of `povznerBootstrapConst`. -/
lemma povznerBootstrapConst_def (p : ℝ) :
    povznerBootstrapConst p =
      max (8 * p * Real.pi) (4 * p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi) := by
  rw [povznerBootstrapConst]

lemma povznerBootstrapConst_pos {p : ℝ} (hp : 2 < p) : 0 < povznerBootstrapConst p := by
  rw [povznerBootstrapConst]
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

private lemma mul_symmSecondDiff_le_of_le_three {q p A x xStar y θ δ r : ℝ}
    (hq2 : 2 ≤ q) (hp2 : 2 < p) (hp3 : p ≤ 3) (hA : 1 ≤ A) (hx0 : 0 ≤ x) (hxStar0 : 0 ≤ xStar)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hδ0 : 0 ≤ δ) (hy_sub_nn : 0 ≤ y - δ)
    (hd_A : δ ≤ 2 * ((1 + A) ^ ((1 : ℝ) / 2) + (1 + xStar) ^ ((1 : ℝ) / 2)) *
      (1 + xStar) ^ ((1 : ℝ) / 2))
    (hd_th : δ ≤ θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2))
    {γ : ℝ} (hr_gamma : r ^ γ ≤ 2 * (1 + x) ^ ((1 : ℝ) / 2)) :
    r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤
      povznerBootstrapConst p * θ * povznerTruncWeight p A x * (1 + xStar) ^ (q / 2) := by
  have hA0 : 0 ≤ A := by linarith
  have hC_pos : 0 < povznerBootstrapConst p := povznerBootstrapConst_pos hp2
  set k : ℝ := p / 2
  set m : ℝ := q / 2
  set α : ℝ := k - 1
  have hm1 : 1 ≤ m := by dsimp [m]; linarith
  have hα0 : 0 < α := by dsimp [α, k]; linarith
  have hα_half : α ≤ 1 / 2 := by dsimp [α, k]; linarith
  have h1_le_pi : 1 ≤ Real.pi := le_trans one_le_two Real.two_le_pi
  have hE_le : povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤ p * δ ^ (1 + α) := by
    have h_slope_diff : ∀ t ∈ Icc (0 : ℝ) δ,
        povznerTruncSlopeDiff p A (y + t) - povznerTruncSlopeDiff p A (y - t) ≤ 2 * k * δ ^ α := by
      intro t ht
      unfold povznerTruncSlopeDiff
      set a := min (1 + A) (1 + max 0 (y - t))
      set b := min (1 + A) (1 + max 0 (y + t))
      have ha0 : 0 ≤ a := (min_one_add_pos_diff hA0).le
      have hmax_le : max (0 : ℝ) (y - t) ≤ max (0 : ℝ) (y + t) :=
        max_le_max_left (0 : ℝ) (by linarith [ht.1])
      have hab : a ≤ b := min_le_min_left (1 + A) (by linarith)
      have hba : b - a ≤ 2 * δ := min_one_add_sub_le_two_mul hy_sub_nn ht
      have hrpow : b ^ α - a ^ α ≤ (2 * δ) ^ α :=
        (rpow_sub_rpow_le_of_le_one hα0 (hα_half.trans (by norm_num)) ha0 hab).trans
          (Real.rpow_le_rpow (sub_nonneg.mpr hab) hba hα0.le)
      have h2α : (2 : ℝ) ^ α ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (hα_half.trans (by norm_num))).trans_eq
          (Real.rpow_one 2)
      rw [Real.mul_rpow zero_le_two hδ0] at hrpow
      change k * b ^ α - k * a ^ α ≤ _
      have h_mul : k * (b ^ α - a ^ α) ≤ k * (2 * δ ^ α) :=
        mul_le_mul_of_nonneg_left
          (hrpow.trans (mul_le_mul_of_nonneg_right h2α (Real.rpow_nonneg hδ0 α))) (by positivity)
      linarith
    calc
      povznerSymmSecondDiff (povznerTruncWeight p A) y δ
          ≤ (2 : ℝ)⁻¹ * (2 * k * δ ^ α) * δ :=
            povznerSymmSecondDiff_trunc_le_of_slope_bound hA0 hδ0 h_slope_diff
      _ = (p / 2) * (δ * δ ^ α) := by dsimp [k]; ring
      _ = (p / 2) * δ ^ (1 + α) := by rw [← Real.rpow_one_add' hδ0 (by linarith)]
      _ ≤ p * δ ^ (1 + α) := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hδ0 _)
  have h_step1 : r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤
      2 * p * (1 + x) ^ ((1 : ℝ) / 2) * δ ^ (1 + α) := by
    have hnn := povznerSymmSecondDiff_nonneg hp2 hA0 y δ
    calc
      r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ
          ≤ (2 * (1 + x) ^ ((1 : ℝ) / 2)) * (p * δ ^ (1 + α)) :=
            mul_le_mul hr_gamma hE_le hnn (by positivity)
      _ = 2 * p * (1 + x) ^ ((1 : ℝ) / 2) * δ ^ (1 + α) := by ring
  have hw_pos : 0 < povznerTruncWeight p A x :=
    lt_of_lt_of_le (by linarith) (one_add_le_povznerTruncWeight hp2 hA0 hx0)
  rcases le_or_gt x A with hxA | hxA
  · have hd_pow : δ ^ (1 + α) ≤ Real.pi * θ * (1 + x) ^ ((1 + α) / 2) *
        (1 + xStar) ^ ((1 + α) / 2) := by
      calc
        δ ^ (1 + α)
            ≤ (θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2)) ^ (1 + α) :=
              Real.rpow_le_rpow hδ0 hd_th (by positivity)
        _ = θ ^ α * θ * (1 + x) ^ ((1 + α) / 2) * (1 + xStar) ^ ((1 + α) / 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow hθ0.le (by positivity), Real.rpow_add hθ0, Real.rpow_one,
                mul_comm θ (θ ^ α), ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
              ring_nf
        _ ≤ Real.pi * θ * (1 + x) ^ ((1 + α) / 2) * (1 + xStar) ^ ((1 + α) / 2) := by
              have hpi_pow : θ ^ α ≤ Real.pi :=
                (Real.rpow_le_rpow hθ0.le hθpi.le hα0.le).trans
                  ((Real.rpow_le_rpow_of_exponent_le h1_le_pi
                    (hα_half.trans (by norm_num))).trans_eq (Real.rpow_one _))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_pow hθ0.le)
                  (by positivity)) (by positivity)
    have hx_pow : (1 + x) ^ ((1 : ℝ) / 2) * (1 + x) ^ ((1 + α) / 2) ≤ povznerTruncWeight p A x := by
      rw [← Real.rpow_add (by linarith), povznerTruncWeight_eq_rpow hA0 hx0 hxA]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [α, k]; linarith)
    have hxS_pow : (1 + xStar) ^ ((1 + α) / 2) ≤ (1 + xStar) ^ m :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hC_ge : 2 * p * Real.pi ≤ povznerBootstrapConst p := by
      rw [povznerBootstrapConst]
      exact (by nlinarith [Real.pi_pos] : 2 * p * Real.pi ≤ 8 * p * Real.pi).trans (le_max_left _ _)
    calc
      r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ
          ≤ 2 * p * (1 + x) ^ ((1 : ℝ) / 2) *
              (Real.pi * θ * (1 + x) ^ ((1 + α) / 2) * (1 + xStar) ^ ((1 + α) / 2)) :=
            h_step1.trans (mul_le_mul_of_nonneg_left hd_pow (by positivity))
      _ = ((2 * p * Real.pi) * θ) *
            ((1 + x) ^ ((1 : ℝ) / 2) * (1 + x) ^ ((1 + α) / 2)) *
            (1 + xStar) ^ ((1 + α) / 2) := by ring
      _ ≤ (povznerBootstrapConst p * θ) * povznerTruncWeight p A x * (1 + xStar) ^ m :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_right hC_ge hθ0.le) hx_pow
                (by positivity) (mul_nonneg hC_pos.le hθ0.le))
              hxS_pow (by positivity)
              (mul_nonneg (mul_nonneg hC_pos.le hθ0.le) hw_pos.le)
  · have hd_split : δ ^ (1 + α) ≤
        2 * θ * (1 + x) ^ ((1 : ℝ) / 2) *
          ((1 + A) ^ (α / 2) * (1 + xStar) ^ ((1 + α) / 2) +
            (1 + xStar) ^ ((1 : ℝ) / 2 + α)) := by
      have hd_α : δ ^ α ≤ 2 * ((1 + A) ^ (α / 2) + (1 + xStar) ^ (α / 2)) *
          (1 + xStar) ^ (α / 2) := by
        have h2α : (2 : ℝ) ^ α ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two
            (hα_half.trans (by norm_num))).trans_eq (Real.rpow_one 2)
        have hsum_α : ((1 + A) ^ ((1 : ℝ) / 2) + (1 + xStar) ^ ((1 : ℝ) / 2)) ^ α ≤
            (1 + A) ^ (α / 2) + (1 + xStar) ^ (α / 2) := by
          calc
            ((1 + A) ^ ((1 : ℝ) / 2) + (1 + xStar) ^ ((1 : ℝ) / 2)) ^ α
                ≤ ((1 + A) ^ ((1 : ℝ) / 2)) ^ α + ((1 + xStar) ^ ((1 : ℝ) / 2)) ^ α :=
                  Real.rpow_add_le_add_rpow (by positivity) (by positivity) hα0.le
                    (hα_half.trans (by norm_num))
            _ = (1 + A) ^ (α / 2) + (1 + xStar) ^ (α / 2) := by
                  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
                  ring_nf
        calc
          δ ^ α ≤ (2 * ((1 + A) ^ ((1 : ℝ) / 2) + (1 + xStar) ^ ((1 : ℝ) / 2)) *
                (1 + xStar) ^ ((1 : ℝ) / 2)) ^ α := Real.rpow_le_rpow hδ0 hd_A hα0.le
          _ = (2 : ℝ) ^ α * ((1 + A) ^ ((1 : ℝ) / 2) + (1 + xStar) ^ ((1 : ℝ) / 2)) ^ α *
                (1 + xStar) ^ (α / 2) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (by positivity)]
                ring_nf
          _ ≤ 2 * ((1 + A) ^ (α / 2) + (1 + xStar) ^ (α / 2)) * (1 + xStar) ^ (α / 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul h2α hsum_α (by positivity) zero_le_two) (by positivity)
      calc
        δ ^ (1 + α) = δ * δ ^ α := Real.rpow_one_add' hδ0 (by linarith)
        _ ≤ (θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2)) *
              (2 * ((1 + A) ^ (α / 2) + (1 + xStar) ^ (α / 2)) * (1 + xStar) ^ (α / 2)) :=
              mul_le_mul hd_th hd_α (by positivity) (by positivity)
        _ = 2 * θ * (1 + x) ^ ((1 : ℝ) / 2) *
              ((1 + A) ^ (α / 2) *
                  ((1 + xStar) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ (α / 2)) +
                (1 + xStar) ^ ((1 : ℝ) / 2) *
                  ((1 + xStar) ^ (α / 2) * (1 + xStar) ^ (α / 2))) := by ring
        _ = 2 * θ * (1 + x) ^ ((1 : ℝ) / 2) *
              ((1 + A) ^ (α / 2) * (1 + xStar) ^ ((1 + α) / 2) +
                (1 + xStar) ^ ((1 : ℝ) / 2 + α)) := by
              rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
                ← Real.rpow_add (by positivity)]
              ring_nf
    have hx_sq : (1 + x) ^ ((1 : ℝ) / 2) * (1 + x) ^ ((1 : ℝ) / 2) = 1 + x := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h_term1 : (1 + x) * ((1 + A) ^ (α / 2) * (1 + xStar) ^ ((1 + α) / 2)) ≤
        povznerTruncWeight p A x * (1 + xStar) ^ m := by
      have hA_pow : (1 + A) ^ (α / 2) ≤ (1 + A) ^ α :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hxS_pow : (1 + xStar) ^ ((1 + α) / 2) ≤ (1 + xStar) ^ m :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc
        (1 + x) * ((1 + A) ^ (α / 2) * (1 + xStar) ^ ((1 + α) / 2))
            = ((1 + A) ^ (α / 2) * (1 + x)) * (1 + xStar) ^ ((1 + α) / 2) := by ring
        _ ≤ ((1 + A) ^ α * (1 + x)) * (1 + xStar) ^ m :=
              mul_le_mul (mul_le_mul_of_nonneg_right hA_pow (by linarith)) hxS_pow
                (by positivity) (by positivity)
        _ ≤ povznerTruncWeight p A x * (1 + xStar) ^ m :=
              mul_le_mul_of_nonneg_right
                (rpow_mul_one_add_le_povznerTruncWeight hp2 hA0 hxA.le) (by positivity)
    have h_term2 : (1 + x) * (1 + xStar) ^ ((1 : ℝ) / 2 + α) ≤
        povznerTruncWeight p A x * (1 + xStar) ^ m :=
      mul_le_mul (one_add_le_povznerTruncWeight hp2 hA0 hx0)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        (by positivity) hw_pos.le
    have hC_ge : 8 * p ≤ povznerBootstrapConst p := by
      rw [povznerBootstrapConst]
      exact (by nlinarith [h1_le_pi] : 8 * p ≤ 8 * p * Real.pi).trans (le_max_left _ _)
    calc
      r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ
          ≤ 2 * p * (1 + x) ^ ((1 : ℝ) / 2) *
              (2 * θ * (1 + x) ^ ((1 : ℝ) / 2) *
                ((1 + A) ^ (α / 2) * (1 + xStar) ^ ((1 + α) / 2) +
                  (1 + xStar) ^ ((1 : ℝ) / 2 + α))) :=
            h_step1.trans (mul_le_mul_of_nonneg_left hd_split (by positivity))
      _ = 4 * p * θ * ((1 + x) ^ ((1 : ℝ) / 2) * (1 + x) ^ ((1 : ℝ) / 2)) *
            ((1 + A) ^ (α / 2) * (1 + xStar) ^ ((1 + α) / 2) +
              (1 + xStar) ^ ((1 : ℝ) / 2 + α)) := by ring
      _ = 4 * p * θ *
            ((1 + x) * ((1 + A) ^ (α / 2) * (1 + xStar) ^ ((1 + α) / 2)) +
              (1 + x) * (1 + xStar) ^ ((1 : ℝ) / 2 + α)) := by rw [hx_sq]; ring
      _ ≤ 4 * p * θ * (2 * (povznerTruncWeight p A x * (1 + xStar) ^ m)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (8 * p) * (θ * povznerTruncWeight p A x * (1 + xStar) ^ m) := by ring
      _ ≤ povznerBootstrapConst p * θ * povznerTruncWeight p A x * (1 + xStar) ^ m := by
            rw [mul_assoc (povznerBootstrapConst p), mul_assoc (povznerBootstrapConst p)]
            exact mul_le_mul_of_nonneg_right hC_ge
              (mul_nonneg (mul_nonneg hθ0.le hw_pos.le) (by positivity))

private lemma mul_symmSecondDiff_le_of_gt_three {q p A x xStar y θ δ r : ℝ}
    (hp3 : 3 < p) (hpq1 : p ≤ q + 1) (hq3 : 3 ≤ q) (hA : 1 ≤ A)
    (hx0 : 0 ≤ x) (hxStar0 : 0 ≤ xStar) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hδ0 : 0 ≤ δ) (hy_sub_nn : 0 ≤ y - δ) (hy_add_le : y + δ ≤ 2 * x)
    (hd_A : δ ≤ 2 * ((1 + A) ^ ((1 : ℝ) / 2) + (1 + xStar) ^ ((1 : ℝ) / 2)) *
      (1 + xStar) ^ ((1 : ℝ) / 2))
    (hd_th : δ ≤ θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2))
    {γ : ℝ} (hr_gamma : r ^ γ ≤ 2 * (1 + x) ^ ((1 : ℝ) / 2)) :
    r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤
      povznerBootstrapConst p * θ * povznerTruncWeight p A x * (1 + xStar) ^ (q / 2) := by
  have hp2 : 2 < p := by linarith only [hp3]
  have hA0 : 0 ≤ A := by linarith only [hA]
  have h1_le_pi : 1 ≤ Real.pi := le_trans one_le_two Real.two_le_pi
  obtain ⟨k, hk_def⟩ : ∃ k : ℝ, k = p / 2 := ⟨p / 2, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = q / 2 := ⟨q / 2, rfl⟩
  rw [← hm_def]
  have hk0 : 0 < k := by linarith only [hp3, hk_def]
  have hk1 : 1 < k := by linarith only [hp3, hk_def]
  have hk_32 : (3 : ℝ) / 2 < k := by linarith only [hp3, hk_def]
  have hm_32 : (3 : ℝ) / 2 ≤ m := by linarith only [hq3, hm_def]
  have hm1 : 1 ≤ m := by linarith only [hm_32]
  have hkm : k - 1 / 2 ≤ m := by linarith only [hpq1, hk_def, hm_def]
  have hw_pos : 0 < povznerTruncWeight p A x :=
    lt_of_lt_of_le (by linarith only [hx0]) (one_add_le_povznerTruncWeight hp2 hA0 hx0)
  obtain ⟨M₂, hM₂_def⟩ : ∃ M₂ : ℝ, M₂ = max 1 ((min (1 + A) (1 + 2 * x)) ^ (k - 2)) :=
    ⟨_, rfl⟩
  have hM₂_pos : 0 < M₂ := by
    rw [hM₂_def]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hE_le : povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤ (p ^ 2 / 4) * M₂ * δ ^ 2 := by
    have h_slope_diff : ∀ t ∈ Icc (0 : ℝ) δ,
        povznerTruncSlopeDiff p A (y + t) - povznerTruncSlopeDiff p A (y - t) ≤
          2 * k * (k - 1) * M₂ * δ := by
      intro t ht
      unfold povznerTruncSlopeDiff
      rw [← hk_def]
      obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = min (1 + A) (1 + max 0 (y - t)) := ⟨_, rfl⟩
      obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = min (1 + A) (1 + max 0 (y + t)) := ⟨_, rfl⟩
      rw [← ha_def, ← hb_def]
      have ha1 : 1 ≤ a := by rw [ha_def]; exact one_le_min_one_add_diff hA0
      have hmax_le : max (0 : ℝ) (y - t) ≤ max (0 : ℝ) (y + t) :=
        max_le_max_left (0 : ℝ) (by linarith only [ht.1])
      have hab : a ≤ b := by
        rw [ha_def, hb_def]
        exact min_le_min_left (1 + A) (by linarith only [hmax_le])
      have hb_le : b ≤ min (1 + A) (1 + 2 * x) := by
        rw [hb_def]
        refine min_le_min_left (1 + A) ?_
        rw [max_eq_right (by linarith only [hy_sub_nn, ht.1, ht.2])]
        linarith only [hy_add_le, ht.2]
      have hba : b - a ≤ 2 * δ := by
        rw [ha_def, hb_def]; exact min_one_add_sub_le_two_mul hy_sub_nn ht
      have hrpow : b ^ (k - 1) - a ^ (k - 1) ≤ (k - 1) * M₂ * (2 * δ) := by
        rcases le_or_gt k 2 with hk2 | hk2
        · calc
            b ^ (k - 1) - a ^ (k - 1)
                ≤ (k - 1) * (b - a) :=
                  rpow_sub_rpow_le_of_between_one_two (by linarith only [hk1])
                    (by linarith only [hk2]) ha1 hab
            _ ≤ (k - 1) * 1 * (2 * δ) := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_left hba (by linarith only [hk1])
            _ ≤ (k - 1) * M₂ * (2 * δ) := by
                  have h1M : 1 ≤ M₂ := by rw [hM₂_def]; exact le_max_left _ _
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h1M (by linarith only [hk1])) (by positivity)
        · have hb_pow : b ^ (k - 2) ≤ M₂ := by
            rw [hM₂_def]
            exact (Real.rpow_le_rpow (by linarith only [ha1, hab]) hb_le
              (by linarith only [hk2])).trans (le_max_right _ _)
          calc
            b ^ (k - 1) - a ^ (k - 1)
                ≤ (k - 1) * b ^ (k - 1 - 1) * (b - a) :=
                  rpow_sub_rpow_le_mvt_pos (by linarith only [hk2])
                    (lt_of_lt_of_le zero_lt_one ha1) hab
            _ = (k - 1) * b ^ (k - 2) * (b - a) := by ring_nf
            _ ≤ (k - 1) * M₂ * (2 * δ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hb_pow (by linarith only [hk1])) hba
                    (sub_nonneg.mpr hab) (mul_nonneg (by linarith only [hk1]) hM₂_pos.le)
      have h_mul : k * (b ^ (k - 1) - a ^ (k - 1)) ≤ k * ((k - 1) * M₂ * (2 * δ)) :=
        mul_le_mul_of_nonneg_left hrpow hk0.le
      linarith
    calc
      povznerSymmSecondDiff (povznerTruncWeight p A) y δ
          ≤ (2 : ℝ)⁻¹ * (2 * k * (k - 1) * M₂ * δ) * δ :=
            povznerSymmSecondDiff_trunc_le_of_slope_bound hA0 hδ0 h_slope_diff
      _ = k * (k - 1) * M₂ * δ ^ 2 := by ring
      _ ≤ k * k * M₂ * δ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by nlinarith only [hk0]) hM₂_pos.le) (sq_nonneg δ)
      _ = (p ^ 2 / 4) * M₂ * δ ^ 2 := by rw [hk_def]; ring
  have h_step1 : r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤
      (p ^ 2 / 2) * (1 + x) ^ ((1 : ℝ) / 2) * M₂ * δ ^ 2 := by
    have hnn := povznerSymmSecondDiff_nonneg hp2 hA0 y δ
    calc
      r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ
          ≤ (2 * (1 + x) ^ ((1 : ℝ) / 2)) * ((p ^ 2 / 4) * M₂ * δ ^ 2) :=
            mul_le_mul hr_gamma hE_le hnn (by positivity)
      _ = (p ^ 2 / 2) * (1 + x) ^ ((1 : ℝ) / 2) * M₂ * δ ^ 2 := by ring
  rcases le_or_gt x A with hxA | hxA
  · have hd_sq : δ ^ 2 ≤ Real.pi * θ * (1 + x) * (1 + xStar) := by
      calc
        δ ^ 2 ≤ (θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ hδ0 hd_th 2
        _ = θ * θ * ((1 + x) ^ ((1 : ℝ) / 2)) ^ 2 * ((1 + xStar) ^ ((1 : ℝ) / 2)) ^ 2 := by ring
        _ = (θ * θ) * (1 + x) * (1 + xStar) := by
              rw [← Real.rpow_natCast ((1 + x) ^ _), ← Real.rpow_mul (by linarith only [hx0]),
                ← Real.rpow_natCast ((1 + xStar) ^ _), ← Real.rpow_mul (by linarith only [hxStar0])]
              norm_num
        _ ≤ (Real.pi * θ) * (1 + x) * (1 + xStar) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθpi.le hθ0.le)
                  (by linarith only [hx0])) (by linarith only [hxStar0])
    have hM₂_x : M₂ * ((1 + x) ^ ((1 : ℝ) / 2) * (1 + x)) ≤
        (2 : ℝ) ^ k * povznerTruncWeight p A x := by
      rw [povznerTruncWeight_eq_rpow hA0 hx0 hxA, ← hk_def,
        rpow_half_mul_self (by linarith only [hx0])]
      rcases le_or_gt k 2 with hk2 | hk2
      · have hM₂_eq : M₂ = 1 := by
          rw [hM₂_def]
          exact max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos
            (le_min (by linarith only [hA]) (by linarith only [hx0])) (by linarith only [hk2]))
        rw [hM₂_eq, one_mul]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) hk_32.le).trans
          (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow one_le_two hk0.le))
      · have hM₂_eq : M₂ = (min (1 + A) (1 + 2 * x)) ^ (k - 2) := by
          rw [hM₂_def]
          exact max_eq_right (Real.one_le_rpow
            (le_min (by linarith only [hA]) (by linarith only [hx0])) (by linarith only [hk2]))
        rw [hM₂_eq]
        calc
          (min (1 + A) (1 + 2 * x)) ^ (k - 2) * (1 + x) ^ ((3 : ℝ) / 2)
              ≤ (2 * (1 + x)) ^ (k - 2) * (1 + x) ^ ((3 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (le_min (by linarith only [hA]) (by linarith only [hx0]))
                    ((min_le_right _ _).trans (by linarith only [hx0])) (by linarith only [hk2]))
                  (by positivity)
          _ = (2 : ℝ) ^ (k - 2) * (1 + x) ^ (k - 1 / 2) := by
                rw [Real.mul_rpow zero_le_two (by linarith only [hx0]), mul_assoc,
                  ← Real.rpow_add (by linarith only [hx0])]
                ring_nf
          _ ≤ (2 : ℝ) ^ k * (1 + x) ^ k :=
                mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only))
                  (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx0]) (by linarith only))
                  (by positivity) (by positivity)
    have hxS_m : (1 + xStar) ≤ (1 + xStar) ^ m := by
      conv_lhs => rw [← Real.rpow_one (1 + xStar)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hxStar0]) hm1
    have hC_ge : (p ^ 2 / 2) * Real.pi * (2 : ℝ) ^ k ≤ povznerBootstrapConst p := by
      have hprod_nn : 0 ≤ p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi := by positivity
      calc (p ^ 2 / 2) * Real.pi * (2 : ℝ) ^ k
          = (1 / 2) * (p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi) := by rw [hk_def]; ring
        _ ≤ 4 * (p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi) :=
            mul_le_mul_of_nonneg_right (by norm_num) hprod_nn
        _ = 4 * p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi := by ring
        _ ≤ povznerBootstrapConst p := by rw [povznerBootstrapConst]; exact le_max_right _ _
    calc
      r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ
          ≤ (p ^ 2 / 2) * (1 + x) ^ ((1 : ℝ) / 2) * M₂ *
              (Real.pi * θ * (1 + x) * (1 + xStar)) :=
            h_step1.trans (mul_le_mul_of_nonneg_left hd_sq (by positivity))
      _ = (p ^ 2 / 2) * Real.pi * θ *
            (M₂ * ((1 + x) ^ ((1 : ℝ) / 2) * (1 + x))) * (1 + xStar) := by ring
      _ ≤ (p ^ 2 / 2) * Real.pi * θ *
            ((2 : ℝ) ^ k * povznerTruncWeight p A x) * (1 + xStar) ^ m :=
            mul_le_mul (mul_le_mul_of_nonneg_left hM₂_x (by positivity))
              hxS_m (by linarith only [hxStar0]) (by positivity)
      _ = ((p ^ 2 / 2) * Real.pi * (2 : ℝ) ^ k) *
            (θ * povznerTruncWeight p A x * (1 + xStar) ^ m) := by ring
      _ ≤ povznerBootstrapConst p * θ * povznerTruncWeight p A x * (1 + xStar) ^ m := by
            rw [mul_assoc (povznerBootstrapConst p), mul_assoc (povznerBootstrapConst p)]
            exact mul_le_mul_of_nonneg_right hC_ge
              (mul_nonneg (mul_nonneg hθ0.le hw_pos.le) (by positivity))
  · have hd_sq : δ ^ 2 ≤
        2 * θ * (1 + x) ^ ((1 : ℝ) / 2) *
          ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar) + (1 + xStar) ^ ((3 : ℝ) / 2)) := by
      have h_s1 : (1 + xStar) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2) = 1 + xStar := by
        rw [← Real.rpow_add (by linarith only [hxStar0])]; norm_num
      have h_s3 : (1 + xStar) ^ ((1 : ℝ) / 2) * (1 + xStar) = (1 + xStar) ^ ((3 : ℝ) / 2) :=
        rpow_half_mul_self (by linarith only [hxStar0])
      calc
        δ ^ 2 = δ * δ := sq δ
        _ ≤ (θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2)) *
              (2 * ((1 + A) ^ ((1 : ℝ) / 2) + (1 + xStar) ^ ((1 : ℝ) / 2)) *
                (1 + xStar) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul hd_th hd_A hδ0 (by positivity)
        _ = 2 * θ * (1 + x) ^ ((1 : ℝ) / 2) *
              ((1 + A) ^ ((1 : ℝ) / 2) *
                  ((1 + xStar) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2)) +
                (1 + xStar) ^ ((1 : ℝ) / 2) *
                  ((1 + xStar) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2))) := by ring
        _ = 2 * θ * (1 + x) ^ ((1 : ℝ) / 2) *
              ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar) + (1 + xStar) ^ ((3 : ℝ) / 2)) := by
              rw [h_s1, h_s3]
    have hx_sq : (1 + x) ^ ((1 : ℝ) / 2) * (1 + x) ^ ((1 : ℝ) / 2) = 1 + x := by
      rw [← Real.rpow_add (by linarith only [hx0])]; norm_num
    have h_comb : M₂ * (1 + x) *
        ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar) + (1 + xStar) ^ ((3 : ℝ) / 2)) ≤
        2 * povznerTruncWeight p A x * (1 + xStar) ^ m := by
      have hxS_m : (1 + xStar) ≤ (1 + xStar) ^ m := by
        conv_lhs => rw [← Real.rpow_one (1 + xStar)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hxStar0]) hm1
      rcases le_or_gt k 2 with hk2 | hk2
      · have hM₂_eq : M₂ = 1 := by
          rw [hM₂_def]
          exact max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos
            (le_min (by linarith only [hA]) (by linarith only [hx0])) (by linarith only [hk2]))
        rw [hM₂_eq, one_mul]
        have ht1 : (1 + x) * ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar)) ≤
            povznerTruncWeight p A x * (1 + xStar) ^ m := by
          have hA_pow : (1 + A) ^ ((1 : ℝ) / 2) ≤ (1 + A) ^ (p / 2 - 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hA]) (by linarith only [hp3])
          calc
            (1 + x) * ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar))
                = ((1 + A) ^ ((1 : ℝ) / 2) * (1 + x)) * (1 + xStar) := by ring
            _ ≤ ((1 + A) ^ (p / 2 - 1) * (1 + x)) * (1 + xStar) ^ m :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hA_pow (by linarith only [hx0])) hxS_m
                    (by linarith only [hxStar0]) (by positivity)
            _ ≤ povznerTruncWeight p A x * (1 + xStar) ^ m :=
                  mul_le_mul_of_nonneg_right
                    (rpow_mul_one_add_le_povznerTruncWeight hp2 hA0 hxA.le) (by positivity)
        have ht2 : (1 + x) * (1 + xStar) ^ ((3 : ℝ) / 2) ≤
            povznerTruncWeight p A x * (1 + xStar) ^ m :=
          mul_le_mul (one_add_le_povznerTruncWeight hp2 hA0 hx0)
            (Real.rpow_le_rpow_of_exponent_le (by linarith only [hxStar0]) hm_32)
            (by positivity) hw_pos.le
        linarith only [ht1, ht2]
      · have hmin_eq : min (1 + A) (1 + 2 * x) = 1 + A :=
          min_eq_left (by linarith only [hA, hxA])
        have hM₂_le : M₂ ≤ (1 + A) ^ (k - 2) := by
          rw [hM₂_def, hmin_eq]
          exact max_le (Real.one_le_rpow (by linarith only [hA]) (by linarith only [hk2])) le_rfl
        have ht1 : (1 + A) ^ (k - 2) * (1 + x) * ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar)) ≤
            povznerTruncWeight p A x * (1 + xStar) ^ m := by
          have hA_pow : (1 + A) ^ (k - 2) * (1 + A) ^ ((1 : ℝ) / 2) ≤ (1 + A) ^ (p / 2 - 1) := by
            rw [← Real.rpow_add (by linarith only [hA])]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hA])
              (by linarith only [hk_def])
          calc
            (1 + A) ^ (k - 2) * (1 + x) * ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar))
                = (((1 + A) ^ (k - 2) * (1 + A) ^ ((1 : ℝ) / 2)) * (1 + x)) * (1 + xStar) := by
                  ring
            _ ≤ ((1 + A) ^ (p / 2 - 1) * (1 + x)) * (1 + xStar) ^ m :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hA_pow (by linarith only [hx0])) hxS_m
                    (by linarith only [hxStar0]) (by positivity)
            _ ≤ povznerTruncWeight p A x * (1 + xStar) ^ m :=
                  mul_le_mul_of_nonneg_right
                    (rpow_mul_one_add_le_povznerTruncWeight hp2 hA0 hxA.le) (by positivity)
        have ht2 : (1 + A) ^ (k - 2) * (1 + x) * (1 + xStar) ^ ((3 : ℝ) / 2) ≤
            povznerTruncWeight p A x * (1 + xStar) ^ m := by
          rcases le_or_gt xStar A with hxSA | hxSA
          · have hxS_half : (1 + xStar) ^ ((3 : ℝ) / 2) =
                (1 + xStar) ^ ((1 : ℝ) / 2) * (1 + xStar) :=
              (rpow_half_mul_self (by linarith only [hxStar0])).symm
            have h_leA : (1 + xStar) ^ ((1 : ℝ) / 2) ≤ (1 + A) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by linarith only [hxStar0]) (by linarith only [hxSA])
                (by positivity)
            calc
              (1 + A) ^ (k - 2) * (1 + x) * (1 + xStar) ^ ((3 : ℝ) / 2)
                  = (1 + A) ^ (k - 2) * (1 + x) *
                      ((1 + xStar) ^ ((1 : ℝ) / 2) * (1 + xStar)) := by rw [hxS_half]
              _ ≤ (1 + A) ^ (k - 2) * (1 + x) * ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right h_leA (by linarith only [hxStar0]))
                      (by positivity)
              _ ≤ povznerTruncWeight p A x * (1 + xStar) ^ m := ht1
          · have hA_xS : (1 + A) ^ (k - 2) * (1 + xStar) ^ ((3 : ℝ) / 2) ≤ (1 + xStar) ^ m := by
              have hAx : (1 + A) ^ (k - 2) ≤ (1 + xStar) ^ (k - 2) :=
                Real.rpow_le_rpow (by linarith only [hA]) (by linarith only [hxSA])
                  (by linarith only [hk2])
              calc
                (1 + A) ^ (k - 2) * (1 + xStar) ^ ((3 : ℝ) / 2)
                    ≤ (1 + xStar) ^ (k - 2) * (1 + xStar) ^ ((3 : ℝ) / 2) :=
                      mul_le_mul_of_nonneg_right hAx (by positivity)
                _ = (1 + xStar) ^ (k - 1 / 2) := by
                      rw [← Real.rpow_add (by linarith only [hxStar0])]; ring_nf
                _ ≤ (1 + xStar) ^ m :=
                      Real.rpow_le_rpow_of_exponent_le (by linarith only [hxStar0]) hkm
            calc
              (1 + A) ^ (k - 2) * (1 + x) * (1 + xStar) ^ ((3 : ℝ) / 2)
                  = (1 + x) * ((1 + A) ^ (k - 2) * (1 + xStar) ^ ((3 : ℝ) / 2)) := by ring
              _ ≤ povznerTruncWeight p A x * (1 + xStar) ^ m :=
                    mul_le_mul (one_add_le_povznerTruncWeight hp2 hA0 hx0) hA_xS
                      (by positivity) hw_pos.le
        calc
          M₂ * (1 + x) *
              ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar) + (1 + xStar) ^ ((3 : ℝ) / 2))
              ≤ (1 + A) ^ (k - 2) * (1 + x) *
                  ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar) + (1 + xStar) ^ ((3 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hM₂_le (by linarith only [hx0])) (by positivity)
          _ = (1 + A) ^ (k - 2) * (1 + x) * ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar)) +
                (1 + A) ^ (k - 2) * (1 + x) * (1 + xStar) ^ ((3 : ℝ) / 2) := mul_add _ _ _
          _ ≤ 2 * povznerTruncWeight p A x * (1 + xStar) ^ m := by linarith only [ht1, ht2]
    have hC_ge : 2 * p ^ 2 ≤ povznerBootstrapConst p := by
      have h2p : 1 ≤ (2 : ℝ) ^ (p / 2) := Real.one_le_rpow one_le_two (by positivity)
      have hp_nn : 0 ≤ p ^ 2 := sq_nonneg p
      have h1 : 2 * p ^ 2 ≤ 4 * p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi := by
        calc 2 * p ^ 2 ≤ 4 * p ^ 2 * 1 * 1 := by linarith only [hp_nn]
          _ ≤ 4 * p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2p (by positivity)) h1_le_pi
                zero_le_one (by positivity)
      rw [povznerBootstrapConst]
      exact h1.trans (le_max_right _ _)
    calc
      r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ
          ≤ (p ^ 2 / 2) * (1 + x) ^ ((1 : ℝ) / 2) * M₂ *
              (2 * θ * (1 + x) ^ ((1 : ℝ) / 2) *
                ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar) + (1 + xStar) ^ ((3 : ℝ) / 2))) :=
            h_step1.trans (mul_le_mul_of_nonneg_left hd_sq
              (mul_nonneg (by positivity) hM₂_pos.le))
      _ = p ^ 2 * θ * (M₂ * ((1 + x) ^ ((1 : ℝ) / 2) * (1 + x) ^ ((1 : ℝ) / 2)) *
            ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar) + (1 + xStar) ^ ((3 : ℝ) / 2))) := by ring
      _ = p ^ 2 * θ * (M₂ * (1 + x) *
            ((1 + A) ^ ((1 : ℝ) / 2) * (1 + xStar) + (1 + xStar) ^ ((3 : ℝ) / 2))) := by
            rw [hx_sq]
      _ ≤ p ^ 2 * θ * (2 * povznerTruncWeight p A x * (1 + xStar) ^ m) :=
            mul_le_mul_of_nonneg_left h_comb (by positivity)
      _ = (2 * p ^ 2) * (θ * povznerTruncWeight p A x * (1 + xStar) ^ m) := by ring
      _ ≤ povznerBootstrapConst p * θ * povznerTruncWeight p A x * (1 + xStar) ^ m := by
            rw [mul_assoc (povznerBootstrapConst p), mul_assoc (povznerBootstrapConst p)]
            exact mul_le_mul_of_nonneg_right hC_ge
              (mul_nonneg (mul_nonneg hθ0.le hw_pos.le) (by positivity))

/-- Unified azimuthal symmetric second-difference bound for the bootstrap step $q \mapsto p$
($q \ge 2$, $p \le q + 1$, and $q \ge 3$ whenever $p > 3$), uniform in $A \ge 1$ and
$\gamma \in (0, 1]$. -/
theorem povznerSymmSecondDiff_bootstrap_le {q p A x xStar τ₁ τ₂ θ d r : ℝ}
    (hq2 : 2 ≤ q) (hp2 : 2 < p) (hpq1 : p ≤ q + 1) (hq3 : 3 < p → 3 ≤ q)
    (hA : 1 ≤ A) (hxStar0 : 0 ≤ xStar) (hxx : xStar ≤ x)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ_sum : τ₁ + τ₂ = 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hd_tau : |d| ≤ 2 * Real.sqrt (τ₁ * x) * Real.sqrt (τ₂ * xStar))
    (hd_theta : |d| ≤ θ * Real.sqrt (x * xStar))
    (hr : 0 ≤ r) (hr_le : r ≤ 2 * (1 + x) ^ ((1 : ℝ) / 2))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) (τ₁ * x + τ₂ * xStar) d ≤
      povznerBootstrapConst p * θ * povznerTruncWeight p A x * (1 + xStar) ^ (q / 2) := by
  have hA0 : 0 ≤ A := by linarith
  have hx0 : 0 ≤ x := hxStar0.trans hxx
  set y : ℝ := τ₁ * x + τ₂ * xStar
  set δ : ℝ := |d|
  have hδ0 : 0 ≤ δ := abs_nonneg d
  rw [povznerSymmSecondDiff_abs]
  change r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤ _
  by_cases hyA : A ≤ y - δ
  · rw [povznerSymmSecondDiff_eq_zero_of_gt hA0 hδ0 hyA, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (povznerBootstrapConst_pos hp2).le hθ0.le)
      (le_trans (by linarith) (one_add_le_povznerTruncWeight hp2 hA0 hx0)))
      (Real.rpow_nonneg (by linarith) _)
  push Not at hyA
  have hr_gamma : r ^ γ ≤ 2 * (1 + x) ^ ((1 : ℝ) / 2) := by
    have hbase : 1 ≤ 2 * (1 + x) ^ ((1 : ℝ) / 2) := by
      have : 1 ≤ (1 + x) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by positivity)
      linarith
    exact (Real.rpow_le_rpow hr hr_le hγ0.le).trans
      ((Real.rpow_le_rpow_of_exponent_le hbase hγ1).trans_eq (Real.rpow_one _))
  have hy_sub_sq : (Real.sqrt (τ₁ * x) - Real.sqrt (τ₂ * xStar)) ^ 2 ≤ y - δ := by
    have hsq1 : (Real.sqrt (τ₁ * x)) ^ 2 = τ₁ * x := Real.sq_sqrt (mul_nonneg hτ₁ hx0)
    have hsq2 : (Real.sqrt (τ₂ * xStar)) ^ 2 = τ₂ * xStar :=
      Real.sq_sqrt (mul_nonneg hτ₂ hxStar0)
    dsimp only [y]
    nlinarith [hd_tau]
  have hy_sub_nn : 0 ≤ y - δ := le_trans (sq_nonneg _) hy_sub_sq
  have h_sqrt_tau1 : Real.sqrt (τ₁ * x) ≤ Real.sqrt (1 + A) + Real.sqrt (1 + xStar) := by
    have h1 : Real.sqrt (τ₁ * x) - Real.sqrt (τ₂ * xStar) ≤ Real.sqrt A := by
      have h2 : (Real.sqrt (τ₁ * x) - Real.sqrt (τ₂ * xStar)) ^ 2 ≤ (Real.sqrt A) ^ 2 := by
        rw [Real.sq_sqrt hA0]; exact hy_sub_sq.trans hyA.le
      nlinarith [Real.sqrt_nonneg A]
    have hA_le : Real.sqrt A ≤ Real.sqrt (1 + A) := Real.sqrt_le_sqrt (by linarith)
    have _hτ₂1 : τ₂ ≤ 1 := by linarith
    have hxS_le : Real.sqrt (τ₂ * xStar) ≤ Real.sqrt (1 + xStar) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hd_A : δ ≤ 2 * ((1 + A) ^ ((1 : ℝ) / 2) + (1 + xStar) ^ ((1 : ℝ) / 2)) *
      (1 + xStar) ^ ((1 : ℝ) / 2) := by
    have _hτ₂1 : τ₂ ≤ 1 := by linarith
    have hs2 : Real.sqrt (τ₂ * xStar) ≤ Real.sqrt (1 + xStar) :=
      Real.sqrt_le_sqrt (by nlinarith)
    calc
      δ ≤ 2 * Real.sqrt (τ₁ * x) * Real.sqrt (τ₂ * xStar) := hd_tau
      _ ≤ 2 * (Real.sqrt (1 + A) + Real.sqrt (1 + xStar)) * Real.sqrt (1 + xStar) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_sqrt_tau1 zero_le_two) hs2
              (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ((1 + A) ^ ((1 : ℝ) / 2) + (1 + xStar) ^ ((1 : ℝ) / 2)) *
            (1 + xStar) ^ ((1 : ℝ) / 2) := by simp only [Real.sqrt_eq_rpow]
  have hd_th : δ ≤ θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2) := by
    calc
      δ ≤ θ * Real.sqrt (x * xStar) := hd_theta
      _ = θ * Real.sqrt x * Real.sqrt xStar := by rw [Real.sqrt_mul hx0, mul_assoc]
      _ ≤ θ * Real.sqrt (1 + x) * Real.sqrt (1 + xStar) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hθ0.le)
              (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by positivity)
      _ = θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2) := by
            simp only [Real.sqrt_eq_rpow]
  rcases le_or_gt p 3 with hp3 | hp3
  · exact mul_symmSecondDiff_le_of_le_three hq2 hp2 hp3 hA hx0 hxStar0 hθ0 hθpi hδ0 hy_sub_nn
      hd_A hd_th hr_gamma
  · have hy_add_le : y + δ ≤ 2 * x := by
      have hy_le : y ≤ x := by
        dsimp only [y]
        have hmul : τ₂ * xStar ≤ τ₂ * x := mul_le_mul_of_nonneg_left hxx hτ₂
        calc τ₁ * x + τ₂ * xStar ≤ τ₁ * x + τ₂ * x := by linarith
          _ = x := by rw [← add_mul, hτ_sum, one_mul]
      have _hδ_le : δ ≤ x := by
        have htau_prod : τ₁ * τ₂ ≤ 1 / 4 := by nlinarith [sq_nonneg (τ₁ - τ₂), hτ_sum]
        have hprod : τ₁ * x * (τ₂ * xStar) ≤ (x / 2) ^ 2 := by
          calc τ₁ * x * (τ₂ * xStar) = (τ₁ * τ₂) * (x * xStar) := by ring
            _ ≤ (1 / 4) * (x * x) :=
                mul_le_mul htau_prod (mul_le_mul_of_nonneg_left hxx hx0)
                  (mul_nonneg hx0 hxStar0) (by norm_num)
            _ = (x / 2) ^ 2 := by ring
        calc δ ≤ 2 * Real.sqrt (τ₁ * x) * Real.sqrt (τ₂ * xStar) := hd_tau
          _ = 2 * Real.sqrt ((τ₁ * x) * (τ₂ * xStar)) := by
              rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg hτ₁ hx0)]
          _ ≤ 2 * Real.sqrt ((x / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) zero_le_two
          _ = x := by rw [Real.sqrt_sq (by positivity)]; ring
      linarith
    exact mul_symmSecondDiff_le_of_gt_three hp3 hpq1 (hq3 hp3) hA hx0 hxStar0 hθ0 hθpi hδ0
      hy_sub_nn hy_add_le hd_A hd_th hr_gamma

/-! ### 3. Sublinear $A$-independent gain estimate and Young moment absorption -/

/-- Sublinear moment-gap exponent $\eta_p = \min(\frac{p - 2}{4}, \frac{1}{2}) > 0$ for $p > 2$. -/
def povznerSublinearExp (p : ℝ) : ℝ :=
  min ((p - 2) / 4) (1 / 2)

/-- Definitional unfolding of `povznerSublinearExp`. -/
lemma povznerSublinearExp_def (p : ℝ) :
    povznerSublinearExp p = min ((p - 2) / 4) (1 / 2) := by
  rw [povznerSublinearExp]

lemma povznerSublinearExp_pos {p : ℝ} (hp : 2 < p) : 0 < povznerSublinearExp p := by
  rw [povznerSublinearExp]
  exact lt_min (by linarith) (by norm_num)

lemma two_mul_povznerSublinearExp_lt {p : ℝ} (hp : 2 < p) :
    2 * povznerSublinearExp p < p := by
  have h1 : povznerSublinearExp p ≤ 1 / 2 := min_le_right _ _
  linarith

/-- Explicit constant governing the $A$-independent sublinear gain estimate. -/
def povznerSublinearConst (p : ℝ) : ℝ :=
  max (2 * p * Real.pi) (p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi)

/-- Definitional unfolding of `povznerSublinearConst`. -/
lemma povznerSublinearConst_def (p : ℝ) :
    povznerSublinearConst p =
      max (2 * p * Real.pi) (p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi) := by
  rw [povznerSublinearConst]

lemma povznerSublinearConst_pos {p : ℝ} (hp : 2 < p) : 0 < povznerSublinearConst p := by
  rw [povznerSublinearConst]
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Sublinear $A$-independent azimuthal second-difference estimate: for all $p > 2$, $A \ge 0$,
$x \ge x_* \ge 0$, $\theta \in (0, \pi)$, and $\gamma \in (0, 1]$, the gain error grows at most
with exponent $\frac{p}{2} - \eta_p < \frac{p}{2}$ in $1 + x$ and linearly in $1 + x_*$. -/
theorem povznerSymmSecondDiff_sublinear_le {p A x xStar τ₁ τ₂ θ d r : ℝ}
    (hp2 : 2 < p) (hA0 : 0 ≤ A) (hxStar0 : 0 ≤ xStar) (hxx : xStar ≤ x)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (hτ_sum : τ₁ + τ₂ = 1)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hd_tau : |d| ≤ 2 * Real.sqrt (τ₁ * x) * Real.sqrt (τ₂ * xStar))
    (hd_theta : |d| ≤ θ * Real.sqrt (x * xStar))
    (hr : 0 ≤ r) (hr_le : r ≤ 2 * (1 + x) ^ ((1 : ℝ) / 2))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) (τ₁ * x + τ₂ * xStar) d ≤
      povznerSublinearConst p * θ * (1 + x) ^ (p / 2 - povznerSublinearExp p) * (1 + xStar) := by
  have hx0 : 0 ≤ x := hxStar0.trans hxx
  have h1_le_pi : 1 ≤ Real.pi := le_trans one_le_two Real.two_le_pi
  set y : ℝ := τ₁ * x + τ₂ * xStar
  set δ : ℝ := |d|
  have hδ0 : 0 ≤ δ := abs_nonneg d
  rw [povznerSymmSecondDiff_abs]
  change r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤ _
  have hr_gamma : r ^ γ ≤ 2 * (1 + x) ^ ((1 : ℝ) / 2) := by
    have hbase : 1 ≤ 2 * (1 + x) ^ ((1 : ℝ) / 2) := by
      have : 1 ≤ (1 + x) ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by positivity)
      linarith
    exact (Real.rpow_le_rpow hr hr_le hγ0.le).trans
      ((Real.rpow_le_rpow_of_exponent_le hbase hγ1).trans_eq (Real.rpow_one _))
  have hy_sub_nn : 0 ≤ y - δ := by
    have hsq1 : (Real.sqrt (τ₁ * x)) ^ 2 = τ₁ * x := Real.sq_sqrt (mul_nonneg hτ₁ hx0)
    have hsq2 : (Real.sqrt (τ₂ * xStar)) ^ 2 = τ₂ * xStar := Real.sq_sqrt (mul_nonneg hτ₂ hxStar0)
    have : (Real.sqrt (τ₁ * x) - Real.sqrt (τ₂ * xStar)) ^ 2 ≤ y - δ := by
      dsimp only [y]; nlinarith [hd_tau]
    exact le_trans (sq_nonneg _) this
  have hd_th : δ ≤ θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2) := by
    calc
      δ ≤ θ * Real.sqrt (x * xStar) := hd_theta
      _ = θ * Real.sqrt x * Real.sqrt xStar := by rw [Real.sqrt_mul hx0, mul_assoc]
      _ ≤ θ * Real.sqrt (1 + x) * Real.sqrt (1 + xStar) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hθ0.le)
              (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (by positivity)
      _ = θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2) := by
            simp only [Real.sqrt_eq_rpow]
  rcases le_or_gt p 4 with hp4 | hp4
  · set α : ℝ := p / 2 - 1
    have hα0 : 0 < α := by dsimp [α]; linarith
    have hα1 : α ≤ 1 := by dsimp [α]; linarith
    have hE_le : povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤ p * δ ^ (1 + α) := by
      have h_slope_diff : ∀ t ∈ Icc (0 : ℝ) δ,
          povznerTruncSlopeDiff p A (y + t) - povznerTruncSlopeDiff p A (y - t) ≤ p * δ ^ α := by
        intro t ht
        unfold povznerTruncSlopeDiff
        set a := min (1 + A) (1 + max 0 (y - t))
        set b := min (1 + A) (1 + max 0 (y + t))
        have ha0 : 0 ≤ a := (min_one_add_pos_diff hA0).le
        have hmax_le : max (0 : ℝ) (y - t) ≤ max (0 : ℝ) (y + t) :=
          max_le_max_left (0 : ℝ) (by linarith [ht.1])
        have hab : a ≤ b := min_le_min_left (1 + A) (by linarith)
        have hba : b - a ≤ 2 * δ := min_one_add_sub_le_two_mul hy_sub_nn ht
        have hrpow : b ^ α - a ^ α ≤ 2 * δ ^ α := by
          calc
            b ^ α - a ^ α ≤ (2 * δ) ^ α :=
              (rpow_sub_rpow_le_of_le_one hα0 hα1 ha0 hab).trans
                (Real.rpow_le_rpow (sub_nonneg.mpr hab) hba hα0.le)
            _ = (2 : ℝ) ^ α * δ ^ α := Real.mul_rpow zero_le_two hδ0
            _ ≤ 2 * δ ^ α :=
              mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2))
                (Real.rpow_nonneg hδ0 α)
        change (p / 2) * b ^ α - (p / 2) * a ^ α ≤ _
        have h_mul := mul_le_mul_of_nonneg_left hrpow (show 0 ≤ p / 2 by positivity)
        linarith
      calc
        povznerSymmSecondDiff (povznerTruncWeight p A) y δ
            ≤ (2 : ℝ)⁻¹ * (p * δ ^ α) * δ :=
              povznerSymmSecondDiff_trunc_le_of_slope_bound hA0 hδ0 h_slope_diff
        _ = (p / 2) * (δ * δ ^ α) := by ring
        _ = (p / 2) * δ ^ (1 + α) := by rw [← Real.rpow_one_add' hδ0 (by linarith)]
        _ ≤ p * δ ^ (1 + α) := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hδ0 _)
    have hd_pow : δ ^ (1 + α) ≤
        Real.pi * θ * (1 + x) ^ ((1 + α) / 2) * (1 + xStar) := by
      have hpi_pow : θ ^ α ≤ Real.pi :=
        (Real.rpow_le_rpow hθ0.le hθpi.le hα0.le).trans
          ((Real.rpow_le_rpow_of_exponent_le h1_le_pi hα1).trans_eq (Real.rpow_one _))
      have hxS_pow : (1 + xStar) ^ ((1 + α) / 2) ≤ 1 + xStar := by
        conv_rhs => rw [← Real.rpow_one (1 + xStar)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc
        δ ^ (1 + α)
            ≤ (θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2)) ^ (1 + α) :=
              Real.rpow_le_rpow hδ0 hd_th (by positivity)
        _ = θ ^ α * θ * (1 + x) ^ ((1 + α) / 2) * (1 + xStar) ^ ((1 + α) / 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow hθ0.le (by positivity), Real.rpow_add hθ0, Real.rpow_one,
                mul_comm θ (θ ^ α), ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
              ring_nf
        _ ≤ Real.pi * θ * (1 + x) ^ ((1 + α) / 2) * (1 + xStar) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_pow hθ0.le)
                  (by positivity)) hxS_pow (by positivity) (by positivity)
    have hexp_eq : (1 : ℝ) / 2 + (1 + α) / 2 = p / 2 - povznerSublinearExp p := by
      rw [povznerSublinearExp, min_eq_left (by linarith)]
      dsimp [α]; ring
    have hC_ge : 2 * p * Real.pi ≤ povznerSublinearConst p := by
      rw [povznerSublinearConst]; exact le_max_left _ _
    calc
      r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ
          ≤ (2 * (1 + x) ^ ((1 : ℝ) / 2)) * (p * δ ^ (1 + α)) :=
            mul_le_mul hr_gamma hE_le (povznerSymmSecondDiff_nonneg hp2 hA0 y δ) (by positivity)
      _ ≤ (2 * (1 + x) ^ ((1 : ℝ) / 2)) *
            (p * (Real.pi * θ * (1 + x) ^ ((1 + α) / 2) * (1 + xStar))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_pow (by positivity))
              (by positivity)
      _ = (2 * p * Real.pi) *
            (θ * ((1 + x) ^ ((1 : ℝ) / 2) * (1 + x) ^ ((1 + α) / 2)) * (1 + xStar)) := by ring
      _ = (2 * p * Real.pi) *
            (θ * (1 + x) ^ (p / 2 - povznerSublinearExp p) * (1 + xStar)) := by
            rw [← Real.rpow_add (by linarith), hexp_eq]
      _ ≤ povznerSublinearConst p * θ *
            (1 + x) ^ (p / 2 - povznerSublinearExp p) * (1 + xStar) := by
            rw [mul_assoc (povznerSublinearConst p), mul_assoc (povznerSublinearConst p)]
            exact mul_le_mul_of_nonneg_right hC_ge (by positivity)
  · obtain ⟨k, hk_def⟩ : ∃ k : ℝ, k = p / 2 := ⟨p / 2, rfl⟩
    have hk0 : 0 < k := by linarith only [hp4, hk_def]
    have hk2 : 2 < k := by linarith only [hp4, hk_def]
    have hy_add_le : y + δ ≤ 2 * x := by
      have hy_le : y ≤ x := by
        dsimp only [y]
        have hmul : τ₂ * xStar ≤ τ₂ * x := mul_le_mul_of_nonneg_left hxx hτ₂
        calc τ₁ * x + τ₂ * xStar ≤ τ₁ * x + τ₂ * x := by linarith
          _ = x := by rw [← add_mul, hτ_sum, one_mul]
      have _hδ_le : δ ≤ x := by
        have htau_prod : τ₁ * τ₂ ≤ 1 / 4 := by nlinarith [sq_nonneg (τ₁ - τ₂), hτ_sum]
        have hprod : τ₁ * x * (τ₂ * xStar) ≤ (x / 2) ^ 2 := by
          calc τ₁ * x * (τ₂ * xStar) = (τ₁ * τ₂) * (x * xStar) := by ring
            _ ≤ (1 / 4) * (x * x) :=
                mul_le_mul htau_prod (mul_le_mul_of_nonneg_left hxx hx0)
                  (mul_nonneg hx0 hxStar0) (by norm_num)
            _ = (x / 2) ^ 2 := by ring
        calc δ ≤ 2 * Real.sqrt (τ₁ * x) * Real.sqrt (τ₂ * xStar) := hd_tau
          _ = 2 * Real.sqrt ((τ₁ * x) * (τ₂ * xStar)) := by
              rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg hτ₁ hx0)]
          _ ≤ 2 * Real.sqrt ((x / 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) zero_le_two
          _ = x := by rw [Real.sqrt_sq (by positivity)]; ring
      linarith
    have hE_le : povznerSymmSecondDiff (povznerTruncWeight p A) y δ ≤
        (p ^ 2 / 4) * (2 : ℝ) ^ k * (1 + x) ^ (k - 2) * δ ^ 2 := by
      have h_slope_diff : ∀ t ∈ Icc (0 : ℝ) δ,
          povznerTruncSlopeDiff p A (y + t) - povznerTruncSlopeDiff p A (y - t) ≤
            2 * k * (k - 1) * (2 : ℝ) ^ k * (1 + x) ^ (k - 2) * δ := by
        intro t ht
        unfold povznerTruncSlopeDiff
        rw [← hk_def]
        obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = min (1 + A) (1 + max 0 (y - t)) := ⟨_, rfl⟩
        obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = min (1 + A) (1 + max 0 (y + t)) := ⟨_, rfl⟩
        rw [← ha_def, ← hb_def]
        have ha1 : 1 ≤ a := by rw [ha_def]; exact one_le_min_one_add_diff hA0
        have hmax_le : max (0 : ℝ) (y - t) ≤ max (0 : ℝ) (y + t) :=
          max_le_max_left (0 : ℝ) (by linarith only [ht.1])
        have hab : a ≤ b := by
          rw [ha_def, hb_def]; exact min_le_min_left (1 + A) (by linarith only [hmax_le])
        have hb_le : b ≤ 2 * (1 + x) := by
          have hy_pt : 0 ≤ y + t := by linarith only [hy_sub_nn, ht.1, ht.2]
          rw [hb_def]
          calc min (1 + A) (1 + max 0 (y + t)) ≤ 1 + max 0 (y + t) := min_le_right _ _
            _ = 1 + (y + t) := by rw [max_eq_right hy_pt]
            _ ≤ 2 * (1 + x) := by linarith only [hy_add_le, ht.2]
        have hba : b - a ≤ 2 * δ := by
          rw [ha_def, hb_def]; exact min_one_add_sub_le_two_mul hy_sub_nn ht
        have hb_pow : b ^ (k - 2) ≤ (2 : ℝ) ^ k * (1 + x) ^ (k - 2) := by
          calc b ^ (k - 2) ≤ (2 * (1 + x)) ^ (k - 2) :=
                Real.rpow_le_rpow (by linarith only [ha1, hab]) hb_le (by linarith only [hk2])
            _ = (2 : ℝ) ^ (k - 2) * (1 + x) ^ (k - 2) :=
                Real.mul_rpow zero_le_two (by linarith only [hx0])
            _ ≤ (2 : ℝ) ^ k * (1 + x) ^ (k - 2) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only)) (by positivity)
        have hrpow : b ^ (k - 1) - a ^ (k - 1) ≤
            (k - 1) * ((2 : ℝ) ^ k * (1 + x) ^ (k - 2)) * (2 * δ) := by
          calc
            b ^ (k - 1) - a ^ (k - 1)
                ≤ (k - 1) * b ^ (k - 1 - 1) * (b - a) :=
                  rpow_sub_rpow_le_mvt_pos (by linarith only [hk2])
                    (lt_of_lt_of_le zero_lt_one ha1) hab
            _ = (k - 1) * b ^ (k - 2) * (b - a) := by ring_nf
            _ ≤ (k - 1) * ((2 : ℝ) ^ k * (1 + x) ^ (k - 2)) * (2 * δ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hb_pow (by linarith only [hk2])) hba
                    (sub_nonneg.mpr hab) (mul_nonneg (by linarith only [hk2]) (by positivity))
        have h_mul := mul_le_mul_of_nonneg_left hrpow hk0.le
        linarith
      calc
        povznerSymmSecondDiff (povznerTruncWeight p A) y δ
            ≤ (2 : ℝ)⁻¹ * (2 * k * (k - 1) * (2 : ℝ) ^ k * (1 + x) ^ (k - 2) * δ) * δ :=
              povznerSymmSecondDiff_trunc_le_of_slope_bound hA0 hδ0 h_slope_diff
        _ = k * (k - 1) * (2 : ℝ) ^ k * (1 + x) ^ (k - 2) * δ ^ 2 := by ring
        _ ≤ k * k * (2 : ℝ) ^ k * (1 + x) ^ (k - 2) * δ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by nlinarith only [hk0]) (by positivity))
                  (by positivity)) (sq_nonneg δ)
        _ = (p ^ 2 / 4) * (2 : ℝ) ^ k * (1 + x) ^ (k - 2) * δ ^ 2 := by rw [hk_def]; ring
    have hd_sq : δ ^ 2 ≤ Real.pi * θ * (1 + x) * (1 + xStar) := by
      calc
        δ ^ 2 ≤ (θ * (1 + x) ^ ((1 : ℝ) / 2) * (1 + xStar) ^ ((1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ hδ0 hd_th 2
        _ = (θ * θ) * (((1 + x) ^ ((1 : ℝ) / 2)) ^ 2) * (((1 + xStar) ^ ((1 : ℝ) / 2)) ^ 2) := by
              ring
        _ = (θ * θ) * (1 + x) * (1 + xStar) := by
              rw [← Real.rpow_natCast ((1 + x) ^ _), ← Real.rpow_mul (by linarith only [hx0]),
                ← Real.rpow_natCast ((1 + xStar) ^ _), ← Real.rpow_mul (by linarith only [hxStar0])]
              norm_num
        _ ≤ (Real.pi * θ) * (1 + x) * (1 + xStar) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθpi.le hθ0.le)
                  (by linarith only [hx0])) (by linarith only [hxStar0])
    have hexp_eq : (1 + x) ^ ((1 : ℝ) / 2) * (1 + x) ^ (k - 2) * (1 + x) =
        (1 + x) ^ (p / 2 - povznerSublinearExp p) := by
      rw [← Real.rpow_add (by linarith only [hx0] : 0 < 1 + x),
        ← Real.rpow_add_one (by linarith only [hx0] : (1 + x : ℝ) ≠ 0),
        povznerSublinearExp, min_eq_right (by linarith only [hp4]), hk_def]
      ring_nf
    have hC_ge : (p ^ 2 / 2) * (2 : ℝ) ^ k * Real.pi ≤ povznerSublinearConst p := by
      have hprod_nn : 0 ≤ p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi := by positivity
      calc (p ^ 2 / 2) * (2 : ℝ) ^ k * Real.pi
          = (1 / 2) * (p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi) := by rw [hk_def]; ring
        _ ≤ 1 * (p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi) :=
            mul_le_mul_of_nonneg_right (by norm_num) hprod_nn
        _ = p ^ 2 * (2 : ℝ) ^ (p / 2) * Real.pi := one_mul _
        _ ≤ povznerSublinearConst p := by rw [povznerSublinearConst]; exact le_max_right _ _
    calc
      r ^ γ * povznerSymmSecondDiff (povznerTruncWeight p A) y δ
          ≤ (2 * (1 + x) ^ ((1 : ℝ) / 2)) *
              ((p ^ 2 / 4) * (2 : ℝ) ^ k * (1 + x) ^ (k - 2) * δ ^ 2) :=
            mul_le_mul hr_gamma hE_le (povznerSymmSecondDiff_nonneg hp2 hA0 y δ) (by positivity)
      _ ≤ (2 * (1 + x) ^ ((1 : ℝ) / 2)) *
            ((p ^ 2 / 4) * (2 : ℝ) ^ k * (1 + x) ^ (k - 2) *
              (Real.pi * θ * (1 + x) * (1 + xStar))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_sq (by positivity))
              (by positivity)
      _ = ((p ^ 2 / 2) * (2 : ℝ) ^ k * Real.pi) *
            (θ * ((1 + x) ^ ((1 : ℝ) / 2) * (1 + x) ^ (k - 2) * (1 + x)) * (1 + xStar)) := by ring
      _ = ((p ^ 2 / 2) * (2 : ℝ) ^ k * Real.pi) *
            (θ * (1 + x) ^ (p / 2 - povznerSublinearExp p) * (1 + xStar)) := by rw [hexp_eq]
      _ ≤ povznerSublinearConst p * θ *
            (1 + x) ^ (p / 2 - povznerSublinearExp p) * (1 + xStar) := by
            rw [mul_assoc (povznerSublinearConst p), mul_assoc (povznerSublinearConst p)]
            exact mul_le_mul_of_nonneg_right hC_ge (by positivity)

/-- Sublinear polynomial weight absorption: for $p > 2$, $\varepsilon > 0$, and
$v \in \mathbb{R}^3$,
$(1 + \|v\|^2)^{p/2 - \eta_p} \le \varepsilon\, w_p(v) +
\varepsilon^{-(p / 2 - \eta_p) / \eta_p}$. -/
theorem velPolyWeight_sub_le_mul_add {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) (v : VelSpace3) :
    (1 + ‖v‖ ^ 2) ^ (p / 2 - povznerSublinearExp p) ≤
      ε * velPolyWeight p v +
        ε ^ (-(p / 2 - povznerSublinearExp p) / povznerSublinearExp p) := by
  set η : ℝ := povznerSublinearExp p
  have hη_pos : 0 < η := povznerSublinearExp_pos hp
  have hη_lt : p / 2 - η > 0 := by
    have := two_mul_povznerSublinearExp_lt hp
    dsimp [η]; linarith
  set s : ℝ := 1 + ‖v‖ ^ 2
  have hs1 : 1 ≤ s := le_add_of_nonneg_right (sq_nonneg ‖v‖)
  rw [velPolyWeight_def]
  change s ^ (p / 2 - η) ≤ ε * s ^ (p / 2) + ε ^ (-(p / 2 - η) / η)
  rcases le_or_gt (ε ^ (-(1 / η))) s with h_hi | h_lo
  · have hs_neg : s ^ (-η) ≤ ε := by
      calc s ^ (-η) ≤ (ε ^ (-(1 / η))) ^ (-η) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h_hi (by linarith)
        _ = ε ^ (-(1 / η) * (-η)) := (Real.rpow_mul hε.le _ _).symm
        _ = ε ^ (1 : ℝ) := by congr 1; field_simp [hη_pos.ne']
        _ = ε := Real.rpow_one ε
    have h_prod : s ^ (p / 2 - η) ≤ ε * s ^ (p / 2) := by
      calc s ^ (p / 2 - η) = s ^ (-η) * s ^ (p / 2) := by
            rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hs1)]; ring_nf
        _ ≤ ε * s ^ (p / 2) := mul_le_mul_of_nonneg_right hs_neg (by positivity)
    exact h_prod.trans (le_add_of_nonneg_right (by positivity))
  · have h_bdd : s ^ (p / 2 - η) ≤ ε ^ (-(p / 2 - η) / η) := by
      calc s ^ (p / 2 - η) ≤ (ε ^ (-(1 / η))) ^ (p / 2 - η) :=
            Real.rpow_le_rpow (by positivity) h_lo.le hη_lt.le
        _ = ε ^ (-(1 / η) * (p / 2 - η)) := (Real.rpow_mul hε.le _ _).symm
        _ = ε ^ (-(p / 2 - η) / η) := by congr 1; ring
    exact h_bdd.trans (le_add_of_nonneg_left (by positivity))

end PaperLib.Analysis.PDE.HomogeneousBoltzmann
