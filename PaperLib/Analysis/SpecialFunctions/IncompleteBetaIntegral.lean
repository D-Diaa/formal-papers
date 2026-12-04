module

public import PaperLib.Geometry.Euclidean.BallIntersection
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unregularized Lower Incomplete Beta Integral and Power-Rational Beta Identities

This module develops the unregularized lower incomplete beta integral
`Real.incompleteBetaIntegral` defined directly by the interval integral
$\mathrm{B}(a, b; z) = \int_0^z t^{a - 1} (1 - t)^{b - 1}\,dt$, extending integration beyond
positive second parameters $b > 0$ to arbitrary real $b \in \mathbb{R}$ on $[0, 1)$.

## Main declarations

* `Real.incompleteBetaIntegral`, `Real.incompleteBetaIntegral_def`,
  `Real.incompleteBetaIntegral_zero`, `Real.incompleteBetaIntegral_eq_incompleteBeta`,
  `Real.incompleteBetaIntegral_one`: definition and agreement with `Real.incompleteBeta` and
  `ProbabilityTheory.beta` when $b > 0$.
* `Real.intervalIntegrable_rpow_mul_one_sub_rpow_of_lt_one`,
  `Real.hasDerivAt_incompleteBetaIntegral`, `Real.continuousOn_incompleteBetaIntegral`,
  `Real.incompleteBetaIntegral_nonneg`, `Real.incompleteBetaIntegral_pos`: local integrability,
  continuity on $[0, 1)$, nonnegativity, strict positivity on $(0, 1)$, and Fundamental Theorem of
  Calculus differentiation for arbitrary $b \in \mathbb{R}$.
* `Real.intervalIntegrable_rpow_mul_one_add_div_rpow_sub_one`,
  `Real.intervalIntegral_rpow_mul_one_add_div_rpow_sub_one`: exact finite antiderivative formula
  for $x^k \bigl((1 + b^p / x^p)^{1 - \gamma} - 1\bigr)$ on $[0, r]$ in terms of
  `Real.incompleteBetaIntegral` with second parameter $-(k + 1) / p$.
* `Real.integrableOn_rpow_mul_one_add_div_rpow_sub_one`,
  `Real.integral_rpow_mul_one_add_div_rpow_sub_one`,
  `Real.not_integrableOn_rpow_mul_one_add_div_rpow_sub_one_of_le`,
  `Real.integrableOn_rpow_mul_one_add_div_rpow_sub_one_iff`: improper Beta integration-by-parts
  evaluation on $(0, \infty)$ together with the sharp integrability threshold
  $k + 1 < p$ and $1 - (k + 1)/p < \gamma$ for $\gamma \ne 1$.
-/

public section

noncomputable section

namespace Real

open Filter MeasureTheory ProbabilityTheory Set Topology

/-! ### Unregularized Lower Incomplete Beta Integral -/

/-- The unregularized lower incomplete beta integral
$\int_0^z t^{a - 1} (1 - t)^{b - 1}\,dt$. Unlike `Real.incompleteBeta`, this definition works
for arbitrary real $b \in \mathbb{R}$ (including $b \le 0$) on $z \in [0, 1)$. -/
def incompleteBetaIntegral (a b z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, t ^ (a - 1) * (1 - t) ^ (b - 1)

/-- Definitional unfolding of `Real.incompleteBetaIntegral`. -/
theorem incompleteBetaIntegral_def (a b z : ℝ) :
    incompleteBetaIntegral a b z = ∫ t in (0 : ℝ)..z, t ^ (a - 1) * (1 - t) ^ (b - 1) := by rfl

/-- At $z = 0$, `Real.incompleteBetaIntegral a b 0 = 0` for all $a, b \in \mathbb{R}$. -/
@[simp, grind =]
theorem incompleteBetaIntegral_zero (a b : ℝ) : incompleteBetaIntegral a b 0 = 0 := by
  rw [incompleteBetaIntegral_def, intervalIntegral.integral_same]

/-- Agreement with `Real.incompleteBeta` when $a > 0$, $b > 0$, and $z \in [0, 1]$. -/
theorem incompleteBetaIntegral_eq_incompleteBeta {a b z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    incompleteBetaIntegral a b z = incompleteBeta a b z := by
  rw [incompleteBetaIntegral_def, incompleteBeta_eq_intervalIntegral ha hb hz]

/-- At $z = 1$, for $a > 0$ and $b > 0$,
`Real.incompleteBetaIntegral a b 1 = ProbabilityTheory.beta a b`. -/
theorem incompleteBetaIntegral_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    incompleteBetaIntegral a b 1 = ProbabilityTheory.beta a b := by
  rw [incompleteBetaIntegral_eq_incompleteBeta ha hb ⟨zero_le_one, le_rfl⟩,
    incompleteBeta_one ha.le hb]

/-! ### Integrability, Continuity, Positivity, and Derivative on `[0, 1)` -/

/-- Interval integrability of the beta integrand $t^{a - 1} (1 - t)^{b - 1}$ on $[0, z]$ for
$a > 0$, arbitrary $b \in \mathbb{R}$, and $0 \le z < 1$. -/
theorem intervalIntegrable_rpow_mul_one_sub_rpow_of_lt_one {a z : ℝ} (ha : 0 < a) (b : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) volume 0 z := by
  refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
  refine (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ Or.inl ?_
  rw [Set.uIcc_of_le hz0] at ht
  exact sub_ne_zero.mpr (ht.2.trans_lt hz1).ne'

/-- Fundamental Theorem of Calculus derivative of `Real.incompleteBetaIntegral a b` on $(0, 1)$
for $a > 0$ and arbitrary $b \in \mathbb{R}$. -/
theorem hasDerivAt_incompleteBetaIntegral {a z : ℝ} (ha : 0 < a) (b : ℝ) (hz0 : 0 < z)
    (hz1 : z < 1) :
    HasDerivAt (incompleteBetaIntegral a b) (z ^ (a - 1) * (1 - z) ^ (b - 1)) z := by
  have hII := intervalIntegrable_rpow_mul_one_sub_rpow_of_lt_one ha b hz0.le hz1
  have hmble : Measurable fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1) := by fun_prop
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) z :=
    (Real.continuousAt_rpow_const z (a - 1) (Or.inl hz0.ne')).mul
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_ne_zero.mpr hz1.ne')))
  have hderiv := intervalIntegral.integral_hasDerivAt_right hII
    hmble.stronglyMeasurable.stronglyMeasurableAtFilter hcont
  simpa only [show incompleteBetaIntegral a b =
    fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) from
      funext (incompleteBetaIntegral_def a b)] using hderiv

/-- Continuity of `Real.incompleteBetaIntegral a b` on $[0, 1)$ for $a > 0$ and arbitrary
$b \in \mathbb{R}$. -/
theorem continuousOn_incompleteBetaIntegral {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ContinuousOn (incompleteBetaIntegral a b) (Set.Ico 0 1) := by
  intro z hz
  let c : ℝ := (z + 1) / 2
  have hzc : z < c := by dsimp [c]; linarith [hz.2]
  have hc0 : 0 ≤ c := by dsimp [c]; linarith [hz.1]
  have hc1 : c < 1 := by dsimp [c]; linarith [hz.2]
  have hII := intervalIntegrable_rpow_mul_one_sub_rpow_of_lt_one ha b hc0 hc1
  have hcont_c : ContinuousOn (incompleteBetaIntegral a b) (Set.Icc 0 c) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hII left_mem_uIcc
    rw [Set.uIcc_of_le hc0] at hp
    simpa only [show incompleteBetaIntegral a b =
      fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1) from
        funext (incompleteBetaIntegral_def a b)] using hp
  have hnhds : Set.Icc (0 : ℝ) c ∈ 𝓝[Set.Ico 0 1] z := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio c, isOpen_Iio, hzc, ?_⟩
    rintro x ⟨hx_iio, hx_ico⟩
    exact ⟨hx_ico.1, hx_iio.le⟩
  exact (hcont_c z ⟨hz.1, hzc.le⟩).mono_left (le_inf inf_le_left (le_principal_iff.mpr hnhds))

/-- Strict positivity of `Real.incompleteBetaIntegral a b z` for $a > 0$, arbitrary
$b \in \mathbb{R}$, and $0 < z < 1$. -/
theorem incompleteBetaIntegral_pos {a z : ℝ} (ha : 0 < a) (b : ℝ) (hz0 : 0 < z)
    (hz1 : z < 1) : 0 < incompleteBetaIntegral a b z := by
  have hmono : StrictMonoOn (incompleteBetaIntegral a b) (Set.Icc 0 z) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 z) ?_ fun t ht ↦ ?_
    · exact (continuousOn_incompleteBetaIntegral ha b).mono (Set.Icc_subset_Ico_right hz1)
    · rw [interior_Icc] at ht
      rw [(hasDerivAt_incompleteBetaIntegral ha b ht.1 (ht.2.trans hz1)).deriv]
      exact mul_pos (Real.rpow_pos_of_pos ht.1 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr (ht.2.trans hz1)) _)
  simpa [incompleteBetaIntegral_zero] using hmono ⟨le_rfl, hz0.le⟩ ⟨hz0.le, le_rfl⟩ hz0

/-- Nonnegativity of `Real.incompleteBetaIntegral a b z` for $a > 0$, arbitrary $b \in \mathbb{R}$,
and $0 \le z < 1$. -/
theorem incompleteBetaIntegral_nonneg {a z : ℝ} (ha : 0 < a) (b : ℝ) (hz0 : 0 ≤ z)
    (hz1 : z < 1) : 0 ≤ incompleteBetaIntegral a b z := by
  rcases hz0.eq_or_lt with rfl | hz_pos
  · simp
  · exact (incompleteBetaIntegral_pos ha b hz_pos hz1).le

/-! ### Power-Rational Finite Antiderivative Formula -/

private lemma rpow_mul_one_add_div_rpow_eq {k p b α x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    x ^ k * (1 + b ^ p / x ^ p) ^ α = x ^ (k - p * α) * (x ^ p + b ^ p) ^ α := by
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hsum : 0 < x ^ p + b ^ p := add_pos hxp (Real.rpow_pos_of_pos hb p)
  have h1 : 1 + b ^ p / x ^ p = (x ^ p + b ^ p) / x ^ p := by field_simp
  rw [h1, Real.div_rpow hsum.le hxp.le, ← Real.rpow_mul hx.le]
  calc
    x ^ k * ((x ^ p + b ^ p) ^ α / x ^ (p * α))
        = (x ^ k * x ^ (-(p * α))) * (x ^ p + b ^ p) ^ α := by
          rw [div_eq_mul_inv, Real.rpow_neg hx.le]; ring
    _ = x ^ (k - p * α) * (x ^ p + b ^ p) ^ α := by
        rw [← Real.rpow_add hx, sub_eq_add_neg]

private lemma rpow_mul_div_rpow_eq {k p b x : ℝ} (hx : 0 < x) :
    x ^ k * (b ^ p / x ^ p) = b ^ p * x ^ (k - p) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_left_comm, ← Real.rpow_add hx, ← sub_eq_add_neg]

private lemma hasDerivAt_rpow_add_one_div {k x : ℝ} (hx : x ≠ 0) (hk1 : k + 1 ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / (k + 1)) (x ^ k) x := by
  refine ((Real.hasDerivAt_rpow_const (p := k + 1) (Or.inl hx)).div_const (k + 1)).congr_deriv ?_
  field_simp; simp only [add_sub_cancel_right]

private lemma rpow_mul_one_add_div_rpow_sub_one_eq {k p b γ x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1) =
      x ^ (k + p * (γ - 1)) * (x ^ p + b ^ p) ^ (1 - γ) - x ^ k := by
  calc
    x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)
        = x ^ k * (1 + b ^ p / x ^ p) ^ (1 - γ) - x ^ k := by ring
    _ = x ^ (k - p * (1 - γ)) * (x ^ p + b ^ p) ^ (1 - γ) - x ^ k := by
        rw [rpow_mul_one_add_div_rpow_eq hb hx]
    _ = x ^ (k + p * (γ - 1)) * (x ^ p + b ^ p) ^ (1 - γ) - x ^ k := by congr 3; ring

private lemma neg_one_lt_add_mul_sub_one {k p γ : ℝ} (hp : 0 < p) (hγ : 1 - (k + 1) / p < γ) :
    -1 < k + p * (γ - 1) := by
  have h1 : -(k + 1) / p < γ - 1 := by rw [neg_div]; linarith
  have h2 : -(k + 1) < (γ - 1) * p := (div_lt_iff₀ hp).mp h1
  linarith [mul_comm (γ - 1) p]

/-- Interval integrability of $x^k \bigl((1 + b^p / x^p)^{1 - \gamma} - 1\bigr)$ on $[0, r]$
for $-1 < k$, $0 < p$, $0 < b$, $1 - (k + 1)/p < \gamma$, and $0 \le r$. -/
theorem intervalIntegrable_rpow_mul_one_add_div_rpow_sub_one {k p b γ r : ℝ} (hk : -1 < k)
    (hp : 0 < p) (hb : 0 < b) (hγ : 1 - (k + 1) / p < γ) (hr : 0 ≤ r) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)) volume 0 r := by
  have hexp : -1 < k + p * (γ - 1) := neg_one_lt_add_mul_sub_one hp hγ
  have hterm1 : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (k + p * (γ - 1)) * (x ^ p + b ^ p) ^ (1 - γ)) volume 0 r := by
    refine (intervalIntegral.intervalIntegrable_rpow' hexp).mul_continuousOn ?_
    refine ContinuousOn.rpow_const
      ((Real.continuous_rpow_const hp.le).add continuous_const).continuousOn fun x hx ↦ Or.inl ?_
    rw [Set.uIcc_of_le hr] at hx
    exact (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hx.1 p) (Real.rpow_pos_of_pos hb p)).ne'
  refine (hterm1.sub (intervalIntegral.intervalIntegrable_rpow' hk)).congr fun x hx ↦ ?_
  rw [Set.uIoc_of_le hr] at hx
  exact (rpow_mul_one_add_div_rpow_sub_one_eq hb hx.1).symm

/-- Exact finite antiderivative formula for $x^k \bigl((1 + b^p / x^p)^{1 - \gamma} - 1\bigr)$
on $[0, r]$ in terms of `Real.incompleteBetaIntegral`. -/
theorem intervalIntegral_rpow_mul_one_add_div_rpow_sub_one {k p b γ r : ℝ} (hk : -1 < k)
    (hp : 0 < p) (hb : 0 < b) (hγ : 1 - (k + 1) / p < γ) (hr : 0 ≤ r) :
    ∫ x in (0 : ℝ)..r, x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1) =
      (b ^ (k + 1) / p) *
          incompleteBetaIntegral (γ - 1 + (k + 1) / p) (-(k + 1) / p) (r ^ p / (r ^ p + b ^ p)) -
        r ^ (k + 1) / (k + 1) := by
  let a : ℝ := γ - 1 + (k + 1) / p
  let c : ℝ := -(k + 1) / p
  let u : ℝ → ℝ := fun x ↦ x ^ p / (x ^ p + b ^ p)
  let F : ℝ → ℝ := fun x ↦ (b ^ (k + 1) / p) * incompleteBetaIntegral a c (u x) -
    x ^ (k + 1) / (k + 1)
  have ha : 0 < a := by dsimp [a]; linarith
  have hk1 : 0 < k + 1 := by linarith
  have hu_cont : ContinuousOn u (Set.Icc 0 r) :=
    ContinuousOn.div (Real.continuous_rpow_const hp.le).continuousOn
      ((Real.continuous_rpow_const hp.le).add continuous_const).continuousOn fun x hx ↦
        (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hx.1 p) (Real.rpow_pos_of_pos hb p)).ne'
  have hu_mem : ∀ x ∈ Set.Icc (0 : ℝ) r, u x ∈ Set.Ico (0 : ℝ) 1 := fun x hx ↦ by
    have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx.1 p
    have hden : 0 < x ^ p + b ^ p := add_pos_of_nonneg_of_pos hxp (Real.rpow_pos_of_pos hb p)
    exact ⟨div_nonneg hxp hden.le, (div_lt_one hden).mpr (by linarith [Real.rpow_pos_of_pos hb p])⟩
  have hF_cont : ContinuousOn F (Set.Icc 0 r) :=
    (continuousOn_const.mul ((continuousOn_incompleteBetaIntegral ha c).comp hu_cont hu_mem)).sub
      ((Real.continuous_rpow_const hk1.le).div_const (k + 1)).continuousOn
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) r,
      HasDerivAt F (x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
    have hbp : 0 < b ^ p := Real.rpow_pos_of_pos hb p
    have hden : 0 < x ^ p + b ^ p := add_pos hxp hbp
    have h_xp : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h_u : HasDerivAt u (p * b ^ p * x ^ (p - 1) / (x ^ p + b ^ p) ^ 2) x :=
      (h_xp.div (h_xp.add_const (b ^ p)) hden.ne').congr_deriv (by ring)
    have h_beta := (hasDerivAt_incompleteBetaIntegral ha c (div_pos hxp hden)
      ((div_lt_one hden).mpr (by linarith))).comp x h_u
    refine ((h_beta.const_mul (b ^ (k + 1) / p)).sub
      (hasDerivAt_rpow_add_one_div hx0.ne' hk1.ne')).congr_deriv ?_
    have h1u : 1 - u x = b ^ p / (x ^ p + b ^ p) := by dsimp [u]; field_simp; ring
    have h_ua : u x ^ (a - 1) = (x ^ p) ^ (a - 1) * (x ^ p + b ^ p) ^ (-(a - 1)) := by
      dsimp [u]; rw [Real.div_rpow hxp.le hden.le, div_eq_mul_inv, Real.rpow_neg hden.le]
    have h_uc : (1 - u x) ^ (c - 1) = (b ^ p) ^ (c - 1) * (x ^ p + b ^ p) ^ (-(c - 1)) := by
      rw [h1u, Real.div_rpow hbp.le hden.le, div_eq_mul_inv, Real.rpow_neg hden.le]
    have hD_pow :
        (x ^ p + b ^ p) ^ (-(a - 1)) * (x ^ p + b ^ p) ^ (-(c - 1)) / (x ^ p + b ^ p) ^ 2 =
          (x ^ p + b ^ p) ^ (1 - γ) := by
      rw [← Real.rpow_add hden, ← Real.rpow_natCast (x ^ p + b ^ p) 2,
        div_eq_mul_inv, ← Real.rpow_neg hden.le, ← Real.rpow_add hden]
      congr 1; dsimp [a, c]; ring
    have hb_pow : b ^ (k + 1) * (b ^ p) ^ (c - 1) * b ^ p = 1 := by
      rw [← Real.rpow_mul hb.le, ← Real.rpow_add hb, ← Real.rpow_add hb,
        show k + 1 + p * (c - 1) + p = 0 by dsimp [c]; field_simp [hp.ne']; ring, Real.rpow_zero]
    have hx_pow : (x ^ p) ^ (a - 1) * x ^ (p - 1) = x ^ (k + p * (γ - 1)) := by
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1; dsimp [a]; field_simp [hp.ne']; ring
    have hterm1 : (b ^ (k + 1) / p) * ((u x ^ (a - 1) * (1 - u x) ^ (c - 1)) *
        (p * b ^ p * x ^ (p - 1) / (x ^ p + b ^ p) ^ 2)) =
          x ^ (k + p * (γ - 1)) * (x ^ p + b ^ p) ^ (1 - γ) := by
      rw [h_ua, h_uc]
      calc
        (b ^ (k + 1) / p) * (((x ^ p) ^ (a - 1) * (x ^ p + b ^ p) ^ (-(a - 1)) *
            ((b ^ p) ^ (c - 1) * (x ^ p + b ^ p) ^ (-(c - 1)))) *
              (p * b ^ p * x ^ (p - 1) / (x ^ p + b ^ p) ^ 2))
            = (p / p) * (b ^ (k + 1) * (b ^ p) ^ (c - 1) * b ^ p) *
                ((x ^ p) ^ (a - 1) * x ^ (p - 1)) *
                ((x ^ p + b ^ p) ^ (-(a - 1)) * (x ^ p + b ^ p) ^ (-(c - 1)) /
                  (x ^ p + b ^ p) ^ 2) := by ring
        _ = x ^ (k + p * (γ - 1)) * (x ^ p + b ^ p) ^ (1 - γ) := by
            rw [div_self hp.ne', one_mul, hb_pow, one_mul, hx_pow, hD_pow]
    rw [hterm1, ← rpow_mul_one_add_div_rpow_sub_one_eq hb hx0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hF_cont hF_deriv
    (intervalIntegrable_rpow_mul_one_add_div_rpow_sub_one hk hp hb hγ hr)]
  have hF0 : F 0 = 0 := by
    dsimp [F, u]; rw [Real.zero_rpow hp.ne', zero_div, incompleteBetaIntegral_zero, mul_zero,
      Real.zero_rpow hk1.ne', zero_div, sub_zero]
  rw [hF0, sub_zero]

/-! ### Improper Beta IBP on `(0, ∞)` and Sharp Divergence Criteria -/

private lemma one_add_rpow_sub_one_bounds (α : ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |α| * min 1 ((2 : ℝ) ^ (α - 1)) * y ≤ |(1 + y) ^ α - 1| ∧
      |(1 + y) ^ α - 1| ≤ |α| * max 1 ((2 : ℝ) ^ (α - 1)) * y := by
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ α) (Set.Icc 0 y) :=
    ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
      fun s hs ↦ Or.inl (by linarith [hs.1])
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) y,
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ α) (α * (1 + s) ^ (α - 1)) s := fun s hs ↦ by
    have h_add : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := (hasDerivAt_id s).const_add 1
    refine ((Real.hasDerivAt_rpow_const (p := α) (Or.inl (by linarith [hs.1]))).comp s
      h_add).congr_deriv (by ring)
  obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (1 + t) ^ α)
    (fun t : ℝ ↦ α * (1 + t) ^ (α - 1)) hy_pos hcont hderiv
  simp only [add_zero, Real.one_rpow, sub_zero] at hs_eq
  have hdiff : (1 + y) ^ α - 1 = α * (1 + s) ^ (α - 1) * y := by
    rw [hs_eq, div_mul_cancel₀ _ hy_pos.ne']
  have hpow_pos : 0 < (1 + s) ^ (α - 1) := Real.rpow_pos_of_pos (by linarith [hs.1]) _
  have h_abs : |(1 + y) ^ α - 1| = |α| * (1 + s) ^ (α - 1) * y := by
    rw [hdiff, abs_mul, abs_mul, abs_of_pos hpow_pos, abs_of_pos hy_pos]
  have hs_lo : (1 : ℝ) ≤ 1 + s := by linarith [hs.1]
  have hs_hi : (1 : ℝ) + s ≤ 2 := by linarith [hs.2, hy1]
  have hmin : min 1 ((2 : ℝ) ^ (α - 1)) ≤ (1 + s) ^ (α - 1) := by
    rcases le_total 0 (α - 1) with hα | hα
    · exact le_trans (min_le_left _ _) (Real.one_le_rpow hs_lo hα)
    · exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos (by linarith) hs_hi hα)
  have hmax : (1 + s) ^ (α - 1) ≤ max 1 ((2 : ℝ) ^ (α - 1)) := by
    rcases le_total 0 (α - 1) with hα | hα
    · exact le_trans (Real.rpow_le_rpow (by linarith) hs_hi hα) (le_max_right _ _)
    · have h1 := Real.rpow_le_rpow_of_nonpos one_pos hs_lo hα
      rw [Real.one_rpow] at h1
      exact le_trans h1 (le_max_left _ _)
  rw [h_abs]
  constructor <;> gcongr

private lemma abs_rpow_mul_one_add_div_rpow_sub_one_le {k p b γ x : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hx : b ≤ x) :
    |x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)| ≤
      (|1 - γ| * max 1 ((2 : ℝ) ^ (-γ)) * b ^ p) * x ^ (k - p) := by
  have hx0 : 0 < x := lt_of_lt_of_le hb hx
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have hbd := (one_add_rpow_sub_one_bounds (1 - γ)
    (div_nonneg (Real.rpow_nonneg hb.le p) hxp.le)
    ((div_le_one hxp).mpr (Real.rpow_le_rpow hb.le hx hp.le))).2
  rw [show (1 - γ) - 1 = -γ by ring] at hbd
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 k)]
  calc
    x ^ k * |(1 + b ^ p / x ^ p) ^ (1 - γ) - 1|
        ≤ x ^ k * (|1 - γ| * max 1 ((2 : ℝ) ^ (-γ)) * (b ^ p / x ^ p)) :=
          mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hx0.le k)
    _ = (|1 - γ| * max 1 ((2 : ℝ) ^ (-γ))) * (x ^ k * (b ^ p / x ^ p)) := by ring
    _ = (|1 - γ| * max 1 ((2 : ℝ) ^ (-γ)) * b ^ p) * x ^ (k - p) := by
        rw [rpow_mul_div_rpow_eq hx0]; ring

/-- Integrability of $x^k \bigl((1 + b^p / x^p)^{1 - \gamma} - 1\bigr)$ on $(0, \infty)$ for
$-1 < k$, $0 < p$, $k + 1 < p$, $0 < b$, and $1 - (k + 1)/p < \gamma$. -/
theorem integrableOn_rpow_mul_one_add_div_rpow_sub_one {k p b γ : ℝ} (hk : -1 < k) (hp : 0 < p)
    (hkp : k + 1 < p) (hb : 0 < b) (hγ : 1 - (k + 1) / p < γ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)) (Set.Ioi 0) := by
  have h_loc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
    (intervalIntegrable_rpow_mul_one_add_div_rpow_sub_one hk hp hb hγ hb.le)
  have h_tail : IntegrableOn (fun x : ℝ ↦ x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1))
      (Set.Ioi b) := by
    refine (((integrableOn_Ioi_rpow_iff (s := k - p) hb).mpr (by linarith)).const_mul
      (|1 - γ| * max 1 ((2 : ℝ) ^ (-γ)) * b ^ p)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs]
    exact abs_rpow_mul_one_add_div_rpow_sub_one_le hp hb (le_of_lt hx)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hb.le]
  exact h_loc.union h_tail

private lemma integrableOn_rpow_mul_one_add_div_rpow_neg {k p b γ : ℝ} (hp : 0 < p)
    (hkp : k + 1 < p) (hb : 0 < b) (hγ : 1 - (k + 1) / p < γ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (k - p) * (1 + b ^ p / x ^ p) ^ (-γ)) (Set.Ioi 0) := by
  have h_loc : IntegrableOn (fun x : ℝ ↦ x ^ (k - p) * (1 + b ^ p / x ^ p) ^ (-γ))
      (Set.Ioc 0 b) := by
    have hI : IntervalIntegrable
        (fun x : ℝ ↦ x ^ (k + p * (γ - 1)) * (x ^ p + b ^ p) ^ (-γ)) volume 0 b := by
      refine (intervalIntegral.intervalIntegrable_rpow'
        (neg_one_lt_add_mul_sub_one hp hγ)).mul_continuousOn ?_
      refine ContinuousOn.rpow_const
        ((Real.continuous_rpow_const hp.le).add continuous_const).continuousOn fun x hx ↦ Or.inl ?_
      rw [Set.uIcc_of_le hb.le] at hx
      exact (add_pos_of_nonneg_of_pos (Real.rpow_nonneg hx.1 p) (Real.rpow_pos_of_pos hb p)).ne'
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp hI).congr_fun ?_
      measurableSet_Ioc
    intro x hx; dsimp only
    rw [rpow_mul_one_add_div_rpow_eq hb hx.1, show k - p - p * (-γ) = k + p * (γ - 1) by ring]
  have h_tail : IntegrableOn (fun x : ℝ ↦ x ^ (k - p) * (1 + b ^ p / x ^ p) ^ (-γ))
      (Set.Ioi b) := by
    refine ((integrableOn_Ioi_rpow_iff (s := k - p) hb).mpr (by linarith)).const_mul
      (max 1 ((2 : ℝ) ^ (-γ))) |>.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := lt_trans hb hx
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
    have hy0 : 0 ≤ b ^ p / x ^ p := div_nonneg (Real.rpow_nonneg hb.le p) hxp.le
    have hy1 : b ^ p / x ^ p ≤ 1 :=
      (div_le_one hxp).mpr (Real.rpow_le_rpow hb.le (le_of_lt hx) hp.le)
    have hpow_le : (1 + b ^ p / x ^ p) ^ (-γ) ≤ max 1 ((2 : ℝ) ^ (-γ)) := by
      rcases le_total 0 (-γ) with hng | hng
      · exact le_trans (Real.rpow_le_rpow (by linarith) (by linarith) hng) (le_max_right _ _)
      · have h1 := Real.rpow_le_rpow_of_nonpos one_pos (by linarith : 1 ≤ 1 + b ^ p / x ^ p) hng
        rw [Real.one_rpow] at h1; exact le_trans h1 (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith) _), mul_comm (max _ _)]
    exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hx0.le _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hb.le]
  exact h_loc.union h_tail

private lemma integral_rpow_mul_one_add_div_rpow_neg {k p b γ : ℝ} (hp : 0 < p) (hkp : k + 1 < p)
    (hb : 0 < b) (hγ : 1 - (k + 1) / p < γ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (k - p) * (1 + b ^ p / x ^ p) ^ (-γ) =
      (b ^ (k - p + 1) / p) *
        ProbabilityTheory.beta (1 - (k + 1) / p) (γ - 1 + (k + 1) / p) := by
  let a : ℝ := γ - 1 + (k + 1) / p
  let c : ℝ := 1 - (k + 1) / p
  have ha : 0 < a := by dsimp [a]; linarith
  have hc : 0 < c := by dsimp [c]; rw [sub_pos, div_lt_one hp]; exact hkp
  have hscale := integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ x ^ (k - p) * (1 + b ^ p / x ^ p) ^ (-γ)) (0 : ℝ) hb
  rw [mul_zero, smul_eq_mul] at hscale
  have h_eq_scale : ∫ y in Set.Ioi (0 : ℝ),
        (b * y) ^ (k - p) * (1 + b ^ p / (b * y) ^ p) ^ (-γ) =
      b ^ (k - p) * ∫ y in Set.Ioi (0 : ℝ), y ^ (k - p + p * γ) * (1 + y ^ p) ^ (-γ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
    have h1 : 1 + b ^ p / (b * y) ^ p = (1 + y ^ p) / y ^ p := by
      rw [Real.mul_rpow hb.le hy.le]; field_simp; ring
    rw [Real.mul_rpow hb.le hy.le, h1, Real.div_rpow (by positivity) hyp.le,
      ← Real.rpow_mul hy.le, div_eq_mul_inv, ← Real.rpow_neg hy.le]
    have hy_pow : y ^ (k - p) * y ^ (-(p * (-γ))) = y ^ (k - p + p * γ) := by
      rw [← Real.rpow_add hy]; congr 1; ring
    calc
      b ^ (k - p) * y ^ (k - p) * ((1 + y ^ p) ^ (-γ) * y ^ (-(p * (-γ))))
          = b ^ (k - p) * ((y ^ (k - p) * y ^ (-(p * (-γ)))) * (1 + y ^ p) ^ (-γ)) := by ring
      _ = b ^ (k - p) * (y ^ (k - p + p * γ) * (1 + y ^ p) ^ (-γ)) := by rw [hy_pow]
  have hrpow_sub := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ (a - 1) * (1 + u) ^ (-(a + c))) hp
  rw [TauCeti.integral_rpow_mul_one_add_rpow ha hc] at hrpow_sub
  have h_eq_rpow : ∫ y in Set.Ioi (0 : ℝ), y ^ (k - p + p * γ) * (1 + y ^ p) ^ (-γ) =
      p⁻¹ * ProbabilityTheory.beta a c := by
    rw [← hrpow_sub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hpow : y ^ (p - 1) * (y ^ p) ^ (a - 1) = y ^ (k - p + p * γ) := by
      rw [← Real.rpow_mul hy.le, ← Real.rpow_add hy]
      congr 1; dsimp [a]; field_simp [hp.ne']; ring
    rw [smul_eq_mul, show -(a + c) = -γ by dsimp [a, c]; ring]
    calc
      y ^ (k - p + p * γ) * (1 + y ^ p) ^ (-γ)
          = (p⁻¹ * p) * (y ^ (p - 1) * (y ^ p) ^ (a - 1)) * (1 + y ^ p) ^ (-γ) := by
            rw [inv_mul_cancel₀ hp.ne', one_mul, hpow]
      _ = p⁻¹ * (p * y ^ (p - 1) * ((y ^ p) ^ (a - 1) * (1 + y ^ p) ^ (-γ))) := by ring
  rw [show ∫ x in Set.Ioi (0 : ℝ), x ^ (k - p) * (1 + b ^ p / x ^ p) ^ (-γ) =
      b * ∫ y in Set.Ioi (0 : ℝ), (b * y) ^ (k - p) * (1 + b ^ p / (b * y) ^ p) ^ (-γ) from by
        rw [hscale, mul_inv_cancel_left₀ hb.ne'],
    h_eq_scale, h_eq_rpow, ProbabilityTheory.beta_comm a c]
  have hb_eq : b * b ^ (k - p) = b ^ (k - p + 1) := by
    nth_rw 1 [← Real.rpow_one b]; rw [← Real.rpow_add hb]; congr 1; ring
  rw [← mul_assoc, ← mul_assoc, hb_eq, ← div_eq_mul_inv]

/-- General improper Beta integration-by-parts formula on $(0, \infty)$: for $-1 < k$, $0 < p$,
$k + 1 < p$, $0 < b$, and $1 - (k + 1)/p < \gamma$,
$$\int_0^\infty x^k \Bigl(\bigl(1 + b^p / x^p\bigr)^{1 - \gamma} - 1\Bigr)\,dx
= \frac{b^{k + 1}(1 - \gamma)}{k + 1}\,
  \mathrm{B}\!\left(1 - \frac{k + 1}{p},\; \gamma - 1 + \frac{k + 1}{p}\right).$$ -/
theorem integral_rpow_mul_one_add_div_rpow_sub_one {k p b γ : ℝ} (hk : -1 < k) (hp : 0 < p)
    (hkp : k + 1 < p) (hb : 0 < b) (hγ : 1 - (k + 1) / p < γ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1) =
      (b ^ (k + 1) * (1 - γ) / (k + 1)) *
        ProbabilityTheory.beta (1 - (k + 1) / p) (γ - 1 + (k + 1) / p) := by
  let G : ℝ → ℝ := fun x ↦
    (x ^ (k + 1 + p * (γ - 1)) * (x ^ p + b ^ p) ^ (1 - γ) - x ^ (k + 1)) / (k + 1)
  let c₀ : ℝ := p * b ^ p * (1 - γ) / (k + 1)
  let f : ℝ → ℝ := fun x ↦ x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)
  let g : ℝ → ℝ := fun x ↦ x ^ (k - p) * (1 + b ^ p / x ^ p) ^ (-γ)
  have hk1 : 0 < k + 1 := by linarith
  have hexp1 : 0 < k + 1 + p * (γ - 1) := by have := neg_one_lt_add_mul_sub_one hp hγ; linarith
  have hG_cont : ContinuousWithinAt G (Set.Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    have h2 : ContinuousAt (fun x : ℝ ↦ (x ^ p + b ^ p) ^ (1 - γ)) 0 := by
      refine ContinuousAt.rpow_const ((Real.continuous_rpow_const hp.le).add
        continuous_const).continuousAt (Or.inl ?_)
      rw [Real.zero_rpow hp.ne', zero_add]; exact (Real.rpow_pos_of_pos hb p).ne'
    exact (((Real.continuous_rpow_const hexp1.le).continuousAt.mul h2).sub
      (Real.continuous_rpow_const hk1.le).continuousAt).div_const (k + 1)
  have hG_eq : ∀ x ∈ Set.Ioi (0 : ℝ), G x = (x ^ (k + 1) / (k + 1)) *
      ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1) := fun x hx ↦ by
    dsimp [G]; rw [← rpow_mul_one_add_div_rpow_sub_one_eq hb hx]; ring
  have hG_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt G (f x - c₀ * g x) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hbase : 0 < 1 + b ^ p / x ^ p :=
      add_pos zero_lt_one (div_pos (Real.rpow_pos_of_pos hb p) (Real.rpow_pos_of_pos hx0 p))
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 + b ^ p / s ^ p) ^ (1 - γ) - 1)
        ((1 - γ) * (1 + b ^ p / x ^ p) ^ (-γ) * (b ^ p * (-p * x ^ (-p - 1)))) x := by
      have hd_inner := ((Real.hasDerivAt_rpow_const (p := -p) (Or.inl hx0.ne')).const_mul
        (b ^ p)).const_add 1
      have hpos1 : 1 + b ^ p * x ^ (-p) ≠ 0 := by
        rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv]; exact hbase.ne'
      have hd_outer := ((Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hpos1)).comp x
        hd_inner).sub_const 1
      refine (hd_outer.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds hx0] with s (hs : 0 < s)
        dsimp only [Function.comp_def]; rw [Real.rpow_neg hs.le, ← div_eq_mul_inv]
      · rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, show (1 - γ) - 1 = -γ by ring]
    have hcongr := ((hasDerivAt_rpow_add_one_div hx0.ne' hk1.ne').mul hd2).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx0] with s hs; exact hG_eq s hs)
    refine hcongr.congr_deriv ?_
    have hxp_eq : x ^ (k + 1) * x ^ (-p - 1) = x ^ (k - p) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    calc
      x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1) + x ^ (k + 1) / (k + 1) *
          ((1 - γ) * (1 + b ^ p / x ^ p) ^ (-γ) * (b ^ p * (-p * x ^ (-p - 1))))
          = f x - (p * b ^ p * (1 - γ) / (k + 1)) *
              ((x ^ (k + 1) * x ^ (-p - 1)) * (1 + b ^ p / x ^ p) ^ (-γ)) := by dsimp [f]; ring
      _ = f x - c₀ * g x := by rw [hxp_eq]
  have hf_int := integrableOn_rpow_mul_one_add_div_rpow_sub_one hk hp hkp hb hγ
  have hg_int := integrableOn_rpow_mul_one_add_div_rpow_neg hp hkp hb hγ
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have h_pow_lim : Tendsto (fun x : ℝ ↦ x ^ (k + 1 - p)) atTop (𝓝 0) := by
      simpa only [show -(p - (k + 1)) = k + 1 - p by ring] using
        tendsto_rpow_neg_atTop (by linarith : 0 < p - (k + 1))
    have h_lim_rhs : Tendsto (fun x : ℝ ↦
        (|1 - γ| * max 1 ((2 : ℝ) ^ (-γ)) * b ^ p / (k + 1)) * x ^ (k + 1 - p)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        h_pow_lim.const_mul (|1 - γ| * max 1 ((2 : ℝ) ^ (-γ)) * b ^ p / (k + 1))
    refine squeeze_zero_norm' ?_ h_lim_rhs
    filter_upwards [eventually_ge_atTop b] with x hx
    rw [hG_eq x (lt_of_lt_of_le hb hx), div_mul_eq_mul_div, Real.norm_eq_abs, abs_div,
      abs_of_pos hk1]
    have hbd := abs_rpow_mul_one_add_div_rpow_sub_one_le (k := k + 1) (γ := γ) hp hb hx
    calc
      |x ^ (k + 1) * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)| / (k + 1)
          ≤ (|1 - γ| * max 1 ((2 : ℝ) ^ (-γ)) * b ^ p * x ^ (k + 1 - p)) / (k + 1) :=
            div_le_div_of_nonneg_right hbd hk1.le
      _ = (|1 - γ| * max 1 ((2 : ℝ) ^ (-γ)) * b ^ p / (k + 1)) * x ^ (k + 1 - p) := by ring
  have h_ibp := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv
    (hf_int.sub (hg_int.const_mul c₀)) hG_lim
  have hG0 : G 0 = 0 := by
    dsimp [G]; rw [Real.zero_rpow hexp1.ne', zero_mul, Real.zero_rpow hk1.ne', sub_self, zero_div]
  rw [hG0, sub_zero, integral_sub hf_int (hg_int.const_mul c₀), integral_const_mul] at h_ibp
  rw [show (fun x : ℝ ↦ x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)) = f from rfl,
    sub_eq_zero.mp h_ibp, integral_rpow_mul_one_add_div_rpow_neg hp hkp hb hγ]
  have hbp_eq : b ^ p * b ^ (k - p + 1) = b ^ (k + 1) := by
    rw [← Real.rpow_add hb]; congr 1; ring
  calc
    c₀ * ((b ^ (k - p + 1) / p) * ProbabilityTheory.beta (1 - (k + 1) / p) (γ - 1 + (k + 1) / p))
        = (p / p) * ((b ^ p * b ^ (k - p + 1)) * (1 - γ) / (k + 1)) *
            ProbabilityTheory.beta (1 - (k + 1) / p) (γ - 1 + (k + 1) / p) := by dsimp [c₀]; ring
    _ = (b ^ (k + 1) * (1 - γ) / (k + 1)) *
          ProbabilityTheory.beta (1 - (k + 1) / p) (γ - 1 + (k + 1) / p) := by
        rw [div_self hp.ne', one_mul, hbp_eq]

/-- Sharp failure of integrability on $(0, \infty)$ when either $\gamma \le 1 - (k + 1)/p$
(singularity at $0^+$) or $p \le k + 1$ with $\gamma \ne 1$ (slow decay at $\infty$). -/
theorem not_integrableOn_rpow_mul_one_add_div_rpow_sub_one_of_le {k p b γ : ℝ} (hk : -1 < k)
    (hp : 0 < p) (hb : 0 < b) (hle : γ ≤ 1 - (k + 1) / p ∨ (p ≤ k + 1 ∧ γ ≠ 1)) :
    ¬ IntegrableOn (fun x : ℝ ↦ x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)) (Set.Ioi 0) := by
  intro hint
  rcases hle with hγ | ⟨hpk, hγ1⟩
  · have h_loc := hint.mono_set (Set.Ioo_subset_Ioi_self (a := b))
    have h_xk := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := k) hb).mpr hk
    have h_sum : IntegrableOn
        (fun x : ℝ ↦ x ^ (k + p * (γ - 1)) * (x ^ p + b ^ p) ^ (1 - γ)) (Set.Ioo 0 b) := by
      refine (h_loc.add h_xk).congr_fun ?_ measurableSet_Ioo
      intro x hx; dsimp only [Pi.add_apply]; rw [rpow_mul_one_add_div_rpow_sub_one_eq hb hx.1]; ring
    have h1γ : 0 < 1 - γ := by have := div_pos (by linarith : 0 < k + 1) hp; linarith
    have h_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (k + p * (γ - 1))) (Set.Ioo 0 b) := by
      have hbp_pos : 0 < (b ^ p) ^ (1 - γ) := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hb p) _
      refine (h_sum.const_mul ((b ^ p) ^ (1 - γ))⁻¹).mono (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 < x := hx.1
      have hden : 0 < x ^ p + b ^ p :=
        add_pos (Real.rpow_pos_of_pos hx0 p) (Real.rpow_pos_of_pos hb p)
      have hle_base : (b ^ p) ^ (1 - γ) ≤ (x ^ p + b ^ p) ^ (1 - γ) :=
        Real.rpow_le_rpow (Real.rpow_pos_of_pos hb p).le
          (by linarith [Real.rpow_pos_of_pos hx0 p]) h1γ.le
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _), Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hbp_pos), le_inv_mul_iff₀ hbp_pos,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hden _)), mul_comm]
      exact mul_le_mul_of_nonneg_left hle_base (Real.rpow_nonneg hx0.le _)
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hb] at h_rpow
    have h2 : (γ - 1) * p ≤ -(k + 1) := (le_div_iff₀ hp).mp (by rw [neg_div]; linarith)
    linarith [mul_comm (γ - 1) p]
  · have h_tail := hint.mono_set (Set.Ioi_subset_Ioi hb.le)
    have hc_pos : 0 < |1 - γ| * min 1 ((2 : ℝ) ^ (-γ)) * b ^ p := by
      have h1 : 0 < |1 - γ| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hγ1))
      have h2 : 0 < min 1 ((2 : ℝ) ^ (-γ)) := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
      have h3 : 0 < b ^ p := Real.rpow_pos_of_pos hb p
      positivity
    have h_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (k - p)) (Set.Ioi b) := by
      refine (h_tail.const_mul (|1 - γ| * min 1 ((2 : ℝ) ^ (-γ)) * b ^ p)⁻¹).mono (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := lt_trans hb hx
      have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
      have hbd := (one_add_rpow_sub_one_bounds (1 - γ)
        (div_nonneg (Real.rpow_nonneg hb.le p) hxp.le)
        ((div_le_one hxp).mpr (Real.rpow_le_rpow hb.le (le_of_lt hx) hp.le))).1
      rw [show (1 - γ) - 1 = -γ by ring] at hbd
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _), Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hc_pos), le_inv_mul_iff₀ hc_pos, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hx0 k)]
      calc
        |1 - γ| * min 1 ((2 : ℝ) ^ (-γ)) * b ^ p * x ^ (k - p)
            = |1 - γ| * min 1 ((2 : ℝ) ^ (-γ)) * (x ^ k * (b ^ p / x ^ p)) := by
              rw [rpow_mul_div_rpow_eq hx0]; ring
        _ ≤ x ^ k * |(1 + b ^ p / x ^ p) ^ (1 - γ) - 1| := by
            have := mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hx0.le k); linarith
    rw [integrableOn_Ioi_rpow_iff hb] at h_rpow
    linarith

/-- Sharp integrability characterization on $(0, \infty)$ for $\gamma \ne 1$:
`x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)` is integrable on $(0, \infty)$ if and only if
$k + 1 < p$ and $1 - (k + 1)/p < \gamma$. -/
theorem integrableOn_rpow_mul_one_add_div_rpow_sub_one_iff {k p b γ : ℝ} (hk : -1 < k)
    (hp : 0 < p) (hb : 0 < b) (hγ1 : γ ≠ 1) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * ((1 + b ^ p / x ^ p) ^ (1 - γ) - 1)) (Set.Ioi 0) ↔
      k + 1 < p ∧ 1 - (k + 1) / p < γ := by
  constructor
  · intro hint
    by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    refine not_integrableOn_rpow_mul_one_add_div_rpow_sub_one_of_le hk hp hb ?_ hint
    exact hnot.symm.imp_right fun hp' ↦ ⟨hp', hγ1⟩
  · rintro ⟨hkp, hγ⟩
    exact integrableOn_rpow_mul_one_add_div_rpow_sub_one hk hp hkp hb hγ

end Real
