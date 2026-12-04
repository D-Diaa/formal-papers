module

public import PaperLib.Analysis.DyadicTurbulence.UnforcedGalerkin

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.Monotone

/-!
# Invariant Nonlinear Damping Region and Supercritical Decay

This module formalizes the Barbato–Morandin–Romito nonlinear invariant damping region
(Barbato–Morandin–Romito 2011, *Nonlinearity* 24, 3083–3097, Section 2) for the unforced octave
dyadic shell system ($\lambda = 2$, $2 < \beta \le \frac{5}{2}$) with concrete rational barrier
parameters and exact Bernstein polynomial positivity certificates:

1. **Invariant barrier curves and supercritical exponent**: lower curve `DyadicModel.bmrLowerCurve`
   with $C^1$ derivative `DyadicModel.bmrLowerCurveDeriv`, affine upper line
   `DyadicModel.bmrUpperLine`, and supercritical decay exponent `DyadicModel.bmrExponent`
   satisfying $\alpha(\beta) - (\beta - 2) \ge \frac{1}{240} > 0$.
2. **Forward invariance for finite-dimensional Galerkin trajectories**: theorem
   `DyadicModel.bmr_invariant_region_galerkin` proving that rescaled shell variables initialized
   below $\frac{1}{10}$ at a positive time $t_0 \ge 0$ remain bounded by $1$ on $[t_0, \infty)$ for
   all sufficiently large Galerkin dimensions $N$.
3. **Instantaneous supercritical decay for a global Leray–Hopf limit**: theorem
   `DyadicModel.exists_bmr_supercritical_lerayHopfSolution` combining low-enstrophy time slices,
   Galerkin forward invariance, and global subsequential compactness to produce a nonnegative
   Leray–Hopf trajectory bounded by $C_\tau \, 2^{-\alpha(\beta)(n + 1)}$ on $[\tau / 2, \infty)$
   for every $\tau > 0$.

## Main declarations

* `DyadicModel.bmrLowerCurve`, `DyadicModel.bmrLowerCurveDeriv`, `DyadicModel.bmrUpperLine`
* `DyadicModel.bmrExponent`
* `DyadicModel.bmrLowerCurve_nonneg`, `DyadicModel.hasDerivAt_bmrLowerCurve`,
  `DyadicModel.continuous_bmrLowerCurve`
* `DyadicModel.bmrExponent_properties`
* `DyadicModel.bmr_invariant_region_galerkin`
* `DyadicModel.exists_bmr_supercritical_lerayHopfSolution`
-/

public section

namespace DyadicModel

open Set Filter Topology

/-! ### Barrier curves, $C^1$ regularity, and supercritical exponent bounds -/

/-- Lower $C^1$ barrier curve $h(x) = 0$ for $x \le \frac{1}{10}$ and
$h(x) = \frac{5}{8}\bigl(\frac{x - 1/10}{9/10}\bigr)^4$ for $x > \frac{1}{10}$. -/
@[expose]
noncomputable def bmrLowerCurve (x : ℝ) : ℝ :=
  if x ≤ 1 / 10 then 0 else (5 / 8 : ℝ) * ((x - 1 / 10) / (9 / 10)) ^ 4

/-- Unfolding formula for `bmrLowerCurve`. -/
theorem bmrLowerCurve_def (x : ℝ) :
    bmrLowerCurve x = if x ≤ 1 / 10 then 0 else (5 / 8 : ℝ) * ((x - 1 / 10) / (9 / 10)) ^ 4 :=
  rfl

/-- Classical derivative $h'(x) = 0$ for $x \le \frac{1}{10}$ and
$h'(x) = \frac{25}{9}\bigl(\frac{x - 1/10}{9/10}\bigr)^3$ for $x > \frac{1}{10}$ of
`bmrLowerCurve`. -/
@[expose]
noncomputable def bmrLowerCurveDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 / 10 then 0 else (25 / 9 : ℝ) * ((x - 1 / 10) / (9 / 10)) ^ 3

/-- Unfolding formula for `bmrLowerCurveDeriv`. -/
theorem bmrLowerCurveDeriv_def (x : ℝ) :
    bmrLowerCurveDeriv x =
      if x ≤ 1 / 10 then 0 else (25 / 9 : ℝ) * ((x - 1 / 10) / (9 / 10)) ^ 3 :=
  rfl

/-- Affine upper barrier line $g(x) = \frac{7}{20} x + \frac{13}{20}$. -/
@[expose]
noncomputable def bmrUpperLine (x : ℝ) : ℝ :=
  (7 / 20 : ℝ) * x + 13 / 20

/-- Unfolding formula for `bmrUpperLine`. -/
theorem bmrUpperLine_def (x : ℝ) : bmrUpperLine x = (7 / 20 : ℝ) * x + 13 / 20 :=
  rfl

/-- Supercritical damping decay exponent
$\alpha(\beta) = \frac{1}{3}(\beta - \frac{\log(79/40)}{\log 2})$. -/
@[expose]
noncomputable def bmrExponent (beta : ℝ) : ℝ :=
  (beta - Real.log (79 / 40) / Real.log 2) / 3

/-- Unfolding formula for `bmrExponent`. -/
@[simp]
theorem bmrExponent_def (beta : ℝ) :
    bmrExponent beta = (beta - Real.log (79 / 40) / Real.log 2) / 3 :=
  rfl

private noncomputable def bmrPolyQuartic (x : ℝ) : ℝ :=
  (5 / 8 : ℝ) * ((x - 1 / 10) / (9 / 10)) ^ 4

private noncomputable def bmrPolyQuarticDeriv (x : ℝ) : ℝ :=
  (25 / 9 : ℝ) * ((x - 1 / 10) / (9 / 10)) ^ 3

private lemma bmrLowerCurve_of_le {x : ℝ} (hx : x ≤ 1 / 10) : bmrLowerCurve x = 0 := by
  rw [bmrLowerCurve_def]
  split_ifs
  rfl

private lemma bmrLowerCurve_of_gt {x : ℝ} (hx : 1 / 10 < x) :
    bmrLowerCurve x = bmrPolyQuartic x := by
  rw [bmrLowerCurve_def, bmrPolyQuartic]
  split_ifs with h
  · exfalso; linarith
  · rfl

private lemma bmrLowerCurveDeriv_of_le {x : ℝ} (hx : x ≤ 1 / 10) : bmrLowerCurveDeriv x = 0 := by
  rw [bmrLowerCurveDeriv_def]
  split_ifs
  rfl

private lemma bmrLowerCurveDeriv_of_gt {x : ℝ} (hx : 1 / 10 < x) :
    bmrLowerCurveDeriv x = bmrPolyQuarticDeriv x := by
  rw [bmrLowerCurveDeriv_def, bmrPolyQuarticDeriv]
  split_ifs with h
  · exfalso; linarith
  · rfl

/-- Nonnegativity of `bmrLowerCurve` on $\mathbb{R}$. -/
theorem bmrLowerCurve_nonneg (x : ℝ) : 0 ≤ bmrLowerCurve x := by
  rw [bmrLowerCurve_def]
  split_ifs with hx
  · exact le_rfl
  · positivity

private lemma hasDerivAt_quartic_piece (x : ℝ) :
    HasDerivAt bmrPolyQuartic (bmrPolyQuarticDeriv x) x := by
  have hp : HasDerivAt (fun s : ℝ ↦ (6250 / 6561 : ℝ) * (s - 1 / 10) ^ 4)
      ((6250 / 6561 : ℝ) * (((4 : ℕ) : ℝ) * (x - 1 / 10) ^ (4 - 1) * 1)) x :=
    (((hasDerivAt_id x).sub_const (1 / 10 : ℝ)).pow 4).const_mul (6250 / 6561 : ℝ)
  have hd : (6250 / 6561 : ℝ) * (((4 : ℕ) : ℝ) * (x - 1 / 10) ^ (4 - 1) * 1) =
      bmrPolyQuarticDeriv x := by
    dsimp only [bmrPolyQuarticDeriv]; push_cast; ring
  rw [hd] at hp
  exact hp.congr_of_eventuallyEq (.of_forall fun s ↦ by dsimp only [bmrPolyQuartic]; ring)

/-- `bmrLowerCurve` is differentiable everywhere on $\mathbb{R}$ with derivative
`bmrLowerCurveDeriv`. -/
theorem hasDerivAt_bmrLowerCurve (x : ℝ) :
    HasDerivAt bmrLowerCurve (bmrLowerCurveDeriv x) x := by
  rcases lt_trichotomy x (1 / 10) with hlt | rfl | hgt
  · have hnhds : Iio (1 / 10 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hlt
    rw [bmrLowerCurveDeriv_of_le (le_of_lt hlt)]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with s hs
    exact bmrLowerCurve_of_le (le_of_lt hs)
  · rw [bmrLowerCurveDeriv_of_le le_rfl, hasDerivAt_iff_tendsto]
    have hzero : Tendsto (fun s : ℝ ↦ |s - 1 / 10| ^ 3) (𝓝 (1 / 10)) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ |s - 1 / 10| ^ 3) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).pow 3
      simpa using hc.tendsto (1 / 10)
    refine squeeze_zero (fun s ↦ by positivity) (fun s ↦ ?_) hzero
    rw [bmrLowerCurve_of_le le_rfl]
    simp only [sub_zero, smul_zero, Real.norm_eq_abs]
    by_cases hs : s ≤ 1 / 10
    · rw [bmrLowerCurve_of_le hs, abs_zero, mul_zero]
      positivity
    · have hgt_s : 1 / 10 < s := lt_of_not_ge hs
      rw [bmrLowerCurve_of_gt hgt_s]
      have hpos : 0 < s - 1 / 10 := by linarith
      have habs_s : |s - 1 / 10| = s - 1 / 10 := abs_of_pos hpos
      have hval : |bmrPolyQuartic s| = (6250 / 6561 : ℝ) * (s - 1 / 10) ^ 4 := by
        dsimp only [bmrPolyQuartic]
        rw [abs_of_nonneg (by positivity)]
        ring
      rw [habs_s, hval]
      have hne : s - 1 / 10 ≠ 0 := ne_of_gt hpos
      have heq : (s - 1 / 10)⁻¹ * ((6250 / 6561 : ℝ) * (s - 1 / 10) ^ 4) =
          (6250 / 6561 : ℝ) * (s - 1 / 10) ^ 3 := by
        field_simp [hne]
      rw [heq]
      nlinarith [pow_nonneg (le_of_lt hpos) 3]
  · have hnhds : Ioi (1 / 10 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hgt
    rw [bmrLowerCurveDeriv_of_gt hgt]
    refine (hasDerivAt_quartic_piece x).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with s hs
    exact bmrLowerCurve_of_gt hs

/-- Continuity of `bmrLowerCurve` on $\mathbb{R}$. -/
theorem continuous_bmrLowerCurve : Continuous bmrLowerCurve :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_bmrLowerCurve x).continuousAt

/-- Fundamental bounds on `bmrExponent beta` across the supercritical interval
$2 < \beta \le \frac{5}{2}$. -/
theorem bmrExponent_properties {beta : ℝ} (hbeta1 : 2 < beta) (hbeta2 : beta ≤ 5 / 2) :
    0 < bmrExponent beta ∧
    bmrExponent beta ≤ 1 ∧
    1 / 240 ≤ bmrExponent beta - (beta - 2) ∧
    (2 : ℝ) ^ (beta - 3 * bmrExponent beta) = 79 / 40 ∧
    (31 / 10 : ℝ) ≤ (2 : ℝ) ^ (beta - bmrExponent beta) ∧
    (2 : ℝ) ^ (beta - bmrExponent beta) ≤ 4 := by
  set c₀ : ℝ := Real.log (79 / 40) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hc₀_le : c₀ ≤ 79 / 80 := by
    have hpow : ((79 / 40 : ℝ) ^ (80 : ℕ)) ≤ (2 : ℝ) ^ (79 : ℕ) := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    dsimp only [c₀]
    rw [div_le_iff₀ hlog2_pos]
    push_cast at hlog
    linarith
  have hα_eq : bmrExponent beta = (beta - c₀) / 3 := rfl
  have hα_pos : 0 < bmrExponent beta := by rw [hα_eq]; linarith
  have hα_le_one : bmrExponent beta ≤ 1 := by rw [hα_eq]; linarith
  have hα_gap : 1 / 240 ≤ bmrExponent beta - (beta - 2) := by rw [hα_eq]; linarith
  have h2c₀ : (2 : ℝ) ^ c₀ = 79 / 40 := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    dsimp only [c₀]
    rw [mul_div_cancel₀ _ (ne_of_gt hlog2_pos), Real.exp_log (by positivity)]
  have hrho : (2 : ℝ) ^ (beta - 3 * bmrExponent beta) = 79 / 40 := by
    have hexp : beta - 3 * bmrExponent beta = c₀ := by rw [hα_eq]; ring
    rw [hexp, h2c₀]
  set B : ℝ := (2 : ℝ) ^ (beta - bmrExponent beta)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos zero_lt_two _
  have hB_cube : B ^ 3 = (2 : ℝ) ^ (2 * beta) * (79 / 40) := by
    dsimp only [B]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
    have hexp : (beta - bmrExponent beta) * ((3 : ℕ) : ℝ) = 2 * beta + c₀ := by
      rw [hα_eq]; push_cast; ring
    rw [hexp, Real.rpow_add zero_lt_two, h2c₀]
  have h2b_gt : (16 : ℝ) < (2 : ℝ) ^ (2 * beta) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have h2b_le : (2 : ℝ) ^ (2 * beta) ≤ 32 := by
    have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
    rw [h32]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hB_ge : (31 / 10 : ℝ) ≤ B := by
    by_contra hlt
    push Not at hlt
    have hcube_lt : B ^ 3 < (31 / 10 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt (le_of_lt hB_pos) (by norm_num)
    have hnum : (31 / 10 : ℝ) ^ 3 < 16 * (79 / 40) := by norm_num
    linarith
  have hB_le : B ≤ 4 := by
    by_contra hgt
    push Not at hgt
    have hcube_gt : (4 : ℝ) ^ 3 < B ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    have hnum : (32 : ℝ) * (79 / 40) < (4 : ℝ) ^ 3 := by norm_num
    linarith
  exact ⟨hα_pos, hα_le_one, hα_gap, hrho, hB_ge, hB_le⟩

/-! ### Exact rational Bernstein positivity certificates for boundary vector fields -/

private lemma bmrSlantBracket_nonpos {B x : ℝ} (hB1 : 31 / 10 ≤ B) (hB2 : B ≤ 4)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    B * (x ^ 2 - (79 / 40 : ℝ) * bmrUpperLine x *
        (bmrPolyQuartic (bmrUpperLine x) - 1 / 10000)) +
      (7 / 20 : ℝ) * (79 / 40 : ℝ) * x * bmrUpperLine x ≤ 0 := by
  let S : ℝ → ℝ := fun b ↦
    -(b * (x ^ 2 - (79 / 40 : ℝ) * bmrUpperLine x *
        (bmrPolyQuartic (bmrUpperLine x) - 1 / 10000)) +
      (7 / 20 : ℝ) * (79 / 40 : ℝ) * x * bmrUpperLine x)
  have h1mx : 0 ≤ 1 - x := sub_nonneg.2 hx1
  have hS1 : 0 ≤ S (31 / 10) := by
    have heq : S (31 / 10) =
        (1454971180169 / 4199040000000 : ℝ) * (1 - x) ^ 5 +
        (2469859343359 / 1049760000000 : ℝ) * (1 - x) ^ 4 * x +
        (228762563657 / 58320000000 : ℝ) * (1 - x) ^ 3 * x ^ 2 +
        (1040776711 / 540000000 : ℝ) * (1 - x) ^ 2 * x ^ 3 +
        (10926437 / 720000000 : ℝ) * (1 - x) * x ^ 4 +
        (138801 / 4000000 : ℝ) * x ^ 5 := by
      dsimp only [S, bmrUpperLine, bmrPolyQuartic]
      ring
    rw [heq]; positivity
  have hS2 : 0 ≤ S 4 := by
    have heq : S 4 =
        (46934554199 / 104976000000 : ℝ) * (1 - x) ^ 5 +
        (83096295439 / 26244000000 : ℝ) * (1 - x) ^ 4 * x +
        (515162867 / 91125000 : ℝ) * (1 - x) ^ 3 * x ^ 2 +
        (187936999 / 54000000 : ℝ) * (1 - x) ^ 2 * x ^ 3 +
        (6768751 / 9000000 : ℝ) * (1 - x) * x ^ 4 +
        (12273 / 50000 : ℝ) * x ^ 5 := by
      dsimp only [S, bmrUpperLine, bmrPolyQuartic]
      ring
    rw [heq]; positivity
  have hconv : S B = ((4 - B) / (9 / 10)) * S (31 / 10) +
      ((B - 31 / 10) / (9 / 10)) * S 4 := by
    dsimp only [S]; ring
  have hSB : 0 ≤ S B := by
    rw [hconv]
    exact add_nonneg (mul_nonneg (div_nonneg (by linarith) (by positivity)) hS1)
      (mul_nonneg (div_nonneg (by linarith) (by positivity)) hS2)
  dsimp only [S] at hSB
  linarith

private noncomputable def bmrLowPoly (B x : ℝ) : ℝ :=
  B * (x ^ 2 - (79 / 40 : ℝ) * bmrPolyQuartic x * bmrUpperLine (bmrPolyQuartic x)) -
    bmrPolyQuarticDeriv x * (1 - (79 / 40 : ℝ) * x * (bmrPolyQuartic x - 1 / 10000))

private lemma bmrLowPoly_31_10_nonneg {x : ℝ} (hx0 : 1 / 10 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bmrLowPoly (31 / 10) x := by
  rcases le_total x (11 / 20) with h1 | h1
  · have hu : 0 ≤ (11 / 20 : ℝ) - x := sub_nonneg.2 h1
    have hv : 0 ≤ x - (1 / 10 : ℝ) := sub_nonneg.2 hx0
    have heq : bmrLowPoly (31 / 10) x =
        (793600000 / 43046721 : ℝ) * ((11 / 20 : ℝ) - x) ^ 8 +
        (13491200000 / 43046721 : ℝ) * ((11 / 20 : ℝ) - x) ^ 7 * (x - (1 / 10 : ℝ)) +
        (88288000000 / 43046721 : ℝ) * ((11 / 20 : ℝ) - x) ^ 6 * (x - (1 / 10 : ℝ)) ^ 2 +
        (2537688020000 / 387420489 : ℝ) * ((11 / 20 : ℝ) - x) ^ 5 * (x - (1 / 10 : ℝ)) ^ 3 +
        (4483496365000 / 387420489 : ℝ) * ((11 / 20 : ℝ) - x) ^ 4 * (x - (1 / 10 : ℝ)) ^ 4 +
        (4599191660000 / 387420489 : ℝ) * ((11 / 20 : ℝ) - x) ^ 3 * (x - (1 / 10 : ℝ)) ^ 5 +
        (2704446590000 / 387420489 : ℝ) * ((11 / 20 : ℝ) - x) ^ 2 * (x - (1 / 10 : ℝ)) ^ 6 +
        (277408782500 / 129140163 : ℝ) * ((11 / 20 : ℝ) - x) * (x - (1 / 10 : ℝ)) ^ 7 +
        (1645975388125 / 6198727824 : ℝ) * (x - (1 / 10 : ℝ)) ^ 8 := by
      dsimp only [bmrLowPoly, bmrPolyQuartic, bmrPolyQuarticDeriv, bmrUpperLine]
      ring
    rw [heq]; positivity
  · rcases le_total x (4 / 5) with h2 | h2
    · have hu : 0 ≤ (4 / 5 : ℝ) - x := sub_nonneg.2 h2
      have hv : 0 ≤ x - (11 / 20 : ℝ) := sub_nonneg.2 h1
      have heq : bmrLowPoly (31 / 10) x =
          (2633560621 / 90000 : ℝ) * ((4 / 5 : ℝ) - x) ^ 8 +
          (11777113567 / 50625 : ℝ) * ((4 / 5 : ℝ) - x) ^ 7 * (x - (11 / 20 : ℝ)) +
          (119674566721 / 151875 : ℝ) * ((4 / 5 : ℝ) - x) ^ 6 * (x - (11 / 20 : ℝ)) ^ 2 +
          (2018756414668 / 1366875 : ℝ) * ((4 / 5 : ℝ) - x) ^ 5 * (x - (11 / 20 : ℝ)) ^ 3 +
          (12268823673854 / 7381125 : ℝ) * ((4 / 5 : ℝ) - x) ^ 4 * (x - (11 / 20 : ℝ)) ^ 4 +
          (125950564543888 / 110716875 : ℝ) * ((4 / 5 : ℝ) - x) ^ 3 * (x - (11 / 20 : ℝ)) ^ 5 +
          (1361858040030128 / 2989355625 : ℝ) * ((4 / 5 : ℝ) - x) ^ 2 * (x - (11 / 20 : ℝ)) ^ 6 +
          (2587296073344832 / 26904200625 : ℝ) * ((4 / 5 : ℝ) - x) * (x - (11 / 20 : ℝ)) ^ 7 +
          (74535761793008 / 8968066875 : ℝ) * (x - (11 / 20 : ℝ)) ^ 8 := by
        dsimp only [bmrLowPoly, bmrPolyQuartic, bmrPolyQuarticDeriv, bmrUpperLine]
        ring
      rw [heq]; positivity
    · have hu : 0 ≤ (1 : ℝ) - x := sub_nonneg.2 hx1
      have hv : 0 ≤ x - (4 / 5 : ℝ) := sub_nonneg.2 h2
      have heq : bmrLowPoly (31 / 10) x =
          (2911553195039375 / 58773123072 : ℝ) * ((1 : ℝ) - x) ^ 8 +
          (5615761966709375 / 22039921152 : ℝ) * ((1 : ℝ) - x) ^ 7 * (x - (4 / 5 : ℝ)) +
          (2224404102476875 / 4897760256 : ℝ) * ((1 : ℝ) - x) ^ 6 * (x - (4 / 5 : ℝ)) ^ 2 +
          (25013868756875 / 90699264 : ℝ) * ((1 : ℝ) - x) ^ 5 * (x - (4 / 5 : ℝ)) ^ 3 +
          (9019420879375 / 120932352 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (4 / 5 : ℝ)) ^ 4 +
          (552535391875 / 1119744 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (4 / 5 : ℝ)) ^ 5 +
          (234849835625 / 248832 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (4 / 5 : ℝ)) ^ 6 +
          (27559274375 / 41472 : ℝ) * ((1 : ℝ) - x) * (x - (4 / 5 : ℝ)) ^ 7 +
          (6136803125 / 36864 : ℝ) * (x - (4 / 5 : ℝ)) ^ 8 := by
        dsimp only [bmrLowPoly, bmrPolyQuartic, bmrPolyQuarticDeriv, bmrUpperLine]
        ring
      rw [heq]; positivity

private lemma bmrLowPoly_4_nonneg {x : ℝ} (hx0 : 1 / 10 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bmrLowPoly 4 x := by
  rcases le_total x (11 / 20) with h1 | h1
  · have hu : 0 ≤ (11 / 20 : ℝ) - x := sub_nonneg.2 h1
    have hv : 0 ≤ x - (1 / 10 : ℝ) := sub_nonneg.2 hx0
    have heq : bmrLowPoly 4 x =
        (1024000000 / 43046721 : ℝ) * ((11 / 20 : ℝ) - x) ^ 8 +
        (17408000000 / 43046721 : ℝ) * ((11 / 20 : ℝ) - x) ^ 7 * (x - (1 / 10 : ℝ)) +
        (113920000000 / 43046721 : ℝ) * ((11 / 20 : ℝ) - x) ^ 6 * (x - (1 / 10 : ℝ)) ^ 2 +
        (3297662420000 / 387420489 : ℝ) * ((11 / 20 : ℝ) - x) ^ 5 * (x - (1 / 10 : ℝ)) ^ 3 +
        (5901289990000 / 387420489 : ℝ) * ((11 / 20 : ℝ) - x) ^ 4 * (x - (1 / 10 : ℝ)) ^ 4 +
        (6166711760000 / 387420489 : ℝ) * ((11 / 20 : ℝ) - x) ^ 3 * (x - (1 / 10 : ℝ)) ^ 5 +
        (3721883540000 / 387420489 : ℝ) * ((11 / 20 : ℝ) - x) ^ 2 * (x - (1 / 10 : ℝ)) ^ 6 +
        (396600282500 / 129140163 : ℝ) * ((11 / 20 : ℝ) - x) * (x - (1 / 10 : ℝ)) ^ 7 +
        (309965541875 / 774840978 : ℝ) * (x - (1 / 10 : ℝ)) ^ 8 := by
      dsimp only [bmrLowPoly, bmrPolyQuartic, bmrPolyQuarticDeriv, bmrUpperLine]
      ring
    rw [heq]; positivity
  · rcases le_total x (4 / 5) with h2 | h2
    · have hu : 0 ≤ (4 / 5 : ℝ) - x := sub_nonneg.2 h2
      have hv : 0 ≤ x - (11 / 20 : ℝ) := sub_nonneg.2 h1
      have heq : bmrLowPoly 4 x =
          (495944867 / 11250 : ℝ) * ((4 / 5 : ℝ) - x) ^ 8 +
          (18254505772 / 50625 : ℝ) * ((4 / 5 : ℝ) - x) ^ 7 * (x - (11 / 20 : ℝ)) +
          (192314730736 / 151875 : ℝ) * ((4 / 5 : ℝ) - x) ^ 6 * (x - (11 / 20 : ℝ)) ^ 2 +
          (3399620019088 / 1366875 : ℝ) * ((4 / 5 : ℝ) - x) ^ 5 * (x - (11 / 20 : ℝ)) ^ 3 +
          (21988134575264 / 7381125 : ℝ) * ((4 / 5 : ℝ) - x) ^ 4 * (x - (11 / 20 : ℝ)) ^ 4 +
          (245770701498208 / 110716875 : ℝ) * ((4 / 5 : ℝ) - x) ^ 3 * (x - (11 / 20 : ℝ)) ^ 5 +
          (2993559077046848 / 2989355625 : ℝ) * ((4 / 5 : ℝ) - x) ^ 2 * (x - (11 / 20 : ℝ)) ^ 6 +
          (6720374063907712 / 26904200625 : ℝ) * ((4 / 5 : ℝ) - x) * (x - (11 / 20 : ℝ)) ^ 7 +
          (238629747878528 / 8968066875 : ℝ) * (x - (11 / 20 : ℝ)) ^ 8 := by
        dsimp only [bmrLowPoly, bmrPolyQuartic, bmrPolyQuarticDeriv, bmrUpperLine]
        ring
      rw [heq]; positivity
    · have hu : 0 ≤ (1 : ℝ) - x := sub_nonneg.2 hx1
      have hv : 0 ≤ x - (4 / 5 : ℝ) := sub_nonneg.2 h2
      have heq : bmrLowPoly 4 x =
          (1165184315813125 / 7346640384 : ℝ) * ((1 : ℝ) - x) ^ 8 +
          (6021125313996875 / 5509980288 : ℝ) * ((1 : ℝ) - x) ^ 7 * (x - (4 / 5 : ℝ)) +
          (979750020495625 / 306110016 : ℝ) * ((1 : ℝ) - x) ^ 6 * (x - (4 / 5 : ℝ)) ^ 2 +
          (118784030380625 / 22674816 : ℝ) * ((1 : ℝ) - x) ^ 5 * (x - (4 / 5 : ℝ)) ^ 3 +
          (81316296299375 / 15116544 : ℝ) * ((1 : ℝ) - x) ^ 4 * (x - (4 / 5 : ℝ)) ^ 4 +
          (1061273951875 / 279936 : ℝ) * ((1 : ℝ) - x) ^ 3 * (x - (4 / 5 : ℝ)) ^ 5 +
          (15418219375 / 7776 : ℝ) * ((1 : ℝ) - x) ^ 2 * (x - (4 / 5 : ℝ)) ^ 6 +
          (7671025625 / 10368 : ℝ) * ((1 : ℝ) - x) * (x - (4 / 5 : ℝ)) ^ 7 +
          (649871875 / 4608 : ℝ) * (x - (4 / 5 : ℝ)) ^ 8 := by
        dsimp only [bmrLowPoly, bmrPolyQuartic, bmrPolyQuarticDeriv, bmrUpperLine]
        ring
      rw [heq]; positivity

private lemma bmrLowBracket_nonpos {B x : ℝ} (hB1 : 31 / 10 ≤ B) (hB2 : B ≤ 4)
    (hx0 : 1 / 10 ≤ x) (hx1 : x ≤ 1) :
    bmrPolyQuarticDeriv x * (1 - (79 / 40 : ℝ) * x * (bmrPolyQuartic x - 1 / 10000)) -
      B * (x ^ 2 - (79 / 40 : ℝ) * bmrPolyQuartic x * bmrUpperLine (bmrPolyQuartic x)) ≤ 0 := by
  have hconv : bmrLowPoly B x = ((4 - B) / (9 / 10)) * bmrLowPoly (31 / 10) x +
      ((B - 31 / 10) / (9 / 10)) * bmrLowPoly 4 x := by
    dsimp only [bmrLowPoly]; ring
  have hnn : 0 ≤ bmrLowPoly B x := by
    rw [hconv]
    exact add_nonneg
      (mul_nonneg (div_nonneg (by linarith) (by positivity)) (bmrLowPoly_31_10_nonneg hx0 hx1))
      (mul_nonneg (div_nonneg (by linarith) (by positivity)) (bmrLowPoly_4_nonneg hx0 hx1))
  dsimp only [bmrLowPoly] at hnn
  linarith

/-! ### Finite-system first-exit invariance principle -/

private lemma deriv_nonneg_of_lt_on_Ioo {g : ℝ → ℝ} {t₀ ts d : ℝ}
    (ht : t₀ < ts) (hneg : ∀ s ∈ Ioo t₀ ts, g s < g ts)
    (hd : HasDerivAt g d ts) : 0 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hlim := Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto.1 hd) (-d / 2) (by linarith)
  rcases Metric.eventually_nhds_iff.1 hlim with ⟨δ, hδ_pos, hδ⟩
  set s : ℝ := max ((t₀ + ts) / 2) (ts - δ / 2)
  have hs_gt : t₀ < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs_lt : s < ts := max_lt (by linarith) (by linarith)
  have hs_dist : dist s ts < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs_lt)]
    have hge : ts - δ / 2 ≤ s := le_max_right _ _
    linarith
  have hnear := hδ hs_dist
  simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs, smul_eq_mul] at hnear
  have hpos : 0 < ts - s := sub_pos.2 hs_lt
  have habs_inv : |s - ts|⁻¹ = (ts - s)⁻¹ := by rw [abs_sub_comm, abs_of_pos hpos]
  have habs_prod : |(|s - ts|⁻¹ * |g s - g ts - (s - ts) * d|)| =
      (ts - s)⁻¹ * |g s - g ts - (s - ts) * d| := by
    rw [abs_of_nonneg (by positivity), habs_inv]
  rw [habs_prod] at hnear
  have hmul : |g s - g ts - (s - ts) * d| < (-d / 2) * (ts - s) := by
    have hm := mul_lt_mul_of_pos_left hnear hpos
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul, mul_comm (ts - s)] at hm
  have hlow := (abs_lt.1 hmul).1
  have hg_lt := hneg s ⟨hs_gt, hs_lt⟩
  nlinarith

private lemma continuous_sup'_finset {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    {F : ι → ℝ → ℝ} (hcont : ∀ i ∈ I, Continuous (F i)) :
    Continuous (fun s ↦ I.sup' hI (fun i ↦ F i s)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hI).elim
  | insert a u ha ih =>
    by_cases hu : u.Nonempty
    · have hc1 : Continuous (F a) := hcont a (Finset.mem_insert_self a u)
      have hc2 : Continuous (fun s ↦ u.sup' hu (fun i ↦ F i s)) :=
        ih hu fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi)
      exact (hc1.max hc2).congr fun s ↦ (Finset.sup'_insert hu (fun i ↦ F i s)).symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hu
      subst hu
      exact (hcont a (Finset.mem_singleton_self a)).congr fun s ↦
        (Finset.sup'_singleton (fun i ↦ F i s)).symm

private lemma strict_invariance_of_active_deriv_neg {ι : Type*}
    {I : Finset ι} (hI : I.Nonempty) {F : ι → ℝ → ℝ} (hcont : ∀ i ∈ I, Continuous (F i))
    {t₀ T : ℝ} (hinit : ∀ i ∈ I, F i t₀ < 0)
    (hderiv_neg : ∀ ts ∈ Ioc t₀ T, (∀ i ∈ I, F i ts ≤ 0) →
      ∀ i ∈ I, F i ts = 0 → ∃ d < 0, HasDerivAt (F i) d ts) :
    ∀ t ∈ Icc t₀ T, ∀ i ∈ I, F i t < 0 := by
  classical
  let Φ : ℝ → ℝ := fun s ↦ I.sup' hI (fun i ↦ F i s)
  have hΦ_cont : Continuous Φ := continuous_sup'_finset I hI hcont
  have hΦ_init : Φ t₀ < 0 := (Finset.sup'_lt_iff hI).2 hinit
  intro t₁ ht₁
  rw [← Finset.sup'_lt_iff hI]
  by_contra hge
  push Not at hge
  let S : Set ℝ := Icc t₀ t₁ ∩ {s | 0 ≤ Φ s}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hΦ_cont)
  have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁.1, le_rfl⟩, hge⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
  set ts : ℝ := sInf S
  have hts_mem : ts ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hΦ_ts_nn : 0 ≤ Φ ts := hts_mem.2
  have ht₀_lt : t₀ < ts := by
    refine lt_of_le_of_ne hts_mem.1.1 fun heq ↦ ?_
    rw [← heq] at hΦ_ts_nn
    linarith
  have hneg_Ioo : ∀ s ∈ Ioo t₀ ts, Φ s < 0 := fun s hs ↦ by
    by_contra hnn
    push Not at hnn
    have hs_mem : s ∈ S := ⟨⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) hts_mem.1.2⟩, hnn⟩
    exact not_lt_of_ge (csInf_le hS_bdd hs_mem) hs.2
  have hΦ_ts_le : Φ ts ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hnhds := Metric.tendsto_nhds.1 (hΦ_cont.tendsto ts) (Φ ts / 2) (by linarith)
    rcases Metric.eventually_nhds_iff.1 hnhds with ⟨δ, hδ_pos, hδ⟩
    set s : ℝ := max ((t₀ + ts) / 2) (ts - δ / 2)
    have hs_gt : t₀ < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs_lt : s < ts := max_lt (by linarith) (by linarith)
    have hs_dist : dist s ts < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs_lt)]
      have hge_s : ts - δ / 2 ≤ s := le_max_right _ _
      linarith
    have hnear := hδ hs_dist
    rw [Real.dist_eq] at hnear
    have hlow := (abs_lt.1 hnear).1
    have hs_neg := hneg_Ioo s ⟨hs_gt, hs_lt⟩
    linarith
  have hΦ_ts_eq : Φ ts = 0 := le_antisymm hΦ_ts_le hΦ_ts_nn
  have hclosed_ts : ∀ i ∈ I, F i ts ≤ 0 :=
    (Finset.sup'_le_iff hI (fun i ↦ F i ts)).1 hΦ_ts_le
  rcases Finset.exists_mem_eq_sup' hI (fun i ↦ F i ts) with ⟨i₀, hi₀, hi₀_eq⟩
  have hFi₀_zero : F i₀ ts = 0 := by
    calc F i₀ ts = Φ ts := hi₀_eq.symm
      _ = 0 := hΦ_ts_eq
  rcases hderiv_neg ts ⟨ht₀_lt, le_trans hts_mem.1.2 ht₁.2⟩ hclosed_ts i₀ hi₀ hFi₀_zero
    with ⟨d, hd_neg, hd⟩
  have hd_nn : 0 ≤ d := deriv_nonneg_of_lt_on_Ioo ht₀_lt
    (fun s hs ↦ by
      rw [hFi₀_zero]
      exact ((Finset.sup'_lt_iff hI).1 (hneg_Ioo s hs)) i₀ hi₀) hd
  linarith

/-! ### Forward invariance of the BMR damping region for finite Galerkin trajectories -/

private noncomputable def bmrRescaledShell (α M : ℝ) (N : ℕ) (v : ℝ → Fin N → ℝ)
    (s : ℝ) (k : ℕ) : ℝ :=
  if h1 : 1 ≤ k then
    if h2 : k ≤ N then
      ((2 : ℝ) ^ (α * (k : ℝ)) / M) * v s ⟨k - 1, by omega⟩
    else 0
  else 0

private lemma bmrRescaledShell_zero (α M : ℝ) (N : ℕ) (v : ℝ → Fin N → ℝ) (s : ℝ) :
    bmrRescaledShell α M N v s 0 = 0 := by
  simp [bmrRescaledShell]

private lemma bmrRescaledShell_of_gt (α M : ℝ) {N k : ℕ} (hk : N < k) (v : ℝ → Fin N → ℝ)
    (s : ℝ) : bmrRescaledShell α M N v s k = 0 := by
  simp [bmrRescaledShell, not_le.2 hk]

private lemma continuous_bmrRescaledShell (α M : ℝ) {N : ℕ} {v : ℝ → Fin N → ℝ}
    (hv : ∀ i : Fin N, Continuous (fun s ↦ v s i)) (k : ℕ) :
    Continuous (fun s ↦ bmrRescaledShell α M N v s k) := by
  unfold bmrRescaledShell
  by_cases h1 : 1 ≤ k
  · by_cases h2 : k ≤ N
    · simp only [h1, h2, ↓reduceDIte]
      exact continuous_const.mul (hv ⟨k - 1, by omega⟩)
    · simp only [h1, h2, ↓reduceDIte]; exact continuous_const
  · simp only [h1, ↓reduceDIte]; exact continuous_const

private lemma bmrRescaledShell_nonneg (α : ℝ) {M : ℝ} (hM : 0 < M) {N : ℕ}
    {v : ℝ → Fin N → ℝ} {s : ℝ} (hv_nn : ∀ i : Fin N, 0 ≤ v s i) (k : ℕ) :
    0 ≤ bmrRescaledShell α M N v s k := by
  unfold bmrRescaledShell
  by_cases h1 : 1 ≤ k
  · by_cases h2 : k ≤ N
    · simp only [h1, h2, ↓reduceDIte]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _) (le_of_lt hM))
        (hv_nn ⟨k - 1, by omega⟩)
    · simp [h1, h2]
  · simp [h1]

private lemma coord_eq_bmrRescaledShell (α : ℝ) {M : ℝ} (hM : 0 < M) {N k : ℕ}
    (h1 : 1 ≤ k) (h2 : k ≤ N) (v : ℝ → Fin N → ℝ) (s : ℝ) :
    v s ⟨k - 1, by omega⟩ = M * (2 : ℝ) ^ (-α * (k : ℝ)) * bmrRescaledShell α M N v s k := by
  unfold bmrRescaledShell
  simp only [h1, h2, ↓reduceDIte]
  have hprod : (2 : ℝ) ^ (-α * (k : ℝ)) * (2 : ℝ) ^ (α * (k : ℝ)) = 1 := by
    rw [← Real.rpow_add zero_lt_two]
    have hz : -α * (k : ℝ) + α * (k : ℝ) = 0 := by ring
    rw [hz, Real.rpow_zero]
  calc v s ⟨k - 1, by omega⟩
      = (M / M) * ((2 : ℝ) ^ (-α * (k : ℝ)) * (2 : ℝ) ^ (α * (k : ℝ))) *
          v s ⟨k - 1, by omega⟩ := by
        rw [div_self (ne_of_gt hM), hprod, one_mul, one_mul]
    _ = M * (2 : ℝ) ^ (-α * (k : ℝ)) *
          (((2 : ℝ) ^ (α * (k : ℝ)) / M) * v s ⟨k - 1, by omega⟩) := by ring

private lemma hasDerivAt_bmrRescaledShell {beta M s : ℝ} {N k : ℕ} {a : ℕ → ℝ}
    {v : ℝ → Fin N → ℝ} (hM : 0 < M) (hs : 0 ≤ s) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hrho : (2 : ℝ) ^ (beta - 3 * bmrExponent beta) = 79 / 40)
    (hv : IsUnforcedGalerkinTrajectory 2 beta N a v) :
    let α := bmrExponent beta;
    let B := (2 : ℝ) ^ (beta - α);
    let Y := bmrRescaledShell α M N v;
    HasDerivAt (fun r ↦ Y r k)
      (-(2 : ℝ) ^ (2 * (k : ℝ)) * Y s k +
        M * (2 : ℝ) ^ (2 * α) * B ^ k *
          (Y s (k - 1) ^ 2 - (79 / 40 : ℝ) * Y s k * Y s (k + 1))) s := by
  set α : ℝ := bmrExponent beta
  set B : ℝ := (2 : ℝ) ^ (beta - α)
  let Y := bmrRescaledShell α M N v
  let idx : Fin N := ⟨k - 1, by omega⟩
  have hidx1 : (idx.1 + 1 : ℕ) = k := by dsimp only [idx]; omega
  have hidx2 : (idx.1 + 2 : ℕ) = k + 1 := by dsimp only [idx]; omega
  have hd_raw := (hv.2.2 s hs idx).const_mul ((2 : ℝ) ^ (α * (k : ℝ)) / M)
  have hfn_eq : (fun r ↦ ((2 : ℝ) ^ (α * (k : ℝ)) / M) * v r idx) = fun r ↦ Y r k := by
    ext r; dsimp only [Y, bmrRescaledShell, idx]; simp [hk1, hkN]
  rw [hfn_eq] at hd_raw
  have hprev_eq : (if h : 0 < idx.1 then v s ⟨idx.1 - 1, by omega⟩ else 0) =
      M * (2 : ℝ) ^ (-α * ((k - 1 : ℕ) : ℝ)) * Y s (k - 1) := by
    by_cases hk2 : 2 ≤ k
    · have hpos_idx : 0 < idx.1 := by dsimp only [idx]; omega
      simp only [hpos_idx, ↓reduceDIte]
      have hkm1_1 : 1 ≤ k - 1 := by omega
      have hkm1_N : k - 1 ≤ N := by omega
      have heq_fin : (⟨idx.1 - 1, by omega⟩ : Fin N) = ⟨(k - 1) - 1, by omega⟩ := by
        ext; dsimp only [idx]
      rw [heq_fin, coord_eq_bmrRescaledShell α hM hkm1_1 hkm1_N v s]
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp [idx, Y, bmrRescaledShell_zero]
  have hnext_eq : (if h : idx.1 + 1 < N then v s ⟨idx.1 + 1, h⟩ else 0) =
      M * (2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ)) * Y s (k + 1) := by
    by_cases hkn : k < N
    · have hlt_idx : idx.1 + 1 < N := by dsimp only [idx]; omega
      simp only [hlt_idx, ↓reduceDIte]
      have heq_fin : (⟨idx.1 + 1, hlt_idx⟩ : Fin N) = ⟨(k + 1) - 1, by omega⟩ := by
        ext; dsimp only [idx]; omega
      rw [heq_fin, coord_eq_bmrRescaledShell α hM (by omega) (by omega) v s]
    · have hk_eq : k = N := by omega
      subst hk_eq
      have hnot : ¬ (idx.1 + 1 < k) := by dsimp only [idx]; omega
      simp [hnot, Y, bmrRescaledShell_of_gt _ _ (Nat.lt_succ_self k)]
  have hval_eq : ((2 : ℝ) ^ (α * (k : ℝ)) / M) * unforcedGalerkinField 2 beta N (v s) idx =
      -(2 : ℝ) ^ (2 * (k : ℝ)) * Y s k +
        M * (2 : ℝ) ^ (2 * α) * B ^ k *
          (Y s (k - 1) ^ 2 - (79 / 40 : ℝ) * Y s k * Y s (k + 1)) := by
    rw [unforcedGalerkinField_def, hprev_eq, hnext_eq, hidx1, hidx2,
      show v s idx = M * (2 : ℝ) ^ (-α * (k : ℝ)) * Y s k from
        coord_eq_bmrRescaledShell α hM hk1 hkN v s]
    have hBk : B ^ k = (2 : ℝ) ^ ((beta - α) * (k : ℝ)) := by
      dsimp only [B]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
    have he1 : (2 : ℝ) ^ (α * (k : ℝ)) * (2 : ℝ) ^ (-α * (k : ℝ)) = 1 := by
      rw [← Real.rpow_add zero_lt_two]
      have hz : α * (k : ℝ) + -α * (k : ℝ) = 0 := by ring
      rw [hz, Real.rpow_zero]
    have he2 : (2 : ℝ) ^ (α * (k : ℝ)) * (2 : ℝ) ^ (beta * (k : ℝ)) *
        ((2 : ℝ) ^ (-α * ((k - 1 : ℕ) : ℝ))) ^ 2 = (2 : ℝ) ^ (2 * α) * B ^ k := by
      rw [hBk, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1
      have hcast := Nat.cast_sub (R := ℝ) hk1
      rw [hcast]; push_cast; ring
    have he3 : (2 : ℝ) ^ (α * (k : ℝ)) * (2 : ℝ) ^ (beta * ((k + 1 : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-α * (k : ℝ)) * (2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (2 * α) * B ^ k * (79 / 40) := by
      rw [hBk, ← hrho, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
        ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1
      dsimp only [α]; push_cast; ring
    have hM_ne : M ≠ 0 := ne_of_gt hM
    calc ((2 : ℝ) ^ (α * (k : ℝ)) / M) *
            (-((2 : ℝ) ^ (2 * (k : ℝ)) * (M * (2 : ℝ) ^ (-α * (k : ℝ)) * Y s k)) +
              (2 : ℝ) ^ (beta * (k : ℝ)) *
                (M * (2 : ℝ) ^ (-α * ((k - 1 : ℕ) : ℝ)) * Y s (k - 1)) ^ 2 -
              (2 : ℝ) ^ (beta * ((k + 1 : ℕ) : ℝ)) *
                (M * (2 : ℝ) ^ (-α * (k : ℝ)) * Y s k) *
                (M * (2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ)) * Y s (k + 1)))
        = -((M / M) * ((2 : ℝ) ^ (α * (k : ℝ)) * (2 : ℝ) ^ (-α * (k : ℝ))) *
              (2 : ℝ) ^ (2 * (k : ℝ)) * Y s k) +
            (M ^ 2 / M) * ((2 : ℝ) ^ (α * (k : ℝ)) * (2 : ℝ) ^ (beta * (k : ℝ)) *
              ((2 : ℝ) ^ (-α * ((k - 1 : ℕ) : ℝ))) ^ 2) * Y s (k - 1) ^ 2 -
            (M ^ 2 / M) * ((2 : ℝ) ^ (α * (k : ℝ)) * (2 : ℝ) ^ (beta * ((k + 1 : ℕ) : ℝ)) *
              (2 : ℝ) ^ (-α * (k : ℝ)) * (2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ))) *
              Y s k * Y s (k + 1) := by ring
      _ = -(2 : ℝ) ^ (2 * (k : ℝ)) * Y s k +
            M * (2 : ℝ) ^ (2 * α) * B ^ k *
              (Y s (k - 1) ^ 2 - (79 / 40 : ℝ) * Y s k * Y s (k + 1)) := by
          rw [div_self hM_ne, show M ^ 2 / M = M by field_simp [hM_ne], he1, he2, he3]
          ring
  rwa [hval_eq] at hd_raw

private lemma bmrSlantDeriv_neg {α M B x yprev ykp2 : ℝ} {k : ℕ}
    (hM : 0 < M) (hB1 : 31 / 10 ≤ B) (hB2 : B ≤ 4) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hkp2 : bmrPolyQuartic (bmrUpperLine x) - 1 / 10000 ≤ ykp2) :
    (-(2 : ℝ) ^ (2 * ((k + 1 : ℕ) : ℝ)) * bmrUpperLine x +
        M * (2 : ℝ) ^ (2 * α) * B ^ (k + 1) *
          (x ^ 2 - (79 / 40 : ℝ) * bmrUpperLine x * ykp2)) -
      (7 / 20 : ℝ) * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x +
        M * (2 : ℝ) ^ (2 * α) * B ^ k *
          (yprev ^ 2 - (79 / 40 : ℝ) * x * bmrUpperLine x)) < 0 := by
  have hB_pos : 0 < B := by linarith
  have hy_pos : 0 < bmrUpperLine x := by dsimp only [bmrUpperLine]; linarith
  have hpow_kp1 : (2 : ℝ) ^ (2 * ((k + 1 : ℕ) : ℝ)) = 4 * (2 : ℝ) ^ (2 * (k : ℝ)) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_add zero_lt_two]
    congr 1; push_cast; ring
  have hvisc_pos : 0 < (2 : ℝ) ^ (2 * (k : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
  have hMB_pos : 0 < M * (2 : ℝ) ^ (2 * α) * B ^ k := by positivity
  have hslant := bmrSlantBracket_nonpos hB1 hB2 hx0 hx1
  rw [pow_succ', hpow_kp1]
  have hvisc_neg : -(4 * (2 : ℝ) ^ (2 * (k : ℝ))) * bmrUpperLine x -
      (7 / 20 : ℝ) * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x) < 0 := by
    have hv_rew : -(4 * (2 : ℝ) ^ (2 * (k : ℝ))) * bmrUpperLine x -
        (7 / 20 : ℝ) * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x) =
        -(2 : ℝ) ^ (2 * (k : ℝ)) * ((21 / 20 : ℝ) * x + 13 / 5) := by
      dsimp only [bmrUpperLine]; ring
    rw [hv_rew]; nlinarith
  have hinv_le : B * (x ^ 2 - (79 / 40 : ℝ) * bmrUpperLine x * ykp2) -
      (7 / 20 : ℝ) * (yprev ^ 2 - (79 / 40 : ℝ) * x * bmrUpperLine x) ≤ 0 := by
    have h1 : B * (79 / 40 : ℝ) * bmrUpperLine x *
        (bmrPolyQuartic (bmrUpperLine x) - 1 / 10000) ≤
        B * (79 / 40 : ℝ) * bmrUpperLine x * ykp2 :=
      mul_le_mul_of_nonneg_left hkp2 (by positivity)
    have h2 : 0 ≤ yprev ^ 2 := sq_nonneg _
    linarith
  have hsplit : (-(4 * (2 : ℝ) ^ (2 * (k : ℝ))) * bmrUpperLine x +
        M * (2 : ℝ) ^ (2 * α) * (B * B ^ k) *
          (x ^ 2 - (79 / 40 : ℝ) * bmrUpperLine x * ykp2)) -
      (7 / 20 : ℝ) * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x +
        M * (2 : ℝ) ^ (2 * α) * B ^ k *
          (yprev ^ 2 - (79 / 40 : ℝ) * x * bmrUpperLine x)) =
      (-(4 * (2 : ℝ) ^ (2 * (k : ℝ))) * bmrUpperLine x -
        (7 / 20 : ℝ) * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x)) +
      (M * (2 : ℝ) ^ (2 * α) * B ^ k) *
        (B * (x ^ 2 - (79 / 40 : ℝ) * bmrUpperLine x * ykp2) -
          (7 / 20 : ℝ) * (yprev ^ 2 - (79 / 40 : ℝ) * x * bmrUpperLine x)) := by ring
  rw [hsplit]
  nlinarith

private lemma bmrLowDeriv_neg {α M B x yprev ykp2 : ℝ} {k : ℕ}
    (hM : 0 < M) (hB1 : 31 / 10 ≤ B) (hB2 : B ≤ 4) (hx_gt : 1 / 10 < x) (hx1 : x ≤ 1)
    (_hy_nn : 0 ≤ bmrPolyQuartic x - 1 / 10000)
    (hyprev_sq : yprev ^ 2 ≤ 1) (hykp2_nn : 0 ≤ ykp2)
    (hykp2_le : ykp2 ≤ bmrUpperLine (bmrPolyQuartic x)) :
    bmrPolyQuarticDeriv x * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x +
        M * (2 : ℝ) ^ (2 * α) * B ^ k *
          (yprev ^ 2 - (79 / 40 : ℝ) * x * (bmrPolyQuartic x - 1 / 10000))) -
      (-(2 : ℝ) ^ (2 * ((k + 1 : ℕ) : ℝ)) * (bmrPolyQuartic x - 1 / 10000) +
        M * (2 : ℝ) ^ (2 * α) * B ^ (k + 1) *
          (x ^ 2 - (79 / 40 : ℝ) * (bmrPolyQuartic x - 1 / 10000) * ykp2)) < 0 := by
  have hB_pos : 0 < B := by linarith
  have hq_nn : 0 ≤ bmrPolyQuartic x := by dsimp only [bmrPolyQuartic]; positivity
  have hqd_nn : 0 ≤ bmrPolyQuarticDeriv x := by
    dsimp only [bmrPolyQuarticDeriv]
    have hsub_nn : 0 ≤ x - 1 / 10 := le_of_lt (sub_pos.2 hx_gt)
    positivity
  have hpow_kp1 : (2 : ℝ) ^ (2 * ((k + 1 : ℕ) : ℝ)) = 4 * (2 : ℝ) ^ (2 * (k : ℝ)) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_add zero_lt_two]
    congr 1; push_cast; ring
  have hvisc_pos : 0 < (2 : ℝ) ^ (2 * (k : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
  have hMB_pos : 0 < M * (2 : ℝ) ^ (2 * α) * B ^ k := by positivity
  have hlow_cert := bmrLowBracket_nonpos hB1 hB2 (le_of_lt hx_gt) hx1
  rw [pow_succ' B k, hpow_kp1]
  have hvisc_neg : bmrPolyQuarticDeriv x * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x) -
      (-(4 * (2 : ℝ) ^ (2 * (k : ℝ))) * (bmrPolyQuartic x - 1 / 10000)) < 0 := by
    have hv_rew : bmrPolyQuarticDeriv x * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x) -
        (-(4 * (2 : ℝ) ^ (2 * (k : ℝ))) * (bmrPolyQuartic x - 1 / 10000)) =
        -(2 : ℝ) ^ (2 * (k : ℝ)) *
          ((2500 / 6561 : ℝ) * (x - 1 / 10) ^ 3 + 1 / 2500) := by
      dsimp only [bmrPolyQuartic, bmrPolyQuarticDeriv]; ring
    rw [hv_rew]
    have hcube_pos : 0 < (x - 1 / 10) ^ 3 := pow_pos (sub_pos.2 hx_gt) 3
    nlinarith
  have hprod_le : (bmrPolyQuartic x - 1 / 10000) * ykp2 ≤
      bmrPolyQuartic x * bmrUpperLine (bmrPolyQuartic x) :=
    mul_le_mul (by linarith) hykp2_le hykp2_nn hq_nn
  have hinv_le : bmrPolyQuarticDeriv x *
        (yprev ^ 2 - (79 / 40 : ℝ) * x * (bmrPolyQuartic x - 1 / 10000)) -
      B * (x ^ 2 - (79 / 40 : ℝ) * (bmrPolyQuartic x - 1 / 10000) * ykp2) ≤ 0 := by
    have h1 : bmrPolyQuarticDeriv x * yprev ^ 2 ≤ bmrPolyQuarticDeriv x * 1 :=
      mul_le_mul_of_nonneg_left hyprev_sq hqd_nn
    have h2 : B * (79 / 40 : ℝ) * ((bmrPolyQuartic x - 1 / 10000) * ykp2) ≤
        B * (79 / 40 : ℝ) * (bmrPolyQuartic x * bmrUpperLine (bmrPolyQuartic x)) :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    linarith
  have hsplit : bmrPolyQuarticDeriv x * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x +
        M * (2 : ℝ) ^ (2 * α) * B ^ k *
          (yprev ^ 2 - (79 / 40 : ℝ) * x * (bmrPolyQuartic x - 1 / 10000))) -
      (-(4 * (2 : ℝ) ^ (2 * (k : ℝ))) * (bmrPolyQuartic x - 1 / 10000) +
        M * (2 : ℝ) ^ (2 * α) * (B * B ^ k) *
          (x ^ 2 - (79 / 40 : ℝ) * (bmrPolyQuartic x - 1 / 10000) * ykp2)) =
      (bmrPolyQuarticDeriv x * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x) -
        (-(4 * (2 : ℝ) ^ (2 * (k : ℝ))) * (bmrPolyQuartic x - 1 / 10000))) +
      (M * (2 : ℝ) ^ (2 * α) * B ^ k) *
        (bmrPolyQuarticDeriv x *
          (yprev ^ 2 - (79 / 40 : ℝ) * x * (bmrPolyQuartic x - 1 / 10000)) -
          B * (x ^ 2 - (79 / 40 : ℝ) * (bmrPolyQuartic x - 1 / 10000) * ykp2)) := by ring
  rw [hsplit]
  nlinarith

private inductive BmrConstraintTag : Type
  | leftEnd
  | rightEnd
  | boxTop
  | upperSlant
  | lowerCurve
  deriving DecidableEq

/-- Forward invariance of the Barbato–Morandin–Romito rescaled damping region for an unforced
$N$-mode Galerkin trajectory ($\lambda = 2$, $2 < \beta \le \frac{5}{2}$, $N \ge 2$). -/
theorem bmr_invariant_region_galerkin {beta M t₀ : ℝ} {N : ℕ} {a : ℕ → ℝ}
    {v : ℝ → Fin N → ℝ}
    (hbeta1 : 2 < beta) (hbeta2 : beta ≤ 5 / 2) (hN : 2 ≤ N) (hM : 0 < M) (ht₀ : 0 ≤ t₀)
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1))
    (hv : IsUnforcedGalerkinTrajectory 2 beta N a v)
    (hN_large :
      M * (2 : ℝ) ^ (2 * bmrExponent beta) *
        (2 : ℝ) ^ ((beta - bmrExponent beta - 2) * (N : ℝ)) < 1 / 10)
    (hinit : ∀ i : Fin N,
      (2 : ℝ) ^ (bmrExponent beta * ((i.1 + 1 : ℕ) : ℝ)) * v t₀ i / M < 1 / 10) :
    ∀ t : ℝ, t₀ ≤ t → ∀ i : Fin N,
      v t i ≤ M * (2 : ℝ) ^ (-bmrExponent beta * ((i.1 + 1 : ℕ) : ℝ)) := by
  set α : ℝ := bmrExponent beta
  obtain ⟨_, _, _, hrho, hB_ge, hB_le⟩ := bmrExponent_properties hbeta1 hbeta2
  set B : ℝ := (2 : ℝ) ^ (beta - α)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos zero_lt_two _
  let Y : ℝ → ℕ → ℝ := bmrRescaledShell α M N v
  have hY_cont : ∀ k : ℕ, Continuous (fun s ↦ Y s k) :=
    continuous_bmrRescaledShell α M (fun i ↦ hv.continuous_coord i)
  have hY_nn : ∀ {s : ℝ}, 0 ≤ s → ∀ k : ℕ, 0 ≤ Y s k :=
    fun {s} hs k ↦ bmrRescaledShell_nonneg α hM (hv.nonneg zero_le_two ha_nonneg hs) k
  let tags : Finset BmrConstraintTag :=
    {.leftEnd, .rightEnd, .boxTop, .upperSlant, .lowerCurve}
  let I : Finset (ℕ × BmrConstraintTag) := (Finset.Icc 1 (N - 1)) ×ˢ tags
  have h1_mem_Icc : 1 ∈ Finset.Icc 1 (N - 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have htag_mem : ∀ tg : BmrConstraintTag, tg ∈ tags := fun tg ↦ by cases tg <;> simp [tags]
  have hI_ne : I.Nonempty := ⟨(1, .leftEnd), Finset.mem_product.2 ⟨h1_mem_Icc, htag_mem _⟩⟩
  let F : ℕ × BmrConstraintTag → ℝ → ℝ := fun p s ↦
    match p.2 with
    | .leftEnd => Y s 1 - 1 / 10
    | .rightEnd => Y s N - 1 / 10
    | .boxTop => Y s p.1 - 1
    | .upperSlant => Y s (p.1 + 1) - bmrUpperLine (Y s p.1)
    | .lowerCurve => bmrLowerCurve (Y s p.1) - 1 / 10000 - Y s (p.1 + 1)
  have hF_cont : ∀ p ∈ I, Continuous (F p) := by
    rintro ⟨k, tag⟩ _
    cases tag
    · exact (hY_cont 1).sub continuous_const
    · exact (hY_cont N).sub continuous_const
    · exact (hY_cont k).sub continuous_const
    · exact (hY_cont (k + 1)).sub ((continuous_const.mul (hY_cont k)).add continuous_const)
    · exact ((continuous_bmrLowerCurve.comp (hY_cont k)).sub continuous_const).sub
        (hY_cont (k + 1))
  have hY_t₀_lt : ∀ {k : ℕ}, 1 ≤ k → k ≤ N → Y t₀ k < 1 / 10 := fun {k} h1 h2 ↦ by
    dsimp only [Y, bmrRescaledShell]; simp only [h1, h2, ↓reduceDIte]
    have hi := hinit ⟨k - 1, by omega⟩
    have hk_eq : ((⟨k - 1, by omega⟩ : Fin N).1 + 1 : ℕ) = k := by dsimp; omega
    rw [hk_eq] at hi
    rwa [div_mul_eq_mul_div]
  have hF_init : ∀ p ∈ I, F p t₀ < 0 := by
    rintro ⟨k, tag⟩ hp
    rcases Finset.mem_Icc.1 (Finset.mem_product.1 hp).1 with ⟨hk1, hkN1⟩
    cases tag
    · dsimp only [F]; linarith [hY_t₀_lt le_rfl (by omega : 1 ≤ N)]
    · dsimp only [F]; linarith [hY_t₀_lt (by omega : 1 ≤ N) le_rfl]
    · dsimp only [F]; linarith [hY_t₀_lt hk1 (by omega : k ≤ N)]
    · dsimp only [F, bmrUpperLine]
      linarith [hY_t₀_lt (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ N), hY_nn ht₀ k]
    · dsimp only [F]
      rw [bmrLowerCurve_of_le (le_of_lt (hY_t₀_lt hk1 (by omega : k ≤ N)))]
      linarith [hY_nn ht₀ (k + 1)]
  intro T hT i
  have hall_neg : ∀ t ∈ Icc t₀ T, ∀ p ∈ I, F p t < 0 := by
    refine strict_invariance_of_active_deriv_neg hI_ne hF_cont hF_init ?_
    rintro ts ⟨ht₀_lt, _⟩ hclosed ⟨k, tag⟩ hp hzero
    have hts_nn : 0 ≤ ts := le_trans ht₀ (le_of_lt ht₀_lt)
    rcases Finset.mem_Icc.1 (Finset.mem_product.1 hp).1 with ⟨hk1, hkN1⟩
    have hYN_le : Y ts N ≤ 1 / 10 := by
      have h := hclosed (1, .rightEnd) (Finset.mem_product.2 ⟨h1_mem_Icc, htag_mem _⟩)
      dsimp only [F] at h; linarith
    have hYk_le_one : ∀ {m : ℕ}, 1 ≤ m → m ≤ N - 1 → Y ts m ≤ 1 := fun {m} hm1 hm2 ↦ by
      have h := hclosed (m, .boxTop)
        (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hm1, hm2⟩, htag_mem _⟩)
      dsimp only [F] at h; linarith
    have hY_upper : ∀ {m : ℕ}, 1 ≤ m → m ≤ N - 1 →
        Y ts (m + 1) ≤ bmrUpperLine (Y ts m) := fun {m} hm1 hm2 ↦ by
      have h := hclosed (m, .upperSlant)
        (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hm1, hm2⟩, htag_mem _⟩)
      dsimp only [F] at h; linarith
    have hY_lower : ∀ {m : ℕ}, 1 ≤ m → m ≤ N - 1 →
        bmrLowerCurve (Y ts m) - 1 / 10000 ≤ Y ts (m + 1) := fun {m} hm1 hm2 ↦ by
      have h := hclosed (m, .lowerCurve)
        (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hm1, hm2⟩, htag_mem _⟩)
      dsimp only [F] at h; linarith
    have hYprev_sq_le_one : ∀ {m : ℕ}, 1 ≤ m → m ≤ N → Y ts (m - 1) ^ 2 ≤ 1 :=
      fun {m} hm1 hmN ↦ by
        by_cases hm2 : 2 ≤ m
        · nlinarith [hYk_le_one (m := m - 1) (by omega) (by omega), hY_nn hts_nn (m - 1)]
        · have hm_eq : m = 1 := by omega
          subst hm_eq
          simp [Y, bmrRescaledShell_zero]
    cases tag
    · dsimp only [F] at hzero ⊢
      have hY1 : Y ts 1 = 1 / 10 := by linarith
      have hd := (hasDerivAt_bmrRescaledShell hM hts_nn le_rfl (by omega : 1 ≤ N) hrho hv
        |>.sub_const (1 / 10 : ℝ))
      refine ⟨_, ?_, hd⟩
      change -(2 : ℝ) ^ (2 * ((1 : ℕ) : ℝ)) * Y ts 1 +
        M * (2 : ℝ) ^ (2 * α) * B ^ 1 *
          (Y ts (1 - 1) ^ 2 - (79 / 40 : ℝ) * Y ts 1 * Y ts (1 + 1)) < 0
      rw [Nat.sub_self, show Y ts 0 = 0 from bmrRescaledShell_zero _ _ _ _ _, hY1,
        show (2 : ℝ) ^ (2 * ((1 : ℕ) : ℝ)) = 4 by norm_num]
      have hY2_nn : 0 ≤ Y ts 2 := hY_nn hts_nn 2
      have hMB_pos : 0 < M * (2 : ℝ) ^ (2 * α) * B ^ 1 := by positivity
      nlinarith
    · dsimp only [F] at hzero ⊢
      have hYN : Y ts N = 1 / 10 := by linarith
      have hd := (hasDerivAt_bmrRescaledShell hM hts_nn (by omega : 1 ≤ N) le_rfl hrho hv
        |>.sub_const (1 / 10 : ℝ))
      refine ⟨_, ?_, hd⟩
      change -(2 : ℝ) ^ (2 * (N : ℝ)) * Y ts N +
        M * (2 : ℝ) ^ (2 * α) * B ^ N *
          (Y ts (N - 1) ^ 2 - (79 / 40 : ℝ) * Y ts N * Y ts (N + 1)) < 0
      rw [hYN, show Y ts (N + 1) = 0 from bmrRescaledShell_of_gt _ _ (Nat.lt_succ_self N) _ _]
      have hsq_le : Y ts (N - 1) ^ 2 ≤ 1 := hYprev_sq_le_one (by omega) le_rfl
      have hMB_pos : 0 < M * (2 : ℝ) ^ (2 * α) * B ^ N := by positivity
      have hBN_lt : M * (2 : ℝ) ^ (2 * α) * B ^ N < (2 : ℝ) ^ (2 * (N : ℝ)) * (1 / 10) := by
        have hBN : B ^ N = (2 : ℝ) ^ ((beta - α) * (N : ℝ)) := by
          dsimp only [B]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
        have hrew : M * (2 : ℝ) ^ (2 * α) * B ^ N =
            (2 : ℝ) ^ (2 * (N : ℝ)) *
              (M * (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ ((beta - α - 2) * (N : ℝ))) := by
          rw [hBN]
          calc M * (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ ((beta - α) * (N : ℝ))
              = M * (2 : ℝ) ^ (2 * α) *
                  ((2 : ℝ) ^ (2 * (N : ℝ)) * (2 : ℝ) ^ ((beta - α - 2) * (N : ℝ))) := by
                congr 1; rw [← Real.rpow_add zero_lt_two]; congr 1; ring
            _ = (2 : ℝ) ^ (2 * (N : ℝ)) *
                  (M * (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ ((beta - α - 2) * (N : ℝ))) := by ring
        rw [hrew]
        exact mul_lt_mul_of_pos_left hN_large (Real.rpow_pos_of_pos zero_lt_two _)
      nlinarith
    · dsimp only [F] at hzero ⊢
      have hYk : Y ts k = 1 := by linarith
      have hd := (hasDerivAt_bmrRescaledShell hM hts_nn hk1 (by omega : k ≤ N) hrho hv
        |>.sub_const (1 : ℝ))
      refine ⟨_, ?_, hd⟩
      change -(2 : ℝ) ^ (2 * (k : ℝ)) * Y ts k +
        M * (2 : ℝ) ^ (2 * α) * B ^ k *
          (Y ts (k - 1) ^ 2 - (79 / 40 : ℝ) * Y ts k * Y ts (k + 1)) < 0
      have hsq_le : Y ts (k - 1) ^ 2 ≤ 1 := hYprev_sq_le_one hk1 (by omega)
      have hlow_k := hY_lower hk1 hkN1
      rw [hYk, bmrLowerCurve_of_gt (by norm_num)] at hlow_k
      dsimp only [bmrPolyQuartic] at hlow_k
      have hYkp1_ge : (6249 / 10000 : ℝ) ≤ Y ts (k + 1) := by linarith
      have hvisc_pos : 0 < (2 : ℝ) ^ (2 * (k : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
      have hMB_pos : 0 < M * (2 : ℝ) ^ (2 * α) * B ^ k := by positivity
      rw [hYk]
      nlinarith
    · dsimp only [F] at hzero ⊢
      set x : ℝ := Y ts k
      have hx0 : 0 ≤ x := hY_nn hts_nn k
      have hx1 : x ≤ 1 := hYk_le_one hk1 hkN1
      have hy_eq : Y ts (k + 1) = bmrUpperLine x := by linarith
      have hkN2 : k ≤ N - 2 := by
        by_contra hgt
        have hk_eq : k + 1 = N := by omega
        rw [hk_eq] at hy_eq
        dsimp only [bmrUpperLine] at hy_eq
        linarith
      have hd_k := hasDerivAt_bmrRescaledShell hM hts_nn hk1 (by omega : k ≤ N) hrho hv
      have hd_kp1 :=
        hasDerivAt_bmrRescaledShell hM hts_nn (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ N) hrho hv
      have hd_line : HasDerivAt (fun s ↦ bmrUpperLine (Y s k))
          ((7 / 20 : ℝ) * (-(2 : ℝ) ^ (2 * (k : ℝ)) * Y ts k +
            M * (2 : ℝ) ^ (2 * α) * B ^ k *
              (Y ts (k - 1) ^ 2 - (79 / 40 : ℝ) * Y ts k * Y ts (k + 1)))) ts := by
        dsimp only [bmrUpperLine]
        exact (hd_k.const_mul (7 / 20 : ℝ)).add_const (13 / 20 : ℝ)
      refine ⟨_, ?_, hd_kp1.sub hd_line⟩
      have hlow_kp1 := hY_lower (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ N - 1)
      have hy_gt : (1 / 10 : ℝ) < bmrUpperLine x := by dsimp only [bmrUpperLine]; linarith
      rw [hy_eq, bmrLowerCurve_of_gt hy_gt] at hlow_kp1
      change (-(2 : ℝ) ^ (2 * ((k + 1 : ℕ) : ℝ)) * Y ts (k + 1) +
          M * (2 : ℝ) ^ (2 * α) * B ^ (k + 1) *
            (Y ts (k + 1 - 1) ^ 2 - (79 / 40 : ℝ) * Y ts (k + 1) * Y ts (k + 1 + 1))) -
        (7 / 20 : ℝ) * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x +
          M * (2 : ℝ) ^ (2 * α) * B ^ k *
            (Y ts (k - 1) ^ 2 - (79 / 40 : ℝ) * x * Y ts (k + 1))) < 0
      rw [Nat.add_sub_cancel, hy_eq]
      exact bmrSlantDeriv_neg hM hB_ge hB_le hx0 hx1 hlow_kp1
    · dsimp only [F] at hzero ⊢
      set x : ℝ := Y ts k
      have hx1 : x ≤ 1 := hYk_le_one hk1 hkN1
      have hy_nn : 0 ≤ Y ts (k + 1) := hY_nn hts_nn (k + 1)
      have hcurve_ge : 1 / 10000 ≤ bmrLowerCurve x := by linarith
      have hx_gt : 1 / 10 < x := by
        by_contra hle
        rw [bmrLowerCurve_of_le (not_lt.1 hle)] at hcurve_ge
        linarith
      have hcurve_eq : bmrLowerCurve x = bmrPolyQuartic x := bmrLowerCurve_of_gt hx_gt
      have hderiv_eq : bmrLowerCurveDeriv x = bmrPolyQuarticDeriv x :=
        bmrLowerCurveDeriv_of_gt hx_gt
      have hy_eq : Y ts (k + 1) = bmrPolyQuartic x - 1 / 10000 := by linarith
      have hd_k := hasDerivAt_bmrRescaledShell hM hts_nn hk1 (by omega : k ≤ N) hrho hv
      have hd_kp1 :=
        hasDerivAt_bmrRescaledShell hM hts_nn (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ N) hrho hv
      have hd_low : HasDerivAt (fun s ↦ bmrLowerCurve (Y s k) - 1 / 10000)
          (bmrLowerCurveDeriv x * (-(2 : ℝ) ^ (2 * (k : ℝ)) * Y ts k +
            M * (2 : ℝ) ^ (2 * α) * B ^ k *
              (Y ts (k - 1) ^ 2 - (79 / 40 : ℝ) * Y ts k * Y ts (k + 1)))) ts :=
        ((hasDerivAt_bmrLowerCurve x).comp ts hd_k).sub_const (1 / 10000 : ℝ)
      refine ⟨_, ?_, hd_low.sub hd_kp1⟩
      have hYkp2_le : Y ts (k + 1 + 1) ≤ bmrUpperLine (bmrPolyQuartic x) := by
        by_cases hkN2 : k ≤ N - 2
        · have hup := hY_upper (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ N - 1)
          rw [hy_eq] at hup
          dsimp only [bmrUpperLine] at hup ⊢
          linarith
        · have hk_eq : k + 1 + 1 = N + 1 := by omega
          rw [hk_eq, show Y ts (N + 1) = 0 from
            bmrRescaledShell_of_gt _ _ (Nat.lt_succ_self N) _ _]
          have hq_nn : 0 ≤ bmrPolyQuartic x := by dsimp only [bmrPolyQuartic]; positivity
          dsimp only [bmrUpperLine]; linarith
      change bmrLowerCurveDeriv x * (-(2 : ℝ) ^ (2 * (k : ℝ)) * x +
          M * (2 : ℝ) ^ (2 * α) * B ^ k *
            (Y ts (k - 1) ^ 2 - (79 / 40 : ℝ) * x * Y ts (k + 1))) -
        (-(2 : ℝ) ^ (2 * ((k + 1 : ℕ) : ℝ)) * Y ts (k + 1) +
          M * (2 : ℝ) ^ (2 * α) * B ^ (k + 1) *
            (Y ts (k + 1 - 1) ^ 2 - (79 / 40 : ℝ) * Y ts (k + 1) * Y ts (k + 1 + 1))) < 0
      rw [hderiv_eq, Nat.add_sub_cancel, hy_eq]
      exact bmrLowDeriv_neg hM hB_ge hB_le hx_gt hx1 (by rwa [← hy_eq])
        (hYprev_sq_le_one hk1 (by omega)) (hY_nn hts_nn (k + 1 + 1)) hYkp2_le
  have hYT_le_one : Y T (i.1 + 1) ≤ 1 := by
    by_cases hiN : i.1 + 1 ≤ N - 1
    · have h := hall_neg T ⟨hT, le_rfl⟩ (i.1 + 1, .boxTop)
        (Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by omega, hiN⟩, htag_mem _⟩)
      dsimp only [F] at h; linarith
    · have hi_eq : i.1 + 1 = N := by omega
      rw [hi_eq]
      have h := hall_neg T ⟨hT, le_rfl⟩ (1, .rightEnd)
        (Finset.mem_product.2 ⟨h1_mem_Icc, htag_mem _⟩)
      dsimp only [F] at h; linarith
  have hv_eq := coord_eq_bmrRescaledShell α hM (by omega : 1 ≤ i.1 + 1) (by omega : i.1 + 1 ≤ N) v T
  have hidx_eq : (⟨(i.1 + 1) - 1, by omega⟩ : Fin N) = i := by ext; dsimp
  rw [hidx_eq] at hv_eq
  rw [hv_eq]
  calc M * (2 : ℝ) ^ (-α * ((i.1 + 1 : ℕ) : ℝ)) * Y T (i.1 + 1)
      ≤ M * (2 : ℝ) ^ (-α * ((i.1 + 1 : ℕ) : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hYT_le_one
          (mul_nonneg (le_of_lt hM) (Real.rpow_nonneg zero_le_two _))
    _ = M * (2 : ℝ) ^ (-α * ((i.1 + 1 : ℕ) : ℝ)) := mul_one _

/-! ### Global Leray–Hopf trajectory with instantaneous supercritical decay -/

/-- Existence of a global nonnegative Leray–Hopf trajectory for $\lambda = 2$ and
$2 < \beta \le \frac{5}{2}$ satisfying the instantaneous supercritical decay bound
$u_{n+1}(t) \le C_\tau \, 2^{-\alpha(\beta)(n + 1)}$ on $[\tau / 2, \infty)$ for all $\tau > 0$. -/
theorem exists_bmr_supercritical_lerayHopfSolution {beta : ℝ} {a : ℕ → ℝ}
    (hbeta1 : 2 < beta) (hbeta2 : beta ≤ 5 / 2)
    (ha_l2 : Summable (fun n : ℕ ↦ a (n + 1) ^ 2))
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1)) :
    ∃ u : ℕ → ℝ → ℝ,
      (∀ T : ℝ, 0 ≤ T → IsLerayHopfSolution 2 beta T a (fun _ _ ↦ 0) u) ∧
      (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → 0 ≤ u (n + 1) t) ∧
      (∀ τ : ℝ, 0 < τ → ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ, τ / 2 ≤ t → ∀ n : ℕ,
          u (n + 1) t ≤ C * (2 : ℝ) ^ (-bmrExponent beta * ((n + 1 : ℕ) : ℝ))) := by
  choose v hv using fun N : ℕ ↦ exists_unforcedGalerkinTrajectory (beta := beta) zero_le_two N a
  obtain ⟨u, φ, hφ_mono, hu_LH, hu_nn, hu_pt⟩ :=
    exists_global_unforced_lerayHopf_subseq zero_lt_two ha_l2 ha_nonneg v hv
  refine ⟨u, hu_LH, hu_nn, fun τ hτ ↦ ?_⟩
  set α : ℝ := bmrExponent beta
  obtain ⟨hα_pos, hα_le, hα_gap, _, _, _⟩ := bmrExponent_properties hbeta1 hbeta2
  set E₀ : ℝ := ∑' n : ℕ, a (n + 1) ^ 2
  have hE₀_nn : 0 ≤ E₀ := tsum_nonneg fun _ ↦ sq_nonneg _
  set C : ℝ := 20 * Real.sqrt (2 * E₀ / τ) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t ht n ↦ ?_⟩
  have ht_nn : 0 ≤ t := le_trans (by linarith) ht
  set q : ℝ := (2 : ℝ) ^ (-(1 / 240 : ℝ))
  have hq_lt_one : q < 1 := by
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  have hthresh_pos : 0 < (1 / 10 : ℝ) / (C * (2 : ℝ) ^ (2 * α)) := by positivity
  rcases exists_pow_lt_of_lt_one hthresh_pos hq_lt_one with ⟨N₀, hN₀⟩
  refine le_of_tendsto (hu_pt (n + 1) t ht_nn) ?_
  filter_upwards [eventually_ge_atTop (max (max 2 (n + 1)) N₀)] with j hj
  have hφ_ge : max (max 2 (n + 1)) N₀ ≤ φ j := le_trans hj (hφ_mono.id_le j)
  have hφ2 : 2 ≤ φ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hφ_ge
  have hnφ : n < φ j := lt_of_lt_of_le (Nat.lt_succ_self n)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hφ_ge)
  have hφN₀ : N₀ ≤ φ j := le_trans (le_max_right _ _) hφ_ge
  have hlarge : C * (2 : ℝ) ^ (2 * α) *
      (2 : ℝ) ^ ((beta - α - 2) * ((φ j : ℕ) : ℝ)) < 1 / 10 := by
    have hexp_le : (beta - α - 2) * ((φ j : ℕ) : ℝ) ≤ -(1 / 240 : ℝ) * (N₀ : ℝ) := by
      have hneg : beta - α - 2 ≤ -(1 / 240 : ℝ) := by linarith
      have hcast_le : (N₀ : ℝ) ≤ (φ j : ℝ) := Nat.cast_le.2 hφN₀
      have h1 : (beta - α - 2) * (φ j : ℝ) ≤ (-(1 / 240 : ℝ)) * (φ j : ℝ) :=
        mul_le_mul_of_nonneg_right hneg (Nat.cast_nonneg _)
      have h2 : (-(1 / 240 : ℝ)) * (φ j : ℝ) ≤ (-(1 / 240 : ℝ)) * (N₀ : ℝ) := by linarith
      exact le_trans h1 h2
    have hrpow_le : (2 : ℝ) ^ ((beta - α - 2) * ((φ j : ℕ) : ℝ)) ≤ q ^ N₀ := by
      have hq_pow : q ^ N₀ = (2 : ℝ) ^ (-(1 / 240 : ℝ) * (N₀ : ℝ)) := by
        dsimp only [q]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
      rw [hq_pow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hlt_q : C * (2 : ℝ) ^ (2 * α) * q ^ N₀ < 1 / 10 := by
      have hm := mul_lt_mul_of_pos_left hN₀ (show 0 < C * (2 : ℝ) ^ (2 * α) by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) hlt_q
  obtain ⟨t₀, ht₀_mem, ht₀_h1⟩ := (hv (φ j)).exists_good_h1_time zero_le_two ha_l2 hτ
  have hinit_j : ∀ i : Fin (φ j),
      (2 : ℝ) ^ (α * ((i.1 + 1 : ℕ) : ℝ)) * v (φ j) t₀ i / C < 1 / 10 := fun i ↦ by
    have hsingle : (2 : ℝ) ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v (φ j) t₀ i ^ 2 ≤ 2 * E₀ / τ :=
      le_trans (Finset.single_le_sum
        (fun (l : Fin (φ j)) _ ↦ mul_nonneg
          (Real.rpow_nonneg zero_le_two (2 * ((l.1 + 1 : ℕ) : ℝ))) (sq_nonneg (v (φ j) t₀ l)))
        (Finset.mem_univ i)) ht₀_h1
    have hvi_nn : 0 ≤ v (φ j) t₀ i :=
      (hv (φ j)).nonneg zero_le_two ha_nonneg (le_of_lt ht₀_mem.1) i
    have hsq_prod : ((2 : ℝ) ^ (((i.1 + 1 : ℕ) : ℝ)) * v (φ j) t₀ i) ^ 2 ≤ 2 * E₀ / τ := by
      have hrew : ((2 : ℝ) ^ (((i.1 + 1 : ℕ) : ℝ)) * v (φ j) t₀ i) ^ 2 =
          (2 : ℝ) ^ (2 * ((i.1 + 1 : ℕ) : ℝ)) * v (φ j) t₀ i ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]
        congr 2; push_cast; ring
      rwa [hrew]
    have hprod_le : (2 : ℝ) ^ (((i.1 + 1 : ℕ) : ℝ)) * v (φ j) t₀ i ≤
        Real.sqrt (2 * E₀ / τ) := by
      have hprod_nn : 0 ≤ (2 : ℝ) ^ (((i.1 + 1 : ℕ) : ℝ)) * v (φ j) t₀ i := by positivity
      rw [← Real.sqrt_sq hprod_nn]
      exact Real.sqrt_le_sqrt hsq_prod
    have hα_rpow_le : (2 : ℝ) ^ (α * ((i.1 + 1 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (((i.1 + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [show (0 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) by positivity])
    have hnum_le : (2 : ℝ) ^ (α * ((i.1 + 1 : ℕ) : ℝ)) * v (φ j) t₀ i ≤
        Real.sqrt (2 * E₀ / τ) :=
      le_trans (mul_le_mul_of_nonneg_right hα_rpow_le hvi_nn) hprod_le
    rw [div_lt_iff₀ hC_pos]
    dsimp only [C]
    linarith [Real.sqrt_nonneg (2 * E₀ / τ)]
  have hinv := bmr_invariant_region_galerkin hbeta1 hbeta2 hφ2 hC_pos (le_of_lt ht₀_mem.1)
    ha_nonneg (hv (φ j)) hlarge hinit_j t (le_trans (le_of_lt ht₀_mem.2) ht) ⟨n, hnφ⟩
  rwa [unforcedGalerkinShell_succ_of_lt hnφ t]

end DyadicModel

end
