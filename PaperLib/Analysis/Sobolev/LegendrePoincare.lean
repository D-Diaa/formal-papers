module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Weighted Legendre–Poincaré Inequality on `[0, 1]`

Establishes the sharp degenerate-weight Poincaré inequality on `[0, 1]` with Legendre weight
$z (1 - z)$:
$$\int_0^1 \left(f(z) - \int_0^1 f(y)\,dy\right)^2 dz
  \le \frac{1}{2} \int_0^1 z (1 - z) (f'(z))^2\,dz$$
for any function $f : \mathbb{R} \to \mathbb{R}$ differentiable on $(0, 1)$ with locally
integrable derivative $f'$ on $(0, 1)$ satisfying
$\int_0^1 z (1 - z) (f'(z))^2\,dz < \infty$, together with automatic $L^1(0, 1)$ and
$L^2(0, 1)$ integrability of $f$.

The proof expands clamped truncations $f_\delta(z) = f(\max(\delta, \min(1 - \delta, z)))$ in the
$L^2([0, 1])$-orthonormal shifted Legendre basis `Polynomial.shiftedLegendreOrthonormal`, uses the
Sturm–Liouville ODE $(z(1 - z) \varphi_m'(z))' = -m(m + 1) \varphi_m(z)$ to establish weighted
orthogonality of $\{\varphi_m'\}$ and exact integration-by-parts identities without boundary
contributions, passes to the limit in the polynomial degree via Parseval's identity, and lets
$\delta \to 0^+$ via dominated convergence with a uniform logarithmic $L^2$ majorant derived from
Cauchy–Schwarz.

## Main declarations

* `MeasureTheory.integrableOn_of_weighted_deriv_sq`,
  `MeasureTheory.integrableOn_sq_of_weighted_deriv_sq`,
  `MeasureTheory.integrableOn_sub_integral_sq_of_weighted_deriv_sq`: automatic $L^1(0, 1)$ and
  $L^2(0, 1)$ integrability from finite weighted Dirichlet energy
  $\int_0^1 z(1 - z)(f'(z))^2\,dz < \infty$.
* `MeasureTheory.integral_sub_integral_sq_le_half_weighted_deriv_sq`: sharp weighted
  Legendre–Poincaré inequality on `[0, 1]` for `HasDerivAt` functions.
* `MeasureTheory.integral_sub_integral_sq_le_half_weighted_deriv_sq_of_deriv`,
  `MeasureTheory.integral_sub_integral_sq_le_half_weighted_deriv_sq_of_contDiffOn_Ioo`,
  `MeasureTheory.integral_sub_integral_sq_le_half_weighted_deriv_sq_of_contDiffOn_Icc`:
  corollaries formulated with `deriv f` and `ContDiffOn ℝ 1`.
* `MeasureTheory.integral_sub_integral_sq_eq_half_weighted_deriv_sq_id`,
  `MeasureTheory.exists_contDiff_weighted_poincare_sharp`,
  `MeasureTheory.integral_sub_integral_sq_lt_half_weighted_deriv_sq_sq`: equality witness
  ($f(z) = z$), constant sharpness ($c < 1/2$), and strict inequality witness ($f(z) = z^2$).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Polynomial Set TopologicalSpace
open scoped Real Topology

/-! ### Shifted Legendre Sturm–Liouville ODE and weighted derivative orthogonality -/

section ShiftedLegendreSturmLiouville

private def shiftedLegendreDeriv (m : ℕ) (z : ℝ) : ℝ :=
  2 * Real.sqrt (2 * (m : ℝ) + 1) * (derivative (legendre m)).eval (2 * z - 1)

private lemma hasDerivAt_shiftedLegendreOrthonormal (m : ℕ) (z : ℝ) :
    HasDerivAt (shiftedLegendreOrthonormal m) (shiftedLegendreDeriv m z) z := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have heval := ((legendre m).hasDerivAt (2 * z - 1)).comp z hlin
  refine (heval.const_mul (Real.sqrt (2 * (m : ℝ) + 1))).congr_deriv ?_
  dsimp only [shiftedLegendreDeriv]
  ring

private lemma hasDerivAt_shiftedLegendreDeriv (m : ℕ) (z : ℝ) :
    HasDerivAt (shiftedLegendreDeriv m)
      (4 * Real.sqrt (2 * (m : ℝ) + 1) * (derivative^[2] (legendre m)).eval (2 * z - 1)) z := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  have heval := ((derivative (legendre m)).hasDerivAt (2 * z - 1)).comp z hlin
  refine (heval.const_mul (2 * Real.sqrt (2 * (m : ℝ) + 1))).congr_deriv ?_
  rw [Function.iterate_succ_apply', Function.iterate_one]
  ring

private lemma continuous_shiftedLegendreDeriv (m : ℕ) :
    Continuous (shiftedLegendreDeriv m) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_shiftedLegendreDeriv m z).continuousAt

/-- Shifted Legendre Sturm–Liouville identity on `ℝ`:
`(z * (1 - z) * φ_m'(z))' = -m * (m + 1) * φ_m(z)`. -/
private lemma hasDerivAt_weight_mul_shiftedLegendreDeriv (m : ℕ) (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * (1 - x) * shiftedLegendreDeriv m x)
      (-((m : ℝ) * (m + 1)) * shiftedLegendreOrthonormal m z) z := by
  have hw : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * z) z := by
    have h1 := (hasDerivAt_id z).fun_mul
      ((hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z))
    exact h1.congr_deriv (by simp; ring)
  have hprod := hw.fun_mul (hasDerivAt_shiftedLegendreDeriv m z)
  refine hprod.congr_deriv ?_
  have hode := congr_arg (Polynomial.eval (2 * z - 1)) (legendre_ode m)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero] at hode
  rw [shiftedLegendreOrthonormal_apply]
  dsimp only [shiftedLegendreDeriv]
  linear_combination (Real.sqrt (2 * (m : ℝ) + 1)) * hode

private lemma integral_weight_mul_shiftedLegendreDeriv_mul (m k : ℕ) :
    ∫ z in (0 : ℝ)..1, z * (1 - z) * shiftedLegendreDeriv m z * shiftedLegendreDeriv k z =
      if m = k then (m : ℝ) * (m + 1) else 0 := by
  let H : ℝ → ℝ := fun z ↦
    (z * (1 - z) * shiftedLegendreDeriv m z) * shiftedLegendreOrthonormal k z
  let u : ℝ → ℝ := fun z ↦
    -((m : ℝ) * (m + 1)) * shiftedLegendreOrthonormal m z * shiftedLegendreOrthonormal k z
  let v : ℝ → ℝ := fun z ↦
    z * (1 - z) * shiftedLegendreDeriv m z * shiftedLegendreDeriv k z
  have hu : IntervalIntegrable u volume 0 1 := by
    have hc : Continuous u := by
      dsimp only [u]
      exact (continuous_const.mul (continuous_shiftedLegendreOrthonormal m)).mul
        (continuous_shiftedLegendreOrthonormal k)
    exact hc.intervalIntegrable 0 1
  have hv : IntervalIntegrable v volume 0 1 := by
    have hc : Continuous v := by
      dsimp only [v]
      exact (((continuous_id.mul (continuous_const.sub continuous_id)).mul
        (continuous_shiftedLegendreDeriv m)).mul (continuous_shiftedLegendreDeriv k))
    exact hc.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := H) (f' := fun z ↦ u z + v z)
    (fun z _ ↦ (hasDerivAt_weight_mul_shiftedLegendreDeriv m z).mul
      (hasDerivAt_shiftedLegendreOrthonormal k z))
    (hu.add hv)
  rw [intervalIntegral.integral_add hu hv] at hftc
  have hH0 : H 0 = 0 := by simp [H]
  have hH1 : H 1 = 0 := by simp [H]
  rw [hH1, hH0, sub_self] at hftc
  have hu_eq : ∫ z in (0 : ℝ)..1, u z =
      -((m : ℝ) * (m + 1)) *
        ∫ z in (0 : ℝ)..1, shiftedLegendreOrthonormal m z * shiftedLegendreOrthonormal k z := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext z; dsimp only [u]; ring
  rw [hu_eq, integral_shiftedLegendreOrthonormal_mul] at hftc
  split_ifs at hftc ⊢ <;> linarith

end ShiftedLegendreSturmLiouville

/-! ### Clamped truncation and Legendre–Poincaré inequality for clamped functions -/

section ClampedPoincare

private def clampFun (f : ℝ → ℝ) (δ z : ℝ) : ℝ :=
  f (max δ (min (1 - δ) z))

private lemma clampArg_mem_Icc {δ : ℝ} (hδ : δ < 1 / 4) (z : ℝ) :
    max δ (min (1 - δ) z) ∈ Icc δ (1 - δ) := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private lemma clampFun_eq_left {f : ℝ → ℝ} {δ z : ℝ} (hδ : δ < 1 / 4) (hz : z ≤ δ) :
    clampFun f δ z = f δ := by
  dsimp only [clampFun]
  have hmin : min (1 - δ) z = z := min_eq_right (by linarith)
  rw [hmin, max_eq_left hz]

private lemma clampFun_eq_self {f : ℝ → ℝ} {δ z : ℝ} (hz1 : δ ≤ z) (hz2 : z ≤ 1 - δ) :
    clampFun f δ z = f z := by
  dsimp only [clampFun]
  rw [min_eq_right hz2, max_eq_right hz1]

private lemma clampFun_eq_right {f : ℝ → ℝ} {δ z : ℝ} (hδ : δ < 1 / 4) (hz : 1 - δ ≤ z) :
    clampFun f δ z = f (1 - δ) := by
  dsimp only [clampFun]
  rw [min_eq_left hz, max_eq_right (by linarith)]

private lemma continuous_clampFun {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    Continuous (clampFun f δ) := by
  have harg : Continuous (fun z : ℝ ↦ max δ (min (1 - δ) z)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmaps : MapsTo (fun z : ℝ ↦ max δ (min (1 - δ) z)) univ (Ioo 0 1) := fun z _ ↦ by
    have hmem := clampArg_mem_Icc hδ4 z
    exact ⟨lt_of_lt_of_le hδ0 hmem.1, lt_of_le_of_lt hmem.2 (by linarith)⟩
  exact continuousOn_univ.mp (hf.comp harg.continuousOn hmaps)

private lemma mul_legendreCoeff_clampFun_eq {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (m : ℕ) :
    (m : ℝ) * (m + 1) * legendreCoeff (clampFun f δ) m =
      ∫ z in δ..(1 - δ), z * (1 - z) * f' z * shiftedLegendreDeriv m z := by
  have hf_cont : ContinuousOn f (Ioo 0 1) :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  have hcl_cont : Continuous (clampFun f δ) := continuous_clampFun hf_cont hδ0 hδ4
  let w : ℝ → ℝ := fun z ↦ z * (1 - z) * shiftedLegendreDeriv m z
  let w' : ℝ → ℝ := fun z ↦ -((m : ℝ) * (m + 1)) * shiftedLegendreOrthonormal m z
  have hw_cont : Continuous w :=
    (continuous_id.mul (continuous_const.sub continuous_id)).mul (continuous_shiftedLegendreDeriv m)
  have hw'_cont : Continuous w' :=
    continuous_const.mul (continuous_shiftedLegendreOrthonormal m)
  have hw_deriv : ∀ z, HasDerivAt w (w' z) z :=
    hasDerivAt_weight_mul_shiftedLegendreDeriv m
  have hsplit1 :
      ∫ z in (0 : ℝ)..1, clampFun f δ z * w' z =
        (∫ z in (0 : ℝ)..δ, clampFun f δ z * w' z) +
          ∫ z in δ..1, clampFun f δ z * w' z :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcl_cont.mul hw'_cont).intervalIntegrable 0 δ)
      ((hcl_cont.mul hw'_cont).intervalIntegrable δ 1)).symm
  have hsplit2 :
      ∫ z in δ..1, clampFun f δ z * w' z =
        (∫ z in δ..(1 - δ), clampFun f δ z * w' z) +
          ∫ z in (1 - δ)..1, clampFun f δ z * w' z :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hcl_cont.mul hw'_cont).intervalIntegrable δ (1 - δ))
      ((hcl_cont.mul hw'_cont).intervalIntegrable (1 - δ) 1)).symm
  have hleft : ∫ z in (0 : ℝ)..δ, clampFun f δ z * w' z = f δ * w δ := by
    have hcongr : ∫ z in (0 : ℝ)..δ, clampFun f δ z * w' z =
        ∫ z in (0 : ℝ)..δ, f δ * w' z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le hδ0.le] at hz
      rw [clampFun_eq_left hδ4 hz.2]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hw_deriv z)
        (hw'_cont.intervalIntegrable 0 δ)]
    have hw0 : w 0 = 0 := by simp [w]
    rw [hw0, sub_zero]
  have hright : ∫ z in (1 - δ)..1, clampFun f δ z * w' z = -(f (1 - δ) * w (1 - δ)) := by
    have hcongr : ∫ z in (1 - δ)..1, clampFun f δ z * w' z =
        ∫ z in (1 - δ)..1, f (1 - δ) * w' z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le (by linarith)] at hz
      rw [clampFun_eq_right hδ4 hz.1]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hw_deriv z)
        (hw'_cont.intervalIntegrable (1 - δ) 1)]
    have hw1 : w 1 = 0 := by simp [w]
    rw [hw1]; ring
  have hmid :
      (∫ z in δ..(1 - δ), f' z * w z) + ∫ z in δ..(1 - δ), clampFun f δ z * w' z =
        f (1 - δ) * w (1 - δ) - f δ * w δ := by
    have hcongr : ∫ z in δ..(1 - δ), clampFun f δ z * w' z =
        ∫ z in δ..(1 - δ), f z * w' z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le (by linarith)] at hz
      rw [clampFun_eq_self hz.1 hz.2]
    rw [hcongr]
    have h1 : IntervalIntegrable (fun z ↦ f' z * w z) volume δ (1 - δ) :=
      (hloc δ (1 - δ) hδ0 (by linarith) (by linarith)).mul_continuousOn hw_cont.continuousOn
    have hsub_Icc : Icc δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 := fun z hz ↦
      ⟨lt_of_lt_of_le hδ0 hz.1, lt_of_le_of_lt hz.2 (by linarith)⟩
    have h2 : IntervalIntegrable (fun z ↦ f z * w' z) volume δ (1 - δ) :=
      ((hf_cont.mono hsub_Icc).mul hw'_cont.continuousOn).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ f z * w z)
      (fun z hz ↦ ?_) (h1.add h2)
    rw [uIcc_of_le (by linarith)] at hz
    exact (hderiv z (hsub_Icc hz)).fun_mul (hw_deriv z)
  have htot : ∫ z in (0 : ℝ)..1, clampFun f δ z * w' z =
      -(∫ z in δ..(1 - δ), f' z * w z) := by
    linarith [hsplit1, hsplit2, hleft, hright, hmid]
  have hcoeff : ∫ z in (0 : ℝ)..1, clampFun f δ z * w' z =
      -((m : ℝ) * (m + 1)) * legendreCoeff (clampFun f δ) m := by
    rw [legendreCoeff_def, ← intervalIntegral.integral_const_mul]
    congr 1; ext z; dsimp only [w']; ring
  have hmul_eq : ∫ z in δ..(1 - δ), f' z * w z =
      ∫ z in δ..(1 - δ), z * (1 - z) * f' z * shiftedLegendreDeriv m z := by
    congr 1; ext z; dsimp only [w]; ring
  linarith [htot, hcoeff, hmul_eq]

private lemma sum_weighted_legendreCoeff_sq_le {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (f' z) ^ 2) (Ioo 0 1) volume)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (N : ℕ) :
    ∑ m ∈ Finset.range N, (m : ℝ) * (m + 1) * (legendreCoeff (clampFun f δ) m) ^ 2 ≤
      ∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2 := by
  let c : ℕ → ℝ := legendreCoeff (clampFun f δ)
  let S : ℝ → ℝ := fun z ↦ ∑ m ∈ Finset.range N, c m * shiftedLegendreDeriv m z
  let g : ℝ → ℝ := (Ioo δ (1 - δ)).indicator f'
  have hS_cont : Continuous S :=
    continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_shiftedLegendreDeriv m)
  have hsub : Ioo δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 := fun z hz ↦
    ⟨hδ0.trans hz.1, hz.2.trans (by linarith)⟩
  have hg2_eq : ∀ z, z * (1 - z) * (g z) ^ 2 =
      (Ioo δ (1 - δ)).indicator (fun t ↦ t * (1 - t) * (f' t) ^ 2) z := fun z ↦ by
    by_cases hz : z ∈ Ioo δ (1 - δ)
    · simp [g, hz]
    · simp [g, hz]
  have hg2_int_Ioo : IntegrableOn (fun z ↦ z * (1 - z) * (g z) ^ 2) (Ioo 0 1) volume := by
    simp_rw [hg2_eq]
    exact hint.indicator measurableSet_Ioo
  have hg2_int : IntervalIntegrable (fun z ↦ z * (1 - z) * (g z) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hg2_int_Ioo
  have hgS_eq : ∀ z, z * (1 - z) * g z * S z =
      (Ioo δ (1 - δ)).indicator (fun t ↦ t * (1 - t) * f' t * S t) z := fun z ↦ by
    by_cases hz : z ∈ Ioo δ (1 - δ)
    · simp [g, hz]
    · simp [g, hz]
  have hf'S_int : IntervalIntegrable (fun z ↦ z * (1 - z) * f' z * S z) volume δ (1 - δ) := by
    have hc : Continuous (fun z : ℝ ↦ z * (1 - z) * S z) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).mul hS_cont
    have h1 := (hloc δ (1 - δ) hδ0 (by linarith) (by linarith)).mul_continuousOn hc.continuousOn
    refine h1.congr fun z _ ↦ ?_
    ring
  have hgS_int : IntervalIntegrable (fun z ↦ z * (1 - z) * g z * S z) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    simp_rw [hgS_eq]
    have h1 : IntegrableOn (fun t ↦ t * (1 - t) * f' t * S t) (Ioo δ (1 - δ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hf'S_int
    exact (h1.integrable_indicator measurableSet_Ioo).integrableOn
  have hS2_int : IntervalIntegrable (fun z ↦ z * (1 - z) * (S z) ^ 2) volume 0 1 := by
    have hc : Continuous (fun z : ℝ ↦ z * (1 - z) * (S z) ^ 2) :=
      (continuous_id.mul (continuous_const.sub continuous_id)).mul (hS_cont.pow 2)
    exact hc.intervalIntegrable 0 1
  have hnonneg : 0 ≤ ∫ z in (0 : ℝ)..1, z * (1 - z) * (g z - S z) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun z hz ↦
      mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) (sq_nonneg _)
  have hexpand :
      (fun z ↦ z * (1 - z) * (g z - S z) ^ 2) =
        fun z ↦ z * (1 - z) * (g z) ^ 2 - 2 * (z * (1 - z) * g z * S z) +
          z * (1 - z) * (S z) ^ 2 := by
    ext z; ring
  rw [hexpand, intervalIntegral.integral_add (hg2_int.sub (hgS_int.const_mul 2)) hS2_int,
    intervalIntegral.integral_sub hg2_int (hgS_int.const_mul 2),
    intervalIntegral.integral_const_mul] at hnonneg
  have hg2_le : ∫ z in (0 : ℝ)..1, z * (1 - z) * (g z) ^ 2 ≤
      ∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on hg2_int_Ioo hint measurableSet_Ioo fun z hz ↦ ?_
    rw [hg2_eq]
    by_cases hzm : z ∈ Ioo δ (1 - δ)
    · simp [hzm]
    · simp only [indicator_of_notMem hzm]
      exact mul_nonneg (mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le)) (sq_nonneg _)
  have hcross : ∫ z in (0 : ℝ)..1, z * (1 - z) * g z * S z =
      ∑ m ∈ Finset.range N, (m : ℝ) * (m + 1) * (c m) ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp_rw [hgS_eq]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have hfun : (fun z ↦ z * (1 - z) * f' z * S z) =
        fun z ↦ ∑ m ∈ Finset.range N, c m * (z * (1 - z) * f' z * shiftedLegendreDeriv m z) := by
      ext z; dsimp only [S]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun m _ ↦ ?_]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_const_mul,
        ← mul_legendreCoeff_clampFun_eq hderiv hloc hδ0 hδ4 m]
      dsimp only [c]; ring
    · have hc : Continuous (fun z : ℝ ↦ c m * (z * (1 - z) * shiftedLegendreDeriv m z)) :=
        continuous_const.mul ((continuous_id.mul (continuous_const.sub continuous_id)).mul
          (continuous_shiftedLegendreDeriv m))
      have hm := (hloc δ (1 - δ) hδ0 (by linarith) (by linarith)).mul_continuousOn hc.continuousOn
      exact hm.congr fun z _ ↦ by ring
  have hS2_eq : ∫ z in (0 : ℝ)..1, z * (1 - z) * (S z) ^ 2 =
      ∑ m ∈ Finset.range N, (m : ℝ) * (m + 1) * (c m) ^ 2 := by
    have hfun : (fun z ↦ z * (1 - z) * (S z) ^ 2) =
        fun z ↦ ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (c m * c k) * (z * (1 - z) * shiftedLegendreDeriv m z * shiftedLegendreDeriv k z) := by
      ext z; dsimp only [S]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hcont_term : ∀ m k, Continuous (fun z : ℝ ↦
        c m * c k * (z * (1 - z) * shiftedLegendreDeriv m z * shiftedLegendreDeriv k z)) :=
      fun m k ↦ continuous_const.mul
        (((continuous_id.mul (continuous_const.sub continuous_id)).mul
          (continuous_shiftedLegendreDeriv m)).mul (continuous_shiftedLegendreDeriv k))
    rw [hfun, intervalIntegral.integral_finsetSum fun m _ ↦
      (continuous_finsetSum _ fun k _ ↦ hcont_term m k).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hcont_term m k).intervalIntegrable 0 1]
    simp_rw [intervalIntegral.integral_const_mul, integral_weight_mul_shiftedLegendreDeriv_mul]
    rw [Finset.sum_eq_single m (fun _ _ hkm ↦ by simp [Ne.symm hkm]) (fun h ↦ absurd hm h)]
    simp only [↓reduceIte]; ring
  linarith

private lemma integral_sub_integral_sq_eq_sub_sq {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1)
    (hg2 : IntervalIntegrable (fun z ↦ (g z) ^ 2) volume 0 1) :
    ∫ z in (0 : ℝ)..1, (g z - ∫ y in (0 : ℝ)..1, g y) ^ 2 =
      (∫ z in (0 : ℝ)..1, (g z) ^ 2) - (∫ y in (0 : ℝ)..1, g y) ^ 2 := by
  set μ : ℝ := ∫ y in (0 : ℝ)..1, g y
  have hfun : (fun z ↦ (g z - μ) ^ 2) = fun z ↦ (g z) ^ 2 - 2 * μ * g z + μ ^ 2 := by
    ext z; ring
  rw [hfun, intervalIntegral.integral_add (hg2.sub (hg.const_mul (2 * μ))) intervalIntegrable_const,
    intervalIntegral.integral_sub hg2 (hg.const_mul (2 * μ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]
  ring

private lemma clampFun_poincare {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (f' z) ^ 2) (Ioo 0 1) volume)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    (∫ z in (0 : ℝ)..1, (clampFun f δ z) ^ 2) - (∫ z in (0 : ℝ)..1, clampFun f δ z) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2 := by
  have hf_cont : ContinuousOn f (Ioo 0 1) :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  have hcl_cont : Continuous (clampFun f δ) := continuous_clampFun hf_cont hδ0 hδ4
  have hcl_int : IntervalIntegrable (clampFun f δ) volume 0 1 := hcl_cont.intervalIntegrable 0 1
  have hcl2_int : IntervalIntegrable (fun z ↦ (clampFun f δ z) ^ 2) volume 0 1 :=
    (hcl_cont.pow 2).intervalIntegrable 0 1
  have hc0 : legendreCoeff (clampFun f δ) 0 = ∫ z in (0 : ℝ)..1, clampFun f δ z := by
    simp [legendreCoeff_def]
  have hbound : ∀ n : ℕ,
      (∑ m ∈ Finset.range (n + 1), (legendreCoeff (clampFun f δ) m) ^ 2) -
          (legendreCoeff (clampFun f δ) 0) ^ 2 ≤
        (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2 := by
    intro n
    have hsum := sum_weighted_legendreCoeff_sq_le hderiv hloc hint hδ0 hδ4 (n + 1)
    rw [Finset.sum_range_succ'] at hsum ⊢
    simp only [Nat.cast_zero, zero_mul, add_zero, add_sub_cancel_right] at hsum ⊢
    have h2 : 2 * ∑ m ∈ Finset.range n, (legendreCoeff (clampFun f δ) (m + 1)) ^ 2 ≤
        ∑ m ∈ Finset.range n,
          ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) *
            (legendreCoeff (clampFun f δ) (m + 1)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hm : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) := by
        push_cast; nlinarith
      exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    linarith
  have htend_err :
      Tendsto
        (fun n ↦ ∫ z in (0 : ℝ)..1, (clampFun f δ z - legendreProj (n + 1) (clampFun f δ) z) ^ 2)
        atTop (nhds 0) :=
    (tendsto_integral_sub_legendreProj_sq hcl_cont.continuousOn).comp (tendsto_add_atTop_nat 1)
  have htend_sum :
      Tendsto (fun n ↦
          (∑ m ∈ Finset.range (n + 1), (legendreCoeff (clampFun f δ) m) ^ 2) -
            (legendreCoeff (clampFun f δ) 0) ^ 2)
        atTop (nhds ((∫ z in (0 : ℝ)..1, (clampFun f δ z) ^ 2) -
          (legendreCoeff (clampFun f δ) 0) ^ 2)) := by
    have hpy : ∀ n : ℕ,
        (∑ m ∈ Finset.range (n + 1), (legendreCoeff (clampFun f δ) m) ^ 2) -
            (legendreCoeff (clampFun f δ) 0) ^ 2 =
          ((∫ z in (0 : ℝ)..1, (clampFun f δ z) ^ 2) - (legendreCoeff (clampFun f δ) 0) ^ 2) -
            ∫ z in (0 : ℝ)..1, (clampFun f δ z - legendreProj (n + 1) (clampFun f δ) z) ^ 2 :=
      fun n ↦ by linarith [integral_sub_legendreProj_sq_add_sum_sq hcl_int hcl2_int (n + 1)]
    simp_rw [hpy]
    simpa using tendsto_const_nhds.sub htend_err
  rw [← hc0]
  exact le_of_tendsto htend_sum (Eventually.of_forall hbound)

end ClampedPoincare

/-! ### Logarithmic majorant and dominated convergence -/

section DominatedConvergence

private lemma intervalIntegral_cauchy_schwarz {u v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu2 : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume a b)
    (hv2 : IntervalIntegrable (fun t ↦ (v t) ^ 2) volume a b)
    (huv : IntervalIntegrable (fun t ↦ u t * v t) volume a b) :
    (∫ t in a..b, u t * v t) ^ 2 ≤
      (∫ t in a..b, (u t) ^ 2) * ∫ t in a..b, (v t) ^ 2 := by
  set A : ℝ := ∫ t in a..b, (u t) ^ 2
  set B : ℝ := ∫ t in a..b, u t * v t
  set C : ℝ := ∫ t in a..b, (v t) ^ 2
  have hquad : ∀ s : ℝ, 0 ≤ s ^ 2 * A + 2 * s * B + C := fun s ↦ by
    have hnn : 0 ≤ ∫ t in a..b, (s * u t + v t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
    have hexp : (fun t ↦ (s * u t + v t) ^ 2) =
        fun t ↦ s ^ 2 * (u t) ^ 2 + (2 * s) * (u t * v t) + (v t) ^ 2 := by
      ext t; ring
    rw [hexp, intervalIntegral.integral_add ((hu2.const_mul (s ^ 2)).add (huv.const_mul (2 * s)))
        hv2, intervalIntegral.integral_add (hu2.const_mul (s ^ 2)) (huv.const_mul (2 * s)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hB
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [← hA0] at h1
      have h2 : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hB]
      linarith
    rw [hB0, ← hA0]; simp
  · have h1 := hquad (-B / A)
    have h2 : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨h1, _⟩ | ⟨_, h1⟩
    · linarith
    · linarith

private lemma sq_sub_half_le_of_le_half {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (f' z) ^ 2) (Ioo 0 1) volume)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    (f x - f (1 / 2)) ^ 2 ≤
      2 * (∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2) * (-Real.log x) := by
  have hftc : f (1 / 2) - f x = ∫ t in x..(1 / 2 : ℝ), f' t := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_)
      (hloc x (1 / 2) hx0 hx1 (by norm_num))).symm
    rw [uIcc_of_le hx1] at ht
    exact hderiv t ⟨lt_of_lt_of_le hx0 ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  have habs : |f x - f (1 / 2)| ≤ ∫ t in x..(1 / 2 : ℝ), |f' t| := by
    rw [abs_sub_comm, hftc]
    exact intervalIntegral.abs_integral_le_integral_abs hx1
  have hsq : (f x - f (1 / 2)) ^ 2 ≤ (∫ t in x..(1 / 2 : ℝ), |f' t|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  let u : ℝ → ℝ := fun t ↦ Real.sqrt (t * (1 - t)) * |f' t|
  let v : ℝ → ℝ := fun t ↦ (Real.sqrt (t * (1 - t)))⁻¹
  have hwt_pos : ∀ t ∈ Icc x (1 / 2 : ℝ), 0 < t * (1 - t) := fun t ht ↦
    mul_pos (lt_of_lt_of_le hx0 ht.1) (by linarith [ht.2])
  have hu2_eq : EqOn (fun t ↦ (u t) ^ 2) (fun t ↦ t * (1 - t) * (f' t) ^ 2) (Icc x (1 / 2)) := by
    intro t ht
    dsimp only [u]
    rw [mul_pow, Real.sq_sqrt (hwt_pos t ht).le, sq_abs]
  have hv2_eq : EqOn (fun t ↦ (v t) ^ 2) (fun t ↦ (t * (1 - t))⁻¹) (Icc x (1 / 2)) := by
    intro t ht
    dsimp only [v]
    rw [inv_pow, Real.sq_sqrt (hwt_pos t ht).le]
  have huv_eq : EqOn (fun t ↦ u t * v t) (fun t ↦ |f' t|) (Icc x (1 / 2)) := by
    intro t ht
    dsimp only [u, v]
    have hsqpos : Real.sqrt (t * (1 - t)) ≠ 0 := (Real.sqrt_pos.mpr (hwt_pos t ht)).ne'
    field_simp [hsqpos]
  have hwt_int : IntervalIntegrable (fun t ↦ t * (1 - t) * (f' t) ^ 2) volume x (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx1]
    exact hint.mono_set fun t ht ↦ ⟨hx0.trans ht.1, ht.2.trans (by norm_num)⟩
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ (t * (1 - t))⁻¹) (Icc x (1 / 2)) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn.inv₀
      fun t ht ↦ (hwt_pos t ht).ne'
  have hinv_int : IntervalIntegrable (fun t ↦ (t * (1 - t))⁻¹) volume x (1 / 2) :=
    hinv_cont.intervalIntegrable_of_Icc hx1
  have habs_int : IntervalIntegrable (fun t ↦ |f' t|) volume x (1 / 2) :=
    (hloc x (1 / 2) hx0 hx1 (by norm_num)).abs
  have hu2 : IntervalIntegrable (fun t ↦ (u t) ^ 2) volume x (1 / 2) :=
    hwt_int.congr fun t ht ↦ (hu2_eq (Ioc_subset_Icc_self (by rwa [uIoc_of_le hx1] at ht))).symm
  have hv2 : IntervalIntegrable (fun t ↦ (v t) ^ 2) volume x (1 / 2) :=
    hinv_int.congr fun t ht ↦ (hv2_eq (Ioc_subset_Icc_self (by rwa [uIoc_of_le hx1] at ht))).symm
  have huv : IntervalIntegrable (fun t ↦ u t * v t) volume x (1 / 2) :=
    habs_int.congr fun t ht ↦ (huv_eq (Ioc_subset_Icc_self (by rwa [uIoc_of_le hx1] at ht))).symm
  have hcs := intervalIntegral_cauchy_schwarz hx1 hu2 hv2 huv
  rw [intervalIntegral.integral_congr (fun t ht ↦ huv_eq (by rwa [uIcc_of_le hx1] at ht)),
    intervalIntegral.integral_congr (fun t ht ↦ hu2_eq (by rwa [uIcc_of_le hx1] at ht)),
    intervalIntegral.integral_congr (fun t ht ↦ hv2_eq (by rwa [uIcc_of_le hx1] at ht))] at hcs
  have hI_le : ∫ t in x..(1 / 2 : ℝ), t * (1 - t) * (f' t) ^ 2 ≤
      ∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2 := by
    rw [intervalIntegral.integral_of_le hx1, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦
        mul_nonneg (mul_nonneg hz.1.le (sub_nonneg.mpr hz.2.le)) (sq_nonneg _))
      (Eventually.of_forall fun z hz ↦ ⟨hx0.trans hz.1, hz.2.trans (by norm_num)⟩)
  have hlog_le : ∫ t in x..(1 / 2 : ℝ), (t * (1 - t))⁻¹ ≤ 2 * (-Real.log x) := by
    have hsub_ne : Icc x (1 / 2 : ℝ) ⊆ {0}ᶜ := fun t ht ↦ (lt_of_lt_of_le hx0 ht.1).ne'
    have h2inv : IntervalIntegrable (fun t : ℝ ↦ 2 * t⁻¹) volume x (1 / 2) :=
      (continuousOn_const.mul (continuousOn_inv₀.mono hsub_ne)).intervalIntegrable_of_Icc hx1
    have hmono : ∫ t in x..(1 / 2 : ℝ), (t * (1 - t))⁻¹ ≤
        ∫ t in x..(1 / 2 : ℝ), 2 * t⁻¹ := by
      refine intervalIntegral.integral_mono_on hx1 hinv_int h2inv fun t ht ↦ ?_
      have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
      have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      rw [show (2 : ℝ) * t⁻¹ = (t * (1 / 2 : ℝ))⁻¹ by field_simp [ht0.ne']]
      exact inv_anti₀ (mul_pos ht0 (by norm_num)) (mul_le_mul_of_nonneg_left h1t ht0.le)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx0 (by norm_num),
      Real.log_div (by norm_num) hx0.ne'] at hmono
    have hlog_half : Real.log (1 / 2 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have hinv_nn : 0 ≤ ∫ t in x..(1 / 2 : ℝ), (t * (1 - t))⁻¹ :=
    intervalIntegral.integral_nonneg hx1 fun t ht ↦ inv_nonneg.mpr (hwt_pos t ht).le
  have hI_nn : 0 ≤ ∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun z hz ↦
      mul_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) (sq_nonneg _)
  calc (f x - f (1 / 2)) ^ 2
      ≤ (∫ t in x..(1 / 2 : ℝ), |f' t|) ^ 2 := hsq
    _ ≤ (∫ t in x..(1 / 2 : ℝ), t * (1 - t) * (f' t) ^ 2) *
          ∫ t in x..(1 / 2 : ℝ), (t * (1 - t))⁻¹ := hcs
    _ ≤ (∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2) * (2 * (-Real.log x)) :=
      mul_le_mul hI_le hlog_le hinv_nn hI_nn
    _ = 2 * (∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2) * (-Real.log x) := by ring

private lemma sq_sub_half_le_of_half_le {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (f' z) ^ 2) (Ioo 0 1) volume)
    {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x < 1) :
    (f x - f (1 / 2)) ^ 2 ≤
      2 * (∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2) * (-Real.log (1 - x)) := by
  let g : ℝ → ℝ := fun t ↦ f (1 - t)
  let g' : ℝ → ℝ := fun t ↦ -f' (1 - t)
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt g (f' (1 - t) * (-1)) t := by
      simpa [g, Function.comp_def] using
        (hderiv (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t h1
    exact h2.congr_deriv (by dsimp only [g']; ring)
  have hg_loc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable g' volume a b := by
    intro a b ha hab hb
    have h1 := ((hloc (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)).symm).comp_sub_left
      (1 : ℝ)
    rw [show (1 : ℝ) - (1 - a) = a by ring, show (1 : ℝ) - (1 - b) = b by ring] at h1
    exact h1.neg
  have hg_int : IntegrableOn (fun z ↦ z * (1 - z) * (g' z) ^ 2) (Ioo 0 1) volume := by
    have h1 : IntervalIntegrable (fun z ↦ z * (1 - z) * (f' z) ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint
    have h2 := h1.comp_sub_left (1 : ℝ)
    rw [show (1 : ℝ) - 0 = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num] at h2
    have h3 : IntervalIntegrable (fun z ↦ z * (1 - z) * (g' z) ^ 2) volume 0 1 := by
      refine h2.symm.congr fun z _ ↦ ?_
      dsimp only [g']; ring
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h3
  have hres := sq_sub_half_le_of_le_half hg_deriv hg_loc hg_int (x := 1 - x)
    (by linarith) (by linarith)
  have hI_eq : ∫ z in (0 : ℝ)..1, z * (1 - z) * (g' z) ^ 2 =
      ∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun z : ℝ ↦ z * (1 - z) * (f' z) ^ 2) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    rw [← hsub]
    congr 1; ext z; dsimp only [g']; ring
  rw [hI_eq] at hres
  have hgx : g (1 - x) = f x := by dsimp only [g]; congr 1; ring
  have hgh : g (1 / 2) = f (1 / 2) := by dsimp only [g]; congr 1; norm_num
  rwa [hgx, hgh] at hres

private lemma clampFun_sq_le_majorant {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (f' z) ^ 2) (Ioo 0 1) volume)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (clampFun f δ z) ^ 2 ≤
      4 * (∫ t in (0 : ℝ)..1, t * (1 - t) * (f' t) ^ 2) * (-Real.log z - Real.log (1 - z)) +
        2 * (f (1 / 2)) ^ 2 := by
  set I : ℝ := ∫ t in (0 : ℝ)..1, t * (1 - t) * (f' t) ^ 2
  have hI_nn : 0 ≤ I :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  have hlogz_nn : 0 ≤ -Real.log z := neg_nonneg.mpr (Real.log_nonpos hz.1.le hz.2.le)
  have hlog1z_nn : 0 ≤ -Real.log (1 - z) :=
    neg_nonneg.mpr (Real.log_nonpos (by linarith [hz.2]) (by linarith [hz.1]))
  have hdiff : (clampFun f δ z - f (1 / 2)) ^ 2 ≤
      2 * I * (-Real.log z - Real.log (1 - z)) := by
    set w : ℝ := max δ (min (1 - δ) z)
    rcases le_total z (1 / 2) with hz_le | hz_ge
    · have hw_eq : w = max δ z := by
        dsimp only [w]; rw [min_eq_right (by linarith)]
      have hw0 : 0 < w := lt_of_lt_of_le hδ0 (le_max_left _ _)
      have hw_le : w ≤ 1 / 2 := by rw [hw_eq]; exact max_le (by linarith) hz_le
      have hzw : z ≤ w := by rw [hw_eq]; exact le_max_right _ _
      have hlog : -Real.log w ≤ -Real.log z := neg_le_neg (Real.log_le_log hz.1 hzw)
      have h1 := sq_sub_half_le_of_le_half hderiv hloc hint hw0 hw_le
      calc (f w - f (1 / 2)) ^ 2
          ≤ 2 * I * (-Real.log w) := h1
        _ ≤ 2 * I * (-Real.log z) := mul_le_mul_of_nonneg_left hlog (by linarith)
        _ ≤ 2 * I * (-Real.log z - Real.log (1 - z)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · have hw_eq : w = min (1 - δ) z := by
        dsimp only [w]; exact max_eq_right (le_min (by linarith) (by linarith))
      have hw_ge : 1 / 2 ≤ w := by rw [hw_eq]; exact le_min (by linarith) hz_ge
      have hw1 : w < 1 := by
        rw [hw_eq]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hwz : w ≤ z := by rw [hw_eq]; exact min_le_right _ _
      have hlog : -Real.log (1 - w) ≤ -Real.log (1 - z) :=
        neg_le_neg (Real.log_le_log (by linarith [hz.2]) (by linarith))
      have h1 := sq_sub_half_le_of_half_le hderiv hloc hint hw_ge hw1
      calc (f w - f (1 / 2)) ^ 2
          ≤ 2 * I * (-Real.log (1 - w)) := h1
        _ ≤ 2 * I * (-Real.log (1 - z)) := mul_le_mul_of_nonneg_left hlog (by linarith)
        _ ≤ 2 * I * (-Real.log z - Real.log (1 - z)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsq2 :
      (clampFun f δ z) ^ 2 ≤ 2 * (clampFun f δ z - f (1 / 2)) ^ 2 + 2 * (f (1 / 2)) ^ 2 := by
    nlinarith [sq_nonneg (clampFun f δ z - 2 * f (1 / 2))]
  linarith

private lemma integrableOn_log_majorant (c₁ c₂ : ℝ) :
    IntegrableOn (fun z : ℝ ↦ c₁ * (-Real.log z - Real.log (1 - z)) + c₂) (Ioo 0 1) volume := by
  have hlog : IntegrableOn Real.log (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  have hlog1 : IntegrableOn (fun z : ℝ ↦ Real.log (1 - z)) (Ioo 0 1) volume := by
    have h1 : IntervalIntegrable (fun z : ℝ ↦ Real.log (1 - z)) volume 0 1 := by
      have := (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).comp_sub_left
        (1 : ℝ)
      simpa using this.symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h1
  exact (((hlog.neg.sub hlog1).const_mul c₁).add (integrableOn_const (by simp)))

private lemma sq_le_majorant {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (f' z) ^ 2) (Ioo 0 1) volume)
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (f z) ^ 2 ≤
      4 * (∫ t in (0 : ℝ)..1, t * (1 - t) * (f' t) ^ 2) * (-Real.log z - Real.log (1 - z)) +
        2 * (f (1 / 2)) ^ 2 := by
  let δ : ℝ := min (z / 2) (min ((1 - z) / 2) (1 / 8))
  have hδ0 : 0 < δ := lt_min (half_pos hz.1) (lt_min (half_pos (sub_pos.mpr hz.2)) (by norm_num))
  have hδ4 : δ < 1 / 4 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hδz : δ ≤ z := (min_le_left _ _).trans (by linarith [hz.1])
  have hzδ : z ≤ 1 - δ := by
    have : δ ≤ (1 - z) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hz.2]
  have h := clampFun_sq_le_majorant hderiv hloc hint hδ0 hδ4 hz
  rwa [clampFun_eq_self hδz hzδ] at h

end DominatedConvergence

/-! ### Main theorems: automatic integrability and sharp weighted Legendre–Poincaré inequality -/

section MainTheorems

/-- Automatic $L^2(0, 1)$ integrability: if $f$ is differentiable on $(0, 1)$ with locally
integrable derivative $f'$ and $\int_0^1 z(1 - z)(f'(z))^2\,dz < \infty$, then
$f^2$ is integrable on $(0, 1)$. -/
theorem integrableOn_sq_of_weighted_deriv_sq {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (f' z) ^ 2) (Ioo 0 1) volume) :
    IntegrableOn (fun z ↦ (f z) ^ 2) (Ioo 0 1) volume := by
  have hf_cont : ContinuousOn f (Ioo 0 1) :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun z ↦ (f z) ^ 2) (volume.restrict (Ioo 0 1)) :=
    (hf_cont.pow 2).aestronglyMeasurable measurableSet_Ioo
  refine (integrableOn_log_majorant (4 * ∫ t in (0 : ℝ)..1, t * (1 - t) * (f' t) ^ 2)
    (2 * (f (1 / 2)) ^ 2)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_majorant hderiv hloc hint hz

/-- Automatic $L^1(0, 1)$ integrability: if $f$ is differentiable on $(0, 1)$ with locally
integrable derivative $f'$ and $\int_0^1 z(1 - z)(f'(z))^2\,dz < \infty$, then
$f$ is integrable on $(0, 1)$. -/
theorem integrableOn_of_weighted_deriv_sq {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (f' z) ^ 2) (Ioo 0 1) volume) :
    IntegrableOn f (Ioo 0 1) volume := by
  have hf_cont : ContinuousOn f (Ioo 0 1) :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo 0 1)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ioo
  refine ((integrableOn_sq_of_weighted_deriv_sq hderiv hloc hint).add
    (integrableOn_const (C := (1 : ℝ)) (by simp))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z _
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f z| - 1), sq_abs (f z)]

/-- Automatic $L^2(0, 1)$ integrability of the mean-zero oscillation
$z \mapsto (f(z) - \int_0^1 f(y)\,dy)^2$ under finite weighted Dirichlet energy. -/
theorem integrableOn_sub_integral_sq_of_weighted_deriv_sq {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (f' z) ^ 2) (Ioo 0 1) volume) :
    IntegrableOn (fun z ↦ (f z - ∫ y in (0 : ℝ)..1, f y) ^ 2) (Ioo 0 1) volume := by
  set μ : ℝ := ∫ y in (0 : ℝ)..1, f y
  have h1 := integrableOn_of_weighted_deriv_sq hderiv hloc hint
  have h2 := integrableOn_sq_of_weighted_deriv_sq hderiv hloc hint
  have hfun : (fun z ↦ (f z - μ) ^ 2) = fun z ↦ (f z) ^ 2 - 2 * μ * f z + μ ^ 2 := by
    ext z; ring
  rw [hfun]
  exact (h2.sub (h1.const_mul (2 * μ))).add (integrableOn_const (by simp))

/-- **Sharp weighted Legendre–Poincaré inequality on `[0, 1]`**: if $f : \mathbb{R} \to \mathbb{R}$
has derivative $f'$ on $(0, 1)$ with $f'$ locally integrable on $(0, 1)$ and
$z \mapsto z (1 - z) (f'(z))^2$ integrable on $(0, 1)$, then
$$\int_0^1 \left(f(z) - \int_0^1 f(y)\,dy\right)^2 dz
  \le \frac{1}{2} \int_0^1 z (1 - z) (f'(z))^2\,dz.$$ -/
theorem integral_sub_integral_sq_le_half_weighted_deriv_sq {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable f' volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (f' z) ^ 2) (Ioo 0 1) volume) :
    ∫ z in (0 : ℝ)..1, (f z - ∫ y in (0 : ℝ)..1, f y) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (f' z) ^ 2 := by
  have hf_cont : ContinuousOn f (Ioo 0 1) :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_of_weighted_deriv_sq hderiv hloc hint)
  have hf2_int : IntervalIntegrable (fun z ↦ (f z) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_sq_of_weighted_deriv_sq hderiv hloc hint)
  rw [integral_sub_integral_sq_eq_sub_sq hf_int hf2_int]
  let δ : ℕ → ℝ := fun n ↦ (4 * ((n : ℝ) + 2))⁻¹
  have hδ0 : ∀ n, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ4 : ∀ n, δ n < 1 / 4 := fun n ↦ by
    dsimp only [δ]
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  let B : ℝ → ℝ := fun z ↦
    4 * (∫ t in (0 : ℝ)..1, t * (1 - t) * (f' t) ^ 2) * (-Real.log z - Real.log (1 - z)) +
      2 * (f (1 / 2)) ^ 2
  have hB_int : IntegrableOn B (Ioo 0 1) volume :=
    integrableOn_log_majorant _ _
  have hpt : ∀ z ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ clampFun f (δ n) z) atTop (nhds (f z)) := by
    intro z hz
    have hδ_tend : Tendsto δ atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 4 * ((n : ℝ) + 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      exact tendsto_inv_atTop_zero.comp h1
    have hev : ∀ᶠ n in atTop, clampFun f (δ n) z = f z := by
      have h1 : ∀ᶠ n in atTop, δ n < min z (1 - z) :=
        hδ_tend.eventually (gt_mem_nhds (lt_min hz.1 (sub_pos.mpr hz.2)))
      filter_upwards [h1] with n hn
      exact clampFun_eq_self (hn.trans_le (min_le_left _ _)).le
        (by linarith [hn.trans_le (min_le_right _ _)])
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend1 :
      Tendsto (fun n ↦ ∫ z in (0 : ℝ)..1, clampFun f (δ n) z) atTop
        (nhds (∫ z in (0 : ℝ)..1, f z)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ B z + 1)
      (fun n ↦ (continuous_clampFun hf_cont (hδ0 n) (hδ4 n)).aestronglyMeasurable)
      (hB_int.add (integrableOn_const (by simp)))
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [Real.norm_eq_abs]
      have hsq := clampFun_sq_le_majorant hderiv hloc hint (hδ0 n) (hδ4 n) hz
      nlinarith [sq_nonneg (|clampFun f (δ n) z| - 1), sq_abs (clampFun f (δ n) z)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact hpt z hz
  have htend2 :
      Tendsto (fun n ↦ ∫ z in (0 : ℝ)..1, (clampFun f (δ n) z) ^ 2) atTop
        (nhds (∫ z in (0 : ℝ)..1, (f z) ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine tendsto_integral_of_dominated_convergence B
      (fun n ↦ ((continuous_clampFun hf_cont (hδ0 n) (hδ4 n)).pow 2).aestronglyMeasurable)
      hB_int
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact clampFun_sq_le_majorant hderiv hloc hint (hδ0 n) (hδ4 n) hz
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact (hpt z hz).pow 2
  exact le_of_tendsto (htend2.sub (htend1.pow 2))
    (Eventually.of_forall fun n ↦ clampFun_poincare hderiv hloc hint (hδ0 n) (hδ4 n))

/-- Sharp weighted Legendre–Poincaré inequality on `[0, 1]` formulated using `deriv f`. -/
theorem integral_sub_integral_sq_le_half_weighted_deriv_sq_of_deriv {f : ℝ → ℝ}
    (hdiff : ∀ z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f z)
    (hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable (deriv f) volume a b)
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (deriv f z) ^ 2) (Ioo 0 1) volume) :
    ∫ z in (0 : ℝ)..1, (f z - ∫ y in (0 : ℝ)..1, f y) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv f z) ^ 2 :=
  integral_sub_integral_sq_le_half_weighted_deriv_sq
    (fun z hz ↦ (hdiff z hz).hasDerivAt) hloc hint

/-- Sharp weighted Legendre–Poincaré inequality on `[0, 1]` for functions that are $C^1$ on the
open interval $(0, 1)$ with finite weighted Dirichlet energy. -/
theorem integral_sub_integral_sq_le_half_weighted_deriv_sq_of_contDiffOn_Ioo {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioo 0 1))
    (hint : IntegrableOn (fun z ↦ z * (1 - z) * (deriv f z) ^ 2) (Ioo 0 1) volume) :
    ∫ z in (0 : ℝ)..1, (f z - ∫ y in (0 : ℝ)..1, f y) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv f z) ^ 2 := by
  have hdiff : ∀ z ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_Ioo.mem_nhds hz)
  have hcont_deriv : ContinuousOn (deriv f) (Ioo 0 1) := by
    have h1 : ContinuousOn (derivWithin f (Ioo 0 1)) (Ioo 0 1) :=
      (hf.derivWithin (m := 0) isOpen_Ioo.uniqueDiffOn (by norm_num)).continuousOn
    refine h1.congr fun z hz ↦ ?_
    exact (derivWithin_of_isOpen isOpen_Ioo hz).symm
  have hloc : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → IntervalIntegrable (deriv f) volume a b := by
    intro a b ha hab hb
    have hsub_ab : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun z hz ↦
      ⟨lt_of_lt_of_le ha hz.1, lt_of_le_of_lt hz.2 hb⟩
    exact (hcont_deriv.mono hsub_ab).intervalIntegrable_of_Icc hab
  exact integral_sub_integral_sq_le_half_weighted_deriv_sq_of_deriv hdiff hloc hint

/-- Sharp weighted Legendre–Poincaré inequality on `[0, 1]` for $C^1([0, 1])$ functions (no
explicit integrability hypothesis required). -/
theorem integral_sub_integral_sq_le_half_weighted_deriv_sq_of_contDiffOn_Icc {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    ∫ z in (0 : ℝ)..1, (f z - ∫ y in (0 : ℝ)..1, f y) ^ 2 ≤
      (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv f z) ^ 2 := by
  have hcont_dw : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    (hf.derivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by norm_num)).continuousOn
  have heq : EqOn (deriv f) (derivWithin f (Icc 0 1)) (Ioo 0 1) := fun z hz ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)).symm
  have hint_dw :
      IntegrableOn (fun z ↦ z * (1 - z) * (derivWithin f (Icc 0 1) z) ^ 2) (Ioo 0 1) volume := by
    have hc : ContinuousOn (fun z : ℝ ↦ z * (1 - z) * (derivWithin f (Icc 0 1) z) ^ 2)
        (Icc 0 1) :=
      ((continuous_id.mul (continuous_const.sub continuous_id)).continuousOn).mul (hcont_dw.pow 2)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (hc.intervalIntegrable_of_Icc zero_le_one)
  have hint : IntegrableOn (fun z ↦ z * (1 - z) * (deriv f z) ^ 2) (Ioo 0 1) volume :=
    hint_dw.congr_fun (fun z hz ↦ by rw [heq hz]) measurableSet_Ioo
  exact integral_sub_integral_sq_le_half_weighted_deriv_sq_of_contDiffOn_Ioo
    (hf.mono Ioo_subset_Icc_self) hint

end MainTheorems

/-! ### Equality, sharpness, and strict inequality witnesses -/

section Witnesses

private lemma integral_sub_integral_sq_id :
    ∫ z in (0 : ℝ)..1, (z - ∫ y in (0 : ℝ)..1, y) ^ 2 = 1 / 12 := by
  have hy : ∫ y in (0 : ℝ)..1, y = 1 / 2 := by simp
  rw [hy]
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 3 / 3) ((z - 1 / 2) ^ 2) z := fun z _ ↦ by
    have h1 := (((hasDerivAt_id z).sub_const (1 / 2 : ℝ)).pow 3).div_const (3 : ℝ)
    exact h1.congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.sub continuous_const).pow 2 |>.intervalIntegrable 0 1)]
  norm_num

private lemma integral_weighted_deriv_sq_id :
    ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv (fun t : ℝ ↦ t) z) ^ 2 = 1 / 6 := by
  have hfun : (fun z : ℝ ↦ z * (1 - z) * (deriv (fun t : ℝ ↦ t) z) ^ 2) =
      fun z : ℝ ↦ z - z ^ 2 := by
    ext z; simp [deriv_id'']; ring
  rw [hfun]
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 3) (z - z ^ 2) z := fun z _ ↦ by
    have h1 := ((hasDerivAt_pow 2 z).div_const (2 : ℝ)).sub
      ((hasDerivAt_pow 3 z).div_const (3 : ℝ))
    exact h1.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.sub (continuous_pow 2)).intervalIntegrable 0 1)]
  norm_num

/-- Equality witness: the affine function $f(z) = z$ achieves equality in the weighted
Legendre–Poincaré inequality on `[0, 1]`, with both sides equal to $1 / 12$. -/
theorem integral_sub_integral_sq_eq_half_weighted_deriv_sq_id :
    ∫ z in (0 : ℝ)..1, (z - ∫ y in (0 : ℝ)..1, y) ^ 2 =
      (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv (fun t : ℝ ↦ t) z) ^ 2 := by
  rw [integral_sub_integral_sq_id, integral_weighted_deriv_sq_id]
  norm_num

/-- Sharpness witness: the constant $1 / 2$ in the weighted Legendre–Poincaré inequality cannot be
lowered, even for $C^1(\mathbb{R})$ functions. -/
theorem exists_contDiff_weighted_poincare_sharp {c : ℝ} (hc : c < 1 / 2) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧
      c * ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv f z) ^ 2 <
        ∫ z in (0 : ℝ)..1, (f z - ∫ y in (0 : ℝ)..1, f y) ^ 2 := by
  refine ⟨fun t ↦ t, contDiff_id, ?_⟩
  rw [integral_weighted_deriv_sq_id, integral_sub_integral_sq_id]
  linarith

/-- Strict inequality witness: for $f(z) = z^2$, the left-hand side is $4 / 45$ while the
right-hand side is $1 / 10$. -/
theorem integral_sub_integral_sq_lt_half_weighted_deriv_sq_sq :
    ∫ z in (0 : ℝ)..1, (z ^ 2 - ∫ y in (0 : ℝ)..1, y ^ 2) ^ 2 <
      (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv (fun t : ℝ ↦ t ^ 2) z) ^ 2 := by
  have hy : ∫ y in (0 : ℝ)..1, y ^ 2 = 1 / 3 := by
    rw [integral_pow]
    norm_num
  have hlhs : ∫ z in (0 : ℝ)..1, (z ^ 2 - 1 / 3) ^ 2 = 4 / 45 := by
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 5 / 5 - 2 * t ^ 3 / 9 + t / 9) ((z ^ 2 - 1 / 3) ^ 2) z := by
      intro z _
      have h1 := (((hasDerivAt_pow 5 z).div_const (5 : ℝ)).sub
        (((hasDerivAt_pow 3 z).const_mul (2 : ℝ)).div_const (9 : ℝ))).add
        ((hasDerivAt_id z).div_const (9 : ℝ))
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((((continuous_pow 2).sub continuous_const).pow 2).intervalIntegrable 0 1)]
    norm_num
  have hrhs : ∫ z in (0 : ℝ)..1, z * (1 - z) * (deriv (fun t : ℝ ↦ t ^ 2) z) ^ 2 = 1 / 5 := by
    have hfun : (fun z : ℝ ↦ z * (1 - z) * (deriv (fun t : ℝ ↦ t ^ 2) z) ^ 2) =
        fun z : ℝ ↦ 4 * z ^ 3 - 4 * z ^ 4 := by
      ext z
      have hd : deriv (fun t : ℝ ↦ t ^ 2) z = 2 * z := by
        rw [(hasDerivAt_pow 2 z).deriv]
        ring
      rw [hd]; ring
    rw [hfun]
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 4 - 4 * t ^ 5 / 5) (4 * z ^ 3 - 4 * z ^ 4) z := fun z _ ↦ by
      have h1 := (hasDerivAt_pow 4 z).sub
        (((hasDerivAt_pow 5 z).const_mul (4 : ℝ)).div_const (5 : ℝ))
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.mul (continuous_pow 3)).sub
        (continuous_const.mul (continuous_pow 4))).intervalIntegrable 0 1)]
    norm_num
  rw [hy, hlhs, hrhs]
  norm_num

end Witnesses

end MeasureTheory
