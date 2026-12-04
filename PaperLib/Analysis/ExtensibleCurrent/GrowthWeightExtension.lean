module

public import PaperLib.Analysis.ExtensibleCurrent.Basic
public import PaperLib.Analysis.ExtensibleCurrent.HalfSpaceDbar
public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundHormander

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Plurisubharmonic Growth Weights and Taylor-Subtracted Distribution Extension on Half-Spaces

This module constructs smooth strictly plurisubharmonic growth weights on the complex upper
half-space `Ω = Complex.complexUpperHalfSpace n hn` (`{z ∈ ℂ^n | 0 < Im z_{n-1}}`) and proves
that locally polynomially bounded `L²` functions on `Ω` admit continuous complex-linear global
distribution extensions to `⊤ : Opens (EuclideanSpace ℂ (Fin n))` via radial localization and
normal Taylor subtraction at the boundary hyperplane `{Im z_{n-1} = 0}`.

## Main declarations

* `Complex.exists_psh_growth_weight_halfSpace`: for any nonnegative growth sequence `C : ℕ → ℝ`
  and boundary-order sequence `N : ℕ → ℕ`, constructs a smooth strictly plurisubharmonic weight
  `ρ(z) = ‖z‖² + exp(φ(‖z‖²)) · (4 + log(1 + (Im z_{n-1})⁻¹))` on `complexUpperHalfSpace n hn`
  that is `(q + 1)`-compound positive for every `q + 1 ≤ n`, dominates any `C¹` `(0, q + 1)`-form
  `v` obeying the prescribed radial/boundary growth bounds in `weightedCurvatureQuad ρ v * exp(-ρ)`,
  and obeys a local polynomial lower bound `c * (Im z_{n-1})^M ≤ exp(-ρ z)` on every ball
  `closedBall 0 R ∩ Ω`.
* `Complex.exists_global_dist_extension_of_local_poly_l2`: Taylor-subtracted global distribution
  extension for any `AEStronglyMeasurable` function `u : ℂ^n → ℂ` on `complexUpperHalfSpace n hn`
  such that `‖u z‖² * (Im z_{n-1})^M` is integrable on `closedBall 0 R ∩ Ω` for each `R ≥ 0`.
* `Complex.exists_global_dist_extension_of_weighted_l2_density`: combined corollary producing global
  distribution extensions for all components of a Dolbeault `(0, q)`-form `u` with integrable
  `weightedL2Density ρ u` on `complexUpperHalfSpace n hn` under a local polynomial lower bound on
  `exp(-ρ)`.
-/

@[expose] public section

open Bornology ComplexConjugate Filter Finset MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Matrix Topology

namespace Complex

/-! ### Part 1: Fast-Growing Smooth Nondecreasing Convex Functions on `ℝ` -/

section FastConvexWeight

private noncomputable def smoothRamp (k : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (k : ℝ)..t, ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k)

private lemma contDiff_smoothStep (k : ℕ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ∫ u in (k : ℝ)..t, Real.smoothTransition (u - k)) := by
  have hcont : Continuous (fun u : ℝ ↦ Real.smoothTransition (u - k)) :=
    Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ ↦ ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k))
      (Real.smoothTransition (t - k)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  have hd : deriv (fun s : ℝ ↦ ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k)) =
      fun t ↦ Real.smoothTransition (t - k) := funext fun t ↦ (hderiv t).deriv
  rw [hd]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma hasDerivAt_smoothRamp (k : ℕ) (t : ℝ) :
    HasDerivAt (smoothRamp k) (∫ u in (k : ℝ)..t, Real.smoothTransition (u - k)) t := by
  have hcont : Continuous (fun s : ℝ ↦ ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k)) :=
    (contDiff_smoothStep k).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private lemma contDiff_smoothRamp (k : ℕ) : ContDiff ℝ ∞ (smoothRamp k) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothRamp k t).differentiableAt, ?_⟩
  have hd : deriv (smoothRamp k) = fun s ↦ ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k) :=
    funext fun s ↦ (hasDerivAt_smoothRamp k s).deriv
  rw [hd]
  exact contDiff_smoothStep k

private lemma smoothStep_eq_zero_of_le (k : ℕ) {t : ℝ} (ht : t ≤ k) :
    (∫ u in (k : ℝ)..t, Real.smoothTransition (u - k)) = 0 := by
  rw [intervalIntegral.integral_symm]
  have hz : ∫ u in t..(k : ℝ), Real.smoothTransition (u - k) = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun u hu ↦ by
      rw [Set.uIoc_of_le ht] at hu
      exact Real.smoothTransition.zero_of_nonpos (by linarith [hu.2]))
  rw [hz, neg_zero]

private lemma smoothStep_nonneg (k : ℕ) (t : ℝ) :
    0 ≤ ∫ u in (k : ℝ)..t, Real.smoothTransition (u - k) := by
  rcases le_or_gt t k with ht | ht
  · rw [smoothStep_eq_zero_of_le k ht]
  · exact intervalIntegral.integral_nonneg ht.le fun _ _ ↦ Real.smoothTransition.nonneg _

private lemma smoothRamp_eq_zero_of_le (k : ℕ) {t : ℝ} (ht : t ≤ k) : smoothRamp k t = 0 := by
  rw [smoothRamp, intervalIntegral.integral_symm]
  have hz : ∫ s in t..(k : ℝ), ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k) = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs ↦ by
      rw [Set.uIoc_of_le ht] at hs
      exact smoothStep_eq_zero_of_le k hs.2)
  rw [hz, neg_zero]

private lemma smoothRamp_nonneg (k : ℕ) (t : ℝ) : 0 ≤ smoothRamp k t := by
  rcases le_or_gt t k with ht | ht
  · rw [smoothRamp_eq_zero_of_le k ht]
  · exact intervalIntegral.integral_nonneg ht.le fun s _ ↦ smoothStep_nonneg k s

private lemma deriv_smoothRamp (k : ℕ) (t : ℝ) :
    deriv (smoothRamp k) t = ∫ u in (k : ℝ)..t, Real.smoothTransition (u - k) :=
  (hasDerivAt_smoothRamp k t).deriv

private lemma deriv_smoothRamp_nonneg (k : ℕ) (t : ℝ) : 0 ≤ deriv (smoothRamp k) t := by
  rw [deriv_smoothRamp]
  exact smoothStep_nonneg k t

private lemma iteratedDeriv_two_smoothRamp (k : ℕ) (t : ℝ) :
    iteratedDeriv 2 (smoothRamp k) t = Real.smoothTransition (t - k) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (smoothRamp k) = fun s ↦ ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k) :=
    funext fun s ↦ deriv_smoothRamp k s
  rw [hd]
  have hcont : Continuous (fun u : ℝ ↦ Real.smoothTransition (u - k)) :=
    Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).deriv

private lemma iteratedDeriv_two_smoothRamp_nonneg (k : ℕ) (t : ℝ) :
    0 ≤ iteratedDeriv 2 (smoothRamp k) t := by
  rw [iteratedDeriv_two_smoothRamp]
  exact Real.smoothTransition.nonneg _

private lemma smoothRamp_ge_of_ge (k : ℕ) {t : ℝ} (ht : (k : ℝ) + 1 ≤ t) :
    (t - (k + 1)) ^ 2 / 2 ≤ smoothRamp k t := by
  have hstep_ge : ∀ s : ℝ, (k : ℝ) + 1 ≤ s →
      s - (k + 1) ≤ ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k) := by
    intro s hs
    have hcont : Continuous (fun u : ℝ ↦ Real.smoothTransition (u - k)) :=
      Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable k (k + 1)) (hcont.intervalIntegrable (k + 1) s)]
    have h1 : 0 ≤ ∫ u in (k : ℝ)..(k + 1 : ℝ), Real.smoothTransition (u - k) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Real.smoothTransition.nonneg _
    have h2 : ∫ u in (k + 1 : ℝ)..s, Real.smoothTransition (u - k) = s - (k + 1) := by
      have heq : ∫ u in (k + 1 : ℝ)..s, Real.smoothTransition (u - k) =
          ∫ _u in (k + 1 : ℝ)..s, (1 : ℝ) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hs] at hu
          exact Real.smoothTransition.one_of_one_le (by linarith [hu.1])
      rw [heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith
  have hcont_s : Continuous (fun s : ℝ ↦ ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k)) :=
    (contDiff_smoothStep k).continuous
  rw [smoothRamp, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont_s.intervalIntegrable k (k + 1)) (hcont_s.intervalIntegrable (k + 1) t)]
  have h0 : 0 ≤ ∫ s in (k : ℝ)..(k + 1 : ℝ), ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k) :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ smoothStep_nonneg k s
  have hlin_int : ∫ s in (k + 1 : ℝ)..t, (s - (k + 1)) = (t - (k + 1)) ^ 2 / 2 := by
    have hderiv : ∀ s ∈ Set.uIcc ((k : ℝ) + 1) t,
        HasDerivAt (fun x : ℝ ↦ (x - ((k : ℝ) + 1)) ^ 2 / 2) (s - ((k : ℝ) + 1)) s := fun s _ ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ x - ((k : ℝ) + 1)) 1 s :=
        (hasDerivAt_id s).sub_const ((k : ℝ) + 1)
      have hsq : HasDerivAt (fun x : ℝ ↦ (x - ((k : ℝ) + 1)) ^ 2)
          ((2 : ℕ) * (s - ((k : ℝ) + 1)) ^ 1 * 1) s := hsub.pow 2
      exact (hsq.div_const 2).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
    ring
  have hmono : ∫ s in (k + 1 : ℝ)..t, (s - (k + 1)) ≤
      ∫ s in (k + 1 : ℝ)..t, ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k) :=
    intervalIntegral.integral_mono_on ht
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)
      (hcont_s.intervalIntegrable _ _) fun s hs ↦ hstep_ge s hs.1
  linarith

/-- Given any target sequence `A : ℕ → ℝ`, constructs a `C^∞` nondecreasing convex function
`φ : ℝ → ℝ` with `0 ≤ φ t`, `0 ≤ deriv φ t`, `0 ≤ iteratedDeriv 2 φ t`, and
`A k ≤ φ t` whenever `(k : ℝ) ≤ t`. -/
private lemma exists_smooth_convex_fast_growth (A : ℕ → ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t : ℝ, 0 ≤ φ t) ∧ (∀ t : ℝ, 0 ≤ deriv φ t) ∧
      (∀ t : ℝ, 0 ≤ iteratedDeriv 2 φ t) ∧ Monotone φ ∧
      ∀ k : ℕ, ∀ t : ℝ, (k : ℝ) ≤ t → A k ≤ φ t := by
  let c0 : ℝ := max (max (A 0) (A 1)) 0
  let coeff : ℕ → ℝ := fun k ↦ 2 * max (A (k + 2)) 0
  have hcoeff_nn : ∀ k, 0 ≤ coeff k := fun k ↦ by dsimp [coeff]; positivity
  let φ : ℝ → ℝ := fun t ↦ c0 + ∑' k : ℕ, coeff k * smoothRamp k t
  have hloc : ∀ N : ℕ, EqOn φ (fun t ↦ c0 + ∑ k ∈ Finset.range N, coeff k * smoothRamp k t)
      (Set.Iio (N : ℝ)) := by
    intro N t ht
    have hzero : ∀ k : ℕ, k ∉ Finset.range N → coeff k * smoothRamp k t = 0 := by
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [smoothRamp_eq_zero_of_le k (le_trans ht.le (by exact_mod_cast hk)), mul_zero]
    simp only [φ, tsum_eq_sum hzero]
  have hcontDiff : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt t
    have hev : φ =ᶠ[𝓝 t] fun s ↦ c0 + ∑ k ∈ Finset.range N, coeff k * smoothRamp k s :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hN) (hloc N)
    have hfin : ContDiff ℝ ∞ (fun s ↦ c0 + ∑ k ∈ Finset.range N, coeff k * smoothRamp k s) :=
      contDiff_const.add (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_smoothRamp k))
    exact hfin.contDiffAt.congr_of_eventuallyEq hev
  have hderiv_loc : ∀ (N : ℕ) {s : ℝ}, s < N →
      deriv φ s = ∑ k ∈ Finset.range N, coeff k * deriv (smoothRamp k) s := by
    intro N s hs
    have hev : φ =ᶠ[𝓝 s] fun u ↦ c0 + ∑ k ∈ Finset.range N, coeff k * smoothRamp k u :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hs) (hloc N)
    rw [hev.deriv_eq]
    have hsum_d : HasDerivAt (fun u ↦ ∑ k ∈ Finset.range N, coeff k * smoothRamp k u)
        (∑ k ∈ Finset.range N, coeff k * deriv (smoothRamp k) s) s :=
      HasDerivAt.fun_sum fun k _ ↦ by
        have h1 : HasDerivAt (fun u ↦ coeff k * smoothRamp k u)
            (coeff k * deriv (smoothRamp k) s) s := by
          rw [deriv_smoothRamp]
          exact (hasDerivAt_smoothRamp k s).const_mul (coeff k)
        exact h1
    have htot : HasDerivAt (fun u ↦ c0 + ∑ k ∈ Finset.range N, coeff k * smoothRamp k u)
        (0 + ∑ k ∈ Finset.range N, coeff k * deriv (smoothRamp k) s) s :=
      (hasDerivAt_const s c0).add hsum_d
    rw [htot.deriv, zero_add]
  have hderiv_nn : ∀ t : ℝ, 0 ≤ deriv φ t := fun t ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    rw [hderiv_loc N hN]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hcoeff_nn k) (deriv_smoothRamp_nonneg k t)
  have hd2_nn : ∀ t : ℝ, 0 ≤ iteratedDeriv 2 φ t := fun t ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    have hstep1 : deriv φ =ᶠ[𝓝 t]
        fun s ↦ ∑ k ∈ Finset.range N, coeff k * deriv (smoothRamp k) s :=
      Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hN) fun _ hs ↦ hderiv_loc N hs
    rw [iteratedDeriv_succ, iteratedDeriv_one, hstep1.deriv_eq]
    have hfd2 : HasDerivAt (fun s ↦ ∑ k ∈ Finset.range N, coeff k * deriv (smoothRamp k) s)
        (∑ k ∈ Finset.range N, coeff k * iteratedDeriv 2 (smoothRamp k) t) t := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hcd : ContDiff ℝ ∞ (deriv (smoothRamp k)) := by
        have hd : deriv (smoothRamp k) =
            fun s ↦ ∫ u in (k : ℝ)..s, Real.smoothTransition (u - k) :=
          funext fun s ↦ deriv_smoothRamp k s
        rw [hd]; exact contDiff_smoothStep k
      have hd' : HasDerivAt (deriv (smoothRamp k)) (iteratedDeriv 2 (smoothRamp k) t) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (hcd.differentiable (by simp) t).hasDerivAt
      exact hd'.const_mul (coeff k)
    rw [hfd2.deriv]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hcoeff_nn k) (iteratedDeriv_two_smoothRamp_nonneg k t)
  have hmono : Monotone φ :=
    monotone_of_deriv_nonneg (hcontDiff.differentiable (by simp)) hderiv_nn
  have hnn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    rw [hloc N hN]
    exact add_nonneg (le_max_right _ _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hcoeff_nn k) (smoothRamp_nonneg k t))
  refine ⟨φ, hcontDiff, hnn, hderiv_nn, hd2_nn, hmono, fun k t hkt ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max t (k + 1))
  have htN : t < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hφt : φ t = c0 + ∑ j ∈ Finset.range N, coeff j * smoothRamp j t := hloc N htN
  match k with
  | 0 =>
    rw [hφt]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, coeff j * smoothRamp j t :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hcoeff_nn j) (smoothRamp_nonneg j t)
    linarith [le_trans (le_max_left (A 0) (A 1)) (le_max_left (max (A 0) (A 1)) 0)]
  | 1 =>
    rw [hφt]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, coeff j * smoothRamp j t :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hcoeff_nn j) (smoothRamp_nonneg j t)
    linarith [le_trans (le_max_right (A 0) (A 1)) (le_max_left (max (A 0) (A 1)) 0)]
  | k' + 2 =>
    have hk'N : k' ∈ Finset.range N := by
      rw [Finset.mem_range]
      have h1 : ((k' + 2 : ℕ) : ℝ) + 1 ≤ max t ((k' + 2 : ℕ) + 1) := le_max_right _ _
      have h2 : ((k' + 2 : ℕ) : ℝ) < (N : ℝ) :=
        lt_of_le_of_lt (by linarith) hN
      have h3 : k' + 2 < N := by exact_mod_cast h2
      omega
    rw [hφt]
    have hterm : coeff k' * smoothRamp k' t ≤
        ∑ j ∈ Finset.range N, coeff j * smoothRamp j t :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hcoeff_nn j) (smoothRamp_nonneg j t)) hk'N
    have hramp : (1 : ℝ) / 2 ≤ smoothRamp k' t := by
      have hge1 : (k' : ℝ) + 1 ≤ t := by push_cast at hkt; linarith
      have hge2 : (1 : ℝ) ≤ t - ((k' : ℝ) + 1) := by push_cast at hkt; linarith
      exact (by nlinarith : (1 : ℝ) / 2 ≤ (t - ((k' : ℝ) + 1)) ^ 2 / 2).trans
        (smoothRamp_ge_of_ge k' hge1)
    have hc0_nn : 0 ≤ c0 := le_max_right _ _
    have hprod : A (k' + 2) ≤ coeff k' * smoothRamp k' t :=
      (le_max_left _ _).trans (by dsimp [coeff]; nlinarith [le_max_right (A (k' + 2)) 0])
    linarith

end FastConvexWeight

/-! ### Part 2: AM-GM Product Levi Positivity and the Half-Space Growth Weight -/

section HalfSpaceGrowthWeight

private lemma re_conj_mul_add_ge (u w : ℂ) :
    -2 * ‖u‖ * ‖w‖ ≤ (conj u * w + conj w * u).re := by
  have h1 : |(conj u * w).re| ≤ ‖u‖ * ‖w‖ := by
    calc |(conj u * w).re| ≤ ‖conj u * w‖ := Complex.abs_re_le_norm _
      _ = ‖u‖ * ‖w‖ := by rw [norm_mul, Complex.norm_conj]
  have h2 : (conj w * u).re = (conj u * w).re := by
    rw [← Complex.conj_re (conj u * w), map_mul, starRingEnd_self_apply, mul_comm]
  rw [Complex.add_re, h2]
  linarith [(abs_le.mp h1).1]

private lemma re_leviForm_mul_nonneg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {a b : V → ℝ} {x : V} (ha_cd : ContDiffAt ℝ 2 a x) (hb_cd : ContDiffAt ℝ 2 b x)
    (ha_pos : 0 < a x) (hb_pos : 0 < b x) (v : V)
    (ha_ineq : ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ a x) v‖ ^ 2 / 4 ≤
      a x * (TauCeti.leviForm a x v v).re)
    (hb_ineq : ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ b x) v‖ ^ 2 / 4 ≤
      b x * (TauCeti.leviForm b x v v).re) :
    0 ≤ (TauCeti.leviForm (a * b) x v v).re := by
  let u : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ a x) v
  let w : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ b x) v
  have hmul := TauCeti.leviForm_mul_apply ha_cd hb_cd v v
  have hre : (TauCeti.leviForm (a * b) x v v).re =
      a x * (TauCeti.leviForm b x v v).re + b x * (TauCeti.leviForm a x v v).re +
        (conj u * w + conj w * u).re / 4 := by
    rw [hmul, Complex.add_re, Complex.add_re]
    simp only [Complex.re_ofReal_mul, u, w]
    have h4 : (((4 : ℂ)⁻¹ : ℂ) * (conj u * w + conj w * u)).re =
        (conj u * w + conj w * u).re / 4 := by
      rw [show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      ring
    rw [h4]
  rw [hre]
  have hL_a : ‖u‖ ^ 2 / (4 * a x) ≤ (TauCeti.leviForm a x v v).re := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hL_b : ‖w‖ ^ 2 / (4 * b x) ≤ (TauCeti.leviForm b x v v).re := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hsum : (a x * ‖w‖ ^ 2 / (4 * b x)) + (b x * ‖u‖ ^ 2 / (4 * a x)) ≤
      a x * (TauCeti.leviForm b x v v).re + b x * (TauCeti.leviForm a x v v).re := by
    have h1 := mul_le_mul_of_nonneg_left hL_b ha_pos.le
    have h2 := mul_le_mul_of_nonneg_left hL_a hb_pos.le
    linarith [show a x * (‖w‖ ^ 2 / (4 * b x)) = a x * ‖w‖ ^ 2 / (4 * b x) by ring,
      show b x * (‖u‖ ^ 2 / (4 * a x)) = b x * ‖u‖ ^ 2 / (4 * a x) by ring]
  have hamgm : ‖u‖ * ‖w‖ / 2 ≤ a x * ‖w‖ ^ 2 / (4 * b x) + b x * ‖u‖ ^ 2 / (4 * a x) := by
    have hdiv : 0 ≤ (a x * ‖w‖ - b x * ‖u‖) ^ 2 / (4 * a x * b x) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have heq : a x * ‖w‖ ^ 2 / (4 * b x) + b x * ‖u‖ ^ 2 / (4 * a x) - ‖u‖ * ‖w‖ / 2 =
        (a x * ‖w‖ - b x * ‖u‖) ^ 2 / (4 * a x * b x) := by
      field_simp [ha_pos.ne', hb_pos.ne']; ring
    linarith
  linarith [re_conj_mul_add_ge u w]

private lemma exp_comp_levi_ineq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {g : V → ℝ} {x : V} (v : V) (hg_cd : ContDiffAt ℝ 2 g x)
    (hg_psh : 0 ≤ (TauCeti.leviForm g x v v).re) :
    ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (Real.exp ∘ g) x) v‖ ^ 2 / 4 ≤
      Real.exp (g x) * (TauCeti.leviForm (Real.exp ∘ g) x v v).re := by
  have hexp_cd : ContDiffAt ℝ 2 Real.exp (g x) := Real.contDiff_exp.contDiffAt
  have hlevi := TauCeti.leviForm_scalar_comp_apply hexp_cd hg_cd v v
  have hd1 : deriv Real.exp (g x) = Real.exp (g x) := by simp
  have hd2 : iteratedDeriv 2 Real.exp (g x) = Real.exp (g x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  let u : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x) v
  have hre : (TauCeti.leviForm (Real.exp ∘ g) x v v).re =
      Real.exp (g x) * (TauCeti.leviForm g x v v).re + Real.exp (g x) * (‖u‖ ^ 2 / 4) := by
    rw [hlevi, hd1, hd2, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    congr 1
    rw [show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hfderiv : fderiv ℝ (Real.exp ∘ g) x = Real.exp (g x) • fderiv ℝ g x := by
    have hcomp := (Real.hasDerivAt_exp (g x)).hasFDerivAt.comp x
      (hg_cd.differentiableAt (by norm_num)).hasFDerivAt
    rw [hcomp.fderiv]
    ext w; simp [mul_comm]
  have hext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (Real.exp ∘ g) x) v =
      (Real.exp (g x) : ℂ) * u := by
    rw [hfderiv]
    simp [u, StrongDual.extendRCLike_apply]
    ring
  rw [hext, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hre, mul_pow]
  nlinarith [sq_nonneg (Real.exp (g x)), hg_psh]

private lemma boundaryLog_ode_ineq {t : ℝ} (ht : 0 < t) :
    let h : ℝ → ℝ := fun s ↦ 4 + Real.log (1 + s⁻¹)
    ContDiffAt ℝ 2 h t ∧ 0 < h t ∧
      (deriv h t) ^ 2 ≤ h t * iteratedDeriv 2 h t := by
  intro h
  have h1t : 0 < 1 + t⁻¹ := by positivity
  have hcd : ContDiffAt ℝ 2 h t :=
    contDiffAt_const.add ((contDiffAt_const.add (contDiffAt_id.inv ht.ne')).log h1t.ne')
  have hge4 : 4 ≤ h t := by
    have hlog : 0 ≤ Real.log (1 + t⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr ht])
    dsimp [h]; linarith
  have hpos : 0 < h t := by linarith
  have hderiv_ev : ∀ᶠ s in 𝓝 t, HasDerivAt h (-(s * (s + 1))⁻¹) s := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
    have h1s : 0 < 1 + s⁻¹ := by positivity
    have hd_inv : HasDerivAt (fun x : ℝ ↦ 1 + x⁻¹) (-(s ^ 2)⁻¹) s :=
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_inv hs.ne')).congr_deriv (by ring)
    have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x⁻¹)) (-(s ^ 2)⁻¹ / (1 + s⁻¹)) s :=
      hd_inv.log h1s.ne'
    have hsimp : 0 + -(s ^ 2)⁻¹ / (1 + s⁻¹) = -(s * (s + 1))⁻¹ := by
      have hne : s + 1 ≠ 0 := by linarith
      field_simp [hs.ne', hne]
      ring
    exact ((hasDerivAt_const s (4 : ℝ)).add hd_log).congr_deriv hsimp
  have hd1 : deriv h t = -(t * (t + 1))⁻¹ := hderiv_ev.self_of_nhds.deriv
  have hd_eq : deriv h =ᶠ[𝓝 t] fun s ↦ -(s * (s + 1))⁻¹ :=
    hderiv_ev.mono fun _ hs ↦ hs.deriv
  have hd2_has : HasDerivAt (fun s : ℝ ↦ -(s * (s + 1))⁻¹)
      ((2 * t + 1) / (t * (t + 1)) ^ 2) t := by
    have hne : t * (t + 1) ≠ 0 := by positivity
    have hpoly : HasDerivAt (fun s : ℝ ↦ s * (s + 1)) (1 * (t + 1) + t * 1) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_id t).add_const 1)
    exact (hpoly.inv hne).neg.congr_deriv (by ring)
  have hd2 : iteratedDeriv 2 h t = (2 * t + 1) / (t * (t + 1)) ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq.deriv_eq, hd2_has.deriv]
  refine ⟨hcd, hpos, ?_⟩
  rw [hd1, hd2]
  have hden : 0 < (t * (t + 1)) ^ 2 := by positivity
  have hnum : 1 ≤ h t * (2 * t + 1) := by nlinarith
  have hlhs : (-(t * (t + 1))⁻¹) ^ 2 = 1 / (t * (t + 1)) ^ 2 := by
    rw [neg_sq, inv_pow, one_div]
  rw [hlhs, show h t * ((2 * t + 1) / (t * (t + 1)) ^ 2) =
      (h t * (2 * t + 1)) / (t * (t + 1)) ^ 2 by ring]
  exact div_le_div_of_nonneg_right hnum hden.le

private lemma boundaryLog_halfSpace_levi_ineq {n : ℕ} (hn : 1 ≤ n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ complexUpperHalfSpace n hn)
    (v : EuclideanSpace ℂ (Fin n)) :
    let imLast : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ (w.ofLp ⟨n - 1, by omega⟩).im
    let b : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ 4 + Real.log (1 + (imLast w)⁻¹)
    ContDiffAt ℝ 2 b z ∧ 0 < b z ∧
      ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ b z) v‖ ^ 2 / 4 ≤
        b z * (TauCeti.leviForm b z v v).re := by
  intro imLast b
  let h : ℝ → ℝ := fun s ↦ 4 + Real.log (1 + s⁻¹)
  have ht : 0 < imLast z := hz
  obtain ⟨hh_cd, hh_pos, hh_ode⟩ := boundaryLog_ode_ineq ht
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    Complex.imCLM.comp ((EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).restrictScalars ℝ)
  have him_cd : ContDiffAt ℝ 2 imLast z := L.contDiff.contDiffAt
  have hb_eq : b = h ∘ imLast := rfl
  have hb_cd : ContDiffAt ℝ 2 b z := hh_cd.comp z him_cd
  refine ⟨hb_cd, hh_pos, ?_⟩
  have hlevi := TauCeti.leviForm_scalar_comp_apply hh_cd him_cd v v
  have h0 : TauCeti.leviForm imLast z v v = 0 := leviForm_im_last_eq_zero hn z v v
  let u : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ imLast z) v
  have hre : (TauCeti.leviForm b z v v).re = iteratedDeriv 2 h (imLast z) * (‖u‖ ^ 2 / 4) := by
    rw [hb_eq, hlevi, h0, mul_zero, zero_add, Complex.re_ofReal_mul,
      show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by norm_num, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hfderiv : fderiv ℝ b z = deriv h (imLast z) • fderiv ℝ imLast z := by
    have hcomp := (hh_cd.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.comp z
      (him_cd.differentiableAt (by norm_num)).hasFDerivAt
    rw [hb_eq, hcomp.fderiv]
    ext w
    simp [mul_comm, h]
  have hext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ b z) v =
      ((deriv h (imLast z) : ℝ) : ℂ) * u := by
    rw [hfderiv]
    simp [u, StrongDual.extendRCLike_apply]
    ring
  rw [hext, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hre]
  have hfactor : b z * (iteratedDeriv 2 h (imLast z) * (‖u‖ ^ 2 / 4)) =
      (b z * iteratedDeriv 2 h (imLast z)) * (‖u‖ ^ 2 / 4) := by ring
  rw [hfactor, show (deriv h (imLast z)) ^ 2 * ‖u‖ ^ 2 / 4 =
      (deriv h (imLast z)) ^ 2 * (‖u‖ ^ 2 / 4) by ring]
  exact mul_le_mul_of_nonneg_right hh_ode (by positivity)

private lemma product_weight_contDiffOn_and_psh {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_d1 : ∀ t, 0 ≤ deriv φ t)
    (hφ_d2 : ∀ t, 0 ≤ iteratedDeriv 2 φ t) :
    let Ω : Set (EuclideanSpace ℂ (Fin n)) := complexUpperHalfSpace n hn
    let w : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦
      Real.exp (φ (‖z‖ ^ 2)) * (4 + Real.log (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹))
    ContDiffOn ℝ 2 w Ω ∧ IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Ω := by
  intro Ω w
  let g : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ φ (‖z‖ ^ 2)
  let a : EuclideanSpace ℂ (Fin n) → ℝ := Real.exp ∘ g
  let b : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦
    4 + Real.log (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹)
  have hg_cd : ContDiff ℝ 2 g := hφ_cd.comp (contDiff_norm_sq ℂ)
  have ha_cd : ContDiff ℝ 2 a := Real.contDiff_exp.comp hg_cd
  have hw_cd : ContDiffOn ℝ 2 w Ω := fun z hz ↦ by
    obtain ⟨hb_cd, _, _⟩ := boundaryLog_halfSpace_levi_ineq hn hz 0
    exact (ha_cd.contDiffAt.mul hb_cd).contDiffWithinAt
  refine ⟨hw_cd, (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg
    (complexUpperHalfSpace n hn).isOpen hw_cd).2 fun z hz v ↦ ?_⟩
  have hg_psh : 0 ≤ (TauCeti.leviForm g z v v).re := by
    have hcomp := TauCeti.le_re_leviForm_scalar_comp_apply_self
      (φ := φ) (f := fun u : EuclideanSpace ℂ (Fin n) ↦ ‖u‖ ^ 2)
      hφ_cd.contDiffAt (contDiff_norm_sq ℂ).contDiffAt (hφ_d2 (‖z‖ ^ 2)) v
    have hnorm : (TauCeti.leviForm (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖u‖ ^ 2) z v v).re =
        ‖v‖ ^ 2 := by
      simp [TauCeti.leviForm_norm_sq, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    rw [hnorm] at hcomp
    exact (mul_nonneg (hφ_d1 (‖z‖ ^ 2)) (sq_nonneg ‖v‖)).trans hcomp
  have ha_ineq := exp_comp_levi_ineq v hg_cd.contDiffAt hg_psh
  obtain ⟨hb_cd, hb_pos, hb_ineq⟩ := boundaryLog_halfSpace_levi_ineq hn hz v
  exact re_leviForm_mul_nonneg ha_cd.contDiffAt hb_cd (Real.exp_pos _) hb_pos v ha_ineq hb_ineq

private lemma weightedCurvatureQuad_norm_sq_add_psh_le {n q : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℂ (Fin n) → ℝ} (hw_c2 : ContDiffOn ℝ 2 w Ω)
    (hw_psh : IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Ω)
    (v : DolbeaultForm n (q + 1)) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Ω) :
    weightedCurvatureQuad (fun u ↦ ‖u‖ ^ 2 + w u) v z ≤
      ∑ I : Fin (q + 1) ↪o Fin n, ‖v I z‖ ^ 2 := by
  let φ₁ : EuclideanSpace ℂ (Fin n) → ℝ := fun u ↦ ‖u‖ ^ 2 - 1
  let φ₂ : EuclideanSpace ℂ (Fin n) → ℝ := fun u ↦ w u + 1
  have hφ₁_c2 : ContDiffOn ℝ 2 φ₁ Ω := ((contDiff_norm_sq ℂ).sub contDiff_const).contDiffOn
  have hφ₂_c2 : ContDiffOn ℝ 2 φ₂ Ω := hw_c2.add contDiffOn_const
  have hφ₂_psh : IsPlurisubharmonicOn (fun u ↦ (φ₂ u : EReal)) Ω :=
    (hw_psh.add (isPlurisubharmonicOn_coe_const 1 Ω)).congr fun _ _ ↦ (EReal.coe_add _ _).symm
  have hsum_eq : (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖u‖ ^ 2 + w u) = φ₁ + φ₂ := by
    ext u; simp [φ₁, φ₂]
  have hcomp := weightedCurvatureQuad_add_psh_le (q := q + 1) hΩ hφ₁_c2 hφ₂_c2 hφ₂_psh hz
    (isCompoundPosDef_norm_sq_sub_one (Nat.succ_pos q) z) v
  rw [← hsum_eq] at hcomp
  have hφ₁_quad : weightedCurvatureQuad φ₁ v z =
      (∑ I : Fin (q + 1) ↪o Fin n, ‖v I z‖ ^ 2) / (q + 1 : ℝ) := by
    rw [weightedCurvatureQuad_apply, compoundCurvatureMatrix_norm_sq_sub_one]
    have hq_ne : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    have hinv : (((q + 1 : ℕ) : ℂ) • (1 : Matrix (Fin (q + 1) ↪o Fin n)
        (Fin (q + 1) ↪o Fin n) ℂ))⁻¹ = (((q + 1 : ℕ) : ℂ)⁻¹) • 1 := by
      have hmul : (((q + 1 : ℕ) : ℂ) • (1 : Matrix (Fin (q + 1) ↪o Fin n)
          (Fin (q + 1) ↪o Fin n) ℂ)) * ((((q + 1 : ℕ) : ℂ)⁻¹) • 1) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hq_ne, one_smul, mul_one]
      exact Matrix.inv_eq_right_inv hmul
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      show (((q + 1 : ℕ) : ℂ)⁻¹) = ((((q + 1 : ℝ)⁻¹ : ℝ)) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    have hdot : (star (fun I ↦ v I z) ⬝ᵥ (fun I ↦ v I z)).re =
        ∑ I : Fin (q + 1) ↪o Fin n, ‖v I z‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hdot, inv_mul_eq_div]
  have hdiv_le : (∑ I : Fin (q + 1) ↪o Fin n, ‖v I z‖ ^ 2) / (q + 1 : ℝ) ≤
      ∑ I : Fin (q + 1) ↪o Fin n, ‖v I z‖ ^ 2 := by
    refine div_le_self (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    exact_mod_cast Nat.succ_pos q
  exact hcomp.trans (hφ₁_quad.le.trans hdiv_le)

private lemma integrable_exp_neg_norm_sq_complex (n : ℕ) :
    Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖z‖ ^ 2)) volume := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin n))
  have hmp : MeasurePreserving b.repr volume volume := b.measurePreserving_repr
  have hgauss : Integrable (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ
      (EuclideanSpace ℂ (Fin n)))) ↦ Real.exp (-‖x‖ ^ 2)) volume := by
    have hpi : Integrable (fun y : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) → ℝ ↦
        ∏ i, Real.exp (-(y i) ^ 2)) volume := by
      have h1 : Integrable (fun y : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) → ℝ ↦
          ∏ i, Real.exp (-(y i) ^ 2)) (Measure.pi fun _ ↦ (volume : Measure ℝ)) :=
        Integrable.fintype_prod fun _ ↦ by
          simpa [one_mul] using integrable_exp_neg_mul_sq zero_lt_one
      exact h1
    have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2
        (Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
    have hcomp := (hmp2.integrable_comp_emb (MeasurableEquiv.toLp 2 _).symm.measurableEmbedding
      (g := fun y : Fin (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) → ℝ ↦
        ∏ i, Real.exp (-(y i) ^ 2))).mpr hpi
    refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, MeasurableEquiv.coe_toLp_symm, ← Real.exp_sum,
      Finset.sum_neg_distrib, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hcomp := (hmp.integrable_comp_emb
    b.repr.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (g := fun x ↦ Real.exp (-‖x‖ ^ 2))).mpr hgauss
  exact hcomp.congr (Eventually.of_forall fun z ↦ by simp [b.repr.norm_map z])

/-- **Smooth Strictly Plurisubharmonic Growth Weight on the Complex Upper Half-Space**:
given any nonnegative radial growth sequence `C : ℕ → ℝ` and boundary-order sequence `N : ℕ → ℕ`,
there exists a weight
`ρ z = ‖z‖ ^ 2 + Real.exp (φ (‖z‖ ^ 2)) * (4 + Real.log (1 + ((z.ofLp ⟨n - 1, _⟩).im)⁻¹))`
on `Ω = complexUpperHalfSpace n hn` that is `C²`, plurisubharmonic, `(q + 1)`-compound positive
for every `q + 1 ≤ n`, dominates every `C¹` `(0, q + 1)`-form `v` obeying the prescribed radial
and boundary growth bounds so that `weightedCurvatureQuad ρ v * exp(-ρ)` is integrable on `Ω`,
and satisfies a local polynomial lower bound `c * (Im z_{n-1})^M ≤ exp(-ρ z)` on every ball
`closedBall 0 R ∩ Ω`. -/
theorem exists_psh_growth_weight_halfSpace {n : ℕ} (hn : 1 ≤ n)
    (C : ℕ → ℝ) (hC : ∀ k, 0 ≤ C k) (N : ℕ → ℕ) :
    ∃ ρ : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiffOn ℝ 2 ρ (complexUpperHalfSpace n hn) ∧
      IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) (complexUpperHalfSpace n hn) ∧
      (∀ q : ℕ, q + 1 ≤ n →
        IsSmoothCompoundPosWeightOn (q + 1) (complexUpperHalfSpace n hn) ρ) ∧
      (∀ (q : ℕ), q + 1 ≤ n → ∀ v : DolbeaultForm n (q + 1),
        (∀ I : Fin (q + 1) ↪o Fin n, ContDiffOn ℝ 1 (v I) (complexUpperHalfSpace n hn)) →
        (∀ k : ℕ, ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (k + 1 : ℝ) ∩
            (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))),
          ∀ I : Fin (q + 1) ↪o Fin n,
            ‖v I z‖ ≤ C k * (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹ ^ (N k))) →
        IntegrableOn (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z))
          (complexUpperHalfSpace n hn) volume) ∧
      (∀ R : ℝ, 0 ≤ R → ∃ (c : ℝ) (M : ℕ), 0 < c ∧
        ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R ∩
            (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))),
          c * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M ≤ Real.exp (-ρ z)) := by
  let target : ℕ → ℝ := fun m ↦
    Real.log (max (2 * (N m : ℝ)) (Real.log ((C m + 1) ^ 2 + 1) + 1) + 1)
  let A : ℕ → ℝ := fun j ↦ (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one target
  obtain ⟨φ, hφ_cd, _, hφ_d1, hφ_d2, hφ_mono, hφ_grow⟩ := exists_smooth_convex_fast_growth A
  let Ω : Set (EuclideanSpace ℂ (Fin n)) := complexUpperHalfSpace n hn
  let w : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦
    Real.exp (φ (‖z‖ ^ 2)) * (4 + Real.log (1 + ((z.ofLp ⟨n - 1, by omega⟩).im)⁻¹))
  let ρ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ 2 + w z
  obtain ⟨hw_c2, hw_psh⟩ :=
    product_weight_contDiffOn_and_psh hn (hφ_cd.of_le (by simp)) hφ_d1 hφ_d2
  have hnorm_c2 : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) Ω :=
    (contDiff_norm_sq ℂ).contDiffOn
  have hρ_c2 : ContDiffOn ℝ 2 ρ Ω := hnorm_c2.add hw_c2
  have hnorm_psh : IsPlurisubharmonicOn (fun z : EuclideanSpace ℂ (Fin n) ↦ ((‖z‖ ^ 2 : ℝ) : EReal))
      Ω := by
    refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg (complexUpperHalfSpace n hn).isOpen
      hnorm_c2).2 fun z _ v ↦ ?_
    simp [TauCeti.leviForm_norm_sq, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hρ_psh : IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) Ω :=
    (hnorm_psh.add hw_psh).congr fun _ _ ↦ (EReal.coe_add _ _).symm
  have hρ_comp : ∀ q : ℕ, q + 1 ≤ n → IsSmoothCompoundPosWeightOn (q + 1) Ω ρ := by
    intro q _
    have hsplit : ρ = (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2 - 1) + fun z ↦ w z + 1 := by
      ext z; simp [ρ]
    have h1_c2 : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2 - 1) Ω :=
      ((contDiff_norm_sq ℂ).sub contDiff_const).contDiffOn
    have h1_psh : IsPlurisubharmonicOn
        (fun z : EuclideanSpace ℂ (Fin n) ↦ ((‖z‖ ^ 2 - 1 : ℝ) : EReal)) Ω := by
      refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg (complexUpperHalfSpace n hn).isOpen
        h1_c2).2 fun z _ v ↦ ?_
      have hs : (fun u : EuclideanSpace ℂ (Fin n) ↦ ‖u‖ ^ 2 - 1) =
          (fun u ↦ ‖u‖ ^ 2) + fun _ ↦ (-1 : ℝ) := by ext u; simp [sub_eq_add_neg]
      rw [hs, TauCeti.leviForm_add (contDiff_norm_sq ℂ).contDiffAt contDiffAt_const,
        TauCeti.leviForm_norm_sq]
      have hc0 : TauCeti.leviForm (fun _ : EuclideanSpace ℂ (Fin n) ↦ (-1 : ℝ)) z v v = 0 := by
        apply Complex.ext <;> simp [TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]
      simp [hc0, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    have h1_smooth : IsSmoothCompoundPosWeightOn (q + 1) Ω
        (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2 - 1) :=
      ⟨h1_c2, h1_psh, fun z _ ↦ isCompoundPosDef_norm_sq_sub_one (Nat.succ_pos q) z⟩
    have h2_c2 : ContDiffOn ℝ 2 (fun z ↦ w z + 1) Ω := hw_c2.add contDiffOn_const
    have h2_psh : IsPlurisubharmonicOn (fun z ↦ ((w z + 1 : ℝ) : EReal)) Ω :=
      (hw_psh.add (isPlurisubharmonicOn_coe_const 1 Ω)).congr fun _ _ ↦ (EReal.coe_add _ _).symm
    rw [hsplit]
    exact h1_smooth.add_psh (complexUpperHalfSpace n hn).isOpen h2_c2 h2_psh
  refine ⟨ρ, hρ_c2, hρ_psh, hρ_comp, ?_, ?_⟩
  · intro q hqn v hv_c1 hv_bound
    have hcont : ContinuousOn (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) Ω :=
      (continuousOn_weightedCurvatureQuad (complexUpperHalfSpace n hn).isOpen hρ_c2
        (hρ_comp q hqn).2.2 fun I ↦ (hv_c1 I).continuousOn).mul
        (Real.continuous_exp.comp_continuousOn hρ_c2.continuousOn.neg)
    let cardQ : ℝ := (Fintype.card (Fin (q + 1) ↪o Fin n) : ℝ)
    have hgauss : IntegrableOn (fun z : EuclideanSpace ℂ (Fin n) ↦
        (4 * cardQ) * Real.exp (-‖z‖ ^ 2)) Ω volume :=
      ((integrable_exp_neg_norm_sq_complex n).const_mul (4 * cardQ)).integrableOn
    refine hgauss.mono'
      (hcont.aestronglyMeasurable (complexUpperHalfSpace n hn).isOpen.measurableSet) ?_
    filter_upwards [ae_restrict_mem (complexUpperHalfSpace n hn).isOpen.measurableSet] with z hz
    have hquad_nn : 0 ≤ weightedCurvatureQuad ρ v z :=
      weightedCurvatureQuad_nonneg ((hρ_comp q hqn).2.2 z hz) v
    rw [Real.norm_of_nonneg (mul_nonneg hquad_nn (Real.exp_nonneg _))]
    have hquad_le := weightedCurvatureQuad_norm_sq_add_psh_le
      (complexUpperHalfSpace n hn).isOpen hw_c2 hw_psh v hz
    let k : ℕ := Nat.floor ‖z‖
    have hk_le : (k : ℝ) ≤ ‖z‖ := Nat.floor_le (norm_nonneg z)
    have hlt_k1 : ‖z‖ < (k : ℝ) + 1 := Nat.lt_floor_add_one ‖z‖
    have hz_ball : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) (k + 1 : ℝ) ∩ Ω :=
      ⟨mem_closedBall_zero_iff.mpr hlt_k1.le, hz⟩
    have hksq_le : ((k ^ 2 : ℕ) : ℝ) ≤ ‖z‖ ^ 2 := by
      push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
    have hφ_ge : target k ≤ φ (‖z‖ ^ 2) := by
      have hk_le_sq : k ≤ k ^ 2 := by nlinarith
      have hA_ge : target k ≤ A (k ^ 2) :=
        Finset.le_sup' target (Finset.mem_range.mpr (by omega))
      exact hA_ge.trans (hφ_grow (k ^ 2) (‖z‖ ^ 2) hksq_le)
    have hexp_φ_ge : max (2 * (N k : ℝ)) (Real.log ((C k + 1) ^ 2 + 1) + 1) + 1 ≤
        Real.exp (φ (‖z‖ ^ 2)) := by
      have hpos : 0 < max (2 * (N k : ℝ)) (Real.log ((C k + 1) ^ 2 + 1) + 1) + 1 := by
        have h1 : 0 ≤ max (2 * (N k : ℝ)) (Real.log ((C k + 1) ^ 2 + 1) + 1) :=
          le_trans (by positivity : (0 : ℝ) ≤ 2 * (N k : ℝ)) (le_max_left _ _)
        linarith
      exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hφ_ge)
    have hE_ge_N : 2 * (N k : ℝ) ≤ Real.exp (φ (‖z‖ ^ 2)) :=
      (le_max_left _ _).trans (by linarith)
    have hE_ge_C : Real.log ((C k + 1) ^ 2 + 1) ≤ Real.exp (φ (‖z‖ ^ 2)) := by
      have h1 : Real.log ((C k + 1) ^ 2 + 1) + 1 ≤
          max (2 * (N k : ℝ)) (Real.log ((C k + 1) ^ 2 + 1) + 1) := le_max_right _ _
      linarith
    set y : ℝ := (z.ofLp ⟨n - 1, by omega⟩).im
    have hy_pos : 0 < y := hz
    have h1y_ge1 : 1 ≤ 1 + y⁻¹ := by linarith [inv_pos.mpr hy_pos]
    have h1y_pos : 0 < 1 + y⁻¹ := by positivity
    have hlog_nn : 0 ≤ Real.log (1 + y⁻¹) := Real.log_nonneg h1y_ge1
    have hpow_le : (1 + y⁻¹ ^ (N k)) ^ 2 ≤ 4 * (1 + y⁻¹) ^ (2 * N k) := by
      have h1 : 1 + y⁻¹ ^ (N k) ≤ 2 * (1 + y⁻¹) ^ (N k) := by
        have ha : (1 : ℝ) ≤ (1 + y⁻¹) ^ (N k) := one_le_pow₀ h1y_ge1
        have hb : y⁻¹ ^ (N k) ≤ (1 + y⁻¹) ^ (N k) :=
          pow_le_pow_left₀ (inv_pos.mpr hy_pos).le (by linarith) (N k)
        linarith
      have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + y⁻¹ ^ (N k)) h1 2
      rw [mul_pow, ← pow_mul, mul_comm (N k) 2] at h2
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rwa [h4] at h2
    have hv_sum : ∑ I : Fin (q + 1) ↪o Fin n, ‖v I z‖ ^ 2 ≤
        cardQ * (C k ^ 2 * (4 * (1 + y⁻¹) ^ (2 * N k))) := by
      calc ∑ I : Fin (q + 1) ↪o Fin n, ‖v I z‖ ^ 2
          ≤ ∑ _I : Fin (q + 1) ↪o Fin n, (C k * (1 + y⁻¹ ^ (N k))) ^ 2 :=
            Finset.sum_le_sum fun I _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hv_bound k z hz_ball I) 2
        _ = cardQ * (C k ^ 2 * (1 + y⁻¹ ^ (N k)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
        _ ≤ cardQ * (C k ^ 2 * (4 * (1 + y⁻¹) ^ (2 * N k))) := by gcongr
    have hC_le_exp : C k ^ 2 ≤ Real.exp (Real.exp (φ (‖z‖ ^ 2))) := by
      have h1 : C k ^ 2 ≤ (C k + 1) ^ 2 + 1 := by nlinarith [hC k]
      have h2 : (C k + 1) ^ 2 + 1 = Real.exp (Real.log ((C k + 1) ^ 2 + 1)) :=
        (Real.exp_log (by positivity)).symm
      exact h1.trans (h2.le.trans (Real.exp_le_exp.mpr hE_ge_C))
    have hpow_le_exp : (1 + y⁻¹) ^ (2 * N k) ≤
        Real.exp (Real.exp (φ (‖z‖ ^ 2)) * Real.log (1 + y⁻¹)) := by
      have h1 : (1 + y⁻¹) ^ (2 * N k) = Real.exp ((2 * (N k : ℝ)) * Real.log (1 + y⁻¹)) := by
        rw [show (2 * (N k : ℝ)) * Real.log (1 + y⁻¹) = Real.log (1 + y⁻¹) * ((2 * N k : ℕ) : ℝ)
            by push_cast; ring,
          Real.exp_mul, Real.exp_log h1y_pos, Real.rpow_natCast]
      rw [h1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hE_ge_N hlog_nn)
    have hprod_le : C k ^ 2 * (1 + y⁻¹) ^ (2 * N k) ≤ Real.exp (w z) := by
      have h1 := mul_le_mul hC_le_exp hpow_le_exp (by positivity) (Real.exp_nonneg _)
      rw [← Real.exp_add] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      dsimp [w]; nlinarith [Real.exp_nonneg (φ (‖z‖ ^ 2))]
    have hexp_split : Real.exp (-ρ z) = Real.exp (-‖z‖ ^ 2) * (Real.exp (w z))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; dsimp [ρ]; ring
    calc weightedCurvatureQuad ρ v z * Real.exp (-ρ z)
        ≤ (∑ I : Fin (q + 1) ↪o Fin n, ‖v I z‖ ^ 2) * Real.exp (-ρ z) :=
          mul_le_mul_of_nonneg_right hquad_le (Real.exp_nonneg _)
      _ ≤ (cardQ * (C k ^ 2 * (4 * (1 + y⁻¹) ^ (2 * N k)))) * Real.exp (-ρ z) :=
          mul_le_mul_of_nonneg_right hv_sum (Real.exp_nonneg _)
      _ = (4 * cardQ) * Real.exp (-‖z‖ ^ 2) *
            ((C k ^ 2 * (1 + y⁻¹) ^ (2 * N k)) * (Real.exp (w z))⁻¹) := by
          rw [hexp_split]; ring
      _ ≤ (4 * cardQ) * Real.exp (-‖z‖ ^ 2) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
          exact hprod_le
      _ = (4 * cardQ) * Real.exp (-‖z‖ ^ 2) := mul_one _
  · intro R hR
    let E₀ : ℝ := Real.exp (φ (R ^ 2))
    let M : ℕ := Nat.ceil E₀
    have hE₀_le_M : E₀ ≤ (M : ℝ) := Nat.le_ceil E₀
    let c' : ℝ := Real.exp (-(R ^ 2 + 4 * E₀)) / (1 + R) ^ M
    refine ⟨c', M, by positivity, fun z hz ↦ ?_⟩
    set y : ℝ := (z.ofLp ⟨n - 1, by omega⟩).im
    have hy_pos : 0 < y := hz.2
    have hz_norm : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz.1
    have hz_sq : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
    have hy_le_R : y ≤ R :=
      (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
        ((PiLp.norm_apply_le z ⟨n - 1, by omega⟩).trans hz_norm))
    have hφ_le : Real.exp (φ (‖z‖ ^ 2)) ≤ E₀ := Real.exp_le_exp.mpr (hφ_mono hz_sq)
    have hlog_nn : 0 ≤ Real.log (1 + y⁻¹) := Real.log_nonneg (by linarith [inv_pos.mpr hy_pos])
    have h1y_le : 1 + y⁻¹ ≤ (1 + R) / y := by
      rw [show 1 + y⁻¹ = (y + 1) / y by field_simp [hy_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hy_pos.le
    have hlog_le : Real.log (1 + y⁻¹) ≤ Real.log ((1 + R) / y) :=
      Real.log_le_log (by positivity) h1y_le
    have hρ_le : ρ z ≤ (R ^ 2 + 4 * E₀) + (M : ℝ) * Real.log ((1 + R) / y) := by
      have hw_le : w z ≤ E₀ * (4 + Real.log (1 + y⁻¹)) :=
        mul_le_mul_of_nonneg_right hφ_le (by linarith)
      have hlog_M : E₀ * Real.log (1 + y⁻¹) ≤ (M : ℝ) * Real.log ((1 + R) / y) :=
        mul_le_mul hE₀_le_M hlog_le hlog_nn (Nat.cast_nonneg M)
      dsimp [ρ]; linarith
    have hcalc : c' * y ^ M =
        Real.exp (-((R ^ 2 + 4 * E₀) + (M : ℝ) * Real.log ((1 + R) / y))) := by
      have hneg_log : -Real.log ((1 + R) / y) = Real.log (y / (1 + R)) := by
        rw [← Real.log_inv, inv_div]
      have hpow_exp : Real.exp (-((M : ℝ) * Real.log ((1 + R) / y))) = (y / (1 + R)) ^ M := by
        rw [show -((M : ℝ) * Real.log ((1 + R) / y)) = Real.log (y / (1 + R)) * (M : ℝ) by
              rw [← hneg_log]; ring,
          Real.exp_mul, Real.exp_log (by positivity : 0 < y / (1 + R)), Real.rpow_natCast]
      rw [neg_add, Real.exp_add, hpow_exp, div_pow]
      dsimp [c']; ring
    rw [hcalc]
    exact Real.exp_le_exp.mpr (neg_le_neg hρ_le)

end HalfSpaceGrowthWeight

/-! ### Part 3: Taylor-Subtracted Global Distribution Extension on Half-Spaces -/

section GlobalDistributionExtension

/-- Normal unit vector `i · e_{n-1}` pointing into `complexUpperHalfSpace n hn`. -/
private noncomputable def normalVec (n : ℕ) (hn : 1 ≤ n) : EuclideanSpace ℂ (Fin n) :=
  EuclideanSpace.single ⟨n - 1, by omega⟩ Complex.I

private lemma norm_normalVec (n : ℕ) (hn : 1 ≤ n) : ‖normalVec n hn‖ = 1 := by
  simp [normalVec]

/-- Real-linear projection onto the boundary hyperplane `{Im z_{n-1} = 0}` along `normalVec`. -/
private noncomputable def boundaryProjCLM (n : ℕ) (hn : 1 ≤ n) :
    EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) -
    (Complex.imCLM.comp
      ((EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).restrictScalars ℝ)).smulRight
      (normalVec n hn)

private lemma boundaryProjCLM_apply {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    boundaryProjCLM n hn z = z - ((z.ofLp ⟨n - 1, by omega⟩).im) • normalVec n hn := rfl

private lemma boundaryProjCLM_add_normal {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    boundaryProjCLM n hn z + ((z.ofLp ⟨n - 1, by omega⟩).im) • normalVec n hn = z := by
  simp [boundaryProjCLM_apply]

private lemma boundaryProjCLM_im_eq_zero {n : ℕ} (hn : 1 ≤ n) (z : EuclideanSpace ℂ (Fin n)) :
    ((boundaryProjCLM n hn z).ofLp ⟨n - 1, by omega⟩).im = 0 := by
  simp [boundaryProjCLM_apply, normalVec]

/-- `j`-th normal directional derivative of `φ : ℂ^n → ℂ` at `z` in direction `normalVec n hn`. -/
private noncomputable def normalIterDeriv {n : ℕ} (hn : 1 ≤ n) (j : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  iteratedDeriv j (fun t : ℝ ↦ φ (z + t • normalVec n hn)) 0

/-- Normal Taylor remainder of order `M` for `φ : ℂ^n → ℂ` subtracted at `boundaryProjCLM n hn z`.
-/
private noncomputable def normalTaylorRem {n : ℕ} (hn : 1 ≤ n) (M : ℕ)
    (φ : EuclideanSpace ℂ (Fin n) → ℂ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  φ z - ∑ j ∈ Finset.range M,
    (((j.factorial : ℝ)⁻¹ * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ j) : ℝ) •
      normalIterDeriv hn j φ (boundaryProjCLM n hn z)

private lemma normalIterDeriv_eq_iteratedFDeriv {n : ℕ} (hn : 1 ≤ n) (j : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (z : EuclideanSpace ℂ (Fin n)) :
    normalIterDeriv hn j φ z =
      iteratedFDeriv ℝ j φ z (fun _ : Fin j ↦ normalVec n hn) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (normalVec n hn)
  have hfun : (fun t : ℝ ↦ φ (z + t • normalVec n hn)) = (fun w ↦ φ (z + w)) ∘ L := by
    ext t; simp [L]
  rw [normalIterDeriv, iteratedDeriv_eq_iteratedFDeriv, hfun]
  have hshift : ContDiff ℝ ∞ (fun w ↦ φ (z + w)) := hφ.comp (contDiff_const.add contDiff_id)
  rw [L.iteratedFDeriv_comp_right hshift 0 (by exact_mod_cast le_top)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero,
    iteratedFDeriv_comp_add_left, add_zero]
  congr 1; ext _; simp [L]

private lemma norm_normalIterDeriv_le {n : ℕ} (hn : 1 ≤ n) (j : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖normalIterDeriv hn j φ z‖ ≤ ‖iteratedFDeriv ℝ j φ z‖ := by
  rw [normalIterDeriv_eq_iteratedFDeriv hn j hφ z]
  calc ‖iteratedFDeriv ℝ j φ z (fun _ : Fin j ↦ normalVec n hn)‖
      ≤ ‖iteratedFDeriv ℝ j φ z‖ * ∏ _ : Fin j, ‖normalVec n hn‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ j φ z‖ := by simp [norm_normalVec]

private lemma normalIterDeriv_add {n : ℕ} (hn : 1 ≤ n) (j : ℕ)
    {φ₁ φ₂ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ₁ : ContDiff ℝ ∞ φ₁) (hφ₂ : ContDiff ℝ ∞ φ₂)
    (z : EuclideanSpace ℂ (Fin n)) :
    normalIterDeriv hn j (φ₁ + φ₂) z =
      normalIterDeriv hn j φ₁ z + normalIterDeriv hn j φ₂ z := by
  have h12 : ContDiff ℝ ∞ (φ₁ + φ₂) := hφ₁.add hφ₂
  rw [normalIterDeriv_eq_iteratedFDeriv hn j h12 z,
    normalIterDeriv_eq_iteratedFDeriv hn j hφ₁ z,
    normalIterDeriv_eq_iteratedFDeriv hn j hφ₂ z,
    iteratedFDeriv_add_apply (hφ₁.contDiffAt.of_le (by exact_mod_cast le_top))
      (hφ₂.contDiffAt.of_le (by exact_mod_cast le_top))]
  rfl

private lemma normalIterDeriv_smul {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (c : ℂ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (z : EuclideanSpace ℂ (Fin n)) :
    normalIterDeriv hn j (c • φ) z = c * normalIterDeriv hn j φ z := by
  have hc : ContDiff ℝ ∞ (c • φ) := contDiff_const.smul hφ
  rw [normalIterDeriv_eq_iteratedFDeriv hn j hc z,
    normalIterDeriv_eq_iteratedFDeriv hn j hφ z,
    iteratedFDeriv_const_smul_apply (hφ.contDiffAt.of_le (by exact_mod_cast le_top))]
  rfl

private lemma normalTaylorRem_add {n : ℕ} (hn : 1 ≤ n) (M : ℕ)
    {φ₁ φ₂ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ₁ : ContDiff ℝ ∞ φ₁) (hφ₂ : ContDiff ℝ ∞ φ₂)
    (z : EuclideanSpace ℂ (Fin n)) :
    normalTaylorRem hn M (φ₁ + φ₂) z =
      normalTaylorRem hn M φ₁ z + normalTaylorRem hn M φ₂ z := by
  simp only [normalTaylorRem, Pi.add_apply, normalIterDeriv_add hn _ hφ₁ hφ₂, smul_add,
    Finset.sum_add_distrib]
  ring

private lemma normalTaylorRem_smul {n : ℕ} (hn : 1 ≤ n) (M : ℕ) (c : ℂ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) (z : EuclideanSpace ℂ (Fin n)) :
    normalTaylorRem hn M (c • φ) z = c * normalTaylorRem hn M φ z := by
  simp only [normalTaylorRem, Pi.smul_apply, smul_eq_mul, normalIterDeriv_smul hn _ c hφ,
    Complex.real_smul, Finset.mul_sum, mul_sub]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma normalTaylorRem_eq_self_of_tsupport_subset_halfSpace {n : ℕ} (hn : 1 ≤ n) (M : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hsupp : tsupport φ ⊆ (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))))
    (z : EuclideanSpace ℂ (Fin n)) :
    normalTaylorRem hn M φ z = φ z := by
  have hzero : ∀ j : ℕ, normalIterDeriv hn j φ (boundaryProjCLM n hn z) = 0 := by
    intro j
    have hnot : boundaryProjCLM n hn z ∉ tsupport φ := fun hm ↦ by
      have hpos : 0 < ((boundaryProjCLM n hn z).ofLp ⟨n - 1, by omega⟩).im := hsupp hm
      rw [boundaryProjCLM_im_eq_zero hn z] at hpos
      exact lt_irrefl 0 hpos
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    have hev : (fun t : ℝ ↦ φ (boundaryProjCLM n hn z + t • normalVec n hn)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have hcont : Continuous (fun t : ℝ ↦ boundaryProjCLM n hn z + t • normalVec n hn) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem : (fun t : ℝ ↦ boundaryProjCLM n hn z + t • normalVec n hn) ⁻¹' (tsupport φ)ᶜ ∈
          𝓝 (0 : ℝ) :=
        (hopen.preimage hcont).mem_nhds (by simpa using hnot)
      filter_upwards [hmem] with t ht
      exact image_eq_zero_of_notMem_tsupport ht
    rw [normalIterDeriv, hev.iteratedDeriv_eq]
    simp
  simp [normalTaylorRem, hzero]

private lemma norm_normalTaylorRem_le {n : ℕ} (hn : 1 ≤ n) (M : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {B : ℝ} (hB : ∀ w : EuclideanSpace ℂ (Fin n), ‖iteratedFDeriv ℝ (M + 1) φ w‖ ≤ B)
    {z : EuclideanSpace ℂ (Fin n)} (hy : 0 ≤ (z.ofLp ⟨n - 1, by omega⟩).im) :
    ‖normalTaylorRem hn (M + 1) φ z‖ ≤
      B * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ (M + 1) / (M.factorial : ℝ) := by
  set y : ℝ := (z.ofLp ⟨n - 1, by omega⟩).im with hy_def
  set z₀ : EuclideanSpace ℂ (Fin n) := boundaryProjCLM n hn z
  let g : ℝ → ℂ := fun t ↦ φ (z₀ + t • normalVec n hn)
  have hg_cd : ContDiff ℝ ∞ g :=
    hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg_y : g y = φ z := by dsimp [g, z₀, y]; rw [boundaryProjCLM_add_normal]
  rcases eq_or_lt_of_le hy with hy0 | hy_pos
  · have hz_eq : z = z₀ := by
      dsimp [z₀]; rw [boundaryProjCLM_apply, ← hy_def, ← hy0, zero_smul, sub_zero]
    have hrem0 : normalTaylorRem hn (M + 1) φ z = 0 := by
      simp only [normalTaylorRem, Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range M,
          (((k + 1).factorial : ℝ)⁻¹ * (z.ofLp ⟨n - 1, by omega⟩).im ^ (k + 1)) •
            normalIterDeriv hn (k + 1) φ (boundaryProjCLM n hn z) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [← hy_def, ← hy0, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_smul]
      rw [htail, zero_add]
      have h0 : normalIterDeriv hn 0 φ (boundaryProjCLM n hn z) = φ z := by
        change normalIterDeriv hn 0 φ z₀ = φ z
        rw [← hz_eq]
        simp [normalIterDeriv]
      simp [h0]
    rw [hrem0, norm_zero, ← hy0, zero_pow (Nat.succ_ne_zero M), mul_zero, zero_div]
  · have hrem_eq : normalTaylorRem hn (M + 1) φ z =
        g y - taylorWithinEval g M (Set.Icc 0 y) 0 y := by
      rw [taylor_within_apply, hg_y]
      dsimp [normalTaylorRem]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hy_pos)
        (hg_cd.contDiffAt.of_le (by exact_mod_cast le_top)) (Set.left_mem_Icc.mpr hy_pos.le)]
      rfl
    rw [hrem_eq]
    have htb := taylor_mean_remainder_bound (n := M) (C := B)
      (hg_cd.of_le (by exact_mod_cast le_top)).contDiffOn
      (Set.right_mem_Icc.mpr hy_pos.le) fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hy_pos)
        (hg_cd.contDiffAt.of_le (by exact_mod_cast le_top)) ht]
      have hshift : iteratedDeriv (M + 1) g t =
          normalIterDeriv hn (M + 1) φ (z₀ + t • normalVec n hn) := by
        rw [normalIterDeriv, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
        have heq : (fun s : ℝ ↦ φ (z₀ + t • normalVec n hn + s • normalVec n hn)) =
            fun s : ℝ ↦ g (t + s) := by
          ext s; dsimp [g]; rw [add_smul, add_assoc]
        rw [heq, iteratedFDeriv_comp_add_left, add_zero]
      rw [hshift]
      exact (norm_normalIterDeriv_le hn (M + 1) hφ _).trans (hB _)
    simpa [sub_zero] using htb

private lemma continuous_normalTaylorRem {n : ℕ} (hn : 1 ≤ n) (M : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (normalTaylorRem hn M φ) := by
  have hterm : ∀ j : ℕ, Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦
      normalIterDeriv hn j φ (boundaryProjCLM n hn z)) := fun j ↦ by
    have heq : (fun z ↦ normalIterDeriv hn j φ (boundaryProjCLM n hn z)) =
        fun z ↦ iteratedFDeriv ℝ j φ (boundaryProjCLM n hn z) (fun _ : Fin j ↦ normalVec n hn) :=
      funext fun z ↦ normalIterDeriv_eq_iteratedFDeriv hn j hφ _
    rw [heq]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ EuclideanSpace ℂ (Fin n)) ℂ
      (fun _ ↦ normalVec n hn)).continuous.comp
      ((hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
        (boundaryProjCLM n hn).continuous)
  refine hφ.continuous.sub (continuous_finsetSum (Finset.range M) fun j _ ↦ ?_)
  exact (continuous_const.mul ((Complex.continuous_im.comp
    (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous).pow j)).smul (hterm j)

private noncomputable def radialCutoff {n : ℕ} (k : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  1 - Real.smoothTransition (‖z‖ ^ 2 - (k + 1 : ℝ) ^ 2)

private lemma contDiff_radialCutoff {n : ℕ} (k : ℕ) : ContDiff ℝ ∞ (radialCutoff (n := n) k) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℂ).sub contDiff_const))

private lemma radialCutoff_eq_one_of_le {n k : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : ‖z‖ ≤ (k + 1 : ℝ)) : radialCutoff k z = 1 := by
  have hsq : ‖z‖ ^ 2 ≤ (k + 1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have h0 : Real.smoothTransition (‖z‖ ^ 2 - (k + 1 : ℝ) ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [radialCutoff, h0]

private lemma radialCutoff_eq_zero_of_ge {n k : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : (k + 2 : ℝ) ≤ ‖z‖) : radialCutoff k z = 0 := by
  have hsq : (k + 2 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
  have h1 : 1 ≤ ‖z‖ ^ 2 - (k + 1 : ℝ) ^ 2 := by nlinarith
  simp [radialCutoff, Real.smoothTransition.one_of_one_le h1]

private noncomputable def radialShell {n : ℕ} (k : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  match k with
  | 0 => radialCutoff 0 z
  | k' + 1 => radialCutoff (k' + 1) z - radialCutoff k' z

private lemma contDiff_radialShell {n : ℕ} (k : ℕ) : ContDiff ℝ ∞ (radialShell (n := n) k) := by
  cases k with
  | zero => exact contDiff_radialCutoff 0
  | succ k' => exact (contDiff_radialCutoff (k' + 1)).sub (contDiff_radialCutoff k')

private lemma radialShell_eq_zero_of_norm_ge {n k : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : (k + 2 : ℝ) ≤ ‖z‖) : radialShell k z = 0 := by
  cases k with
  | zero => exact radialCutoff_eq_zero_of_ge hz
  | succ k' =>
    have h1 : radialCutoff (k' + 1) z = 0 := radialCutoff_eq_zero_of_ge hz
    have h2 : radialCutoff k' z = 0 := radialCutoff_eq_zero_of_ge (by push_cast at hz ⊢; linarith)
    simp [radialShell, h1, h2]

private lemma sum_radialShell_eq_radialCutoff {n : ℕ} (m : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    ∑ k ∈ Finset.range (m + 1), radialShell k z = radialCutoff m z := by
  induction m with
  | zero => simp [radialShell]
  | succ r ih => rw [Finset.sum_range_succ, ih]; simp [radialShell]

private lemma integrableOn_mul_normalTaylorRem_and_bound {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 ≤ R) {M : ℕ} {u : EuclideanSpace ℂ (Fin n) → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (complexUpperHalfSpace n hn : Set _)))
    (hu_int : IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M)
      (closedBall 0 R ∩ (complexUpperHalfSpace n hn : Set _)) volume) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ : EuclideanSpace ℂ (Fin n) → ℂ) (B : ℝ),
        ContDiff ℝ ∞ φ → 0 ≤ B →
        (∀ w : EuclideanSpace ℂ (Fin n), ‖iteratedFDeriv ℝ (M + 1) φ w‖ ≤ B) →
        IntegrableOn (fun z ↦ u z * normalTaylorRem hn (M + 1) φ z)
          (closedBall 0 R ∩ (complexUpperHalfSpace n hn : Set _)) volume ∧
        ‖∫ z in closedBall 0 R ∩ (complexUpperHalfSpace n hn : Set _),
            u z * normalTaylorRem hn (M + 1) φ z‖ ≤ C * B := by
  let S : Set (EuclideanSpace ℂ (Fin n)) :=
    closedBall 0 R ∩ (complexUpperHalfSpace n hn : Set _)
  have hS_meas : MeasurableSet S :=
    measurableSet_closedBall.inter (complexUpperHalfSpace n hn).isOpen.measurableSet
  have hS_fin : volume S < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top
  let Iu : ℝ := ∫ z in S, ‖u z‖ ^ 2 * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M
  have hIu_nn : 0 ≤ Iu :=
    setIntegral_nonneg hS_meas fun z hz ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hz.2.le M)
  let C : ℝ := (Iu + R ^ (M + 2) * volume.real S) / (2 * (M.factorial : ℝ))
  refine ⟨C, by positivity, fun φ B hφ hB_nn hB ↦ ?_⟩
  have hdom_int : IntegrableOn (fun z : EuclideanSpace ℂ (Fin n) ↦
      (B / (2 * (M.factorial : ℝ))) *
        (‖u z‖ ^ 2 * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M + R ^ (M + 2))) S volume :=
    (hu_int.add (integrableOn_const (hs := hS_fin.ne))).const_mul _
  have hu_meas_S : AEStronglyMeasurable u (volume.restrict S) :=
    hu_meas.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hrem_meas_S : AEStronglyMeasurable (normalTaylorRem hn (M + 1) φ) (volume.restrict S) :=
    (continuous_normalTaylorRem hn (M + 1) hφ).aestronglyMeasurable
  have hpw : ∀ z ∈ S, ‖u z * normalTaylorRem hn (M + 1) φ z‖ ≤
      (B / (2 * (M.factorial : ℝ))) *
        (‖u z‖ ^ 2 * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M + R ^ (M + 2)) := by
    intro z hz
    set y : ℝ := (z.ofLp ⟨n - 1, by omega⟩).im
    have hy_pos : 0 < y := hz.2
    have hy_le_R : y ≤ R :=
      (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
        ((PiLp.norm_apply_le z ⟨n - 1, by omega⟩).trans (mem_closedBall_zero_iff.mp hz.1)))
    have hrem_le := norm_normalTaylorRem_le hn M hφ hB hy_pos.le
    have hamgm : 2 * (‖u z‖ * y ^ (M + 1)) ≤ ‖u z‖ ^ 2 * y ^ M + y ^ (M + 2) := by
      have hsq : (‖u z‖ * y ^ (M + 1)) ^ 2 = (‖u z‖ ^ 2 * y ^ M) * y ^ (M + 2) := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]; congr 2; omega
      have h1 : (2 * (‖u z‖ * y ^ (M + 1))) ^ 2 ≤ (‖u z‖ ^ 2 * y ^ M + y ^ (M + 2)) ^ 2 := by
        nlinarith [sq_nonneg (‖u z‖ ^ 2 * y ^ M - y ^ (M + 2))]
      have h_rhs_nn : 0 ≤ ‖u z‖ ^ 2 * y ^ M + y ^ (M + 2) := by positivity
      have h_lhs_nn : 0 ≤ 2 * (‖u z‖ * y ^ (M + 1)) := by positivity
      nlinarith
    have hyM2 : y ^ (M + 2) ≤ R ^ (M + 2) := pow_le_pow_left₀ hy_pos.le hy_le_R (M + 2)
    rw [norm_mul]
    calc ‖u z‖ * ‖normalTaylorRem hn (M + 1) φ z‖
        ≤ ‖u z‖ * (B * y ^ (M + 1) / (M.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hrem_le (norm_nonneg _)
      _ = (B / (2 * (M.factorial : ℝ))) * (2 * (‖u z‖ * y ^ (M + 1))) := by ring
      _ ≤ (B / (2 * (M.factorial : ℝ))) * (‖u z‖ ^ 2 * y ^ M + R ^ (M + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hint : IntegrableOn (fun z ↦ u z * normalTaylorRem hn (M + 1) φ z) S volume :=
    hdom_int.mono' (hu_meas_S.mul hrem_meas_S) <| by
      filter_upwards [ae_restrict_mem hS_meas] with z hz
      exact hpw z hz
  refine ⟨hint, ?_⟩
  calc ‖∫ z in S, u z * normalTaylorRem hn (M + 1) φ z‖
      ≤ ∫ z in S, ‖u z * normalTaylorRem hn (M + 1) φ z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in S, (B / (2 * (M.factorial : ℝ))) *
          (‖u z‖ ^ 2 * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M + R ^ (M + 2)) :=
        setIntegral_mono_on hint.norm hdom_int hS_meas hpw
    _ = (B / (2 * (M.factorial : ℝ))) * (Iu + R ^ (M + 2) * volume.real S) := by
        rw [integral_const_mul, integral_add hu_int (integrableOn_const (hs := hS_fin.ne)),
          setIntegral_const, smul_eq_mul, mul_comm (volume.real S)]
    _ = C * B := by dsimp [C]; ring

/-- Continuous `ℂ`-linear functional on `𝓓_{K}(ℂ^n, ℂ)` for a single radial shell `k`. -/
private lemma exists_shell_clm {n : ℕ} (hn : 1 ≤ n) (u : EuclideanSpace ℂ (Fin n) → ℂ)
    (k M_k : ℕ) (C_k : ℝ) (hC_k : 0 ≤ C_k)
    (hspec : ∀ (φ : EuclideanSpace ℂ (Fin n) → ℂ) (B : ℝ),
      ContDiff ℝ ∞ φ → 0 ≤ B →
      (∀ w : EuclideanSpace ℂ (Fin n), ‖iteratedFDeriv ℝ (M_k + 1) φ w‖ ≤ B) →
      IntegrableOn (fun z ↦ u z * normalTaylorRem hn (M_k + 1) φ z)
        (closedBall 0 (k + 2 : ℝ) ∩ (complexUpperHalfSpace n hn : Set _)) volume ∧
      ‖∫ z in closedBall 0 (k + 2 : ℝ) ∩ (complexUpperHalfSpace n hn : Set _),
          u z * normalTaylorRem hn (M_k + 1) φ z‖ ≤ C_k * B)
    (K : Compacts (EuclideanSpace ℂ (Fin n))) :
    ∃ L : 𝓓_{K}(EuclideanSpace ℂ (Fin n), ℂ) →L[ℂ] ℂ,
      ∀ f : 𝓓_{K}(EuclideanSpace ℂ (Fin n), ℂ),
        L f = ∫ z in closedBall (0 : EuclideanSpace ℂ (Fin n)) (k + 2 : ℝ) ∩
            (complexUpperHalfSpace n hn : Set _),
          u z * normalTaylorRem hn (M_k + 1) (fun w ↦ (radialShell k w : ℂ) * f w) z := by
  let E := EuclideanSpace ℂ (Fin n)
  let ψ : E → ℂ := fun w ↦ (radialShell k w : ℂ)
  have hψ_cd : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp (contDiff_radialShell k)
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (k + 2 : ℝ)) fun z hz ↦ by
      have hgt : (k + 2 : ℝ) < ‖z‖ := by simpa using hz
      simp [ψ, radialShell_eq_zero_of_norm_ge hgt.le]
  have hψ_bdd : ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ i ≤ M_k + 1, ∀ z : E, ‖iteratedFDeriv ℝ i ψ z‖ ≤ D₀ := by
    have heach : ∀ i : Fin (M_k + 2), ∃ D : ℝ, ∀ z : E, ‖iteratedFDeriv ℝ i.1 ψ z‖ ≤ D := fun i ↦
      (hψ_cd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
        (hψ_cs.iteratedFDeriv i.1)
    choose D hD using heach
    refine ⟨max 0 (Finset.univ.sup' Finset.univ_nonempty D), le_max_left _ _, fun i hi z ↦ ?_⟩
    exact (hD ⟨i, Nat.lt_succ_of_le hi⟩ z).trans
      ((Finset.le_sup' D (Finset.mem_univ _)).trans (le_max_right _ _))
  obtain ⟨D₀, hD₀_nn, hD₀⟩ := hψ_bdd
  let Afun : 𝓓_{K}(E, ℂ) → ℂ := fun f ↦
    ∫ z in closedBall (0 : E) (k + 2 : ℝ) ∩ (complexUpperHalfSpace n hn : Set _),
      u z * normalTaylorRem hn (M_k + 1) (fun w ↦ ψ w * f w) z
  have hderiv_bound : ∀ f : 𝓓_{K}(E, ℂ), ∀ w : E,
      ‖iteratedFDeriv ℝ (M_k + 1) (fun y ↦ ψ y * f y) w‖ ≤
        (2 ^ (M_k + 1) * D₀) *
          ((Finset.Iic (M_k + 1)).sup fun i ↦ ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K i) f := by
    intro f w
    set S_f : ℝ :=
      ((Finset.Iic (M_k + 1)).sup fun i ↦ ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K i) f
    have hle := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := M_k + 1) hψ_cd f.contDiff w
      (by exact_mod_cast le_top)
    have hsum : ∑ i ∈ Finset.range (M_k + 1 + 1),
        ((M_k + 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ w‖ *
          ‖iteratedFDeriv ℝ (M_k + 1 - i) f w‖ ≤
        ∑ i ∈ Finset.range (M_k + 1 + 1), ((M_k + 1).choose i : ℝ) * D₀ * S_f := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ M_k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hf_le : ‖iteratedFDeriv ℝ (M_k + 1 - i) f w‖ ≤ S_f :=
        (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top (f := f) (x := w) ℂ).trans
          (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr (Nat.sub_le _ _)))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hD₀ i hi_le w) (Nat.cast_nonneg _))
        hf_le (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hD₀_nn)
    have hpow : ∑ i ∈ Finset.range (M_k + 1 + 1), ((M_k + 1).choose i : ℝ) * D₀ * S_f =
        (2 ^ (M_k + 1) * D₀) * S_f := by
      simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    exact hle.trans (hsum.trans_eq hpow)
  have hadd : ∀ f g : 𝓓_{K}(E, ℂ), Afun (f + g) = Afun f + Afun g := by
    intro f g
    have hcd_f : ContDiff ℝ ∞ (fun y ↦ ψ y * f y) := hψ_cd.mul f.contDiff
    have hcd_g : ContDiff ℝ ∞ (fun y ↦ ψ y * g y) := hψ_cd.mul g.contDiff
    have hint_f := (hspec _ _ hcd_f (mul_nonneg (by positivity) (apply_nonneg _ f))
      (hderiv_bound f)).1
    have hint_g := (hspec _ _ hcd_g (mul_nonneg (by positivity) (apply_nonneg _ g))
      (hderiv_bound g)).1
    have hfun : (fun y ↦ ψ y * (f + g) y) = (fun y ↦ ψ y * f y) + (fun y ↦ ψ y * g y) := by
      ext y; simp [mul_add]
    dsimp only [Afun]
    rw [hfun]
    have heq : (fun z ↦ u z * normalTaylorRem hn (M_k + 1)
          ((fun y ↦ ψ y * f y) + (fun y ↦ ψ y * g y)) z) =
        fun z ↦ u z * normalTaylorRem hn (M_k + 1) (fun y ↦ ψ y * f y) z +
          u z * normalTaylorRem hn (M_k + 1) (fun y ↦ ψ y * g y) z := by
      ext z; rw [normalTaylorRem_add hn (M_k + 1) hcd_f hcd_g, mul_add]
    rw [heq, integral_add hint_f hint_g]
  have hsmul : ∀ (c : ℂ) (f : 𝓓_{K}(E, ℂ)), Afun (c • f) = c • Afun f := by
    intro c f
    have hcd_f : ContDiff ℝ ∞ (fun y ↦ ψ y * f y) := hψ_cd.mul f.contDiff
    have hfun : (fun y ↦ ψ y * (c • f) y) = c • (fun y ↦ ψ y * f y) := by
      ext y; simp; ring
    dsimp only [Afun]
    rw [hfun]
    have heq : (fun z ↦ u z * normalTaylorRem hn (M_k + 1) (c • fun y ↦ ψ y * f y) z) =
        fun z ↦ c • (u z * normalTaylorRem hn (M_k + 1) (fun y ↦ ψ y * f y) z) := by
      ext z; rw [normalTaylorRem_smul hn (M_k + 1) c hcd_f]; simp; ring
    rw [heq, integral_smul]
  have hbound : ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓓_{K}(E, ℂ),
      ‖Afun f‖ ≤ C * (s.sup fun i ↦ ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K i) f := by
    refine ⟨Finset.Iic (M_k + 1), C_k * (2 ^ (M_k + 1) * D₀), by positivity, fun f ↦ ?_⟩
    have hmain := (hspec _ _ (hψ_cd.mul f.contDiff)
      (mul_nonneg (by positivity) (apply_nonneg _ f)) (hderiv_bound f)).2
    calc ‖Afun f‖ ≤ C_k * ((2 ^ (M_k + 1) * D₀) * _) := hmain
      _ = C_k * (2 ^ (M_k + 1) * D₀) * _ := by ring
  exact ⟨ContDiffMapSupportedIn.mkCLMtoNormedSpace ℂ Afun hadd hsmul hbound, fun _ ↦ rfl⟩

/-- **Taylor-Subtracted Global Distribution Extension of Locally Polynomial `L²` Functions on
`complexUpperHalfSpace n hn`**: if `u : ℂ^n → ℂ` is `AEStronglyMeasurable` on `Ω` and for every
`R ≥ 0` there exists `M : ℕ` with `‖u z‖² * (Im z_{n-1})^M` integrable on `closedBall 0 R ∩ Ω`,
then there exists a global continuous complex-linear distribution
`T_ext : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ` extending integration against `u`
on `Ω`: for every `φ : 𝓓(complexUpperHalfSpace n hn, ℂ)`,
`T_ext (TestFunction.monoCLMℂ φ) = ∫ z in complexUpperHalfSpace n hn, u z * φ z`. -/
theorem exists_global_dist_extension_of_local_poly_l2 {n : ℕ} (hn : 1 ≤ n)
    (u : EuclideanSpace ℂ (Fin n) → ℂ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (complexUpperHalfSpace n hn : Set _)))
    (hu_poly : ∀ R : ℝ, 0 ≤ R → ∃ M : ℕ,
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M)
        (closedBall 0 R ∩ (complexUpperHalfSpace n hn : Set _)) volume) :
    ∃ T_ext : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ,
      ∀ φ : 𝓓(complexUpperHalfSpace n hn, ℂ),
        T_ext (TestFunction.monoCLMℂ φ) =
          ∫ z in (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))), u z * φ z := by
  let Ω : Opens (EuclideanSpace ℂ (Fin n)) := complexUpperHalfSpace n hn
  let E := EuclideanSpace ℂ (Fin n)
  have hM_exists : ∀ k : ℕ, ∃ M : ℕ,
      IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M)
        (closedBall (0 : E) (k + 2 : ℝ) ∩ (Ω : Set E)) volume :=
    fun k ↦ hu_poly (k + 2 : ℝ) (by positivity)
  choose M hM using hM_exists
  have hC_exists : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ : E → ℂ) (B : ℝ),
        ContDiff ℝ ∞ φ → 0 ≤ B →
        (∀ w : E, ‖iteratedFDeriv ℝ (M k + 1) φ w‖ ≤ B) →
        IntegrableOn (fun z ↦ u z * normalTaylorRem hn (M k + 1) φ z)
          (closedBall (0 : E) (k + 2 : ℝ) ∩ (Ω : Set E)) volume ∧
        ‖∫ z in closedBall (0 : E) (k + 2 : ℝ) ∩ (Ω : Set E),
            u z * normalTaylorRem hn (M k + 1) φ z‖ ≤ C * B :=
    fun k ↦ integrableOn_mul_normalTaylorRem_and_bound hn (by positivity) hu_meas (hM k)
  choose C_shell hC_shell_nn hC_shell using hC_exists
  let shellFun : ℕ → (E → ℂ) → (E → ℂ) := fun k φ z ↦ (radialShell k z : ℂ) * φ z
  let shellVal : ℕ → 𝓓((⊤ : Opens E), ℂ) → ℂ := fun k φ ↦
    ∫ z in closedBall (0 : E) (k + 2 : ℝ) ∩ (Ω : Set E),
      u z * normalTaylorRem hn (M k + 1) (shellFun k φ) z
  have hshellVal_zero_of_rad : ∀ {k : ℕ} {φ : 𝓓((⊤ : Opens E), ℂ)},
      1 ≤ k → (∀ z ∈ tsupport (φ : E → ℂ), ‖z‖ ≤ (k : ℝ)) → shellVal k φ = 0 := by
    intro k φ hk hrad
    have h0 : shellFun k φ = 0 := by
      ext z
      by_cases hz : z ∈ tsupport (φ : E → ℂ)
      · have hle : ‖z‖ ≤ (k : ℝ) := hrad z hz
        cases k with
        | zero => omega
        | succ k' =>
          have h1 : radialCutoff (k' + 1) z = 1 :=
            radialCutoff_eq_one_of_le (by push_cast at hle ⊢; linarith)
          have h2 : radialCutoff k' z = 1 :=
            radialCutoff_eq_one_of_le (by push_cast at hle ⊢; linarith)
          simp [shellFun, radialShell, h1, h2]
      · simp [shellFun, image_eq_zero_of_notMem_tsupport hz]
    have hrem0 : normalTaylorRem hn (M k + 1) (shellFun k φ) = 0 := by
      rw [h0]; ext z; simp [normalTaylorRem, normalIterDeriv]
    simp [shellVal, hrem0]
  let toFun : 𝓓((⊤ : Opens E), ℂ) → ℂ := fun φ ↦ ∑' k : ℕ, shellVal k φ
  choose L_shell hL_shell using fun (K : Compacts E) (k : ℕ) ↦
    exists_shell_clm hn u k (M k) (C_shell k) (hC_shell_nn k) (hC_shell k) K
  have hNK : ∀ K : Compacts E, ∃ N : ℕ, 1 ≤ N ∧ ∀ z ∈ (K : Set E), ‖z‖ ≤ (N : ℝ) := by
    intro K
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
    refine ⟨max 1 (Nat.ceil (max R 0)), le_max_left _ _, fun z hz ↦ ?_⟩
    have h1 : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hz)
    have h2 : R ≤ (Nat.ceil (max R 0) : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
    have h3 : (Nat.ceil (max R 0) : ℝ) ≤ (max 1 (Nat.ceil (max R 0)) : ℕ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (max R 0))
    linarith
  choose N_K hN_K_ge1 hN_K_rad using hNK
  let T_ext : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ :=
    TestFunction.limitCLM ℂ toFun
      (fun K _ ↦ ∑ k ∈ Finset.range (N_K K), L_shell K k)
      (fun K _ f ↦ by
        have hzero : ∀ k : ℕ, k ∉ Finset.range (N_K K) →
            shellVal k (TestFunction.ofSupportedIn (Set.subset_univ _) f) = 0 := by
          intro k hk
          rw [Finset.mem_range, not_lt] at hk
          refine hshellVal_zero_of_rad (le_trans (hN_K_ge1 K) hk) fun z hz ↦ ?_
          exact (hN_K_rad K z (f.tsupport_subset hz)).trans (by exact_mod_cast hk)
        simp only [toFun, tsum_eq_sum hzero, FunLike.coe_sum, Finset.sum_apply, hL_shell]
        rfl)
  refine ⟨T_ext, fun φ ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  let N₀ : ℕ := max 1 (Nat.ceil (max R₀ 0))
  have hN₀_ge1 : 1 ≤ N₀ := le_max_left _ _
  have hφ_rad : ∀ z ∈ tsupport (φ : E → ℂ), ‖z‖ ≤ (N₀ : ℝ) := fun z hz ↦ by
    have h1 : ‖z‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hz)
    have h2 : R₀ ≤ (Nat.ceil (max R₀ 0) : ℝ) := (le_max_left R₀ 0).trans (Nat.le_ceil _)
    have h3 : (Nat.ceil (max R₀ 0) : ℝ) ≤ (N₀ : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (max R₀ 0))
    linarith
  let φ_top : 𝓓((⊤ : Opens E), ℂ) := TestFunction.monoCLMℂ φ
  have hmono_coe : (φ_top : E → ℂ) = (φ : E → ℂ) := by
    ext z; exact TestFunction.monoCLMℂ_apply (Set.subset_univ _) φ z
  have hT_eq : T_ext φ_top = ∑ k ∈ Finset.range N₀, shellVal k φ_top := by
    change toFun φ_top = _
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    refine hshellVal_zero_of_rad (hN₀_ge1.trans hk) fun z hz ↦ ?_
    rw [hmono_coe] at hz
    exact (hφ_rad z hz).trans (by exact_mod_cast hk)
  change T_ext φ_top = _
  rw [hT_eq]
  have hshell_eq : ∀ k ∈ Finset.range N₀,
      shellVal k φ_top = ∫ z in (Ω : Set E), u z * ((radialShell k z : ℂ) * φ z) := by
    intro k _
    have hsupp_k : tsupport (shellFun k φ_top) ⊆ (Ω : Set E) := by
      have hsub : tsupport (shellFun k φ_top) ⊆ tsupport (φ_top : E → ℂ) :=
        tsupport_mul_subset_right (f := fun z : E ↦ (radialShell k z : ℂ)) (g := (φ_top : E → ℂ))
      exact hsub.trans (hmono_coe ▸ φ.tsupport_subset)
    have hrem_id : ∀ z : E,
        normalTaylorRem hn (M k + 1) (shellFun k φ_top) z = (radialShell k z : ℂ) * φ z :=
      fun z ↦ by
        rw [normalTaylorRem_eq_self_of_tsupport_subset_halfSpace hn (M k + 1) hsupp_k z]
        dsimp only [shellFun]
        rw [congrFun hmono_coe z]
    dsimp only [shellVal]
    simp_rw [hrem_id]
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      Ω.isOpen.measurableSet.nullMeasurableSet Set.inter_subset_right ?_
    refine Eventually.of_forall fun z hz ↦ ?_
    have hout : ¬ ‖z‖ ≤ (k + 2 : ℝ) := fun hle ↦ hz.2 ⟨mem_closedBall_zero_iff.mpr hle, hz.1⟩
    simp [radialShell_eq_zero_of_norm_ge (le_of_not_ge hout)]
  have hshell_int : ∀ k ∈ Finset.range N₀,
      IntegrableOn (fun z : E ↦ u z * ((radialShell k z : ℂ) * φ z)) (Ω : Set E) volume := by
    intro k _
    have hcd_k : ContDiff ℝ ∞ (shellFun k φ_top) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_radialShell k)).mul φ_top.contDiff
    have hrad_cs : HasCompactSupport (fun z : E ↦ (radialShell k z : ℂ)) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : E) (k + 2 : ℝ)) fun z hz ↦ by
        have hgt : (k + 2 : ℝ) < ‖z‖ := by simpa using hz
        simp [radialShell_eq_zero_of_norm_ge hgt.le]
    obtain ⟨B, hB⟩ :=
      (hcd_k.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
        (hrad_cs.mul_right.iteratedFDeriv (M k + 1))
    have hint_ball := (hC_shell k _ (max B 0) hcd_k (le_max_right _ _)
      fun w ↦ (hB w).trans (le_max_left _ _)).1
    have hsupp_k : tsupport (shellFun k φ_top) ⊆ (Ω : Set E) := by
      have hsub : tsupport (shellFun k φ_top) ⊆ tsupport (φ_top : E → ℂ) :=
        tsupport_mul_subset_right (f := fun z : E ↦ (radialShell k z : ℂ)) (g := (φ_top : E → ℂ))
      exact hsub.trans (hmono_coe ▸ φ.tsupport_subset)
    have hint_ball' : IntegrableOn (fun z : E ↦ u z * ((radialShell k z : ℂ) * φ z))
        (closedBall (0 : E) (k + 2 : ℝ) ∩ (Ω : Set E)) volume := by
      refine hint_ball.congr_fun (fun z _ ↦ ?_)
        (measurableSet_closedBall.inter Ω.isOpen.measurableSet)
      dsimp only
      rw [normalTaylorRem_eq_self_of_tsupport_subset_halfSpace hn (M k + 1) hsupp_k z]
      dsimp only [shellFun]
      rw [congrFun hmono_coe z]
    refine (integrable_indicator_iff Ω.isOpen.measurableSet).mp ?_
    have hint_ind : Integrable ((closedBall (0 : E) (k + 2 : ℝ) ∩ (Ω : Set E)).indicator
        (fun z : E ↦ u z * ((radialShell k z : ℂ) * φ z))) volume :=
      (integrable_indicator_iff (measurableSet_closedBall.inter Ω.isOpen.measurableSet)).mpr
        hint_ball'
    refine hint_ind.congr (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ (Ω : Set E)
    · by_cases hb : z ∈ closedBall (0 : E) (k + 2 : ℝ)
      · simp [Set.indicator_of_mem, hz, hb]
      · have h0 : radialShell k z = 0 :=
          radialShell_eq_zero_of_norm_ge (le_of_not_ge (by simpa using hb))
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz, hb, h0]
    · simp [Set.indicator_of_notMem, hz]
  rw [Finset.sum_congr rfl hshell_eq, ← integral_finsetSum _ hshell_int]
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun z _ ↦ ?_
  by_cases hz : z ∈ tsupport (φ : E → ℂ)
  · have hle : ‖z‖ ≤ (N₀ : ℝ) := hφ_rad z hz
    have hsum1 : ∑ k ∈ Finset.range N₀, radialShell k z = 1 := by
      cases hN : N₀ with
      | zero => omega
      | succ m =>
        rw [sum_radialShell_eq_radialCutoff m z]
        exact radialCutoff_eq_one_of_le (by rw [hN] at hle; push_cast at hle ⊢; linarith)
    have hsum1C : (∑ k ∈ Finset.range N₀, (radialShell k z : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hsum1, Complex.ofReal_one]
    calc ∑ k ∈ Finset.range N₀, u z * ((radialShell k z : ℂ) * φ z)
        = (∑ k ∈ Finset.range N₀, (radialShell k z : ℂ)) * (u z * φ z) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = u z * φ z := by rw [hsum1C, one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- **Combined Corollary: Global Distribution Extension of Weighted `L²` Dolbeault Forms**:
if `ρ : ℂ^n → ℝ` satisfies the local polynomial lower bound on `complexUpperHalfSpace n hn`
(in particular for any weight produced by `Complex.exists_psh_growth_weight_halfSpace`), and
`u : DolbeaultForm n q` has `AEStronglyMeasurable` components and integrable `weightedL2Density ρ u`
on `complexUpperHalfSpace n hn`, then every component `u I` admits a global continuous
complex-linear distribution extension `T_ext : 𝓓(⊤, ℂ) →L[ℂ] ℂ`. -/
theorem exists_global_dist_extension_of_weighted_l2_density {n q : ℕ} (hn : 1 ≤ n)
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hρ_lb : ∀ R : ℝ, 0 ≤ R → ∃ (c : ℝ) (M : ℕ), 0 < c ∧
      ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R ∩
          (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))),
        c * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M ≤ Real.exp (-ρ z))
    {u : DolbeaultForm n q}
    (hu_meas : ∀ I : Fin q ↪o Fin n,
      AEStronglyMeasurable (u I) (volume.restrict (complexUpperHalfSpace n hn : Set _)))
    (hu_int : IntegrableOn (weightedL2Density ρ u) (complexUpperHalfSpace n hn) volume)
    (I : Fin q ↪o Fin n) :
    ∃ T_ext : 𝓓((⊤ : Opens (EuclideanSpace ℂ (Fin n))), ℂ) →L[ℂ] ℂ,
      ∀ φ : 𝓓(complexUpperHalfSpace n hn, ℂ),
        T_ext (TestFunction.monoCLMℂ φ) =
          ∫ z in (complexUpperHalfSpace n hn : Set (EuclideanSpace ℂ (Fin n))), u I z * φ z := by
  refine exists_global_dist_extension_of_local_poly_l2 hn (u I) (hu_meas I) fun R hR ↦ ?_
  obtain ⟨c, M, hc_pos, hc⟩ := hρ_lb R hR
  refine ⟨M, ?_⟩
  let S : Set (EuclideanSpace ℂ (Fin n)) :=
    closedBall 0 R ∩ (complexUpperHalfSpace n hn : Set _)
  have hS_meas : MeasurableSet S :=
    measurableSet_closedBall.inter (complexUpperHalfSpace n hn).isOpen.measurableSet
  have hdom : IntegrableOn (fun z ↦ c⁻¹ * weightedL2Density ρ u z) S volume :=
    (hu_int.mono_set Set.inter_subset_right).const_mul c⁻¹
  have hmeas_lhs : AEStronglyMeasurable
      (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖u I z‖ ^ 2 * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M)
      (volume.restrict S) :=
    ((hu_meas I).mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)).norm.pow 2
      |>.mul ((Complex.continuous_im.comp
        (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous).pow M).aestronglyMeasurable
  refine hdom.mono' hmeas_lhs ?_
  filter_upwards [ae_restrict_mem hS_meas] with z hz
  have hy_nn : 0 ≤ (z.ofLp ⟨n - 1, by omega⟩).im := hz.2.le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hy_nn M))]
  have hsum_ge : ‖u I z‖ ^ 2 ≤ ∑ J : Fin q ↪o Fin n, ‖u J z‖ ^ 2 :=
    Finset.single_le_sum (fun J _ ↦ sq_nonneg ‖u J z‖) (Finset.mem_univ I)
  have hmul_c : c * (‖u I z‖ ^ 2 * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M) ≤
      weightedL2Density ρ u z := by
    rw [weightedL2Density_apply]
    calc c * (‖u I z‖ ^ 2 * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M)
        = ‖u I z‖ ^ 2 * (c * ((z.ofLp ⟨n - 1, by omega⟩).im) ^ M) := by ring
      _ ≤ (∑ J : Fin q ↪o Fin n, ‖u J z‖ ^ 2) * Real.exp (-ρ z) :=
          mul_le_mul hsum_ge (hc z hz) (mul_nonneg hc_pos.le (pow_nonneg hy_nn M))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hinv := mul_le_mul_of_nonneg_left hmul_c (inv_pos.mpr hc_pos).le
  rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hinv

end GlobalDistributionExtension

end Complex
