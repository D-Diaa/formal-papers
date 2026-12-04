/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.ReciprocalFactorial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.NormNum

/-!
# Hua's Determinantal Limit and Harmonicity of the Vandermonde Determinant

This module develops two foundational analytic-algebraic properties of Vandermonde determinants
over `ℝ`, `ℂ`, `[RCLike 𝕜]`, and arbitrary commutative rings:

1. **Vandermonde scaling, translation, and sign laws**:
   over any commutative ring `R`, `Matrix.det_vandermonde_smul` and
   `Matrix.det_vandermonde_const_add_mul` show that
   `det (vandermonde (c + t • u)) = t ^ (N * (N - 1) / 2) * det (vandermonde u)`, and
   `Matrix.prod_Ioi_sub_eq_neg_one_pow_mul_det_vandermonde` relates Mathlib's
   `det (vandermonde u) = ∏_{i < j} (u j - u i)` to the opposite-sign Vandermonde product
   `∏_{i < j} (u i - u j)` with sign `(-1) ^ (N * (N - 1) / 2)`.
2. **Hua's determinantal limit**:
   for `𝕜` satisfying `RCLike 𝕜` (covering both `ℝ` and `ℂ`), nodes `u : Fin N → 𝕜`, center
   `c : 𝕜`, and `C^{N-1}` functions `f : Fin N → 𝕜 → 𝕜` at `c`, left-factoring the Taylor
   expansion by `(Matrix.vandermonde u)⁻¹` and a diagonal power-scaling matrix yields the limit
   along `𝓝[≠] 0`:
   `det (f j (c + t * u i)) / t ^ (N * (N - 1) / 2) →`
   `(PaperLib.Nat.superfactorial N : 𝕜)⁻¹ * det (vandermonde u) * det (iteratedDeriv i.1 (f j) c)`
   (`Matrix.det_comp_add_smul_div_pow_tendsto`, requiring no injectivity on `u`). When `u` is
   injective, dividing by `det (vandermonde (c + t • u))`, `det (vandermonde (t • u))`, or the
   opposite-sign Vandermonde product yields Hua's limit in shifted, unshifted,
   cleared-superfactorial, `Nat.superFactorial`, and signed-product forms
   (`Matrix.det_comp_add_smul_div_vandermonde_tendsto`,
   `Matrix.det_comp_add_smul_div_vandermonde_mul_tendsto`,
   `Matrix.superfactorial_mul_det_comp_add_smul_div_vandermonde_tendsto`,
   `Matrix.superFactorial_pred_mul_det_comp_add_smul_div_vandermonde_tendsto`,
   `Matrix.det_comp_add_smul_div_prod_sub_tendsto`).
3. **Vandermonde harmonicity**:
   over any commutative ring `R`, expressing the single-coordinate slice of `det (vandermonde x)` as
   the polynomial `Matrix.vandermondeUpdatePoly x i` gives a universal factorization via
   `Matrix.vandermondeMinorProd i x` and proves algebraic harmonicity
   `∑ i, (derivative^[2] (vandermondeUpdatePoly x i)).eval (x i) = 0`
   (`Matrix.sum_eval_derivative_sq_vandermondeUpdatePoly`) by cyclic three-term cancellation in
   `FractionRing (MvPolynomial (Fin N) ℤ)` and evaluation specialization. Over any nontrivially
   normed field `𝕜` (including `ℝ` and `ℂ`), bridging `Polynomial.derivative` to `iteratedDeriv`
   yields `∑ i, iteratedDeriv 2 (fun t ↦ (vandermonde (Function.update x i t)).det) (x i) = 0`
   (`Matrix.sum_iteratedDeriv_two_vandermonde_eq_zero` and its opposite-sign counterpart
   `Matrix.sum_iteratedDeriv_two_prod_sub_eq_zero`).
4. **Non-vacuity and sharpness witnesses**:
   explicit nonzero `N = 2` exponential and `N = 3` trigonometric-exponential witnesses over `ℝ`, an
   `N = 2` exponential witness over `ℂ`, nontrivial `N = 2` and `N = 3` Vandermonde harmonicity
   witnesses over `ℝ` and `ℂ` (with all three `N = 3` second derivatives nonzero), and sharpness
   counterexamples showing failure of Hua's limit when `u` is non-injective or when `f` is only
   continuous (`max x 0`).

## Main declarations

* `Matrix.det_vandermonde_smul`, `Matrix.det_vandermonde_const_add_mul`,
  `Matrix.prod_Ioi_sub_eq_neg_one_pow_mul_det_vandermonde`,
  `Matrix.prod_Ioi_sub_const_add_mul`
* `Matrix.det_comp_add_smul_div_pow_tendsto`,
  `Matrix.det_comp_add_smul_div_vandermonde_tendsto`,
  `Matrix.det_comp_add_smul_div_vandermonde_mul_tendsto`,
  `Matrix.superfactorial_mul_det_comp_add_smul_div_vandermonde_tendsto`,
  `Matrix.superFactorial_pred_mul_det_comp_add_smul_div_vandermonde_tendsto`,
  `Matrix.det_comp_add_smul_div_prod_sub_tendsto`
* `Matrix.vandermondeMinorProd`, `Matrix.vandermondeMinorProd_def`,
  `Matrix.vandermondeMinorProd_map`, `Matrix.vandermondeUpdatePoly`,
  `Matrix.vandermondeUpdatePoly_def`, `Matrix.vandermondeUpdatePoly_eval`,
  `Matrix.vandermondeUpdatePoly_map`, `Matrix.vandermondeUpdatePoly_eq_C_mul_prod`,
  `Matrix.det_vandermonde_update_eq_minorProd_mul`,
  `Matrix.eval_derivative_sq_vandermondeUpdatePoly`,
  `Matrix.sum_eval_derivative_sq_vandermondeUpdatePoly`,
  `Matrix.sum_vandermondeMinorProd_mul_eq_zero`,
  `Matrix.iteratedDeriv_vandermonde_update`,
  `Matrix.sum_iteratedDeriv_two_vandermonde_eq_zero`,
  `Matrix.sum_iteratedDeriv_two_prod_sub_eq_zero`
* `Matrix.det_comp_add_smul_div_vandermonde_witness_exp_two`,
  `Matrix.det_comp_add_smul_div_vandermonde_witness_trig_exp_three`,
  `Matrix.det_comp_add_smul_div_vandermonde_witness_complex_two`,
  `Matrix.sum_iteratedDeriv_two_vandermonde_witness_two`,
  `Matrix.sum_iteratedDeriv_two_vandermonde_witness_three`,
  `Matrix.sum_iteratedDeriv_two_vandermonde_witness_complex_three`,
  `Matrix.det_comp_add_smul_div_vandermonde_not_injective_counterexample`,
  `Matrix.det_comp_add_smul_div_vandermonde_not_contDiff_counterexample`
-/

@[expose] public section

open PaperLib.Nat

noncomputable section

open Filter Finset
open scoped Matrix Nat Topology ContDiff

namespace Matrix

/-! ### 1. Vandermonde Scaling, Translation, and Sign Laws -/

section VandermondeScaling

private lemma sum_card_Ioi_fin (N : ℕ) :
    ∑ i : Fin N, (Finset.Ioi i).card = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (N + 1))).card = N := by
      rw [Fin.Ioi_zero_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsucc : ∀ i : Fin N, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
      intro i
      refine Finset.card_bij (fun j hj ↦ j.pred (Fin.ne_zero_of_lt (Finset.mem_Ioi.mp hj)))
        ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mp (by
          rw [Fin.succ_pred]; exact Finset.mem_Ioi.mp hj))
      · intro j₁ hj₁ j₂ hj₂ h
        simpa [Fin.succ_pred] using congrArg Fin.succ h
      · intro j hj
        exact ⟨j.succ, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)),
          Fin.pred_succ j⟩
    simp_rw [h0, hsucc, ih]
    apply Nat.mul_right_cancel (by decide : 0 < 2)
    have hd1 := Nat.div_mul_cancel (Nat.even_mul_pred_self N).two_dvd
    have hd2 := Nat.div_mul_cancel (Nat.even_mul_pred_self (N + 1)).two_dvd
    rw [Nat.add_sub_cancel] at hd2
    rw [Nat.add_mul, hd1, Nat.add_sub_cancel, hd2]
    cases N with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

private lemma sum_fin_val_eq_tri (N : ℕ) :
    ∑ i : Fin N, i.1 = N * (N - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) N, Finset.sum_range_id]

/-- Scaling the node vector of a Vandermonde matrix by `t` scales its determinant by
`t ^ (N * (N - 1) / 2)`. -/
theorem det_vandermonde_smul {R : Type*} [CommRing R] {N : ℕ} (t : R) (u : Fin N → R) :
    (Matrix.vandermonde fun i : Fin N ↦ t * u i).det =
      t ^ (N * (N - 1) / 2) * (Matrix.vandermonde u).det := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
  have hterm :
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (t * u j - t * u i)) =
        ∏ i : Fin N, (t ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (u j - u i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]

/-- Affine transformation of Vandermonde nodes: `det (vandermonde (c + t • u))` equals
`t ^ (N * (N - 1) / 2) * det (vandermonde u)`. -/
theorem det_vandermonde_const_add_mul {R : Type*} [CommRing R] {N : ℕ}
    (c t : R) (u : Fin N → R) :
    (Matrix.vandermonde fun i : Fin N ↦ c + t * u i).det =
      t ^ (N * (N - 1) / 2) * (Matrix.vandermonde u).det := by
  have hadd : (fun i : Fin N ↦ c + t * u i) = fun i ↦ t * u i + c := funext fun _ ↦ add_comm _ _
  rw [hadd, Matrix.det_vandermonde_add, det_vandermonde_smul]

/-- Opposite-sign Vandermonde product `∏_{i < j} (u i - u j)` expressed in terms of
`Matrix.det (Matrix.vandermonde u)`. -/
theorem prod_Ioi_sub_eq_neg_one_pow_mul_det_vandermonde {R : Type*} [CommRing R] {N : ℕ}
    (u : Fin N → R) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (u i - u j)) =
      (-1 : R) ^ (N * (N - 1) / 2) * (Matrix.vandermonde u).det := by
  rw [Matrix.det_vandermonde, ← sum_card_Ioi_fin N, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- Affine scaling identity for the opposite-sign Vandermonde product. -/
theorem prod_Ioi_sub_const_add_mul {R : Type*} [CommRing R] {N : ℕ}
    (c t : R) (u : Fin N → R) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((c + t * u i) - (c + t * u j))) =
      (-1 : R) ^ (N * (N - 1) / 2) * t ^ (N * (N - 1) / 2) * (Matrix.vandermonde u).det := by
  rw [prod_Ioi_sub_eq_neg_one_pow_mul_det_vandermonde, det_vandermonde_const_add_mul, mul_assoc]

end VandermondeScaling

/-! ### 2. Taylor Approximation and Hua's Determinantal Limit -/

section HuaLimit

private lemma taylor_isLittleO_contDiffAt_real {f : ℝ → ℝ} {c : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n : ℕ) f c) :
    (fun y : ℝ ↦ f (c + y) -
        ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ * iteratedDeriv k f c * y ^ k)
      =o[𝓝 0] fun y : ℝ ↦ y ^ n := by
  obtain ⟨u, hu_nhds, hu⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have ht := taylor_isLittleO (convex_ball c r) (Metric.mem_ball_self hr_pos) (hu.mono hr_sub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds c hr_pos)] at ht
  have ht' := ht.comp_tendsto (by simpa [Function.comp_def] using
    ((continuousAt_const.add continuousAt_id : ContinuousAt (fun y : ℝ ↦ c + y) 0)).tendsto)
  change (fun y : ℝ ↦ f (c + y) - taylorWithinEval f n (Metric.ball c r) c (c + y))
      =o[𝓝 0] (fun y : ℝ ↦ (c + y - c) ^ n) at ht'
  have heq :
      (fun y : ℝ ↦ f (c + y) - taylorWithinEval f n (Metric.ball c r) c (c + y)) =
        fun y : ℝ ↦ f (c + y) -
          ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ * iteratedDeriv k f c * y ^ k := by
    ext y; congr 1; rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr_pos),
      add_sub_cancel_left, smul_eq_mul]; ring
  rw [heq] at ht'
  simpa [add_sub_cancel_left] using ht'

private lemma taylor_isLittleO_contDiffAt_complex {f : ℂ → ℂ} {c : ℂ} {n : ℕ}
    (hf : ContDiffAt ℂ (n : ℕ) f c) :
    (fun y : ℂ ↦ f (c + y) -
        ∑ k ∈ Finset.range (n + 1), (k ! : ℂ)⁻¹ * iteratedDeriv k f c * y ^ k)
      =o[𝓝 0] fun y : ℂ ↦ y ^ n := by
  rcases n with _ | m
  · have hcomp : Filter.Tendsto (fun y : ℂ ↦ f (c + y)) (𝓝 0) (𝓝 (f c)) :=
      hf.continuousAt.tendsto.comp (by
        simpa [Pi.add_def] using
          (tendsto_const_nhds (x := c)).add (tendsto_id : Filter.Tendsto id (𝓝 (0 : ℂ)) (𝓝 0)))
    have hsub : Filter.Tendsto (fun y : ℂ ↦ f (c + y) - f c) (𝓝 0) (𝓝 0) := by
      simpa using hcomp.sub (tendsto_const_nhds (x := f c))
    simpa [Asymptotics.isLittleO_one_iff] using (Asymptotics.isLittleO_one_iff ℂ).mpr hsub
  · obtain ⟨u, hu_nhds, hu⟩ := hf.contDiffOn (m := ((m + 1 : ℕ) : ℕ∞ω)) le_rfl (by simp)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
    have hana : AnalyticAt ℂ f c :=
      (((hu.mono hr_sub).differentiableOn (by norm_num)).analyticOnNhd Metric.isOpen_ball) c
        (Metric.mem_ball_self hr_pos)
    have hO := hana.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (m + 2)
    have hpartial : ∀ y : ℂ,
        (FormalMultilinearSeries.ofScalars ℂ
            fun k ↦ iteratedDeriv k f c / (k ! : ℂ)).partialSum (m + 2) y =
          ∑ k ∈ Finset.range (m + 2), (k ! : ℂ)⁻¹ * iteratedDeriv k f c * y ^ k := fun y ↦ by
      rw [FormalMultilinearSeries.partialSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      ring
    simp_rw [hpartial] at hO
    have hnorm : (fun y : ℂ ↦ ‖y‖ ^ (m + 2)) =o[𝓝 0] fun y : ℂ ↦ y ^ (m + 1) := by
      have h1_o : (fun y : ℂ ↦ ‖y‖) =o[𝓝 0] fun _ : ℂ ↦ (1 : ℝ) :=
        (Asymptotics.isLittleO_one_iff ℝ).mpr tendsto_norm_zero
      have hpow_O : (fun y : ℂ ↦ ‖y‖ ^ (m + 1)) =O[𝓝 0] fun y : ℂ ↦ ‖y ^ (m + 1)‖ :=
        Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun y ↦ by simp [norm_pow]⟩
      have h' : (fun y : ℂ ↦ ‖y‖ ^ (m + 2)) =o[𝓝 0] fun y : ℂ ↦ ‖y ^ (m + 1)‖ := by
        simpa [pow_succ', one_mul] using h1_o.mul_isBigO hpow_O
      exact Asymptotics.isLittleO_norm_right.mp h'
    exact hO.trans_isLittleO hnorm

private lemma hasDerivAt_conj_ringEquiv {𝕜 𝕜' : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
    (e : 𝕜 ≃+* 𝕜') (he : ∀ x : 𝕜, ‖e x‖ = ‖x‖)
    {g : 𝕜 → 𝕜} {d x : 𝕜} :
    HasDerivAt g d x ↔ HasDerivAt (fun y : 𝕜' ↦ e (g (e.symm y))) (e d) (e x) := by
  have hnorm_symm : ∀ y : 𝕜', ‖e.symm y‖ = ‖y‖ := fun y ↦ by simpa using (he (e.symm y)).symm
  have hcont_e : Continuous e :=
    (Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm, ← map_sub, he]).continuous
  have hcont_symm : Continuous e.symm :=
    (Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm, ← map_sub, hnorm_symm]).continuous
  have ht0_e : Filter.Tendsto e (𝓝 0) (𝓝 0) := by
    simpa using (hcont_e.continuousAt (x := (0 : 𝕜))).tendsto
  have ht0_symm : Filter.Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa using (hcont_symm.continuousAt (x := (0 : 𝕜'))).tendsto
  rw [hasDerivAt_iff_isLittleO_nhds_zero, hasDerivAt_iff_isLittleO_nhds_zero]
  constructor
  · intro h
    have hcomp := h.comp_tendsto ht0_symm
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Asymptotics.isLittleO_iff.1 hcomp hc] with h' hh'
    have hrewrite : e (g (e.symm (e x + h'))) - e (g (e.symm (e x))) - h' • e d =
        e (g (x + e.symm h') - g x - (e.symm h') • d) := by
      simp [map_sub, map_add, map_mul, smul_eq_mul]
    rw [hrewrite, he]
    simpa [Function.comp_def, hnorm_symm] using hh'
  · intro h
    have hcomp := h.comp_tendsto ht0_e
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Asymptotics.isLittleO_iff.1 hcomp hc] with h0 hh0
    have hrewrite : g (x + h0) - g x - h0 • d =
        e.symm (e (g (e.symm (e x + e h0))) - e (g (e.symm (e x))) - (e h0) • e d) := by
      simp [map_sub, map_add, map_mul, smul_eq_mul]
    rw [hrewrite, hnorm_symm]
    simpa [Function.comp_def, he] using hh0

private lemma deriv_conj_ringEquiv {𝕜 𝕜' : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
    (e : 𝕜 ≃+* 𝕜') (he : ∀ x : 𝕜, ‖e x‖ = ‖x‖) (g : 𝕜 → 𝕜) (x : 𝕜) :
    deriv (fun y : 𝕜' ↦ e (g (e.symm y))) (e x) = e (deriv g x) := by
  by_cases hd : DifferentiableAt 𝕜 g x
  · exact ((hasDerivAt_conj_ringEquiv e he).1 hd.hasDerivAt).deriv
  · have hd' : ¬ DifferentiableAt 𝕜' (fun y : 𝕜' ↦ e (g (e.symm y))) (e x) := fun h ↦ by
      let d' := deriv (fun y : 𝕜' ↦ e (g (e.symm y))) (e x)
      have h' : HasDerivAt (fun y : 𝕜' ↦ e (g (e.symm y))) (e (e.symm d')) (e x) := by
        rw [e.apply_symm_apply]
        exact h.hasDerivAt
      exact hd ((hasDerivAt_conj_ringEquiv e he).2 h').differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', map_zero]

private lemma iterate_deriv_conj_ringEquiv {𝕜 𝕜' : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
    (e : 𝕜 ≃+* 𝕜') (he : ∀ x : 𝕜, ‖e x‖ = ‖x‖) (g : 𝕜 → 𝕜) (k : ℕ) (x : 𝕜) :
    deriv^[k] (fun y : 𝕜' ↦ e (g (e.symm y))) (e x) = e (deriv^[k] g x) := by
  induction k generalizing g x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show deriv (fun y : 𝕜' ↦ e (g (e.symm y))) = fun y : 𝕜' ↦ e (deriv g (e.symm y)) by
        ext y; simpa using deriv_conj_ringEquiv e he g (e.symm y)]
    exact ih (deriv g) x

private lemma taylor_isLittleO_contDiffAt_of_equiv {𝕜 𝕜' : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
    (e : 𝕜 ≃+* 𝕜') (he : ∀ x : 𝕜, ‖e x‖ = ‖x‖)
    (htaylor : ∀ {g : 𝕜' → 𝕜'} {c' : 𝕜'} {n : ℕ}, ContDiffAt 𝕜' (n : ℕ) g c' →
      (fun y : 𝕜' ↦ g (c' + y) -
          ∑ k ∈ Finset.range (n + 1), (k ! : 𝕜')⁻¹ * iteratedDeriv k g c' * y ^ k)
        =o[𝓝 0] fun y : 𝕜' ↦ y ^ n)
    {f : 𝕜 → 𝕜} {c : 𝕜} {n : ℕ} (hf : ContDiffAt 𝕜 (n : ℕ) f c) :
    (fun y : 𝕜 ↦ f (c + y) -
        ∑ k ∈ Finset.range (n + 1), (k ! : 𝕜)⁻¹ * iteratedDeriv k f c * y ^ k)
      =o[𝓝 0] fun y : 𝕜 ↦ y ^ n := by
  have hnorm_symm : ∀ y : 𝕜', ‖e.symm y‖ = ‖y‖ := fun y ↦ by simpa using (he (e.symm y)).symm
  have hcont_e : Continuous e :=
    (Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm, ← map_sub, he]).continuous
  have hcont_symm : Continuous e.symm :=
    (Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm, ← map_sub, hnorm_symm]).continuous
  obtain ⟨u, hu_nhds, hu⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hcd := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    Metric.isOpen_ball.uniqueDiffOn).mp (hu.mono hr_sub)
  let f' : 𝕜' → 𝕜' := fun y ↦ e (f (e.symm y))
  have hball_iff : ∀ y : 𝕜', y ∈ Metric.ball (e c) r ↔ e.symm y ∈ Metric.ball c r := fun y ↦ by
    simp only [Metric.mem_ball, dist_eq_norm]
    rw [show e.symm y - c = e.symm (y - e c) by simp, hnorm_symm]
  have hf'_cont : ContDiffOn 𝕜' n f' (Metric.ball (e c) r) := by
    refine (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
      Metric.isOpen_ball.uniqueDiffOn).mpr ⟨?_, ?_⟩
    · intro k hk
      have hc1 : ContinuousOn (deriv^[k] f) (Metric.ball c r) :=
        (hcd.1 k hk).congr fun x hx ↦ by
          rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx, iteratedDeriv_eq_iterate]
      refine (hcont_e.comp_continuousOn (hc1.comp hcont_symm.continuousOn
        fun y hy ↦ (hball_iff y).mp hy)).congr fun y hy ↦ ?_
      rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hy, iteratedDeriv_eq_iterate]
      have hconj := iterate_deriv_conj_ringEquiv e he f k (e.symm y)
      simpa [f'] using hconj
    · intro k hk
      have hd1 : DifferentiableOn 𝕜 (deriv^[k] f) (Metric.ball c r) :=
        (hcd.2 k hk).congr fun x hx ↦ by
          rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx, iteratedDeriv_eq_iterate]
      intro y hy
      have hda : DifferentiableAt 𝕜 (deriv^[k] f) (e.symm y) :=
        (hd1 (e.symm y) ((hball_iff y).mp hy)).differentiableAt
          (Metric.isOpen_ball.mem_nhds ((hball_iff y).mp hy))
      have hda' : DifferentiableAt 𝕜' (fun z : 𝕜' ↦ e (deriv^[k] f (e.symm z))) y := by
        have := ((hasDerivAt_conj_ringEquiv e he).1 hda.hasDerivAt).differentiableAt
        simpa using this
      refine hda'.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hy)] with z hz
        rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hz, iteratedDeriv_eq_iterate]
        have hconj := iterate_deriv_conj_ringEquiv e he f k (e.symm z)
        simpa [f'] using hconj
      · rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hy, iteratedDeriv_eq_iterate]
        have hconj := iterate_deriv_conj_ringEquiv e he f k (e.symm y)
        simpa [f'] using hconj
  have ht := (htaylor (hf'_cont.contDiffAt (Metric.ball_mem_nhds (e c) hr_pos))).comp_tendsto
    (by simpa using (hcont_e.continuousAt (x := (0 : 𝕜))).tendsto)
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  filter_upwards [Asymptotics.isLittleO_iff.1 ht hε] with y hy
  have hsum :
      e (f (c + y) - ∑ k ∈ Finset.range (n + 1), (k ! : 𝕜)⁻¹ * iteratedDeriv k f c * y ^ k) =
        f' (e c + e y) -
          ∑ k ∈ Finset.range (n + 1), (k ! : 𝕜')⁻¹ * iteratedDeriv k f' (e c) * (e y) ^ k := by
    rw [map_sub, map_sum]; congr 1
    · simp [f', map_add]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, map_inv₀, map_natCast, map_pow, iteratedDeriv_eq_iterate,
        iteratedDeriv_eq_iterate, ← iterate_deriv_conj_ringEquiv e he f k c]
  rw [← he, hsum]
  simpa [Function.comp_def, ← map_pow, he] using hy

private lemma taylor_isLittleO_contDiffAt {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜} {c : 𝕜} {n : ℕ}
    (hf : ContDiffAt 𝕜 (n : ℕ) f c) :
    (fun y : 𝕜 ↦ f (c + y) -
        ∑ k ∈ Finset.range (n + 1), (k ! : 𝕜)⁻¹ * iteratedDeriv k f c * y ^ k)
      =o[𝓝 0] fun y : 𝕜 ↦ y ^ n := by
  rcases n with _ | m
  · have hcont : ContinuousAt f c := hf.continuousAt
    have hcomp : Filter.Tendsto (fun y : 𝕜 ↦ f (c + y)) (𝓝 0) (𝓝 (f c)) :=
      hcont.tendsto.comp (by
        simpa [Pi.add_def] using
          (tendsto_const_nhds (x := c)).add (tendsto_id : Filter.Tendsto id (𝓝 (0 : 𝕜)) (𝓝 0)))
    have hsub : Filter.Tendsto (fun y : 𝕜 ↦ f (c + y) - f c) (𝓝 0) (𝓝 0) := by
      simpa using hcomp.sub (tendsto_const_nhds (x := f c))
    simpa [Asymptotics.isLittleO_one_iff] using (Asymptotics.isLittleO_one_iff 𝕜).mpr hsub
  · rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
    · exact taylor_isLittleO_contDiffAt_of_equiv (RCLike.realRingEquiv hI)
        (fun x ↦ (RCLike.realLinearIsometryEquiv hI).norm_map x)
        (fun h ↦ taylor_isLittleO_contDiffAt_real h) hf
    · exact taylor_isLittleO_contDiffAt_of_equiv (RCLike.complexRingEquiv hI)
        (fun x ↦ (RCLike.complexLinearIsometryEquiv hI).norm_map x)
        (fun h ↦ taylor_isLittleO_contDiffAt_complex h) hf

private lemma tendsto_matrix_det {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} {l : Filter α}
    {M : α → Matrix ι ι 𝕜} {L : Matrix ι ι 𝕜}
    (hM : ∀ i j : ι, Filter.Tendsto (fun t ↦ M t i j) l (𝓝 (L i j))) :
    Filter.Tendsto (fun t ↦ (M t).det) l (𝓝 L.det) := by
  simp_rw [Matrix.det_apply]
  refine tendsto_finsetSum _ fun σ _ ↦ Tendsto.const_smul ?_ _
  exact tendsto_finsetProd _ fun i _ ↦ hM (σ i) i

/-- **Hua's determinantal limit (polynomial-denominator form)**:
for `𝕜` satisfying `RCLike 𝕜` (`ℝ` or `ℂ`), arbitrary nodes `u : Fin N → 𝕜`, center `c : 𝕜`, and
functions `f : Fin N → 𝕜 → 𝕜` that are `C^{N-1}` at `c`,
`det (f j (c + t * u i)) / t ^ (N * (N - 1) / 2)` converges as `t → 0` (`t ≠ 0`) to
`(PaperLib.Nat.superfactorial N : 𝕜)⁻¹ * det (vandermonde u) * det (iteratedDeriv i.1 (f j) c)`. -/
theorem det_comp_add_smul_div_pow_tendsto {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (u : Fin N → 𝕜) (c : 𝕜) (f : Fin N → 𝕜 → 𝕜)
    (hf : ∀ j : Fin N, ContDiffAt 𝕜 (N - 1 : ℕ) (f j) c) :
    Filter.Tendsto
      (fun t : 𝕜 ↦
        (Matrix.of fun i j : Fin N ↦ f j (c + t * u i)).det / t ^ (N * (N - 1) / 2))
      (𝓝[≠] 0)
      (𝓝 ((PaperLib.Nat.superfactorial N : 𝕜)⁻¹ * (Matrix.vandermonde u).det *
        (Matrix.of fun i j : Fin N ↦ iteratedDeriv i.1 (f j) c).det)) := by
  rcases N with _ | m
  · simp [Matrix.det_isEmpty]
  · by_cases hu : Function.Injective u
    · let V : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := Matrix.vandermonde u
      let A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
        Matrix.of fun k j : Fin (m + 1) ↦ (k.1 ! : 𝕜)⁻¹ * iteratedDeriv k.1 (f j) c
      let M : 𝕜 → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
        fun t ↦ Matrix.of fun i j : Fin (m + 1) ↦ f j (c + t * u i)
      let R : 𝕜 → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := fun t ↦
        Matrix.of fun i j : Fin (m + 1) ↦ f j (c + t * u i) -
          ∑ k ∈ Finset.range (m + 1), (k ! : 𝕜)⁻¹ * iteratedDeriv k (f j) c * (t * u i) ^ k
      let Dinv : 𝕜 → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
        fun t ↦ Matrix.diagonal fun k : Fin (m + 1) ↦ (t ^ k.1)⁻¹
      let D : 𝕜 → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
        fun t ↦ Matrix.diagonal fun k : Fin (m + 1) ↦ t ^ k.1
      let B : 𝕜 → Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
        fun t ↦ Dinv t * (V⁻¹ * M t)
      have hv_ne : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hu
      have hv_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr hv_ne
      have hV_inv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hv_unit
      have hV_det_inv : V⁻¹.det = (V.det)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, hV_inv, Matrix.det_one])
      have hM_eq : ∀ t : 𝕜, M t = V * D t * A + R t := fun t ↦ by
        ext i j
        simp only [M, V, D, A, R, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.of_apply, Matrix.vandermonde_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [← Fin.sum_univ_eq_sum_range]
        have hsum :
            (∑ x : Fin (m + 1),
                u i ^ x.1 * t ^ x.1 * ((x.1 ! : 𝕜)⁻¹ * iteratedDeriv x.1 (f j) c)) =
              ∑ x : Fin (m + 1), (x.1 ! : 𝕜)⁻¹ * iteratedDeriv x.1 (f j) c * (t * u i) ^ x.1 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [mul_pow]; ring
        rw [hsum]; ring
      have hB_entry : ∀ t : 𝕜, t ≠ 0 → ∀ k j : Fin (m + 1),
          B t k j = A k j + ∑ i : Fin (m + 1), V⁻¹ k i * (R t i j / t ^ k.1) := by
        intro t ht k j
        have hD_inv : Dinv t * D t = 1 := by
          ext a b
          simp only [Dinv, D, Matrix.diagonal_apply, Matrix.mul_diagonal, Matrix.one_apply]
          split_ifs with hab
          · subst hab; exact inv_mul_cancel₀ (pow_ne_zero _ ht)
          · simp
        have hB_eq : B t = A + Dinv t * (V⁻¹ * R t) := by
          calc
            B t = Dinv t * (V⁻¹ * (V * D t * A + R t)) := by rw [← hM_eq t]
            _ = Dinv t * (V⁻¹ * V * D t * A + V⁻¹ * R t) := by
                  simp only [Matrix.mul_add, Matrix.mul_assoc]
            _ = (Dinv t * D t) * A + Dinv t * (V⁻¹ * R t) := by
                  rw [hV_inv, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc]
            _ = A + Dinv t * (V⁻¹ * R t) := by rw [hD_inv, Matrix.one_mul]
        rw [hB_eq, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_eq_inv_mul]; ring
      have hR_tendsto : ∀ (i k j : Fin (m + 1)),
          Filter.Tendsto (fun t : 𝕜 ↦ R t i j / t ^ k.1) (𝓝[≠] 0) (𝓝 0) := by
        intro i k j
        have hf_t := taylor_isLittleO_contDiffAt (by simpa using hf j)
        have hcomp : Filter.Tendsto (fun t : 𝕜 ↦ t * u i) (𝓝 0) (𝓝 0) := by
          simpa [Pi.mul_def] using
            (tendsto_id : Filter.Tendsto id (𝓝 (0 : 𝕜)) (𝓝 0)).mul (tendsto_const_nhds (x := u i))
        have hcomp_o := hf_t.comp_tendsto hcomp
        have hO : (fun t : 𝕜 ↦ (t * u i) ^ m) =O[𝓝 0] fun t : 𝕜 ↦ t ^ m := by
          refine Asymptotics.isBigO_iff.mpr ⟨‖u i‖ ^ m, Filter.Eventually.of_forall fun t ↦ ?_⟩
          rw [mul_pow, norm_mul, norm_pow, norm_pow, mul_comm (‖t‖ ^ m)]
        have hRo : (fun t : 𝕜 ↦ R t i j) =o[𝓝 0] fun t : 𝕜 ↦ t ^ m := by
          simpa [R, Function.comp_def] using hcomp_o.trans_isBigO hO
        have hdiv0 : Filter.Tendsto (fun t : 𝕜 ↦ R t i j / t ^ m) (𝓝[≠] 0) (𝓝 0) :=
          hRo.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
        have hpow : Filter.Tendsto (fun t : 𝕜 ↦ t ^ (m - k.1))
            (𝓝[≠] 0) (𝓝 ((0 : 𝕜) ^ (m - k.1))) :=
          ((continuous_pow (m - k.1)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hmul : Filter.Tendsto (fun t : 𝕜 ↦ (R t i j / t ^ m) * t ^ (m - k.1))
            (𝓝[≠] 0) (𝓝 0) := by
          simpa using hdiv0.mul hpow
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        have hk : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
        have hm : k.1 + (m - k.1) = m := Nat.add_sub_cancel' hk
        rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ ht) (pow_ne_zero _ ht)]
        calc
          R t i j * t ^ (m - k.1) * t ^ k.1 = R t i j * (t ^ k.1 * t ^ (m - k.1)) := by ring
          _ = R t i j * t ^ m := by rw [← pow_add, hm]
      have hB_entry_t : ∀ k j : Fin (m + 1),
          Filter.Tendsto (fun t : 𝕜 ↦ B t k j) (𝓝[≠] 0) (𝓝 (A k j)) := by
        intro k j
        have hsum_t : Filter.Tendsto
            (fun t : 𝕜 ↦ A k j + ∑ i : Fin (m + 1), V⁻¹ k i * (R t i j / t ^ k.1))
            (𝓝[≠] 0) (𝓝 (A k j)) := by
          have h0 : Filter.Tendsto
              (fun t : 𝕜 ↦ ∑ i : Fin (m + 1), V⁻¹ k i * (R t i j / t ^ k.1))
              (𝓝[≠] 0) (𝓝 0) := by
            have hs : Filter.Tendsto
                (fun t : 𝕜 ↦ ∑ i : Fin (m + 1), V⁻¹ k i * (R t i j / t ^ k.1))
                (𝓝[≠] 0) (𝓝 (∑ _ : Fin (m + 1), (0 : 𝕜))) :=
              tendsto_finsetSum Finset.univ fun i _ ↦ by
                simpa using (tendsto_const_nhds (x := V⁻¹ k i)).mul (hR_tendsto i k j)
            simpa using hs
          simpa using tendsto_const_nhds.add h0
        refine hsum_t.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        exact (hB_entry t ht k j).symm
      have hB_det : Filter.Tendsto (fun t : 𝕜 ↦ (B t).det) (𝓝[≠] 0) (𝓝 A.det) :=
        tendsto_matrix_det hB_entry_t
      have hA_det :
          A.det = (PaperLib.Nat.superfactorial (m + 1) : 𝕜)⁻¹ *
            (Matrix.of fun i j : Fin (m + 1) ↦ iteratedDeriv i.1 (f j) c).det := by
        have hfac :
            A = Matrix.diagonal (fun k : Fin (m + 1) ↦ (k.1 ! : 𝕜)⁻¹) *
              Matrix.of fun i j : Fin (m + 1) ↦ iteratedDeriv i.1 (f j) c := by
          ext i j; simp [A]
        rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib]
        congr 2
        rw [PaperLib.Nat.superfactorial_def, Nat.cast_prod,
          ← Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (k ! : 𝕜)) (m + 1)]
      have hV_mul : Filter.Tendsto (fun t : 𝕜 ↦ V.det * (B t).det) (𝓝[≠] 0)
          (𝓝 (V.det * A.det)) := tendsto_const_nhds.mul hB_det
      rw [hA_det] at hV_mul
      have hrhs_eq :
          V.det * ((PaperLib.Nat.superfactorial (m + 1) : 𝕜)⁻¹ *
              (Matrix.of fun i j : Fin (m + 1) ↦ iteratedDeriv i.1 (f j) c).det) =
            (PaperLib.Nat.superfactorial (m + 1) : 𝕜)⁻¹ * (Matrix.vandermonde u).det *
              (Matrix.of fun i j : Fin (m + 1) ↦ iteratedDeriv i.1 (f j) c).det := by
        dsimp only [V]; ring
      rw [hrhs_eq] at hV_mul
      refine hV_mul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : t ≠ 0)
      have hD_det : (Dinv t).det = (t ^ ((m + 1) * ((m + 1) - 1) / 2))⁻¹ := by
        rw [Matrix.det_diagonal, Finset.prod_inv_distrib]
        congr 1
        have hpow : (∏ i : Fin (m + 1), t ^ i.1) = t ^ ∑ i : Fin (m + 1), i.1 :=
          Finset.prod_pow_eq_pow_sum Finset.univ (fun i : Fin (m + 1) ↦ i.1) t
        rw [hpow, sum_fin_val_eq_tri]
      have hB_det_eq :
          (B t).det = (t ^ ((m + 1) * ((m + 1) - 1) / 2))⁻¹ * (V.det)⁻¹ * (M t).det := by
        dsimp only [B]
        rw [Matrix.det_mul, Matrix.det_mul, hD_det, hV_det_inv, mul_assoc]
      rw [hB_det_eq]
      calc
        V.det * ((t ^ ((m + 1) * ((m + 1) - 1) / 2))⁻¹ * (V.det)⁻¹ * (M t).det)
            = (V.det * (V.det)⁻¹) * ((M t).det * (t ^ ((m + 1) * ((m + 1) - 1) / 2))⁻¹) := by
              ring
        _ = (M t).det / t ^ ((m + 1) * ((m + 1) - 1) / 2) := by
              rw [mul_inv_cancel₀ hv_ne, one_mul, div_eq_mul_inv]
    · obtain ⟨i₁, i₂, hu_eq, hne⟩ := Function.not_injective_iff.mp hu
      have hM0 : ∀ t : 𝕜, (Matrix.of fun i j : Fin (m + 1) ↦ f j (c + t * u i)).det = 0 :=
        fun t ↦ Matrix.det_zero_of_row_eq hne (funext fun j ↦ by simp [hu_eq])
      have hV0 : (Matrix.vandermonde u).det = 0 :=
        Matrix.det_vandermonde_eq_zero_iff.mpr ⟨i₁, i₂, hu_eq, hne⟩
      simp [hM0, hV0]

/-- **Hua's determinantal limit** (`det (vandermonde (c + t • u))` denominator):
for pairwise distinct nodes `u : Fin N → 𝕜` over `𝕜` (`ℝ` or `ℂ`),
`det (f j (c + t * u i)) / det (vandermonde (c + t • u))` tends along `𝓝[≠] 0` to
`(PaperLib.Nat.superfactorial N : 𝕜)⁻¹ * det (iteratedDeriv i.1 (f j) c)`. -/
theorem det_comp_add_smul_div_vandermonde_tendsto {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {u : Fin N → 𝕜} (hu : Function.Injective u) (c : 𝕜) (f : Fin N → 𝕜 → 𝕜)
    (hf : ∀ j : Fin N, ContDiffAt 𝕜 (N - 1 : ℕ) (f j) c) :
    Filter.Tendsto
      (fun t : 𝕜 ↦
        (Matrix.of fun i j : Fin N ↦ f j (c + t * u i)).det /
          (Matrix.vandermonde fun i : Fin N ↦ c + t * u i).det)
      (𝓝[≠] 0)
      (𝓝 ((PaperLib.Nat.superfactorial N : 𝕜)⁻¹ *
        (Matrix.of fun i j : Fin N ↦ iteratedDeriv i.1 (f j) c).det)) := by
  have hv_ne : (Matrix.vandermonde u).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hu
  have hpow := (det_comp_add_smul_div_pow_tendsto u c f hf).div_const (Matrix.vandermonde u).det
  have hrhs :
      (PaperLib.Nat.superfactorial N : 𝕜)⁻¹ * (Matrix.vandermonde u).det *
          (Matrix.of fun i j : Fin N ↦ iteratedDeriv i.1 (f j) c).det /
          (Matrix.vandermonde u).det =
        (PaperLib.Nat.superfactorial N : 𝕜)⁻¹ *
          (Matrix.of fun i j : Fin N ↦ iteratedDeriv i.1 (f j) c).det := by
    rw [mul_assoc, mul_comm (Matrix.vandermonde u).det, ← mul_assoc, mul_div_cancel_right₀ _ hv_ne]
  rw [hrhs] at hpow
  refine hpow.congr fun t ↦ ?_
  rw [det_vandermonde_const_add_mul, div_div]

/-- Unshifted-denominator form of Hua's determinantal limit, dividing by
`(Matrix.vandermonde fun i ↦ t * u i).det`. -/
theorem det_comp_add_smul_div_vandermonde_mul_tendsto {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {u : Fin N → 𝕜} (hu : Function.Injective u) (c : 𝕜) (f : Fin N → 𝕜 → 𝕜)
    (hf : ∀ j : Fin N, ContDiffAt 𝕜 (N - 1 : ℕ) (f j) c) :
    Filter.Tendsto
      (fun t : 𝕜 ↦
        (Matrix.of fun i j : Fin N ↦ f j (c + t * u i)).det /
          (Matrix.vandermonde fun i : Fin N ↦ t * u i).det)
      (𝓝[≠] 0)
      (𝓝 ((PaperLib.Nat.superfactorial N : 𝕜)⁻¹ *
        (Matrix.of fun i j : Fin N ↦ iteratedDeriv i.1 (f j) c).det)) := by
  refine (det_comp_add_smul_div_vandermonde_tendsto hu c f hf).congr fun t ↦ ?_
  rw [det_vandermonde_const_add_mul, det_vandermonde_smul]

/-- Cleared-superfactorial form of Hua's determinantal limit with `PaperLib.Nat.superfactorial N` on
the
left-hand side. -/
theorem superfactorial_mul_det_comp_add_smul_div_vandermonde_tendsto {𝕜 : Type*} [RCLike 𝕜]
    {N : ℕ} {u : Fin N → 𝕜} (hu : Function.Injective u) (c : 𝕜) (f : Fin N → 𝕜 → 𝕜)
    (hf : ∀ j : Fin N, ContDiffAt 𝕜 (N - 1 : ℕ) (f j) c) :
    Filter.Tendsto
      (fun t : 𝕜 ↦
        (PaperLib.Nat.superfactorial N : 𝕜) *
          ((Matrix.of fun i j : Fin N ↦ f j (c + t * u i)).det /
            (Matrix.vandermonde fun i : Fin N ↦ c + t * u i).det))
      (𝓝[≠] 0)
      (𝓝 (Matrix.of fun i j : Fin N ↦ iteratedDeriv i.1 (f j) c).det) := by
  have hsf : (PaperLib.Nat.superfactorial N : 𝕜) ≠ 0 := by
    exact_mod_cast PaperLib.Nat.superfactorial_ne_zero N
  have h := (tendsto_const_nhds (x := (PaperLib.Nat.superfactorial N : 𝕜))).mul
    (det_comp_add_smul_div_vandermonde_tendsto hu c f hf)
  simpa [← mul_assoc, mul_inv_cancel₀ hsf] using h

/-- `Nat.superFactorial` bridge for Hua's determinantal limit. -/
theorem superFactorial_pred_mul_det_comp_add_smul_div_vandermonde_tendsto {𝕜 : Type*} [RCLike 𝕜]
    {N : ℕ} {u : Fin N → 𝕜} (hu : Function.Injective u) (c : 𝕜) (f : Fin N → 𝕜 → 𝕜)
    (hf : ∀ j : Fin N, ContDiffAt 𝕜 (N - 1 : ℕ) (f j) c) :
    Filter.Tendsto
      (fun t : 𝕜 ↦
        ((N - 1).superFactorial : 𝕜) *
          ((Matrix.of fun i j : Fin N ↦ f j (c + t * u i)).det /
            (Matrix.vandermonde fun i : Fin N ↦ c + t * u i).det))
      (𝓝[≠] 0)
      (𝓝 (Matrix.of fun i j : Fin N ↦ iteratedDeriv i.1 (f j) c).det) := by
  simpa [← PaperLib.Nat.superfactorial_eq_superFactorial] using
    superfactorial_mul_det_comp_add_smul_div_vandermonde_tendsto hu c f hf

/-- Opposite-sign Vandermonde product form of Hua's determinantal limit, dividing by
`∏ i, ∏ j ∈ Finset.Ioi i, ((c + t * u i) - (c + t * u j))` and carrying the exact sign
`(-1) ^ (N * (N - 1) / 2)`. -/
theorem det_comp_add_smul_div_prod_sub_tendsto {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {u : Fin N → 𝕜} (hu : Function.Injective u) (c : 𝕜) (f : Fin N → 𝕜 → 𝕜)
    (hf : ∀ j : Fin N, ContDiffAt 𝕜 (N - 1 : ℕ) (f j) c) :
    Filter.Tendsto
      (fun t : 𝕜 ↦
        (Matrix.of fun i j : Fin N ↦ f j (c + t * u i)).det /
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((c + t * u i) - (c + t * u j)))
      (𝓝[≠] 0)
      (𝓝 ((-1 : 𝕜) ^ (N * (N - 1) / 2) * (PaperLib.Nat.superfactorial N : 𝕜)⁻¹ *
        (Matrix.of fun i j : Fin N ↦ iteratedDeriv i.1 (f j) c).det)) := by
  have h := (tendsto_const_nhds (x := (-1 : 𝕜) ^ (N * (N - 1) / 2))).mul
    (det_comp_add_smul_div_vandermonde_tendsto hu c f hf)
  have hrhs :
      (-1 : 𝕜) ^ (N * (N - 1) / 2) *
          ((PaperLib.Nat.superfactorial N : 𝕜)⁻¹ *
            (Matrix.of fun i j : Fin N ↦ iteratedDeriv i.1 (f j) c).det) =
        (-1 : 𝕜) ^ (N * (N - 1) / 2) * (PaperLib.Nat.superfactorial N : 𝕜)⁻¹ *
          (Matrix.of fun i j : Fin N ↦ iteratedDeriv i.1 (f j) c).det := by ring
  rw [hrhs] at h
  refine h.congr fun t ↦ ?_
  rw [prod_Ioi_sub_eq_neg_one_pow_mul_det_vandermonde]
  have hsq : (-1 : 𝕜) ^ (N * (N - 1) / 2) * (-1 : 𝕜) ^ (N * (N - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hinv : ((-1 : 𝕜) ^ (N * (N - 1) / 2))⁻¹ = (-1 : 𝕜) ^ (N * (N - 1) / 2) :=
    inv_eq_of_mul_eq_one_right hsq
  calc
    (-1 : 𝕜) ^ (N * (N - 1) / 2) *
        ((Matrix.of fun i j : Fin N ↦ f j (c + t * u i)).det /
          (Matrix.vandermonde fun i : Fin N ↦ c + t * u i).det)
        = (Matrix.of fun i j : Fin N ↦ f j (c + t * u i)).det *
            (((-1 : 𝕜) ^ (N * (N - 1) / 2))⁻¹ *
              ((Matrix.vandermonde fun i : Fin N ↦ c + t * u i).det)⁻¹) := by
          rw [hinv, div_eq_mul_inv]; ring
    _ = (Matrix.of fun i j : Fin N ↦ f j (c + t * u i)).det /
          ((-1 : 𝕜) ^ (N * (N - 1) / 2) *
            (Matrix.vandermonde fun i : Fin N ↦ c + t * u i).det) := by
          rw [div_eq_mul_inv, mul_inv]

end HuaLimit

/-! ### 3. Algebraic and Analytic Vandermonde Harmonicity -/

section VandermondeHarmonicity

open Polynomial

/-- Cofactor-like residual Vandermonde product obtained by deleting node `i` and pulling out the
orientation signs from `i < q` pairs. -/
def vandermondeMinorProd {R : Type*} [CommRing R] {N : ℕ} (i : Fin N) (x : Fin N → R) : R :=
  (-1 : R) ^ (Finset.Ioi i).card *
    ∏ p ∈ Finset.univ.erase i, ∏ q ∈ (Finset.univ.erase i).filter (p < ·), (x q - x p)

/-- Definitional expansion of `Matrix.vandermondeMinorProd`. -/
theorem vandermondeMinorProd_def {R : Type*} [CommRing R] {N : ℕ} (i : Fin N) (x : Fin N → R) :
    vandermondeMinorProd i x = (-1 : R) ^ (Finset.Ioi i).card *
      ∏ p ∈ Finset.univ.erase i, ∏ q ∈ (Finset.univ.erase i).filter (p < ·), (x q - x p) := rfl

/-- Ring-homomorphism functoriality of `Matrix.vandermondeMinorProd`. -/
theorem vandermondeMinorProd_map {R S : Type*} [CommRing R] [CommRing S] (fHom : R →+* S)
    {N : ℕ} (i : Fin N) (x : Fin N → R) :
    fHom (vandermondeMinorProd i x) = vandermondeMinorProd i (fHom ∘ x) := by
  simp only [vandermondeMinorProd_def, map_mul, map_pow, map_neg, map_one, map_prod, map_sub,
    Function.comp_apply]

/-- The univariate polynomial in `R[X]` obtained by replacing node `x i` with `X` in
`(Matrix.vandermonde x).det`. -/
def vandermondeUpdatePoly {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i : Fin N) :
    Polynomial R :=
  (Matrix.vandermonde (Function.update (Polynomial.C ∘ x) i Polynomial.X)).det

/-- Definitional expansion of `Matrix.vandermondeUpdatePoly`. -/
theorem vandermondeUpdatePoly_def {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) (i : Fin N) :
    vandermondeUpdatePoly x i =
      (Matrix.vandermonde (Function.update (Polynomial.C ∘ x) i Polynomial.X)).det := rfl

/-- Evaluating `Matrix.vandermondeUpdatePoly x i` at `t` recovers
`(Matrix.vandermonde (Function.update x i t)).det`. -/
@[simp, grind =] theorem vandermondeUpdatePoly_eval {R : Type*} [CommRing R] {N : ℕ}
    (x : Fin N → R) (i : Fin N) (t : R) :
    (vandermondeUpdatePoly x i).eval t =
      (Matrix.vandermonde (Function.update x i t)).det := by
  rw [vandermondeUpdatePoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_pow]
  congr 1
  rcases eq_or_ne r i with rfl | hr
  · simp
  · simp [Function.update_of_ne hr]

/-- Ring-homomorphism functoriality of `Matrix.vandermondeUpdatePoly`. -/
theorem vandermondeUpdatePoly_map {R S : Type*} [CommRing R] [CommRing S] (fHom : R →+* S)
    {N : ℕ} (x : Fin N → R) (i : Fin N) :
    (vandermondeUpdatePoly x i).map fHom = vandermondeUpdatePoly (fHom ∘ x) i := by
  rw [vandermondeUpdatePoly_def, vandermondeUpdatePoly_def, ← Polynomial.coe_mapRingHom,
    RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde_apply,
    Polynomial.coe_mapRingHom]
  congr 1
  rcases eq_or_ne r i with rfl | hr
  · simp
  · simp [Function.update_of_ne hr]

/-- Universal factorization of `Matrix.vandermondeUpdatePoly x i` over any commutative ring `R`. -/
theorem vandermondeUpdatePoly_eq_C_mul_prod {R : Type*} [CommRing R] {N : ℕ}
    (x : Fin N → R) (i : Fin N) :
    vandermondeUpdatePoly x i =
      Polynomial.C (vandermondeMinorProd i x) *
        ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x k)) := by
  rw [vandermondeUpdatePoly_def, Matrix.det_vandermonde]
  let v : Fin N → Polynomial R := Function.update (Polynomial.C ∘ x) i Polynomial.X
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h1 :
      (∏ q ∈ Finset.Ioi i, (v q - v i)) =
        (-1 : Polynomial R) ^ (Finset.Ioi i).card *
          ∏ q ∈ Finset.Ioi i, (Polynomial.X - Polynomial.C (x q)) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    simp only [v, Function.update_of_ne (Finset.mem_Ioi.mp hq).ne', Function.update_self,
      Function.comp_apply]
    ring
  have h2 :
      ∀ p ∈ Finset.univ.erase i,
        (∏ q ∈ Finset.Ioi p, (v q - v p)) =
          (if p < i then Polynomial.X - Polynomial.C (x p) else 1) *
            ∏ q ∈ (Finset.univ.erase i).filter (p < ·), Polynomial.C (x q - x p) := by
    intro p hp
    have hpi_ne : p ≠ i := Finset.ne_of_mem_erase hp
    by_cases hpi : p < i
    · rw [ite_eq_left hpi, ← Finset.mul_prod_erase (Finset.Ioi p) (fun q ↦ v q - v p)
        (Finset.mem_Ioi.mpr hpi), show v i - v p = Polynomial.X - Polynomial.C (x p) by
          simp [v, Function.update_of_ne hpi_ne]]
      congr 1
      rw [show (Finset.Ioi p).erase i = (Finset.univ.erase i).filter (p < ·) by
        ext q; simp [and_comm]]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      simp [v, Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1),
        Function.update_of_ne hpi_ne]
    · rw [ite_eq_right hpi, one_mul,
        show Finset.Ioi p = (Finset.univ.erase i).filter (p < ·) by
          ext q; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            and_true]
          exact ⟨fun h ↦ ⟨fun hqi ↦ hpi (hqi ▸ h), h⟩, fun h ↦ h.2⟩]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      simp [v, Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1),
        Function.update_of_ne hpi_ne]
  rw [h1, Finset.prod_congr rfl h2, Finset.prod_mul_distrib]
  have hlt :
      (∏ p ∈ Finset.univ.erase i, if p < i then Polynomial.X - Polynomial.C (x p) else 1) =
        ∏ p ∈ Finset.Iio i, (Polynomial.X - Polynomial.C (x p)) := by
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  have hmerge :
      (∏ q ∈ Finset.Ioi i, (Polynomial.X - Polynomial.C (x q))) *
          (∏ p ∈ Finset.Iio i, (Polynomial.X - Polynomial.C (x p))) =
        ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x k)) := by
    rw [← Finset.prod_union (Finset.disjoint_iff_ne.mpr fun a ha b hb ↦
      ((Finset.mem_Iio.mp hb).trans (Finset.mem_Ioi.mp ha)).ne')]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase, Finset.mem_univ,
      and_true]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  rw [hlt, vandermondeMinorProd_def, map_mul, map_pow, map_neg, map_one, map_prod]
  have hrest :
      (∏ p ∈ Finset.univ.erase i, Polynomial.C
          (∏ q ∈ (Finset.univ.erase i).filter (p < ·), (x q - x p))) =
        ∏ p ∈ Finset.univ.erase i, ∏ q ∈ (Finset.univ.erase i).filter (p < ·),
          Polynomial.C (x q - x p) :=
    Finset.prod_congr rfl fun _ _ ↦ map_prod _ _ _
  rw [hrest, ← hmerge]; ring

/-- Universal single-node determinant factorization
`det (vandermonde (update x i t)) = vandermondeMinorProd i x * ∏ k ≠ i, (t - x k)`. -/
theorem det_vandermonde_update_eq_minorProd_mul {R : Type*} [CommRing R] {N : ℕ}
    (x : Fin N → R) (i : Fin N) (t : R) :
    (Matrix.vandermonde (Function.update x i t)).det =
      vandermondeMinorProd i x * ∏ k ∈ Finset.univ.erase i, (t - x k) := by
  rw [← vandermondeUpdatePoly_eval, vandermondeUpdatePoly_eq_C_mul_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod]
  simp

/-- Closed-form second derivative evaluation of `Matrix.vandermondeUpdatePoly x i` at `x i`
over any commutative ring `R`. -/
theorem eval_derivative_sq_vandermondeUpdatePoly {R : Type*} [CommRing R] {N : ℕ}
    (x : Fin N → R) (i : Fin N) :
    (Polynomial.derivative^[2] (vandermondeUpdatePoly x i)).eval (x i) =
      vandermondeMinorProd i x *
        ∑ k ∈ Finset.univ.erase i,
          ∑ l ∈ (Finset.univ.erase i).erase k,
            ∏ m ∈ ((Finset.univ.erase i).erase k).erase l, (x i - x m) := by
  rw [vandermondeUpdatePoly_eq_C_mul_prod]
  let Q : Polynomial R := ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x k))
  have hQ1 : Q.derivative =
      ∑ k ∈ Finset.univ.erase i,
        ∏ l ∈ (Finset.univ.erase i).erase k, (Polynomial.X - Polynomial.C (x l)) := by
    rw [Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_X_sub_C, mul_one]
  have hQ2 : Q.derivative.derivative =
      ∑ k ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase k,
          ∏ m ∈ ((Finset.univ.erase i).erase k).erase l, (Polynomial.X - Polynomial.C (x m)) := by
    rw [hQ1, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.derivative_X_sub_C, mul_one]
  change (Polynomial.derivative
    (Polynomial.derivative (Polynomial.C (vandermondeMinorProd i x) * Q))).eval (x i) = _
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, hQ2, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private lemma sum_eval_derivative_sq_of_field {K : Type*} [Field K] [CharZero K] {N : ℕ}
    {x : Fin N → K} (hx : Function.Injective x) :
    ∑ i : Fin N, (Polynomial.derivative^[2] (vandermondeUpdatePoly x i)).eval (x i) = 0 := by
  have hterm : ∀ i : Fin N,
      (Polynomial.derivative^[2] (vandermondeUpdatePoly x i)).eval (x i) =
        (Matrix.vandermonde x).det *
          ∑ k ∈ Finset.univ.erase i,
            ∑ l ∈ (Finset.univ.erase i).erase k, ((x i - x k) * (x i - x l))⁻¹ := by
    intro i
    rw [eval_derivative_sq_vandermondeUpdatePoly]
    have hV : (Matrix.vandermonde x).det =
        vandermondeMinorProd i x * ∏ m ∈ Finset.univ.erase i, (x i - x m) := by
      simpa using det_vandermonde_update_eq_minorProd_mul x i (x i)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hki : x i - x k ≠ 0 := sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hk (hx h.symm)
    have hli : x i - x l ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl) (hx h.symm)
    rw [hV, mul_assoc]; congr 1
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun m ↦ x i - x m) hk,
      ← Finset.mul_prod_erase ((Finset.univ.erase i).erase k) (fun m ↦ x i - x m) hl]
    field_simp [hki, hli]
  simp_rw [hterm, ← Finset.mul_sum]
  suffices h0 :
      (∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase k, ((x i - x k) * (x i - x l))⁻¹) = 0 by
    rw [h0, mul_zero]
  let T : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  let f : Fin N × Fin N × Fin N → K := fun t ↦ ((x t.1 - x t.2.1) * (x t.1 - x t.2.2))⁻¹
  have hT :
      (∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase k, ((x i - x k) * (x i - x l))⁻¹) = ∑ t ∈ T, f t := by
    symm
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have hki_sum :
        (∑ k : Fin N, ∑ l : Fin N, if i ≠ k ∧ i ≠ l ∧ k ≠ l then f (i, k, l) else 0) =
          ∑ k ∈ Finset.univ.erase i, ∑ l : Fin N,
            if i ≠ k ∧ i ≠ l ∧ k ≠ l then f (i, k, l) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
    rw [hki_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩,
      fun ⟨hlk, hli⟩ ↦ ⟨(Finset.ne_of_mem_erase hk).symm, hli.symm, hlk.symm⟩⟩
  rw [hT]
  let cyc : Fin N × Fin N × Fin N ≃ Fin N × Fin N × Fin N :=
    ⟨fun t ↦ (t.2.1, t.2.2, t.1), fun t ↦ (t.2.2, t.1, t.2.1), fun ⟨_, _, _⟩ ↦ rfl,
      fun ⟨_, _, _⟩ ↦ rfl⟩
  have hcyc (g : Fin N × Fin N × Fin N → K) : ∑ t ∈ T, g (cyc t) = ∑ t ∈ T, g t :=
    Finset.sum_bij (fun t _ ↦ cyc t)
      (fun t ht ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, cyc] at ht ⊢; tauto)
      (fun _ _ _ _ h ↦ cyc.injective h)
      (fun t ht ↦ ⟨cyc.symm t, by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, cyc] at ht ⊢; tauto,
        cyc.apply_symm_apply t⟩) (fun _ _ ↦ rfl)
  have h3 : (3 : K) * ∑ t ∈ T, f t = ∑ t ∈ T, (f t + f (cyc t) + f (cyc (cyc t))) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcyc (fun t ↦ f (cyc t)), hcyc f]; ring
  have hzero : ∀ t ∈ T, f t + f (cyc t) + f (cyc (cyc t)) = 0 := fun ⟨i, k, l⟩ ht ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have hik : x i - x k ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.1 (hx h)
    have hil : x i - x l ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.2.1 (hx h)
    have hkl : x k - x l ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.2.2 (hx h)
    have hki : x k - x i ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.1 (hx h.symm)
    have hli : x l - x i ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.2.1 (hx h.symm)
    have hlk : x l - x k ≠ 0 := sub_ne_zero.mpr fun h ↦ ht.2.2 (hx h.symm)
    simp only [f, cyc, Equiv.coe_fn_mk]; field_simp [hik, hil, hkl, hki, hli, hlk]; ring
  rw [Finset.sum_eq_zero hzero] at h3
  exact mul_eq_zero.mp h3 |>.resolve_left (by norm_num)

/-- **Algebraic Vandermonde harmonicity**: over any commutative ring `R`, the sum of second
derivatives of `Matrix.vandermondeUpdatePoly x i` evaluated at `x i` vanishes identically. -/
theorem sum_eval_derivative_sq_vandermondeUpdatePoly {R : Type*} [CommRing R] {N : ℕ}
    (x : Fin N → R) :
    ∑ i : Fin N, (Polynomial.derivative^[2] (vandermondeUpdatePoly x i)).eval (x i) = 0 := by
  let S := MvPolynomial (Fin N) ℤ
  let K := FractionRing S
  let fAlg : S →+* K := algebraMap S K
  let y : Fin N → K := fun i ↦ fAlg (MvPolynomial.X i)
  have hy_inj : Function.Injective y :=
    (IsFractionRing.injective S K).comp MvPolynomial.X_injective
  have hK : ∑ i : Fin N, (Polynomial.derivative^[2] (vandermondeUpdatePoly y i)).eval (y i) = 0 :=
    sum_eval_derivative_sq_of_field hy_inj
  have hmap_fAlg : ∀ i : Fin N,
      fAlg ((Polynomial.derivative^[2] (vandermondeUpdatePoly (MvPolynomial.X : Fin N → S) i)).eval
        (MvPolynomial.X i)) =
      (Polynomial.derivative^[2] (vandermondeUpdatePoly y i)).eval (y i) := fun i ↦ by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.iterate_derivative_map,
      vandermondeUpdatePoly_map]; rfl
  have hS_map :
      fAlg (∑ i : Fin N,
          (Polynomial.derivative^[2] (vandermondeUpdatePoly (MvPolynomial.X : Fin N → S) i)).eval
            (MvPolynomial.X i)) = 0 := by
    rw [map_sum]
    simpa only [hmap_fAlg] using hK
  have hS :
      (∑ i : Fin N,
          (Polynomial.derivative^[2] (vandermondeUpdatePoly (MvPolynomial.X : Fin N → S) i)).eval
            (MvPolynomial.X i)) = 0 :=
    IsFractionRing.injective S K (by simpa using hS_map)
  let ψ : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) x
  have hψ : ∀ k, ψ (MvPolynomial.X k) = x k := fun k ↦ MvPolynomial.eval₂_X _ x k
  have hmap_ψ : ∀ i : Fin N,
      ψ ((Polynomial.derivative^[2] (vandermondeUpdatePoly (MvPolynomial.X : Fin N → S) i)).eval
        (MvPolynomial.X i)) =
      (Polynomial.derivative^[2] (vandermondeUpdatePoly x i)).eval (x i) := fun i ↦ by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.iterate_derivative_map,
      vandermondeUpdatePoly_map, show (⇑ψ ∘ MvPolynomial.X) = x from funext hψ, hψ i]
  have hR := congr_arg ψ hS
  rw [map_zero, map_sum] at hR
  simpa only [hmap_ψ] using hR

/-- Cleared minor-product form of algebraic Vandermonde harmonicity over any commutative ring
`R`. -/
theorem sum_vandermondeMinorProd_mul_eq_zero {R : Type*} [CommRing R] {N : ℕ}
    (x : Fin N → R) :
    ∑ i : Fin N, vandermondeMinorProd i x *
      ∑ k ∈ Finset.univ.erase i,
        ∑ l ∈ (Finset.univ.erase i).erase k,
          ∏ m ∈ ((Finset.univ.erase i).erase k).erase l, (x i - x m) = 0 := by
  have h := sum_eval_derivative_sq_vandermondeUpdatePoly x
  simp_rw [eval_derivative_sq_vandermondeUpdatePoly] at h
  exact h

/-- Analytic-to-algebraic bridge for coordinate derivatives of `(Matrix.vandermonde x).det` over
any nontrivially normed field `𝕜`. -/
theorem iteratedDeriv_vandermonde_update {𝕜 : Type*} [NontriviallyNormedField 𝕜] {N : ℕ}
    (x : Fin N → 𝕜) (i : Fin N) (k : ℕ) (t : 𝕜) :
    iteratedDeriv k (fun s : 𝕜 ↦ (Matrix.vandermonde (Function.update x i s)).det) t =
      (Polynomial.derivative^[k] (vandermondeUpdatePoly x i)).eval t := by
  have heq : (fun s : 𝕜 ↦ (Matrix.vandermonde (Function.update x i s)).det) =
      fun s ↦ (vandermondeUpdatePoly x i).eval s := by
    ext s; simp
  rw [heq]
  generalize vandermondeUpdatePoly x i = p
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hderiv : deriv (fun s : 𝕜 ↦ p.eval s) = fun s ↦ p.derivative.eval s :=
      funext fun s ↦ p.deriv
    rw [hderiv]
    exact ih p.derivative

/-- **Harmonicity of the Vandermonde determinant**: over any nontrivially normed field `𝕜`
(in particular `ℝ` and `ℂ`), the Laplacian of `x ↦ det (vandermonde x)` vanishes identically. -/
theorem sum_iteratedDeriv_two_vandermonde_eq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {N : ℕ} (x : Fin N → 𝕜) :
    ∑ i : Fin N, iteratedDeriv 2
      (fun t : 𝕜 ↦ (Matrix.vandermonde (Function.update x i t)).det) (x i) = 0 := by
  simp_rw [iteratedDeriv_vandermonde_update]
  exact sum_eval_derivative_sq_vandermondeUpdatePoly x

/-- **Harmonicity of the opposite-sign Vandermonde product**: over any nontrivially normed field
`𝕜`, `∑ i, iteratedDeriv 2 (fun t ↦ ∏_{p < q} ((update x i t p) - (update x i t q))) (x i) = 0`. -/
theorem sum_iteratedDeriv_two_prod_sub_eq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {N : ℕ} (x : Fin N → 𝕜) :
    ∑ i : Fin N, iteratedDeriv 2
      (fun t : 𝕜 ↦ ∏ p : Fin N, ∏ q ∈ Finset.Ioi p,
        (Function.update x i t p - Function.update x i t q)) (x i) = 0 := by
  have heq :
      ∀ i : Fin N,
        (fun t : 𝕜 ↦ ∏ p : Fin N, ∏ q ∈ Finset.Ioi p,
          (Function.update x i t p - Function.update x i t q)) =
          fun t : 𝕜 ↦ (-1 : 𝕜) ^ (N * (N - 1) / 2) *
            (Matrix.vandermonde (Function.update x i t)).det := fun i ↦ by
    ext t; exact prod_Ioi_sub_eq_neg_one_pow_mul_det_vandermonde _
  simp_rw [heq, iteratedDeriv_const_mul_field, ← Finset.mul_sum,
    sum_iteratedDeriv_two_vandermonde_eq_zero, mul_zero]

end VandermondeHarmonicity

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma iteratedDeriv_real_exp_mul (b : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Real.exp (b * t)) x = b ^ k * Real.exp (b * x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun t : ℝ ↦ Real.exp (b * t)) = fun t : ℝ ↦ b * Real.exp (b * t) := by
      ext t
      have hd := (Real.hasDerivAt_exp (b * t)).comp t ((hasDerivAt_id t).const_mul b)
      simpa [Function.comp_def, mul_comm] using hd.deriv
    rw [hderiv, iteratedDeriv_const_mul_field, ih, pow_succ']
    ring

private lemma iteratedDeriv_complex_exp_mul (b : ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun t : ℂ ↦ Complex.exp (b * t)) z = b ^ k * Complex.exp (b * z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hderiv :
        deriv (fun t : ℂ ↦ Complex.exp (b * t)) = fun t : ℂ ↦ b * Complex.exp (b * t) := by
      ext t
      have hd := (Complex.hasDerivAt_exp (b * t)).comp t ((hasDerivAt_id t).const_mul b)
      simpa [Function.comp_def, mul_comm] using hd.deriv
    rw [hderiv, iteratedDeriv_const_mul_field, ih, pow_succ']
    ring

/-- Nontrivial `N = 2` exponential witness over `ℝ` for Hua's determinantal limit, evaluating to
the nonzero Wronskian `3 - 1 = 2`. -/
theorem det_comp_add_smul_div_vandermonde_witness_exp_two :
    let u : Fin 2 → ℝ := ![0, 1]
    let f : Fin 2 → ℝ → ℝ := ![fun x ↦ Real.exp x, fun x ↦ Real.exp (3 * x)]
    Filter.Tendsto
      (fun t : ℝ ↦
        (Matrix.of fun i j : Fin 2 ↦ f j (t * u i)).det /
          (Matrix.vandermonde fun i : Fin 2 ↦ t * u i).det)
      (𝓝[≠] 0) (𝓝 (2 : ℝ)) := by
  intro u f
  have hu : Function.Injective u := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u]
  have hf : ∀ j : Fin 2, ContDiffAt ℝ (2 - 1 : ℕ) (f j) 0 := fun j ↦ by
    fin_cases j
    · exact (Real.contDiff_exp.of_le le_top).contDiffAt
    · exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top).contDiffAt
  have h := det_comp_add_smul_div_vandermonde_mul_tendsto hu 0 f hf
  have h00 : iteratedDeriv 0 (f 0) 0 = 1 := by simp [f]
  have h01 : iteratedDeriv 0 (f 1) 0 = 1 := by simp [f]
  have h10 : iteratedDeriv 1 (f 0) 0 = 1 := by simp [f]
  have h11 : iteratedDeriv 1 (f 1) 0 = 3 := by
    have h1 := iteratedDeriv_real_exp_mul 3 1 0
    simpa [f] using h1
  have hrhs :
      (PaperLib.Nat.superfactorial 2 : ℝ)⁻¹ *
          (Matrix.of fun i j : Fin 2 ↦ iteratedDeriv i.1 (f j) 0).det = 2 := by
    rw [PaperLib.Nat.superfactorial_two, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, Fin.val_zero, Fin.val_one]
    rw [h00, h01, h10, h11]
    norm_num
  rw [hrhs] at h
  simpa only [zero_add] using h

/-- Nontrivial `N = 3` trigonometric-exponential witness over `ℝ` for Hua's determinantal limit on
`[Real.sin, Real.cos, Real.exp]`, evaluating to `-1`. -/
theorem det_comp_add_smul_div_vandermonde_witness_trig_exp_three :
    let u : Fin 3 → ℝ := ![0, 1, 2]
    let f : Fin 3 → ℝ → ℝ := ![Real.sin, Real.cos, Real.exp]
    Filter.Tendsto
      (fun t : ℝ ↦
        (Matrix.of fun i j : Fin 3 ↦ f j (t * u i)).det /
          (Matrix.vandermonde fun i : Fin 3 ↦ t * u i).det)
      (𝓝[≠] 0) (𝓝 (-1 : ℝ)) := by
  intro u f
  have hu : Function.Injective u := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u]
  have hf : ∀ j : Fin 3, ContDiffAt ℝ (3 - 1 : ℕ) (f j) 0 := fun j ↦ by
    fin_cases j
    · exact (Real.contDiff_sin.of_le le_top).contDiffAt
    · exact (Real.contDiff_cos.of_le le_top).contDiffAt
    · exact (Real.contDiff_exp.of_le le_top).contDiffAt
  have h := det_comp_add_smul_div_vandermonde_mul_tendsto hu 0 f hf
  have hsf3 : PaperLib.Nat.superfactorial 3 = 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, superfactorial_succ, superfactorial_two]
    norm_num
  have hs0 : iteratedDeriv 0 (f 0) 0 = 0 := by simp [f]
  have hs1 : iteratedDeriv 1 (f 0) 0 = 1 := by simp [f, iteratedDeriv_one, Real.deriv_sin]
  have hs2 : iteratedDeriv 2 (f 0) 0 = 0 := by
    rw [show f 0 = Real.sin from rfl, iteratedDeriv_succ', Real.deriv_sin,
      iteratedDeriv_one, Real.deriv_cos]
    simp
  have hc0 : iteratedDeriv 0 (f 1) 0 = 1 := by simp [f]
  have hc1 : iteratedDeriv 1 (f 1) 0 = 0 := by simp [f, iteratedDeriv_one, Real.deriv_cos]
  have hc2 : iteratedDeriv 2 (f 1) 0 = -1 := by
    rw [show f 1 = Real.cos from rfl, iteratedDeriv_succ',
      show deriv Real.cos = fun x ↦ -Real.sin x from funext fun x ↦ Real.deriv_cos]
    have hneg : deriv (fun x : ℝ ↦ -Real.sin x) = fun x : ℝ ↦ -Real.cos x := by
      ext x; simp [Real.deriv_sin]
    rw [iteratedDeriv_one, hneg]
    simp
  have he0 : iteratedDeriv 0 (f 2) 0 = 1 := by simp [f]
  have he1 : iteratedDeriv 1 (f 2) 0 = 1 := by simp [f]
  have he2 : iteratedDeriv 2 (f 2) 0 = 1 := by
    have h2 := iteratedDeriv_real_exp_mul 1 2 0
    simpa [f] using h2
  have hrhs :
      (PaperLib.Nat.superfactorial 3 : ℝ)⁻¹ *
          (Matrix.of fun i j : Fin 3 ↦ iteratedDeriv i.1 (f j) 0).det = -1 := by
    rw [hsf3, Matrix.det_fin_three]
    simp only [Fin.isValue, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hs0, hs1, hs2, hc0, hc1, hc2, he0, he1, he2]
    norm_num
  rw [hrhs] at h
  simpa only [zero_add] using h

/-- Nontrivial `N = 2` exponential witness over `ℂ` for Hua's determinantal limit with imaginary
node `Complex.I`, evaluating to `1`. -/
theorem det_comp_add_smul_div_vandermonde_witness_complex_two :
    let u : Fin 2 → ℂ := ![0, Complex.I]
    let f : Fin 2 → ℂ → ℂ := ![Complex.exp, fun z ↦ Complex.exp (2 * z)]
    Filter.Tendsto
      (fun t : ℂ ↦
        (Matrix.of fun i j : Fin 2 ↦ f j (t * u i)).det /
          (Matrix.vandermonde fun i : Fin 2 ↦ t * u i).det)
      (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
  intro u f
  have hu : Function.Injective u := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm (by simp [u])
    · exact absurd hij (by simp [u])
    · rfl
  have hf : ∀ j : Fin 2, ContDiffAt ℂ (2 - 1 : ℕ) (f j) 0 := fun j ↦ by
    fin_cases j
    · exact (Complex.contDiff_exp.of_le le_top).contDiffAt
    · exact ((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top).contDiffAt
  have h := det_comp_add_smul_div_vandermonde_mul_tendsto hu 0 f hf
  have h00 : iteratedDeriv 0 (f 0) 0 = 1 := by simp [f]
  have h01 : iteratedDeriv 0 (f 1) 0 = 1 := by simp [f]
  have h10 : iteratedDeriv 1 (f 0) 0 = 1 := by simp [f]
  have h11 : iteratedDeriv 1 (f 1) 0 = 2 := by
    have h1 := iteratedDeriv_complex_exp_mul 2 1 0
    simpa [f] using h1
  have hrhs :
      (PaperLib.Nat.superfactorial 2 : ℂ)⁻¹ *
          (Matrix.of fun i j : Fin 2 ↦ iteratedDeriv i.1 (f j) 0).det = 1 := by
    rw [PaperLib.Nat.superfactorial_two, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, Fin.val_zero, Fin.val_one]
    rw [h00, h01, h10, h11]
    norm_num
  rw [hrhs] at h
  simpa only [zero_add] using h

/-- Explicit `N = 2` Vandermonde harmonicity witness over `ℝ` (`x = ![1, 3]`). -/
theorem sum_iteratedDeriv_two_vandermonde_witness_two :
    let x : Fin 2 → ℝ := ![1, 3]
    (∀ i : Fin 2, iteratedDeriv 2
      (fun t : ℝ ↦ (Matrix.vandermonde (Function.update x i t)).det) (x i) = 0) ∧
    (∑ i : Fin 2, iteratedDeriv 2
      (fun t : ℝ ↦ (Matrix.vandermonde (Function.update x i t)).det) (x i)) = 0 := by
  intro x
  have hterm : ∀ i : Fin 2, iteratedDeriv 2
      (fun t : ℝ ↦ (Matrix.vandermonde (Function.update x i t)).det) (x i) = 0 := by
    intro i
    rw [iteratedDeriv_vandermonde_update, eval_derivative_sq_vandermondeUpdatePoly]
    fin_cases i <;> simp [Fin.univ_succ]
  exact ⟨hterm, by simp [hterm]⟩

private lemma fin3_iteratedDeriv_two_vandermonde {R : Type*} [RCLike R]
    (x : Fin 3 → R) :
    iteratedDeriv 2 (fun t : R ↦ (Matrix.vandermonde (Function.update x 0 t)).det) (x 0) =
      2 * (x 2 - x 1) ∧
    iteratedDeriv 2 (fun t : R ↦ (Matrix.vandermonde (Function.update x 1 t)).det) (x 1) =
      -2 * (x 2 - x 0) ∧
    iteratedDeriv 2 (fun t : R ↦ (Matrix.vandermonde (Function.update x 2 t)).det) (x 2) =
      2 * (x 1 - x 0) := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have hI0 : (Finset.Ioi (0 : Fin 3)).card = 2 := by decide
  have hI1 : (Finset.Ioi (1 : Fin 3)).card = 1 := by decide
  have hI2 : (Finset.Ioi (2 : Fin 3)).card = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_vandermonde_update, eval_derivative_sq_vandermondeUpdatePoly,
      vandermondeMinorProd_def, he0, hI0, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      show ({1, 2} : Finset (Fin 3)).filter ((1 : Fin 3) < ·) = {2} by decide,
      show ({1, 2} : Finset (Fin 3)).filter ((2 : Fin 3) < ·) = ∅ by decide,
      Finset.prod_singleton, Finset.prod_empty, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide,
      show ({1, 2} : Finset (Fin 3)).erase 2 = {1} by decide,
      Finset.sum_singleton, Finset.sum_singleton,
      show ({2} : Finset (Fin 3)).erase 2 = ∅ by decide,
      show ({1} : Finset (Fin 3)).erase 1 = ∅ by decide]
    simp; ring
  · rw [iteratedDeriv_vandermonde_update, eval_derivative_sq_vandermondeUpdatePoly,
      vandermondeMinorProd_def, he1, hI1, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      show ({0, 2} : Finset (Fin 3)).filter ((0 : Fin 3) < ·) = {2} by decide,
      show ({0, 2} : Finset (Fin 3)).filter ((2 : Fin 3) < ·) = ∅ by decide,
      Finset.prod_singleton, Finset.prod_empty, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      show ({0, 2} : Finset (Fin 3)).erase 0 = {2} by decide,
      show ({0, 2} : Finset (Fin 3)).erase 2 = {0} by decide,
      Finset.sum_singleton, Finset.sum_singleton,
      show ({2} : Finset (Fin 3)).erase 2 = ∅ by decide,
      show ({0} : Finset (Fin 3)).erase 0 = ∅ by decide]
    simp; ring
  · rw [iteratedDeriv_vandermonde_update, eval_derivative_sq_vandermondeUpdatePoly,
      vandermondeMinorProd_def, he2, hI2, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      show ({0, 1} : Finset (Fin 3)).filter ((0 : Fin 3) < ·) = {1} by decide,
      show ({0, 1} : Finset (Fin 3)).filter ((1 : Fin 3) < ·) = ∅ by decide,
      Finset.prod_singleton, Finset.prod_empty, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      show ({0, 1} : Finset (Fin 3)).erase 0 = {1} by decide,
      show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide,
      Finset.sum_singleton, Finset.sum_singleton,
      show ({1} : Finset (Fin 3)).erase 1 = ∅ by decide,
      show ({0} : Finset (Fin 3)).erase 0 = ∅ by decide]
    simp; ring

/-- Nontrivial `N = 3` Vandermonde harmonicity witness over `ℝ` (`x = ![0, 1, 3]`), where the three
individual second derivatives evaluate to `4`, `-6`, and `2` and cancel in sum (`4 - 6 + 2 = 0`). -/
theorem sum_iteratedDeriv_two_vandermonde_witness_three :
    let x : Fin 3 → ℝ := ![0, 1, 3]
    let d : Fin 3 → ℝ := fun i ↦
      iteratedDeriv 2 (fun t : ℝ ↦ (Matrix.vandermonde (Function.update x i t)).det) (x i)
    d 0 = 4 ∧ d 1 = -6 ∧ d 2 = 2 ∧ ∑ i : Fin 3, d i = 0 := by
  intro x d
  obtain ⟨h0, h1, h2⟩ := fin3_iteratedDeriv_two_vandermonde x
  have h0' : d 0 = 4 := by dsimp [d]; rw [h0]; norm_num [x]
  have h1' : d 1 = -6 := by dsimp [d]; rw [h1]; norm_num [x]
  have h2' : d 2 = 2 := by dsimp [d]; rw [h2]; norm_num [x]
  exact ⟨h0', h1', h2', by rw [Fin.sum_univ_three, h0', h1', h2']; norm_num⟩

/-- Nontrivial `N = 3` Vandermonde harmonicity witness over `ℂ` (`x = ![0, 1, Complex.I]`), where
all three coordinate second derivatives are nonzero and sum to `0`. -/
theorem sum_iteratedDeriv_two_vandermonde_witness_complex_three :
    let x : Fin 3 → ℂ := ![0, 1, Complex.I]
    let d : Fin 3 → ℂ := fun i ↦
      iteratedDeriv 2 (fun t : ℂ ↦ (Matrix.vandermonde (Function.update x i t)).det) (x i)
    d 0 = 2 * (Complex.I - 1) ∧ d 1 = -2 * Complex.I ∧ d 2 = 2 ∧ ∑ i : Fin 3, d i = 0 := by
  intro x d
  obtain ⟨h0, h1, h2⟩ := fin3_iteratedDeriv_two_vandermonde (R := ℂ) x
  have h0' : d 0 = 2 * (Complex.I - 1) := by dsimp [d]; rw [h0]; simp [x]
  have h1' : d 1 = -2 * Complex.I := by dsimp [d]; rw [h1]; simp [x]
  have h2' : d 2 = 2 := by dsimp [d]; rw [h2]; simp [x]
  exact ⟨h0', h1', h2', by rw [Fin.sum_univ_three, h0', h1', h2']; ring⟩

/-- Sharpness counterexample for node injectivity: when `u = ![1, 1]` is not injective on smooth
functions `f = ![fun _ ↦ 1, id]`, the totalized quotient vanishes identically while the
superfactorial-scaled Wronskian limit value is `1`. -/
theorem det_comp_add_smul_div_vandermonde_not_injective_counterexample :
    let u : Fin 2 → ℝ := ![1, 1]
    let f : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ x]
    ¬ Function.Injective u ∧
    (∀ j : Fin 2, ContDiffAt ℝ (2 - 1 : ℕ) (f j) 0) ∧
    (PaperLib.Nat.superfactorial 2 : ℝ)⁻¹ *
      (Matrix.of fun i j : Fin 2 ↦ iteratedDeriv i.1 (f j) 0).det = 1 ∧
    ¬ Filter.Tendsto
      (fun t : ℝ ↦
        (Matrix.of fun i j : Fin 2 ↦ f j (0 + t * u i)).det /
          (Matrix.vandermonde fun i : Fin 2 ↦ 0 + t * u i).det)
      (𝓝[≠] 0) (𝓝 1) := by
  intro u f
  have hnot_inj : ¬ Function.Injective u := fun h ↦ by
    have : (0 : Fin 2) = 1 := h (by simp [u])
    contradiction
  have hf : ∀ j : Fin 2, ContDiffAt ℝ (2 - 1 : ℕ) (f j) 0 := fun j ↦ by
    fin_cases j <;> [exact contDiffAt_const; exact contDiffAt_id]
  have h10 : iteratedDeriv 1 (f 0) 0 = 0 := by simp [f, iteratedDeriv_one]
  have h11 : iteratedDeriv 1 (f 1) 0 = 1 := by simp [f, iteratedDeriv_one]
  have hrhs :
      (PaperLib.Nat.superfactorial 2 : ℝ)⁻¹ *
        (Matrix.of fun i j : Fin 2 ↦ iteratedDeriv i.1 (f j) 0).det = 1 := by
    rw [PaperLib.Nat.superfactorial_two, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, Fin.val_zero, Fin.val_one]
    rw [h10, h11]; simp [f]
  have hlhs_zero : ∀ t : ℝ,
      (Matrix.of fun i j : Fin 2 ↦ f j (0 + t * u i)).det /
        (Matrix.vandermonde fun i : Fin 2 ↦ 0 + t * u i).det = 0 := fun t ↦ by
    have hnum : (Matrix.of fun i j : Fin 2 ↦ f j (0 + t * u i)).det = 0 := by
      rw [Matrix.det_fin_two]; simp [u, f]
    rw [hnum, zero_div]
  have ht0 : Filter.Tendsto
      (fun t : ℝ ↦
        (Matrix.of fun i j : Fin 2 ↦ f j (0 + t * u i)).det /
          (Matrix.vandermonde fun i : Fin 2 ↦ 0 + t * u i).det)
      (𝓝[≠] 0) (𝓝 0) := by simp_rw [hlhs_zero]; exact tendsto_const_nhds
  exact ⟨hnot_inj, hf, hrhs, fun ht1 ↦ by
    have heq : (0 : ℝ) = 1 := tendsto_nhds_unique ht0 ht1; norm_num at heq⟩

/-- Sharpness counterexample for regularity: when `f 1 x = max x 0` is continuous (`C^0`) at `0`
but not differentiable (`¬ ContDiffAt ℝ 1 (f 1) 0`), the Hua quotient along `u = ![-1, 1]` tends
to `1 / 2` while the formal Wronskian right-hand side equals `0`. -/
theorem det_comp_add_smul_div_vandermonde_not_contDiff_counterexample :
    let u : Fin 2 → ℝ := ![-1, 1]
    let f : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun x ↦ max x 0]
    Function.Injective u ∧
    (∀ j : Fin 2, ContDiffAt ℝ 0 (f j) 0) ∧
    ¬ ContDiffAt ℝ (2 - 1 : ℕ) (f 1) 0 ∧
    (PaperLib.Nat.superfactorial 2 : ℝ)⁻¹ *
      (Matrix.of fun i j : Fin 2 ↦ iteratedDeriv i.1 (f j) 0).det = 0 ∧
    Filter.Tendsto
      (fun t : ℝ ↦
        (Matrix.of fun i j : Fin 2 ↦ f j (0 + t * u i)).det /
          (Matrix.vandermonde fun i : Fin 2 ↦ 0 + t * u i).det)
      (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) ∧
    ¬ Filter.Tendsto
      (fun t : ℝ ↦
        (Matrix.of fun i j : Fin 2 ↦ f j (0 + t * u i)).det /
          (Matrix.vandermonde fun i : Fin 2 ↦ 0 + t * u i).det)
      (𝓝[≠] 0)
      (𝓝 ((PaperLib.Nat.superfactorial 2 : ℝ)⁻¹ *
        (Matrix.of fun i j : Fin 2 ↦ iteratedDeriv i.1 (f j) 0).det)) := by
  intro u f
  have hu : Function.Injective u := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [u]; all_goals norm_num at hij
  have hcont0 : ∀ j : Fin 2, ContDiffAt ℝ 0 (f j) 0 := fun j ↦ by
    rw [contDiffAt_zero]
    fin_cases j
    · exact ⟨Set.univ, Filter.univ_mem, continuousOn_const⟩
    · exact ⟨Set.univ, Filter.univ_mem,
        (continuous_id.max continuous_const : Continuous (fun x : ℝ ↦ max x 0)).continuousOn⟩
  have hnot_diff : ¬ DifferentiableAt ℝ (f 1) 0 := by
    rintro ⟨d, hd⟩
    have hslope := hd.hasDerivAt.tendsto_slope_zero
    have hpos : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (f 1 (0 + t) - f 1 0)) (𝓝[>] 0) (𝓝 (d 1)) :=
      hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hneg : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (f 1 (0 + t) - f 1 0)) (𝓝[<] 0) (𝓝 (d 1)) :=
      hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
    have hpos1 : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (f 1 (0 + t) - f 1 0)) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [f, max_eq_left ht.le, smul_eq_mul, inv_mul_cancel₀ ht.ne']
    have hneg0 : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (f 1 (0 + t) - f 1 0)) (𝓝[<] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      simp [f, max_eq_right ht.le, smul_eq_mul]
    have hd1 : (1 : ℝ) = d 1 := tendsto_nhds_unique hpos1 hpos
    have hd0 : (0 : ℝ) = d 1 := tendsto_nhds_unique hneg0 hneg
    linarith
  have hnot_cd1 : ¬ ContDiffAt ℝ (2 - 1 : ℕ) (f 1) 0 := fun h ↦
    hnot_diff (h.differentiableAt (by norm_num))
  have hrhs :
      (PaperLib.Nat.superfactorial 2 : ℝ)⁻¹ *
        (Matrix.of fun i j : Fin 2 ↦ iteratedDeriv i.1 (f j) 0).det = 0 := by
    rw [PaperLib.Nat.superfactorial_two, Matrix.det_fin_two]
    have h10 : iteratedDeriv 1 (f 0) 0 = 0 := by simp [f, iteratedDeriv_one]
    have h11 : iteratedDeriv 1 (f 1) 0 = 0 := by
      rw [iteratedDeriv_one]; exact deriv_zero_of_not_differentiableAt hnot_diff
    simp only [Fin.isValue, Matrix.of_apply, Fin.val_zero, Fin.val_one]
    rw [h10, h11]; ring
  have ht_half :
      Filter.Tendsto
        (fun t : ℝ ↦
          (Matrix.of fun i j : Fin 2 ↦ f j (0 + t * u i)).det /
            (Matrix.vandermonde fun i : Fin 2 ↦ 0 + t * u i).det)
        (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hnum : (Matrix.of fun i j : Fin 2 ↦ f j (0 + t * u i)).det = t := by
      rw [Matrix.det_fin_two]
      simp only [f, u, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        zero_add, mul_neg, mul_one, one_mul]
      rcases le_total t 0 with h | h
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    have hI0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have hI1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    have hden : (Matrix.vandermonde fun i : Fin 2 ↦ 0 + t * u i).det = 2 * t := by
      rw [det_vandermonde_const_add_mul, Matrix.det_vandermonde, Fin.prod_univ_two, hI0, hI1]
      simp [u]; ring
    rw [hnum, hden]; field_simp [ht]
  refine ⟨hu, hcont0, hnot_cd1, hrhs, ht_half, fun hbad ↦ ?_⟩
  rw [hrhs] at hbad
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique ht_half hbad
  norm_num at heq

end Witnesses

end Matrix
