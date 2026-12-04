/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Analytic.ConvergenceRadius
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Parametric Holomorphic Autonomous Ordinary Differential Equations

This module proves joint complex-analytic dependence on time and parameter for autonomous ordinary
differential equations on complex Banach spaces: given `P : ℂ × E → E` complex-analytic at `(0, 0)`,
there exists `Z : ℂ × ℂ → E` complex-analytic at `(0, 0)` satisfying `Z(0, s) = 0` near `0` and
`∂_x Z(x, s) = P(s, Z(x, s))` near `(0, 0)`.

The proof combines `FormalMultilinearSeries.changeOrigin` in the parameter `s`, termwise recursive
Cauchy power series coefficients `cauchyCoeff`, uniform majorant radius bounds from the scalar
geometric majorant `M / (1 - y / r)`, Weierstrass uniform convergence of holomorphic series on
`ℂ × ℂ` (`TendstoUniformlyOn.differentiableOn`), Osgood–Hartogs analyticity
(`DifferentiableOn.analyticOnNhd_of_finiteDimensional`), and connected analytic continuation along
disks in `x`.

## Main declarations

* `PDE.exists_analyticAt_parametric_ode_complex`: local existence of jointly
  complex-analytic solutions `Z(x, s)` to `∂_x Z(x, s) = P(s, Z(x, s))`, `Z(0, s) = 0` on any
  complex Banach space `E`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace PDE

section ParametricODE

private lemma analyticAt_deriv_param {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {f : 𝕜 → E} {z₀ : 𝕜} (hf : AnalyticAt 𝕜 f z₀) :
    AnalyticAt 𝕜 (deriv f) z₀ :=
  (((ContinuousLinearMap.apply 𝕜 E (1 : 𝕜)).analyticAt _).comp hf.fderiv).congr
    (.of_forall fun _ ↦ by simp [fderiv_eq_smul_deriv])

private def vecSeries (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (a : ℕ → E) : FormalMultilinearSeries 𝕜 𝕜 E :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing 𝕜 (Fin n) (a n)

private lemma vecSeries_apply_ones (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (a : ℕ → E) (n : ℕ) : vecSeries 𝕜 a n (fun _ ↦ (1 : 𝕜)) = a n := by
  simp [vecSeries]

private lemma norm_vecSeries (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (a : ℕ → E) (n : ℕ) : ‖vecSeries 𝕜 a n‖ = ‖a n‖ := by simp [vecSeries]

private lemma vecSeries_comp_apply_ones {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E) (a : ℕ → E) (n : ℕ) :
    (p.comp (vecSeries 𝕜 a)) n (fun _ ↦ (1 : 𝕜)) =
      ∑ c : Composition n, p c.length (fun i ↦ a (c.blocksFun i)) := by
  have happ : ∀ c : Composition n,
      (vecSeries 𝕜 a).applyComposition c (fun _ ↦ (1 : 𝕜)) = fun i ↦ a (c.blocksFun i) :=
    fun c ↦ by ext i; simp [FormalMultilinearSeries.applyComposition, vecSeries]
  simp [FormalMultilinearSeries.comp, happ]

private noncomputable def cauchyPrefix {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E) : ℕ → (ℕ → E)
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let prev := cauchyPrefix p n
    fun k ↦ if k = n + 1 then
      (((n + 1 : ℕ) : 𝕜)⁻¹) • ∑ c : Composition n, p c.length (fun i ↦ prev (c.blocksFun i))
    else prev k

private noncomputable def cauchyCoeff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E) (n : ℕ) : E := cauchyPrefix p n n

private lemma cauchyPrefix_eq_of_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E) :
    ∀ {n k : ℕ}, k ≤ n → cauchyPrefix p n k = cauchyCoeff p k
  | 0, k, hk => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | n + 1, k, hk => by
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · simp only [cauchyPrefix, hkn, ↓reduceIte]
      exact cauchyPrefix_eq_of_le p (Nat.le_of_lt_succ (lt_of_le_of_ne hk hkn))

private lemma cauchyCoeff_zero {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : FormalMultilinearSeries 𝕜 E E) : cauchyCoeff p 0 = 0 := rfl

private lemma cauchyCoeff_succ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (p : FormalMultilinearSeries 𝕜 E E) (n : ℕ) :
    cauchyCoeff p (n + 1) =
      (((n + 1 : ℕ) : 𝕜)⁻¹) •
        ∑ c : Composition n, p c.length (fun i ↦ cauchyCoeff p (c.blocksFun i)) := by
  change cauchyPrefix p (n + 1) (n + 1) = _; simp only [cauchyPrefix, ↓reduceIte]; congr 1
  exact Finset.sum_congr rfl fun c _ ↦ congrArg (p c.length)
    (funext fun i ↦ cauchyPrefix_eq_of_le p (c.blocksFun_le i))

private lemma nat_smul_cauchyCoeff_succ {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : FormalMultilinearSeries 𝕜 E E) (n : ℕ) :
    (n + 1) • cauchyCoeff p (n + 1) =
      (p.comp (vecSeries 𝕜 (cauchyCoeff p))) n (fun _ ↦ (1 : 𝕜)) := by
  rw [cauchyCoeff_succ, vecSeries_comp_apply_ones, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]

private noncomputable def majorantSeries (M r : ℝ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun k ↦ M / r ^ k)

private lemma majorantSeries_apply (M r : ℝ) (k : ℕ) (v : Fin k → ℝ) :
    majorantSeries M r k v = (M / r ^ k) * ∏ i, v i := by
  simp [majorantSeries, FormalMultilinearSeries.ofScalars, List.prod_ofFn]

private lemma majorantSeries_hasFPowerSeriesOnBall {M r : ℝ} (hr : 0 < r) :
    HasFPowerSeriesOnBall (fun y : ℝ ↦ M / (1 - y / r)) (majorantSeries M r) 0 ‖r‖ₑ := by
  have h2 := (Real.one_div_sub_hasFPowerSeriesOnBall_zero hr.ne').const_smul (c := M * r)
  have hser : (M * r) • FormalMultilinearSeries.ofScalars ℝ (fun n ↦ (r ^ (n + 1))⁻¹) =
      majorantSeries M r := by
    rw [← FormalMultilinearSeries.ofScalars_smul]; congr 1; ext n
    simp only [Pi.smul_apply, smul_eq_mul, pow_succ, mul_inv, div_eq_mul_inv]; field_simp [hr.ne']
  rw [hser] at h2; refine h2.congr fun y hy ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have hy' : |y| < r := by
    simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Real.norm_of_nonneg hr.le,
      Real.norm_eq_abs] using hy
  have hsub : r - y ≠ 0 := by linarith [(abs_lt.mp hy').2]
  field_simp [hr.ne', hsub]

private lemma exists_pos_radius_majorantSeries {M r : ℝ} (hr : 0 < r) :
    0 < (vecSeries ℝ (cauchyCoeff (majorantSeries M r))).radius := by
  have hfps_maj := (majorantSeries_hasFPowerSeriesOnBall (M := M) hr).hasFPowerSeriesAt
  obtain ⟨δ, _, w, hw0, hw_an, hw_ode⟩ :=
    ODE.exists_analyticAt_autonomous_ode_cauchy (t₀ := 0) (z₀ := (0 : ℝ)) hfps_maj.analyticAt
  obtain ⟨q, hq⟩ := hw_an 0 ⟨by linarith, by linarith⟩
  have hq0 : q 0 (fun _ ↦ 0) = 0 := by rw [hq.coeff_zero, hw0]
  have hcomp : HasFPowerSeriesAt (fun t : ℝ ↦ M / (1 - w t / r))
      ((majorantSeries M r).comp q) 0 := (hw0.symm ▸ hfps_maj).comp hq
  have hderiv : HasFPowerSeriesAt (deriv w)
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries q.derivSeries) 0 := by
    obtain ⟨ρ, hρ⟩ := hq
    have happ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall hρ.fderiv
    have hfun : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ w = deriv w := by
      ext t; simp [fderiv_eq_smul_deriv]
    rw [hfun] at happ; exact happ.hasFPowerSeriesAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv w t = M / (1 - w t / r) :=
    Filter.eventually_of_mem
      (Ioo_mem_nhds (by linarith : 0 - δ < 0) (by linarith : 0 < 0 + δ)) fun t ht ↦
      (hw_ode t ht).deriv
  have hseries_eq := hderiv.eq_formalMultilinearSeries_of_eventually hcomp hev
  have hq_eq : ∀ n, q n (fun _ ↦ (1 : ℝ)) = cauchyCoeff (majorantSeries M r) n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · rw [cauchyCoeff_zero, show (fun _ : Fin 0 ↦ (1 : ℝ)) = fun _ ↦ 0 by ext i; exact i.elim0,
          hq0]
      · have hstep := congrArg (fun S : FormalMultilinearSeries ℝ ℝ ℝ ↦ S m (fun _ ↦ 1)) hseries_eq
        simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
          ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousLinearMap.apply_apply, q.derivSeries_apply_diag m 1] at hstep
        have hrhs : ((majorantSeries M r).comp q) m (fun _ ↦ (1 : ℝ)) =
            ∑ c : Composition m, majorantSeries M r c.length
              (fun i ↦ cauchyCoeff (majorantSeries M r) (c.blocksFun i)) := by
          simp only [FormalMultilinearSeries.comp, sum_apply,
            FormalMultilinearSeries.compAlongComposition_apply]
          refine Finset.sum_congr rfl fun c _ ↦ congrArg (majorantSeries M r c.length) ?_
          ext i; exact ih (c.blocksFun i) (Nat.lt_succ_of_le (c.blocksFun_le i))
        rw [hrhs, nsmul_eq_mul] at hstep
        rw [cauchyCoeff_succ, smul_eq_mul, ← hstep]
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hne]
  have hq_vec : q = vecSeries ℝ (cauchyCoeff (majorantSeries M r)) := by
    ext n; rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (q n), hq_eq n]; rfl
  rw [hq_vec] at hq; obtain ⟨ρ, hρ⟩ := hq; exact lt_of_lt_of_le hρ.r_pos hρ.r_le

private lemma cauchyCoeff_majorant_nonneg {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    ∀ n, 0 ≤ cauchyCoeff (majorantSeries M r) n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [cauchyCoeff_zero]
    · rw [cauchyCoeff_succ, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun c _ ↦ ?_)
      rw [majorantSeries_apply]
      exact mul_nonneg (div_nonneg hM (pow_nonneg hr.le _))
        (Finset.prod_nonneg fun i _ ↦ ih _ (Nat.lt_succ_of_le (c.blocksFun_le i)))

private lemma norm_cauchyCoeff_le_majorant {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p : FormalMultilinearSeries 𝕜 E E} {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hp : ∀ k, ‖p k‖ * r ^ k ≤ M) :
    ∀ n, ‖cauchyCoeff p n‖ ≤ cauchyCoeff (majorantSeries M r) n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [cauchyCoeff_zero, cauchyCoeff_zero, norm_zero]
    · rw [cauchyCoeff_succ, cauchyCoeff_succ, norm_smul, norm_inv, RCLike.norm_natCast, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      rw [majorantSeries_apply]
      refine ((p c.length).le_opNorm _).trans (mul_le_mul
        ((le_div_iff₀ (pow_pos hr _)).2 (hp c.length)) ?_
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (div_nonneg hM (pow_nonneg hr.le _)))
      gcongr with i _; exact ih _ (Nat.lt_succ_of_le (c.blocksFun_le i))

private lemma norm_changeOrigin_mul_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q : FormalMultilinearSeries ℂ (ℂ × E) E} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hQ_rad : ENNReal.ofReal (4 * r) ≤ Q.radius)
    (hQ : ∀ m, ‖Q m‖ * (4 * r) ^ m ≤ C) {x : ℂ × E} (hx : ‖x‖ ≤ r) (k : ℕ) :
    ‖Q.changeOrigin x k‖ * (2 * r) ^ k ≤ 2 * C := by
  have hx_lt : (‖x‖₊ : ℝ≥0∞) < Q.radius := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)).trans_le hQ_rad
  let Idx := Σ l : ℕ, { a : Finset (Fin (k + l)) // a.card = l }
  let f : Idx → ℝ := fun s ↦ ‖Q (k + s.1)‖ * ‖x‖ ^ s.1
  let g : Idx → ℝ := fun s ↦ (C / (4 * r) ^ (k + s.1)) * r ^ s.1
  have hfg : ∀ s : Idx, f s ≤ g s := fun s ↦
    mul_le_mul ((le_div_iff₀ (pow_pos (by positivity) _)).2 (hQ (k + s.1)))
      (pow_le_pow_left₀ (norm_nonneg x) hx s.1)
      (pow_nonneg (norm_nonneg x) _) (div_nonneg hC (pow_nonneg (by positivity) _))
  have hf_sum : Summable f := by
    simpa [f] using NNReal.summable_coe.mpr (Q.changeOriginSeries_summable_aux₂ hx_lt k)
  have hfib_le : ∀ l : ℕ,
      (Nat.choose (k + l) l : ℝ) * ((C / (4 * r) ^ (k + l)) * r ^ l) ≤
        (C / (2 * r) ^ k) * (1 / 2 : ℝ) ^ l := fun l ↦ by
    have hch : (Nat.choose (k + l) l : ℝ) ≤ (2 : ℝ) ^ (k + l) := by
      exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left l k)))).trans_eq
        (Nat.sum_range_choose (k + l))
    calc (Nat.choose (k + l) l : ℝ) * ((C / (4 * r) ^ (k + l)) * r ^ l)
        ≤ (2 : ℝ) ^ (k + l) * ((C / (4 * r) ^ (k + l)) * r ^ l) :=
          mul_le_mul_of_nonneg_right hch (by positivity)
      _ = (C / (2 * r) ^ k) * (1 / 2 : ℝ) ^ l := by
          rw [pow_add (2 : ℝ) k l, pow_add (4 * r) k l, show (4 : ℝ) * r = 2 * (2 * r) by ring,
            mul_pow 2 (2 * r) k, mul_pow 2 (2 * r) l, mul_pow 2 r l]
          field_simp [hr.ne']
          rw [show (2 : ℝ) ^ l * C * (1 / 2) ^ l = C * (2 * (1 / 2 : ℝ)) ^ l by
            rw [mul_pow]; ring]
          norm_num
  have hgeom : HasSum (fun l : ℕ ↦ (C / (2 * r) ^ k) * (1 / 2 : ℝ) ^ l) (2 * C / (2 * r) ^ k) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      (C / (2 * r) ^ k) using 1; ring
  have hfib_sum :
      Summable (fun l : ℕ ↦ ∑ y : { a : Finset (Fin (k + l)) // a.card = l }, g ⟨l, y⟩) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun l ↦ by
      simpa [g, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
        nsmul_eq_mul] using hfib_le l
  have hg_sum : Summable g :=
    (summable_sigma_of_nonneg (fun _ ↦ by dsimp [g]; positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa [tsum_fintype] using hfib_sum⟩
  have h1 : ‖Q.changeOrigin x k‖ ≤ ∑' s : Idx, f s := by
    have hnn := NNReal.coe_le_coe.mpr (Q.nnNorm_changeOrigin_le k hx_lt)
    have hcoe : (↑(∑' s : Idx, ‖Q (k + s.1)‖₊ * ‖x‖₊ ^ s.1) : ℝ) = ∑' s : Idx, f s := by
      rw [NNReal.coe_tsum]; rfl
    rwa [coe_nnNorm, hcoe] at hnn
  have hle_norm : ‖Q.changeOrigin x k‖ ≤ 2 * C / (2 * r) ^ k :=
    calc ‖Q.changeOrigin x k‖ ≤ ∑' s : Idx, f s := h1
      _ ≤ ∑' s : Idx, g s := hf_sum.tsum_le_tsum hfg hg_sum
      _ = ∑' l : ℕ, ∑ y : { a : Finset (Fin (k + l)) // a.card = l }, g ⟨l, y⟩ :=
          (hg_sum.hasSum.sigma fun _ ↦ hasSum_fintype _).tsum_eq.symm
      _ ≤ ∑' l : ℕ, (C / (2 * r) ^ k) * (1 / 2 : ℝ) ^ l :=
          hfib_sum.tsum_le_tsum (fun l ↦ by
            simpa [g, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len,
              Fintype.card_fin, nsmul_eq_mul] using hfib_le l) hgeom.summable
      _ = 2 * C / (2 * r) ^ k := hgeom.tsum_eq
  exact (le_div_iff₀ (pow_pos (by positivity) k)).mp hle_norm

/-- **Parametric holomorphic autonomous ODE existence**: if `P : ℂ × E → E` is complex-analytic at
`(0, 0)` on a complex Banach space `E`, there exists `Z : ℂ × ℂ → E` complex-analytic at `(0, 0)`
satisfying `Z(0, s) = 0` near `0` and `∂_x Z(x, s) = P(s, Z(x, s))` near `(0, 0)`. -/
theorem exists_analyticAt_parametric_ode_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {P : ℂ × E → E} (hP : AnalyticAt ℂ P (0, 0)) :
    ∃ Z : ℂ × ℂ → E, AnalyticAt ℂ Z (0, 0) ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), Z (0, s) = 0) ∧
      (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : ℂ)), deriv (fun x ↦ Z (x, q.2)) q.1 = P (q.2, Z q)) := by
  obtain ⟨Q, R₀, hQ₀⟩ := hP
  have hQ_rad : 0 < Q.radius := lt_of_lt_of_le hQ₀.r_pos hQ₀.r_le
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hQ₀.r_pos hQ_rad)
  have hρ₀_real : 0 < (ρ₀ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hρ₀_pos)
  obtain ⟨C, hC_pos, hCQ⟩ := Q.norm_mul_pow_le_of_lt_radius (hρ₀_lt.trans_le (min_le_right _ _))
  let r : ℝ := (ρ₀ : ℝ) / 4
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have h4r_eq : 4 * r = (ρ₀ : ℝ) := by dsimp [r]; ring
  have hQ_rad_4r : ENNReal.ofReal (4 * r) ≤ Q.radius := by
    rw [h4r_eq, ENNReal.ofReal_coe_nnreal]; exact (hρ₀_lt.trans_le (min_le_right _ _)).le
  let inrL : E →L[ℂ] ℂ × E := ContinuousLinearMap.inr ℂ ℂ E
  have hinr_norm : ‖inrL‖ ≤ 1 :=
    inrL.opNorm_le_bound zero_le_one fun v ↦ by simp [inrL, Prod.norm_def]
  let p : ℂ → FormalMultilinearSeries ℂ E E := fun s ↦
    (Q.changeOrigin (s, 0)).compContinuousLinearMap inrL
  have hp_bound : ∀ s ∈ ball (0 : ℂ) r, ∀ k, ‖p s k‖ * (2 * r) ^ k ≤ 2 * C := fun s hs k ↦ by
    have hs_le : ‖(s, (0 : E))‖ ≤ r := by
      have : ‖s‖ < r := by simpa [mem_ball] using hs
      simp [Prod.norm_def, this.le]
    have hcomp_le : ‖p s k‖ ≤ ‖Q.changeOrigin (s, 0) k‖ :=
      ((Q.changeOrigin (s, 0)).norm_compContinuousLinearMap_le inrL k).trans
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hinr_norm))
    exact (mul_le_mul_of_nonneg_right hcomp_le (pow_nonneg (by positivity) k)).trans
      (norm_changeOrigin_mul_pow_le hC_pos.le hr_pos hQ_rad_4r
        (fun m ↦ by rw [h4r_eq]; exact hCQ m) hs_le k)
  have hp_diff : ∀ k, DifferentiableOn ℂ (fun s ↦ p s k) (ball (0 : ℂ) r) := fun k ↦ by
    have hch := (Q.hasFPowerSeriesOnBall_changeOrigin k hQ_rad).analyticOnNhd.differentiableOn
    let compCLM : ((ℂ × E) [×k]→L[ℂ] E) →L[ℂ] (E [×k]→L[ℂ] E) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ inrL)
    exact compCLM.differentiable.comp_differentiableOn
      (hch.comp (differentiable_id.prodMk (differentiable_const 0)).differentiableOn fun s hs ↦ by
        rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        have : ‖s‖ < r := by simpa [mem_ball] using hs
        have hs_lt : ‖(s, (0 : E))‖ < 4 * r := by
          simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg s)]; linarith
        exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hs_lt).trans_le hQ_rad_4r)
  let a : ℕ → ℂ → E := fun n s ↦ cauchyCoeff (p s) n
  have ha_diff : ∀ n, DifferentiableOn ℂ (a n) (ball (0 : ℂ) r) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · exact differentiableOn_const 0
      · rw [show a (m + 1) = fun s ↦ (((m + 1 : ℕ) : ℂ)⁻¹) •
            ∑ c : Composition m, p s c.length (fun i ↦ a (c.blocksFun i) s) from
          funext fun s ↦ cauchyCoeff_succ (p s) m]
        refine DifferentiableOn.const_smul (DifferentiableOn.fun_sum fun c _ s hs ↦ ?_) _
        exact (((hp_diff c.length s hs).differentiableAt (isOpen_ball.mem_nhds hs)).hasFDerivAt
          |>.continuousMultilinearMap_apply fun i ↦
            ((ih _ (Nat.lt_succ_of_le (c.blocksFun_le i)) s hs).differentiableAt
              (isOpen_ball.mem_nhds hs)).hasFDerivAt).differentiableAt.differentiableWithinAt
  let B : ℕ → ℝ := cauchyCoeff (majorantSeries (2 * C) (2 * r))
  have hB_nn : ∀ n, 0 ≤ B n := cauchyCoeff_majorant_nonneg (by positivity) (by positivity)
  have ha_le_B : ∀ s ∈ ball (0 : ℂ) r, ∀ n, ‖a n s‖ ≤ B n := fun s hs n ↦
    norm_cauchyCoeff_le_majorant (by positivity) (by positivity) (hp_bound s hs) n
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (exists_pos_radius_majorantSeries (M := 2 * C) (r := 2 * r) (by positivity))
  have hδ₀_real : 0 < (δ₀ : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hδ₀_pos)
  have hsum_δ₀ : Summable (fun n ↦ B n * (δ₀ : ℝ) ^ n) :=
    ((vecSeries ℝ B).summable_norm_mul_pow hδ₀_lt).congr fun n ↦ by
      rw [norm_vecSeries, Real.norm_of_nonneg (hB_nn n)]
  let M_B : ℝ := ∑' n, B n * (δ₀ : ℝ) ^ n
  have hMB_nn : 0 ≤ M_B := tsum_nonneg fun n ↦ mul_nonneg (hB_nn n) (pow_nonneg hδ₀_real.le n)
  let δ : ℝ := min ((δ₀ : ℝ) / 2) (r * (δ₀ : ℝ) / (2 * (M_B + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_real) (by positivity)
  have hδ_le : δ ≤ (δ₀ : ℝ) := (min_le_left _ _).trans (half_le_self hδ₀_real.le)
  have hsum_δ : Summable (fun n ↦ B n * δ ^ n) :=
    hsum_δ₀.of_nonneg_of_le (fun n ↦ mul_nonneg (hB_nn n) (pow_nonneg hδ_pos.le n))
      fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hδ_le n) (hB_nn n)
  have hsum_lt_r : (∑' n, B n * δ ^ n) < r := by
    have hle : ∀ n, B n * δ ^ n ≤ (δ / (δ₀ : ℝ)) * (B n * (δ₀ : ℝ) ^ n) := fun n ↦ by
      rcases n with _ | k
      · simp [B, cauchyCoeff_zero]
      · rw [pow_succ δ k, pow_succ (δ₀ : ℝ) k, show (δ / (δ₀ : ℝ)) *
          (B (k + 1) * ((δ₀ : ℝ) ^ k * (δ₀ : ℝ))) = B (k + 1) * ((δ₀ : ℝ) ^ k * δ) by
            field_simp [hδ₀_real.ne']]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ_pos.le hδ_le k) hδ_pos.le) (hB_nn _)
    calc (∑' n, B n * δ ^ n) ≤ ∑' n, (δ / (δ₀ : ℝ)) * (B n * (δ₀ : ℝ) ^ n) :=
          hsum_δ.tsum_le_tsum hle (hsum_δ₀.mul_left _)
      _ = (δ / (δ₀ : ℝ)) * M_B := tsum_mul_left
      _ ≤ ((r * (δ₀ : ℝ) / (2 * (M_B + 1))) / (δ₀ : ℝ)) * M_B := by gcongr; exact min_le_right _ _
      _ = r * (M_B / (2 * (M_B + 1))) := by field_simp [hδ₀_real.ne']
      _ < r * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hr_pos
      _ = r := mul_one r
  let U : Set (ℂ × ℂ) := ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) r
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_ball
  have h0U : ((0 : ℂ), (0 : ℂ)) ∈ U := ⟨mem_ball_self hδ_pos, mem_ball_self hr_pos⟩
  let Z : ℂ × ℂ → E := fun q ↦ ∑' n : ℕ, q.1 ^ n • a n q.2
  have hterm_le : ∀ (n : ℕ) (q : ℂ × ℂ), q ∈ U → ‖q.1 ^ n • a n q.2‖ ≤ B n * δ ^ n := by
    intro n q hq
    have hq1 : ‖q.1‖ < δ := by simpa [mem_ball] using hq.1
    rw [norm_smul, norm_pow, mul_comm (B n)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq1.le n) (ha_le_B q.2 hq.2 n)
      (norm_nonneg _) (pow_nonneg hδ_pos.le n)
  have hZ_anOn : AnalyticOnNhd ℂ Z U :=
    ((tendstoUniformlyOn_tsum hsum_δ hterm_le).differentiableOn
      (.of_forall fun _ ↦ DifferentiableOn.fun_sum fun n _ ↦
        ((differentiable_fst.pow n).differentiableOn).smul
          ((ha_diff n).comp differentiable_snd.differentiableOn fun _ hq ↦ hq.2))
      hU_open).analyticOnNhd_of_finiteDimensional hU_open
  have hZ_init : ∀ s ∈ ball (0 : ℂ) r, Z (0, s) = 0 := fun s _ ↦ by
    dsimp [Z]
    rw [show (fun n : ℕ ↦ (0 : ℂ) ^ n • a n s) = fun _ ↦ 0 by
      ext (_ | _) <;> simp [a, cauchyCoeff_zero], tsum_zero]
  have hZ_norm : ∀ q ∈ U, ‖Z q‖ < r := fun q hq ↦ by
    have hsumm := hsum_δ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hterm_le n q hq)
    exact (norm_tsum_le_tsum_norm hsumm).trans_lt
      ((hsumm.tsum_le_tsum (fun n ↦ hterm_le n q hq) hsum_δ).trans_lt hsum_lt_r)
  refine ⟨Z, hZ_anOn (0, 0) h0U, Filter.eventually_of_mem (ball_mem_nhds 0 hr_pos) hZ_init, ?_⟩
  filter_upwards [hU_open.mem_nhds h0U] with q hq
  let s : ℂ := q.2
  have hs : s ∈ ball (0 : ℂ) r := hq.2
  let qs : FormalMultilinearSeries ℂ ℂ E := vecSeries ℂ (cauchyCoeff (p s))
  let δ_nn : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  have hqs_rad : (δ_nn : ℝ≥0∞) ≤ qs.radius := qs.le_radius_of_summable (r := δ_nn)
    ((hsum_δ.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hδ_pos.le n))
      fun n ↦ mul_le_mul_of_nonneg_right (ha_le_B s hs n) (pow_nonneg hδ_pos.le n)).congr
      fun n ↦ by rw [norm_vecSeries]; rfl)
  have hδ_enn_pos : 0 < (δ_nn : ℝ≥0∞) := ENNReal.coe_pos.mpr (by exact_mod_cast hδ_pos)
  have hqs_ball := qs.hasFPowerSeriesOnBall (hδ_enn_pos.trans_le hqs_rad)
  have hZ_eq_sum : ∀ x ∈ ball (0 : ℂ) δ, Z (x, s) = qs.sum x := fun x _ ↦ by
    dsimp [Z, FormalMultilinearSeries.sum, qs, vecSeries, a]; congr 1; ext n; simp
  have hs_lt_R₀ : (‖(s, (0 : E))‖₊ : ℝ≥0∞) < R₀ := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    have : ‖s‖ < r := by simpa [mem_ball] using hs
    have hs_lt : ‖(s, (0 : E))‖ < (ρ₀ : ℝ) := by
      simp only [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg s)]; dsimp [r] at this; linarith
    exact ((ENNReal.ofReal_lt_ofReal_iff hρ₀_real).mpr hs_lt).trans
      (by simpa [ENNReal.ofReal_coe_nnreal] using hρ₀_lt.trans_le (min_le_left _ _))
  have hPs_at : HasFPowerSeriesAt (fun z : E ↦ P (s, z)) (p s) 0 := by
    have hch := hQ₀.changeOrigin hs_lt_R₀
    simp only [Prod.mk_add_mk, zero_add] at hch
    have hshift_ball : HasFPowerSeriesOnBall (fun w : ℂ × E ↦ P ((s, 0) + w))
        (Q.changeOrigin (s, 0)) (inrL 0) (R₀ - ‖(s, (0 : E))‖₊) :=
      ⟨hch.r_le, hch.r_pos, fun {y} hy ↦ by rw [map_zero, zero_add]; exact hch.hasSum hy⟩
    simpa [p, inrL, Function.comp_def] using
      hshift_ball.hasFPowerSeriesAt.compContinuousLinearMap
  have hqs0 : qs.sum 0 = 0 := by rw [← hZ_eq_sum 0 (mem_ball_self hδ_pos), hZ_init s hs]
  have hcomp_at : HasFPowerSeriesAt (fun x : ℂ ↦ P (s, qs.sum x)) ((p s).comp qs) 0 :=
    (hqs0.symm ▸ hPs_at).comp hqs_ball.hasFPowerSeriesAt
  have hderiv_at : HasFPowerSeriesAt (deriv qs.sum)
      ((ContinuousLinearMap.apply ℂ E (1 : ℂ)).compFormalMultilinearSeries qs.derivSeries) 0 := by
    have happ := (ContinuousLinearMap.apply ℂ E (1 : ℂ)).comp_hasFPowerSeriesOnBall hqs_ball.fderiv
    have hfun : (ContinuousLinearMap.apply ℂ E (1 : ℂ)) ∘ fderiv ℂ qs.sum = deriv qs.sum := by
      ext x; simp [fderiv_eq_smul_deriv]
    rw [hfun] at happ; exact happ.hasFPowerSeriesAt
  have hseries_eq :
      (ContinuousLinearMap.apply ℂ E (1 : ℂ)).compFormalMultilinearSeries qs.derivSeries =
        (p s).comp qs := by
    ext n
    rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self
      (((ContinuousLinearMap.apply ℂ E (1 : ℂ)).compFormalMultilinearSeries qs.derivSeries) n),
      ← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (((p s).comp qs) n)]
    congr 1
    simp only [ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply, qs.derivSeries_apply_diag n 1]
    rw [show qs (n + 1) (fun _ ↦ (1 : ℂ)) = cauchyCoeff (p s) (n + 1) from
      vecSeries_apply_ones ℂ (cauchyCoeff (p s)) (n + 1)]
    exact congrArg (ContinuousMultilinearMap.mkPiRing ℂ (Fin n))
      (nat_smul_cauchyCoeff_succ (p s) n)
  have hev_0 : deriv (fun x ↦ Z (x, s)) =ᶠ[𝓝 (0 : ℂ)] fun x ↦ P (s, Z (x, s)) := by
    rw [hseries_eq] at hderiv_at
    obtain ⟨rd, hrd⟩ := hderiv_at; obtain ⟨rc, hrc⟩ := hcomp_at
    have hZ_ev : (fun x ↦ Z (x, s)) =ᶠ[𝓝 (0 : ℂ)] qs.sum :=
      Filter.eventually_of_mem (ball_mem_nhds 0 hδ_pos) hZ_eq_sum
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) (lt_min hrd.r_pos hrc.r_pos),
      hZ_ev, hZ_ev.deriv] with x hx hxZ hxd
    have hd_sum : HasSum (fun n ↦ ((p s).comp qs) n (fun _ ↦ x)) (deriv qs.sum x) := by
      simpa using hrd.hasSum (Metric.eball_subset_eball (min_le_left _ _) hx)
    have hc_sum : HasSum (fun n ↦ ((p s).comp qs) n (fun _ ↦ x)) (P (s, qs.sum x)) := by
      simpa using hrc.hasSum (Metric.eball_subset_eball (min_le_right _ _) hx)
    rw [hxd, hxZ]; exact hd_sum.unique hc_sum
  have hLHS_an : AnalyticOnNhd ℂ (fun x ↦ deriv (fun u ↦ Z (u, s)) x) (ball 0 δ) := fun x hx ↦
    analyticAt_deriv_param
      ((hZ_anOn (x, s) ⟨hx, hs⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have hRHS_an : AnalyticOnNhd ℂ (fun x ↦ P (s, Z (x, s))) (ball 0 δ) := fun x hx ↦ by
    have hmem_e : (s, Z (x, s)) ∈ Metric.eball (0 : ℂ × E) R₀ := by
      rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      have hs_n : ‖s‖ < r := by simpa [mem_ball] using hs
      have hmax : max ‖s‖ ‖Z (x, s)‖ < r := max_lt hs_n (hZ_norm (x, s) ⟨hx, hs⟩)
      have hnorm : ‖(s, Z (x, s))‖ < (ρ₀ : ℝ) := by
        dsimp [r] at hmax; simp only [Prod.norm_def]; linarith
      exact ((ENNReal.ofReal_lt_ofReal_iff hρ₀_real).mpr hnorm).trans
        (by simpa [ENNReal.ofReal_coe_nnreal] using hρ₀_lt.trans_le (min_le_left _ _))
    exact (hQ₀.analyticOnNhd _ hmem_e).comp_of_eq
      (analyticAt_const.prod
        ((hZ_anOn (x, s) ⟨hx, hs⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)) rfl
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an (convex_ball 0 δ).isPreconnected
    (mem_ball_self hδ_pos) hev_0 hq.1

end ParametricODE

end PDE
