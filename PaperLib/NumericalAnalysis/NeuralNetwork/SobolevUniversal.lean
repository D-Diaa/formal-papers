/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import PaperLib.NumericalAnalysis.NeuralNetwork.SmoothApproximation
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.RingTheory.MvPolynomial.Polarization

/-!
# Hornik's $C^k(K)$ and $W^{k,2}(\Omega)$ Universal Approximation Theorems

This module establishes Hornik's (1991) universal approximation theorems in $C^k(K)$ and
Hilbert--Sobolev spaces $H^k(\Omega) = W^{k,2}(\Omega)$ for single-hidden-layer feedforward
artificial neural networks (`NeuralNetwork.ANN.singleHiddenLayer`) with arbitrary $C^k(\mathbb{R})$
non-polynomial activation functions (`¬ NeuralNetwork.IsPolynomialFun σ`):

1. **Hornik's $C^k(K)$ approximation (`exists_singleHiddenLayer_contDiff_approx_compact`,
   `exists_singleHiddenLayer_contDiff_approx_closedBall`)**:
   combines smooth bump mollification (`ContDiffBump.normed volume ⋆ σ`), Lagrange interpolation
   showing nonvanishing $m$-th derivatives of mollifications, $C^k$ Riemann-sum approximation of
   mollifications by translates of $\sigma$, and the multivariate $C^k$ Weierstrass and
   ridge-power synthesis theorems from
   `PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis`.
2. **Hornik's $H^k(\Omega)$ Sobolev approximation (`exists_singleHiddenLayer_sobolev_approx`)**:
   transports `u : Wkp volume Ω 2 k` on any bounded Lipschitz domain `Ω` via
   `TauCeti.PDE.euclideanSplitEquiv` and `TauCeti.PDE.wkpCompLIE` to approximate `u` by a smooth
   test function, transfers $C^k$ network approximation into $W^{k,2}(\Omega)$, specializes to
   `Real.tanh` and `Real.sigmoid`, and gives a nonzero witness on `TauCeti.PDE.unitSquareDomain`.

## Main declarations

* `NeuralNetwork.exists_singleHiddenLayer_contDiff_approx_compact`,
  `NeuralNetwork.exists_singleHiddenLayer_contDiff_approx_closedBall`.
* `NeuralNetwork.exists_singleHiddenLayer_sobolev_approx`,
  `NeuralNetwork.exists_singleHiddenLayer_tanh_sobolev_approx`,
  `NeuralNetwork.exists_singleHiddenLayer_sigmoid_sobolev_approx`,
  `NeuralNetwork.isBoundedLipschitzDomain_unitSquareDomain`,
  `NeuralNetwork.exists_unitSquareDomain_h1_witness`.

## References

* K. Hornik, *Approximation capabilities of multilayer feedforward networks*,
  Neural Networks 4 (1991), 251–257.
* A. Pinkus, *Approximation theory of the MLP model in neural networks*,
  Acta Numerica 8 (1999), 143–195.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff Convolution InnerProductSpace Interval Matrix

namespace NeuralNetwork

private lemma not_isPolynomialFun_tanh : ¬ IsPolynomialFun Real.tanh := by
  rw [isPolynomialFun_iff]
  rintro ⟨p, hp⟩
  exact not_exists_polynomial_eval_tanh ⟨p, fun t ↦ (hp t).symm⟩

private lemma not_isPolynomialFun_sigmoid : ¬ IsPolynomialFun Real.sigmoid := by
  rw [isPolynomialFun_iff]
  rintro ⟨p, hp⟩
  exact not_exists_polynomial_eval_sigmoid ⟨p, fun t ↦ (hp t).symm⟩

/-! ### 1. $C^k$ Mollification Lift for Non-Polynomial Activations -/

section HornikCk

private lemma cdOfTop {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) {n : ℕ∞} :
    ContDiff ℝ (n : WithTop ℕ∞) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)

private noncomputable def stdBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]

private noncomputable def mollify (n : ℕ) (σ : ℝ → ℝ) : ℝ → ℝ :=
  ((stdBump n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] σ

private lemma contDiff_mollify (n : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ) :
    ContDiff ℝ ∞ (mollify n σ) :=
  (stdBump n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (stdBump n).contDiff_normed hσ.locallyIntegrable

private lemma tendsto_mollify {σ : ℝ → ℝ} (hσ : Continuous σ) (x : ℝ) :
    Tendsto (fun n ↦ mollify n σ x) atTop (𝓝 (σ x)) := by
  have hrOut : Tendsto (fun n ↦ (stdBump n).rOut) atTop (𝓝 0) := by
    simpa [stdBump, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact ContDiffBump.convolution_tendsto_right_of_continuous hrOut hσ x

private lemma mollify_eq_intervalIntegral (n : ℕ) (σ : ℝ → ℝ) :
    mollify n σ = fun u ↦ ∫ y in (-1 : ℝ)..1, ((stdBump n).normed volume y) * σ (u - y) :=
  funext fun u ↦ by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have hsupp : t ∉ Function.support ((stdBump n).normed volume) := by
      rw [(stdBump n).support_normed_eq, mem_ball, dist_zero_right, Real.norm_eq_abs]
      have hrOut : (stdBump n).rOut ≤ 1 := by
        dsimp [stdBump]
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      intro hlt
      have habs : |t| < 1 := hlt.trans_le hrOut
      exact ht ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
    rw [Function.notMem_support.mp hsupp, zero_mul]

private lemma exists_poly_natDegree_le_of_iteratedDeriv_eq_zero {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {m : ℕ} (hm : ∀ x : ℝ, iteratedDeriv m ρ x = 0) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ x : ℝ, p.eval x = ρ x := by
  cases m with
  | zero =>
    refine ⟨0, by simp, fun x ↦ ?_⟩
    simpa [iteratedDeriv_zero] using (hm x).symm
  | succ n =>
    let P : Polynomial ℝ := ∑ i ∈ Finset.range (n + 1),
      Polynomial.C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i ρ 0) * Polynomial.X ^ i
    refine ⟨P, ?_, fun t ↦ ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      exact (Finset.mem_range.mp hi).le
    · have hev : P.eval t = ∑ i ∈ Finset.range (n + 1),
          (i.factorial : ℝ)⁻¹ * iteratedDeriv i ρ 0 * t ^ i := by
        change Polynomial.evalRingHom t P = _
        simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
      rw [hev]
      rcases eq_or_ne (0 : ℝ) t with rfl | ht
      · rw [Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [zero_pow hi])
          (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]
        simp [iteratedDeriv_zero]
      · obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht
          (cdOfTop (n := (n + 1 : ℕ)) hρ).contDiffOn
        rw [hm x', zero_mul, zero_div, sub_eq_zero, taylor_within_apply] at hx'
        rw [hx']
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
          (cdOfTop (n := (i : ℕ)) hρ).contDiffAt left_mem_uIcc]
        simp [smul_eq_mul]; ring

private lemma exists_mollify_iteratedDeriv_ne_zero {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hnotpoly : ¬ IsPolynomialFun σ) (m : ℕ) :
    ∃ (n : ℕ) (b : ℝ), iteratedDeriv m (mollify n σ) b ≠ 0 := by
  by_contra! hall
  have hpoly_n : ∀ n : ℕ, ∃ p : Polynomial ℝ,
      p.natDegree ≤ m ∧ ∀ x : ℝ, p.eval x = mollify n σ x := fun n ↦
    exists_poly_natDegree_le_of_iteratedDeriv_eq_zero (contDiff_mollify n hσ) (hall n)
  choose p hp_deg hp_eq using hpoly_n
  let s : Finset ℕ := Finset.range (m + 1)
  let v : ℕ → ℝ := Nat.cast
  have hvs : Set.InjOn v s := Nat.cast_injective.injOn
  let P : Polynomial ℝ := Lagrange.interpolate s v (fun k ↦ σ (v k))
  have hlim : ∀ x : ℝ, Tendsto (fun n ↦ (p n).eval x) atTop (𝓝 (P.eval x)) := by
    intro x
    have hp_interp : ∀ n : ℕ, (p n).eval x =
        ∑ k ∈ s, mollify n σ (v k) * (Lagrange.basis s v k).eval x := fun n ↦ by
      have hdeg_lt : (p n).degree < s.card := by
        rw [Finset.card_range]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hp_deg n)))
      rw [Lagrange.eq_interpolate hvs hdeg_lt, Lagrange.interpolate_apply,
        Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, hp_eq n (v k)]
    simp_rw [hp_interp]
    dsimp only [P]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    have hsum_tendsto : ∀ u : Finset ℕ, Tendsto
        (fun n ↦ ∑ k ∈ u, mollify n σ (v k) * (Lagrange.basis s v k).eval x) atTop
        (𝓝 (∑ i ∈ u, (Polynomial.C (σ (v i)) * Lagrange.basis s v i).eval x)) := fun u ↦ by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        refine Tendsto.add ?_ ih
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        exact (tendsto_mollify hσ (v a)).mul tendsto_const_nhds
    exact hsum_tendsto s
  refine hnotpoly ((isPolynomialFun_iff σ).mpr ⟨P, fun x ↦ ?_⟩)
  have hlim' : Tendsto (fun n ↦ (p n).eval x) atTop (𝓝 (σ x)) := by
    simpa [hp_eq] using tendsto_mollify hσ x
  exact tendsto_nhds_unique (hlim x) hlim'

private lemma abs_intervalIntegral_lt_mul {a b C : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hbound : ∀ x ∈ Icc a b, |f x| < C) :
    |∫ x in a..b, f x| < C * (b - a) := by
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont.abs
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := |f xm|)
    (f := f) fun x hx ↦ by
      simpa [Real.norm_eq_abs] using
        hmax ⟨(uIoc_of_le hab.le ▸ hx).1.le, (uIoc_of_le hab.le ▸ hx).2⟩
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hint
  exact hint.trans_lt (mul_lt_mul_of_pos_right (hbound xm hxm) (sub_pos.mpr hab))

private lemma iteratedDeriv_intervalIntegral_eq {a b : ℝ} {k : ℕ} {G : ℝ → ℝ → ℝ}
    (hG : ∀ s, ContDiff ℝ (k : ℕ∞) (G s))
    (hcont : ∀ j ≤ k, Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2))
    {j : ℕ} (hj : j ≤ k) (t : ℝ) :
    iteratedDeriv j (fun u ↦ ∫ s in a..b, G s u) t = ∫ s in a..b, iteratedDeriv j (G s) t := by
  induction j generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv j (fun u ↦ ∫ s in a..b, G s u) =
      fun u ↦ ∫ s in a..b, iteratedDeriv j (G s) u from funext fun u ↦ ih (by omega) u]
    obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_closedBall t 1)).exists_bound_of_continuousOn
      (hcont (j + 1) hj).continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u s ↦ iteratedDeriv j (G s) u) (F' := fun u s ↦ iteratedDeriv (j + 1) (G s) u)
      (ball_mem_nhds t one_pos)
      (Eventually.of_forall fun _ ↦
        ((hcont j (by omega)).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (((hcont j (by omega)).comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
      (((hcont (j + 1) hj).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun s hs u hu ↦
        hC (s, u) ⟨uIoc_subset_uIcc hs, ball_subset_closedBall hu⟩) intervalIntegrable_const
      (Eventually.of_forall fun s _ u _ ↦ by
        rw [iteratedDeriv_succ]
        have hGs : ContDiff ℝ (j + 1 : ℕ) (G s) := (hG s).of_le (by exact_mod_cast hj)
        exact (hGs.differentiable_iteratedDeriv j
          (by exact_mod_cast Nat.lt_succ_self j) u).hasDerivAt)).2.deriv

private lemma exists_common_delta_uniformContinuousOn {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {k : ℕ} (F : ℕ → X → Y)
    (hF : ∀ j ≤ k, ContinuousOn (F j) K) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j ≤ k, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (F j x) (F j y) < η := by
  choose d hd hdb using fun j : Fin (k + 1) ↦ Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (hF j.1 (Nat.lt_succ_iff.mp j.2))) η hη
  exact ⟨Finset.univ.inf' Finset.univ_nonempty d,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hd j, fun j hj x hx y hy hxy ↦
      hdb ⟨j, Nat.lt_succ_of_le hj⟩ x hx y hy (hxy.trans_le (Finset.inf'_le d (Finset.mem_univ _)))⟩

private lemma exists_riemann_approx_mollify_iteratedDeriv {k : ℕ} (n : ℕ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c s : Fin M → ℝ), ∀ j ≤ k, ∀ t ∈ Icc (-R) R,
      |iteratedDeriv j (fun u ↦ (∑ i : Fin M, c i * σ (u - s i)) - mollify n σ u) t| < ε := by
  let φ : ℝ → ℝ := (stdBump n).normed volume
  have hφ : Continuous φ := ((stdBump n).contDiff_normed (n := (0 : ℕ∞))).continuous
  have hρ_cd : ContDiff ℝ (k : ℕ∞) (mollify n σ) := cdOfTop (contDiff_mollify n hσ.continuous)
  have hρ_eq : mollify n σ = fun u ↦ ∫ y in (-1 : ℝ)..1, φ y * σ (u - y) :=
    mollify_eq_intervalIntegral n σ
  let G : ℝ → ℝ → ℝ := fun y u ↦ φ y * σ (u - y)
  have hGcd (y : ℝ) : ContDiff ℝ (k : ℕ∞) (G y) :=
    contDiff_const.mul (hσ.comp (contDiff_id.sub contDiff_const))
  have hGderiv (j : ℕ) (y u : ℝ) : iteratedDeriv j (G y) u = φ y * iteratedDeriv j σ (u - y) := by
    rw [show G y = fun x ↦ φ y * σ (x - y) from rfl, iteratedDeriv_const_mul_field (φ y),
      iteratedDeriv_comp_sub_const]
  have hGcont (j : ℕ) (hj : j ≤ k) : Continuous fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2 := by
    rw [show (fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2) = fun p ↦
        φ p.1 * iteratedDeriv j σ (p.2 - p.1) from funext fun p ↦ hGderiv j p.1 p.2]
    exact (hφ.comp continuous_fst).mul ((hσ.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp
      (continuous_snd.sub continuous_fst))
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-max R 0) (max R 0)
  obtain ⟨δ, hδpos, hδ⟩ := exists_common_delta_uniformContinuousOn (K := K)
    (isCompact_Icc.prod isCompact_Icc) (fun j (p : ℝ × ℝ) ↦ iteratedDeriv j (G p.1) p.2)
    (fun j hj ↦ (hGcont j hj).continuousOn) (by positivity : 0 < ε / 2)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / δ)
  let M := M₀ + 1
  let h : ℝ := 2 / (M : ℝ)
  have hMpos : 0 < M := Nat.succ_pos M₀
  have hhpos : 0 < h := by positivity
  have hhlt : h < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hMpos)).mpr
    (by linarith [(div_lt_iff₀ hδpos).mp (hM₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self M₀)))])
  let pt (i : ℕ) : ℝ := -1 + (i : ℝ) * h
  have hpt_sub (i : ℕ) : pt (i + 1) - pt i = h := by simp [pt, Nat.cast_add]; ring
  have hptM : pt M = 1 := by simp only [pt, h]; field_simp [Nat.cast_ne_zero.mpr hMpos.ne']; ring
  refine ⟨M, fun i ↦ h * φ (pt i.1), fun i ↦ pt i.1, fun j hj t ht ↦ ?_⟩
  have ht' : t ∈ Icc (-max R 0) (max R 0) :=
    ⟨by linarith [ht.1, le_max_left R 0], ht.2.trans (le_max_left R 0)⟩
  have hcd_i (i : Fin M) : ContDiffAt ℝ j (fun u ↦ h * φ (pt i.1) * σ (u - pt i.1)) t :=
    contDiffAt_const.mul ((hσ.comp (contDiff_id.sub contDiff_const)).of_le
      (by exact_mod_cast hj)).contDiffAt
  have hint_g (a b : ℝ) : IntervalIntegrable (fun y ↦ iteratedDeriv j (G y) t) volume a b :=
    ((hGcont j hj).comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  have hsub : iteratedDeriv j (fun u ↦ (∑ i : Fin M, h * φ (pt i.1) * σ (u - pt i.1)) -
        mollify n σ u) t = ∑ i : Fin M, ∫ y in pt i.1..pt (i.1 + 1),
        (iteratedDeriv j (G (pt i.1)) t - iteratedDeriv j (G y) t) := by
    rw [iteratedDeriv_fun_sub (ContDiffAt.sum fun i _ ↦ hcd_i i)
      (hρ_cd.of_le (by exact_mod_cast hj)).contDiffAt, hρ_eq,
      iteratedDeriv_intervalIntegral_eq hGcd hGcont hj t, iteratedDeriv_fun_sum fun i _ ↦ hcd_i i]
    have hsp : ∫ y in (-1 : ℝ)..1, iteratedDeriv j (G y) t =
        ∑ i : Fin M, ∫ y in pt i.1..pt (i.1 + 1), iteratedDeriv j (G y) t := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in pt i..pt (i + 1), iteratedDeriv j (G y) t),
        intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦ hint_g _ _]
      simp [pt, hptM]
    rw [hsp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const,
      intervalIntegral.integral_sub intervalIntegrable_const (hint_g _ _),
      intervalIntegral.integral_const, smul_eq_mul, hpt_sub, hGderiv j (pt i.1) t]
    ring
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ i : Fin M, |∫ y in pt i.1..pt (i.1 + 1),
          (iteratedDeriv j (G (pt i.1)) t - iteratedDeriv j (G y) t)|
      < ∑ _i : Fin M, (ε / 2) * h := Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hMpos⟩⟩) fun i _ ↦ by
        have hlt_pt : pt i.1 < pt (i.1 + 1) := by linarith [hpt_sub i.1]
        have hmem {u : ℝ} (h1 : pt i.1 ≤ u) (h2 : u ≤ pt (i.1 + 1)) : (u, t) ∈ K := by
          have hiM : (i.1 + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast i.2
          have : -1 ≤ pt i.1 := by simp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
          have : -1 + (M : ℝ) * h = 1 := by simpa [pt] using hptM
          have : pt (i.1 + 1) = -1 + (i.1 + 1 : ℝ) * h := by simp [pt]
          exact ⟨⟨by linarith, by nlinarith⟩, ht'⟩
        have hlt_i := abs_intervalIntegral_lt_mul hlt_pt (continuous_const.sub ((hGcont j hj).comp
          (continuous_id.prodMk continuous_const))).continuousOn fun y hy ↦ by
            have hd : dist (pt i.1, t) (y, t) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
              exact (abs_le.mpr ⟨by linarith [hy.2, hpt_sub i.1], by linarith [hy.1]⟩).trans_lt hhlt
            simpa [Real.dist_eq] using
              hδ j hj (pt i.1, t) (hmem le_rfl hlt_pt.le) (y, t) (hmem hy.1 hy.2) hd
        rwa [hpt_sub i.1] at hlt_i
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
        field_simp [Nat.cast_ne_zero.mpr hMpos.ne']

private lemma ridge_approx_transfer {d k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f)
    {K : Set (EuclideanSpace ℝ (Fin d))} (w : EuclideanSpace ℝ (Fin d)) (b R ε : ℝ)
    (hR : ∀ x ∈ K, ⟪w, x⟫_ℝ + b ∈ Icc (-R) R)
    (h1 : ∀ j ≤ k, ∀ t ∈ Icc (-R) R, |iteratedDeriv j f t| < ε / (max 1 ‖w‖) ^ k) :
    ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ f (⟪w, y⟫_ℝ + b)) x‖ < ε := by
  set Cw : ℝ := (max 1 ‖w‖) ^ k
  have hCw : 0 < Cw := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖w‖)) k
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ w
  have hL : ‖L‖ ≤ ‖w‖ := (ContinuousLinearMap.opNorm_le_iff (norm_nonneg w)).mpr fun y ↦ by
    simpa [L, Real.norm_eq_abs] using abs_real_inner_le_norm w y
  intro j hj x hx
  have hcomp := L.norm_iteratedFDeriv_comp_right_le (f := fun t ↦ f (t + b))
    (hf.comp (contDiff_id.add contDiff_const)) x (by exact_mod_cast hj)
  have hnm : iteratedDeriv j (fun t ↦ f (t + b)) (L x) = iteratedDeriv j f (⟪w, x⟫_ℝ + b) := by
    simp [L, iteratedDeriv_comp_add_const]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, hnm] at hcomp
  have hpow : ‖L‖ ^ j ≤ Cw := (pow_le_pow_left₀ (norm_nonneg L) hL j).trans
    ((pow_le_pow_left₀ (norm_nonneg w) (le_max_right 1 ‖w‖) j).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖w‖) hj))
  calc ‖iteratedFDeriv ℝ j (fun y ↦ f (⟪w, y⟫_ℝ + b)) x‖
      ≤ |iteratedDeriv j f (⟪w, x⟫_ℝ + b)| * ‖L‖ ^ j := hcomp
    _ ≤ |iteratedDeriv j f (⟪w, x⟫_ℝ + b)| * Cw := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ < (ε / Cw) * Cw := mul_lt_mul_of_pos_right (h1 j hj _ (hR x hx)) hCw
    _ = ε := div_mul_cancel₀ ε hCw.ne'

private lemma compact_inner_add_bound {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ⟪w, x⟫_ℝ + b ∈ Icc (-R) R := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    ((continuous_const.inner continuous_id).add continuous_const : Continuous
      fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b).continuousOn
  exact ⟨max R 0, le_max_right _ _, fun x hx ↦
    abs_le.mp (by simpa [Real.norm_eq_abs] using (hR x hx).trans (le_max_left R 0))⟩

private lemma exists_mem_hypothesisSpace_approx_span {d k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ)
    {S : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (hS_cd : ∀ f ∈ S, ContDiff ℝ (k : ℕ∞) f)
    (hS_approx : ∀ f ∈ S, ∀ ε > 0, ∃ g ∈ ShallowNetwork.hypothesisSpace d σ,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ g y - f y) x‖ < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ Submodule.span ℝ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ShallowNetwork.hypothesisSpace d σ,
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ g y - f y) x‖ < ε := by
  have hmem_cd : ∀ {u}, u ∈ Submodule.span ℝ S → ContDiff ℝ (k : ℕ∞) u := fun hu ↦ by
    induction hu using Submodule.span_induction with
    | mem v hv => exact hS_cd v hv
    | zero => exact contDiff_const
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | smul _ _ _ ih => exact contDiff_const.mul ih
  have hhyp_cd : ∀ {g}, g ∈ ShallowNetwork.hypothesisSpace d σ → ContDiff ℝ (k : ℕ∞) g :=
    fun hg ↦ by
      obtain ⟨N, P, rfl⟩ := ShallowNetwork.mem_hypothesisSpace_iff_exists_params.mp hg
      exact ShallowNetwork.contDiff_eval hσ P
  induction hf using Submodule.span_induction generalizing ε with
  | mem v hv => exact hS_approx v hv ε hε
  | zero =>
    refine ⟨0, zero_mem _, fun j _ x _ ↦ ?_⟩
    change ‖iteratedFDeriv ℝ j (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) - (0 : ℝ)) x‖ < ε
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) - (0 : ℝ)) = fun _ ↦ 0 from
      funext fun _ ↦ sub_self 0, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact hε
  | add v₁ v₂ hv₁ hv₂ ih₁ ih₂ =>
    obtain ⟨g₁, hg₁, h1⟩ := ih₁ (half_pos hε)
    obtain ⟨g₂, hg₂, h2⟩ := ih₂ (half_pos hε)
    refine ⟨g₁ + g₂, add_mem hg₁ hg₂, fun j hj x hx ↦ ?_⟩
    rw [show (fun y ↦ (g₁ + g₂) y - (v₁ + v₂) y) = (fun y ↦ g₁ y - v₁ y) + (fun y ↦ g₂ y - v₂ y)
        from funext fun _ ↦ by simp; ring,
      iteratedFDeriv_add_apply
        (((hhyp_cd hg₁).sub (hmem_cd hv₁)).of_le (by exact_mod_cast hj)).contDiffAt
        (((hhyp_cd hg₂).sub (hmem_cd hv₂)).of_le (by exact_mod_cast hj)).contDiffAt]
    exact (norm_add_le _ _).trans_lt (by linarith [h1 j hj x hx, h2 j hj x hx])
  | smul c v hv ih =>
    have hcden : 0 < |c| + 1 := by positivity
    obtain ⟨g, hg, h1⟩ := ih (div_pos hε hcden)
    refine ⟨c • g, Submodule.smul_mem _ c hg, fun j hj x hx ↦ ?_⟩
    rw [show (fun y ↦ (c • g) y - (c • v) y) = c • (fun y ↦ g y - v y) from
        funext fun _ ↦ by simp [smul_eq_mul]; ring,
      iteratedFDeriv_const_smul_apply
        (((hhyp_cd hg).sub (hmem_cd hv)).of_le (by exact_mod_cast hj)).contDiffAt,
      norm_smul, Real.norm_eq_abs]
    calc |c| * ‖iteratedFDeriv ℝ j (fun y ↦ g y - v y) x‖
        ≤ |c| * (ε / (|c| + 1)) := mul_le_mul_of_nonneg_left (h1 j hj x hx).le (abs_nonneg c)
      _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_right (lt_add_one |c|) (div_pos hε hcden)
      _ = ε := mul_div_cancel₀ ε hcden.ne'

private lemma mvPoly_mem_span_ridgePowers {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) ∈
      Submodule.span ℝ {f : EuclideanSpace ℝ (Fin d) → ℝ |
        ∃ (w : EuclideanSpace ℝ (Fin d)) (m : ℕ), f = fun x ↦ ⟪w, x⟫_ℝ ^ m} := by
  let ev : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
    { toFun := fun q x ↦ MvPolynomial.eval x.ofLp q
      map_add' := fun q₁ q₂ ↦ funext fun _ ↦ map_add _ q₁ q₂
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  change ev p ∈ _
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  have hdense : ∀ q : MvPolynomial (Fin d) ℝ,
      (∀ x ∈ (Set.univ : Set (Fin d → ℝ)), MvPolynomial.eval x q = 0) → q = 0 :=
    fun q hq ↦ MvPolynomial.funext fun x ↦ by simpa using hq x (mem_univ x)
  have hmem : MvPolynomial.homogeneousComponent m p ∈ Submodule.span ℝ
      ((fun v : Fin d → ℝ ↦ (∑ i : Fin d, v i • MvPolynomial.X i) ^ m) '' Set.univ) := by
    rw [TauCeti.MvPolynomial.span_sum_smul_X_pow_eq_homogeneousSubmodule Set.univ hdense m]
    exact MvPolynomial.homogeneousComponent_isHomogeneous m p
  have hmap := Submodule.mem_map_of_mem (f := ev) hmem
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
  refine ⟨WithLp.toLp 2 v, m, funext fun x ↦ ?_⟩
  change MvPolynomial.eval x.ofLp ((∑ i : Fin d, v i • MvPolynomial.X i) ^ m) = _
  rw [map_pow, map_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, mul_comm]

private lemma contDiff_mvPoly {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ a))
  | add _ _ h1 h2 => simpa [map_add] using h1.add h2
  | mul_X _ i ih =>
    simpa [map_mul, MvPolynomial.eval_X] using ih.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_not_polynomial {d k : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (hσ_np : ¬ IsPolynomialFun σ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (w : EuclideanSpace ℝ (Fin d)) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : ShallowNetwork.Params d N),
      ∀ j ≤ k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y ↦ ShallowNetwork.eval σ P y - ⟪w, y⟫_ℝ ^ m) x‖ < ε := by
  obtain ⟨n, b, hb⟩ := exists_mollify_iteratedDeriv_ne_zero hσ.continuous hσ_np m
  let ρ : ℝ → ℝ := mollify n σ
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_mollify n hσ.continuous
  obtain ⟨N₁, P₁, hP₁⟩ :=
    ShallowNetwork.exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_iteratedDeriv_ne_zero
      hρ_cd ⟨b, hb⟩ k hK w (half_pos hε)
  have hS_approx : ∀ g ∈ {g | ∃ (v : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        g = ShallowNetwork.ridgeAtom ρ v c},
      ∀ η > 0, ∃ u ∈ ShallowNetwork.hypothesisSpace d σ,
        ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ u y - g y) x‖ < η := by
    rintro _ ⟨v, c, rfl⟩ η hη
    obtain ⟨R, _, hR⟩ := compact_inner_add_bound hK v c
    obtain ⟨M, coeff, shift, hM⟩ := exists_riemann_approx_mollify_iteratedDeriv n hσ R
      (div_pos hη (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖v‖)) k))
    let Q : ShallowNetwork.Params d M := ⟨coeff, fun _ ↦ v, fun i ↦ c - shift i⟩
    refine ⟨ShallowNetwork.eval σ Q, ShallowNetwork.eval_mem_hypothesisSpace σ Q,
      fun j hj x hx ↦ ?_⟩
    have hdiff_cd : ContDiff ℝ (k : ℕ∞) (fun u ↦ (∑ i : Fin M, coeff i * σ (u - shift i)) - ρ u) :=
      (ContDiff.sum fun i _ ↦ contDiff_const.mul (hσ.comp (contDiff_id.sub contDiff_const))).sub
        (cdOfTop hρ_cd)
    have heq : (fun y ↦ ShallowNetwork.eval σ Q y - ShallowNetwork.ridgeAtom ρ v c y) =
        fun y ↦ (fun u ↦ (∑ i : Fin M, coeff i * σ (u - shift i)) - ρ u) (⟪v, y⟫_ℝ + c) :=
      funext fun y ↦ by
        simp only [ShallowNetwork.eval_def, ShallowNetwork.ridgeAtom_def, Q]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
    rw [heq]
    exact ridge_approx_transfer hdiff_cd v c R η hR hM j hj x hx
  have hmem : ShallowNetwork.eval ρ P₁ ∈ Submodule.span ℝ
      {g | ∃ (v : EuclideanSpace ℝ (Fin d)) (c : ℝ), g = ShallowNetwork.ridgeAtom ρ v c} := by
    rw [← ShallowNetwork.hypothesisSpace_def]
    exact ShallowNetwork.eval_mem_hypothesisSpace ρ P₁
  obtain ⟨u, hu, happrox⟩ := exists_mem_hypothesisSpace_approx_span hσ
    (by rintro _ ⟨v, c, rfl⟩; exact cdOfTop (ShallowNetwork.contDiff_ridgeAtom hρ_cd v c))
    hS_approx hmem (half_pos hε)
  obtain ⟨N, P, rfl⟩ := ShallowNetwork.mem_hypothesisSpace_iff_exists_params.mp hu
  refine ⟨N, P, fun j hj x hx ↦ ?_⟩
  have hfg : ContDiffAt ℝ j (fun y ↦ ShallowNetwork.eval σ P y - ShallowNetwork.eval ρ P₁ y) x :=
    (((ShallowNetwork.contDiff_eval hσ P).sub
      (cdOfTop (ShallowNetwork.contDiff_eval hρ_cd P₁))).of_le (by exact_mod_cast hj)).contDiffAt
  have hgh : ContDiffAt ℝ j (fun y ↦ ShallowNetwork.eval ρ P₁ y - ⟪w, y⟫_ℝ ^ m) x :=
    (cdOfTop ((ShallowNetwork.contDiff_eval hρ_cd P₁).sub
      ((contDiff_const.inner ℝ contDiff_id).pow m))).contDiffAt
  rw [show (fun y ↦ ShallowNetwork.eval σ P y - ⟪w, y⟫_ℝ ^ m) =
      (fun y ↦ ShallowNetwork.eval σ P y - ShallowNetwork.eval ρ P₁ y) +
      (fun y ↦ ShallowNetwork.eval ρ P₁ y - ⟪w, y⟫_ℝ ^ m) from
        funext fun _ ↦ by simp only [Pi.add_apply]; ring,
    iteratedFDeriv_add_apply hfg hgh]
  exact (norm_add_le _ _).trans_lt (by linarith [happrox j hj x hx, hP₁ j hj x hx])

private lemma singleHiddenLayer_realizeEuclidScalar_eq_shallowEval {d N : ℕ}
    (P : ShallowNetwork.Params d N) (σ : ℝ → ℝ) :
    (ANN.singleHiddenLayer (Matrix.of fun i j ↦ (P.dirs i).ofLp j) P.biases P.weights 0
      ).realizeEuclidScalar σ (d := d) rfl rfl = ShallowNetwork.eval σ P := by
  ext x
  erw [ANN.realizeEuclidScalar_singleHiddenLayer]
  rw [ShallowNetwork.eval_def, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ShallowNetwork.ridgeAtom_def]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Hornik's $C^k(K)$ Universal Approximation Theorem**: for any `d, k : ℕ`, any compact set
`K ⊆ EuclideanSpace ℝ (Fin d)`, any `ε > 0`, any $C^k$ function `f : EuclideanSpace ℝ (Fin d) → ℝ`,
and any $C^k$ non-polynomial activation `σ : ℝ → ℝ` (`ContDiff ℝ (k : ℕ∞) σ`,
`¬ IsPolynomialFun σ`), there exists a single-hidden-layer network `ANN.singleHiddenLayer`
whose realization approximates `f` and all its Fréchet derivatives up to order `k` within `ε`
uniformly on `K`. -/
theorem exists_singleHiddenLayer_contDiff_approx_compact {d k : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f)
    {σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ (k : ℕ∞) σ) (hσ_np : ¬ IsPolynomialFun σ) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ j ≤ k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j
            ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ (d := d) rfl rfl) x -
          iteratedFDeriv ℝ j f x‖ < ε := by
  obtain ⟨p, hp⟩ := ShallowNetwork.exists_mvPolynomial_iteratedFDeriv_sub_lt hK hf (half_pos hε)
  obtain ⟨g, hg, happrox⟩ := exists_mem_hypothesisSpace_approx_span hσ_cd
    (by rintro _ ⟨w, m, rfl⟩; exact cdOfTop ((contDiff_const.inner ℝ contDiff_id).pow m))
    (by rintro _ ⟨w, m, rfl⟩ η hη
        obtain ⟨N, P, hP⟩ := exists_eval_iteratedFDeriv_sub_inner_pow_lt_of_not_polynomial
          hσ_cd hσ_np hK w m hη
        exact ⟨ShallowNetwork.eval σ P, ShallowNetwork.eval_mem_hypothesisSpace σ P, hP⟩)
    (mvPoly_mem_span_ridgePowers p) (half_pos hε)
  obtain ⟨N, P, rfl⟩ := ShallowNetwork.mem_hypothesisSpace_iff_exists_params.mp hg
  refine ⟨N, Matrix.of (fun i j ↦ (P.dirs i).ofLp j), P.biases, P.weights, 0, fun j hj x hx ↦ ?_⟩
  rw [singleHiddenLayer_realizeEuclidScalar_eq_shallowEval]
  have hnet_cd : ContDiffAt ℝ j (ShallowNetwork.eval σ P) x :=
    ((ShallowNetwork.contDiff_eval hσ_cd P).of_le (by exact_mod_cast hj)).contDiffAt
  have hp_cd : ContDiffAt ℝ j (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp p) x :=
    (cdOfTop (contDiff_mvPoly p)).contDiffAt
  have hf_cd : ContDiffAt ℝ j f x := (hf.of_le (by exact_mod_cast hj)).contDiffAt
  have h1 : ‖iteratedFDeriv ℝ j (ShallowNetwork.eval σ P) x -
      iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp p) x‖ <
      ε / 2 := by
    rw [← iteratedFDeriv_sub_apply hnet_cd hp_cd]
    exact happrox j hj x hx
  have h2 : ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp p) x -
      iteratedFDeriv ℝ j f x‖ < ε / 2 := by
    rw [← iteratedFDeriv_sub_apply hp_cd hf_cd]
    exact hp j hj x hx
  calc ‖iteratedFDeriv ℝ j (ShallowNetwork.eval σ P) x - iteratedFDeriv ℝ j f x‖
      ≤ ‖iteratedFDeriv ℝ j (ShallowNetwork.eval σ P) x -
          iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp p) x‖ +
        ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp p) x -
          iteratedFDeriv ℝ j f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Hornik's $C^k(\overline{B}_R(0))$ Universal Approximation Theorem**: closed-ball
specialization of `exists_singleHiddenLayer_contDiff_approx_compact` for any $C^k$ non-polynomial
activation `σ : ℝ → ℝ`. -/
theorem exists_singleHiddenLayer_contDiff_approx_closedBall {d k : ℕ} {R ε : ℝ}
    (hε : 0 < ε) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f)
    {σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ (k : ℕ∞) σ) (hσ_np : ¬ IsPolynomialFun σ) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ j ≤ k, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖iteratedFDeriv ℝ j
            ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ (d := d) rfl rfl) x -
          iteratedFDeriv ℝ j f x‖ < ε :=
  exists_singleHiddenLayer_contDiff_approx_compact (isCompact_closedBall 0 R) hε hf hσ_cd hσ_np

end HornikCk

/-! ### 2. Hornik's $W^{k,2}(\Omega)$ Sobolev Universal Approximation Theorem -/

section HornikSobolev

/-- **Hornik's $W^{k,2}(\Omega)$ Sobolev Universal Approximation Theorem**: for any `d, k : ℕ`,
any bounded Lipschitz domain `Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))`, any
`u : TauCeti.Wkp MeasureTheory.volume Ω 2 k`, any `ε > 0`, and any $C^k$ non-polynomial
activation `σ : ℝ → ℝ` (`ContDiff ℝ (k : ℕ∞) σ`, `¬ IsPolynomialFun σ`), there exists a
single-hidden-layer network `ANN.singleHiddenLayer` representing an element
`u_net : TauCeti.Wkp MeasureTheory.volume Ω 2 k` within `ε` of `u` in $W^{k,2}(\Omega)$ norm. -/
theorem exists_singleHiddenLayer_sobolev_approx {d k : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.Wkp MeasureTheory.volume Ω 2 k) {ε : ℝ} (hε : 0 < ε)
    {σ : ℝ → ℝ} (hσ_cd : ContDiff ℝ (k : ℕ∞) σ) (hσ_np : ¬ IsPolynomialFun σ) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ)
      (u_net : TauCeti.Wkp MeasureTheory.volume Ω 2 k),
      (TauCeti.Wkp.value k u_net : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[MeasureTheory.volume.restrict Ω]
        ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ (d := d) rfl rfl) ∧
      ‖u - u_net‖ < ε := by
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have hd : 0 < d := by
    obtain ⟨_, r₀, M, hL⟩ := MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ
    exact (MeasureTheory.hasLipschitzBoundary_iff.mp hL).1
  obtain ⟨L, hΩ'_lip, hb'⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let Ω' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨(TauCeti.PDE.euclideanSplitEquiv hd) '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (TauCeti.PDE.euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (TauCeti.PDE.euclideanSplitEquiv hd) ⁻¹' (Ω' : Set _) :=
    (Set.preimage_image_eq _ (TauCeti.PDE.euclideanSplitEquiv hd).injective).symm
  let Φ : TauCeti.Wkp MeasureTheory.volume Ω' 2 k ≃ₗᵢ[ℝ]
      TauCeti.Wkp MeasureTheory.volume Ω 2 k :=
    TauCeti.PDE.wkpCompLIE (TauCeti.PDE.euclideanSplitEquiv hd) hΩΩ' k
  have hdense := TauCeti.Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := MeasureTheory.volume) (Ω := Ω') (p := 2) ENNReal.ofNat_ne_top hΩ'_lip hb' k
  obtain ⟨ψ, hψ_dist⟩ := Metric.denseRange_iff.mp hdense (Φ.symm u) (ε / 2) (half_pos hε)
  let v' : TauCeti.Wkp MeasureTheory.volume Ω' 2 k :=
    TauCeti.Wkp.restrictL (le_top : Ω' ≤ ⊤) k
      (TauCeti.Wkp.ofTestFunctionₗ (mu := MeasureTheory.volume) (p := 2) k ψ)
  let u_ψ : TauCeti.Wkp MeasureTheory.volume Ω 2 k := Φ v'
  have hu_ψ_dist : ‖u - u_ψ‖ < ε / 2 := by
    have hsymm : u = Φ (Φ.symm u) := (Φ.apply_symm_apply u).symm
    rw [hsymm, ← map_sub, Φ.norm_map, ← dist_eq_norm]
    exact hψ_dist
  let ψ_euc : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ψ (TauCeti.PDE.euclideanSplitEquiv hd x)
  have hψ_cd_k : ContDiff ℝ (k : ℕ∞) ψ :=
    ψ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hψ_euc_cd : ContDiff ℝ (k : ℕ∞) ψ_euc :=
    hψ_cd_k.comp (TauCeti.PDE.euclideanSplitEquiv hd).contDiff
  have hu_ψ_val : (TauCeti.Wkp.value k u_ψ : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[MeasureTheory.volume.restrict Ω] ψ_euc := by
    have h1 := TauCeti.PDE.value_wkpCompLIE_ae (TauCeti.PDE.euclideanSplitEquiv hd) hΩΩ' k v'
    have h2 : (TauCeti.Wkp.value k v' : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
        =ᵐ[MeasureTheory.volume.restrict Ω'] ψ := by
      have hres := TauCeti.Wkp.value_restrictL_ae (mu := MeasureTheory.volume) (p := 2)
        (le_top : Ω' ≤ ⊤) k (TauCeti.Wkp.ofTestFunctionₗ (mu := MeasureTheory.volume) (p := 2) k ψ)
      have htf : (TauCeti.Wkp.value k (TauCeti.Wkp.ofTestFunctionₗ
          (mu := MeasureTheory.volume) (p := 2) k ψ) :
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
          =ᵐ[MeasureTheory.volume.restrict ⊤] ψ := by
        rw [TauCeti.Wkp.value_ofTestFunctionₗ]
        exact TauCeti.testFunctionLp_apply_ae 2 ψ
      exact hres.trans (MeasureTheory.ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _) htf)
    exact h1.trans ((TauCeti.PDE.measurePreserving_restrict_of_lie
      (TauCeti.PDE.euclideanSplitEquiv hd) hΩΩ').quasiMeasurePreserving.ae_eq_comp h2)
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 0
  have hΩ_sub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hcl_cpt : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isCompact_closedBall 0 R).of_isClosed_subset isClosed_closure
      (closure_minimal hΩ_sub Metric.isClosed_closedBall)
  have hvol_lt : MeasureTheory.volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (MeasureTheory.measure_mono hΩ_sub).trans_lt MeasureTheory.measure_closedBall_lt_top
  let vol_sqrt : ℝ := (MeasureTheory.volume.real (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ (1 / 2 : ℝ)
  have hvol_sqrt_nn : 0 ≤ vol_sqrt := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let δ : ℝ := ε / (2 * ((k : ℝ) + 1) * (vol_sqrt + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, W₁, b₁, w₂, b₂, hnet⟩ :=
    exists_singleHiddenLayer_contDiff_approx_closedBall hδ_pos hψ_euc_cd hσ_cd hσ_np
  let net : EuclideanSpace ℝ (Fin d) → ℝ :=
    (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ (d := d) rfl rfl
  have hnet_cd : ContDiff ℝ (k : ℕ∞) net :=
    ANN.contDiff_realizeEuclidScalar _ hσ_cd rfl rfl
  obtain ⟨u_net, hu_net_val⟩ :=
    TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := MeasureTheory.volume)
      (Omega := Ω) (p := 2) k isOpen_univ hnet_cd.contDiffOn
      hcl_cpt subset_closure (Set.subset_univ _)
  refine ⟨N, W₁, b₁, w₂, b₂, u_net, hu_net_val, ?_⟩
  have hdiff_val : (TauCeti.Wkp.value k (u_ψ - u_net) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[MeasureTheory.volume.restrict Ω] fun x ↦ ψ_euc x - net x := by
    rw [← TauCeti.Wkp.valueL_apply, map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
    filter_upwards
      [MeasureTheory.Lp.coeFn_sub (TauCeti.Wkp.value k u_ψ) (TauCeti.Wkp.value k u_net),
      hu_ψ_val, hu_net_val] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hnorm_sobolev : ‖u_ψ - u_net‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        MeasureTheory.lpNorm (iteratedFDeriv ℝ i (fun x ↦ ψ_euc x - net x)) 2
          (MeasureTheory.volume.restrict Ω) :=
    TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k (u_ψ - u_net)
      (hψ_euc_cd.sub hnet_cd).contDiffOn hdiff_val
  have hterm_le : ∀ i ∈ Finset.range (k + 1),
      MeasureTheory.lpNorm (iteratedFDeriv ℝ i (fun x ↦ ψ_euc x - net x)) 2
        (MeasureTheory.volume.restrict Ω) ≤ δ * vol_sqrt := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hconst_mem : MeasureTheory.MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ δ) 2
        (MeasureTheory.volume.restrict Ω) := by
      have _ : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict
          (Ω : Set (EuclideanSpace ℝ (Fin d)))) := ⟨by simp [hvol_lt]⟩
      exact MeasureTheory.memLp_const δ
    have hae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ‖iteratedFDeriv ℝ i (fun y ↦ ψ_euc y - net y) x‖ ≤ δ := by
      refine MeasureTheory.ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ ?_
      change ‖iteratedFDeriv ℝ i (ψ_euc - net) x‖ ≤ δ
      rw [iteratedFDeriv_sub_apply
        (hψ_euc_cd.contDiffAt.of_le (by exact_mod_cast hik))
        (hnet_cd.contDiffAt.of_le (by exact_mod_cast hik)), norm_sub_rev]
      exact (hnet i hik x (hΩ_sub hx)).le
    have hf_meas : MeasureTheory.AEStronglyMeasurable
        (iteratedFDeriv ℝ i (fun y ↦ ψ_euc y - net y))
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((hψ_euc_cd.sub hnet_cd).of_le
        (by exact_mod_cast hik)).continuous_iteratedFDeriv le_rfl |>.aestronglyMeasurable
    have help := MeasureTheory.eLpNorm_mono_ae_real hf_meas hae (p := 2)
    have hconst_lp : MeasureTheory.lpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ δ) 2
        (MeasureTheory.volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) = δ * vol_sqrt := by
      rw [MeasureTheory.lpNorm_const' (by norm_num) ENNReal.ofNat_ne_top]
      simp [Real.norm_eq_abs, abs_of_pos hδ_pos, vol_sqrt, MeasureTheory.Measure.real]
    rw [← MeasureTheory.toReal_eLpNorm, ← hconst_lp, ← MeasureTheory.toReal_eLpNorm]
    exact ENNReal.toReal_mono hconst_mem.eLpNorm_ne_top help
  have hsum_le : ‖u_ψ - u_net‖ < ε / 2 := by
    have h1 := (Finset.sum_le_sum hterm_le).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
    have hden_pos : 0 < 2 * ((k : ℝ) + 1) * (vol_sqrt + 1) := by positivity
    have h2 : ((k : ℝ) + 1) * (δ * vol_sqrt) < ε / 2 := by
      calc ((k : ℝ) + 1) * (δ * vol_sqrt)
          = (ε / 2) * (vol_sqrt / (vol_sqrt + 1)) := by dsimp only [δ]; field_simp [hden_pos.ne']
        _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one (by linarith)).mpr (by linarith)) (half_pos hε)
        _ = ε / 2 := mul_one _
    exact (hnorm_sobolev.trans h1).trans_lt h2
  calc ‖u - u_net‖ ≤ ‖u - u_ψ‖ + ‖u_ψ - u_net‖ := norm_sub_le_norm_sub_add_norm_sub u u_ψ u_net
    _ < ε / 2 + ε / 2 := add_lt_add hu_ψ_dist hsum_le
    _ = ε := add_halves ε

/-- **Hornik's $W^{k,2}(\Omega)$ Sobolev Universal Approximation Theorem for `Real.tanh`**:
single-hidden-layer `Real.tanh` networks are dense in `TauCeti.Wkp MeasureTheory.volume Ω 2 k`
on every bounded Lipschitz domain `Ω`. -/
theorem exists_singleHiddenLayer_tanh_sobolev_approx {d k : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.Wkp MeasureTheory.volume Ω 2 k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ)
      (u_net : TauCeti.Wkp MeasureTheory.volume Ω 2 k),
      (TauCeti.Wkp.value k u_net : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[MeasureTheory.volume.restrict Ω]
        ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.tanh (d := d) rfl rfl) ∧
      ‖u - u_net‖ < ε :=
  exists_singleHiddenLayer_sobolev_approx Ω hΩ u hε contDiff_tanh not_isPolynomialFun_tanh

/-- **Hornik's $W^{k,2}(\Omega)$ Sobolev Universal Approximation Theorem for `Real.sigmoid`**:
single-hidden-layer `Real.sigmoid` networks are dense in `TauCeti.Wkp MeasureTheory.volume Ω 2 k`
on every bounded Lipschitz domain `Ω`. -/
theorem exists_singleHiddenLayer_sigmoid_sobolev_approx {d k : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.Wkp MeasureTheory.volume Ω 2 k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ)
      (u_net : TauCeti.Wkp MeasureTheory.volume Ω 2 k),
      (TauCeti.Wkp.value k u_net : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[MeasureTheory.volume.restrict Ω]
        ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.sigmoid (d := d) rfl rfl) ∧
      ‖u - u_net‖ < ε :=
  exists_singleHiddenLayer_sobolev_approx Ω hΩ u hε contDiff_sigmoid' not_isPolynomialFun_sigmoid

private noncomputable def rot45Equiv :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hinv : ∀ x : EuclideanSpace ℝ (Fin 2),
      !₂[s * (!₂[s * (x 1 - x 0), s * (x 0 + x 1)] 1 - !₂[s * (x 1 - x 0), s * (x 0 + x 1)] 0),
        s * (!₂[s * (x 1 - x 0), s * (x 0 + x 1)] 0 + !₂[s * (x 1 - x 0), s * (x 0 + x 1)] 1)] =
        x := fun x ↦ by
    ext i; fin_cases i
    · calc s * (s * (x 0 + x 1) - s * (x 1 - x 0)) = 2 * s ^ 2 * x 0 := by ring
        _ = x 0 := by rw [hs2]; ring
    · calc s * (s * (x 1 - x 0) + s * (x 0 + x 1)) = 2 * s ^ 2 * x 1 := by ring
        _ = x 1 := by rw [hs2]; ring
  { toFun := fun x ↦ !₂[s * (x 1 - x 0), s * (x 0 + x 1)]
    invFun := fun y ↦ !₂[s * (y 1 - y 0), s * (y 0 + y 1)]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
    left_inv := hinv
    right_inv := hinv
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change (s * (x 1 - x 0)) ^ 2 + (s * (x 0 + x 1)) ^ 2 = x 0 ^ 2 + x 1 ^ 2
      calc (s * (x 1 - x 0)) ^ 2 + (s * (x 0 + x 1)) ^ 2
          = 2 * s ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 := by rw [hs2]; ring }

private def signFlipEquiv (s₀ s₁ : ℝ) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  have hinv : ∀ x : EuclideanSpace ℝ (Fin 2),
      !₂[s₀ * (!₂[s₀ * x 0, s₁ * x 1] 0), s₁ * (!₂[s₀ * x 0, s₁ * x 1] 1)] = x := fun x ↦ by
    ext i; fin_cases i
    · change s₀ * (s₀ * x 0) = x 0; calc s₀ * (s₀ * x 0) = s₀ ^ 2 * x 0 := by ring
        _ = x 0 := by rw [hs₀, one_mul]
    · change s₁ * (s₁ * x 1) = x 1; calc s₁ * (s₁ * x 1) = s₁ ^ 2 * x 1 := by ring
        _ = x 1 := by rw [hs₁, one_mul]
  { toFun := fun x ↦ !₂[s₀ * x 0, s₁ * x 1]
    invFun := fun y ↦ !₂[s₀ * y 0, s₁ * y 1]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
    left_inv := hinv
    right_inv := hinv
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change (s₀ * x 0) ^ 2 + (s₁ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
      calc (s₀ * x 0) ^ 2 + (s₁ * x 1) ^ 2 = s₀ ^ 2 * x 0 ^ 2 + s₁ ^ 2 * x 1 ^ 2 := by ring
        _ = x 0 ^ 2 + x 1 ^ 2 := by rw [hs₀, hs₁, one_mul, one_mul] }

private lemma unitSquare_coord_iff (z0 u0 s0 d0 : ℝ) (hz : 0 ≤ z0 ∧ z0 ≤ 1)
    (hd : |d0| < 5 / 16) (hs0 : s0 = if z0 ≤ 1 / 2 then 1 else -1)
    (hu0 : u0 = if z0 ≤ 1 / 2 then z0 else 1 - z0) :
    (0 < z0 + s0 * d0 ∧ z0 + s0 * d0 < 1 ↔ 0 < u0 + d0) ∧
    (0 ≤ z0 + s0 * d0 ∧ z0 + s0 * d0 ≤ 1 ↔ 0 ≤ u0 + d0) := by
  have hd_lt := abs_lt.mp hd
  subst hs0 hu0
  split_ifs with h
  · exact ⟨⟨fun h1 ↦ by linarith, fun h1 ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun h1 ↦ by linarith, fun h1 ↦ ⟨by linarith, by linarith⟩⟩⟩
  · exact ⟨⟨fun h1 ↦ by linarith, fun h1 ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun h1 ↦ by linarith, fun h1 ↦ ⟨by linarith, by linarith⟩⟩⟩

/-- The planar unit square `TauCeti.PDE.unitSquareDomain = (0, 1)²` is a bounded Lipschitz
domain in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBoundedLipschitzDomain_unitSquareDomain :
    MeasureTheory.IsBoundedLipschitzDomain
      (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.PDE.unitSquareDomain
  have hΩ_open : IsOpen Ω := TauCeti.PDE.unitSquareDomain.isOpen
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ Ω ↔ 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 := fun x ↦ by
    dsimp only [Ω]
    rw [TauCeti.PDE.unitSquareDomain_def, TauCeti.PDE.coe_openBox, Set.mem_ofPred_eq,
      Fin.forall_fin_two, and_assoc]
  have hcl : closure Ω =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
    apply Set.Subset.antisymm
    · refine closure_minimal (fun x hx ↦ ?_) ?_
      · obtain ⟨h00, h01, h10, h11⟩ := (hmem x).mp hx
        exact ⟨h00.le, h01.le, h10.le, h11.le⟩
      · have hproj : ∀ i : Fin 2, Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
          fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
        exact (isClosed_le continuous_const (hproj 0)).inter
          ((isClosed_le (hproj 0) continuous_const).inter
            ((isClosed_le continuous_const (hproj 1)).inter
              (isClosed_le (hproj 1) continuous_const)))
    · intro x ⟨h00, h01, h10, h11⟩
      let c : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • x + t • c
      have htend : Filter.Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
        have h0 : γ 0 = x := by simp [γ]
        simpa [h0] using ((by fun_prop : Continuous γ).tendsto 0).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), γ t ∈ Ω := by
        refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
        rw [hmem]
        have hc0 : c 0 = 1 / 2 := rfl
        have hc1 : c 1 = 1 / 2 := rfl
        simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hc1]
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2],
          by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      exact mem_closure_of_tendsto htend hev
  have hbdd : Bornology.IsBounded Ω := by
    dsimp only [Ω]; rw [TauCeti.PDE.unitSquareDomain_def]; exact TauCeti.PDE.isBounded_openBox _ _
  refine MeasureTheory.isBoundedLipschitzDomain_iff.mpr ⟨hbdd, 1 / 16, 1,
    MeasureTheory.hasLipschitzBoundary_iff.mpr
      ⟨by norm_num, by norm_num, by norm_num, hΩ_open, fun z hz ↦ ?_⟩⟩
  have hz_cl : z ∈ closure Ω := frontier_subset_closure hz
  have hz_not : z ∉ Ω := by
    rw [← hΩ_open.interior_eq]; exact hz.2
  rw [hcl, Set.mem_ofPred_eq] at hz_cl
  rw [hmem] at hz_not
  let s₀ : ℝ := if z 0 ≤ 1 / 2 then 1 else -1
  let s₁ : ℝ := if z 1 ≤ 1 / 2 then 1 else -1
  let u₀ : ℝ := if z 0 ≤ 1 / 2 then z 0 else 1 - z 0
  let u₁ : ℝ := if z 1 ≤ 1 / 2 then z 1 else 1 - z 1
  have hs₀ : s₀ ^ 2 = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
  have hs₁ : s₁ ^ 2 = 1 := by dsimp only [s₁]; split_ifs <;> norm_num
  have hu₀_nn : 0 ≤ u₀ := by dsimp only [u₀]; split_ifs <;> linarith [hz_cl.1, hz_cl.2.1]
  have hu₁_nn : 0 ≤ u₁ := by dsimp only [u₁]; split_ifs <;> linarith [hz_cl.2.2.1, hz_cl.2.2.2]
  have hu_zero : u₀ = 0 ∨ u₁ = 0 := by
    have hbdry : z 0 = 0 ∨ z 0 = 1 ∨ z 1 = 0 ∨ z 1 = 1 := by
      by_contra! hne
      exact hz_not ⟨lt_of_le_of_ne hz_cl.1 (Ne.symm hne.1),
        lt_of_le_of_ne hz_cl.2.1 hne.2.1,
        lt_of_le_of_ne hz_cl.2.2.1 (Ne.symm hne.2.2.1),
        lt_of_le_of_ne hz_cl.2.2.2 hne.2.2.2⟩
    rcases hbdry with h | h | h | h
    · left; dsimp only [u₀]; rw [ite_eq_left_iff.mpr (fun h_le ↦ False.elim (by linarith)), h]
    · left; dsimp only [u₀]
      rw [ite_eq_right_iff.mpr (fun h_le ↦ False.elim (by linarith)), h]; norm_num
    · right; dsimp only [u₁]; rw [ite_eq_left_iff.mpr (fun h_le ↦ False.elim (by linarith)), h]
    · right; dsimp only [u₁]
      rw [ite_eq_right_iff.mpr (fun h_le ↦ False.elim (by linarith)), h]; norm_num
  let Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (signFlipEquiv s₀ s₁ hs₀ hs₁).trans rot45Equiv
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y' ↦ max (y' 0 - Real.sqrt 2 * u₀) (-y' 0 - Real.sqrt 2 * u₁)
  let C : MeasureTheory.BoundaryGraphChart 2 :=
    { center := z, rotation := Q, profile := ψ }
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_inv_lt1 : (Real.sqrt 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀
      (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hsqrt_mul_inv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hsqrt_pos.ne'
  refine ⟨C, rfl, ?_, ?_, ?_⟩
  · dsimp only [C, ψ]; simp only [PiLp.zero_apply, zero_sub, neg_zero]
    rcases hu_zero with h0 | h1
    · rw [h0, mul_zero, neg_zero]; exact max_eq_left (by nlinarith)
    · rw [h1, mul_zero, neg_zero]; exact max_eq_right (by nlinarith)
  · intro a b; dsimp only [C, ψ]
    have hab : |a 0 - b 0| ≤ 1 * ‖a - b‖ := by
      rw [one_mul, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _), PiLp.sub_apply]
    have hmax : |max (a 0 - Real.sqrt 2 * u₀) (-a 0 - Real.sqrt 2 * u₁) -
        max (b 0 - Real.sqrt 2 * u₀) (-b 0 - Real.sqrt 2 * u₁)| ≤ |a 0 - b 0| := by
      have h1 : a 0 - b 0 ≤ |a 0 - b 0| := le_abs_self _
      have h2 : b 0 - a 0 ≤ |a 0 - b 0| := by simpa only [neg_sub] using neg_le_abs (a 0 - b 0)
      have hle1 : max (a 0 - Real.sqrt 2 * u₀) (-a 0 - Real.sqrt 2 * u₁) ≤
          |a 0 - b 0| + max (b 0 - Real.sqrt 2 * u₀) (-b 0 - Real.sqrt 2 * u₁) :=
        max_le
          (by linarith [le_max_left (b 0 - Real.sqrt 2 * u₀) (-b 0 - Real.sqrt 2 * u₁)])
          (by linarith [le_max_right (b 0 - Real.sqrt 2 * u₀) (-b 0 - Real.sqrt 2 * u₁)])
      have hle2 : max (b 0 - Real.sqrt 2 * u₀) (-b 0 - Real.sqrt 2 * u₁) ≤
          |a 0 - b 0| + max (a 0 - Real.sqrt 2 * u₀) (-a 0 - Real.sqrt 2 * u₁) :=
        max_le
          (by linarith [le_max_left (a 0 - Real.sqrt 2 * u₀) (-a 0 - Real.sqrt 2 * u₁)])
          (by linarith [le_max_right (a 0 - Real.sqrt 2 * u₀) (-a 0 - Real.sqrt 2 * u₁)])
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact hmax.trans hab
  · have hcyl_props : ∀ y ∈ MeasureTheory.boundaryCylinder 2 (1 / 16) 1,
        (0 < C.fromCoord y 0 ∧ C.fromCoord y 0 < 1 ↔ y 0 - Real.sqrt 2 * u₀ < y 1) ∧
        (0 < C.fromCoord y 1 ∧ C.fromCoord y 1 < 1 ↔ -y 0 - Real.sqrt 2 * u₁ < y 1) ∧
        (0 ≤ C.fromCoord y 0 ∧ C.fromCoord y 0 ≤ 1 ↔ y 0 - Real.sqrt 2 * u₀ ≤ y 1) ∧
        (0 ≤ C.fromCoord y 1 ∧ C.fromCoord y 1 ≤ 1 ↔ -y 0 - Real.sqrt 2 * u₁ ≤ y 1) := by
      intro y hy
      rw [MeasureTheory.mem_boundaryCylinder] at hy
      have hy0_abs : |y 0| < 1 / 16 := by
        have hy0 := hy.1
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
          Real.sqrt_sq (abs_nonneg _), MeasureTheory.tangentialCoord_apply] at hy0
        norm_num at hy0; exact hy0
      have hy1_abs : |y 1| < 1 / 4 := by
        have h := hy.2
        rw [MeasureTheory.verticalCoord_apply_of_pos (by norm_num : 0 < 2)] at h
        norm_num at h; exact h
      have hq0_abs : |(Real.sqrt 2)⁻¹ * (y 1 - y 0)| < 5 / 16 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
        have htri : |y 1 - y 0| < 5 / 16 := by
          have := abs_sub_le (y 1) 0 (y 0)
          simp only [sub_zero, zero_sub, abs_neg] at this
          linarith [(abs_lt.mp hy0_abs).1, (abs_lt.mp hy0_abs).2,
            (abs_lt.mp hy1_abs).1, (abs_lt.mp hy1_abs).2]
        nlinarith [inv_pos.mpr hsqrt_pos, abs_nonneg (y 1 - y 0)]
      have hq1_abs : |(Real.sqrt 2)⁻¹ * (y 0 + y 1)| < 5 / 16 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos)]
        have htri : |y 0 + y 1| < 5 / 16 := by
          have := abs_add_le (y 0) (y 1)
          linarith [(abs_lt.mp hy0_abs).1, (abs_lt.mp hy0_abs).2,
            (abs_lt.mp hy1_abs).1, (abs_lt.mp hy1_abs).2]
        nlinarith [inv_pos.mpr hsqrt_pos, abs_nonneg (y 0 + y 1)]
      have hQ_symm : Q.symm y =
          !₂[s₀ * ((Real.sqrt 2)⁻¹ * (y 1 - y 0)), s₁ * ((Real.sqrt 2)⁻¹ * (y 0 + y 1))] := by
        apply Q.symm_apply_eq.mpr
        dsimp only [Q, LinearIsometryEquiv.trans_apply, signFlipEquiv, rot45Equiv]
        symm
        ext i; fin_cases i
        · simp only [Fin.isValue, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Fin.zero_eta]
          calc (Real.sqrt 2)⁻¹ * (s₁ * (s₁ * ((Real.sqrt 2)⁻¹ * (y 0 + y 1))) -
                s₀ * (s₀ * ((Real.sqrt 2)⁻¹ * (y 1 - y 0))))
              = (Real.sqrt 2)⁻¹ * (s₁ ^ 2 * ((Real.sqrt 2)⁻¹ * (y 0 + y 1)) -
                s₀ ^ 2 * ((Real.sqrt 2)⁻¹ * (y 1 - y 0))) := by ring
            _ = 2 * ((Real.sqrt 2)⁻¹) ^ 2 * y 0 := by rw [hs₀, hs₁]; ring
            _ = y 0 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
        · simp only [Fin.isValue, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Fin.mk_one]
          calc (Real.sqrt 2)⁻¹ * (s₀ * (s₀ * ((Real.sqrt 2)⁻¹ * (y 1 - y 0))) +
                s₁ * (s₁ * ((Real.sqrt 2)⁻¹ * (y 0 + y 1))))
              = (Real.sqrt 2)⁻¹ * (s₀ ^ 2 * ((Real.sqrt 2)⁻¹ * (y 1 - y 0)) +
                s₁ ^ 2 * ((Real.sqrt 2)⁻¹ * (y 0 + y 1))) := by ring
            _ = 2 * ((Real.sqrt 2)⁻¹) ^ 2 * y 1 := by rw [hs₀, hs₁]; ring
            _ = y 1 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
      have hfc0 : C.fromCoord y 0 = z 0 + s₀ * ((Real.sqrt 2)⁻¹ * (y 1 - y 0)) := by
        rw [C.fromCoord_apply y, PiLp.add_apply]; dsimp only [C]; rw [hQ_symm]; simp
      have hfc1 : C.fromCoord y 1 = z 1 + s₁ * ((Real.sqrt 2)⁻¹ * (y 0 + y 1)) := by
        rw [C.fromCoord_apply y, PiLp.add_apply]; dsimp only [C]; rw [hQ_symm]; simp
      have hc0 := unitSquare_coord_iff (z 0) u₀ s₀ ((Real.sqrt 2)⁻¹ * (y 1 - y 0))
        ⟨hz_cl.1, hz_cl.2.1⟩ hq0_abs rfl rfl
      have hc1 := unitSquare_coord_iff (z 1) u₁ s₁ ((Real.sqrt 2)⁻¹ * (y 0 + y 1))
        ⟨hz_cl.2.2.1, hz_cl.2.2.2⟩ hq1_abs rfl rfl
      have heq0 : Real.sqrt 2 * (u₀ + (Real.sqrt 2)⁻¹ * (y 1 - y 0)) =
          y 1 - (y 0 - Real.sqrt 2 * u₀) := by
        calc Real.sqrt 2 * (u₀ + (Real.sqrt 2)⁻¹ * (y 1 - y 0))
            = Real.sqrt 2 * u₀ + (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * (y 1 - y 0) := by ring
          _ = y 1 - (y 0 - Real.sqrt 2 * u₀) := by rw [hsqrt_mul_inv]; ring
      have heq1 : Real.sqrt 2 * (u₁ + (Real.sqrt 2)⁻¹ * (y 0 + y 1)) =
          y 1 - (-y 0 - Real.sqrt 2 * u₁) := by
        calc Real.sqrt 2 * (u₁ + (Real.sqrt 2)⁻¹ * (y 0 + y 1))
            = Real.sqrt 2 * u₁ + (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * (y 0 + y 1) := by ring
          _ = y 1 - (-y 0 - Real.sqrt 2 * u₁) := by rw [hsqrt_mul_inv]; ring
      rw [hfc0, hfc1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc0.1, ← mul_pos_iff_of_pos_left hsqrt_pos, heq0, sub_pos]
      · rw [hc1.1, ← mul_pos_iff_of_pos_left hsqrt_pos, heq1, sub_pos]
      · rw [hc0.2, ← mul_nonneg_iff_of_pos_left hsqrt_pos, heq0, sub_nonneg]
      · rw [hc1.2, ← mul_nonneg_iff_of_pos_left hsqrt_pos, heq1, sub_nonneg]
    have htan : ∀ y : EuclideanSpace ℝ (Fin 2),
        C.profile (MeasureTheory.tangentialCoord y) =
          max (y 0 - Real.sqrt 2 * u₀) (-y 0 - Real.sqrt 2 * u₁) := fun y ↦ by
      simp [C, ψ, MeasureTheory.tangentialCoord_apply]
    have hver : ∀ y : EuclideanSpace ℝ (Fin 2), MeasureTheory.verticalCoord y = y 1 := fun y ↦ by
      rw [MeasureTheory.verticalCoord_apply_of_pos (by norm_num : 0 < 2)]; rfl
    refine MeasureTheory.BoundaryGraphChart.matchesCylinder_iff.mpr ⟨?_, ?_⟩
    · ext y
      simp only [Set.mem_inter_iff, C.mem_image_toCoord, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hyΩ, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, hlt⟩ ↦ ⟨?_, hyc⟩⟩
      · obtain ⟨h0, h1, _, _⟩ := hcyl_props y hyc
        obtain ⟨h00, h01, h10, h11⟩ := (hmem (C.fromCoord y)).mp hyΩ
        rw [htan, hver, max_lt_iff]; exact ⟨h0.mp ⟨h00, h01⟩, h1.mp ⟨h10, h11⟩⟩
      · obtain ⟨h0, h1, _, _⟩ := hcyl_props y hyc
        rw [htan, hver, max_lt_iff] at hlt
        rw [hmem]; exact ⟨(h0.mpr hlt.1).1, (h0.mpr hlt.1).2, (h1.mpr hlt.2).1, (h1.mpr hlt.2).2⟩
    · ext y
      simp only [Set.mem_inter_iff, C.mem_image_toCoord, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hyfr, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, heq⟩ ↦ ⟨?_, hyc⟩⟩
      · obtain ⟨h0, h1, h0le, h1le⟩ := hcyl_props y hyc
        have hcl_y := frontier_subset_closure hyfr
        have hnot_y : C.fromCoord y ∉ Ω := by
          rw [← hΩ_open.interior_eq]; exact hyfr.2
        rw [hcl, Set.mem_ofPred_eq] at hcl_y
        rw [hmem] at hnot_y
        have hle_max : C.profile (MeasureTheory.tangentialCoord y) ≤
            MeasureTheory.verticalCoord y := by
          rw [htan, hver, max_le_iff]
          exact ⟨h0le.mp ⟨hcl_y.1, hcl_y.2.1⟩, h1le.mp ⟨hcl_y.2.2.1, hcl_y.2.2.2⟩⟩
        have hnot_lt : ¬ (C.profile (MeasureTheory.tangentialCoord y) <
            MeasureTheory.verticalCoord y) := by
          intro hlt; rw [htan, hver, max_lt_iff] at hlt
          exact hnot_y ⟨(h0.mpr hlt.1).1, (h0.mpr hlt.1).2, (h1.mpr hlt.2).1, (h1.mpr hlt.2).2⟩
        exact le_antisymm (not_lt.mp hnot_lt) hle_max
      · obtain ⟨h0, h1, h0le, h1le⟩ := hcyl_props y hyc
        refine ⟨?_, ?_⟩
        · rw [hcl, Set.mem_ofPred_eq]
          have hle_max : max (y 0 - Real.sqrt 2 * u₀) (-y 0 - Real.sqrt 2 * u₁) ≤ y 1 := by
            rw [← htan, ← hver]; exact heq.ge
          rw [max_le_iff] at hle_max
          exact ⟨(h0le.mpr hle_max.1).1, (h0le.mpr hle_max.1).2,
            (h1le.mpr hle_max.2).1, (h1le.mpr hle_max.2).2⟩
        · rw [hΩ_open.interior_eq, hmem]
          intro ⟨h00, h01, h10, h11⟩
          have hlt_max : C.profile (MeasureTheory.tangentialCoord y) <
              MeasureTheory.verticalCoord y := by
            rw [htan, hver, max_lt_iff]; exact ⟨h0.mp ⟨h00, h01⟩, h1.mp ⟨h10, h11⟩⟩
          linarith

/-- Concrete non-vacuity witness on `TauCeti.PDE.unitSquareDomain = (0, 1)²`: there exists a
nonzero Sobolev function `u : TauCeti.Wkp MeasureTheory.volume TauCeti.PDE.unitSquareDomain 2 1`
(specifically representing the first coordinate `x ↦ x 0`) that is approximated to arbitrary
$H^1((0, 1)^2)$ precision by both `Real.tanh` and `Real.sigmoid` single-hidden-layer networks. -/
theorem exists_unitSquareDomain_h1_witness :
    ∃ u : TauCeti.Wkp MeasureTheory.volume TauCeti.PDE.unitSquareDomain 2 1,
      u ≠ 0 ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 2) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ)
          (u_net : TauCeti.Wkp MeasureTheory.volume TauCeti.PDE.unitSquareDomain 2 1),
          (TauCeti.Wkp.value 1 u_net : EuclideanSpace ℝ (Fin 2) → ℝ)
            =ᵐ[MeasureTheory.volume.restrict TauCeti.PDE.unitSquareDomain]
            ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar Real.tanh (d := 2) rfl rfl) ∧
          ‖u - u_net‖ < ε) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 2) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ)
          (u_net : TauCeti.Wkp MeasureTheory.volume TauCeti.PDE.unitSquareDomain 2 1),
          (TauCeti.Wkp.value 1 u_net : EuclideanSpace ℝ (Fin 2) → ℝ)
            =ᵐ[MeasureTheory.volume.restrict TauCeti.PDE.unitSquareDomain]
            ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
              Real.sigmoid (d := 2) rfl rfl) ∧
          ‖u - u_net‖ < ε) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  have hf_cd : ContDiff ℝ 1 f :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hbdd : Bornology.IsBounded
      (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [TauCeti.PDE.unitSquareDomain_def]; exact TauCeti.PDE.isBounded_openBox _ _
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  have hcl_cpt : IsCompact (closure
      (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (isCompact_closedBall 0 R₀).of_isClosed_subset isClosed_closure
      (closure_minimal hR₀ Metric.isClosed_closedBall)
  obtain ⟨u, hu_val⟩ :=
    TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := MeasureTheory.volume)
      (Omega := TauCeti.PDE.unitSquareDomain) (p := 2) 1 isOpen_univ hf_cd.contDiffOn
      hcl_cpt subset_closure (Set.subset_univ _)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hzero : (TauCeti.Wkp.value 1 u : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[MeasureTheory.volume.restrict TauCeti.PDE.unitSquareDomain] 0 := by
      rw [hu0, ← TauCeti.Wkp.valueL_apply, map_zero]
      exact MeasureTheory.Lp.coeFn_zero _ _ _
    have hf0 : f =ᵐ[MeasureTheory.volume.restrict TauCeti.PDE.unitSquareDomain] 0 :=
      hu_val.symm.trans hzero
    let c : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
    have hc0 : c 0 = 1 / 2 := rfl
    have hc1 : c 1 = 1 / 2 := rfl
    have hball_sub : Metric.ball c (1 / 4) ⊆
        (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord_le : ∀ i : Fin 2, |x i - c i| ≤ ‖x - c‖ := fun i ↦ by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - c) i
      have h0 : |x 0 - 1 / 2| < 1 / 4 := by
        simpa only [hc0] using (hcoord_le 0).trans_lt hx
      have h1 : |x 1 - 1 / 2| < 1 / 4 := by
        simpa only [hc1] using (hcoord_le 1).trans_lt hx
      rw [SetLike.mem_coe, TauCeti.PDE.unitSquareDomain_def, TauCeti.PDE.mem_openBox_iff,
        Fin.forall_fin_two]
      exact ⟨⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2]⟩,
        ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩
    have hpos_meas : 0 < MeasureTheory.volume.restrict
        (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))
        (Metric.ball c (1 / 4)) := by
      rw [MeasureTheory.Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_left.mpr hball_sub]
      exact Metric.isOpen_ball.measure_pos MeasureTheory.volume
        (Metric.nonempty_ball.mpr (by norm_num))
    have hdisj : MeasureTheory.volume.restrict
        (TauCeti.PDE.unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))
        {x | f x ≠ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x} = 0 :=
      MeasureTheory.ae_iff.mp hf0
    have hsub_ne : Metric.ball c (1 / 4) ⊆
        {x | f x ≠ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x} := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord_le : ∀ i : Fin 2, |x i - c i| ≤ ‖x - c‖ := fun i ↦ by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - c) i
      have h0 : |x 0 - 1 / 2| < 1 / 4 := by simpa only [hc0] using (hcoord_le 0).trans_lt hx
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, f]
      linarith [(abs_lt.mp h0).1]
    exact hpos_meas.ne'
      (nonpos_iff_eq_zero.mp ((MeasureTheory.measure_mono hsub_ne).trans hdisj.le))
  exact ⟨u, hu_ne,
    fun ε hε ↦ exists_singleHiddenLayer_tanh_sobolev_approx TauCeti.PDE.unitSquareDomain
      isBoundedLipschitzDomain_unitSquareDomain u hε,
    fun ε hε ↦ exists_singleHiddenLayer_sigmoid_sobolev_approx TauCeti.PDE.unitSquareDomain
      isBoundedLipschitzDomain_unitSquareDomain u hε⟩

end HornikSobolev

end NeuralNetwork
