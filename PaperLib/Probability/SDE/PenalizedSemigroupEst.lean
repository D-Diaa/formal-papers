/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicDirichlet.DoublePenalizedLimit
public import PaperLib.Analysis.ParabolicDirichlet.InteriorCompactness
public import PaperLib.Analysis.ParabolicDirichlet.LeviSemigroup
public import PaperLib.Analysis.ParabolicDirichlet.WholeSpaceKernel
public import PaperLib.Probability.BrownianMotion.BesselProcess

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import PaperLib.Analysis.ParabolicDirichlet.CylinderSchauder
import PaperLib.Analysis.ParabolicDirichlet.ForwardPathChain
import PaperLib.Analysis.ParabolicDirichlet.ParabolicBarriers
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# Penalized Semigroup Regularity and Filtered Brownian Maximal Estimates

This module establishes the analytic and probabilistic estimates underpinning the penalized
Feynman–Kac proof for killed parabolic diffusions:

1. **Calculus & Taylor Remainder Bounds**: Young-type `rpow` bounds (`rpow_two_add_le`,
   `rpow_le_of_le_two`), exponential remainder (`abs_exp_neg_sub_one_add_le`), adaptedness of
   interval integrals (`measurable_intervalIntegral_of_continuous_adapted`), and a second-order
   Taylor remainder bound under Hölder Hessian (`taylor_two_holder_remainder`).
2. **Penalized Semigroup Regularity & Exterior Decay**: representation of `penalizedVal` as an
   element of `ParabolicC2HolderSpace` solving the backward penalized PDE on strict sub-slabs
   (`exists_parabolicC2Holder_penalizedVal`), and uniform exterior killing decay outside
   `midExhaustion Q k` (`uniform_exterior_killing_penalizedVal`).
3. **Filtered Multidimensional Brownian Estimates**: increment orthogonality, second/fourth
   moment bounds, Doob `L^4` maximal tail bounds (`measure_exists_norm_brownianVec_sub_ge_le`),
   and an integrable running-supremum `L^1` bound (`exists_sup_norm_brownianVec_sub_bound`).

## References

* A. Friedman, *Stochastic Differential Equations and Applications*, Vol. 1, Academic Press,
  New York (1975), Ch. 6.
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed.,
  North-Holland Mathematical Library **24**, North-Holland, Amsterdam (1989), Ch. IV & Ch. VI.
* D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Grundlehren der
  mathematischen Wissenschaften **233**, Springer-Verlag, Berlin (1979), Ch. 3 & Ch. 7.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti
  TauCeti.PDE TauCeti.ParabolicC2HolderSpace TauCeti.ParabolicSpaceTime TauCeti.Probability
  Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Elementary Calculus, Taylor Remainder, and Measurability Helpers -/

section CalculusHelpers

/-- Young-type interpolation bound `x ^ (2 + γ) ≤ h ^ (γ / 2) * x ^ 2 + h ^ (γ / 2 - 1) * x ^ 4`
for `x ≥ 0`, `h > 0`, and `γ ∈ (0, 2]`. -/
theorem rpow_two_add_le {x h γ : ℝ} (hx : 0 ≤ x) (hh : 0 < h)
    (hγ0 : 0 < γ) (hγ2 : γ ≤ 2) :
    x ^ (2 + γ) ≤ h ^ (γ / 2) * x ^ 2 + h ^ (γ / 2 - 1) * x ^ 4 := by
  have hsq_pos : 0 < √h := Real.sqrt_pos.mpr hh
  have hsq_rpow : (√h) ^ γ = h ^ (γ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1; ring
  have hsq_rpow_neg : (√h) ^ (γ - 2) = h ^ (γ / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1; ring
  rcases le_total x (√h) with hle | hge
  · have h1 : x ^ (2 + γ) ≤ h ^ (γ / 2) * x ^ 2 := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rw [Real.zero_rpow (by linarith)]
        positivity
      · rw [Real.rpow_add hx_pos, Real.rpow_two, mul_comm (x ^ 2)]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow hx hle hγ0.le).trans_eq hsq_rpow) (sq_nonneg x)
    linarith [mul_nonneg (Real.rpow_nonneg hh.le (γ / 2 - 1)) (pow_nonneg hx 4)]
  · have hx_pos : 0 < x := hsq_pos.trans_le hge
    have h2 : x ^ (2 + γ) ≤ h ^ (γ / 2 - 1) * x ^ 4 := by
      have hexp : (2 : ℝ) + γ = 4 + (γ - 2) := by ring
      rw [hexp, Real.rpow_add hx_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, mul_comm (x ^ 4)]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_nonpos hsq_pos hge (by linarith)).trans_eq hsq_rpow_neg)
        (pow_nonneg hx 4)
    linarith [mul_nonneg (Real.rpow_nonneg hh.le (γ / 2)) (sq_nonneg x)]

/-- Young-type interpolation bound `x ^ γ ≤ h ^ (γ / 2) + h ^ (γ / 2 - 1) * x ^ 2`
for `x ≥ 0`, `h > 0`, and `γ ∈ (0, 2]`. -/
theorem rpow_le_of_le_two {x h γ : ℝ} (hx : 0 ≤ x) (hh : 0 < h)
    (hγ0 : 0 < γ) (hγ2 : γ ≤ 2) :
    x ^ γ ≤ h ^ (γ / 2) + h ^ (γ / 2 - 1) * x ^ 2 := by
  have hsq_pos : 0 < √h := Real.sqrt_pos.mpr hh
  have hsq_rpow : (√h) ^ γ = h ^ (γ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1; ring
  have hsq_rpow_neg : (√h) ^ (γ - 2) = h ^ (γ / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1; ring
  rcases le_total x (√h) with hle | hge
  · have h1 : x ^ γ ≤ h ^ (γ / 2) := (Real.rpow_le_rpow hx hle hγ0.le).trans_eq hsq_rpow
    linarith [mul_nonneg (Real.rpow_nonneg hh.le (γ / 2 - 1)) (sq_nonneg x)]
  · have hx_pos : 0 < x := hsq_pos.trans_le hge
    have h2 : x ^ γ ≤ h ^ (γ / 2 - 1) * x ^ 2 := by
      have hmul : x ^ γ = x ^ (γ - 2) * x ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add hx_pos]
        congr 1; ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_nonpos hsq_pos hge (by linarith)).trans_eq hsq_rpow_neg)
        (sq_nonneg x)
    linarith [Real.rpow_nonneg hh.le (γ / 2)]

/-- Quadratic remainder bound `|exp (-a) - (1 - a)| ≤ a ^ 2` for `a ≥ 0`. -/
theorem abs_exp_neg_sub_one_add_le {a : ℝ} (ha : 0 ≤ a) :
    |Real.exp (-a) - (1 - a)| ≤ a ^ 2 := by
  have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have h2 : Real.exp (-a) ≤ 1 - a + a ^ 2 := by
    have hexp_ge : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have hpos : 0 < Real.exp a := Real.exp_pos a
    have hquad_nn : 0 ≤ 1 - a + a ^ 2 := by nlinarith [sq_nonneg (a - 1 / 2)]
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀' hpos]
    have hcube : 1 ≤ (1 + a) * (1 - a + a ^ 2) := by
      have : (1 + a) * (1 - a + a ^ 2) = 1 + a ^ 3 := by ring
      rw [this]
      linarith [pow_nonneg ha 3]
    exact hcube.trans (mul_le_mul_of_nonneg_right hexp_ge hquad_nn)
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma tendsto_riemannSum_intervalIntegral {g : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hg : ContinuousOn g (Icc 0 s)) :
    Tendsto
      (fun N : ℕ ↦ (s / ((N : ℝ) + 1)) *
        ∑ l ∈ Finset.range (N + 1), g ((l : ℝ) * s / ((N : ℝ) + 1)))
      atTop (𝓝 (∫ r in (0 : ℝ)..s, g r)) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [intervalIntegral.integral_same]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have huc : UniformContinuousOn g (Icc 0 s) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * s)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (s / δ)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    set n : ℕ := N + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hstep_lt : s / (n : ℝ) < δ := by
      rw [div_lt_iff₀ hn_pos]
      have hN_lt : s / δ < (n : ℝ) :=
        hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
      have := (div_lt_iff₀ hδ_pos).mp hN_lt
      linarith
    let pt : ℕ → ℝ := fun l ↦ (l : ℝ) * s / (n : ℝ)
    have hpt_mem : ∀ l ≤ n, pt l ∈ Icc 0 s := fun l hl ↦ by
      refine ⟨by positivity, ?_⟩
      dsimp only [pt]
      rw [div_le_iff₀ hn_pos, mul_comm s]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hs_pos.le
    have hsplit : ∑ l ∈ Finset.range n, ∫ r in pt l..pt (l + 1), g r = ∫ r in (0 : ℝ)..s, g r := by
      have hint : ∀ l < n, IntervalIntegrable g volume (pt l) (pt (l + 1)) := by
        intro l hl_lt
        have hle : pt l ≤ pt (l + 1) := by
          dsimp only [pt]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ l)) hs_pos.le) hn_pos.le
        exact (hg.mono (Icc_subset_Icc (hpt_mem l hl_lt.le).1
          (hpt_mem (l + 1) hl_lt).2)).intervalIntegrable_of_Icc hle
      have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
      have h0 : pt 0 = 0 := by simp [pt]
      have hn_eq : pt n = s := by
        dsimp only [pt]
        field_simp [hn_pos.ne']
      rwa [h0, hn_eq] at hsum
    have hriem : (s / (n : ℝ)) * ∑ l ∈ Finset.range n, g (pt l) =
        ∑ l ∈ Finset.range n, ∫ _ in pt l..pt (l + 1), g (pt l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : pt (l + 1) - pt l = s / (n : ℝ) := by
        dsimp only [pt]
        push_cast
        ring
      rw [hdiff]
    have hn_cast : (n : ℝ) = (N : ℝ) + 1 := by simp [n]
    rw [Real.dist_eq, ← hn_cast, hriem, ← hsplit, ← Finset.sum_sub_distrib]
    have hterm_le : ∀ l ∈ Finset.range n,
        |((∫ _ in pt l..pt (l + 1), g (pt l)) - ∫ r in pt l..pt (l + 1), g r)| ≤
          (ε / (2 * s)) * (s / (n : ℝ)) := by
      intro l hl
      have hl_lt : l < n := Finset.mem_range.mp hl
      have hle : pt l ≤ pt (l + 1) := by
        dsimp only [pt]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ l)) hs_pos.le) hn_pos.le
      have hint_g : IntervalIntegrable g volume (pt l) (pt (l + 1)) :=
        (hg.mono (Icc_subset_Icc (hpt_mem l hl_lt.le).1
          (hpt_mem (l + 1) hl_lt).2)).intervalIntegrable_of_Icc hle
      rw [← intervalIntegral.integral_sub intervalIntegrable_const hint_g]
      have hdiff : pt (l + 1) - pt l = s / (n : ℝ) := by
        dsimp only [pt]; push_cast; ring
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := pt l) (b := pt (l + 1))
        (f := fun r ↦ g (pt l) - g r) (C := ε / (2 * s)) fun r hr ↦ by
          rw [uIoc_of_le hle] at hr
          have hr_mem : r ∈ Icc 0 s :=
            ⟨(hpt_mem l hl_lt.le).1.trans hr.1.le, hr.2.trans (hpt_mem (l + 1) hl_lt).2⟩
          have hd_lt : dist (pt l) r < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.1), neg_sub]
            exact (sub_le_sub_right hr.2 (pt l)).trans_lt (hdiff.symm ▸ hstep_lt)
          have hclose := hδ (pt l) (hpt_mem l hl_lt.le) r hr_mem hd_lt
          simpa [Real.dist_eq, Real.norm_eq_abs] using hclose.le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hdiff] at hbd
      exact hbd
    calc
      |∑ l ∈ Finset.range n,
          ((∫ _ in pt l..pt (l + 1), g (pt l)) - ∫ r in pt l..pt (l + 1), g r)|
        ≤ ∑ l ∈ Finset.range n,
            |(∫ _ in pt l..pt (l + 1), g (pt l)) - ∫ r in pt l..pt (l + 1), g r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.range n, (ε / (2 * s)) * (s / (n : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (n : ℝ) * ((ε / (2 * s)) * (s / (n : ℝ))) := by simp
      _ = ε / 2 := by field_simp [hn_pos.ne', hs_pos.ne']
      _ < ε := half_lt_self hε

/-- Adaptedness of the interval integral `ω ↦ ∫ r in 0..s, f r (X ω r)` for a continuous adapted
process `X` and jointly continuous integrand `f`. -/
theorem measurable_intervalIntegral_of_continuous_adapted
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {ℱ : Filtration ℝ≥0 mΩ} {X : Ω → ℝ≥0 → E}
    (hX_cont : ∀ ω, Continuous (X ω))
    (hX_meas : ∀ u : ℝ≥0, Measurable[ℱ u] (fun ω ↦ X ω u))
    {f : ℝ → E → ℝ} (hf_cont : Continuous (Function.uncurry f)) (s : ℝ≥0) :
    Measurable[ℱ s] (fun ω ↦ ∫ r in (0 : ℝ)..(s : ℝ), f r (X ω r.toNNReal)) := by
  let S : ℕ → Ω → ℝ := fun N ω ↦
    ((s : ℝ) / ((N : ℝ) + 1)) *
      ∑ l ∈ Finset.range (N + 1),
        f ((l : ℝ) * (s : ℝ) / ((N : ℝ) + 1))
          (X ω (⟨(l : ℝ) * (s : ℝ) / ((N : ℝ) + 1), by positivity⟩ : ℝ≥0))
  have hS_meas : ∀ N, Measurable[ℱ s] (S N) := by
    intro N
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun l hl ↦ ?_
    have hl_le : l ≤ N + 1 := (Finset.mem_range.mp hl).le
    set u : ℝ≥0 := ⟨(l : ℝ) * (s : ℝ) / ((N : ℝ) + 1), by positivity⟩
    have hu_le : u ≤ s := by
      change (l : ℝ) * (s : ℝ) / ((N : ℝ) + 1) ≤ (s : ℝ)
      rw [div_le_iff₀ (by positivity), mul_comm (s : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl_le) s.2
    have hX_u : Measurable[ℱ s] (fun ω ↦ X ω u) :=
      (hX_meas u).mono (ℱ.mono hu_le) le_rfl
    have hf_u : Measurable (f (u : ℝ)) :=
      (hf_cont.comp (continuous_const.prodMk continuous_id)).measurable
    exact hf_u.comp hX_u
  have hS_lim : ∀ ω, Tendsto (fun N ↦ S N ω) atTop
      (𝓝 (∫ r in (0 : ℝ)..(s : ℝ), f r (X ω r.toNNReal))) := by
    intro ω
    have hcont : Continuous (fun r : ℝ ↦ f r (X ω r.toNNReal)) :=
      hf_cont.comp (continuous_id.prodMk ((hX_cont ω).comp continuous_real_toNNReal))
    have hlim := tendsto_riemannSum_intervalIntegral (g := fun r ↦ f r (X ω r.toNNReal))
      s.2 hcont.continuousOn
    refine hlim.congr fun N ↦ ?_
    dsimp only [S]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hnn : 0 ≤ (l : ℝ) * (s : ℝ) / ((N : ℝ) + 1) := by positivity
    congr 2
    ext
    exact Real.coe_toNNReal _ hnn
  exact @measurable_of_tendsto_metrizable Ω ℝ (ℱ s) _ _ _ _ S _
    hS_meas (tendsto_pi_nhds.mpr hS_lim)

/-- Second-order Taylor remainder bound for a `C^2` scalar function on a real normed space whose
second Fréchet derivative is `γ`-Hölder with constant `H`. -/
theorem taylor_two_holder_remainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {H γ : ℝ} (hH : 0 ≤ H) (hγ : 0 < γ)
    (hhol : ∀ x y : E, ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ H * ‖x - y‖ ^ γ)
    (x v : E) :
    |f (x + v) - f x - fderiv ℝ f x v - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x v v| ≤
      H * ‖v‖ ^ (2 + γ) := by
  let g : ℝ → ℝ := fun r ↦ f (x + r • v)
  let g' : ℝ → ℝ := fun r ↦ fderiv ℝ f (x + r • v) v
  let g'' : ℝ → ℝ := fun r ↦ fderiv ℝ (fderiv ℝ f) (x + r • v) v v
  have hline : ∀ r : ℝ, HasDerivAt (fun τ : ℝ ↦ x + τ • v) v r := fun r ↦ by
    simpa using ((hasDerivAt_id r).smul_const v).const_add x
  have hg' : ∀ r : ℝ, HasDerivAt g (g' r) r := fun r ↦
    ((hf.differentiable (by norm_num) (x + r • v)).hasFDerivAt).comp_hasDerivAt r (hline r)
  have hg'' : ∀ r : ℝ, HasDerivAt g' (g'' r) r := fun r ↦ by
    have hd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (x + r • v)) (x + r • v) :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
        (x + r • v)).hasFDerivAt
    have hcomp := hd2.comp_hasDerivAt r (hline r)
    simpa [g', g''] using hcomp.clm_apply (hasDerivAt_const r v)
  have hg'_cont : Continuous g' := by
    have hc1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
    exact (hc1.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hg''_cont : Continuous g'' := by
    have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
    exact ((hc2.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).clm_apply continuous_const
  have hftc1 : f (x + v) - f x = ∫ r in (0 : ℝ)..1, g' r := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun r _ ↦ hg' r) (hg'_cont.intervalIntegrable 0 1)
    simpa [g] using h.symm
  have hftc2 : ∀ r ∈ Icc (0 : ℝ) 1, g' r - g' 0 = ∫ u in (0 : ℝ)..r, g'' u := fun r _ ↦ by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := r)
      (fun u _ ↦ hg'' u) (hg''_cont.intervalIntegrable 0 r)
    exact h.symm
  have hsub_eq : f (x + v) - f x - fderiv ℝ f x v -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x v v =
      ∫ r in (0 : ℝ)..1, (g' r - g' 0 - r * g'' 0) := by
    have h1 : ∫ _ in (0 : ℝ)..1, g' 0 = fderiv ℝ f x v := by
      simp [g']
    have h2 : ∫ r in (0 : ℝ)..1, r * g'' 0 = (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x v v := by
      rw [intervalIntegral.integral_mul_const]
      have hid : ∫ r in (0 : ℝ)..1, r = 1 / 2 := by
        simp [integral_id]
      rw [hid]
      simp [g'']
    have hint1 : IntervalIntegrable g' volume 0 1 := hg'_cont.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ g' 0) volume 0 1 := intervalIntegrable_const
    have hint3 : IntervalIntegrable (fun r : ℝ ↦ r * g'' 0) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2, h1, h2, hftc1]
  rw [hsub_eq]
  have hbd_r : ∀ r ∈ uIoc (0 : ℝ) 1, ‖g' r - g' 0 - r * g'' 0‖ ≤ H * ‖v‖ ^ (2 + γ) := by
    intro r hr
    rw [uIoc_of_le zero_le_one] at hr
    have hr0 : 0 ≤ r := hr.1.le
    have hr1 : r ≤ 1 := hr.2
    have hdiff_eq : g' r - g' 0 - r * g'' 0 = ∫ u in (0 : ℝ)..r, (g'' u - g'' 0) := by
      rw [hftc2 r ⟨hr0, hr1⟩,
        intervalIntegral.integral_sub (hg''_cont.intervalIntegrable 0 r) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hdiff_eq]
    have hbd_u : ∀ u ∈ uIoc (0 : ℝ) r, ‖g'' u - g'' 0‖ ≤ H * ‖v‖ ^ (2 + γ) := by
      intro u hu
      rw [uIoc_of_le hr0] at hu
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2.trans hr1
      have hsub_op : g'' u - g'' 0 =
          (fderiv ℝ (fderiv ℝ f) (x + u • v) - fderiv ℝ (fderiv ℝ f) x) v v := by
        simp [g'']
      rw [hsub_op]
      have h1 : ‖(fderiv ℝ (fderiv ℝ f) (x + u • v) - fderiv ℝ (fderiv ℝ f) x) v v‖ ≤
          ‖fderiv ℝ (fderiv ℝ f) (x + u • v) - fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ * ‖v‖ := by
        exact (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v))
      have h2 := hhol (x + u • v) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu0] at h2
      have h3 : (u * ‖v‖) ^ γ ≤ ‖v‖ ^ γ := by
        exact Real.rpow_le_rpow (mul_nonneg hu0 (norm_nonneg v))
          (mul_le_of_le_one_left (norm_nonneg v) hu1) hγ.le
      have h4 : ‖v‖ ^ γ * ‖v‖ * ‖v‖ = ‖v‖ ^ (2 + γ) := by
        rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
        · rw [← hv0, mul_zero, Real.zero_rpow (by linarith)]
        · rw [Real.rpow_add hv_pos, Real.rpow_two]
          ring
      calc
        ‖(fderiv ℝ (fderiv ℝ f) (x + u • v) - fderiv ℝ (fderiv ℝ f) x) v v‖
          ≤ (H * (u * ‖v‖) ^ γ) * ‖v‖ * ‖v‖ :=
            h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2 (norm_nonneg v)) (norm_nonneg v))
        _ ≤ (H * ‖v‖ ^ γ) * ‖v‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hH) (norm_nonneg v))
              (norm_nonneg v)
        _ = H * (‖v‖ ^ γ * ‖v‖ * ‖v‖) := by ring
        _ = H * ‖v‖ ^ (2 + γ) := by rw [h4]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_u
    rw [abs_of_nonneg (sub_nonneg.mpr hr0), sub_zero] at hnorm
    exact hnorm.trans (mul_le_of_le_one_right (by positivity) hr1)
  have hnorm_tot := intervalIntegral.norm_integral_le_of_norm_le_const hbd_r
  simpa [Real.norm_eq_abs] using hnorm_tot

end CalculusHelpers

/-! ### 2. Penalized Semigroup Regularity and Exterior Killing Barrier -/

section PenalizedSemigroup

variable {ι : Type*} [Fintype ι]

/-- The `(k, m)`-penalized backward Levi semigroup evaluated at terminal time `u` and test
function `φ`. -/
@[expose] def penalizedVal (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k m : ℕ)
    (u : ℝ) (φ : EuclideanSpace ℝ ι → ℝ) (s : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  leviSemigroup (localizedDrift Q b k) (fun r w ↦ (m : ℝ) * killingProfile Q k r w) u φ s z

/-- Unfolding lemma for `penalizedVal` in terms of `leviSemigroup`. -/
theorem penalizedVal_eq_leviSemigroup (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k m : ℕ)
    (u : ℝ) (φ : EuclideanSpace ℝ ι → ℝ) (s : ℝ) (z : EuclideanSpace ℝ ι) :
    penalizedVal Q b k m u φ s z =
      leviSemigroup (localizedDrift Q b k) (fun r w ↦ (m : ℝ) * killingProfile Q k r w) u φ s z :=
  rfl

/-- Terminal-value identity for `penalizedVal` when `u ≤ s`. -/
@[simp] theorem penalizedVal_of_le (Q : Set (ℝ × EuclideanSpace ℝ ι))
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (k m : ℕ)
    (u : ℝ) (φ : EuclideanSpace ℝ ι → ℝ) (s : ℝ) (z : EuclideanSpace ℝ ι) (hus : u ≤ s) :
    penalizedVal Q b k m u φ s z = φ z := by
  rw [penalizedVal_eq_leviSemigroup, leviSemigroup_of_le hus]

/-- Global drift/potential regularity for the stage-`k` localized drift and scaled killing
potential `m * killingProfile Q k`. -/
theorem exists_stage_drift_pot {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ) :
    ∃ L_k ≥ 0,
      IsGlobalDriftPot α M L_k 0 (localizedDrift Q b k) 0 ∧
      ∀ m : ℕ, IsGlobalDriftPot α M (max L_k (m : ℝ)) (m : ℝ)
        (localizedDrift Q b k) (fun r w ↦ (m : ℝ) * killingProfile Q k r w) := by
  obtain ⟨hα0, hα1, hM, _⟩ := isParabolicDriftOn_iff.mp hb
  obtain ⟨L_k, hLk, _, hb_norm, hb_sp, hb_tm, _, hV_bd, hV_sp, hV_tm, _, _⟩ :=
    exists_localized_drift_and_killing_pot hb k
  refine ⟨L_k, hLk, ?_, fun m ↦ ?_⟩
  · rw [isGlobalDriftPot_iff]
    refine ⟨hα0, hα1, hM, hLk, le_rfl, hb_norm, hb_sp, hb_tm,
      fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ _ _ ↦ by simp [mul_nonneg hLk (norm_nonneg _)],
      fun _ _ _ ↦ by simp [mul_nonneg hLk (Real.rpow_nonneg (abs_nonneg _) _)]⟩
  · rw [isGlobalDriftPot_iff]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hL_max : 0 ≤ max L_k (m : ℝ) := le_max_of_le_left hLk
    refine ⟨hα0, hα1, hM, hL_max, hm_nn, hb_norm,
      fun t x y ↦ (hb_sp t x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      fun t s x ↦ (hb_tm t s x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)),
      fun t x ↦ ⟨mul_nonneg hm_nn (hV_bd t x).1, mul_le_of_le_one_right hm_nn (hV_bd t x).2⟩,
      fun t x y ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg hm_nn]
        calc
          (m : ℝ) * |killingProfile Q k t x - killingProfile Q k t y|
            ≤ (m : ℝ) * (1 * ‖x - y‖) := mul_le_mul_of_nonneg_left (hV_sp t x y) hm_nn
          _ = (m : ℝ) * ‖x - y‖ := by ring
          _ ≤ max L_k (m : ℝ) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _),
      fun t s x ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg hm_nn]
        calc
          (m : ℝ) * |killingProfile Q k t x - killingProfile Q k s x|
            ≤ (m : ℝ) * (1 * |t - s| ^ α) := mul_le_mul_of_nonneg_left (hV_tm t s x) hm_nn
          _ = (m : ℝ) * |t - s| ^ α := by ring
          _ ≤ max L_k (m : ℝ) * |t - s| ^ α :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (abs_nonneg _) _)⟩

/-- Integral-kernel representation of `leviSemigroup` against `wholeSpacePenalizedKernel`. -/
theorem leviSemigroup_eq_integral_kernel
    {α M L K_V : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ} (hbV : IsGlobalDriftPot α M L K_V b V)
    {s u M_φ : ℝ} (hsu : s < u) (z : EuclideanSpace ℝ ι)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ) (hφ_bd : ∀ y, |φ y| ≤ M_φ) :
    leviSemigroup b V u φ s z = ∫ y, wholeSpacePenalizedKernel b V s z u y * φ y := by
  obtain ⟨hK_int, hduh_int, heq⟩ :=
    leviSemigroup_eq_integral_add hbV hsu z hφ_cont hφ_bd
  rw [heq, ← integral_add hK_int hduh_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [wholeSpacePenalizedKernel_of_lt hsu]
  ring

/-- Pointwise `[0, 1]` bounds for `penalizedVal` when `φ` takes values in `[0, 1]`. -/
theorem penalizedVal_bounds {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ) {u : ℝ}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ) (hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (s : ℝ) (z : EuclideanSpace ℝ ι) :
    0 ≤ penalizedVal Q b k m u φ s z ∧ penalizedVal Q b k m u φ s z ≤ 1 := by
  obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
  rcases lt_or_ge s u with hsu | hus
  · have hφ_bd : ∀ y, |φ y| ≤ 1 := fun y ↦ by
      rw [abs_of_nonneg (hφ_01 y).1]; exact (hφ_01 y).2
    rw [penalizedVal, leviSemigroup_eq_integral_kernel (hglob m) hsu z hφ_cont hφ_bd]
    have hp_int := integrable_wholeSpacePenalizedKernel (hglob m) hsu z
    have hp_nn : ∀ y, 0 ≤ wholeSpacePenalizedKernel (localizedDrift Q b k)
        (fun r w ↦ (m : ℝ) * killingProfile Q k r w) s z u y :=
      fun y ↦ wholeSpacePenalizedKernel_nonneg (hglob m) s z u y
    have hmul_int : Integrable (fun y ↦ wholeSpacePenalizedKernel (localizedDrift Q b k)
        (fun r w ↦ (m : ℝ) * killingProfile Q k r w) s z u y * φ y) := by
      refine (hp_int.mul_const 1).mono'
        (hp_int.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hp_nn y) (hφ_01 y).1)]
      exact mul_le_mul_of_nonneg_left (hφ_01 y).2 (hp_nn y)
    refine ⟨integral_nonneg fun y ↦ mul_nonneg (hp_nn y) (hφ_01 y).1, ?_⟩
    exact (integral_mono hmul_int hp_int fun y ↦
      mul_le_of_le_one_right (hp_nn y) (hφ_01 y).2).trans
      (integral_wholeSpacePenalizedKernel_le_one (hglob m) hsu z)
  · rw [penalizedVal, leviSemigroup_of_le hus]
    exact hφ_01 z

/-- Joint continuity of `penalizedVal Q b k m u φ` on `[a, u] × EuclideanSpace ℝ ι`. -/
theorem continuousOn_penalizedVal {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ) {a u : ℝ}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ) (hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) :
    ContinuousOn (Function.uncurry (penalizedVal Q b k m u φ)) (Icc a u ×ˢ Set.univ) := by
  obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
  have hφ_bd : ∀ y, |φ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hφ_01 y).1]; exact (hφ_01 y).2
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_abs_wholeSpacePenalizedKernel_le (hglob m)
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  rintro ⟨s₁, z₁⟩ ⟨hs₁, -⟩
  dsimp only at hs₁
  rcases hs₁.2.lt_or_eq with hs₁u | hs₁_eq
  · have hca : ContinuousAt (Function.uncurry (penalizedVal Q b k m u φ)) (s₁, z₁) := by
      set δ₀ : ℝ := (u - s₁) / 2
      have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hs₁u)
      set T₁ : ℝ := u - (s₁ - 1)
      have hT₁ : 0 < T₁ := by dsimp only [T₁]; linarith
      let U : Set (ℝ × EuclideanSpace ℝ ι) :=
        Ioo (s₁ - 1) ((s₁ + u) / 2) ×ˢ Metric.ball z₁ 1
      have hU_nhds : U ∈ 𝓝 (s₁, z₁) :=
        prod_mem_nhds
          (Ioo_mem_nhds (by linarith : s₁ - 1 < s₁) (by linarith : s₁ < (s₁ + u) / 2))
          (Metric.ball_mem_nhds z₁ zero_lt_one)
      set C_dom : ℝ := C * Real.exp (C * T₁) *
        (2 * T₁ / δ₀) ^ (d / 2) * Real.exp (1 / (4 * δ₀))
      have hdom_int : Integrable (fun y : EuclideanSpace ℝ ι ↦
          C_dom * TauCeti.heatKernel (2 * T₁) (y - z₁)) :=
        ((TauCeti.integrable_heatKernel (by positivity)).comp_sub_right z₁).const_mul C_dom
      have hca_int : ContinuousAt
          (fun p : ℝ × EuclideanSpace ℝ ι ↦
            ∫ y, wholeSpacePenalizedKernel (localizedDrift Q b k)
              (fun r w ↦ (m : ℝ) * killingProfile Q k r w) p.1 p.2 u y * φ y) (s₁, z₁) := by
        refine continuousAt_of_dominated
          (bound := fun y ↦ C_dom * TauCeti.heatKernel (2 * T₁) (y - z₁)) ?_ ?_ hdom_int ?_
        · filter_upwards [hU_nhds] with p hp
          have hm_y : Measurable (fun y : EuclideanSpace ℝ ι ↦ ((p.1, p.2), (u, y))) :=
            measurable_const.prodMk (measurable_const.prodMk measurable_id)
          exact (((measurable_wholeSpacePenalizedKernel (hglob m)).comp hm_y).mul
            hφ_cont.measurable).aestronglyMeasurable
        · filter_upwards [hU_nhds] with p hp
          refine Eventually.of_forall fun y ↦ ?_
          have hpu : p.1 < u := hp.1.2.trans (by linarith)
          have hτ_lo : δ₀ ≤ u - p.1 := by dsimp only [δ₀]; linarith [hp.1.2]
          have hτ_hi : u - p.1 ≤ T₁ := by dsimp only [T₁]; linarith [hp.1.1]
          have hhk_dom := heatKernel_le_dom_of_mem_Icc_of_ball hδ₀ hτ_lo hτ_hi (y := y) hp.2
          rw [Real.norm_eq_abs, abs_mul]
          have hp_y := hC_bd hpu p.2 y
          have hexp_le : Real.exp (C * (u - p.1)) ≤ Real.exp (C * T₁) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ_hi hC_pos.le)
          have h1 : |wholeSpacePenalizedKernel (localizedDrift Q b k)
              (fun r w ↦ (m : ℝ) * killingProfile Q k r w) p.1 p.2 u y| ≤
              C_dom * TauCeti.heatKernel (2 * T₁) (y - z₁) := by
            calc
              _ ≤ C * Real.exp (C * (u - p.1)) * TauCeti.heatKernel (u - p.1) (y - p.2) := hp_y
              _ ≤ C * Real.exp (C * T₁) *
                  ((2 * T₁ / δ₀) ^ (d / 2) * Real.exp (1 / (4 * δ₀)) *
                    TauCeti.heatKernel (2 * T₁) (y - z₁)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC_pos.le) hhk_dom
                  (TauCeti.heatKernel_pos (sub_pos.mpr hpu) _).le (by positivity)
              _ = C_dom * TauCeti.heatKernel (2 * T₁) (y - z₁) := by
                dsimp only [C_dom]; ring
          exact (mul_le_of_le_one_right (abs_nonneg _) (hφ_bd y)).trans h1
        · refine Eventually.of_forall fun y ↦ ?_
          have hopen : IsOpen
              {q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) | q.1.1 < q.2.1} :=
            isOpen_lt (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
          have hca_k := (continuousOn_wholeSpacePenalizedKernel (hglob m)).continuousAt
            (hopen.mem_nhds (x := ((s₁, z₁), (u, y))) hs₁u)
          have hpair : ContinuousAt
              (fun p : ℝ × EuclideanSpace ℝ ι ↦ (p, (u, y))) (s₁, z₁) :=
            (continuous_id.prodMk continuous_const).continuousAt
          exact (ContinuousAt.comp (x := (s₁, z₁)) hca_k hpair).mul continuousAt_const
      refine hca_int.congr ?_
      filter_upwards [hU_nhds] with p hp
      have hpu : p.1 < u := hp.1.2.trans (by linarith)
      exact (leviSemigroup_eq_integral_kernel (hglob m) hpu p.2 hφ_cont hφ_bd).symm
    exact hca.continuousWithinAt
  · subst hs₁_eq
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have htend := tendsto_integral_wholeSpacePenalizedKernel_mul (hglob m) s₁ z₁ hφ_cont
      ⟨1, hφ_bd⟩
    obtain ⟨δ₁, hδ₁, hnear₁⟩ := (Metric.tendsto_nhdsWithin_nhds.mp htend) ε hε
    obtain ⟨δ₂, hδ₂, hnear₂⟩ := Metric.continuous_iff.mp hφ_cont z₁ ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
    have hval_u : Function.uncurry (penalizedVal Q b k m s₁ φ) (s₁, z₁) = φ z₁ := by
      dsimp only [Function.uncurry, penalizedVal]
      exact leviSemigroup_of_le le_rfl
    rw [hval_u]
    rcases hp.1.2.lt_or_eq with hlt | heq
    · have hval_p : Function.uncurry (penalizedVal Q b k m s₁ φ) p =
          ∫ y, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) p.1 p.2 s₁ y * φ y :=
        leviSemigroup_eq_integral_kernel (hglob m) hlt p.2 hφ_cont hφ_bd
      rw [hval_p]
      exact hnear₁ hlt (hdist.trans_le (min_le_left _ _))
    · have hval_p : Function.uncurry (penalizedVal Q b k m s₁ φ) p = φ p.2 := by
        dsimp only [Function.uncurry, penalizedVal]
        exact leviSemigroup_of_le heq.ge
      rw [hval_p]
      have hz_dist : dist p.2 z₁ < δ₂ := by
        have h2 : dist p.2 z₁ ≤ dist p (s₁, z₁) := by
          rw [Prod.dist_eq]; exact le_max_right _ _
        exact h2.trans_lt (hdist.trans_le (min_le_right _ _))
      exact hnear₂ p.2 hz_dist

/-- On any strict sub-slab `[-1, t₁]` (`0 < t₁ < u`), `penalizedVal Q b k m u φ` agrees with an
element of `ParabolicC2HolderSpace` solving the backward penalized PDE. -/
theorem exists_parabolicC2Holder_penalizedVal [DecidableEq ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ)
    {t₁ u : ℝ} (ht₁0 : 0 < t₁) (ht₁u : t₁ < u)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ)
    (hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hφ_supp : ∃ k₀ : ℕ, ∀ y, φ y ≠ 0 → (u, y) ∈ domainExhaustion Q (2 * k₀ + 1)) :
    let γ := parabolicDriftExponent α
    have hat₁ : (-1 : ℝ) < t₁ := lt_trans (by norm_num) ht₁0
    ∃ U : ParabolicC2HolderSpace γ (EuclideanSpace ℝ ι) ℝ hat₁,
      (∀ p : slab (E := EuclideanSpace ℝ ι) (-1) t₁,
        U p = penalizedVal Q b k m u φ p.1.time p.1.space) ∧
      (∀ (s : Icc (-1 : ℝ) t₁) (z : EuclideanSpace ℝ ι),
        timeDerivL U (slabMk z s) +
          (1 / 2 : ℝ) * ∑ i : ι,
            spatialSecondFDerivL U (slabMk z s)
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
          spatialFDerivL U (slabMk z s) (localizedDrift Q b k s.1 z) -
          (m : ℝ) * killingProfile Q k s.1 z * U (slabMk z s) = 0) := by
  intro γ hat₁
  obtain ⟨L_k, hLk, _, hglob⟩ := exists_stage_drift_pot hb k
  have hg := hglob m
  obtain ⟨hα0, _, hM, hL_g, _, hb_norm, hb_sp, hb_tm, hV_bd, _, _⟩ :=
    isGlobalDriftPot_iff.mp hg
  have hφ_uc : UniformContinuous (fun z ↦ penalizedVal Q b k m u φ u z) := by
    have heq : (fun z ↦ penalizedVal Q b k m u φ u z) = φ :=
      funext fun z ↦ leviSemigroup_of_le le_rfl
    rw [heq]
    obtain ⟨k₀, hk₀⟩ := hφ_supp
    have hbdd_slice : Bornology.IsBounded (spaceTimeSlice Q u) :=
      isBounded_spaceTimeSlice hQ.isBounded u
    have hcs : HasCompactSupport φ := by
      have hsub : Function.support φ ⊆ closure (spaceTimeSlice Q u) := fun y hy ↦
        subset_closure (domainExhaustion_subset Q (2 * k₀ + 1) (hk₀ y hy))
      exact IsCompact.of_isClosed_subset hbdd_slice.isCompact_closure (isClosed_tsupport φ)
        (closure_minimal hsub isClosed_closure)
    exact hcs.uniformContinuous_of_continuous hφ_cont
  have hφ_bd : ∀ y, |φ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hφ_01 y).1]; exact (hφ_01 y).2
  have hV_sp : ∀ t x y,
      |(m : ℝ) * killingProfile Q k t x - (m : ℝ) * killingProfile Q k t y| ≤
        (m : ℝ) * ‖x - y‖ := fun t x y ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    simpa [one_mul] using
      mul_le_mul_of_nonneg_left (abs_killingProfile_sub_le_space Q k t x y) (Nat.cast_nonneg m)
  have hV_tm : ∀ t s x,
      |(m : ℝ) * killingProfile Q k t x - (m : ℝ) * killingProfile Q k s x| ≤
        (m : ℝ) * |t - s| ^ α := fun t s x ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    simpa [one_mul] using
      mul_le_mul_of_nonneg_left (abs_killingProfile_sub_le_time Q k hα0 hg.2.1 t s x)
        (Nat.cast_nonneg m)
  obtain ⟨U, b_h, c_h, hU_eq, hb_h, hc_h, hpde⟩ :=
    exists_parabolicC2Holder_of_backward_penalized_slab
      hat₁ ht₁u hα0 hM hL_g (Nat.cast_nonneg m)
      hb_norm hb_sp hb_tm hV_bd hV_sp hV_tm
      (continuousOn_penalizedVal hb k m hφ_cont hφ_01)
      (fun s _ z ↦ by
        have h01 := penalizedVal_bounds hb k m (u := u) hφ_cont hφ_01 s z
        rw [abs_of_nonneg h01.1]; exact h01.2)
      hφ_uc
      (fun s hs z ↦
        solvesPenalizedBackwardPDE_leviSemigroup hg hs.2 z hφ_cont zero_le_one hφ_bd)
  refine ⟨U, fun p ↦ (valueL_apply U p).symm.trans (hU_eq p), fun s z ↦ ?_⟩
  let p : slab (E := EuclideanSpace ℝ ι) (-1) t₁ := slabMk z s
  have hp0 := congrArg (fun f ↦ f p) hpde
  rw [euclideanBackwardParabolicOperatorL_apply, HolderSpace.zero_apply] at hp0
  have hsum_a : (∑ i : ι, ∑ j : ι, halfIdentityHolder γ (-1) t₁ i j p *
        spatialSecondFDerivL U p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      (1 / 2 : ℝ) * ∑ i : ι,
        spatialSecondFDerivL U p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [halfIdentityHolder_apply]
    · intro j _ hji
      simp [halfIdentityHolder_apply, hji.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hsum_b : (∑ i : ι, b_h i p * spatialFDerivL U p (EuclideanSpace.single i 1)) =
      spatialFDerivL U p (localizedDrift Q b k s.1 z) := by
    have hvec : localizedDrift Q b k s.1 z =
        ∑ i : ι, (localizedDrift Q b k s.1 z i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hvec, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, hb_h p i, time_slabMk, space_slabMk]
  have hc_p : c_h p = -((m : ℝ) * killingProfile Q k s.1 z) := by
    rw [hc_h p, time_slabMk, space_slabMk]
  rw [hsum_a, hsum_b, hc_p, valueL_apply] at hp0
  simpa [p, add_assoc, sub_eq_add_neg, neg_mul] using hp0

/-- Intermediate open exhaustion between `closure (domainExhaustion Q (2 * k + 1))` and
`domainExhaustion Q (2 * k + 2)`. -/
@[expose] def midExhaustion (Q : Set (ℝ × EuclideanSpace ℝ ι)) (k : ℕ) :
    Set (ℝ × EuclideanSpace ℝ ι) :=
  {q ∈ Q | (3 / 2 : ℝ) * (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)) < Metric.infDist q Qᶜ}

/-- `midExhaustion Q k` is open whenever `Q` is bounded and open. -/
theorem isOpen_midExhaustion {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    (hQ : IsBoundedOpenSpaceTime Q) (k : ℕ) : IsOpen (midExhaustion Q k) :=
  hQ.isOpen.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Qᶜ))

/-- `closure (domainExhaustion Q (2 * k + 1)) ⊆ midExhaustion Q k`. -/
theorem closure_domainExhaustion_subset_midExhaustion
    (Q : Set (ℝ × EuclideanSpace ℝ ι)) (k : ℕ) :
    closure (domainExhaustion Q (2 * k + 1)) ⊆ midExhaustion Q k := by
  have hclosed : IsClosed
      {q : ℝ × EuclideanSpace ℝ ι | (2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) ≤ Metric.infDist q Qᶜ} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt Qᶜ)
  have hsub : domainExhaustion Q (2 * k + 1) ⊆
      {q : ℝ × EuclideanSpace ℝ ι | (2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) ≤ Metric.infDist q Qᶜ} :=
    fun _ hq ↦ hq.2.le
  have hcl := closure_minimal hsub hclosed
  intro q hq
  have hle : (2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) ≤ Metric.infDist q Qᶜ := hcl hq
  have hpow : (2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) =
      2 * (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hsucc : (2 : ℝ) ^ (2 * k + 2) = 2 * (2 : ℝ) ^ (2 * k + 1) := by ring
    rw [hsucc, mul_inv_rev]; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)) := by positivity
  have hlt : (3 / 2 : ℝ) * (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ)) < Metric.infDist q Qᶜ := by
    linarith
  have hqQ : q ∈ Q := by
    by_contra hnot
    have h0 : Metric.infDist q Qᶜ = 0 := Metric.infDist_zero_of_mem hnot
    linarith
  exact ⟨hqQ, hlt⟩

private lemma exists_pos_le_killingProfile_of_notMem_midExhaustion
    (Q : Set (ℝ × EuclideanSpace ℝ ι)) (k : ℕ) :
    ∃ c_k > 0, ∀ s z, (s, z) ∉ midExhaustion Q k → c_k ≤ killingProfile Q k s z := by
  set r : ℝ := (2 : ℝ) ^ (-((2 * k + 2 : ℕ) : ℤ))
  have hr_pos : 0 < r := by positivity
  refine ⟨min 1 (r / 2), lt_min zero_lt_one (half_pos hr_pos), fun s z hnot ↦ ?_⟩
  classical
  rw [killingProfile_def]
  split_ifs with hne
  · refine min_le_min le_rfl ?_
    refine (Metric.le_infDist hne).mpr fun q hq ↦ ?_
    have hq_d : 2 * r < Metric.infDist q Qᶜ := by
      have hpow : (2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℤ)) = 2 * r := by
        dsimp only [r]
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        have hsucc : (2 : ℝ) ^ (2 * k + 2) = 2 * (2 : ℝ) ^ (2 * k + 1) := by ring
        rw [hsucc, mul_inv_rev]; ring
      linarith [hq.2]
    have hsz_le : Metric.infDist (s, z) Qᶜ ≤ (3 / 2 : ℝ) * r := by
      by_cases hmem : (s, z) ∈ Q
      · by_contra hgt
        exact hnot ⟨hmem, not_le.mp hgt⟩
      · rw [Metric.infDist_zero_of_mem hmem]
        positivity
    have htri := Metric.infDist_le_infDist_add_dist (x := q) (y := (s, z)) (s := Qᶜ)
    rw [dist_comm] at htri
    linarith
  · exact min_le_left _ _

/-- Uniform decay to `0` of `penalizedVal Q b k m u φ s₀ z₀` as `m → ∞` outside
`midExhaustion Q k` for `s₀ ∈ [0, t₁]` (`t₁ < u`). -/
theorem uniform_exterior_killing_penalizedVal
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ)
    {t₁ u : ℝ} (ht₁u : t₁ < u)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ) (hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ s₀ ∈ Icc (0 : ℝ) t₁, ∀ z₀ : EuclideanSpace ℝ ι,
        (s₀, z₀) ∉ midExhaustion Q k → penalizedVal Q b k m u φ s₀ z₀ ≤ η m := by
  obtain ⟨c_k, hc_pos, hc_le⟩ := exists_pos_le_killingProfile_of_notMem_midExhaustion Q k
  set δ : ℝ := c_k / 4
  have hδ : 0 < δ := by positivity
  set τ_min : ℝ := min δ ((u - t₁) / 2)
  have hτ_pos : 0 < τ_min := lt_min hδ (half_pos (sub_pos.mpr ht₁u))
  have hu_mid : t₁ + τ_min < u := by
    have hle : τ_min ≤ (u - t₁) / 2 := min_le_right _ _
    linarith
  have hφ_bd : ∀ y, |φ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hφ_01 y).1]; exact (hφ_01 y).2
  refine ⟨fun m ↦ killingBarrierBound ι M 1 δ τ_min ((m : ℝ) * (c_k / 2)),
    tendsto_killingBarrierBound_atTop hb.2.2.1 1 hδ hτ_pos (half_pos hc_pos),
    fun m hm s₀ hs₀ z₀ hnot ↦ ?_⟩
  obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  have hcont : ContinuousOn (Function.uncurry (penalizedVal Q b k m u φ))
      (Icc s₀ (s₀ + τ_min) ×ˢ Metric.closedBall z₀ δ) :=
    (continuousOn_penalizedVal hb k m (a := 0) hφ_cont hφ_01).mono fun p hp ↦
      ⟨⟨hs₀.1.trans hp.1.1, hp.1.2.trans (by linarith [hs₀.2, hu_mid])⟩, trivial⟩
  have hbar := le_killing_barrier_of_pot_ge (t₀ := s₀) (t₁ := s₀ + τ_min)
    (b := localizedDrift Q b k) (V := fun r w ↦ (m : ℝ) * killingProfile Q k r w)
    (v := penalizedVal Q b k m u φ)
    (by linarith) hδ zero_le_one hb.2.2.1 (mul_pos hm_pos (half_pos hc_pos)) hcont
    (fun s _ z _ ↦ (penalizedVal_bounds hb k m hφ_cont hφ_01 s z).2)
    (fun s _ z _ ↦ (hglob m).norm_drift_le s z)
    (fun s hs z hz ↦ by
      have hsp := abs_killingProfile_sub_le_space Q k s z z₀
      have htm := abs_killingProfile_sub_le_time Q k zero_lt_one le_rfl s s₀ z₀
      rw [Real.rpow_one, one_mul] at htm
      have hzn : ‖z - z₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have hsn : |s - s₀| < δ := by
        rw [abs_of_pos (sub_pos.mpr hs.1)]
        exact (sub_lt_iff_lt_add'.mpr hs.2).trans_le (min_le_left _ _)
      have hkp_z₀ : c_k ≤ killingProfile Q k s₀ z₀ := hc_le s₀ z₀ hnot
      have hkp_ge : c_k / 2 ≤ killingProfile Q k s z := by
        have h1 : killingProfile Q k s₀ z₀ - killingProfile Q k s z₀ ≤ |s - s₀| := by
          linarith [abs_sub_comm (killingProfile Q k s z₀) (killingProfile Q k s₀ z₀),
            le_abs_self (killingProfile Q k s₀ z₀ - killingProfile Q k s z₀), htm]
        have h2 : killingProfile Q k s z₀ - killingProfile Q k s z ≤ ‖z - z₀‖ := by
          linarith [abs_sub_comm (killingProfile Q k s z) (killingProfile Q k s z₀),
            le_abs_self (killingProfile Q k s z₀ - killingProfile Q k s z), hsp]
        dsimp only [δ] at hzn hsn
        linarith
      exact mul_le_mul_of_nonneg_left hkp_ge hm_pos.le)
    (fun s hs z _ ↦ by
      have hsu : s < u := lt_trans hs.2 (by linarith [hs₀.2, hu_mid])
      obtain ⟨v_s, hdt, hcd, hpde⟩ :=
        solvesPenalizedBackwardPDE_leviSemigroup (hglob m) hsu z hφ_cont zero_le_one hφ_bd
      exact ⟨v_s, hdt, hcd, le_of_eq hpde.symm⟩)
  simpa only [add_sub_cancel_left] using hbar

end PenalizedSemigroup

/-! ### 3. Filtered Multidimensional Brownian Increment and Maximal Bounds -/

section BrownianBounds

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Vector-valued Brownian motion assembled from coordinate real Brownian motions. -/
@[expose] def brownianVec (B : ι → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ B i s ω)

/-- Coordinate evaluation of `brownianVec`. -/
@[simp] theorem brownianVec_apply (B : ι → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) (i : ι) :
    brownianVec B s ω i = B i s ω := rfl

/-- Orthogonality of an `ℱ s`-measurable factor against a future Brownian coordinate increment. -/
theorem integral_mul_brownian_sub_eq_zero
    (hB : IsFilteredIndepPreBrownian ℱ B P) {s u : ℝ≥0} (hsu : s ≤ u)
    {f : Ω → ℝ} (hf_meas : Measurable[ℱ s] f) (i : ι) :
    ∫ ω, f ω * (B i u ω - B i s ω) ∂P = 0 := by
  have := hB.isProbabilityMeasure
  have hi := hB.coord_isFilteredPreBrownianReal i
  have hind : IndepFun f (fun ω ↦ B i u ω - B i s ω) P := hi.indepFun_sub hsu hf_meas
  have hmeas_f : AEStronglyMeasurable f P := (hf_meas.mono (ℱ.le s) le_rfl).aestronglyMeasurable
  have hmeas_b : AEStronglyMeasurable (fun ω ↦ B i u ω - B i s ω) P :=
    ((hi.adapted u).mono (ℱ.le u) le_rfl).sub ((hi.adapted s).mono (ℱ.le s) le_rfl)
      |>.aestronglyMeasurable
  have hzero_b : ∫ ω, (B i u ω - B i s ω) ∂P = 0 := by
    rw [integral_sub (hi.integrable_eval u) (hi.integrable_eval s), hi.integral_eval,
      hi.integral_eval, sub_self]
  rw [hind.integral_fun_mul_eq_mul_integral hmeas_f hmeas_b, hzero_b, mul_zero]

/-- Quadratic-variation expectation of an `ℱ s`-measurable factor times a pair of future Brownian
coordinate increments. -/
theorem integral_mul_brownian_sub_mul_sub [DecidableEq ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P) {s u : ℝ≥0} (hsu : s ≤ u)
    {f : Ω → ℝ} (hf_meas : Measurable[ℱ s] f) (i j : ι) :
    ∫ ω, f ω * ((B i u ω - B i s ω) * (B j u ω - B j s ω)) ∂P =
      (if i = j then ((u : ℝ) - (s : ℝ)) else 0) * ∫ ω, f ω ∂P := by
  have := hB.isProbabilityMeasure
  have hinc_indep := (hB.2.2.2 hsu).2
  have hind_vec : IndepFun f (fun ω k ↦ B k u ω - B k s ω) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hinc_indep.symm hf_meas.comap_le)
  have hprod_meas : Measurable (fun v : ι → ℝ ↦ v i * v j) :=
    (measurable_pi_apply i).mul (measurable_pi_apply j)
  have hind : IndepFun f (fun ω ↦ (B i u ω - B i s ω) * (B j u ω - B j s ω)) P :=
    hind_vec.comp measurable_id hprod_meas
  have hmeas_f : AEStronglyMeasurable f P := (hf_meas.mono (ℱ.le s) le_rfl).aestronglyMeasurable
  have hi := hB.coord_isFilteredPreBrownianReal i
  have hj := hB.coord_isFilteredPreBrownianReal j
  have hmeas_ij : AEStronglyMeasurable
      (fun ω ↦ (B i u ω - B i s ω) * (B j u ω - B j s ω)) P :=
    ((((hi.adapted u).mono (ℱ.le u) le_rfl).sub ((hi.adapted s).mono (ℱ.le s) le_rfl)).mul
      (((hj.adapted u).mono (ℱ.le u) le_rfl).sub
        ((hj.adapted s).mono (ℱ.le s) le_rfl))).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral hmeas_f hmeas_ij, mul_comm]
  congr 1
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    simpa [sq] using (hB.2.1 i).integral_sq_sub_of_le hsu
  · simp only [hij, ↓reduceIte]
    have hind_ij : IndepFun (fun ω ↦ B i u ω - B i s ω) (fun ω ↦ B j u ω - B j s ω) P :=
      (hB.2.2.2 hsu).1.indepFun hij
    have hmi : AEStronglyMeasurable (fun ω ↦ B i u ω - B i s ω) P :=
      (((hi.adapted u).mono (ℱ.le u) le_rfl).sub
        ((hi.adapted s).mono (ℱ.le s) le_rfl)).aestronglyMeasurable
    have hmj : AEStronglyMeasurable (fun ω ↦ B j u ω - B j s ω) P :=
      (((hj.adapted u).mono (ℱ.le u) le_rfl).sub
        ((hj.adapted s).mono (ℱ.le s) le_rfl)).aestronglyMeasurable
    rw [hind_ij.integral_fun_mul_eq_mul_integral hmi hmj,
      integral_sub (hi.integrable_eval u) (hi.integrable_eval s), hi.integral_eval,
      hi.integral_eval, sub_self, zero_mul]

/-- Second and fourth moment bounds for multidimensional filtered Brownian increments. -/
theorem integrable_norm_pow_brownianVec_sub [Fintype ι]
    (hB : IsFilteredIndepPreBrownian ℱ B P) {s u : ℝ≥0} (hsu : s ≤ u) :
    Integrable (fun ω ↦ ‖brownianVec B u ω - brownianVec B s ω‖ ^ 2) P ∧
    Integrable (fun ω ↦ ‖brownianVec B u ω - brownianVec B s ω‖ ^ 4) P ∧
    (∫ ω, ‖brownianVec B u ω - brownianVec B s ω‖ ^ 2 ∂P =
      (Fintype.card ι : ℝ) * ((u : ℝ) - (s : ℝ))) ∧
    (∫ ω, ‖brownianVec B u ω - brownianVec B s ω‖ ^ 4 ∂P ≤
      3 * (Fintype.card ι : ℝ) ^ 2 * ((u : ℝ) - (s : ℝ)) ^ 2) := by
  have := hB.isProbabilityMeasure
  have hnorm_sq : ∀ ω, ‖brownianVec B u ω - brownianVec B s ω‖ ^ 2 =
      ∑ i : ι, (B i u ω - B i s ω) ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [brownianVec, Real.norm_eq_abs, sq_abs]
  have hint_sq_i : ∀ i : ι, Integrable (fun ω ↦ (B i u ω - B i s ω) ^ 2) P := fun i ↦
    (hB.2.1 i).integrable_pow_sub s u 2
  have hint_4_i : ∀ i : ι, Integrable (fun ω ↦ (B i u ω - B i s ω) ^ 4) P := fun i ↦
    (hB.2.1 i).integrable_pow_sub s u 4
  have hint_sq : Integrable (fun ω ↦ ‖brownianVec B u ω - brownianVec B s ω‖ ^ 2) P := by
    simp_rw [hnorm_sq]
    exact integrable_finsetSum _ fun i _ ↦ hint_sq_i i
  have hnorm_4_le : ∀ ω, ‖brownianVec B u ω - brownianVec B s ω‖ ^ 4 ≤
      (Fintype.card ι : ℝ) * ∑ i : ι, (B i u ω - B i s ω) ^ 4 := fun ω ↦ by
    have h4 : ‖brownianVec B u ω - brownianVec B s ω‖ ^ 4 =
        (∑ i : ι, (B i u ω - B i s ω) ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hnorm_sq]
    rw [h4]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : ι ↦ (B i u ω - B i s ω) ^ 2)
    simpa [Finset.card_univ, ← pow_mul] using hcs
  have hmeas_vec : Measurable (fun ω ↦ brownianVec B u ω - brownianVec B s ω) := by
    have hu : Measurable (fun ω ↦ brownianVec B u ω) :=
      (WithLp.measurable_toLp 2 (ι → ℝ)).comp
        (measurable_pi_iff.mpr fun i ↦ ((hB.2.2.1 i u).mono (ℱ.le u) le_rfl))
    have hs : Measurable (fun ω ↦ brownianVec B s ω) :=
      (WithLp.measurable_toLp 2 (ι → ℝ)).comp
        (measurable_pi_iff.mpr fun i ↦ ((hB.2.2.1 i s).mono (ℱ.le s) le_rfl))
    exact hu.sub hs
  have hint_dom : Integrable
      (fun ω ↦ (Fintype.card ι : ℝ) * ∑ i : ι, (B i u ω - B i s ω) ^ 4) P :=
    (integrable_finsetSum _ fun i _ ↦ hint_4_i i).const_mul _
  have hint_4 : Integrable (fun ω ↦ ‖brownianVec B u ω - brownianVec B s ω‖ ^ 4) P :=
    hint_dom.mono' ((hmeas_vec.norm.pow_const 4).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
        exact hnorm_4_le ω)
  refine ⟨hint_sq, hint_4, ?_, ?_⟩
  · simp_rw [hnorm_sq]
    rw [integral_finsetSum _ fun i _ ↦ hint_sq_i i]
    have hsum : ∑ i : ι, ∫ ω, (B i u ω - B i s ω) ^ 2 ∂P =
        ∑ _i : ι, ((u : ℝ) - (s : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ (hB.2.1 i).integral_sq_sub_of_le hsu
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · refine (integral_mono hint_4 hint_dom hnorm_4_le).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_4_i i]
    have hsum : ∑ i : ι, ∫ ω, (B i u ω - B i s ω) ^ 4 ∂P =
        ∑ _i : ι, 3 * ((u : ℝ) - (s : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (hB.2.1 i).integral_pow_four_sub_of_le hsu
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- Doob `L^4` maximal tail bound for multidimensional filtered Brownian increments on `[s, u]`. -/
theorem measure_exists_norm_brownianVec_sub_ge_le [Fintype ι] [Nonempty ι]
    (hB_cont : ∀ i : ι, ∀ᵐ ω ∂P, Continuous (B i · ω))
    (hB_filt : IsFilteredIndepPreBrownian ℱ B P)
    {s u : ℝ≥0} (hsu : s ≤ u) {c : ℝ} (hc : 0 < c) :
    P { ω | ∃ r ∈ Icc s u, c ≤ ‖brownianVec B r ω - brownianVec B s ω‖ } ≤
      ENNReal.ofReal (3 * (Fintype.card ι : ℝ) ^ 3 * ((u : ℝ) - (s : ℝ)) ^ 2 / c ^ 4) := by
  have := hB_filt.isProbabilityMeasure
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set ε : ℝ≥0 := ⟨c / √d, by positivity⟩
  have hε_pos : (0 : ℝ) < (ε : ℝ) := div_pos hc (Real.sqrt_pos.mpr hd_pos)
  let h : ℝ≥0 := u - s
  have hsub_union : { ω | ∃ r ∈ Icc s u, c ≤ ‖brownianVec B r ω - brownianVec B s ω‖ } ⊆
      ⋃ i : ι, { ω | (ε : ℝ≥0∞) ≤ ⨆ τ ≤ h, ‖B i (s + τ) ω - B i s ω‖ₑ } := by
    intro ω ⟨r, hr, hge⟩
    have hsq_le : c ^ 2 ≤ ∑ i : ι, (B i r ω - B i s ω) ^ 2 := by
      have h1 : c ^ 2 ≤ ‖brownianVec B r ω - brownianVec B s ω‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (brownianVec B r ω - brownianVec B s ω)]) hge
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [brownianVec, Real.norm_eq_abs, sq_abs] using h1
    have hex : ∃ i : ι, (c / √d) ^ 2 ≤ (B i r ω - B i s ω) ^ 2 := by
      by_contra hnot
      push Not at hnot
      have hsum_lt : ∑ i : ι, (B i r ω - B i s ω) ^ 2 < ∑ _i : ι, (c / √d) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hnot i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow,
        Real.sq_sqrt hd_pos.le] at hsum_lt
      have hmul : d * (c ^ 2 / d) = c ^ 2 := mul_div_cancel₀ _ hd_pos.ne'
      linarith
    obtain ⟨i, hi_sq⟩ := hex
    refine mem_iUnion.mpr ⟨i, ?_⟩
    have hi_abs : (ε : ℝ) ≤ |B i r ω - B i s ω| := by
      have h1 : (ε : ℝ) ^ 2 ≤ |B i r ω - B i s ω| ^ 2 := by
        change (c / √d) ^ 2 ≤ |B i r ω - B i s ω| ^ 2
        simpa [sq_abs] using hi_sq
      nlinarith [abs_nonneg (B i r ω - B i s ω), hε_pos]
    set τ : ℝ≥0 := r - s
    have hτ_le : τ ≤ h := tsub_le_tsub_right hr.2 s
    have hsτ : s + τ = r := add_tsub_cancel_of_le hr.1
    have hle_iSup :
        ‖B i (s + τ) ω - B i s ω‖ₑ ≤ ⨆ τ' ≤ h, ‖B i (s + τ') ω - B i s ω‖ₑ :=
      le_iSup₂_of_le τ hτ_le le_rfl
    refine le_trans ?_ hle_iSup
    rw [hsτ, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hi_abs
  have hP_le : P { ω | ∃ r ∈ Icc s u, c ≤ ‖brownianVec B r ω - brownianVec B s ω‖ } ≤
      ∑ i : ι, P { ω | (ε : ℝ≥0∞) ≤ ⨆ τ ≤ h, ‖B i (s + τ) ω - B i s ω‖ₑ } := by
    refine (measure_mono hsub_union).trans ?_
    exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
  have hcoord : ∀ i : ι,
      P { ω | (ε : ℝ≥0∞) ≤ ⨆ τ ≤ h, ‖B i (s + τ) ω - B i s ω‖ₑ } ≤
        ENNReal.ofReal (3 * ((u : ℝ) - (s : ℝ)) ^ 2 / (ε : ℝ) ^ 4) := by
    intro i
    have hshift := (hB_filt.coord_isFilteredPreBrownianReal i).shift s
    have hmart := hshift.martingale
    have hrc : ∀ᵐ ω ∂P, ∀ τ < h,
        ContinuousWithinAt (fun τ' : ℝ≥0 ↦ B i (s + τ') ω - B i s ω) (Ioi τ) τ := by
      filter_upwards [hB_cont i] with ω hω τ _
      exact (((hω.comp (continuous_const.add continuous_id)).sub continuous_const).continuousAt
        ).continuousWithinAt
    have hmem4 : MemLp (fun ω ↦ B i (s + h) ω - B i s ω) (ENNReal.ofReal 4) P := by
      have h4 : (ENNReal.ofReal 4 : ℝ≥0∞) ≠ ∞ := by simp
      exact hshift.memLp_eval h h4
    have hdoob := hmart.rpow_mul_measure_le_iSup_eNorm_le_setIntegral (T := h) hrc ε
      (p := 4) (by norm_num) hmem4
    have hsh_eq : s + h = u := add_tsub_cancel_of_le hsu
    have hint_le :
        ∫ ω in { ω | (ε : ℝ≥0∞) ≤ ⨆ τ ≤ h, ‖B i (s + τ) ω - B i s ω‖ₑ },
          ‖B i (s + h) ω - B i s ω‖ ^ (4 : ℝ) ∂P ≤
        3 * ((u : ℝ) - (s : ℝ)) ^ 2 := by
      have hpow_eq : (fun ω ↦ ‖B i (s + h) ω - B i s ω‖ ^ (4 : ℝ)) =
          fun ω ↦ (B i u ω - B i s ω) ^ 4 := by
        ext ω
        rw [hsh_eq, Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [hpow_eq]
      have hint4 : Integrable (fun ω ↦ (B i u ω - B i s ω) ^ 4) P :=
        (hB_filt.2.1 i).integrable_pow_sub s u 4
      have hnonneg : 0 ≤ fun ω ↦ (B i u ω - B i s ω) ^ 4 := fun ω ↦ by positivity
      calc
        ∫ ω in { ω | (ε : ℝ≥0∞) ≤ ⨆ τ ≤ h, ‖B i (s + τ) ω - B i s ω‖ₑ },
            (B i u ω - B i s ω) ^ 4 ∂P
          ≤ ∫ ω, (B i u ω - B i s ω) ^ 4 ∂P :=
            setIntegral_le_integral hint4 (Eventually.of_forall hnonneg)
        _ = 3 * ((u : ℝ) - (s : ℝ)) ^ 2 :=
            (hB_filt.2.1 i).integral_pow_four_sub_of_le hsu
    have hdoob' : (ε : ℝ≥0∞) ^ (4 : ℝ) *
        P { ω | (ε : ℝ≥0∞) ≤ ⨆ τ ≤ h, ‖B i (s + τ) ω - B i s ω‖ₑ } ≤
        ENNReal.ofReal (3 * ((u : ℝ) - (s : ℝ)) ^ 2) :=
      hdoob.trans (ENNReal.ofReal_le_ofReal hint_le)
    have hε4_eq : (ε : ℝ≥0∞) ^ (4 : ℝ) = ENNReal.ofReal ((ε : ℝ) ^ 4) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hε_pos,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hε4_ne0 : ((ε : ℝ≥0∞) ^ (4 : ℝ)) ≠ 0 := by
      rw [hε4_eq]
      exact (ENNReal.ofReal_pos.mpr (pow_pos hε_pos 4)).ne'
    have hε4_top : ((ε : ℝ≥0∞) ^ (4 : ℝ)) ≠ ∞ := by
      rw [hε4_eq]
      exact ENNReal.ofReal_ne_top
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hε4_ne0) (Or.inl hε4_top)] at hdoob'
    refine hdoob'.trans_eq ?_
    rw [hε4_eq, ← ENNReal.ofReal_div_of_pos (pow_pos hε_pos 4)]
  refine hP_le.trans ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have hε4 : (ε : ℝ) ^ 4 = c ^ 4 / d ^ 2 := by
    change (c / √d) ^ 4 = c ^ 4 / d ^ 2
    rw [div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Real.sq_sqrt hd_pos.le]
  rw [hε4]
  field_simp [hd_pos.ne', hc.ne']
  ring

/-- Integrable running-supremum bound for multidimensional filtered Brownian motion increments
on `[s, u]`. -/
theorem exists_sup_norm_brownianVec_sub_bound [Fintype ι]
    (hB_cont : ∀ i : ι, ∀ᵐ ω ∂P, Continuous (B i · ω))
    (hB_filt : IsFilteredIndepPreBrownian ℱ B P)
    {s u : ℝ≥0} (hsu : s < u) :
    ∃ S : Ω → ℝ, Integrable S P ∧
      (∀ ω, 0 ≤ S ω) ∧
      (∀ᵐ ω ∂P, ∀ r ∈ Icc s u, ‖brownianVec B r ω - brownianVec B s ω‖ ≤ S ω) ∧
      ∫ ω, S ω ∂P ≤ (5 / 2 : ℝ) * (Fintype.card ι : ℝ) * √((u : ℝ) - (s : ℝ)) := by
  have := hB_filt.isProbabilityMeasure
  let h : ℝ≥0 := u - s
  have hh_pos : 0 < (u : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hsu)
  have hsh_eq : s + h = u := add_tsub_cancel_of_le hsu.le
  let S_i : ι → Ω → ℝ := fun i ω ↦ (⨆ τ ≤ h, ‖B i (s + τ) ω - B i s ω‖ₑ).toReal
  have hSi_prop : ∀ i : ι, Integrable (S_i i) P ∧
      (∀ᵐ ω ∂P, ∀ r ∈ Icc s u, |B i r ω - B i s ω| ≤ S_i i ω) ∧
      ∫ ω, S_i i ω ∂P ≤ (5 / 2 : ℝ) * √((u : ℝ) - (s : ℝ)) := by
    intro i
    have hshift := (hB_filt.coord_isFilteredPreBrownianReal i).shift s
    have hmart := hshift.martingale
    have hrc : ∀ᵐ ω ∂P, ∀ τ < h,
        ContinuousWithinAt (fun τ' : ℝ≥0 ↦ B i (s + τ') ω - B i s ω) (Ioi τ) τ := by
      filter_upwards [hB_cont i] with ω hω τ _
      exact (((hω.comp (continuous_const.add continuous_id)).sub continuous_const).continuousAt
        ).continuousWithinAt
    have hmem2 : MemLp (fun ω ↦ B i (s + h) ω - B i s ω) 2 P :=
      hshift.memLp_eval h (by simp)
    have hmem2_sup : MemLp (S_i i) 2 P :=
      hmart.memLp_toReal_iSup_eNorm (T := h) hrc (p := 2) (by norm_num) (by simp) hmem2
    have hint1 : Integrable (S_i i) P := hmem2_sup.integrable one_le_two
    have hint2 : Integrable (fun ω ↦ S_i i ω ^ 2) P := hmem2_sup.integrable_sq
    have hdoob2 := hmart.integral_toReal_iSup_eNorm_rpow_le (T := h) hrc (p := 2) one_lt_two
      (by simpa [ENNReal.ofReal_ofNat] using hmem2)
    have hsq_eq : ∫ ω, S_i i ω ^ 2 ∂P ≤ 4 * ((u : ℝ) - (s : ℝ)) := by
      have hl : (fun ω ↦ S_i i ω ^ 2) =
          fun ω ↦ (⨆ τ ≤ h, ‖B i (s + τ) ω - B i s ω‖ₑ).toReal ^ (2 : ℝ) := by
        ext ω; exact (Real.rpow_two _).symm
      have hr : (∫ ω, ‖B i (s + h) ω - B i s ω‖ ^ (2 : ℝ) ∂P) = (u : ℝ) - (s : ℝ) := by
        have h1 : (fun ω ↦ ‖B i (s + h) ω - B i s ω‖ ^ (2 : ℝ)) =
            fun ω ↦ (B i u ω - B i s ω) ^ 2 := by
          ext ω; rw [hsh_eq, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        rw [h1]
        exact (hB_filt.2.1 i).integral_sq_sub_of_le hsu.le
      rw [hl]
      refine hdoob2.trans_eq ?_
      rw [hr]
      norm_num
    have hle_ae : ∀ᵐ ω ∂P, ∀ r ∈ Icc s u, |B i r ω - B i s ω| ≤ S_i i ω := by
      filter_upwards [hB_cont i] with ω hω r hr
      have hcont_seg : ContinuousOn (fun τ : ℝ≥0 ↦ |B i (s + τ) ω - B i s ω|) (Icc 0 h) :=
        (((hω.comp (continuous_const.add continuous_id)).sub continuous_const).abs).continuousOn
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_seg
      have htop : (⨆ τ ≤ h, ‖B i (s + τ) ω - B i s ω‖ₑ) ≠ ∞ := by
        refine ne_of_lt (lt_of_le_of_lt (iSup₂_le fun τ hτ ↦ ?_) (ENNReal.ofReal_lt_top (r := M)))
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal
          (by simpa [Real.norm_eq_abs] using hM τ ⟨zero_le, hτ⟩)
      set τ : ℝ≥0 := r - s
      have hτ_le : τ ≤ h := tsub_le_tsub_right hr.2 s
      have hsτ : s + τ = r := add_tsub_cancel_of_le hr.1
      have hle_e :
          ENNReal.ofReal |B i r ω - B i s ω| ≤ ⨆ τ' ≤ h, ‖B i (s + τ') ω - B i s ω‖ₑ := by
        rw [← hsτ, ← Real.eNorm_eq_ofReal_abs]
        exact le_iSup₂_of_le τ hτ_le le_rfl
      exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm.le.trans
        (ENNReal.toReal_mono htop hle_e)
    have hsqrt_pos : 0 < √((u : ℝ) - (s : ℝ)) := Real.sqrt_pos.mpr hh_pos
    have hpw : ∀ ω, S_i i ω ≤
        √((u : ℝ) - (s : ℝ)) / 2 + S_i i ω ^ 2 / (2 * √((u : ℝ) - (s : ℝ))) := fun ω ↦ by
      have hsq : 0 ≤ (S_i i ω - √((u : ℝ) - (s : ℝ))) ^ 2 := sq_nonneg _
      have hsq2 : √((u : ℝ) - (s : ℝ)) ^ 2 = (u : ℝ) - (s : ℝ) := Real.sq_sqrt hh_pos.le
      rw [div_add_div _ _ (by positivity) (by positivity)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hint_rhs : Integrable
        (fun ω ↦ √((u : ℝ) - (s : ℝ)) / 2 +
          S_i i ω ^ 2 / (2 * √((u : ℝ) - (s : ℝ)))) P :=
      (integrable_const _).add (hint2.div_const _)
    have hint_bd : ∫ ω, S_i i ω ∂P ≤ (5 / 2 : ℝ) * √((u : ℝ) - (s : ℝ)) := by
      calc
        ∫ ω, S_i i ω ∂P
          ≤ ∫ ω, (√((u : ℝ) - (s : ℝ)) / 2 +
              S_i i ω ^ 2 / (2 * √((u : ℝ) - (s : ℝ)))) ∂P :=
            integral_mono hint1 hint_rhs hpw
        _ = √((u : ℝ) - (s : ℝ)) / 2 +
              (∫ ω, S_i i ω ^ 2 ∂P) / (2 * √((u : ℝ) - (s : ℝ))) := by
            rw [integral_add (integrable_const _) (hint2.div_const _), integral_const,
              probReal_univ, one_smul, integral_div]
        _ ≤ √((u : ℝ) - (s : ℝ)) / 2 +
              (4 * ((u : ℝ) - (s : ℝ))) / (2 * √((u : ℝ) - (s : ℝ))) := by
            gcongr
        _ = (5 / 2 : ℝ) * √((u : ℝ) - (s : ℝ)) := by
            field_simp [hsqrt_pos.ne']
            rw [Real.sq_sqrt hh_pos.le]
            ring
    exact ⟨hint1, hle_ae, hint_bd⟩
  refine ⟨fun ω ↦ ∑ i : ι, S_i i ω, integrable_finsetSum _ fun i _ ↦ (hSi_prop i).1,
    fun ω ↦ Finset.sum_nonneg fun i _ ↦ ENNReal.toReal_nonneg, ?_, ?_⟩
  · have hall : ∀ᵐ ω ∂P, ∀ i : ι, ∀ r ∈ Icc s u, |B i r ω - B i s ω| ≤ S_i i ω :=
      ae_all_iff.mpr fun i ↦ (hSi_prop i).2.1
    filter_upwards [hall] with ω hω r hr
    have hnorm_le : ‖brownianVec B r ω - brownianVec B s ω‖ ≤
        ∑ i : ι, |B i r ω - B i s ω| := by
      have hsq : ‖brownianVec B r ω - brownianVec B s ω‖ ^ 2 ≤
          (∑ i : ι, |B i r ω - B i s ω|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : ∑ i : ι, ‖(brownianVec B r ω - brownianVec B s ω) i‖ ^ 2 =
            ∑ i : ι, |B i r ω - B i s ω| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [brownianVec, Real.norm_eq_abs]
        rw [h1]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      nlinarith [norm_nonneg (brownianVec B r ω - brownianVec B s ω),
        Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ abs_nonneg (B i r ω - B i s ω))]
    exact hnorm_le.trans (Finset.sum_le_sum fun i _ ↦ hω i r hr)
  · rw [integral_finsetSum _ fun i _ ↦ (hSi_prop i).1]
    calc
      ∑ i : ι, ∫ ω, S_i i ω ∂P
        ≤ ∑ _i : ι, (5 / 2 : ℝ) * √((u : ℝ) - (s : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ (hSi_prop i).2.2
      _ = (5 / 2 : ℝ) * (Fintype.card ι : ℝ) * √((u : ℝ) - (s : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end BrownianBounds

end PaperLib.ProbabilityTheory

