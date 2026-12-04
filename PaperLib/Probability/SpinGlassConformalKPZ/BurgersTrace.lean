/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Mollifier $L^1$ Convergence and Initial Trace for Kruzhkov Solutions

This module develops the smooth even mollifier built from `Real.smoothTransition`, proves $L^1$
convergence of mollifier averages on $\mathbb{R}$ and $\mathbb{R}^2$, and establishes the
initial-time $L^1_{\mathrm{loc}}$ trace estimate for bounded Kruzhkov entropy solutions of
$\partial_t \rho + \partial_u(\rho(1 - \rho)) = 0$.

## Main results

- `ProbabilityTheory.tendsto_L1_mol_prod`: $L^1$ approximation by the 2D smooth mollifier.
- `ProbabilityTheory.kruzhkov_ineq_swap`: Fubini-swapped form of the Kruzhkov entropy inequality.
- `ProbabilityTheory.initial_trace_st'`: initial-time $L^1_{\mathrm{loc}}$ trace estimate.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Flux Lipschitz Bounds & Smooth Symmetric Mollifier -/

section MollifierHelpers

lemma abs_tasepFlux_sub_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : |tasepFlux x - tasepFlux y| ≤ |x - y| := by
  have hfac : tasepFlux x - tasepFlux y = (x - y) * (1 - x - y) := by
    rw [tasepFlux_def, tasepFlux_def]; ring
  rw [hfac, abs_mul]
  have hbd : |1 - x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2, hy.2], by linarith [hx.1, hy.1]⟩
  nlinarith [abs_nonneg (x - y)]

lemma abs_kruzhkovEntropyFlux_le {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : |kruzhkovEntropyFlux a b| ≤ |b - a| := by
  rw [kruzhkovEntropyFlux_def]
  split_ifs
  · exact abs_tasepFlux_sub_le hb ha
  · rw [← neg_sub (tasepFlux b) (tasepFlux a), abs_neg]
    exact abs_tasepFlux_sub_le hb ha

lemma abs_kruzhkovEntropyFlux_sub_le {a b b' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) :
    |kruzhkovEntropyFlux a b - kruzhkovEntropyFlux a b'| ≤ |b - b'| := by
  rw [kruzhkovEntropyFlux_def, kruzhkovEntropyFlux_def]
  split_ifs with h1 h2 h2
  · have : (tasepFlux b - tasepFlux a) - (tasepFlux b' - tasepFlux a) =
        tasepFlux b - tasepFlux b' := by ring
    rw [this]; exact abs_tasepFlux_sub_le hb hb'
  · have hlt : b' < a := not_le.mp h2
    have hsplit : (tasepFlux b - tasepFlux a) - (tasepFlux a - tasepFlux b') =
        (tasepFlux b - tasepFlux a) + (tasepFlux b' - tasepFlux a) := by ring
    rw [hsplit]
    calc |(tasepFlux b - tasepFlux a) + (tasepFlux b' - tasepFlux a)|
        ≤ |tasepFlux b - tasepFlux a| + |tasepFlux b' - tasepFlux a| := abs_add_le _ _
      _ ≤ |b - a| + |b' - a| :=
          add_le_add (abs_tasepFlux_sub_le hb ha) (abs_tasepFlux_sub_le hb' ha)
      _ = (b - a) + (a - b') := by
          rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; ring
      _ = |b - b'| := by rw [abs_of_nonneg (by linarith)]; ring
  · have hlt : b < a := not_le.mp h1
    have hsplit : (tasepFlux a - tasepFlux b) - (tasepFlux b' - tasepFlux a) =
        (tasepFlux a - tasepFlux b) + (tasepFlux a - tasepFlux b') := by ring
    rw [hsplit]
    calc |(tasepFlux a - tasepFlux b) + (tasepFlux a - tasepFlux b')|
        ≤ |tasepFlux a - tasepFlux b| + |tasepFlux a - tasepFlux b'| := abs_add_le _ _
      _ ≤ |a - b| + |a - b'| :=
          add_le_add (abs_tasepFlux_sub_le ha hb) (abs_tasepFlux_sub_le ha hb')
      _ = (a - b) + (b' - a) := by
          rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]; ring
      _ = |b - b'| := by rw [abs_of_neg (by linarith)]; ring
  · have : (tasepFlux a - tasepFlux b) - (tasepFlux a - tasepFlux b') =
        tasepFlux b' - tasepFlux b := by ring
    rw [this, abs_sub_comm b b']; exact abs_tasepFlux_sub_le hb' hb

/-- Derivative of `Real.smoothTransition`, serving as a smooth unit-mass bump on `[0, 1]`. -/
noncomputable def st' (x : ℝ) : ℝ := deriv Real.smoothTransition x

lemma st_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  simp only [Real.smoothTransition, sub_sub_cancel]
  have hd : 0 < expNegInvGlue x + expNegInvGlue (1 - x) := Real.smoothTransition.pos_denom x
  have hd' : expNegInvGlue (1 - x) + expNegInvGlue x ≠ 0 := by linarith
  field_simp [hd.ne', hd']
  ring

lemma contDiff_st' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) st' := by
  have h : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) Real.smoothTransition := by
    simpa using Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  exact h.deriv'

lemma hasDerivAt_st (x : ℝ) : HasDerivAt Real.smoothTransition (st' x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt

lemma st'_nonneg (x : ℝ) : 0 ≤ st' x := by
  have hd := hasDerivAt_st x
  have hsl : Tendsto (fun y ↦ (y - x)⁻¹ * (Real.smoothTransition y - Real.smoothTransition x))
      (nhdsWithin x (Ioi x)) (nhds (st' x)) := by
    have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.smoothTransition (x + t) -
        Real.smoothTransition x)) (nhdsWithin 0 (Ioi 0)) (nhds (st' x)) := by
      simpa [smul_eq_mul] using hd.tendsto_slope_zero_right
    have hcomp : Tendsto (fun y : ℝ ↦ y - x) (nhdsWithin x (Ioi x)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun y hy ↦
        sub_pos.mpr hy⟩
      have hc : Continuous (fun y : ℝ ↦ y - x) := continuous_id.sub continuous_const
      simpa [sub_self] using (hc.tendsto x).mono_left nhdsWithin_le_nhds
    exact (h1.comp hcomp).congr fun y ↦ by simp [add_sub_cancel]
  refine ge_of_tendsto hsl (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hy).le)
    (sub_nonneg.mpr (Real.smoothTransition.monotone hy.le))

@[simp]
lemma st'_one_sub (x : ℝ) : st' (1 - x) = st' x := by
  have h1 : HasDerivAt (fun y ↦ Real.smoothTransition (1 - y)) (-st' (1 - x)) x := by
    have hb : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    simpa [Function.comp_def] using (hasDerivAt_st (1 - x)).comp x hb
  have h2 : HasDerivAt (fun y ↦ 1 - Real.smoothTransition y) (-st' x) x :=
    (hasDerivAt_st x).const_sub (1 : ℝ)
  have heq : (fun y ↦ Real.smoothTransition (1 - y)) = (fun y ↦ 1 - Real.smoothTransition y) :=
    funext st_one_sub
  rw [heq] at h1
  linarith [h1.unique h2]

lemma st'_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : st' x = 0 := by
  have hlt : ∀ y : ℝ, y < 0 → st' y = 0 := fun y hy ↦ by
    have hev : Real.smoothTransition =ᶠ[nhds y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hy] with z hz
      exact Real.smoothTransition.zero_of_nonpos hz.le
    dsimp only [st']; rw [hev.deriv_eq, deriv_const]
  rcases hx.lt_or_eq with h | rfl
  · exact hlt x h
  · have hlim : Tendsto (fun n : ℕ ↦ st' (-(1 / ((n : ℝ) + 1)))) atTop (nhds (st' 0)) := by
      refine (contDiff_st'.continuous.tendsto 0).comp ?_
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have hz : (fun n : ℕ ↦ st' (-(1 / ((n : ℝ) + 1)))) = fun _ ↦ 0 :=
      funext fun n ↦ hlt _ (neg_lt_zero.mpr (by positivity))
    rw [hz] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma st'_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : st' x = 0 := by
  rw [← st'_one_sub]
  exact st'_eq_zero_of_nonpos (by linarith)

lemma exists_st'_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, st' x ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    contDiff_st'.continuous.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have h1 := hM x hx
    rw [Real.norm_of_nonneg (st'_nonneg x)] at h1
    exact h1.trans (le_max_left M 0)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h1 | h1
    · rw [st'_eq_zero_of_nonpos h1.le]; exact le_max_right M 0
    · rw [st'_eq_zero_of_one_le h1.le]; exact le_max_right M 0

lemma integral_st' : ∫ x : ℝ, st' x = 1 := by
  have hout : ∀ x ∉ Ioc (0 : ℝ) 1, st' x = 0 := fun x hx ↦ by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · exact st'_eq_zero_of_nonpos h
    · exact st'_eq_zero_of_one_le h.le
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.smoothTransition) (f' := st') (a := (0 : ℝ)) (b := 1)
    (fun x _ ↦ hasDerivAt_st x) (contDiff_st'.continuous.intervalIntegrable 0 1)
  rw [hftc, Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero]

lemma integral_st'_Icc : ∫ x in (0 : ℝ)..1, st' x = 1 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.smoothTransition) (f' := st') (a := (0 : ℝ)) (b := 1)
    (fun x _ ↦ hasDerivAt_st x) (contDiff_st'.continuous.intervalIntegrable 0 1)
  rw [hftc, Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero]

/-- Even smooth unit-mass mollifier of width `δ` supported in `[-δ / 2, δ / 2]`. -/
noncomputable def mol (δ x : ℝ) : ℝ := (1 / δ) * st' (x / δ + 1 / 2)

lemma mol_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 ≤ mol δ x :=
  mul_nonneg (by positivity) (st'_nonneg _)

@[simp]
lemma mol_even (δ x : ℝ) : mol δ (-x) = mol δ x := by
  dsimp only [mol]
  congr 1
  have h1 : 1 - (x / δ + 1 / 2) = -x / δ + 1 / 2 := by ring
  rw [← h1, st'_one_sub]

lemma mol_eq_zero_of_abs {δ x : ℝ} (hδ : 0 < δ) (hx : δ / 2 ≤ |x|) : mol δ x = 0 := by
  dsimp only [mol]
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    have hge : 1 ≤ x / δ + 1 / 2 := by
      have : 1 / 2 ≤ x / δ := (le_div_iff₀ hδ).mpr (by linarith)
      linarith
    rw [st'_eq_zero_of_one_le hge, mul_zero]
  · rw [abs_of_neg hx0] at hx
    have hle : x / δ + 1 / 2 ≤ 0 := by
      have : x / δ ≤ -(1 / 2) := by
        rw [le_neg, ← neg_div]; exact (le_div_iff₀ hδ).mpr (by linarith)
      linarith
    rw [st'_eq_zero_of_nonpos hle, mul_zero]

lemma exists_mol_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, mol δ x ≤ C := by
  obtain ⟨Cs, hCs0, hCs⟩ := exists_st'_bound
  refine ⟨(1 / δ) * Cs, by positivity, fun x ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left (hCs _) (by positivity)

lemma contDiff_mol (δ : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mol δ) :=
  contDiff_const.mul (contDiff_st'.comp ((contDiff_id.div_const δ).add contDiff_const))

lemma hasCompactSupport_mol {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (mol δ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(δ / 2)) (b := δ / 2)) fun x hx ↦ ?_
  by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  have hge : δ / 2 ≤ |x| := by
    rcases hnot with h | h
    · exact (by linarith : δ / 2 ≤ -x).trans (neg_le_abs x)
    · exact (by linarith : δ / 2 ≤ x).trans (le_abs_self x)
  exact hx (mol_eq_zero_of_abs hδ hge)

lemma integral_mol {δ : ℝ} (hδ : 0 < δ) : ∫ x : ℝ, mol δ x = 1 := by
  dsimp only [mol]
  rw [integral_const_mul]
  have h1 : (∫ x : ℝ, st' (x / δ + 1 / 2)) = |δ| * ∫ y : ℝ, st' (y + 1 / 2) := by
    simpa [smul_eq_mul] using Measure.integral_comp_div (fun y : ℝ ↦ st' (y + 1 / 2)) δ
  rw [h1, abs_of_pos hδ, integral_add_right_eq_self st' (1 / 2), integral_st', mul_one]
  field_simp [hδ.ne']

lemma integrable_of_bounded_support {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsFiniteMeasureOnCompacts μ] {f : E → ℝ} {K : Set E} (hK : IsCompact K) (C : ℝ)
    (hm : AEStronglyMeasurable f μ) (hbd : ∀ x, |f x| ≤ C) (hout : ∀ x ∉ K, f x = 0) :
    Integrable f μ := by
  have h1 : IntegrableOn f K μ :=
    (integrableOn_const (C := C) (hs := hK.measure_lt_top.ne)).mono' hm.restrict
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hbd x)
  rw [← integrableOn_univ]
  have hcompl : IntegrableOn f Kᶜ μ := by
    refine (integrableOn_zero (μ := μ) (s := Kᶜ)).congr_fun (fun x hx ↦ (hout x hx).symm)
      hK.measurableSet.compl
  simpa [union_compl_self] using h1.union hcompl

lemma abs_gt_of_not_mem_Icc {R x : ℝ} (hx : x ∉ Icc (-R) R) : R < |x| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact (by linarith : R < -x).trans_le (neg_le_abs x)
  · exact h.trans_le (le_abs_self x)

private lemma setIntegral_le_const_mul {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} {f : E → ℝ} {C : ℝ} (hs : μ s < ∞) (hf_nn : ∀ x ∈ s, 0 ≤ f x)
    (hf_le : ∀ x ∈ s, f x ≤ C) : (∫ x in s, f x ∂μ) ≤ C * (μ s).toReal := by
  have h1 := norm_setIntegral_le_of_norm_le_const hs (f := f) (C := C) fun x hx ↦ by
    rw [Real.norm_of_nonneg (hf_nn x hx)]; exact hf_le x hx
  rw [Real.norm_eq_abs, Measure.real_def] at h1
  exact (le_abs_self _).trans h1

end MollifierHelpers

/-! ### 2. $L^1$ Continuity of Translation and Mollifier Averages -/

section TranslationL1

private lemma tendsto_L1_translate {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.Regular] [μ.IsAddRightInvariant] {f : E → ℝ} (hf : Integrable f μ) :
    Tendsto (fun z : E ↦ ∫ x : E, |f (x - z) - f x| ∂μ) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨g, hg_supp, hg_err, hg_cont, hg_int⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le hε3
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : E)
  set K : Set E := Metric.closedBall (0 : E) (max R 0 + 1)
  have hK_fin : μ K < ∞ := (isCompact_closedBall (0 : E) (max R 0 + 1)).measure_lt_top
  set M : ℝ := (μ K).toReal + 1
  have hM_pos : 0 < M := by positivity
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp huc (ε / (3 * M)) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun z hz ↦ ?_⟩
  rw [dist_zero_right] at hz ⊢
  have hz_d : ‖z‖ < δ₀ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_right _ _)
  have hf_shift : Integrable (fun x ↦ f (x - z)) μ := hf.comp_sub_right z
  have hg_shift : Integrable (fun x ↦ g (x - z)) μ := hg_int.comp_sub_right z
  have h1 : Integrable (fun x ↦ |f (x - z) - g (x - z)|) μ := (hf_shift.sub hg_shift).abs
  have h2 : Integrable (fun x ↦ |g (x - z) - g x|) μ := (hg_shift.sub hg_int).abs
  have h3 : Integrable (fun x ↦ |g x - f x|) μ := (hg_int.sub hf).abs
  have h12 : Integrable (fun x ↦ |f (x - z) - g (x - z)| + |g (x - z) - g x|) μ := h1.add h2
  have htri : (∫ x, |f (x - z) - f x| ∂μ) ≤
      (∫ x, |f (x - z) - g (x - z)| ∂μ) + (∫ x, |g (x - z) - g x| ∂μ) +
        (∫ x, |g x - f x| ∂μ) := by
    rw [← integral_add h1 h2, ← integral_add h12 h3]
    refine integral_mono (hf_shift.sub hf).abs (h12.add h3) fun x ↦ ?_
    linarith [abs_sub_le (f (x - z)) (g (x - z)) (f x), abs_sub_le (g (x - z)) (g x) (f x)]
  have hterm1 : (∫ x, |f (x - z) - g (x - z)| ∂μ) ≤ ε / 3 := by
    have heq : (∫ x, |f (x - z) - g (x - z)| ∂μ) = ∫ x, ‖f x - g x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using
        integral_sub_right_eq_self (μ := μ) (fun x ↦ |f x - g x|) z
    rw [heq]; exact hg_err
  have hterm3 : (∫ x, |g x - f x| ∂μ) ≤ ε / 3 := by
    have heq : (∫ x, |g x - f x| ∂μ) = ∫ x, ‖f x - g x‖ ∂μ := by
      congr 1; ext x; rw [abs_sub_comm, Real.norm_eq_abs]
    rw [heq]; exact hg_err
  have hterm2 : (∫ x, |g (x - z) - g x| ∂μ) < ε / 3 := by
    have hout : ∀ x ∉ K, |g (x - z) - g x| = 0 := fun x hx ↦ by
      have hx_gt : max R 0 + 1 < ‖x‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
      have hgx : g x = 0 := by
        by_contra hne
        have hmem := hR (subset_tsupport g hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        linarith [le_max_left R 0]
      have hgxz : g (x - z) = 0 := by
        by_contra hne
        have hmem := hR (subset_tsupport g hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hnorm : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - z) z
        linarith [le_max_left R 0]
      rw [hgx, hgxz, sub_self, abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    have hle := setIntegral_le_const_mul (μ := μ) (s := K) (C := ε / (3 * M))
      (f := fun x ↦ |g (x - z) - g x|) hK_fin (fun _ _ ↦ abs_nonneg _) fun x _ ↦ by
        have hd : dist (x - z) x < δ₀ := by simpa [dist_eq_norm] using hz_d
        exact (hδ₀ hd).le
    have hmul : ε / (3 * M) * (μ K).toReal < ε / 3 := by
      have hlt : (μ K).toReal < M := by dsimp only [M]; linarith
      have hpos : 0 < ε / (3 * M) := by positivity
      calc ε / (3 * M) * (μ K).toReal < ε / (3 * M) * M := mul_lt_mul_of_pos_left hlt hpos
        _ = ε / 3 := by field_simp [hM_pos.ne']
    exact hle.trans_lt hmul
  have hnn : 0 ≤ ∫ x, |f (x - z) - f x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  linarith

lemma tendsto_L1_mol_real {f : ℝ → ℝ} {R : ℝ} (_hR : 0 < R) (hm : Measurable f)
    (hbd : ∀ u, |f u| ≤ 1) (hout : ∀ u, R < |u| → f u = 0) :
    Tendsto (fun δ ↦ ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |f u - f y|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hf_int : Integrable f volume :=
    integrable_of_bounded_support (isCompact_Icc (a := -R) (b := R)) 1 hm.aestronglyMeasurable
      hbd fun u hu ↦ hout u (abs_gt_of_not_mem_Icc hu)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_L1_translate hf_int) (ε / 2)
    (half_pos hε)
  refine ⟨min η 1, lt_min hη_pos zero_lt_one, fun δ hδ_pos hδ_lt ↦ ?_⟩
  rw [mem_Ioi] at hδ_pos
  rw [dist_zero_right] at hδ_lt ⊢
  have hδ_min : δ < min η 1 := by rwa [Real.norm_eq_abs, abs_of_pos hδ_pos] at hδ_lt
  have hδ_eta : δ < η := hδ_min.trans_le (min_le_left _ _)
  have hδ_1 : δ < 1 := hδ_min.trans_le (min_le_right _ _)
  have hchange : ∀ y : ℝ, (∫ u : ℝ, mol δ (u - y) * |f u - f y|) =
      ∫ z : ℝ, mol δ z * |f (y - z) - f y| := fun y ↦ by
    have h1 := integral_sub_left_eq_self (fun z : ℝ ↦ mol δ z * |f (y - z) - f y|) volume y
    rw [← h1]
    congr 1; ext u
    have hu : y - u = -(u - y) := by ring
    rw [hu, mol_even, sub_neg_eq_add, add_sub_cancel]
  simp_rw [hchange]
  obtain ⟨Cm, hCm0, hmol_le⟩ := exists_mol_bound hδ_pos
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ mol δ p.2 * |f (p.1 - p.2) - f p.1|)
      (volume.prod volume) := by
    refine integrable_of_bounded_support
      ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod
        (isCompact_Icc (a := -(δ / 2)) (b := δ / 2)))
      (Cm * 2) ?_ ?_ ?_
    · exact (((contDiff_mol δ).continuous.measurable.comp measurable_snd).mul
        (continuous_abs.measurable.comp
          ((hm.comp (measurable_fst.sub measurable_snd)).sub
            (hm.comp measurable_fst)))).aestronglyMeasurable
    · intro p
      rw [abs_mul, abs_of_nonneg (mol_nonneg hδ_pos p.2), abs_abs]
      have hdiff : |f (p.1 - p.2) - f p.1| ≤ 2 := by
        linarith [abs_sub (f (p.1 - p.2)) (f p.1), hbd (p.1 - p.2), hbd p.1]
      exact mul_le_mul (hmol_le p.2) hdiff (abs_nonneg _) hCm0
    · intro p hp
      by_cases hz : δ / 2 ≤ |p.2|
      · rw [mol_eq_zero_of_abs hδ_pos hz, zero_mul]
      · have hz_lt : |p.2| < δ / 2 := not_le.mp hz
        have hp1_gt : R + 1 < |p.1| := abs_gt_of_not_mem_Icc fun h1 ↦ hp ⟨h1, abs_le.mp hz_lt.le⟩
        have htri : |p.1| ≤ |p.1 - p.2| + |p.2| := by
          simpa [sub_add_cancel] using abs_add_le (p.1 - p.2) p.2
        rw [hout p.1 (by linarith), hout (p.1 - p.2) (by linarith), sub_self, abs_zero, mul_zero]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hnn : 0 ≤ ∫ z : ℝ, ∫ y : ℝ, mol δ z * |f (y - z) - f y| :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (mol_nonneg hδ_pos _) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle : (∫ z : ℝ, ∫ y : ℝ, mol δ z * |f (y - z) - f y|) ≤ ∫ z : ℝ, mol δ z * (ε / 2) := by
    refine integral_mono hprod_int.integral_prod_right
      (((contDiff_mol δ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_mol hδ_pos)).mul_const (ε / 2)) fun z ↦ ?_
    rw [integral_const_mul]
    by_cases hz : δ / 2 ≤ |z|
    · rw [mol_eq_zero_of_abs hδ_pos hz, zero_mul, zero_mul]
    · have hz_lt : |z| < η := (not_le.mp hz).trans (by linarith)
      have hz_err := hη (by simpa [dist_zero_right, Real.norm_eq_abs] using hz_lt)
      rw [dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hz_err
      exact mul_le_mul_of_nonneg_left hz_err.le (mol_nonneg hδ_pos z)
  rw [integral_mul_const, integral_mol hδ_pos, one_mul] at hle
  linarith

lemma tendsto_L1_mol_prod {F : ℝ × ℝ → ℝ} {R : ℝ} (_hR : 0 < R) (hm : Measurable F)
    (hbd : ∀ p, |F p| ≤ 1) (hout : ∀ p : ℝ × ℝ, R < |p.1| ∨ R < |p.2| → F p = 0) :
    Tendsto (fun δ ↦ ∫ p : ℝ × ℝ, ∫ q : ℝ × ℝ,
        mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |F p - F q|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  set μ₂ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hvol : (volume : Measure (ℝ × ℝ)) = μ₂ := Measure.volume_eq_prod ℝ ℝ
  have hF_int : Integrable F μ₂ :=
    integrable_of_bounded_support
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))) 1
      hm.aestronglyMeasurable hbd fun p hp ↦ by
        refine hout p ?_
        by_contra hnot; push Not at hnot
        exact hp ⟨abs_le.mp hnot.1, abs_le.mp hnot.2⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhds_nhds.mp (tendsto_L1_translate hF_int) (ε / 2)
    (half_pos hε)
  refine ⟨min η 1, lt_min hη_pos zero_lt_one, fun δ hδ_pos hδ_lt ↦ ?_⟩
  rw [mem_Ioi] at hδ_pos
  rw [dist_zero_right] at hδ_lt ⊢
  have hδ_min : δ < min η 1 := by rwa [Real.norm_eq_abs, abs_of_pos hδ_pos] at hδ_lt
  have hδ_eta : δ < η := hδ_min.trans_le (min_le_left _ _)
  have hδ_1 : δ < 1 := hδ_min.trans_le (min_le_right _ _)
  obtain ⟨Cm, hCm0, hmol_le⟩ := exists_mol_bound hδ_pos
  have hchange : ∀ p : ℝ × ℝ, (∫ q : ℝ × ℝ,
      mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |F p - F q|) =
      ∫ z : ℝ × ℝ, mol δ z.1 * mol δ z.2 * |F (p - z) - F p| := fun p ↦ by
    have hq_int : Integrable (fun q : ℝ × ℝ ↦ mol δ (p.1 - q.1) * mol δ (p.2 - q.2) * |F p - F q|)
        μ₂ := by
      refine integrable_of_bounded_support
        ((isCompact_Icc (a := p.1 - δ / 2) (b := p.1 + δ / 2)).prod
          (isCompact_Icc (a := p.2 - δ / 2) (b := p.2 + δ / 2))) (Cm * Cm * 2) ?_ ?_ ?_
      · exact ((((contDiff_mol δ).continuous.measurable.comp
            (measurable_const.sub measurable_fst)).mul
          ((contDiff_mol δ).continuous.measurable.comp
            (measurable_const.sub measurable_snd))).mul
          (continuous_abs.measurable.comp (measurable_const.sub hm))).aestronglyMeasurable
      · intro q
        rw [abs_mul, abs_mul, abs_of_nonneg (mol_nonneg hδ_pos _),
          abs_of_nonneg (mol_nonneg hδ_pos _), abs_abs]
        have hdiff : |F p - F q| ≤ 2 := by linarith [abs_sub (F p) (F q), hbd p, hbd q]
        have h12 : mol δ (p.1 - q.1) * mol δ (p.2 - q.2) ≤ Cm * Cm :=
          mul_le_mul (hmol_le _) (hmol_le _) (mol_nonneg hδ_pos _) hCm0
        exact mul_le_mul h12 hdiff (abs_nonneg _) (mul_nonneg hCm0 hCm0)
      · intro q hq
        by_cases h1 : δ / 2 ≤ |p.1 - q.1|
        · rw [mol_eq_zero_of_abs hδ_pos h1, zero_mul, zero_mul]
        · by_cases h2 : δ / 2 ≤ |p.2 - q.2|
          · rw [mol_eq_zero_of_abs hδ_pos h2, mul_zero, zero_mul]
          · exfalso
            have h1' := abs_lt.mp (not_le.mp h1)
            have h2' := abs_lt.mp (not_le.mp h2)
            exact hq ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hz_int : Integrable (fun z : ℝ × ℝ ↦ mol δ z.1 * mol δ z.2 * |F (p - z) - F p|) μ₂ := by
      refine integrable_of_bounded_support
        ((isCompact_Icc (a := -(δ / 2)) (b := δ / 2)).prod
          (isCompact_Icc (a := -(δ / 2)) (b := δ / 2))) (Cm * Cm * 2) ?_ ?_ ?_
      · exact ((((contDiff_mol δ).continuous.measurable.comp measurable_fst).mul
          ((contDiff_mol δ).continuous.measurable.comp measurable_snd)).mul
          (continuous_abs.measurable.comp
            ((hm.comp (measurable_const.sub measurable_id)).sub
              measurable_const))).aestronglyMeasurable
      · intro z
        rw [abs_mul, abs_mul, abs_of_nonneg (mol_nonneg hδ_pos _),
          abs_of_nonneg (mol_nonneg hδ_pos _), abs_abs]
        have hdiff : |F (p - z) - F p| ≤ 2 := by
          linarith [abs_sub (F (p - z)) (F p), hbd (p - z), hbd p]
        have h12 : mol δ z.1 * mol δ z.2 ≤ Cm * Cm :=
          mul_le_mul (hmol_le _) (hmol_le _) (mol_nonneg hδ_pos _) hCm0
        exact mul_le_mul h12 hdiff (abs_nonneg _) (mul_nonneg hCm0 hCm0)
      · intro z hz
        by_cases h1 : δ / 2 ≤ |z.1|
        · rw [mol_eq_zero_of_abs hδ_pos h1, zero_mul, zero_mul]
        · by_cases h2 : δ / 2 ≤ |z.2|
          · rw [mol_eq_zero_of_abs hδ_pos h2, mul_zero, zero_mul]
          · exfalso; exact hz ⟨abs_le.mp (not_le.mp h1).le, abs_le.mp (not_le.mp h2).le⟩
    rw [hvol, MeasureTheory.integral_prod _ hq_int, MeasureTheory.integral_prod _ hz_int]
    have hinner : ∀ x : ℝ,
        (∫ y : ℝ, mol δ (p.1 - x) * mol δ (p.2 - y) * |F p - F (x, y)|) =
        ∫ z₂ : ℝ, mol δ (p.1 - x) * mol δ z₂ * |F (x, p.2 - z₂) - F p| := fun x ↦ by
      have h1 := integral_sub_left_eq_self
        (fun z₂ : ℝ ↦ mol δ (p.1 - x) * mol δ z₂ * |F (x, p.2 - z₂) - F p|) volume p.2
      rw [← h1]
      congr 1; ext y; rw [sub_sub_cancel, abs_sub_comm]
    simp_rw [hinner]
    have houter := integral_sub_left_eq_self
      (fun z₁ : ℝ ↦ ∫ z₂ : ℝ, mol δ z₁ * mol δ z₂ * |F (p.1 - z₁, p.2 - z₂) - F p|) volume p.1
    simp_rw [sub_sub_cancel] at houter
    exact houter
  simp_rw [hchange]
  let Bbox : Set (ℝ × ℝ) := Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1)
  let Dbox : Set (ℝ × ℝ) := Icc (-(δ / 2)) (δ / 2) ×ˢ Icc (-(δ / 2)) (δ / 2)
  have hprod_int : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦
      mol δ pq.2.1 * mol δ pq.2.2 * |F (pq.1 - pq.2) - F pq.1|) (volume.prod volume) := by
    refine integrable_of_bounded_support
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc) :
        IsCompact (Bbox ×ˢ Dbox))
      (Cm * Cm * 2) ?_ ?_ ?_
    · exact (((((contDiff_mol δ).continuous.measurable.comp
          (measurable_fst.comp measurable_snd)).mul
        ((contDiff_mol δ).continuous.measurable.comp
          (measurable_snd.comp measurable_snd))).mul
        (continuous_abs.measurable.comp
          ((hm.comp (measurable_fst.sub measurable_snd)).sub
            (hm.comp measurable_fst))))).aestronglyMeasurable
    · intro pq
      rw [abs_mul, abs_mul, abs_of_nonneg (mol_nonneg hδ_pos _),
        abs_of_nonneg (mol_nonneg hδ_pos _), abs_abs]
      have hdiff : |F (pq.1 - pq.2) - F pq.1| ≤ 2 := by
        linarith [abs_sub (F (pq.1 - pq.2)) (F pq.1), hbd (pq.1 - pq.2), hbd pq.1]
      have h12 : mol δ pq.2.1 * mol δ pq.2.2 ≤ Cm * Cm :=
        mul_le_mul (hmol_le _) (hmol_le _) (mol_nonneg hδ_pos _) hCm0
      exact mul_le_mul h12 hdiff (abs_nonneg _) (mul_nonneg hCm0 hCm0)
    · intro pq hpq
      by_cases hz1 : δ / 2 ≤ |pq.2.1|
      · rw [mol_eq_zero_of_abs hδ_pos hz1, zero_mul, zero_mul]
      · by_cases hz2 : δ / 2 ≤ |pq.2.2|
        · rw [mol_eq_zero_of_abs hδ_pos hz2, mul_zero, zero_mul]
        · have hz1' : |pq.2.1| < δ / 2 := not_le.mp hz1
          have hz2' : |pq.2.2| < δ / 2 := not_le.mp hz2
          have hp_out : pq.1 ∉ Bbox := fun h1 ↦ hpq ⟨h1, ⟨abs_le.mp hz1'.le, abs_le.mp hz2'.le⟩⟩
          have hor : R + 1 < |pq.1.1| ∨ R + 1 < |pq.1.2| := by
            by_contra hnot; push Not at hnot
            exact hp_out ⟨abs_le.mp hnot.1, abs_le.mp hnot.2⟩
          rcases hor with h1 | h2
          · have htri : |pq.1.1| ≤ |pq.1.1 - pq.2.1| + |pq.2.1| := by
              simpa [sub_add_cancel] using abs_add_le (pq.1.1 - pq.2.1) pq.2.1
            have hgt : R < |(pq.1 - pq.2).1| := by
              rw [Prod.fst_sub]; linarith
            rw [hout pq.1 (Or.inl (by linarith)), hout (pq.1 - pq.2) (Or.inl hgt),
              sub_self, abs_zero, mul_zero]
          · have htri : |pq.1.2| ≤ |pq.1.2 - pq.2.2| + |pq.2.2| := by
              simpa [sub_add_cancel] using abs_add_le (pq.1.2 - pq.2.2) pq.2.2
            have hgt : R < |(pq.1 - pq.2).2| := by
              rw [Prod.snd_sub]; linarith
            rw [hout pq.1 (Or.inr (by linarith)), hout (pq.1 - pq.2) (Or.inr hgt),
              sub_self, abs_zero, mul_zero]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hnn : 0 ≤ ∫ z : ℝ × ℝ, ∫ p : ℝ × ℝ,
      mol δ z.1 * mol δ z.2 * |F (p - z) - F p| :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (mol_nonneg hδ_pos _) (mol_nonneg hδ_pos _)) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hmol2_int : Integrable (fun z : ℝ × ℝ ↦ mol δ z.1 * mol δ z.2) volume := by
    have h1 : Integrable (mol δ) volume :=
      (contDiff_mol δ).continuous.integrable_of_hasCompactSupport (hasCompactSupport_mol hδ_pos)
    rw [hvol]
    exact h1.mul_prod h1
  have hle : (∫ z : ℝ × ℝ, ∫ p : ℝ × ℝ, mol δ z.1 * mol δ z.2 * |F (p - z) - F p|) ≤
      ∫ z : ℝ × ℝ, (mol δ z.1 * mol δ z.2) * (ε / 2) := by
    refine integral_mono hprod_int.integral_prod_right (hmol2_int.mul_const (ε / 2)) fun z ↦ ?_
    rw [integral_const_mul]
    by_cases hz1 : δ / 2 ≤ |z.1|
    · rw [mol_eq_zero_of_abs hδ_pos hz1, zero_mul, zero_mul, zero_mul]
    · by_cases hz2 : δ / 2 ≤ |z.2|
      · rw [mol_eq_zero_of_abs hδ_pos hz2, mul_zero, zero_mul, zero_mul]
      · have hz_norm : ‖z‖ < η := by
          rw [Prod.norm_def]
          exact max_lt ((not_le.mp hz1).trans (by linarith)) ((not_le.mp hz2).trans (by linarith))
        have hz_err := hη (by simpa [dist_zero_right] using hz_norm)
        rw [dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _), ← hvol] at hz_err
        exact mul_le_mul_of_nonneg_left hz_err.le
          (mul_nonneg (mol_nonneg hδ_pos z.1) (mol_nonneg hδ_pos z.2))
  have hmol2_val : (∫ z : ℝ × ℝ, mol δ z.1 * mol δ z.2) = 1 := by
    rw [Measure.volume_eq_prod, integral_prod_mul, integral_mol hδ_pos, mul_one]
  rw [integral_mul_const, hmol2_val, one_mul] at hle
  linarith

end TranslationL1

/-! ### 3. Fubini-Swapped Kruzhkov Inequality & Initial-Time Trace -/

section InitialTrace

lemma kruzhkov_ineq_swap {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hsol : IsKruzhkovEntropySolution ρ₀ ρ) {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (hφ_nn : ∀ p, 0 ≤ φ p) :
    0 ≤ (∫ t in Ioi (0 : ℝ), ∫ u : ℝ, |ρ t u - k| * deriv (fun s ↦ φ (s, u)) t) +
        (∫ t in Ioi (0 : ℝ), ∫ u : ℝ,
          kruzhkovEntropyFlux k (ρ t u) * deriv (fun v ↦ φ (t, v)) u) +
        ∫ u : ℝ, |ρ₀ u - k| * φ (0, u) := by
  have hineq := hsol.2.2.2.2.2 k hk φ hφ hsupp hφ_nn
  have hφt_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
        fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ φ p) :=
      funext fun p ↦ by
        have hd : HasFDerivAt φ (fderiv ℝ φ p) p := (hφ.differentiable (by simp) p).hasFDerivAt
        have h1 := (hasDerivAt_id p.1).hasFDerivAt.prodMk (hasDerivAt_const p.1 p.2).hasFDerivAt
        have h2 : HasDerivAt (fun s ↦ φ (s, p.2)) (fderiv ℝ φ p (1, 0)) p.1 := by
          simpa [Function.comp_def] using (hd.comp p.1 h1).hasDerivAt
        exact h2.deriv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hφ.fderiv_right (by simp))
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set B : ℝ := max R 0 + 1
  have hzero : ∀ p : ℝ × ℝ, p ∉ Icc (-B) B ×ˢ Icc (-B) B →
      deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := fun p hp ↦ by
    have hgt : R < ‖p‖ := by
      have hor : B < |p.1| ∨ B < |p.2| := by
        by_contra hnot; push Not at hnot; exact hp ⟨abs_le.mp hnot.1, abs_le.mp hnot.2⟩
      rcases hor with h | h
      · exact (by linarith [le_max_left R 0] : R < |p.1|).trans_le (by simp [Prod.norm_def])
      · exact (by linarith [le_max_left R 0] : R < |p.2|).trans_le (by simp [Prod.norm_def])
    have hev : (fun s ↦ φ (s, p.2)) =ᶠ[nhds p.1] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds p.1 (sub_pos.mpr hgt)] with s hs
      by_contra hne
      have hmem := hR (subset_tsupport φ hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hd : dist (s, p.2) p < ‖p‖ - R := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hs
      have htri : ‖p‖ ≤ dist (s, p.2) p + ‖(s, p.2)‖ := by
        simpa [dist_zero_right, dist_comm] using dist_triangle p (s, p.2) (0 : ℝ × ℝ)
      linarith
    rw [hev.deriv_eq, deriv_const]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (-B) B ×ˢ Icc (-B) B)).exists_bound_of_continuousOn
    hφt_cd.continuous.continuousOn
  have hInt : Integrable (Function.uncurry fun t u : ℝ ↦ |ρ t u - k| * deriv (fun s ↦ φ (s, u)) t)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hInt_all : Integrable
        (fun p : ℝ × ℝ ↦ if 0 < p.1 then |ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 else 0)
        volume := by
      refine integrable_of_bounded_support (isCompact_Icc.prod isCompact_Icc :
          IsCompact (Icc (-B) B ×ˢ Icc (-B) B)) (max M 0) ?_ ?_ ?_
      · exact (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
          ((continuous_abs.measurable.comp (hsol.2.2.1.sub measurable_const)).mul
            hφt_cd.continuous.measurable) measurable_const).aestronglyMeasurable
      · intro p
        split_ifs with hp
        · rw [abs_mul, abs_abs]
          have hrm := hsol.2.2.2.1 p.1 p.2 hp.le
          have h1 : |ρ p.1 p.2 - k| ≤ 1 := abs_le.mpr
            ⟨by linarith [hrm.1, hk.2], by linarith [hrm.2, hk.1]⟩
          have h2 : |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ max M 0 := by
            by_cases hmem : p ∈ Icc (-B) B ×ˢ Icc (-B) B
            · have hb := hM p hmem; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left M 0)
            · rw [hzero p hmem, abs_zero]; exact le_max_right M 0
          nlinarith [abs_nonneg (deriv (fun s ↦ φ (s, p.2)) p.1)]
        · rw [abs_zero]; exact le_max_right M 0
      · intro p hp; split_ifs <;> simp [hzero p hp]
    have hmeas : ((volume.restrict (Ioi (0 : ℝ))).prod volume : Measure (ℝ × ℝ)) =
        (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hmeas]
    refine (hInt_all.integrableOn (s := Ioi (0 : ℝ) ×ˢ univ)).congr_fun (fun p hp ↦ ?_)
      (measurableSet_Ioi.prod MeasurableSet.univ)
    simp only [Function.uncurry, mem_Ioi.mp hp.1, ↓reduceIte]
  have hswap := MeasureTheory.integral_integral_swap hInt
  linarith

private noncomputable def cutoff (R u : ℝ) : ℝ :=
  (1 - Real.smoothTransition (u - R)) * (1 - Real.smoothTransition (-u - R))

private lemma cutoff_nonneg (R u : ℝ) : 0 ≤ cutoff R u :=
  mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (sub_nonneg.mpr (Real.smoothTransition.le_one _))

private lemma cutoff_le_one (R u : ℝ) : cutoff R u ≤ 1 := by
  dsimp only [cutoff]
  have h1 : 1 - Real.smoothTransition (u - R) ≤ 1 := by
    linarith [Real.smoothTransition.nonneg (u - R)]
  have h2 : 1 - Real.smoothTransition (-u - R) ≤ 1 := by
    linarith [Real.smoothTransition.nonneg (-u - R)]
  have h3 := sub_nonneg.mpr (Real.smoothTransition.le_one (u - R))
  have h4 := sub_nonneg.mpr (Real.smoothTransition.le_one (-u - R))
  nlinarith

private lemma cutoff_eq_one {R u : ℝ} (hu : u ∈ Icc (-R) R) : cutoff R u = 1 := by
  dsimp only [cutoff]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [hu.2]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hu.1])]
  ring

private lemma cutoff_eq_zero {R u : ℝ} (hu : R + 1 ≤ |u|) : cutoff R u = 0 := by
  dsimp only [cutoff]
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ u - R), sub_self, zero_mul]
  · rw [abs_of_neg hu0] at hu
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -u - R), sub_self, mul_zero]

private lemma contDiff_cutoff (R : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoff R) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const)))

private noncomputable def initWeight (h t : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((t - h) / h)) * Real.smoothTransition (t / h + 1)

private lemma initWeight_nonneg (h t : ℝ) : 0 ≤ initWeight h t :=
  mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)

private lemma initWeight_le_one (h t : ℝ) : initWeight h t ≤ 1 := by
  dsimp only [initWeight]
  have h1 : 1 - Real.smoothTransition ((t - h) / h) ≤ 1 := by
    linarith [Real.smoothTransition.nonneg ((t - h) / h)]
  have h2 := Real.smoothTransition.le_one (t / h + 1)
  have h3 := sub_nonneg.mpr (Real.smoothTransition.le_one ((t - h) / h))
  have h4 := Real.smoothTransition.nonneg (t / h + 1)
  nlinarith

private lemma initWeight_eq_of_nonneg {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    initWeight h t = 1 - Real.smoothTransition ((t - h) / h) := by
  dsimp only [initWeight]
  have h1 : 1 ≤ t / h + 1 := by linarith [div_nonneg ht hh.le]
  rw [Real.smoothTransition.one_of_one_le h1, mul_one]

private lemma initWeight_zero {h : ℝ} (hh : 0 < h) : initWeight h 0 = 1 := by
  rw [initWeight_eq_of_nonneg hh le_rfl]
  have h1 : (0 - h) / h ≤ 0 := by rw [zero_sub, neg_div, div_self hh.ne']; norm_num
  rw [Real.smoothTransition.zero_of_nonpos h1, sub_zero]

private lemma initWeight_eq_zero_of_ge {h t : ℝ} (hh : 0 < h) (ht : 2 * h ≤ t) :
    initWeight h t = 0 := by
  dsimp only [initWeight]
  have hge : 1 ≤ (t - h) / h := (le_div_iff₀ hh).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge, sub_self, zero_mul]

private lemma deriv_initWeight_of_pos {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    deriv (initWeight h) t = -((1 / h) * st' ((t - h) / h)) := by
  have hev : initWeight h =ᶠ[nhds t] fun s ↦ 1 - Real.smoothTransition ((s - h) / h) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact initWeight_eq_of_nonneg hh hs.le
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - h) / h) (1 / h) t :=
    ((hasDerivAt_id t).sub_const h).div_const h
  have h2 := ((hasDerivAt_st ((t - h) / h)).comp t h1).const_sub (1 : ℝ)
  simpa [Function.comp_def, mul_comm] using h2.deriv

private lemma deriv_eq_zero_of_zero_outside {f : ℝ → ℝ} {A x : ℝ}
    (hzero : ∀ v, A ≤ |v| → f v = 0) (hx : A < |x|) : deriv f x = 0 := by
  have hev : f =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with v hv
    refine hzero v ?_
    have htri : |x| ≤ |v| + |v - x| := by
      have := abs_add_le v (x - v)
      rw [add_sub_cancel, abs_sub_comm] at this; exact this
    have hv' : |v - x| < |x| - A := by simpa [Real.dist_eq] using hv
    linarith
  rw [hev.deriv_eq, deriv_const]

private lemma exists_cutoff_mol_deriv_bound {R δ : ℝ} (_hR : 0 < R) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y u : ℝ, |deriv (fun v ↦ cutoff R v * mol δ (v - y)) u| ≤ C := by
  have hχ_cd1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (cutoff R) := by
    simpa using contDiff_cutoff R
  have hmol_cd1 : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (mol δ) := by
    simpa using contDiff_mol δ
  have hχ'_c : Continuous (deriv (cutoff R)) := hχ_cd1.deriv'.continuous
  have hmol'_c : Continuous (deriv (mol δ)) := hmol_cd1.deriv'.continuous
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -(R + 2)) (b := R + 2)).exists_bound_of_continuousOn
    hχ'_c.continuousOn
  obtain ⟨Cm, hCm0, hmol_le⟩ := exists_mol_bound hδ
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc (a := -δ) (b := δ)).exists_bound_of_continuousOn
    hmol'_c.continuousOn
  refine ⟨max M₁ 0 * Cm + max M₃ 0 + 1, by positivity, fun y u ↦ ?_⟩
  have hd1 : HasDerivAt (cutoff R) (deriv (cutoff R) u) u :=
    ((contDiff_cutoff R).differentiable (by simp) u).hasDerivAt
  have hd2 : HasDerivAt (fun v ↦ mol δ (v - y)) (deriv (mol δ) (u - y)) u := by
    have ha := ((contDiff_mol δ).differentiable (by simp) (u - y)).hasDerivAt
    simpa [Function.comp_def] using ha.comp u ((hasDerivAt_id u).sub_const y)
  have hmul : HasDerivAt (fun v ↦ cutoff R v * mol δ (v - y))
      (deriv (cutoff R) u * mol δ (u - y) + cutoff R u * deriv (mol δ) (u - y)) u :=
    hd1.mul hd2
  rw [hmul.deriv]
  have ha1 : |deriv (cutoff R) u| ≤ max M₁ 0 := by
    by_cases hu : |u| ≤ R + 2
    · have hb := hM₁ u (abs_le.mp hu); rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
    · rw [deriv_eq_zero_of_zero_outside (fun v hv ↦ cutoff_eq_zero hv) (by linarith [not_le.mp hu]),
        abs_zero]
      exact le_max_right _ _
  have ha3 : |deriv (mol δ) (u - y)| ≤ max M₃ 0 := by
    by_cases hz : |u - y| ≤ δ
    · have hb := hM₃ (u - y) (abs_le.mp hz); rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)
    · rw [deriv_eq_zero_of_zero_outside (fun v hv ↦ mol_eq_zero_of_abs hδ hv)
        (by linarith [not_le.mp hz]), abs_zero]
      exact le_max_right _ _
  have ha2 : |mol δ (u - y)| ≤ Cm := by
    rw [abs_of_nonneg (mol_nonneg hδ _)]; exact hmol_le _
  have hc1 : |cutoff R u| ≤ 1 := by
    rw [abs_of_nonneg (cutoff_nonneg R u)]; exact cutoff_le_one R u
  calc |deriv (cutoff R) u * mol δ (u - y) + cutoff R u * deriv (mol δ) (u - y)|
      ≤ |deriv (cutoff R) u| * |mol δ (u - y)| + |cutoff R u| * |deriv (mol δ) (u - y)| := by
        simpa [abs_mul] using
          abs_add_le (deriv (cutoff R) u * mol δ (u - y)) (cutoff R u * deriv (mol δ) (u - y))
    _ ≤ max M₁ 0 * Cm + 1 * max M₃ 0 := add_le_add
        (mul_le_mul ha1 ha2 (abs_nonneg _) (le_max_right _ _))
        (mul_le_mul hc1 ha3 (abs_nonneg _) zero_le_one)
    _ ≤ max M₁ 0 * Cm + max M₃ 0 + 1 := by linarith

private lemma integrable_mol_abs_diff_prod {f : ℝ → ℝ} {R δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : Measurable f) (hbd : ∀ u, |f u| ≤ 1) (hout : ∀ u, R < |u| → f u = 0) :
    Integrable (fun p : ℝ × ℝ ↦ mol δ (p.2 - p.1) * |f p.2 - f p.1|) volume := by
  obtain ⟨Cm, hCm0, hmol_le⟩ := exists_mol_bound hδ
  refine integrable_of_bounded_support
    ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod
      (isCompact_Icc (a := -(R + 1)) (b := R + 1))) (2 * Cm) ?_ ?_ ?_
  · exact (((contDiff_mol δ).continuous.measurable.comp (measurable_snd.sub measurable_fst)).mul
      (continuous_abs.measurable.comp
        ((hm.comp measurable_snd).sub (hm.comp measurable_fst)))).aestronglyMeasurable
  · intro p
    rw [abs_mul, abs_of_nonneg (mol_nonneg hδ _), abs_abs]
    have h1 : |f p.2 - f p.1| ≤ 2 := by linarith [abs_sub (f p.2) (f p.1), hbd p.2, hbd p.1]
    nlinarith [hmol_le (p.2 - p.1), mol_nonneg hδ (p.2 - p.1)]
  · intro p hp
    by_cases hz : δ / 2 ≤ |p.2 - p.1|
    · rw [mol_eq_zero_of_abs hδ hz, zero_mul]
    · have hz' : |p.2 - p.1| < δ / 2 := not_le.mp hz
      have hor : R + 1 < |p.1| ∨ R + 1 < |p.2| := by
        by_contra hnot; push Not at hnot; exact hp ⟨abs_le.mp hnot.1, abs_le.mp hnot.2⟩
      rcases hor with h1 | h1
      · have htri : |p.1| ≤ |p.2| + |p.2 - p.1| := by
          have := abs_add_le p.2 (p.1 - p.2)
          rw [add_sub_cancel, abs_sub_comm] at this; exact this
        rw [hout p.1 (by linarith), hout p.2 (by linarith), sub_self, abs_zero, mul_zero]
      · have htri : |p.2| ≤ |p.1| + |p.2 - p.1| := by
          simpa [sub_add_cancel] using abs_add_le p.1 (p.2 - p.1)
        rw [hout p.1 (by linarith), hout p.2 (by linarith), sub_self, abs_zero, mul_zero]

private lemma integrable_mol_abs_diff_slice {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hm : Measurable f) (hbd : ∀ u, |f u| ≤ 1) (y : ℝ) :
    Integrable (fun u : ℝ ↦ mol δ (u - y) * |f u - f y|) volume := by
  obtain ⟨Cm, hCm0, hmol_le⟩ := exists_mol_bound hδ
  refine integrable_of_bounded_support (isCompact_Icc (a := y - δ / 2) (b := y + δ / 2))
    (2 * Cm) ?_ ?_ ?_
  · exact (((contDiff_mol δ).continuous.measurable.comp (measurable_id.sub measurable_const)).mul
      (continuous_abs.measurable.comp (hm.sub measurable_const))).aestronglyMeasurable
  · intro u
    rw [abs_mul, abs_of_nonneg (mol_nonneg hδ _), abs_abs]
    have h1 : |f u - f y| ≤ 2 := by linarith [abs_sub (f u) (f y), hbd u, hbd y]
    nlinarith [hmol_le (u - y), mol_nonneg hδ (u - y)]
  · intro u hu
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    have hge : δ / 2 ≤ |u - y| := by
      rcases hu with h1 | h1
      · exact (by linarith : δ / 2 ≤ -(u - y)).trans (neg_le_abs _)
      · exact (by linarith : δ / 2 ≤ u - y).trans (le_abs_self _)
    rw [mol_eq_zero_of_abs hδ hge, zero_mul]

private lemma integrable_abs_cutoff_mol {g : ℝ → ℝ} {R δ c : ℝ} (hδ : 0 < δ)
    (hm : Measurable g) (hbd : ∀ u, |g u - c| ≤ 1) (y : ℝ) :
    Integrable (fun u : ℝ ↦ |g u - c| * cutoff R u * mol δ (u - y)) volume := by
  obtain ⟨Cm, hCm0, hmol_le⟩ := exists_mol_bound hδ
  refine integrable_of_bounded_support (isCompact_Icc (a := -(R + 1)) (b := R + 1)) Cm ?_ ?_ ?_
  · exact (((continuous_abs.measurable.comp (hm.sub measurable_const)).mul
      (contDiff_cutoff R).continuous.measurable).mul
      ((contDiff_mol δ).continuous.measurable.comp
        (measurable_id.sub measurable_const))).aestronglyMeasurable
  · intro u
    rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (cutoff_nonneg R u),
      abs_of_nonneg (mol_nonneg hδ _)]
    have hc1 := cutoff_le_one R u
    have hm1 := hmol_le (u - y)
    have h1 := hbd u
    have h12 : |g u - c| * cutoff R u ≤ 1 := by nlinarith [abs_nonneg (g u - c), cutoff_nonneg R u]
    nlinarith [mol_nonneg hδ (u - y), mul_nonneg (abs_nonneg (g u - c)) (cutoff_nonneg R u)]
  · intro u hu
    rw [cutoff_eq_zero (abs_gt_of_not_mem_Icc hu).le, mul_zero, zero_mul]

private lemma integral_st'_scaled {h : ℝ} (hh : 0 < h) :
    (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h)) = 1 := by
  have h1 : (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h)) =
      ∫ t : ℝ, (1 / h) * st' ((t - h) / h) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    rw [mem_Ioi, not_lt] at ht
    rw [st'_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le), mul_zero]
  rw [h1, integral_const_mul]
  have h2 : (∫ t : ℝ, st' ((t - h) / h)) = ∫ t : ℝ, st' (t / h) := by
    simpa using integral_sub_right_eq_self (μ := volume) (fun t : ℝ ↦ st' (t / h)) h
  rw [h2]
  have h3 : (∫ t : ℝ, st' (t / h)) = |h| * ∫ s : ℝ, st' s := by
    simpa [smul_eq_mul] using Measure.integral_comp_div st' h
  rw [h3, abs_of_pos hh, integral_st', mul_one]
  field_simp [hh.ne']

lemma initial_trace_st' {ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hsol : IsKruzhkovEntropySolution ρ₀ ρ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun h ↦ ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
        ∫ u in Icc (-R) R, |ρ t u - ρ₀ u|)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  set ρ₀c : ℝ → ℝ := fun u ↦ if u ∈ Icc (-(R + 2)) (R + 2) then ρ₀ u else 0
  have hρ₀c_m : Measurable ρ₀c := Measurable.ite measurableSet_Icc hsol.1 measurable_const
  have hρ₀c_bd : ∀ u, |ρ₀c u| ≤ 1 := fun u ↦ by
    dsimp only [ρ₀c]; split_ifs
    · rw [abs_of_nonneg (hsol.2.1 u).1]; exact (hsol.2.1 u).2
    · simp
  have hρ₀c_out : ∀ u, R + 2 < |u| → ρ₀c u = 0 := fun u hu ↦ by
    have hnot : u ∉ Icc (-(R + 2)) (R + 2) := fun hmem ↦ by linarith [abs_le.mpr hmem]
    dsimp only [ρ₀c]; simp only [hnot, ↓reduceIte]
  have hmol_lim := tendsto_L1_mol_real (by positivity : 0 < R + 2) hρ₀c_m hρ₀c_bd hρ₀c_out
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hmol_lim (ε / 4) (by positivity)
  set δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by positivity)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hmol_err : (∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y|) < ε / 4 := by
    have h1 := hδ₀ hδ_pos (by simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ_pos]
      using hδ_lt_δ₀)
    have hnn : 0 ≤ ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
        mul_nonneg (mol_nonneg hδ_pos _) (abs_nonneg _)
    simpa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn] using h1
  obtain ⟨Csp, hCsp_pos, hsp_bd⟩ := exists_cutoff_mol_deriv_bound hR hδ_pos
  obtain ⟨Cm, hCm0, hmol_le⟩ := exists_mol_bound hδ_pos
  obtain ⟨Cs, hCs0, hst'_le⟩ := exists_st'_bound
  have hQ2 : Integrable (fun p : ℝ × ℝ ↦ mol δ (p.2 - p.1) * |ρ₀c p.2 - ρ₀c p.1|) volume :=
    integrable_mol_abs_diff_prod hδ_pos (by linarith) hρ₀c_m hρ₀c_bd hρ₀c_out
  set Ksp : ℝ := 2 * (2 * (R + 2)) * (2 * (R + 1)) * Csp
  have hKsp_pos : 0 < Ksp := by positivity
  refine ⟨ε / (2 * Ksp), by positivity, fun h hh_pos hh_lt ↦ ?_⟩
  rw [mem_Ioi] at hh_pos
  rw [dist_zero_right, Real.norm_eq_abs] at hh_lt ⊢
  have hh_bd : h < ε / (2 * Ksp) := by rwa [abs_of_pos hh_pos] at hh_lt
  have hkruzh_y : ∀ y : ℝ,
      (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
          ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) ≤
        (∫ t in Ioi (0 : ℝ), initWeight h t *
          ∫ u : ℝ, kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
            deriv (fun v ↦ cutoff R v * mol δ (v - y)) u) +
        ∫ u : ℝ, |ρ₀ u - ρ₀ y| * cutoff R u * mol δ (u - y) := fun y ↦ by
    let φ : ℝ × ℝ → ℝ := fun p ↦ initWeight h p.1 * (cutoff R p.2 * mol δ (p.2 - y))
    have hinit_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (initWeight h) :=
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const h))).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const h).add contDiff_const))
    have hφ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
      (hinit_cd.comp contDiff_fst).mul
        (((contDiff_cutoff R).comp contDiff_snd).mul
          ((contDiff_mol δ).comp (contDiff_snd.sub contDiff_const)))
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -h) (b := 2 * h)).prod
          (isCompact_Icc (a := -(R + 1)) (b := R + 1))) fun p hp ↦ ?_
      by_contra hnot; refine hp ?_; dsimp only [φ]
      by_cases hp1 : p.1 ∈ Icc (-h) (2 * h)
      · have hge := (abs_gt_of_not_mem_Icc (fun h2 ↦ hnot ⟨hp1, h2⟩)).le
        rw [cutoff_eq_zero hge, zero_mul, mul_zero]
      · rw [mem_Icc, not_and_or, not_le, not_le] at hp1
        rcases hp1 with h1 | h1
        · dsimp only [initWeight]
          have h1' : p.1 / h ≤ -1 := (div_le_iff₀ hh_pos).mpr (by linarith)
          rw [Real.smoothTransition.zero_of_nonpos (by linarith : p.1 / h + 1 ≤ 0),
            mul_zero, zero_mul]
        · rw [initWeight_eq_zero_of_ge hh_pos h1.le, zero_mul]
    have hφ_nn : ∀ p, 0 ≤ φ p := fun p ↦
      mul_nonneg (initWeight_nonneg h p.1)
        (mul_nonneg (cutoff_nonneg R p.2) (mol_nonneg hδ_pos (p.2 - y)))
    have hineq := kruzhkov_ineq_swap hsol (hsol.2.1 y) hφ_cd hφ_supp hφ_nn
    have hdt : ∀ t ∈ Ioi (0 : ℝ),
        (∫ u : ℝ, |ρ t u - ρ₀ y| * deriv (fun s ↦ φ (s, u)) t) =
        -((1 / h) * st' ((t - h) / h) *
          ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) := fun t ht ↦ by
      have hsub : (fun u : ℝ ↦ |ρ t u - ρ₀ y| * deriv (fun s ↦ φ (s, u)) t) =
          fun u ↦ -((1 / h) * st' ((t - h) / h)) *
            (|ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) := funext fun u ↦ by
        have hd : deriv (fun s ↦ φ (s, u)) t =
            deriv (initWeight h) t * (cutoff R u * mol δ (u - y)) := by
          dsimp only [φ]
          exact deriv_mul_const (hinit_cd.differentiable (by simp) t) _
        rw [hd, deriv_initWeight_of_pos hh_pos ht]; ring
      rw [hsub, integral_const_mul, neg_mul]
    have hdu : ∀ t ∈ Ioi (0 : ℝ),
        (∫ u : ℝ, kruzhkovEntropyFlux (ρ₀ y) (ρ t u) * deriv (fun v ↦ φ (t, v)) u) =
        initWeight h t * ∫ u : ℝ, kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
          deriv (fun v ↦ cutoff R v * mol δ (v - y)) u := fun t _ ↦ by
      have hsub : (fun u : ℝ ↦ kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
            deriv (fun v ↦ φ (t, v)) u) =
          fun u ↦ initWeight h t * (kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
            deriv (fun v ↦ cutoff R v * mol δ (v - y)) u) := funext fun u ↦ by
        have hdiff_u : DifferentiableAt ℝ (fun v ↦ cutoff R v * mol δ (v - y)) u :=
          ((contDiff_cutoff R).mul
            ((contDiff_mol δ).comp (contDiff_id.sub contDiff_const))).differentiable (by simp) u
        have hd : deriv (fun v ↦ φ (t, v)) u =
            initWeight h t * deriv (fun v ↦ cutoff R v * mol δ (v - y)) u := by
          dsimp only [φ]
          exact deriv_const_mul (initWeight h t) hdiff_u
        rw [hd]; ring
      rw [hsub, integral_const_mul]
    have ht0 : (∫ u : ℝ, |ρ₀ u - ρ₀ y| * φ (0, u)) =
        ∫ u : ℝ, |ρ₀ u - ρ₀ y| * cutoff R u * mol δ (u - y) := by
      congr 1; ext u; dsimp only [φ]; rw [initWeight_zero hh_pos, one_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hdt, integral_neg,
      setIntegral_congr_fun measurableSet_Ioi hdu, ht0] at hineq
    linarith
  have hterm2_y : ∀ y : ℝ,
      (∫ t in Ioi (0 : ℝ), initWeight h t *
        ∫ u : ℝ, kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
          deriv (fun v ↦ cutoff R v * mol δ (v - y)) u) ≤ 2 * h * (2 * (R + 1) * Csp) := fun y ↦ by
    have hsplit : (∫ t in Ioi (0 : ℝ), initWeight h t *
        ∫ u : ℝ, kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
          deriv (fun v ↦ cutoff R v * mol δ (v - y)) u) =
        ∫ t in Ioc (0 : ℝ) (2 * h), initWeight h t *
          ∫ u : ℝ, kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
            deriv (fun v ↦ cutoff R v * mol δ (v - y)) u := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        Ioc_subset_Ioi_self (ae_of_all _ fun t ht ↦ ?_)
      have hgt : 2 * h < t := not_le.mp fun hle ↦ ht.2 ⟨ht.1, hle⟩
      rw [initWeight_eq_zero_of_ge hh_pos hgt.le, zero_mul]
    rw [hsplit]
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 (2 * h))
      (f := fun t ↦ initWeight h t *
        ∫ u : ℝ, kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
          deriv (fun v ↦ cutoff R v * mol δ (v - y)) u)
      (C := 2 * (R + 1) * Csp) measure_Ioc_lt_top fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (initWeight_nonneg h t)]
        have hout : ∀ u ∉ Icc (-(R + 1)) (R + 1),
            kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
              deriv (fun v ↦ cutoff R v * mol δ (v - y)) u = 0 := fun u hu ↦ by
          rw [deriv_eq_zero_of_zero_outside (fun v hv ↦ by rw [cutoff_eq_zero hv, zero_mul])
            (abs_gt_of_not_mem_Icc hu), mul_zero]
        have hiu : |∫ u : ℝ, kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
            deriv (fun v ↦ cutoff R v * mol δ (v - y)) u| ≤ 2 * (R + 1) * Csp := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
          have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
            (s := Icc (-(R + 1)) (R + 1))
            (f := fun u ↦ kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
              deriv (fun v ↦ cutoff R v * mol δ (v - y)) u)
            (C := Csp) measure_Icc_lt_top fun u _ ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              have hq : |kruzhkovEntropyFlux (ρ₀ y) (ρ t u)| ≤ 1 :=
                (abs_kruzhkovEntropyFlux_le (hsol.2.1 y) (hsol.2.2.2.1 t u ht.1.le)).trans
                  (abs_le.mpr ⟨by linarith [(hsol.2.2.2.1 t u ht.1.le).1, (hsol.2.1 y).2],
                    by linarith [(hsol.2.2.2.1 t u ht.1.le).2, (hsol.2.1 y).1]⟩)
              nlinarith [hsp_bd y u, abs_nonneg (deriv (fun v ↦ cutoff R v * mol δ (v - y)) u)]
          rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)] at h1
          exact h1.trans_eq (by ring)
        nlinarith [initWeight_le_one h t, abs_nonneg (∫ u : ℝ, kruzhkovEntropyFlux (ρ₀ y) (ρ t u) *
          deriv (fun v ↦ cutoff R v * mol δ (v - y)) u)]
    rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity)] at hnorm
    exact (le_abs_self _).trans (hnorm.trans_eq (by ring))
  have hcombined : ∀ y ∈ Icc (-(R + 2)) (R + 2),
      (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
        ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) ≤
      2 * h * (2 * (R + 1) * Csp) + ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| := fun y hy ↦ by
    have hi_l := integrable_abs_cutoff_mol (R := R) (c := ρ₀ y) hδ_pos hsol.1 (fun u ↦ abs_le.mpr
      ⟨by linarith [(hsol.2.1 u).1, (hsol.2.1 y).2],
        by linarith [(hsol.2.1 u).2, (hsol.2.1 y).1]⟩) y
    have hi_r := integrable_mol_abs_diff_slice hδ_pos hρ₀c_m hρ₀c_bd y
    have h3 : (∫ u : ℝ, |ρ₀ u - ρ₀ y| * cutoff R u * mol δ (u - y)) ≤
        ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| := by
      refine integral_mono hi_l hi_r fun u ↦ ?_
      by_cases hu : u ∈ Icc (-(R + 1)) (R + 1)
      · have hu2 : u ∈ Icc (-(R + 2)) (R + 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        dsimp only [ρ₀c]; simp only [hu2, hy, ↓reduceIte]
        have h1 := mul_le_of_le_one_right (abs_nonneg (ρ₀ u - ρ₀ y)) (cutoff_le_one R u)
        nlinarith [mol_nonneg hδ_pos (u - y)]
      · rw [cutoff_eq_zero (abs_gt_of_not_mem_Icc hu).le, mul_zero, zero_mul]
        exact mul_nonneg (mol_nonneg hδ_pos _) (abs_nonneg _)
    linarith [hkruzh_y y, hterm2_y y]
  have hslice : ∀ t ∈ Ioi (0 : ℝ),
      (∫ u in Icc (-R) R, |ρ t u - ρ₀ u|) ≤
      (∫ y in Icc (-(R + 2)) (R + 2),
        ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) +
      ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| := fun t ht ↦ by
    have hmol_y1 : ∀ u ∈ Icc (-R) R,
        (∫ y in Icc (-(R + 2)) (R + 2), mol δ (u - y)) = 1 := fun u hu ↦ by
      have hout : ∀ y ∉ Icc (-(R + 2)) (R + 2), mol δ (u - y) = 0 := fun y hy ↦ by
        refine mol_eq_zero_of_abs hδ_pos ?_
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with h1 | h1
        · exact (by linarith [hu.1] : δ / 2 ≤ u - y).trans (le_abs_self _)
        · exact (by linarith [hu.2] : δ / 2 ≤ -(u - y)).trans (neg_le_abs _)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      simpa using (integral_sub_left_eq_self (mol δ) volume u).trans (integral_mol hδ_pos)
    have hρt_m : Measurable (fun u ↦ ρ t u) :=
      hsol.2.2.1.comp (measurable_const.prodMk measurable_id)
    have hP1 : Integrable (fun p : ℝ × ℝ ↦ |ρ t p.1 - ρ₀ p.2| * cutoff R p.1 * mol δ (p.1 - p.2))
        ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-(R + 2)) (R + 2)))) := by
      rw [Measure.prod_restrict]
      refine (integrableOn_const (C := Cm) (hs := by
        rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne
          measure_Icc_lt_top.ne)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · exact (((continuous_abs.measurable.comp
            ((hρt_m.comp measurable_fst).sub (hsol.1.comp measurable_snd))).mul
          ((contDiff_cutoff R).continuous.measurable.comp measurable_fst)).mul
          ((contDiff_mol δ).continuous.measurable.comp
            (measurable_fst.sub measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (cutoff_nonneg R p.1))
          (mol_nonneg hδ_pos _))]
        have h1 : |ρ t p.1 - ρ₀ p.2| ≤ 1 := abs_le.mpr
          ⟨by linarith [(hsol.2.2.2.1 t p.1 ht.le).1, (hsol.2.1 p.2).2],
            by linarith [(hsol.2.2.2.1 t p.1 ht.le).2, (hsol.2.1 p.2).1]⟩
        have h12 : |ρ t p.1 - ρ₀ p.2| * cutoff R p.1 ≤ 1 := by
          nlinarith [abs_nonneg (ρ t p.1 - ρ₀ p.2), cutoff_le_one R p.1, cutoff_nonneg R p.1]
        nlinarith [hmol_le (p.1 - p.2), mol_nonneg hδ_pos (p.1 - p.2),
          mul_nonneg (abs_nonneg (ρ t p.1 - ρ₀ p.2)) (cutoff_nonneg R p.1)]
    have hP2 : Integrable (fun p : ℝ × ℝ ↦ mol δ (p.1 - p.2) * |ρ₀c p.1 - ρ₀c p.2|)
        ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc (-(R + 2)) (R + 2)))) := by
      rw [Measure.prod_restrict]
      refine (integrableOn_const (C := 2 * Cm) (hs := by
        rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne
          measure_Icc_lt_top.ne)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · exact (((contDiff_mol δ).continuous.measurable.comp
            (measurable_fst.sub measurable_snd)).mul
          (continuous_abs.measurable.comp
            ((hρ₀c_m.comp measurable_fst).sub (hρ₀c_m.comp measurable_snd)))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (mol_nonneg hδ_pos _) (abs_nonneg _))]
        have h1 : |ρ₀c p.1 - ρ₀c p.2| ≤ 2 := by
          linarith [abs_sub (ρ₀c p.1) (ρ₀c p.2), hρ₀c_bd p.1, hρ₀c_bd p.2]
        nlinarith [hmol_le (p.1 - p.2), mol_nonneg hδ_pos (p.1 - p.2)]
    have htri_u : ∀ u ∈ Icc (-R) R,
        |ρ t u - ρ₀ u| ≤ ∫ y in Icc (-(R + 2)) (R + 2),
          (|ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y) +
            mol δ (u - y) * |ρ₀c u - ρ₀c y|) := fun u hu ↦ by
      have h1 : |ρ t u - ρ₀ u| = ∫ y in Icc (-(R + 2)) (R + 2),
          |ρ t u - ρ₀ u| * mol δ (u - y) := by
        rw [integral_const_mul, hmol_y1 u hu, mul_one]
      rw [h1]
      have hi1 : IntegrableOn (fun y ↦ |ρ t u - ρ₀ u| * mol δ (u - y))
          (Icc (-(R + 2)) (R + 2)) volume :=
        ((contDiff_mol δ).continuous.comp
          (continuous_const.sub continuous_id)).integrableOn_Icc.const_mul _
      have hi2 : IntegrableOn (fun y ↦ |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y) +
          mol δ (u - y) * |ρ₀c u - ρ₀c y|) (Icc (-(R + 2)) (R + 2)) volume := by
        refine (integrableOn_const (C := 3 * Cm) (hs := measure_Icc_lt_top.ne)).mono' ?_
          (ae_of_all _ fun y ↦ ?_)
        · exact ((((continuous_abs.measurable.comp (measurable_const.sub hsol.1)).mul
              measurable_const).mul ((contDiff_mol δ).continuous.measurable.comp
                (measurable_const.sub measurable_id))).add
            (((contDiff_mol δ).continuous.measurable.comp
                (measurable_const.sub measurable_id)).mul
              (continuous_abs.measurable.comp (measurable_const.sub hρ₀c_m)))).aestronglyMeasurable
        · have h1' : |ρ t u - ρ₀ y| ≤ 1 := abs_le.mpr
            ⟨by linarith [(hsol.2.2.2.1 t u ht.le).1, (hsol.2.1 y).2],
              by linarith [(hsol.2.2.2.1 t u ht.le).2, (hsol.2.1 y).1]⟩
          have h2' : |ρ₀c u - ρ₀c y| ≤ 2 := by
            linarith [abs_sub (ρ₀c u) (ρ₀c y), hρ₀c_bd u, hρ₀c_bd y]
          have hnn1 : 0 ≤ |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y) :=
            mul_nonneg (mul_nonneg (abs_nonneg _) (cutoff_nonneg R u)) (mol_nonneg hδ_pos _)
          rw [Real.norm_of_nonneg
            (add_nonneg hnn1 (mul_nonneg (mol_nonneg hδ_pos _) (abs_nonneg _)))]
          have h12 : |ρ t u - ρ₀ y| * cutoff R u ≤ 1 := by
            nlinarith [abs_nonneg (ρ t u - ρ₀ y), cutoff_le_one R u, cutoff_nonneg R u]
          nlinarith [hmol_le (u - y), mol_nonneg hδ_pos (u - y),
            mul_nonneg (abs_nonneg (ρ t u - ρ₀ y)) (cutoff_nonneg R u)]
      refine setIntegral_mono_on hi1 hi2 measurableSet_Icc fun y hy ↦ ?_
      rw [cutoff_eq_one hu, mul_one]
      have hu2 : u ∈ Icc (-(R + 2)) (R + 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      dsimp only [ρ₀c]; simp only [hu2, hy, ↓reduceIte]
      have htri := abs_sub_le (ρ t u) (ρ₀ y) (ρ₀ u)
      rw [abs_sub_comm (ρ₀ y) (ρ₀ u)] at htri
      nlinarith [mol_nonneg hδ_pos (u - y)]
    have hl_int : IntegrableOn (fun u ↦ |ρ t u - ρ₀ u|) (Icc (-R) R) volume :=
      (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).mono'
        (continuous_abs.measurable.comp (hρt_m.sub hsol.1)).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_le.mpr ⟨by linarith [(hsol.2.2.2.1 t u ht.le).1, (hsol.2.1 u).2],
            by linarith [(hsol.2.2.2.1 t u ht.le).2, (hsol.2.1 u).1]⟩)
    have hQ1 : Integrable (fun p : ℝ × ℝ ↦ |ρ t p.2 - ρ₀ p.1| * cutoff R p.2 * mol δ (p.2 - p.1))
        ((volume.restrict (Icc (-(R + 2)) (R + 2))).prod volume) := by
      have hmeas : ((volume.restrict (Icc (-(R + 2)) (R + 2))).prod volume : Measure (ℝ × ℝ)) =
          (volume : Measure (ℝ × ℝ)).restrict (Icc (-(R + 2)) (R + 2) ×ˢ univ) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hmeas]
      have hAll : Integrable (fun p : ℝ × ℝ ↦
          |ρ t p.2 - ρ₀ p.1| * cutoff R p.2 * mol δ (p.2 - p.1)) volume := by
        refine integrable_of_bounded_support
          ((isCompact_Icc (a := -(R + 2)) (b := R + 2)).prod
            (isCompact_Icc (a := -(R + 1)) (b := R + 1))) Cm ?_ ?_ ?_
        · exact (((continuous_abs.measurable.comp
              ((hρt_m.comp measurable_snd).sub (hsol.1.comp measurable_fst))).mul
            ((contDiff_cutoff R).continuous.measurable.comp measurable_snd)).mul
            ((contDiff_mol δ).continuous.measurable.comp
              (measurable_snd.sub measurable_fst))).aestronglyMeasurable
        · intro p
          rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (cutoff_nonneg R p.2),
            abs_of_nonneg (mol_nonneg hδ_pos _)]
          have h1' : |ρ t p.2 - ρ₀ p.1| ≤ 1 := abs_le.mpr
            ⟨by linarith [(hsol.2.2.2.1 t p.2 ht.le).1, (hsol.2.1 p.1).2],
              by linarith [(hsol.2.2.2.1 t p.2 ht.le).2, (hsol.2.1 p.1).1]⟩
          have h12 : |ρ t p.2 - ρ₀ p.1| * cutoff R p.2 ≤ 1 := by
            nlinarith [abs_nonneg (ρ t p.2 - ρ₀ p.1), cutoff_le_one R p.2, cutoff_nonneg R p.2]
          nlinarith [hmol_le (p.2 - p.1), mol_nonneg hδ_pos (p.2 - p.1),
            mul_nonneg (abs_nonneg (ρ t p.2 - ρ₀ p.1)) (cutoff_nonneg R p.2)]
        · intro p hp
          by_cases h2 : p.2 ∈ Icc (-(R + 1)) (R + 1)
          · have h1 : p.1 ∉ Icc (-(R + 2)) (R + 2) := fun h1' ↦ hp ⟨h1', h2⟩
            rw [mem_Icc, not_and_or, not_le, not_le] at h1
            have hge : δ / 2 ≤ |p.2 - p.1| := by
              rcases h1 with ha | ha
              · exact (by linarith [h2.1] : δ / 2 ≤ p.2 - p.1).trans (le_abs_self _)
              · exact (by linarith [h2.2] : δ / 2 ≤ -(p.2 - p.1)).trans (neg_le_abs _)
            rw [mol_eq_zero_of_abs hδ_pos hge, mul_zero]
          · rw [cutoff_eq_zero (abs_gt_of_not_mem_Icc h2).le, mul_zero, zero_mul]
      exact hAll.integrableOn
    calc (∫ u in Icc (-R) R, |ρ t u - ρ₀ u|)
        ≤ ∫ u in Icc (-R) R, ∫ y in Icc (-(R + 2)) (R + 2),
            (|ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y) + mol δ (u - y) * |ρ₀c u - ρ₀c y|) :=
          setIntegral_mono_on hl_int (hP1.add hP2).integral_prod_left measurableSet_Icc htri_u
      _ = (∫ y in Icc (-(R + 2)) (R + 2), ∫ u in Icc (-R) R,
            |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) +
          (∫ y in Icc (-(R + 2)) (R + 2), ∫ u in Icc (-R) R,
            mol δ (u - y) * |ρ₀c u - ρ₀c y|) := by
          rw [MeasureTheory.integral_integral_swap (hP1.add hP2),
            ← integral_add hP1.integral_prod_right hP2.integral_prod_right]
          refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
          exact integral_add
            (integrable_abs_cutoff_mol (R := R) (c := ρ₀ y) hδ_pos hρt_m (fun u ↦ abs_le.mpr
              ⟨by linarith [(hsol.2.2.2.1 t u ht.le).1, (hsol.2.1 y).2],
                by linarith [(hsol.2.2.2.1 t u ht.le).2, (hsol.2.1 y).1]⟩) y).integrableOn
            (integrable_mol_abs_diff_slice hδ_pos hρ₀c_m hρ₀c_bd y).integrableOn
      _ ≤ (∫ y in Icc (-(R + 2)) (R + 2),
            ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) +
          ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| := by
          refine add_le_add ?_ ?_
          · refine setIntegral_mono_on hP1.integral_prod_right hQ1.integral_prod_left
              measurableSet_Icc fun y _ ↦ setIntegral_le_integral
                (integrable_abs_cutoff_mol (R := R) (c := ρ₀ y) hδ_pos hρt_m (fun u ↦ abs_le.mpr
                  ⟨by linarith [(hsol.2.2.2.1 t u ht.le).1, (hsol.2.1 y).2],
                    by linarith [(hsol.2.2.2.1 t u ht.le).2, (hsol.2.1 y).1]⟩) y)
                (ae_of_all _ fun u ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (cutoff_nonneg R u))
                  (mol_nonneg hδ_pos _))
          · calc (∫ y in Icc (-(R + 2)) (R + 2), ∫ u in Icc (-R) R,
                  mol δ (u - y) * |ρ₀c u - ρ₀c y|)
                ≤ ∫ y in Icc (-(R + 2)) (R + 2), ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| :=
                  setIntegral_mono_on hP2.integral_prod_right hQ2.integral_prod_left.integrableOn
                    measurableSet_Icc fun y _ ↦ setIntegral_le_integral
                      (integrable_mol_abs_diff_slice hδ_pos hρ₀c_m hρ₀c_bd y)
                      (ae_of_all _ fun u ↦ mul_nonneg (mol_nonneg hδ_pos _) (abs_nonneg _))
              _ ≤ ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| :=
                  setIntegral_le_integral hQ2.integral_prod_left
                    (ae_of_all _ fun y ↦ integral_nonneg fun u ↦
                      mul_nonneg (mol_nonneg hδ_pos _) (abs_nonneg _))
  have hw_c : Continuous (fun t : ℝ ↦ (1 / h) * st' ((t - h) / h)) :=
    continuous_const.mul (contDiff_st'.continuous.comp
      ((continuous_id.sub continuous_const).div_const h))
  have hw_int : IntegrableOn (fun t ↦ (1 / h) * st' ((t - h) / h)) (Ioi 0) volume := by
    refine (integrable_of_bounded_support (f := fun t ↦ (1 / h) * st' ((t - h) / h))
      (isCompact_Icc (a := h) (b := 2 * h)) ((1 / h) * Cs) hw_c.aestronglyMeasurable
      (fun t ↦ by
        rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (st'_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hst'_le _) (by positivity))
      (fun t ht ↦ by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h1
        · rw [st'_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh_pos.le),
            mul_zero]
        · rw [st'_eq_zero_of_one_le ((le_div_iff₀ hh_pos).mpr (by linarith)),
            mul_zero])).integrableOn
  have hBig : Integrable (Function.uncurry fun t y : ℝ ↦ (1 / h) * st' ((t - h) / h) *
      ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (-(R + 2)) (R + 2)))) := by
    have hdom := hw_int.mul_prod (integrableOn_const (C := 2 * (R + 1) * Cm)
      (s := Icc (-(R + 2)) (R + 2)) (μ := volume) (hs := measure_Icc_lt_top.ne))
    refine hdom.mono' ?_ ?_
    · refine ((hw_c.measurable.comp measurable_fst).mul ?_).aestronglyMeasurable
      have h3sm : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) ↦
          |ρ p.1 u - ρ₀ p.2| * cutoff R u * mol δ (u - p.2)) :=
        (((continuous_abs.measurable.comp
            ((hsol.2.2.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
              (hsol.1.comp (measurable_snd.comp measurable_fst)))).mul
          ((contDiff_cutoff R).continuous.measurable.comp measurable_snd)).mul
          ((contDiff_mol δ).continuous.measurable.comp
            (measurable_snd.sub (measurable_snd.comp measurable_fst)))).stronglyMeasurable
      exact h3sm.integral_prod_right.measurable
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Icc)] with p hp
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (st'_nonneg _))
        (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (cutoff_nonneg R _))
          (mol_nonneg hδ_pos _)))]
      have hiu : (∫ u : ℝ, |ρ p.1 u - ρ₀ p.2| * cutoff R u * mol δ (u - p.2)) ≤
          2 * (R + 1) * Cm := by
        have hout : ∀ u ∉ Icc (-(R + 1)) (R + 1),
            |ρ p.1 u - ρ₀ p.2| * cutoff R u * mol δ (u - p.2) = 0 := fun u hu ↦ by
          rw [cutoff_eq_zero (abs_gt_of_not_mem_Icc hu).le, mul_zero, zero_mul]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
        have h1 := setIntegral_le_const_mul (μ := volume) (s := Icc (-(R + 1)) (R + 1)) (C := Cm)
          (f := fun u ↦ |ρ p.1 u - ρ₀ p.2| * cutoff R u * mol δ (u - p.2))
          measure_Icc_lt_top
          (fun u _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (cutoff_nonneg R u))
            (mol_nonneg hδ_pos _))
          fun u _ ↦ by
            have h1' : |ρ p.1 u - ρ₀ p.2| ≤ 1 := abs_le.mpr
              ⟨by linarith [(hsol.2.2.2.1 p.1 u hp.1.le).1, (hsol.2.1 p.2).2],
                by linarith [(hsol.2.2.2.1 p.1 u hp.1.le).2, (hsol.2.1 p.2).1]⟩
            have h12 : |ρ p.1 u - ρ₀ p.2| * cutoff R u ≤ 1 := by
              nlinarith [abs_nonneg (ρ p.1 u - ρ₀ p.2), cutoff_le_one R u, cutoff_nonneg R u]
            nlinarith [hmol_le (u - p.2), mol_nonneg hδ_pos (u - p.2),
              mul_nonneg (abs_nonneg (ρ p.1 u - ρ₀ p.2)) (cutoff_nonneg R u)]
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
        linarith
      exact mul_le_mul_of_nonneg_left hiu (mul_nonneg (by positivity) (st'_nonneg _))
  have hLHS_int : IntegrableOn (fun t ↦ (1 / h) * st' ((t - h) / h) *
      ∫ u in Icc (-R) R, |ρ t u - ρ₀ u|) (Ioi 0) volume := by
    refine (hw_int.mul_const (2 * R)).mono' ?_ ?_
    · refine (hw_c.measurable.mul ?_).aestronglyMeasurable
      have h2sm : StronglyMeasurable (Function.uncurry fun t u : ℝ ↦ |ρ t u - ρ₀ u|) :=
        (continuous_abs.measurable.comp
          (hsol.2.2.1.sub (hsol.1.comp measurable_snd))).stronglyMeasurable
      exact h2sm.integral_prod_right.measurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (st'_nonneg _))
        (integral_nonneg fun _ ↦ abs_nonneg _))]
      have hiu : (∫ u in Icc (-R) R, |ρ t u - ρ₀ u|) ≤ 2 * R := by
        have h1 := setIntegral_le_const_mul (μ := volume) (s := Icc (-R) R) (C := (1 : ℝ))
          (f := fun u ↦ |ρ t u - ρ₀ u|) measure_Icc_lt_top (fun _ _ ↦ abs_nonneg _) fun u _ ↦
            abs_le.mpr ⟨by linarith [(hsol.2.2.2.1 t u ht.le).1, (hsol.2.1 u).2],
              by linarith [(hsol.2.2.2.1 t u ht.le).2, (hsol.2.1 u).1]⟩
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1
        linarith
      exact mul_le_mul_of_nonneg_left hiu (mul_nonneg (by positivity) (st'_nonneg _))
  have hBig1 : IntegrableOn (fun t ↦ (1 / h) * st' ((t - h) / h) *
      ∫ y in Icc (-(R + 2)) (R + 2),
        ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) (Ioi 0) volume := by
    have h1 := hBig.integral_prod_left
    refine h1.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [Function.uncurry]
    exact integral_const_mul _ _
  have hRHS_int : IntegrableOn (fun t ↦ (1 / h) * st' ((t - h) / h) *
      ((∫ y in Icc (-(R + 2)) (R + 2),
          ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) +
        ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y|)) (Ioi 0) volume := by
    refine (hBig1.add (hw_int.mul_const
      (∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y|))).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [Pi.add_apply]; ring
  have htarget_le :
      (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) * ∫ u in Icc (-R) R, |ρ t u - ρ₀ u|) ≤
      (∫ y in Icc (-(R + 2)) (R + 2),
        ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
          ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) +
      ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| := by
    calc (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) * ∫ u in Icc (-R) R, |ρ t u - ρ₀ u|)
        ≤ ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
            ((∫ y in Icc (-(R + 2)) (R + 2),
                ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) +
              ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y|) :=
          setIntegral_mono_on hLHS_int hRHS_int measurableSet_Ioi fun t ht ↦
            mul_le_mul_of_nonneg_left (hslice t ht) (mul_nonneg (by positivity) (st'_nonneg _))
      _ = (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
            ∫ y in Icc (-(R + 2)) (R + 2),
              ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) +
          (∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
            ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y|) := by
          simp_rw [mul_add]
          exact integral_add hBig1
            (hw_int.mul_const (∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y|))
      _ = (∫ y in Icc (-(R + 2)) (R + 2),
            ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
              ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) +
          ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| := by
          congr 1
          · simpa only [integral_const_mul] using MeasureTheory.integral_integral_swap hBig
          · rw [integral_mul_const, integral_st'_scaled hh_pos, one_mul]
  have hmain_le :
      (∫ y in Icc (-(R + 2)) (R + 2),
        ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
          ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y)) ≤
      h * Ksp + ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| := by
    calc (∫ y in Icc (-(R + 2)) (R + 2),
          ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
            ∫ u : ℝ, |ρ t u - ρ₀ y| * cutoff R u * mol δ (u - y))
        ≤ ∫ y in Icc (-(R + 2)) (R + 2),
            (2 * h * (2 * (R + 1) * Csp) + ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y|) :=
          setIntegral_mono_on hBig.integral_prod_right
            ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
              hQ2.integral_prod_left.integrableOn) measurableSet_Icc hcombined
      _ = (∫ _ in Icc (-(R + 2)) (R + 2), (2 * h * (2 * (R + 1) * Csp))) +
          ∫ y in Icc (-(R + 2)) (R + 2), ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| :=
          integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
            hQ2.integral_prod_left.integrableOn
      _ ≤ h * Ksp + ∫ y : ℝ, ∫ u : ℝ, mol δ (u - y) * |ρ₀c u - ρ₀c y| := by
          refine add_le_add ?_ (setIntegral_le_integral hQ2.integral_prod_left
            (ae_of_all _ fun y ↦ integral_nonneg fun u ↦
              mul_nonneg (mol_nonneg hδ_pos _) (abs_nonneg _)))
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]
          dsimp only [Ksp]; linarith
  have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), (1 / h) * st' ((t - h) / h) *
      ∫ u in Icc (-R) R, |ρ t u - ρ₀ u| :=
    integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (by positivity) (st'_nonneg _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  rw [abs_of_nonneg hnn]
  have hhK : h * Ksp < ε / 2 := by
    have := mul_lt_mul_of_pos_right hh_bd hKsp_pos
    have heq : ε / (2 * Ksp) * Ksp = ε / 2 := by field_simp [hKsp_pos.ne']
    linarith
  linarith

end InitialTrace

end ProbabilityTheory
