/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticDifferentialEquation.OsgoodModulus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Process.Indistinguishable

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Process.ContinuousAE

/-!
# Yamada–Watanabe Smooth Mollifiers and Pathwise Uniqueness

Formalizes explicit nested Yamada–Watanabe cutoffs, $C^2(\mathbb{R})$ even absolute-value
mollifiers with localized quadratic-variation bounds, the Yamada–Watanabe $L^1$ expectation
smoothing estimate, and simultaneous pathwise uniqueness (`ProbabilityTheory.Indistinguishable`
and probability-one global trajectory agreement) for one-dimensional Itô diffusions.

## Main definitions

* `PaperLib.ProbabilityTheory.yamadaWatanabeCutoff`: nested cutoff sequence
  $(a_n)_{n \in \mathbb{N}}$ in $(0, 1]$ anchored at $a_0 = 1$ with
  $\int_{a_n}^{a_{n-1}} \rho(u)^{-2}\,\mathrm{d}u = n$.
* `PaperLib.ProbabilityTheory.yamadaWatanabeMollifier`: explicit $C^2(\mathbb{R})$ even
  approximation $\psi_n$ of $|\cdot|$.
* `PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation`: smooth-test-function Itô
  expectation identity for the difference of two diffusion solutions.

## Main results

* `PaperLib.ProbabilityTheory.yamadaWatanabeCutoff_zero`,
  `PaperLib.ProbabilityTheory.yamadaWatanabeCutoff_pos`,
  `PaperLib.ProbabilityTheory.yamadaWatanabeCutoff_succ_lt`,
  `PaperLib.ProbabilityTheory.strictAnti_yamadaWatanabeCutoff`,
  `PaperLib.ProbabilityTheory.yamadaWatanabeCutoff_le_one`,
  `PaperLib.ProbabilityTheory.integral_yamadaWatanabeCutoff`,
  `PaperLib.ProbabilityTheory.tendsto_yamadaWatanabeCutoff`: positivity, strict decay to $0$, and
  normalization of the nested cutoffs.
* `PaperLib.ProbabilityTheory.contDiff_yamadaWatanabeMollifier`,
  `PaperLib.ProbabilityTheory.yamadaWatanabeMollifier_zero`,
  `PaperLib.ProbabilityTheory.yamadaWatanabeMollifier_neg`,
  `PaperLib.ProbabilityTheory.yamadaWatanabeMollifier_nonneg`,
  `PaperLib.ProbabilityTheory.abs_sub_le_yamadaWatanabeMollifier`,
  `PaperLib.ProbabilityTheory.yamadaWatanabeMollifier_le_abs`,
  `PaperLib.ProbabilityTheory.abs_deriv_yamadaWatanabeMollifier_le_one`,
  `PaperLib.ProbabilityTheory.exists_abs_deriv_deriv_yamadaWatanabeMollifier_le`,
  `PaperLib.ProbabilityTheory.deriv_yamadaWatanabeMollifier_eq_zero_of_abs_le`,
  `PaperLib.ProbabilityTheory.deriv_yamadaWatanabeMollifier_eq_sign_of_le_abs`,
  `PaperLib.ProbabilityTheory.deriv_deriv_yamadaWatanabeMollifier_nonneg`,
  `PaperLib.ProbabilityTheory.deriv_deriv_yamadaWatanabeMollifier_eq_zero_of_notMem_Ioo`,
  `PaperLib.ProbabilityTheory.deriv_deriv_yamadaWatanabeMollifier_le`,
  `PaperLib.ProbabilityTheory.quadratic_bound_yamadaWatanabeMollifier`: $C^2$ regularity,
  approximation bounds, derivative localization, and global quadratic-variation bound.
* `PaperLib.ProbabilityTheory.satisfiesSmoothItoExpectation_iff`,
  `PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation.symm`,
  `PaperLib.ProbabilityTheory.integral_abs_sub_le_yamadaWatanabe`,
  `PaperLib.ProbabilityTheory.integral_abs_sub_le_integral_isOsgoodModulus_of_yamadaWatanabe`,
  `PaperLib.ProbabilityTheory.integral_abs_sub_eq_zero_of_yamadaWatanabe`,
  `PaperLib.ProbabilityTheory.indistinguishable_of_yamadaWatanabe`,
  `PaperLib.ProbabilityTheory.measure_forall_eq_one_of_yamadaWatanabe`,
  `PaperLib.ProbabilityTheory.satisfiesSmoothItoExpectation_self`: Yamada–Watanabe $L^1$
  estimate and pathwise uniqueness.

## References

* T. Yamada and S. Watanabe, *On the uniqueness of solutions of stochastic differential equations*
  (1971), Journal of Mathematics of Kyoto University 11, 155--167, Theorem 1,
  doi:10.1215/kjm/1250523691.
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes* (1989),
  North-Holland, Amsterdam, Ch. IV.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus* (1991), Graduate Texts in
  Mathematics.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Ch. 3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

stochastic differential equations, Yamada-Watanabe, pathwise uniqueness, mollifier, Osgood modulus
-/

public section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory

section YamadaWatanabeApproximation

private lemma exists_cutoff_step {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {a c : ℝ} (ha_pos : 0 < a) (hc_pos : 0 < c) :
    ∃ r ∈ Ioo 0 a, ∫ u in r..a, (ρ u ^ 2)⁻¹ = c := by
  have hsq := hρ.isOsgoodModulus_sq
  let H : ℝ → ℝ := fun r ↦ ∫ u in r..a, (ρ u ^ 2)⁻¹
  have hH_a : H a = 0 := by simp [H]
  rcases (((hsq.tendsto_integral_inv_of_pos ha_pos).eventually (eventually_gt_atTop c)).and
    (Ioo_mem_nhdsGT ha_pos)).exists with ⟨r₀, hr₀_gt, hr₀_mem⟩
  have hH_contOn : ContinuousOn H (Icc r₀ a) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [uIcc_comm, uIcc_of_le hr₀_mem.2.le]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr₀_mem.2.le).mp
            (hsq.intervalIntegrable_inv hr₀_mem.1 ha_pos))
    rw [uIcc_comm, uIcc_of_le hr₀_mem.2.le] at hc
    exact hc.neg.congr fun r _ ↦ intervalIntegral.integral_symm a r
  rcases intermediate_value_Icc' hr₀_mem.2.le hH_contOn ⟨hH_a.le.trans hc_pos.le, hr₀_gt.le⟩
    with ⟨r, hr_Icc, hr_eq⟩
  refine ⟨r, ⟨lt_of_lt_of_le hr₀_mem.1 hr_Icc.1, lt_of_le_of_ne hr_Icc.2 fun heq ↦ ?_⟩, hr_eq⟩
  rw [heq, hH_a] at hr_eq
  exact hc_pos.ne hr_eq

private noncomputable def nextYamadaCutoff (ρ : ℝ → ℝ) (prev c : ℝ) : ℝ := by
  classical
  exact if h : ∃ r ∈ Ioo 0 prev, ∫ u in r..prev, (ρ u ^ 2)⁻¹ = c then
    Classical.choose h else prev / 2

private lemma nextYamadaCutoff_spec {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {prev c : ℝ} (hprev : 0 < prev) (hc : 0 < c) :
    nextYamadaCutoff ρ prev c ∈ Ioo 0 prev ∧
      ∫ u in nextYamadaCutoff ρ prev c..prev, (ρ u ^ 2)⁻¹ = c := by
  classical
  have hex := exists_cutoff_step hρ hprev hc
  have hdef : nextYamadaCutoff ρ prev c = Classical.choose hex := dite_eq_left hex
  rw [hdef]
  exact Classical.choose_spec hex

/-- Nested Yamada–Watanabe cutoff sequence $(a_n)_{n \in \mathbb{N}}$ in $(0, 1]$ anchored at
$a_0 = 1$ with $\int_{a_n}^{a_{n-1}} \rho(u)^{-2}\,\mathrm{d}u = n$ for all $n \ge 1$. -/
noncomputable def yamadaWatanabeCutoff (ρ : ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => nextYamadaCutoff ρ (yamadaWatanabeCutoff ρ n) (n + 1 : ℝ)

/-- Initial anchor $a_0 = 1$ of `PaperLib.ProbabilityTheory.yamadaWatanabeCutoff`. -/
@[simp, grind =]
lemma yamadaWatanabeCutoff_zero (ρ : ℝ → ℝ) : yamadaWatanabeCutoff ρ 0 = 1 := by rfl

private lemma yamadaWatanabeCutoff_succ_eq (ρ : ℝ → ℝ) (n : ℕ) :
    yamadaWatanabeCutoff ρ (n + 1) = nextYamadaCutoff ρ (yamadaWatanabeCutoff ρ n) (n + 1 : ℝ) :=
  rfl

/-- Strict positivity $a_n > 0$ of every Yamada–Watanabe cutoff. -/
theorem yamadaWatanabeCutoff_pos {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1) :
    ∀ n : ℕ, 0 < yamadaWatanabeCutoff ρ n
  | 0 => zero_lt_one
  | n + 1 => by
      rw [yamadaWatanabeCutoff_succ_eq]
      exact (nextYamadaCutoff_spec hρ (yamadaWatanabeCutoff_pos hρ n)
        (by positivity : (0 : ℝ) < (n : ℝ) + 1)).1.1

/-- Strict step decrease $a_{n+1} < a_n$ of `PaperLib.ProbabilityTheory.yamadaWatanabeCutoff`. -/
theorem yamadaWatanabeCutoff_succ_lt {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1) (n : ℕ) :
    yamadaWatanabeCutoff ρ (n + 1) < yamadaWatanabeCutoff ρ n := by
  rw [yamadaWatanabeCutoff_succ_eq]
  exact (nextYamadaCutoff_spec hρ (yamadaWatanabeCutoff_pos hρ n)
    (by positivity : (0 : ℝ) < (n : ℝ) + 1)).1.2

/-- Strict antitonicity of `PaperLib.ProbabilityTheory.yamadaWatanabeCutoff` on $\mathbb{N}$. -/
theorem strictAnti_yamadaWatanabeCutoff {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1) :
    StrictAnti (yamadaWatanabeCutoff ρ) :=
  strictAnti_nat_of_succ_lt (yamadaWatanabeCutoff_succ_lt hρ)

/-- Upper bound $a_n \le 1$ for `PaperLib.ProbabilityTheory.yamadaWatanabeCutoff`. -/
theorem yamadaWatanabeCutoff_le_one {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1) (n : ℕ) :
    yamadaWatanabeCutoff ρ n ≤ 1 := by
  simpa using (strictAnti_yamadaWatanabeCutoff hρ).antitone (Nat.zero_le n)

/-- Normalization identity $\int_{a_n}^{a_{n-1}} \rho(u)^{-2}\,\mathrm{d}u = n$ for $n \ge 1$. -/
theorem integral_yamadaWatanabeCutoff {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ u in yamadaWatanabeCutoff ρ n..yamadaWatanabeCutoff ρ (n - 1), (ρ u ^ 2)⁻¹ = (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, yamadaWatanabeCutoff_succ_eq, Nat.cast_add, Nat.cast_one]
  exact (nextYamadaCutoff_spec hρ (yamadaWatanabeCutoff_pos hρ k)
    (by positivity : (0 : ℝ) < (k : ℝ) + 1)).2

/-- Convergence $\lim_{n \to \infty} a_n = 0$ of
`PaperLib.ProbabilityTheory.yamadaWatanabeCutoff`. -/
theorem tendsto_yamadaWatanabeCutoff {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1) :
    Tendsto (yamadaWatanabeCutoff ρ) atTop (𝓝 0) := by
  have hb : BddBelow (range (yamadaWatanabeCutoff ρ)) :=
    ⟨0, forall_mem_range.mpr fun n ↦ (yamadaWatanabeCutoff_pos hρ n).le⟩
  have hlim := tendsto_atTop_ciInf (strictAnti_yamadaWatanabeCutoff hρ).antitone hb
  have h0_le : 0 ≤ ⨅ n, yamadaWatanabeCutoff ρ n :=
    le_ciInf fun n ↦ (yamadaWatanabeCutoff_pos hρ n).le
  suffices h0_eq : (⨅ n, yamadaWatanabeCutoff ρ n) = 0 by rwa [h0_eq] at hlim
  by_contra hne
  have hL_pos : 0 < ⨅ n, yamadaWatanabeCutoff ρ n := lt_of_le_of_ne h0_le (Ne.symm hne)
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (∫ u in (⨅ k, yamadaWatanabeCutoff ρ k)..1, (ρ u ^ 2)⁻¹)
  have heq := integral_yamadaWatanabeCutoff hρ (Nat.le_add_left 1 n)
  have h_le_B := intervalIntegral.integral_mono_interval (ciInf_le hb (n + 1))
    (yamadaWatanabeCutoff_succ_lt hρ n).le (yamadaWatanabeCutoff_le_one hρ n)
    (Eventually.of_forall fun _ ↦ by positivity)
    (hρ.isOsgoodModulus_sq.intervalIntegrable_inv hL_pos zero_lt_one)
  rw [Nat.add_sub_cancel] at heq
  rw [heq] at h_le_B
  push_cast at h_le_B
  linarith

private noncomputable def yamadaClampedInvSq (ρ : ℝ → ℝ) (a u : ℝ) : ℝ :=
  (ρ (max u (a / 2)) ^ 2)⁻¹

private lemma yamadaClampedInvSq_eq {ρ : ℝ → ℝ} {a v : ℝ} (ha : 0 < a) (hv : a ≤ v) :
    yamadaClampedInvSq ρ a v = (ρ v ^ 2)⁻¹ := by
  simp [yamadaClampedInvSq, max_eq_left ((half_lt_self ha).le.trans hv)]

private lemma continuous_yamadaClampedInvSq {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {a : ℝ} (ha : 0 < a) : Continuous (yamadaClampedInvSq ρ a) :=
  ((hρ.continuousOn.comp_continuous (continuous_id.max continuous_const)
    fun _ ↦ (half_pos ha).le.trans (le_max_right _ _)).pow 2).inv₀ fun _ ↦
      pow_ne_zero 2 (hρ.pos ((half_pos ha).trans_le (le_max_right _ _))).ne'

private lemma integral_add_yamadaClampedInvSq {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {a b : ℝ} {n : ℕ} (ha : 0 < a) (hab : a < b)
    (h_int : ∫ v in a..b, (ρ v ^ 2)⁻¹ = (n : ℝ)) (u : ℝ) :
    (∫ v in a..u, yamadaClampedInvSq ρ a v) +
      (∫ v in u..b, yamadaClampedInvSq ρ a v) = (n : ℝ) := by
  have hq := continuous_yamadaClampedInvSq hρ ha
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable a u) (hq.intervalIntegrable u b), ← h_int]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le hab.le] at hv
  exact yamadaClampedInvSq_eq ha hv.1

private noncomputable def yamadaBumpPos (ρ : ℝ → ℝ) (a b : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  let q := yamadaClampedInvSq ρ a
  (2 / (n : ℝ)) * q u *
    max 0 (min ((2 / (n : ℝ)) * ∫ v in a..u, q v) ((2 / (n : ℝ)) * ∫ v in u..b, q v))

private lemma continuous_yamadaBumpPos {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {a b : ℝ} (ha : 0 < a) (n : ℕ) : Continuous (yamadaBumpPos ρ a b n) := by
  have hq := continuous_yamadaClampedInvSq hρ ha
  have hA : Continuous (fun u ↦ ∫ v in a..u, yamadaClampedInvSq ρ a v) :=
    intervalIntegral.continuous_primitive (fun x y ↦ hq.intervalIntegrable x y) a
  have hB : Continuous (fun u ↦ ∫ v in u..b, yamadaClampedInvSq ρ a v) := by
    rw [show (fun u ↦ ∫ v in u..b, yamadaClampedInvSq ρ a v) =
        fun u ↦ -∫ v in b..u, yamadaClampedInvSq ρ a v from
        funext fun u ↦ intervalIntegral.integral_symm b u]
    exact (intervalIntegral.continuous_primitive (fun x y ↦ hq.intervalIntegrable x y) b).neg
  exact (continuous_const.mul hq).mul
    (continuous_const.max ((continuous_const.mul hA).min (continuous_const.mul hB)))

private lemma yamadaBumpPos_nonneg (ρ : ℝ → ℝ) (a b : ℝ) (n : ℕ) (u : ℝ) :
    0 ≤ yamadaBumpPos ρ a b n u := by
  dsimp [yamadaBumpPos, yamadaClampedInvSq]
  positivity

private lemma yamadaBumpPos_eq_zero_of_notMem {ρ : ℝ → ℝ} (a b : ℝ) (n : ℕ)
    {u : ℝ} (hu : u ∉ Ioo a b) : yamadaBumpPos ρ a b n u = 0 := by
  dsimp [yamadaBumpPos]
  rcases le_or_gt u a with hua | hau
  · have hA_np : ∫ v in a..u, yamadaClampedInvSq ρ a v ≤ 0 := by
      rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hua fun _ _ ↦ by dsimp [yamadaClampedInvSq]; positivity
    rw [max_eq_left ((min_le_left _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hA_np)), mul_zero]
  · have hub : b ≤ u := le_of_not_gt fun hlt ↦ hu ⟨hau, hlt⟩
    have hB_np : ∫ v in u..b, yamadaClampedInvSq ρ a v ≤ 0 := by
      rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hub fun _ _ ↦ by dsimp [yamadaClampedInvSq]; positivity
    rw [max_eq_left ((min_le_right _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hB_np)), mul_zero]

private lemma yamadaBumpPos_le {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {a b : ℝ} {n : ℕ} (ha : 0 < a) (hab : a < b)
    (h_int : ∫ v in a..b, (ρ v ^ 2)⁻¹ = (n : ℝ)) {u : ℝ} (hu : u ∈ Ioo a b) :
    yamadaBumpPos ρ a b n u ≤ 2 / ((n : ℝ) * ρ u ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [yamadaBumpPos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have h_sum := integral_add_yamadaClampedInvSq hρ ha hab h_int u
  have htheta_le : max 0 (min ((2 / (n : ℝ)) * ∫ v in a..u, yamadaClampedInvSq ρ a v)
      ((2 / (n : ℝ)) * ∫ v in u..b, yamadaClampedInvSq ρ a v)) ≤ 1 := by
    refine max_le zero_le_one ?_
    have h1 := min_le_left ((2 / (n : ℝ)) * ∫ v in a..u, yamadaClampedInvSq ρ a v)
      ((2 / (n : ℝ)) * ∫ v in u..b, yamadaClampedInvSq ρ a v)
    have h2 := min_le_right ((2 / (n : ℝ)) * ∫ v in a..u, yamadaClampedInvSq ρ a v)
      ((2 / (n : ℝ)) * ∫ v in u..b, yamadaClampedInvSq ρ a v)
    have hsum2 : (2 / (n : ℝ)) * (∫ v in a..u, yamadaClampedInvSq ρ a v) +
        (2 / (n : ℝ)) * (∫ v in u..b, yamadaClampedInvSq ρ a v) = 2 := by
      rw [← mul_add, h_sum]
      field_simp [hn_pos.ne']
    linarith
  dsimp [yamadaBumpPos]
  rw [yamadaClampedInvSq_eq ha hu.1.le]
  exact (mul_le_mul_of_nonneg_left htheta_le (by positivity)).trans_eq (by ring)

private lemma integral_yamadaBumpPos {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (hab : a < b)
    (h_int : ∫ v in a..b, (ρ v ^ 2)⁻¹ = (n : ℝ)) :
    ∫ u in a..b, yamadaBumpPos ρ a b n u = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq := continuous_yamadaClampedInvSq hρ ha
  -- Step 1: Reparametrize the bump integral via $W(u) = \frac{2}{n} \int_a^u q(v)\,\mathrm{d}v$.
  let W : ℝ → ℝ := fun u ↦ (2 / (n : ℝ)) * ∫ v in a..u, yamadaClampedInvSq ρ a v
  let W' : ℝ → ℝ := fun u ↦ (2 / (n : ℝ)) * yamadaClampedInvSq ρ a u
  have hW_deriv : ∀ u ∈ uIcc a b, HasDerivAt W (W' u) u := fun u _ ↦
    (hq.integral_hasStrictDerivAt a u).hasDerivAt.const_mul (2 / (n : ℝ))
  have hWb : W b = 2 := by
    have h_ab : ∫ v in a..b, yamadaClampedInvSq ρ a v = (n : ℝ) := by
      rw [← h_int]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le hab.le] at hv
      exact yamadaClampedInvSq_eq ha hv.1
    dsimp [W]
    rw [h_ab]
    field_simp [hn_ne]
  let tent : ℝ → ℝ := fun w ↦ max 0 (min w (2 - w))
  have hcongr : ∫ u in a..b, yamadaBumpPos ρ a b n u = ∫ u in a..b, (tent ∘ W) u * W' u :=
    intervalIntegral.integral_congr fun u _ ↦ by
      have h_sum := integral_add_yamadaClampedInvSq hρ ha hab h_int u
      have hB : (2 / (n : ℝ)) * ∫ v in u..b, yamadaClampedInvSq ρ a v = 2 - W u := by
        dsimp [W]
        rw [eq_sub_of_add_eq' h_sum, mul_sub]
        field_simp [hn_ne]
      dsimp [yamadaBumpPos, tent, W, W']
      rw [hB]
      ring
  -- Step 2: Apply substitution along $W : [a, b] \to [0, 2]$ and split the tent integral at $1$.
  have htent_cont : Continuous tent :=
    continuous_const.max (continuous_id.min (continuous_const.sub continuous_id))
  rw [hcongr, intervalIntegral.integral_comp_mul_deriv hW_deriv
    (continuous_const.mul hq).continuousOn htent_cont, show W a = 0 by simp [W], hWb,
    ← intervalIntegral.integral_add_adjacent_intervals (b := (1 : ℝ))
      (htent_cont.intervalIntegrable 0 1) (htent_cont.intervalIntegrable 1 2)]
  -- Step 3: Evaluate the two half-tent integrals to $1 / 2 + 1 / 2 = 1$.
  have ht1 : ∫ w in (0 : ℝ)..1, tent w = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun w ↦ w ^ 1) fun w hw ↦ by
      rw [uIcc_of_le zero_le_one] at hw
      dsimp [tent]
      rw [min_eq_left (by linarith [hw.2]), max_eq_right hw.1, pow_one],
      integral_pow]
    norm_num
  have ht2 : ∫ w in (1 : ℝ)..2, tent w = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun w ↦ (2 : ℝ) - w ^ 1) fun w hw ↦ by
      rw [uIcc_of_le (by norm_num)] at hw
      dsimp [tent]
      rw [min_eq_right (by linarith [hw.1]), max_eq_right (by linarith [hw.2]), pow_one],
      intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume) (c := (2 : ℝ)))
        ((continuous_pow 1).intervalIntegrable 1 2), intervalIntegral.integral_const, integral_pow]
    norm_num
  rw [ht1, ht2]
  norm_num

private noncomputable def yamadaEvenDensity (ρ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  yamadaBumpPos ρ (yamadaWatanabeCutoff ρ n) (yamadaWatanabeCutoff ρ (n - 1)) n |x|

/-- Yamada–Watanabe explicit $C^2(\mathbb{R})$ even absolute-value approximation
$\psi_n(x) = \int_0^x \bigl(\int_0^y \widetilde{\varphi}_n(z)\,\mathrm{d}z\bigr)\,\mathrm{d}y$
($n \ge 1$). -/
noncomputable def yamadaWatanabeMollifier (ρ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, yamadaEvenDensity ρ n z

private lemma yamadaWatanabeMollifier_eq (ρ : ℝ → ℝ) (n : ℕ) :
    yamadaWatanabeMollifier ρ n =
      fun x ↦ ∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, yamadaEvenDensity ρ n z := rfl

private lemma continuous_yamadaEvenDensity {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    (n : ℕ) : Continuous (yamadaEvenDensity ρ n) :=
  (continuous_yamadaBumpPos hρ (yamadaWatanabeCutoff_pos hρ n) n).comp continuous_abs

private lemma continuous_integral_yamadaEvenDensity {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    (n : ℕ) : Continuous (fun y ↦ ∫ z in (0 : ℝ)..y, yamadaEvenDensity ρ n z) :=
  intervalIntegral.continuous_primitive
    (fun x y ↦ (continuous_yamadaEvenDensity hρ n).intervalIntegrable x y) 0

private lemma cutoff_lt_pred {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {n : ℕ} (hn : 1 ≤ n) : yamadaWatanabeCutoff ρ n < yamadaWatanabeCutoff ρ (n - 1) := by
  simpa [Nat.sub_add_cancel hn] using yamadaWatanabeCutoff_succ_lt hρ (n - 1)

private lemma deriv_yamadaWatanabeMollifier_eq {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    (n : ℕ) :
    deriv (yamadaWatanabeMollifier ρ n) = fun x ↦ ∫ z in (0 : ℝ)..x, yamadaEvenDensity ρ n z := by
  have hc_prim := continuous_integral_yamadaEvenDensity hρ n
  ext x
  rw [yamadaWatanabeMollifier_eq]
  exact (hc_prim.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv

private lemma deriv_deriv_yamadaWatanabeMollifier_eq {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    (n : ℕ) : deriv (deriv (yamadaWatanabeMollifier ρ n)) = yamadaEvenDensity ρ n := by
  rw [deriv_yamadaWatanabeMollifier_eq hρ n]
  ext x
  exact ((continuous_yamadaEvenDensity hρ n).integral_hasStrictDerivAt 0 x).hasDerivAt.deriv

/-- Smoothness $\psi_n \in C^2(\mathbb{R})$ of
`PaperLib.ProbabilityTheory.yamadaWatanabeMollifier`. -/
@[fun_prop]
theorem contDiff_yamadaWatanabeMollifier {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    (n : ℕ) : ContDiff ℝ 2 (yamadaWatanabeMollifier ρ n) := by
  have hc_dens := continuous_yamadaEvenDensity hρ n
  have hc_prim := continuous_integral_yamadaEvenDensity hρ n
  have hdiff1 : Differentiable ℝ (yamadaWatanabeMollifier ρ n) := by
    rw [yamadaWatanabeMollifier_eq]
    exact fun x ↦ (hc_prim.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hdiff1, by simp, ?_⟩
  rw [deriv_yamadaWatanabeMollifier_eq hρ n,
    show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hc_dens.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt, by simp, ?_⟩
  rw [show deriv (fun x ↦ ∫ z in (0 : ℝ)..x, yamadaEvenDensity ρ n z) = yamadaEvenDensity ρ n from
    funext fun x ↦ (hc_dens.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv, contDiff_zero]
  exact hc_dens

/-- Vanishing at zero $\psi_n(0) = 0$ of
`PaperLib.ProbabilityTheory.yamadaWatanabeMollifier`. -/
@[simp, grind =]
theorem yamadaWatanabeMollifier_zero (ρ : ℝ → ℝ) (n : ℕ) :
    yamadaWatanabeMollifier ρ n 0 = 0 := by simp [yamadaWatanabeMollifier]

private lemma integral_yamadaEvenDensity_neg (ρ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (∫ z in (0 : ℝ)..(-x), yamadaEvenDensity ρ n z) =
      -∫ z in (0 : ℝ)..x, yamadaEvenDensity ρ n z := by
  have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := x) (yamadaEvenDensity ρ n)
  have hcongr0 : (∫ z in (0 : ℝ)..x, yamadaEvenDensity ρ n (-z)) =
      ∫ z in (0 : ℝ)..x, yamadaEvenDensity ρ n z := by simp only [yamadaEvenDensity, abs_neg]
  rw [neg_zero, hcongr0] at hcomp
  rw [intervalIntegral.integral_symm (-x) 0, ← hcomp]

/-- Even symmetry $\psi_n(-x) = \psi_n(x)$ of
`PaperLib.ProbabilityTheory.yamadaWatanabeMollifier`. -/
@[simp, grind =]
theorem yamadaWatanabeMollifier_neg (ρ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    yamadaWatanabeMollifier ρ n (-x) = yamadaWatanabeMollifier ρ n x := by
  have hcomp2 := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    (fun y ↦ ∫ z in (0 : ℝ)..y, yamadaEvenDensity ρ n z)
  rw [neg_zero] at hcomp2
  have hcongr : ∫ y in (0 : ℝ)..x, (∫ z in (0 : ℝ)..(-y), yamadaEvenDensity ρ n z) =
      -∫ y in (0 : ℝ)..x, (∫ z in (0 : ℝ)..y, yamadaEvenDensity ρ n z) := by
    rw [intervalIntegral.integral_congr fun y _ ↦ integral_yamadaEvenDensity_neg ρ n y,
      intervalIntegral.integral_neg]
  rw [yamadaWatanabeMollifier_eq]
  dsimp only
  rw [intervalIntegral.integral_symm (-x) 0, ← hcomp2, hcongr, neg_neg]

/-- Nonnegativity $0 \le \psi_n''(x)$ of the second derivative of
`PaperLib.ProbabilityTheory.yamadaWatanabeMollifier`. -/
theorem deriv_deriv_yamadaWatanabeMollifier_nonneg {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    (n : ℕ) (x : ℝ) : 0 ≤ deriv (deriv (yamadaWatanabeMollifier ρ n)) x := by
  rw [deriv_deriv_yamadaWatanabeMollifier_eq hρ n]
  exact yamadaBumpPos_nonneg _ _ _ _ _

/-- Support localization of $\psi_n''$: $\psi_n''(x) = 0$ whenever $|x| \notin (a_n, a_{n-1})$. -/
theorem deriv_deriv_yamadaWatanabeMollifier_eq_zero_of_notMem_Ioo
    {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1) (n : ℕ) {x : ℝ}
    (hx : |x| ∉ Ioo (yamadaWatanabeCutoff ρ n) (yamadaWatanabeCutoff ρ (n - 1))) :
    deriv (deriv (yamadaWatanabeMollifier ρ n)) x = 0 := by
  rw [deriv_deriv_yamadaWatanabeMollifier_eq hρ n]
  exact yamadaBumpPos_eq_zero_of_notMem _ _ _ hx

/-- Pointwise upper bound $\psi_n''(x) \le \frac{2}{n \rho(|x|)^2}$ for $a_n < |x| < a_{n-1}$
($n \ge 1$). -/
theorem deriv_deriv_yamadaWatanabeMollifier_le {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : |x| ∈ Ioo (yamadaWatanabeCutoff ρ n) (yamadaWatanabeCutoff ρ (n - 1))) :
    deriv (deriv (yamadaWatanabeMollifier ρ n)) x ≤ 2 / ((n : ℝ) * ρ |x| ^ 2) := by
  rw [deriv_deriv_yamadaWatanabeMollifier_eq hρ n]
  exact yamadaBumpPos_le hρ (yamadaWatanabeCutoff_pos hρ n) (cutoff_lt_pred hρ hn)
    (integral_yamadaWatanabeCutoff hρ hn) hx

private lemma integral_zero_cutoff_yamadaEvenDensity {ρ : ℝ → ℝ}
    (hρ : IsYamadaWatanabeModulus ρ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∫ z in (0 : ℝ)..yamadaWatanabeCutoff ρ (n - 1), yamadaEvenDensity ρ n z = 1 := by
  have ha_pos := yamadaWatanabeCutoff_pos hρ n
  have hab := cutoff_lt_pred hρ hn
  have hc_dens := continuous_yamadaEvenDensity hρ n
  have h0a : ∫ z in (0 : ℝ)..yamadaWatanabeCutoff ρ n, yamadaEvenDensity ρ n z = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun z hz ↦ by
      rw [uIcc_of_le ha_pos.le] at hz
      exact yamadaBumpPos_eq_zero_of_notMem _ _ _ fun hmem ↦
        hmem.1.not_ge (by rw [abs_of_nonneg hz.1]; exact hz.2)).trans
      intervalIntegral.integral_zero
  have hcongr : ∫ z in yamadaWatanabeCutoff ρ n..yamadaWatanabeCutoff ρ (n - 1),
      yamadaEvenDensity ρ n z =
      ∫ z in yamadaWatanabeCutoff ρ n..yamadaWatanabeCutoff ρ (n - 1),
        yamadaBumpPos ρ (yamadaWatanabeCutoff ρ n) (yamadaWatanabeCutoff ρ (n - 1)) n z :=
    intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le hab.le] at hz
      dsimp [yamadaEvenDensity]
      rw [abs_of_nonneg (ha_pos.le.trans hz.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc_dens.intervalIntegrable 0 (yamadaWatanabeCutoff ρ n))
    (hc_dens.intervalIntegrable (yamadaWatanabeCutoff ρ n) (yamadaWatanabeCutoff ρ (n - 1))),
    h0a, hcongr, integral_yamadaBumpPos hρ hn ha_pos hab (integral_yamadaWatanabeCutoff hρ hn),
    zero_add]

private lemma integral_cutoff_yamadaEvenDensity_eq_zero {ρ : ℝ → ℝ}
    (hρ : IsYamadaWatanabeModulus ρ 1) (n : ℕ) {x : ℝ}
    (hx : yamadaWatanabeCutoff ρ (n - 1) ≤ x) :
    ∫ z in yamadaWatanabeCutoff ρ (n - 1)..x, yamadaEvenDensity ρ n z = 0 :=
  (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun z hz ↦ by
    rw [uIcc_of_le hx] at hz
    have hb_nn : 0 ≤ yamadaWatanabeCutoff ρ (n - 1) := (yamadaWatanabeCutoff_pos hρ (n - 1)).le
    exact yamadaBumpPos_eq_zero_of_notMem _ _ _ fun hmem ↦
      hmem.2.not_ge (by rw [abs_of_nonneg (hb_nn.trans hz.1)]; exact hz.1)).trans
    intervalIntegral.integral_zero

private lemma deriv_yamadaWatanabeMollifier_of_nonneg_bounds {ρ : ℝ → ℝ}
    (hρ : IsYamadaWatanabeModulus ρ 1) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ deriv (yamadaWatanabeMollifier ρ n) x ∧ deriv (yamadaWatanabeMollifier ρ n) x ≤ 1 := by
  have hc_dens := continuous_yamadaEvenDensity hρ n
  rw [deriv_yamadaWatanabeMollifier_eq hρ n]
  dsimp only
  refine ⟨intervalIntegral.integral_nonneg hx fun _ _ ↦ yamadaBumpPos_nonneg _ _ _ _ _, ?_⟩
  let b := yamadaWatanabeCutoff ρ (n - 1)
  have h_tot := integral_zero_cutoff_yamadaEvenDensity hρ hn
  rcases le_or_gt x b with hxb | hbx
  · rw [← h_tot]
    exact intervalIntegral.integral_mono_interval le_rfl hx hxb
      (Eventually.of_forall fun _ ↦ yamadaBumpPos_nonneg _ _ _ _ _) (hc_dens.intervalIntegrable 0 b)
  · have h_tail := integral_cutoff_yamadaEvenDensity_eq_zero hρ n hbx.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc_dens.intervalIntegrable 0 b) (hc_dens.intervalIntegrable b x), h_tot, h_tail, add_zero]

private lemma deriv_yamadaWatanabeMollifier_neg {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    (n : ℕ) (x : ℝ) :
    deriv (yamadaWatanabeMollifier ρ n) (-x) = -deriv (yamadaWatanabeMollifier ρ n) x := by
  rw [deriv_yamadaWatanabeMollifier_eq hρ n]
  exact integral_yamadaEvenDensity_neg ρ n x

/-- First-derivative bound $|\psi_n'(x)| \le 1$ for all $x \in \mathbb{R}$ and $n \ge 1$. -/
theorem abs_deriv_yamadaWatanabeMollifier_le_one {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : |deriv (yamadaWatanabeMollifier ρ n) x| ≤ 1 := by
  rcases le_total 0 x with hx | hx
  · rcases deriv_yamadaWatanabeMollifier_of_nonneg_bounds hρ hn hx with ⟨h0, h1⟩
    rwa [abs_of_nonneg h0]
  · rcases deriv_yamadaWatanabeMollifier_of_nonneg_bounds hρ hn (neg_nonneg.mpr hx) with ⟨h0, h1⟩
    rw [← neg_neg x, deriv_yamadaWatanabeMollifier_neg hρ n (-x), abs_neg, abs_of_nonneg h0]
    exact h1

/-- Uniform boundedness of $\psi_n''$ on $\mathbb{R}$ for each $n \ge 1$. -/
theorem exists_abs_deriv_deriv_yamadaWatanabeMollifier_le {ρ : ℝ → ℝ}
    (hρ : IsYamadaWatanabeModulus ρ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ x : ℝ, |deriv (deriv (yamadaWatanabeMollifier ρ n)) x| ≤ C := by
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (cutoff_lt_pred hρ hn).le)
    (continuous_yamadaEvenDensity hρ n).continuousOn with ⟨x₀, -, hmax⟩
  refine ⟨max (yamadaEvenDensity ρ n x₀) 0, fun x ↦ ?_⟩
  rw [abs_of_nonneg (deriv_deriv_yamadaWatanabeMollifier_nonneg hρ n x)]
  by_cases hmem : |x| ∈ Ioo (yamadaWatanabeCutoff ρ n) (yamadaWatanabeCutoff ρ (n - 1))
  · rw [deriv_deriv_yamadaWatanabeMollifier_eq hρ n,
      show yamadaEvenDensity ρ n x = yamadaEvenDensity ρ n |x| by simp [yamadaEvenDensity]]
    exact (hmax ⟨hmem.1.le, hmem.2.le⟩).trans (le_max_left _ _)
  · rw [deriv_deriv_yamadaWatanabeMollifier_eq_zero_of_notMem_Ioo hρ n hmem]
    exact le_max_right _ _

/-- Near-zero vanishing $\psi_n'(x) = 0$ whenever $|x| \le a_n$. -/
theorem deriv_yamadaWatanabeMollifier_eq_zero_of_abs_le {ρ : ℝ → ℝ}
    (hρ : IsYamadaWatanabeModulus ρ 1) (n : ℕ) {x : ℝ} (hx : |x| ≤ yamadaWatanabeCutoff ρ n) :
    deriv (yamadaWatanabeMollifier ρ n) x = 0 := by
  rw [deriv_yamadaWatanabeMollifier_eq hρ n]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun z hz ↦ ?_).trans
    intervalIntegral.integral_zero
  have hz_abs : |z| ≤ yamadaWatanabeCutoff ρ n := by
    rcases le_total 0 x with hx0 | hx0
    · rw [uIcc_of_le hx0] at hz
      rw [abs_of_nonneg hx0] at hx
      rw [abs_of_nonneg hz.1]
      exact hz.2.trans hx
    · rw [uIcc_of_ge hx0] at hz
      rw [abs_of_nonpos hx0] at hx
      rw [abs_of_nonpos hz.2]
      linarith [hz.1]
  exact yamadaBumpPos_eq_zero_of_notMem _ _ _ fun hmem ↦ hmem.1.not_ge hz_abs

/-- Outer-region exact sign derivative $\psi_n'(x) = \mathrm{sgn}(x)$ whenever $|x| \ge a_{n-1}$
($n \ge 1$). -/
theorem deriv_yamadaWatanabeMollifier_eq_sign_of_le_abs {ρ : ℝ → ℝ}
    (hρ : IsYamadaWatanabeModulus ρ 1) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : yamadaWatanabeCutoff ρ (n - 1) ≤ |x|) :
    deriv (yamadaWatanabeMollifier ρ n) x = Real.sign x := by
  have hb_pos := yamadaWatanabeCutoff_pos hρ (n - 1)
  have hc_dens := continuous_yamadaEvenDensity hρ n
  have h_pos_case : ∀ y ≥ yamadaWatanabeCutoff ρ (n - 1),
      deriv (yamadaWatanabeMollifier ρ n) y = 1 := fun y hy ↦ by
    rw [deriv_yamadaWatanabeMollifier_eq hρ n]
    dsimp only
    have hby := integral_cutoff_yamadaEvenDensity_eq_zero hρ n hy
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc_dens.intervalIntegrable 0 (yamadaWatanabeCutoff ρ (n - 1)))
      (hc_dens.intervalIntegrable (yamadaWatanabeCutoff ρ (n - 1)) y),
      integral_zero_cutoff_yamadaEvenDensity hρ hn, hby, add_zero]
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, ← neg_neg x, deriv_yamadaWatanabeMollifier_neg hρ n (-x),
      h_pos_case (-x) (by rwa [abs_of_neg hneg] at hx)]
  · exfalso
    rw [abs_zero] at hx
    linarith [hb_pos]
  · rw [Real.sign_of_pos hpos]
    exact h_pos_case x (by rwa [abs_of_pos hpos] at hx)

private lemma yamadaWatanabeMollifier_eq_abs {ρ : ℝ → ℝ} (n : ℕ) (x : ℝ) :
    yamadaWatanabeMollifier ρ n x = yamadaWatanabeMollifier ρ n |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, yamadaWatanabeMollifier_neg]

/-- Nonnegativity $0 \le \psi_n(x)$ of `PaperLib.ProbabilityTheory.yamadaWatanabeMollifier`
($n \ge 1$). -/
theorem yamadaWatanabeMollifier_nonneg {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 0 ≤ yamadaWatanabeMollifier ρ n x := by
  rw [yamadaWatanabeMollifier_eq_abs, yamadaWatanabeMollifier_eq]
  exact intervalIntegral.integral_nonneg (abs_nonneg x) fun y hy ↦ by
    have hbd := (deriv_yamadaWatanabeMollifier_of_nonneg_bounds hρ hn hy.1).1
    rwa [deriv_yamadaWatanabeMollifier_eq hρ n] at hbd

/-- Upper bound $\psi_n(x) \le |x|$ for `PaperLib.ProbabilityTheory.yamadaWatanabeMollifier`
($n \ge 1$). -/
theorem yamadaWatanabeMollifier_le_abs {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : yamadaWatanabeMollifier ρ n x ≤ |x| := by
  rw [yamadaWatanabeMollifier_eq_abs, yamadaWatanabeMollifier_eq]
  have hc_prim := continuous_integral_yamadaEvenDensity hρ n
  simpa using intervalIntegral.integral_mono_on (abs_nonneg x)
    (hc_prim.intervalIntegrable 0 |x|) (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
    fun y hy ↦ by
      have hbd := (deriv_yamadaWatanabeMollifier_of_nonneg_bounds hρ hn hy.1).2
      rwa [deriv_yamadaWatanabeMollifier_eq hρ n] at hbd

/-- Lower bound $|x| - a_{n-1} \le \psi_n(x)$ for
`PaperLib.ProbabilityTheory.yamadaWatanabeMollifier` ($n \ge 1$). -/
theorem abs_sub_le_yamadaWatanabeMollifier {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ 1)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |x| - yamadaWatanabeCutoff ρ (n - 1) ≤ yamadaWatanabeMollifier ρ n x := by
  rw [yamadaWatanabeMollifier_eq_abs]
  let b := yamadaWatanabeCutoff ρ (n - 1)
  have hb_pos := yamadaWatanabeCutoff_pos hρ (n - 1)
  have hc_prim := continuous_integral_yamadaEvenDensity hρ n
  rcases le_or_gt |x| b with hle | hgt
  · linarith [yamadaWatanabeMollifier_nonneg hρ hn |x|]
  · have hadj : yamadaWatanabeMollifier ρ n |x| =
        yamadaWatanabeMollifier ρ n b +
          ∫ y in b..|x|, ∫ z in (0 : ℝ)..y, yamadaEvenDensity ρ n z := by
      rw [yamadaWatanabeMollifier_eq]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc_prim.intervalIntegrable 0 b) (hc_prim.intervalIntegrable b |x|)).symm
    have h_tail : ∫ y in b..|x|, (∫ z in (0 : ℝ)..y, yamadaEvenDensity ρ n z) = |x| - b := by
      have hcongr : ∫ y in b..|x|, (∫ z in (0 : ℝ)..y, yamadaEvenDensity ρ n z) =
          ∫ y in b..|x|, (1 : ℝ) := intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hgt.le] at hy
        have hy_pos : 0 < y := hb_pos.trans_le hy.1
        have hsign := deriv_yamadaWatanabeMollifier_eq_sign_of_le_abs hρ hn
          (by rw [abs_of_pos hy_pos]; exact hy.1)
        rwa [deriv_yamadaWatanabeMollifier_eq hρ n, Real.sign_of_pos hy_pos] at hsign
      simpa using hcongr
    linarith [hadj, h_tail, yamadaWatanabeMollifier_nonneg hρ hn b]

/-- Global uniform quadratic-variation bound for
`PaperLib.ProbabilityTheory.yamadaWatanabeMollifier`: if $|\sigma(x) - \sigma(y)| \le \rho(|x - y|)$
and $n \ge 1$, then $0 \le \frac{1}{2}\psi_n''(x - y)(\sigma(x) - \sigma(y))^2 \le \frac{1}{n}$. -/
theorem quadratic_bound_yamadaWatanabeMollifier {ρ σ : ℝ → ℝ}
    (hρ : IsYamadaWatanabeModulus ρ 1) (hσ : ∀ x y, |σ x - σ y| ≤ ρ |x - y|)
    {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    0 ≤ (1 / 2 : ℝ) * deriv (deriv (yamadaWatanabeMollifier ρ n)) (x - y) * (σ x - σ y) ^ 2 ∧
      (1 / 2 : ℝ) * deriv (deriv (yamadaWatanabeMollifier ρ n)) (x - y) * (σ x - σ y) ^ 2 ≤
        (n : ℝ)⁻¹ := by
  have hd2_nn := deriv_deriv_yamadaWatanabeMollifier_nonneg hρ n (x - y)
  refine ⟨by positivity, ?_⟩
  by_cases hmem : |x - y| ∈ Ioo (yamadaWatanabeCutoff ρ n) (yamadaWatanabeCutoff ρ (n - 1))
  · have hd2_le := deriv_deriv_yamadaWatanabeMollifier_le hρ hn hmem
    have hρ_pos : 0 < ρ |x - y| := hρ.pos ((yamadaWatanabeCutoff_pos hρ n).trans hmem.1)
    have hσ_sq : (σ x - σ y) ^ 2 ≤ ρ |x - y| ^ 2 := by
      rw [← sq_abs (σ x - σ y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hσ x y) 2
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (1 / 2 : ℝ) * deriv (deriv (yamadaWatanabeMollifier ρ n)) (x - y) * (σ x - σ y) ^ 2
        ≤ (1 / 2 : ℝ) * (2 / ((n : ℝ) * ρ |x - y| ^ 2)) * ρ |x - y| ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd2_le (by positivity))
            hσ_sq (sq_nonneg _) (by positivity)
      _ = (n : ℝ)⁻¹ := by field_simp [hn_ne, hρ_pos.ne']
  · rw [deriv_deriv_yamadaWatanabeMollifier_eq_zero_of_notMem_Ioo hρ n hmem]
    simp only [mul_zero, zero_mul]
    positivity

end YamadaWatanabeApproximation

section YamadaWatanabeUniqueness

/-- Smooth-test-function Itô expectation identity for the difference $D_t = X_t - Y_t$ of two
processes solving the same one-dimensional Itô SDE with drift $b$ and volatility $\sigma$: for
every $\psi \in C^2(\mathbb{R})$ with $\psi(0) = 0$ and bounded $\psi', \psi''$,
$E[\psi(X_t - Y_t)] = E[\int_0^t (\psi'(D_s)(b(X_s) - b(Y_s)) +
\frac{1}{2}\psi''(D_s)(\sigma(X_s) - \sigma(Y_s))^2)\,\mathrm{d}s]$. -/
@[expose] def SatisfiesSmoothItoExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b σ : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ ⦃ψ : ℝ → ℝ⦄, ContDiff ℝ 2 ψ → ψ 0 = 0 →
    (∃ C, ∀ x, |deriv ψ x| ≤ C) → (∃ C, ∀ x, |deriv (deriv ψ) x| ≤ C) →
    ∀ t : ℝ≥0, ∫ ω, ψ (X t ω - Y t ω) ∂P =
      ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ),
        (deriv ψ (X s.toNNReal ω - Y s.toNNReal ω) *
            (b (X s.toNNReal ω) - b (Y s.toNNReal ω)) +
          (1 / 2 : ℝ) * deriv (deriv ψ) (X s.toNNReal ω - Y s.toNNReal ω) *
            (σ (X s.toNNReal ω) - σ (Y s.toNNReal ω)) ^ 2)) ∂P

/-- Definitional characterization of
`PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation`. -/
lemma satisfiesSmoothItoExpectation_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b σ : ℝ → ℝ} {X Y : ℝ≥0 → Ω → ℝ} :
    SatisfiesSmoothItoExpectation P b σ X Y ↔
      ∀ ⦃ψ : ℝ → ℝ⦄, ContDiff ℝ 2 ψ → ψ 0 = 0 →
        (∃ C, ∀ x, |deriv ψ x| ≤ C) → (∃ C, ∀ x, |deriv (deriv ψ) x| ≤ C) →
        ∀ t : ℝ≥0, ∫ ω, ψ (X t ω - Y t ω) ∂P =
          ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ),
            (deriv ψ (X s.toNNReal ω - Y s.toNNReal ω) *
                (b (X s.toNNReal ω) - b (Y s.toNNReal ω)) +
              (1 / 2 : ℝ) * deriv (deriv ψ) (X s.toNNReal ω - Y s.toNNReal ω) *
                (σ (X s.toNNReal ω) - σ (Y s.toNNReal ω)) ^ 2)) ∂P := Iff.rfl

/-- Symmetry of `PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation` in the pair
$(X, Y)$. -/
theorem SatisfiesSmoothItoExpectation.symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b σ : ℝ → ℝ} {X Y : ℝ≥0 → Ω → ℝ}
    (h : SatisfiesSmoothItoExpectation P b σ X Y) :
    SatisfiesSmoothItoExpectation P b σ Y X := by
  intro ψ hψ hψ0 hd1 hd2 t
  let φ : ℝ → ℝ := fun x ↦ ψ (-x)
  have hφ : ContDiff ℝ 2 φ := hψ.comp contDiff_neg
  have hφ0 : φ 0 = 0 := by simpa [φ] using hψ0
  have hψ_diff1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hψ_diff2 : Differentiable ℝ (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hψ).2.2.differentiable (by decide)
  have hφ_d1 : ∀ x : ℝ, deriv φ x = -deriv ψ (-x) := fun x ↦ by
    have hcomp : HasDerivAt (fun y ↦ ψ (-y)) (deriv ψ (-x) * (-1)) x :=
      (hψ_diff1.differentiableAt (x := -x)).hasDerivAt.comp x (hasDerivAt_neg x)
    simpa [φ] using hcomp.deriv
  have hφ_d2 : ∀ x : ℝ, deriv (deriv φ) x = deriv (deriv ψ) (-x) := fun x ↦ by
    have heq : deriv φ = fun y ↦ -deriv ψ (-y) := funext hφ_d1
    have hcomp : HasDerivAt (fun y ↦ -deriv ψ (-y)) (-(deriv (deriv ψ) (-x) * (-1))) x :=
      ((hψ_diff2.differentiableAt (x := -x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
    rw [heq]
    simpa using hcomp.deriv
  rcases hd1 with ⟨C₁, hC₁⟩
  rcases hd2 with ⟨C₂, hC₂⟩
  have hφ_bd1 : ∃ C, ∀ x, |deriv φ x| ≤ C :=
    ⟨C₁, fun x ↦ by rw [hφ_d1, abs_neg]; exact hC₁ (-x)⟩
  have hφ_bd2 : ∃ C, ∀ x, |deriv (deriv φ) x| ≤ C :=
    ⟨C₂, fun x ↦ by rw [hφ_d2]; exact hC₂ (-x)⟩
  have heq := h hφ hφ0 hφ_bd1 hφ_bd2 t
  simpa only [φ, neg_sub, hφ_d1, hφ_d2, neg_mul, sub_sq_comm, show ∀ u v w : ℝ,
    -(u * (v - w)) = u * (w - v) from fun u v w ↦ by ring] using heq

private lemma tendsto_ceil_div_nat (t : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (⌈(t : ℝ) * (m + 1)⌉₊ : ℝ≥0) / (m + 1)) atTop (𝓝 t) :=
  NNReal.tendsto_coe.mp (by
    simpa only [Function.comp_def, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one] using
      (tendsto_nat_ceil_mul_div_atTop t.coe_nonneg).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))

private lemma aestronglyMeasurable_prod_of_ae_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℝ≥0 → Ω → ℝ}
    (hD_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ D t ω))
    (hD_meas : ∀ t : ℝ≥0, AEStronglyMeasurable (D t) P) (T : ℝ) :
    AEStronglyMeasurable (fun p : ℝ × Ω ↦ D p.1.toNNReal p.2)
      ((volume.restrict (Ioc 0 T)).prod P) := by
  have hex : ∀ t : ℝ≥0, ∃ f : Ω → ℝ, StronglyMeasurable f ∧ D t =ᵐ[P] f :=
    fun t ↦ ⟨(hD_meas t).mk (D t), (hD_meas t).stronglyMeasurable_mk, (hD_meas t).ae_eq_mk⟩
  choose dm hdm_sm hdm_ae using hex
  let gridPt : ℕ → ℕ → ℝ≥0 := fun n k ↦ (k : ℝ≥0) / (n + 1)
  let approx : ℕ → ℝ × Ω → ℝ := fun n p ↦ dm (gridPt n ⌈(p.1.toNNReal : ℝ) * (n + 1)⌉₊) p.2
  have h_sm : ∀ n : ℕ, StronglyMeasurable (approx n) := fun n ↦
    (stronglyMeasurable_uncurry_of_countable (ι := ℕ) fun k ↦ hdm_sm (gridPt n k)).comp_measurable
      ((((NNReal.continuous_coe.measurable.comp
        (continuous_real_toNNReal.measurable.comp measurable_fst)).mul_const
          (n + 1 : ℝ)).nat_ceil).prodMk measurable_snd)
  have h_ae_grid : ∀ᵐ ω ∂P, ∀ n k : ℕ, dm (gridPt n k) ω = D (gridPt n k) ω := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro k
    exact (hdm_ae (gridPt n k)).symm
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (h_sm n).aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hD_cont.and h_ae_grid)]
    with p ⟨hcont, hgrid⟩
  rw [show (fun n ↦ approx n p) =
      fun n ↦ D (gridPt n ⌈(p.1.toNNReal : ℝ) * (n + 1)⌉₊) p.2 from funext fun n ↦ hgrid n _]
  exact hcont.continuousAt.tendsto.comp (tendsto_ceil_div_nat p.1.toNNReal)

private lemma kappa_linear_growth {κ : ℝ → ℝ} (hκ : IsOsgoodModulus κ 1)
    (hκ_conc : ConcaveOn ℝ (Ici 0) κ) {u : ℝ} (hu : 0 ≤ u) : κ u ≤ κ 1 + κ 1 * u := by
  have hκ1_nn : 0 ≤ κ 1 := hκ.nonneg_of_nonneg zero_le_one
  rcases le_or_gt u 1 with hu1 | hu1
  · have hle := hκ.monotoneOn hu (by simp : (1 : ℝ) ∈ Ici 0) hu1
    nlinarith
  · have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hconc := hκ_conc.2 (by simp : (0 : ℝ) ∈ Ici 0) hu
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hu1.le)) (inv_nonneg.mpr hu_pos.le)
      (sub_add_cancel 1 u⁻¹)
    rw [show (1 - u⁻¹) • (0 : ℝ) + u⁻¹ • u = 1 by
      simp [smul_eq_mul, inv_mul_cancel₀ hu_pos.ne']] at hconc
    simp only [smul_eq_mul, hκ.apply_zero, mul_zero, zero_add] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hu_pos.le
    have hlhs : u * (u⁻¹ * κ u) = κ u := by rw [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
    nlinarith

private lemma jensen_kappa_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : ℝ → ℝ} (hκ : IsOsgoodModulus κ 1)
    (hκ_conc : ConcaveOn ℝ (Ici 0) κ) {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun ω ↦ κ |f ω|) P ∧ (∫ ω, κ |f ω| ∂P) ≤ κ (∫ ω, |f ω| ∂P) := by
  have h_aesm := (hκ.continuousOn.comp_continuous continuous_abs
    abs_nonneg).comp_aestronglyMeasurable hf.aestronglyMeasurable
  have h_int : Integrable (fun ω ↦ κ |f ω|) P :=
    ((integrable_const (κ 1)).add (hf.abs.const_mul (κ 1))).mono' h_aesm
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hκ.nonneg_of_nonneg (abs_nonneg _))]
        exact kappa_linear_growth hκ hκ_conc (abs_nonneg _))
  exact ⟨h_int, hκ_conc.le_map_integral hκ.continuousOn isClosed_Ici
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hf.abs h_int⟩

private lemma integrable_prod_kappa_abs_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : ℝ → ℝ} (hκ : IsOsgoodModulus κ 1)
    (hκ_conc : ConcaveOn ℝ (Ici 0) κ) {D : ℝ≥0 → Ω → ℝ}
    (hD_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ D s ω))
    (hD_int : ∀ s : ℝ≥0, Integrable (fun ω ↦ D s ω) P)
    (hD_norm_cont : Continuous (fun s : ℝ≥0 ↦ ∫ ω, |D s ω| ∂P))
    (t : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun p : ℝ × Ω ↦ κ |D p.1.toNNReal p.2| + c)
      ((volume.restrict (Ioc 0 (t : ℝ))).prod P) := by
  let μ := volume.restrict (Ioc 0 (t : ℝ))
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let G : ℝ × Ω → ℝ := fun p ↦ κ |D p.1.toNNReal p.2| + c
  have hκ_abs_cont : Continuous (fun u : ℝ ↦ κ |u|) :=
    hκ.continuousOn.comp_continuous continuous_abs abs_nonneg
  have hG_meas : AEStronglyMeasurable G (μ.prod P) :=
    (hκ_abs_cont.comp_aestronglyMeasurable
      (aestronglyMeasurable_prod_of_ae_continuous hD_cont
        (fun s ↦ (hD_int s).aestronglyMeasurable) (t : ℝ))).add aestronglyMeasurable_const
  have hG_nn : ∀ p, 0 ≤ G p := fun _ ↦ add_nonneg (hκ.nonneg_of_nonneg (abs_nonneg _)) hc
  rw [integrable_prod_iff hG_meas]
  refine ⟨Eventually.of_forall fun s ↦ (jensen_kappa_abs hκ hκ_conc (hD_int s.toNNReal)).1.add
    (integrable_const c), ?_⟩
  have h_dom_cont : Continuous (fun s : ℝ ↦ κ 1 + κ 1 * (∫ ω, |D s.toNNReal ω| ∂P) + c) :=
    (continuous_const.add (continuous_const.mul
      (hD_norm_cont.comp continuous_real_toNNReal))).add continuous_const
  refine h_dom_cont.integrableOn_Ioc.mono' hG_meas.norm.integral_prod_right'
    (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hi_abs_s : Integrable (fun ω ↦ |D s.toNNReal ω|) P := (hD_int s.toNNReal).abs
  have h_int_s1 : Integrable (fun ω ↦ κ 1 + κ 1 * |D s.toNNReal ω|) P :=
    (integrable_const (κ 1)).add (hi_abs_s.const_mul (κ 1))
  have h_mono : ∫ ω, ‖G (s, ω)‖ ∂P ≤ ∫ ω, (κ 1 + κ 1 * |D s.toNNReal ω| + c) ∂P :=
    integral_mono ((jensen_kappa_abs hκ hκ_conc (hD_int s.toNNReal)).1.add
      (integrable_const c)).norm (h_int_s1.add (integrable_const c)) fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn (s, ω))]
        linarith [kappa_linear_growth hκ hκ_conc (abs_nonneg (D s.toNNReal ω))]
  have h_eval : ∫ ω, (κ 1 + κ 1 * |D s.toNNReal ω| + c) ∂P =
      κ 1 + κ 1 * (∫ ω, |D s.toNNReal ω| ∂P) + c := by
    rw [integral_add h_int_s1 (integrable_const c),
      integral_add (integrable_const (κ 1)) (hi_abs_s.const_mul (κ 1)), integral_const_mul]
    simp
  exact h_mono.trans_eq h_eval

section ExpectationBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b σ κ ρ : ℝ → ℝ} {X Y : ℝ≥0 → Ω → ℝ}

/-- Quantitative Yamada–Watanabe $L^1$ expectation estimate: under Osgood concave drift modulus
$\kappa$, Yamada–Watanabe volatility modulus $\rho$, and
`PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation P b σ X Y`, every $t \ge 0$ and $n \ge 1$
satisfy $E[|X_t - Y_t|] \le a_{n-1} + \frac{t}{n} +
  \int_0^t \kappa(E[|X_s - Y_s|])\,\mathrm{d}s$. -/
theorem integral_abs_sub_le_yamadaWatanabe
    (hρ : IsYamadaWatanabeModulus ρ 1) (hκ : IsOsgoodModulus κ 1)
    (hκ_conc : ConcaveOn ℝ (Ici 0) κ)
    (hb : ∀ x y, |b x - b y| ≤ κ |x - y|) (hσ : ∀ x y, |σ x - σ y| ≤ ρ |x - y|)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ X t ω - Y t ω) P)
    (hXY_norm_cont : Continuous (fun t : ℝ≥0 ↦ ∫ ω, |X t ω - Y t ω| ∂P))
    (h_ito : SatisfiesSmoothItoExpectation P b σ X Y) (t : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, |X t ω - Y t ω| ∂P ≤ yamadaWatanabeCutoff ρ (n - 1) + (t : ℝ) / (n : ℝ) +
      ∫ s in (0 : ℝ)..(t : ℝ), κ (∫ ω, |X s.toNNReal ω - Y s.toNNReal ω| ∂P) := by
  let ψ := yamadaWatanabeMollifier ρ n
  have hψ_c2 := contDiff_yamadaWatanabeMollifier hρ n
  have hψ_ito := h_ito hψ_c2 (yamadaWatanabeMollifier_zero ρ n)
    ⟨1, abs_deriv_yamadaWatanabeMollifier_le_one hρ hn⟩
    (exists_abs_deriv_deriv_yamadaWatanabeMollifier_le hρ hn) t
  let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ X s ω - Y s ω
  have hD_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ D s ω) := by
    filter_upwards [hX_cont, hY_cont] with ω hX hY using hX.sub hY
  -- Step 1: Lower-bound $E[\psi_n(D_t)]$ by $E[|D_t|] - a_{n-1}$.
  have hψD_int : Integrable (fun ω ↦ ψ (D t ω)) P :=
    (hXY_int t).abs.mono'
      (hψ_c2.continuous.comp_aestronglyMeasurable (hXY_int t).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (yamadaWatanabeMollifier_nonneg hρ hn (D t ω))]
        exact yamadaWatanabeMollifier_le_abs hρ hn (D t ω))
  have h_lower : (∫ ω, |D t ω| ∂P) - yamadaWatanabeCutoff ρ (n - 1) ≤ ∫ ω, ψ (D t ω) ∂P := by
    have hi_abs : Integrable (fun ω ↦ |D t ω|) P := (hXY_int t).abs
    have hi_cst : Integrable (fun _ : Ω ↦ yamadaWatanabeCutoff ρ (n - 1)) P := integrable_const _
    have hmono : ∫ ω, (|D t ω| - yamadaWatanabeCutoff ρ (n - 1)) ∂P ≤ ∫ ω, ψ (D t ω) ∂P :=
      integral_mono (hi_abs.sub hi_cst) hψD_int
        fun ω ↦ abs_sub_le_yamadaWatanabeMollifier hρ hn (D t ω)
    rw [integral_sub hi_abs hi_cst] at hmono
    simpa using hmono
  -- Step 2: Establish product integrability of $G(s, \omega) = \kappa(|D_s(\omega)|) + n^{-1}$.
  let c : ℝ := (n : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  let μ := volume.restrict (Ioc 0 (t : ℝ))
  let G : ℝ × Ω → ℝ := fun p ↦ κ |D p.1.toNNReal p.2| + c
  have hκ_abs_cont : Continuous (fun u : ℝ ↦ κ |u|) :=
    hκ.continuousOn.comp_continuous continuous_abs abs_nonneg
  have hG_nn : ∀ p, 0 ≤ G p := fun _ ↦ add_nonneg (hκ.nonneg_of_nonneg (abs_nonneg _)) hc
  have hG_int_prod : Integrable G (μ.prod P) :=
    integrable_prod_kappa_abs_add hκ hκ_conc hD_cont hXY_int hXY_norm_cont t hc
  -- Step 3: Bound the Itô time-integral integrand pointwise by $G(s, \omega)$ and average over $P$.
  have h_ae_le : (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        (deriv ψ (X s.toNNReal ω - Y s.toNNReal ω) *
            (b (X s.toNNReal ω) - b (Y s.toNNReal ω)) +
          (1 / 2 : ℝ) * deriv (deriv ψ) (X s.toNNReal ω - Y s.toNNReal ω) *
            (σ (X s.toNNReal ω) - σ (Y s.toNNReal ω)) ^ 2)) ≤ᵐ[P]
      fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), G (s, ω) := by
    filter_upwards [hD_cont] with ω hω
    have h_pt : ∀ s : ℝ, deriv ψ (D s.toNNReal ω) * (b (X s.toNNReal ω) - b (Y s.toNNReal ω)) +
        (1 / 2 : ℝ) * deriv (deriv ψ) (D s.toNNReal ω) *
          (σ (X s.toNNReal ω) - σ (Y s.toNNReal ω)) ^ 2 ≤ G (s, ω) := fun s ↦ by
      have h1 : deriv ψ (D s.toNNReal ω) * (b (X s.toNNReal ω) - b (Y s.toNNReal ω)) ≤
          κ |D s.toNNReal ω| :=
        (le_abs_self _).trans ((abs_mul _ _).le.trans
          ((mul_le_mul (abs_deriv_yamadaWatanabeMollifier_le_one hρ hn _) (hb _ _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
      linarith [(quadratic_bound_yamadaWatanabeMollifier hρ hσ hn
        (X s.toNNReal ω) (Y s.toNNReal ω)).2]
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    by_cases h_int_lhs : IntegrableOn (fun s : ℝ ↦
        deriv ψ (D s.toNNReal ω) * (b (X s.toNNReal ω) - b (Y s.toNNReal ω)) +
          (1 / 2 : ℝ) * deriv (deriv ψ) (D s.toNNReal ω) *
            (σ (X s.toNNReal ω) - σ (Y s.toNNReal ω)) ^ 2) (Ioc 0 (t : ℝ)) volume
    · exact integral_mono h_int_lhs (((hκ_abs_cont.comp (hω.comp continuous_real_toNNReal)).add
        continuous_const).intervalIntegrable 0 (t : ℝ)).1 h_pt
    · rw [integral_undef h_int_lhs]
      exact integral_nonneg fun s ↦ hG_nn (s, ω)
  have hG_rhs_int_P : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), G (s, ω)) P := by
    rw [show (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), G (s, ω)) = fun ω ↦ ∫ s, G (s, ω) ∂μ from
      funext fun _ ↦ intervalIntegral.integral_of_le t.coe_nonneg]
    exact hG_int_prod.integral_prod_right
  have h_step1 : ∫ ω, ψ (D t ω) ∂P ≤ ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), G (s, ω)) ∂P := by
    rw [hψ_ito]
    by_cases h_lhs_P : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        (deriv ψ (X s.toNNReal ω - Y s.toNNReal ω) *
            (b (X s.toNNReal ω) - b (Y s.toNNReal ω)) +
          (1 / 2 : ℝ) * deriv (deriv ψ) (X s.toNNReal ω - Y s.toNNReal ω) *
            (σ (X s.toNNReal ω) - σ (Y s.toNNReal ω)) ^ 2)) P
    · exact integral_mono_ae h_lhs_P hG_rhs_int_P h_ae_le
    · rw [integral_undef h_lhs_P]
      exact integral_nonneg fun ω ↦
        intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ hG_nn (s, ω)
  -- Step 4: Apply Tonelli–Fubini to swap the $\omega$- and $s$-integrals of $G$.
  have h_fubini : ∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), G (s, ω)) ∂P =
      ∫ s in (0 : ℝ)..(t : ℝ), (∫ ω, G (s, ω) ∂P) := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    calc ∫ ω, (∫ s, G (s, ω) ∂μ) ∂P
        = ∫ p, G p.swap ∂(P.prod μ) :=
          (integral_prod (fun p : Ω × ℝ ↦ G p.swap) hG_int_prod.swap).symm
      _ = ∫ p, G p ∂(μ.prod P) := integral_prod_swap G
      _ = ∫ s, (∫ ω, G (s, ω) ∂P) ∂μ := integral_prod G hG_int_prod
  -- Step 5: Apply Jensen's inequality fiberwise to concave $\kappa$ and split out $t / n$.
  have h1_cont : Continuous (fun s : ℝ ↦ κ (∫ ω, |D s.toNNReal ω| ∂P)) :=
    hκ.continuousOn.comp_continuous (hXY_norm_cont.comp continuous_real_toNNReal)
      fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have h_jensen_s : ∫ s in (0 : ℝ)..(t : ℝ), (∫ ω, G (s, ω) ∂P) ≤
      ∫ s in (0 : ℝ)..(t : ℝ), (κ (∫ ω, |D s.toNNReal ω| ∂P) + c) := by
    have h_lhs_int : IntervalIntegrable (fun s : ℝ ↦ ∫ ω, G (s, ω) ∂P) volume 0 (t : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
        hG_int_prod.integral_prod_left
    refine intervalIntegral.integral_mono_on t.coe_nonneg h_lhs_int
      ((h1_cont.add continuous_const).intervalIntegrable 0 (t : ℝ)) fun s _ ↦ ?_
    rcases jensen_kappa_abs hκ hκ_conc (hXY_int s.toNNReal) with ⟨hk_int, hk_le⟩
    rw [integral_add hk_int (integrable_const c)]
    simp only [integral_const, probReal_univ, one_smul]
    exact add_le_add_left hk_le c
  have h_split : ∫ s in (0 : ℝ)..(t : ℝ), (κ (∫ ω, |D s.toNNReal ω| ∂P) + c) =
      (∫ s in (0 : ℝ)..(t : ℝ), κ (∫ ω, |D s.toNNReal ω| ∂P)) + (t : ℝ) / (n : ℝ) := by
    rw [intervalIntegral.integral_add (h1_cont.intervalIntegrable 0 (t : ℝ))
      (intervalIntegrable_const (μ := volume) (c := c)), intervalIntegral.integral_const]
    simp [c, smul_eq_mul, div_eq_mul_inv]
  linarith

/-- Under a Yamada–Watanabe volatility modulus $\rho$ on $(0, 1]$, a concave Osgood drift modulus
$\kappa$ on $(0, 1]$, almost surely continuous sample paths, $L^1(P)$ difference $X_t - Y_t$ with
continuous $t \mapsto E[|X_t - Y_t|]$, and
`PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation P b σ X Y`, every $t \ge 0$ satisfies
$E[|X_t - Y_t|] \le \int_0^t \kappa(E[|X_s - Y_s|])\,\mathrm{d}s$. -/
theorem integral_abs_sub_le_integral_isOsgoodModulus_of_yamadaWatanabe
    (hρ : IsYamadaWatanabeModulus ρ 1) (hκ : IsOsgoodModulus κ 1)
    (hκ_conc : ConcaveOn ℝ (Ici 0) κ)
    (hb : ∀ x y, |b x - b y| ≤ κ |x - y|) (hσ : ∀ x y, |σ x - σ y| ≤ ρ |x - y|)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ X t ω - Y t ω) P)
    (hXY_norm_cont : Continuous (fun t : ℝ≥0 ↦ ∫ ω, |X t ω - Y t ω| ∂P))
    (h_ito : SatisfiesSmoothItoExpectation P b σ X Y) (t : ℝ≥0) :
    ∫ ω, |X t ω - Y t ω| ∂P ≤
      ∫ s in (0 : ℝ)..(t : ℝ), κ (∫ ω, |X s.toNNReal ω - Y s.toNNReal ω| ∂P) := by
  let I : ℝ := ∫ s in (0 : ℝ)..(t : ℝ), κ (∫ ω, |X s.toNNReal ω - Y s.toNNReal ω| ∂P)
  have h_seq : ∀ k : ℕ, ∫ ω, |X t ω - Y t ω| ∂P ≤
      yamadaWatanabeCutoff ρ k + (t : ℝ) / ((k : ℝ) + 1) + I := fun k ↦ by
    simpa [I] using integral_abs_sub_le_yamadaWatanabe hρ hκ hκ_conc hb hσ
      hX_cont hY_cont hXY_int hXY_norm_cont h_ito t (Nat.le_add_left 1 k)
  have h_div0 : Tendsto (fun k : ℕ ↦ (t : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact ge_of_tendsto (by simpa using
    ((tendsto_yamadaWatanabeCutoff hρ).add h_div0).add tendsto_const_nhds)
    (Eventually.of_forall h_seq)

/-- Yamada–Watanabe $L^1$ uniqueness: under a Yamada–Watanabe volatility modulus $\rho$ on $(0, 1]$,
a concave Osgood drift modulus $\kappa$ on $(0, 1]$, almost surely continuous sample paths,
$L^1(P)$ difference $X_t - Y_t$ with continuous $t \mapsto E[|X_t - Y_t|]$, and
`PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation P b σ X Y`, one has $E[|X_t - Y_t|] = 0$
for every $t \ge 0$. -/
theorem integral_abs_sub_eq_zero_of_yamadaWatanabe
    (hρ : IsYamadaWatanabeModulus ρ 1) (hκ : IsOsgoodModulus κ 1)
    (hκ_conc : ConcaveOn ℝ (Ici 0) κ)
    (hb : ∀ x y, |b x - b y| ≤ κ |x - y|) (hσ : ∀ x y, |σ x - σ y| ≤ ρ |x - y|)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ X t ω - Y t ω) P)
    (hXY_norm_cont : Continuous (fun t : ℝ≥0 ↦ ∫ ω, |X t ω - Y t ω| ∂P))
    (h_ito : SatisfiesSmoothItoExpectation P b σ X Y) (t : ℝ≥0) :
    ∫ ω, |X t ω - Y t ω| ∂P = 0 := by
  let v : ℝ → ℝ := fun r ↦ ∫ ω, |X r.toNNReal ω - Y r.toNNReal ω| ∂P
  have hv_le : ∀ r ∈ Icc (0 : ℝ) (t : ℝ), v r ≤ ∫ s in (0 : ℝ)..r, κ (v s) := fun r hr ↦ by
    have h := integral_abs_sub_le_integral_isOsgoodModulus_of_yamadaWatanabe hρ hκ hκ_conc hb hσ
      hX_cont hY_cont hXY_int hXY_norm_cont h_ito r.toNNReal
    rwa [Real.coe_toNNReal r hr.1] at h
  simpa [v] using eq_zero_of_le_integral_isOsgoodModulus hκ t.coe_nonneg
    (hXY_norm_cont.comp continuous_real_toNNReal).continuousOn
    (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hv_le (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩

/-- Yamada–Watanabe simultaneous pathwise uniqueness (`ProbabilityTheory.Indistinguishable`):
under a Yamada–Watanabe volatility modulus $\rho$ on $(0, 1]$, a concave Osgood drift modulus
$\kappa$ on $(0, 1]$, almost surely continuous sample paths, $L^1(P)$ difference $X_t - Y_t$ with
continuous $t \mapsto E[|X_t - Y_t|]$, and
`PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation P b σ X Y`, the processes $X$ and $Y$ are
$P$-indistinguishable ($X_t(\omega) = Y_t(\omega)$ for all $t \ge 0$ $P$-a.e.). -/
theorem indistinguishable_of_yamadaWatanabe
    (hρ : IsYamadaWatanabeModulus ρ 1) (hκ : IsOsgoodModulus κ 1)
    (hκ_conc : ConcaveOn ℝ (Ici 0) κ)
    (hb : ∀ x y, |b x - b y| ≤ κ |x - y|) (hσ : ∀ x y, |σ x - σ y| ≤ ρ |x - y|)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ X t ω - Y t ω) P)
    (hXY_norm_cont : Continuous (fun t : ℝ≥0 ↦ ∫ ω, |X t ω - Y t ω| ∂P))
    (h_ito : SatisfiesSmoothItoExpectation P b σ X Y) :
    Indistinguishable P X Y := by
  have h_pt_ae : ∀ t : ℝ≥0, X t =ᵐ[P] Y t := fun t ↦ by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hXY_int t).abs).mp
      (integral_abs_sub_eq_zero_of_yamadaWatanabe hρ hκ hκ_conc hb hσ
        hX_cont hY_cont hXY_int hXY_norm_cont h_ito t)]
      with _ hω using sub_eq_zero.mp (abs_eq_zero.mp hω)
  exact TauCeti.indist_of_forall_ae_eq hX_cont hY_cont h_pt_ae

/-- Probability-one form of Yamada–Watanabe simultaneous pathwise uniqueness: under a
Yamada–Watanabe volatility modulus $\rho$ on $(0, 1]$, a concave Osgood drift modulus $\kappa$ on
$(0, 1]$, almost surely continuous sample paths, $L^1(P)$ difference $X_t - Y_t$ with continuous
$t \mapsto E[|X_t - Y_t|]$, and
`PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation P b σ X Y`, one has
$P(\forall t \ge 0,\; X_t = Y_t) = 1$. -/
theorem measure_forall_eq_one_of_yamadaWatanabe
    (hρ : IsYamadaWatanabeModulus ρ 1) (hκ : IsOsgoodModulus κ 1)
    (hκ_conc : ConcaveOn ℝ (Ici 0) κ)
    (hb : ∀ x y, |b x - b y| ≤ κ |x - y|) (hσ : ∀ x y, |σ x - σ y| ≤ ρ |x - y|)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hXY_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ X t ω - Y t ω) P)
    (hXY_norm_cont : Continuous (fun t : ℝ≥0 ↦ ∫ ω, |X t ω - Y t ω| ∂P))
    (h_ito : SatisfiesSmoothItoExpectation P b σ X Y) :
    P {ω | ∀ t : ℝ≥0, X t ω = Y t ω} = 1 := by
  have h0 : P {ω | ∀ t : ℝ≥0, X t ω = Y t ω}ᶜ = 0 :=
    ae_iff.mp (indistinguishable_of_yamadaWatanabe hρ hκ hκ_conc hb hσ
      hX_cont hY_cont hXY_int hXY_norm_cont h_ito)
  have h1 := measure_univ_le_add_compl (μ := P) {ω | ∀ t : ℝ≥0, X t ω = Y t ω}
  rw [measure_univ, h0, add_zero] at h1
  exact le_antisymm prob_le_one h1

end ExpectationBound

end YamadaWatanabeUniqueness

section Witnesses

/-- Positive witness for `PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation`: any process
$X$ satisfies the smooth Itô expectation identity against itself on any measure space. -/
theorem satisfiesSmoothItoExpectation_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (b σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) :
    SatisfiesSmoothItoExpectation P b σ X X :=
  fun _ _ hψ0 _ _ _ ↦ by simp [hψ0]

/-- Negative witness for `PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation`: on any
probability space, constant processes $X \equiv 1$ and $Y \equiv 0$ do NOT satisfy
`PaperLib.ProbabilityTheory.SatisfiesSmoothItoExpectation P 0 0 X Y`. -/
theorem not_satisfiesSmoothItoExpectation_const_one_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ SatisfiesSmoothItoExpectation P 0 0 (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
  intro h
  have hsin_d1 : ∃ C, ∀ x, |deriv Real.sin x| ≤ C :=
    ⟨1, fun x ↦ by rw [Real.deriv_sin]; exact Real.abs_cos_le_one x⟩
  have hsin_d2 : ∃ C, ∀ x, |deriv (deriv Real.sin) x| ≤ C :=
    ⟨1, fun x ↦ by rw [Real.deriv_sin, Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one x⟩
  have heq := h Real.contDiff_sin Real.sin_zero hsin_d1 hsin_d2 0
  simp only [sub_zero, Pi.zero_apply, mul_zero, sq, add_zero, intervalIntegral.integral_zero,
    integral_const, probReal_univ, one_smul] at heq
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne' heq

end Witnesses

end PaperLib.ProbabilityTheory

end
