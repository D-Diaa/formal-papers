/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Martingale.Azuma
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Wormald's Differential Equation Method and Negative-Drift Termination Bounds

This module provides non-asymptotic probabilistic trajectory concentration via Wormald's
Differential Equation Method (in Warnke's supermartingale formulation) together with a subcritical
negative-drift supermartingale termination bound:

1. **Deterministic discrete Grönwall envelope** (`demEnvelope`): exact recurrence, increment
   identity, monotonicity, and closed-form exponential upper bound
   `demEnvelope L c δ₀ n t ≤ (δ₀ + c * (t / n)) * Real.exp (L * (t / n))`.
2. **Symmetric truncation clamp** (`clampSym`): evaluation, boundedness, preservation on `[-β, β]`,
   and indicator tail error bound `|clampSym β x - x| ≤ M * {y | β < |y|}.indicator 1 x`.
3. **Euler step regularity helper** (`euler_step_bound_of_hasDerivAt`): derives both the
   one-step Euler approximation error and the scaled increment bound along a differentiable ODE
   solution from Lipschitz regularity of the drift along the trajectory.
4. **Wormald–Warnke Differential Equation Method** (`wormald_trajectory_tail_bound` and
   `wormald_trajectory_tail_bound_of_bounded`): non-asymptotic exponential trajectory concentration
   for multi-coordinate adapted discrete-time processes around a deterministic ODE trajectory,
   handling rare large jumps via truncation and Azuma–Hoeffding concentration for stopped
   supermartingales.
5. **Subcritical negative-drift hitting-time bound**
   (`supermartingale_negative_drift_exit_prob_le`): exponential upper bound on the probability
   that a nonnegative adapted process with negative conditional drift before hitting `0` remains
   strictly positive for `m` steps.

## Main declarations

* `PaperLib.ProbabilityTheory.demEnvelope`, `PaperLib.ProbabilityTheory.demEnvelope_def`,
  `PaperLib.ProbabilityTheory.demEnvelope_zero`, `PaperLib.ProbabilityTheory.demEnvelope_succ`,
  `PaperLib.ProbabilityTheory.demEnvelope_nonneg`, `PaperLib.ProbabilityTheory.demEnvelope_mono`,
  `PaperLib.ProbabilityTheory.demEnvelope_increment_eq`,
  `PaperLib.ProbabilityTheory.demEnvelope_le_exp`
* `PaperLib.ProbabilityTheory.clampSym`, `PaperLib.ProbabilityTheory.clampSym_def`,
  `PaperLib.ProbabilityTheory.clampSym_apply`, `PaperLib.ProbabilityTheory.abs_clampSym_le`,
  `PaperLib.ProbabilityTheory.clampSym_eq_self`,
  `PaperLib.ProbabilityTheory.abs_clampSym_sub_le_indicator`,
  `PaperLib.ProbabilityTheory.continuous_clampSym`
* `PaperLib.ProbabilityTheory.euler_step_bound_of_hasDerivAt`
* `PaperLib.ProbabilityTheory.wormald_trajectory_tail_bound`,
  `PaperLib.ProbabilityTheory.wormald_trajectory_tail_bound_of_bounded`
* `PaperLib.ProbabilityTheory.supermartingale_negative_drift_exit_prob_le`

## References

* N. C. Wormald, *Differential equations for random processes and random graphs*, Annals of Applied
  Probability **5** (1995), no. 4, 1217–1235, doi:10.1214/aoap/1177004612.
* L. Warnke, *On Wormald's differential equation method*, Combinatorics, Probability and Computing
  (2019), arXiv:1905.08928.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Deterministic discrete Grönwall error envelope -/

section Envelope

/-- Deterministic discrete Grönwall error envelope for Wormald's Differential Equation Method:
`demEnvelope L c δ₀ n 0 = δ₀` and
`demEnvelope L c δ₀ n (t + 1) = (1 + L / n) * demEnvelope L c δ₀ n t + c / n`. -/
@[expose] noncomputable def demEnvelope (L c δ₀ : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => δ₀
  | t + 1 => (1 + L / (n : ℝ)) * demEnvelope L c δ₀ n t + c / (n : ℝ)

lemma demEnvelope_def (L c δ₀ : ℝ) (n : ℕ) :
    demEnvelope L c δ₀ n = Nat.rec δ₀
      (fun _ prev ↦ (1 + L / (n : ℝ)) * prev + c / (n : ℝ)) := by
  ext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [demEnvelope, ih]

@[simp, grind =]
lemma demEnvelope_zero (L c δ₀ : ℝ) (n : ℕ) : demEnvelope L c δ₀ n 0 = δ₀ := rfl

@[simp, grind =]
lemma demEnvelope_succ (L c δ₀ : ℝ) (n t : ℕ) :
    demEnvelope L c δ₀ n (t + 1) =
      (1 + L / (n : ℝ)) * demEnvelope L c δ₀ n t + c / (n : ℝ) := rfl

/-- Nonnegativity of `demEnvelope` for nonnegative parameters `L, c, δ₀`. -/
theorem demEnvelope_nonneg {L c δ₀ : ℝ} {n : ℕ} (hL : 0 ≤ L) (hc : 0 ≤ c) (hδ₀ : 0 ≤ δ₀)
    (t : ℕ) : 0 ≤ demEnvelope L c δ₀ n t := by
  induction t with
  | zero => simpa using hδ₀
  | succ t ih =>
    rw [demEnvelope_succ]
    exact add_nonneg (mul_nonneg (by positivity) ih) (div_nonneg hc (Nat.cast_nonneg n))

/-- Monotonicity of `demEnvelope` in the time index `t` for nonnegative parameters. -/
theorem demEnvelope_mono {L c δ₀ : ℝ} {n : ℕ} (hL : 0 ≤ L) (hc : 0 ≤ c) (hδ₀ : 0 ≤ δ₀) :
    Monotone (demEnvelope L c δ₀ n) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [demEnvelope_succ]
  have hnonneg := demEnvelope_nonneg (n := n) hL hc hδ₀ t
  have hLdiv : 0 ≤ L / (n : ℝ) * demEnvelope L c δ₀ n t :=
    mul_nonneg (div_nonneg hL (Nat.cast_nonneg n)) hnonneg
  have hcdiv : 0 ≤ c / (n : ℝ) := div_nonneg hc (Nat.cast_nonneg n)
  linarith

/-- Scaled one-step increment identity for `demEnvelope` when `0 < n`. -/
theorem demEnvelope_increment_eq {L c δ₀ : ℝ} {n : ℕ} (hn : 0 < n) (t : ℕ) :
    (n : ℝ) * (demEnvelope L c δ₀ n (t + 1) - demEnvelope L c δ₀ n t) =
      L * demEnvelope L c δ₀ n t + c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [demEnvelope_succ]
  field_simp [hn']
  ring

/-- Closed-form exponential upper bound on `demEnvelope`: for `L ≥ 0`, `c ≥ 0`, `δ₀ ≥ 0`, and
`0 < n`, `demEnvelope L c δ₀ n t ≤ (δ₀ + c * (t / n)) * Real.exp (L * (t / n))`. -/
theorem demEnvelope_le_exp {L c δ₀ : ℝ} {n : ℕ} (hL : 0 ≤ L) (hc : 0 ≤ c) (hδ₀ : 0 ≤ δ₀)
    (hn : 0 < n) (t : ℕ) :
    demEnvelope L c δ₀ n t ≤
      (δ₀ + c * ((t : ℝ) / (n : ℝ))) * Real.exp (L * ((t : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  induction t with
  | zero => simp
  | succ t ih =>
    rw [demEnvelope_succ]
    have h1_le_exp : 1 + L / (n : ℝ) ≤ Real.exp (L / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (L / (n : ℝ))]
    have hexp_ge_one : 1 ≤ Real.exp (L * (((t + 1 : ℕ) : ℝ) / (n : ℝ))) :=
      Real.one_le_exp (by positivity)
    have hstep1 :
        (1 + L / (n : ℝ)) * demEnvelope L c δ₀ n t ≤
          Real.exp (L / (n : ℝ)) *
            ((δ₀ + c * ((t : ℝ) / (n : ℝ))) * Real.exp (L * ((t : ℝ) / (n : ℝ)))) :=
      (mul_le_mul_of_nonneg_left ih (by positivity)).trans
        (mul_le_mul_of_nonneg_right h1_le_exp (by positivity))
    have hexp_mul :
        Real.exp (L / (n : ℝ)) * Real.exp (L * ((t : ℝ) / (n : ℝ))) =
          Real.exp (L * (((t + 1 : ℕ) : ℝ) / (n : ℝ))) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hstep2 :
        (1 + L / (n : ℝ)) * demEnvelope L c δ₀ n t ≤
          (δ₀ + c * ((t : ℝ) / (n : ℝ))) * Real.exp (L * (((t + 1 : ℕ) : ℝ) / (n : ℝ))) :=
      hstep1.trans_eq (by rw [← hexp_mul]; ring)
    have hstep3 :
        c / (n : ℝ) ≤ (c / (n : ℝ)) * Real.exp (L * (((t + 1 : ℕ) : ℝ) / (n : ℝ))) :=
      le_mul_of_one_le_right (div_nonneg hc hn_pos.le) hexp_ge_one
    have hsum :
        (δ₀ + c * ((t : ℝ) / (n : ℝ))) * Real.exp (L * (((t + 1 : ℕ) : ℝ) / (n : ℝ))) +
          (c / (n : ℝ)) * Real.exp (L * (((t + 1 : ℕ) : ℝ) / (n : ℝ))) =
        (δ₀ + c * (((t + 1 : ℕ) : ℝ) / (n : ℝ))) *
          Real.exp (L * (((t + 1 : ℕ) : ℝ) / (n : ℝ))) := by
      push_cast; ring
    linarith

end Envelope

/-! ### Symmetric truncation clamp -/

section Clamp

/-- Symmetric truncation of a real number `x` to the interval `[-β, β]`. -/
@[expose] def clampSym (β x : ℝ) : ℝ := max (-β) (min β x)

lemma clampSym_def (β x : ℝ) : clampSym β x = max (-β) (min β x) := rfl

@[grind =]
lemma clampSym_apply (β x : ℝ) : clampSym β x = max (-β) (min β x) := rfl

/-- Continuity of `clampSym β` in its second argument. -/
theorem continuous_clampSym (β : ℝ) : Continuous (clampSym β) := by
  unfold clampSym
  exact continuous_const.max (continuous_const.min continuous_id)

/-- For `0 ≤ β`, `|clampSym β x| ≤ β`. -/
theorem abs_clampSym_le {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : |clampSym β x| ≤ β := by
  rw [clampSym_def, abs_le]
  exact ⟨le_max_left (-β) _, max_le (by linarith) (min_le_left β x)⟩

/-- If `|x| ≤ β`, then `clampSym β x = x`. -/
@[simp, grind =]
theorem clampSym_eq_self {β x : ℝ} (hx : |x| ≤ β) : clampSym β x = x := by
  rw [clampSym_def, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

/-- Pointwise truncation error bound: if `0 ≤ β` and `|x| ≤ M`, then
`|clampSym β x - x| ≤ M * Set.indicator {y | β < |y|} 1 x`. -/
theorem abs_clampSym_sub_le_indicator {β M x : ℝ} (hβ : 0 ≤ β) (hx : |x| ≤ M) :
    |clampSym β x - x| ≤ M * Set.indicator {y : ℝ | β < |y|} (1 : ℝ → ℝ) x := by
  by_cases hgt : β < |x|
  · rw [Set.indicator_of_mem hgt, Pi.one_apply, mul_one, abs_le]
    rcases le_or_gt 0 x with hx0 | hx0
    · have hgt' : β < x := by rwa [abs_of_nonneg hx0] at hgt
      have hclamp : clampSym β x = β := by
        rw [clampSym_def, min_eq_left hgt'.le, max_eq_right (by linarith)]
      rw [hclamp]
      exact ⟨by linarith [(abs_le.mp hx).2], by linarith⟩
    · have hgt' : x < -β := by rw [abs_of_neg hx0] at hgt; linarith
      have hclamp : clampSym β x = -β := by
        rw [clampSym_def, min_eq_right (by linarith), max_eq_left hgt'.le]
      rw [hclamp]
      exact ⟨by linarith, by linarith [(abs_le.mp hx).1]⟩
  · rw [clampSym_eq_self (not_lt.mp hgt), sub_self, abs_zero,
      Set.indicator_of_notMem hgt, mul_zero]

end Clamp

/-! ### Euler step regularity helper -/

section EulerStep

/-- **Euler step regularity helper**: if a coordinate trajectory `u ↦ y u i` satisfies
`HasDerivAt (fun u ↦ y u i) (f u (y u) i) u` on `[0, N / n]` with bounded velocity
`|f u (y u) i| ≤ B` and Lipschitz time-regularity
`|f u (y u) i - f s (y s) i| ≤ L_t * |u - s|`, then for every `t < N`,
1. `|n * (y ((t + 1) / n) i - y (t / n) i) - f (t / n) (y (t / n)) i| ≤ L_t / (2 * n)`, and
2. `|n * (y ((t + 1) / n) i - y (t / n) i)| ≤ B`. -/
theorem euler_step_bound_of_hasDerivAt {ι : Type*}
    {y : ℝ → (ι → ℝ)} {f : ℝ → (ι → ℝ) → (ι → ℝ)}
    {n N : ℕ} (hn : 0 < n) {B L_t : ℝ} (hLt : 0 ≤ L_t)
    (hderiv : ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) ((N : ℝ) / (n : ℝ)),
      HasDerivAt (fun s ↦ y s i) (f u (y u) i) u)
    (hbound : ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) ((N : ℝ) / (n : ℝ)), |f u (y u) i| ≤ B)
    (hlip : ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) ((N : ℝ) / (n : ℝ)),
      ∀ s ∈ Set.Icc (0 : ℝ) ((N : ℝ) / (n : ℝ)),
        |f u (y u) i - f s (y s) i| ≤ L_t * |u - s|) :
    (∀ t < N, ∀ i,
      |(n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i) -
        f ((t : ℝ) / (n : ℝ)) (y ((t : ℝ) / (n : ℝ))) i| ≤ L_t / (2 * (n : ℝ))) ∧
    (∀ t < N, ∀ i,
      |(n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i)| ≤ B) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub_int : ∀ (t : ℕ) (_ : t < N) (_ : ι),
      Set.Icc ((t : ℝ) / (n : ℝ)) (((t + 1 : ℕ) : ℝ) / (n : ℝ)) ⊆
        Set.Icc (0 : ℝ) ((N : ℝ) / (n : ℝ)) := fun t ht _ _ hu ↦
    ⟨(div_nonneg (Nat.cast_nonneg t) hn_pos.le).trans hu.1,
      hu.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt ht) hn_pos.le)⟩
  have hab : ∀ t : ℕ, (t : ℝ) / (n : ℝ) ≤ ((t + 1 : ℕ) : ℝ) / (n : ℝ) := fun t ↦
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ t) hn_pos.le
  have hcont_f : ∀ (t : ℕ) (_ : t < N) (i : ι),
      ContinuousOn (fun u ↦ f u (y u) i)
        (Set.Icc ((t : ℝ) / (n : ℝ)) (((t + 1 : ℕ) : ℝ) / (n : ℝ))) := by
    intro t ht i
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε / (L_t + 1), div_pos hε (by linarith), fun v hv hvu ↦ ?_⟩
    rw [Real.dist_eq] at hvu ⊢
    have hlip_uv := hlip i v (hsub_int t ht i hv) u (hsub_int t ht i hu)
    have hlt1 : L_t * |v - u| < (L_t + 1) * (ε / (L_t + 1)) :=
      (mul_le_mul_of_nonneg_left hvu.le hLt).trans_lt
        (mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith)))
    have heq : (L_t + 1) * (ε / (L_t + 1)) = ε := by
      field_simp [show (L_t + 1 : ℝ) ≠ 0 by linarith]
    linarith
  have hftc : ∀ (t : ℕ) (_ : t < N) (i : ι),
      ∫ u in ((t : ℝ) / (n : ℝ))..(((t + 1 : ℕ) : ℝ) / (n : ℝ)), f u (y u) i =
        y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i := fun t ht i ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ y s i)
      (fun u hu ↦ by rw [Set.uIcc_of_le (hab t)] at hu; exact hderiv i u (hsub_int t ht i hu))
      ((hcont_f t ht i).intervalIntegrable_of_Icc (hab t))
  constructor
  · intro t ht i
    set a : ℝ := (t : ℝ) / (n : ℝ)
    set b : ℝ := ((t + 1 : ℕ) : ℝ) / (n : ℝ)
    have hba : b - a = 1 / (n : ℝ) := by dsimp only [a, b]; push_cast; ring
    have hdiff_eq :
        (n : ℝ) * (y b i - y a i) - f a (y a) i =
          (n : ℝ) * ∫ u in a..b, (f u (y u) i - f a (y a) i) := by
      rw [intervalIntegral.integral_sub ((hcont_f t ht i).intervalIntegrable_of_Icc (hab t))
          intervalIntegrable_const, hftc t ht i, intervalIntegral.integral_const,
        smul_eq_mul, hba]
      dsimp only [a, b]
      field_simp [hn_pos.ne']
    rw [hdiff_eq, abs_mul, abs_of_pos hn_pos]
    have hint_sub : IntervalIntegrable (fun u ↦ |f u (y u) i - f a (y a) i|) volume a b :=
      ((hcont_f t ht i).sub continuousOn_const).abs.intervalIntegrable_of_Icc (hab t)
    have hint_lin : IntervalIntegrable (fun u ↦ L_t * (u - a)) volume a b :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b
    have habs_le :
        |∫ u in a..b, (f u (y u) i - f a (y a) i)| ≤
          ∫ u in a..b, |f u (y u) i - f a (y a) i| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun u ↦ f u (y u) i - f a (y a) i) (μ := volume) (hab t)
    have hint_mono :
        ∫ u in a..b, |f u (y u) i - f a (y a) i| ≤ ∫ u in a..b, L_t * (u - a) := by
      refine intervalIntegral.integral_mono_on (hab t) hint_sub hint_lin fun u hu ↦ ?_
      have hlip_u := hlip i u (hsub_int t ht i hu) a (hsub_int t ht i ⟨le_rfl, hab t⟩)
      rwa [abs_of_nonneg (sub_nonneg.mpr hu.1)] at hlip_u
    have hint_eval : ∫ u in a..b, L_t * (u - a) = L_t / (2 * (n : ℝ) ^ 2) := by
      have hint_id : IntervalIntegrable (fun u : ℝ ↦ u) volume a b :=
        continuous_id.intervalIntegrable a b
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hint_id intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      have hba2 : (b ^ 2 - a ^ 2) / 2 - (b - a) * a = (b - a) ^ 2 / 2 := by ring
      rw [hba2, hba]
      ring
    calc (n : ℝ) * |∫ u in a..b, (f u (y u) i - f a (y a) i)|
        ≤ (n : ℝ) * (L_t / (2 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left ((habs_le.trans hint_mono).trans_eq hint_eval) hn_pos.le
      _ = L_t / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']
  · intro t ht i
    set a : ℝ := (t : ℝ) / (n : ℝ)
    set b : ℝ := ((t + 1 : ℕ) : ℝ) / (n : ℝ)
    have hba : b - a = 1 / (n : ℝ) := by dsimp only [a, b]; push_cast; ring
    rw [← hftc t ht i, abs_mul, abs_of_pos hn_pos]
    have habs_le : |∫ u in a..b, f u (y u) i| ≤ B * |b - a| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
          (f := fun u ↦ f u (y u) i) (C := B) (fun u hu ↦ by
            rw [Set.uIoc_of_le (hab t)] at hu
            rw [Real.norm_eq_abs]
            exact hbound i u (hsub_int t ht i ⟨hu.1.le, hu.2⟩))
    calc (n : ℝ) * |∫ u in a..b, f u (y u) i|
        ≤ (n : ℝ) * (B * |b - a|) := mul_le_mul_of_nonneg_left habs_le hn_pos.le
      _ = B := by rw [hba, abs_of_pos (one_div_pos.mpr hn_pos)]; field_simp [hn_pos.ne']

end EulerStep

/-! ### Private conditional-expectation and stopped-supermartingale helpers -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma condExp_indicator_le_of_ae_imp {m : MeasurableSpace Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {S : Set Ω} (hS : MeasurableSet[m] S)
    {X : Ω → ℝ} (hX_int : Integrable X P)
    {B : Ω → ℝ} (hB_meas : StronglyMeasurable[m] B) (hB_int : Integrable B P)
    (himp : ∀ᵐ ω ∂P, ω ∈ S → P[X | m] ω ≤ B ω) :
    P[S.indicator (X - B) | m] ≤ᵐ[P] 0 := by
  have h1 := condExp_indicator (hX_int.sub hB_int) hS (μ := P)
  have h2 := condExp_sub hX_int hB_int m (μ := P)
  have h3 : P[B | m] = B := condExp_of_stronglyMeasurable hm hB_meas hB_int
  filter_upwards [h1, h2, himp] with ω hω1 hω2 hω3
  rw [hω1]
  by_cases hmem : ω ∈ S
  · rw [Set.indicator_of_mem hmem]
    simp only [Pi.sub_apply, Pi.zero_apply] at hω2 ⊢
    rw [hω2, h3]
    linarith [hω3 hmem]
  · rw [Set.indicator_of_notMem hmem]; exact le_rfl

private lemma ae_condExp_sub_le_of_truncation {m : MeasurableSpace Ω}
    [IsProbabilityMeasure P] {Δ : Ω → ℝ} (hΔ_meas : StronglyMeasurable[mΩ] Δ)
    {β M : ℝ} (hβ : 0 < β) (hM : ∀ ω, |Δ ω| ≤ M) :
    ∀ᵐ ω ∂P,
      |P[fun ω' ↦ clampSym β (Δ ω') | m] ω - P[Δ | m] ω| ≤
        M * P[Set.indicator {ω' | β < |Δ ω'|} (fun _ ↦ (1 : ℝ)) | m] ω := by
  let C : Ω → ℝ := fun ω ↦ clampSym β (Δ ω)
  let I : Ω → ℝ := Set.indicator {ω' | β < |Δ ω'|} (fun _ ↦ (1 : ℝ))
  have hΔ_int : Integrable Δ P :=
    Integrable.of_bound hΔ_meas.aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hM ω)
  have hC_int : Integrable C P :=
    Integrable.of_bound
      ((continuous_clampSym β).comp_stronglyMeasurable hΔ_meas).aestronglyMeasurable β
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_clampSym_le hβ.le (Δ ω))
  have hA_meas : MeasurableSet[mΩ] {ω' | β < |Δ ω'|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hΔ_meas.measurable)
  have hI_int : Integrable I P := (integrable_const (1 : ℝ)).indicator hA_meas
  have hpt : ∀ ω, |C ω - Δ ω| ≤ M * I ω := fun ω ↦ by
    have h := abs_clampSym_sub_le_indicator hβ.le (hM ω)
    have hind : Set.indicator {y : ℝ | β < |y|} (1 : ℝ → ℝ) (Δ ω) = I ω := by
      by_cases hlt : β < |Δ ω| <;> simp [I, hlt]
    rwa [hind] at h
  have hupper : P[C - Δ | m] ≤ᵐ[P] P[M • I | m] :=
    condExp_mono (hC_int.sub hΔ_int) (hI_int.smul M) (ae_of_all _ fun ω ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact (le_abs_self _).trans (hpt ω))
  have hlower : P[-(C - Δ) | m] ≤ᵐ[P] P[M • I | m] :=
    condExp_mono (hC_int.sub hΔ_int).neg (hI_int.smul M) (ae_of_all _ fun ω ↦ by
      simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact (neg_le_abs _).trans (hpt ω))
  filter_upwards [hupper, hlower, condExp_sub hC_int hΔ_int m (μ := P),
    condExp_neg (C - Δ) m (μ := P), condExp_smul (μ := P) (m := m) M I] with ω hu hl hs hn hm_eq
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hu hl hs hn hm_eq
  rw [hm_eq] at hu hl
  rw [hs] at hu hn
  rw [hn] at hl
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma measureReal_inter_le_of_condExp_le_nonneg {m : MeasurableSpace Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {S : Set Ω} (hS : MeasurableSet[m] S)
    {A : Set Ω} (hA : MeasurableSet[mΩ] A) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : ∀ᵐ ω ∂P, ω ∈ S → P[Set.indicator A (fun _ ↦ (1 : ℝ)) | m] ω ≤ γ) :
    P.real (S ∩ A) ≤ γ := by
  have hI_int : Integrable (Set.indicator A (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have hSA_eq : (S ∩ A).indicator (fun _ : Ω ↦ (1 : ℝ)) =
      S.indicator (A.indicator (fun _ : Ω ↦ (1 : ℝ))) := by
    ext ω; by_cases h1 : ω ∈ S <;> by_cases h2 : ω ∈ A <;> simp [h1, h2]
  rw [show P.real (S ∩ A) = ∫ ω, S.indicator (A.indicator (fun _ ↦ (1 : ℝ))) ω ∂P by
    rw [← hSA_eq, integral_indicator ((hm _ hS).inter hA), setIntegral_const, smul_eq_mul, mul_one]]
  rw [← integral_condExp hm (f := S.indicator (A.indicator (fun _ ↦ (1 : ℝ))))]
  have hle_ae : P[S.indicator (A.indicator (fun _ ↦ (1 : ℝ))) | m] ≤ᵐ[P] fun _ ↦ γ := by
    filter_upwards [condExp_indicator hI_int hS (μ := P), hγ] with ω h1 h2
    rw [h1]
    by_cases hmem : ω ∈ S
    · rw [Set.indicator_of_mem hmem]; exact h2 hmem
    · rw [Set.indicator_of_notMem hmem]; exact hγ0
  refine (integral_mono_ae integrable_condExp (integrable_const γ) hle_ae).trans_eq ?_
  rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]

/-- Cumulative partial-sum supermartingale tail bound: if `step : ℕ → Ω → ℝ` is shifted-adapted,
uniformly bounded by `K ≥ 0`, and has nonpositive conditional expectation `P[step t | ℱ t] ≤ 0`,
then the partial sums `W t = ∑ k ∈ range t, step k` form a supermartingale satisfying
`P.real {ω | ε ≤ W T ω} ≤ exp (-ε² / (2 * T * K²))`. -/
private lemma measureReal_sum_range_ge_le_exp [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {step : ℕ → Ω → ℝ} {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (T : ℕ)
    (hstep_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (step t))
    (hstep_bdd : ∀ t ω, |step t ω| ≤ K)
    (hstep_le : ∀ t, P[step t | ℱ t] ≤ᵐ[P] 0) :
    P.real {ω | ε ≤ ∑ k ∈ Finset.range T, step k ω} ≤
      Real.exp (-ε ^ 2 / (2 * (T : ℝ) * K ^ 2)) := by
  let W : ℕ → Ω → ℝ := fun t ω ↦ ∑ k ∈ Finset.range t, step k ω
  have hW_step : ∀ t ω, W (t + 1) ω = W t ω + step t ω := fun t ω ↦ by
    simp only [W, Finset.sum_range_succ]
  have hW_adp : StronglyAdapted ℱ W := fun t ↦ by
    induction t with
    | zero => simpa [W] using stronglyMeasurable_const
    | succ t ih =>
      rw [show W (t + 1) = fun ω ↦ W t ω + step t ω from funext (hW_step t)]
      exact (ih.mono (ℱ.mono (Nat.le_succ t))).add (hstep_meas t)
  have hstep_int : ∀ t, Integrable (step t) P := fun t ↦
    Integrable.of_bound ((hstep_meas t).mono (ℱ.le (t + 1))).aestronglyMeasurable K
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hstep_bdd t ω)
  have hW_int : ∀ t, Integrable (W t) P := fun t ↦ by
    induction t with
    | zero => simp [W]
    | succ t ih =>
      rw [show W (t + 1) = fun ω ↦ W t ω + step t ω from funext (hW_step t)]
      exact ih.add (hstep_int t)
  have hW_sup : Supermartingale W ℱ P := by
    refine supermartingale_of_condExp_sub_nonneg_nat hW_adp hW_int fun t ↦ ?_
    have hdiff : W t - W (t + 1) = -(step t) := by
      ext ω; simp only [Pi.sub_apply, Pi.neg_apply, hW_step]; ring
    rw [hdiff]
    filter_upwards [condExp_neg (step t) (ℱ t) (μ := P), hstep_le t] with ω h1 h2
    simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
    linarith
  have hW_azuma := hW_sup.measureReal_sub_ge_le_exp_const hK T
    (fun k _ ↦ ae_of_all _ fun ω ↦ by simpa only [hW_step, add_sub_cancel_left] using hstep_bdd k ω)
    hε
  simpa only [W, Finset.range_zero, Finset.sum_empty, sub_zero] using hW_azuma

end Helpers

/-! ### Wormald–Warnke Differential Equation Method -/

section Wormald

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma measurableSet_inTube {ι : Type*} [Countable ι]
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → (ι → ℝ)}
    (hY : ∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ Y t ω i))
    (y : ℝ → (ι → ℝ)) (e : ℕ → ℝ) (n t : ℕ) :
    MeasurableSet[ℱ t]
      {ω | ∀ k ≤ t, ∀ j, |Y k ω j / (n : ℝ) - y ((k : ℝ) / (n : ℝ)) j| ≤ e k} := by
  have heq :
      {ω | ∀ k ≤ t, ∀ j, |Y k ω j / (n : ℝ) - y ((k : ℝ) / (n : ℝ)) j| ≤ e k} =
        ⋂ k ∈ Finset.range (t + 1), ⋂ j : ι,
          {ω | |Y k ω j / (n : ℝ) - y ((k : ℝ) / (n : ℝ)) j| ≤ e k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun k hk ↦ MeasurableSet.iInter fun j ↦ ?_
  have hkt : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact measurableSet_le (continuous_abs.measurable.comp
    ((((hY k j).mono (ℱ.mono hkt)).measurable.div_const (n : ℝ)).sub_const _)) measurable_const

/-- **Wormald–Warnke Differential Equation Method**: non-asymptotic exponential trajectory
concentration for an `ℱ`-adapted discrete-time process `Y : ℕ → Ω → (ι → ℝ)` around a
deterministic ODE trajectory `y : ℝ → (ι → ℝ)` with Lipschitz drift `f`, allowing rare large
increments above a truncation threshold `β` up to a hard bound `M`.

With the discrete Grönwall envelope
`e := demEnvelope L (δ₁ + δ_euler + M * γ) (δ₀ + ε₀) n` satisfying `e N ≤ r` and
`K := β + B + L * r + δ₁ + δ_euler + M * γ`, the probability that `Y t / n` exits the `e t`-tube
around `y (t / n)` in any coordinate `i : ι` at some time `t ≤ N` is at most
`card ι * N * γ + 2 * card ι * exp (-(n * ε₀)² / (2 * N * K²))`. -/
theorem wormald_trajectory_tail_bound {ι : Type*} [Fintype ι]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → (ι → ℝ)} (hY : ∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ Y t ω i))
    {y : ℝ → (ι → ℝ)} {f : ℝ → (ι → ℝ) → (ι → ℝ)}
    {n N : ℕ} (hn : 0 < n)
    {L r B δ₀ δ₁ δ_euler ε₀ β M γ : ℝ}
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hB : 0 ≤ B) (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    (hδ_euler : 0 ≤ δ_euler) (hε₀ : 0 < ε₀) (hβ : 0 < β) (hβM : β ≤ M) (hγ : 0 ≤ γ)
    (heuler : ∀ t < N, ∀ i,
      |(n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i) -
        f ((t : ℝ) / (n : ℝ)) (y ((t : ℝ) / (n : ℝ))) i| ≤ δ_euler)
    (hstep_bound : ∀ t < N, ∀ i,
      |(n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i)| ≤ B)
    (hlip : ∀ t < N, ∀ (x : ι → ℝ) (e : ℝ), 0 ≤ e → e ≤ r →
      (∀ j, |x j - y ((t : ℝ) / (n : ℝ)) j| ≤ e) →
      ∀ i, |f ((t : ℝ) / (n : ℝ)) x i - f ((t : ℝ) / (n : ℝ)) (y ((t : ℝ) / (n : ℝ))) i| ≤ L * e)
    (hinit : ∀ ω i, |Y 0 ω i / (n : ℝ) - y 0 i| ≤ δ₀)
    (henv_le : demEnvelope L (δ₁ + δ_euler + M * γ) (δ₀ + ε₀) n N ≤ r)
    (htrend : ∀ t < N, ∀ i, ∀ᵐ ω ∂P,
      (∀ s ≤ t, ∀ j,
        |Y s ω j / (n : ℝ) - y ((s : ℝ) / (n : ℝ)) j| ≤
          demEnvelope L (δ₁ + δ_euler + M * γ) (δ₀ + ε₀) n s) →
      |P[fun ω' ↦ Y (t + 1) ω' i - Y t ω' i | ℱ t] ω -
        f ((t : ℝ) / (n : ℝ)) (fun j ↦ Y t ω j / (n : ℝ)) i| ≤ δ₁)
    (hhard : ∀ t < N, ∀ ω i, |Y (t + 1) ω i - Y t ω i| ≤ M)
    (hjump : ∀ t < N, ∀ i, ∀ᵐ ω ∂P,
      (∀ s ≤ t, ∀ j,
        |Y s ω j / (n : ℝ) - y ((s : ℝ) / (n : ℝ)) j| ≤
          demEnvelope L (δ₁ + δ_euler + M * γ) (δ₀ + ε₀) n s) →
      P[Set.indicator {ω' | β < |Y (t + 1) ω' i - Y t ω' i|} (fun _ ↦ (1 : ℝ)) | ℱ t] ω ≤ γ) :
    P.real {ω | ∃ t ≤ N, ∃ i,
      demEnvelope L (δ₁ + δ_euler + M * γ) (δ₀ + ε₀) n t <
        |Y t ω i / (n : ℝ) - y ((t : ℝ) / (n : ℝ)) i|} ≤
      (Fintype.card ι : ℝ) * (N : ℝ) * γ +
        2 * (Fintype.card ι : ℝ) *
          Real.exp (-((n : ℝ) * ε₀) ^ 2 /
            (2 * (N : ℝ) * (β + B + L * r + δ₁ + δ_euler + M * γ) ^ 2)) := by
  classical
  set c : ℝ := δ₁ + δ_euler + M * γ
  set e : ℕ → ℝ := demEnvelope L c (δ₀ + ε₀) n
  set K : ℝ := β + B + L * r + c
  have hM : 0 ≤ M := hβ.le.trans hβM
  have hc : 0 ≤ c := by positivity
  have hδ₀ε₀ : 0 ≤ δ₀ + ε₀ := by linarith
  have hK : 0 ≤ K := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have he_nonneg : ∀ t, 0 ≤ e t := fun t ↦ demEnvelope_nonneg hL hc hδ₀ε₀ t
  have he_le_r : ∀ t ≤ N, e t ≤ r := fun t ht ↦ (demEnvelope_mono hL hc hδ₀ε₀ ht).trans henv_le
  let inTube : ℕ → Set Ω :=
    fun t ↦ {ω | ∀ s ≤ t, ∀ j, |Y s ω j / (n : ℝ) - y ((s : ℝ) / (n : ℝ)) j| ≤ e s}
  have hinTube_meas : ∀ t, MeasurableSet[ℱ t] (inTube t) := fun t ↦ measurableSet_inTube hY y e n t
  let badJump : Set Ω :=
    ⋃ i : ι, ⋃ t ∈ Finset.range N, (inTube t ∩ {ω | β < |Y (t + 1) ω i - Y t ω i|})
  have hbadJump_le : P.real badJump ≤ (Fintype.card ι : ℝ) * (N : ℝ) * γ := by
    refine (measureReal_iUnion_fintype_le (μ := P) _).trans ?_
    have h2 : ∀ i : ι,
        P.real (⋃ t ∈ Finset.range N, (inTube t ∩ {ω | β < |Y (t + 1) ω i - Y t ω i|})) ≤
          (N : ℝ) * γ := fun i ↦
      (measureReal_biUnion_finset_le (μ := P) (Finset.range N) _).trans <|
        (Finset.sum_le_sum fun t ht ↦ by
          have htN : t < N := Finset.mem_range.mp ht
          have hA_meas : MeasurableSet[mΩ] {ω | β < |Y (t + 1) ω i - Y t ω i|} :=
            measurableSet_lt measurable_const (continuous_abs.measurable.comp
              (((hY (t + 1) i).mono (ℱ.le (t + 1))).measurable.sub
                ((hY t i).mono (ℱ.le t)).measurable))
          exact measureReal_inter_le_of_condExp_le_nonneg (ℱ.le t) (hinTube_meas t) hA_meas hγ
            (hjump t htN i)).trans_eq (by simp)
    exact (Finset.sum_le_sum fun i _ ↦ h2 i).trans_eq (by simp [mul_assoc])
  let stepFn : ι → ℝ → ℕ → Ω → ℝ := fun i s t ω ↦
    if t < N ∧ ω ∈ inTube t then
      s * clampSym β (Y (t + 1) ω i - Y t ω i) -
        s * ((n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i)) -
        (n : ℝ) * (e (t + 1) - e t)
    else 0
  have hsuper_tail : ∀ (i : ι) (s : ℝ), |s| = 1 →
      P.real {ω | (n : ℝ) * ε₀ ≤ ∑ k ∈ Finset.range N, stepFn i s k ω} ≤
        Real.exp (-((n : ℝ) * ε₀) ^ 2 / (2 * (N : ℝ) * K ^ 2)) := by
    intro i s hs_abs
    refine measureReal_sum_range_ge_le_exp (ℱ := ℱ) hK (mul_nonneg hn_pos.le hε₀.le) N ?_ ?_ ?_
    · intro t
      by_cases htN : t < N
      · have heq : stepFn i s t = (inTube t).indicator (fun ω ↦
            s * clampSym β (Y (t + 1) ω i - Y t ω i) -
              s * ((n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i)) -
              (n : ℝ) * (e (t + 1) - e t)) := by
          ext ω; by_cases hmem : ω ∈ inTube t <;> simp [stepFn, htN, hmem]
        rw [heq]
        have hdiff : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Y (t + 1) ω i - Y t ω i) :=
          (hY (t + 1) i).sub ((hY t i).mono (ℱ.mono (Nat.le_succ t)))
        exact ((((continuous_clampSym β).comp_stronglyMeasurable hdiff).const_mul s).sub
          stronglyMeasurable_const |>.sub stronglyMeasurable_const).indicator
          (ℱ.mono (Nat.le_succ t) _ (hinTube_meas t))
      · rw [show stepFn i s t = 0 from funext fun ω ↦ by simp [stepFn, htN]]
        exact stronglyMeasurable_const
    · intro t ω
      dsimp only [stepFn]
      split_ifs with hcond
      · rcases hcond with ⟨htN, _⟩
        have h1 : |s * clampSym β (Y (t + 1) ω i - Y t ω i)| ≤ β := by
          rw [abs_mul, hs_abs, one_mul]; exact abs_clampSym_le hβ.le _
        have h2 : |s * ((n : ℝ) *
            (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i))| ≤ B := by
          rw [abs_mul, hs_abs, one_mul]; exact hstep_bound t htN i
        have h3 : |(n : ℝ) * (e (t + 1) - e t)| ≤ L * r + c := by
          rw [demEnvelope_increment_eq hn t,
            abs_of_nonneg (add_nonneg (mul_nonneg hL (he_nonneg t)) hc)]
          linarith [mul_le_mul_of_nonneg_left (he_le_r t htN.le) hL]
        have htri := abs_sub_le
          (s * clampSym β (Y (t + 1) ω i - Y t ω i) -
            s * ((n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i)))
          0 ((n : ℝ) * (e (t + 1) - e t))
        have htri1 := abs_sub_le (s * clampSym β (Y (t + 1) ω i - Y t ω i)) 0
          (s * ((n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i)))
        simp only [sub_zero, zero_sub, abs_neg] at htri htri1
        linarith
      · rw [abs_zero]; exact hK
    · intro t
      by_cases htN : t < N
      · let Δ : Ω → ℝ := fun ω ↦ Y (t + 1) ω i - Y t ω i
        let constDrift : ℝ :=
          s * ((n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i)) +
            (n : ℝ) * (e (t + 1) - e t)
        have hstep_ind : stepFn i s t = (inTube t).indicator
            ((s • fun ω ↦ clampSym β (Δ ω)) - (fun _ ↦ constDrift)) := by
          ext ω; by_cases hmem : ω ∈ inTube t <;>
            simp [stepFn, htN, hmem, Δ, constDrift, Pi.smul_apply, smul_eq_mul, sub_sub]
        rw [hstep_ind]
        have hΔ_meas : StronglyMeasurable[mΩ] Δ :=
          ((hY (t + 1) i).mono (ℱ.le (t + 1))).sub ((hY t i).mono (ℱ.le t))
        have hC_meas : StronglyMeasurable[mΩ] (s • fun ω ↦ clampSym β (Δ ω)) :=
          ((continuous_clampSym β).comp_stronglyMeasurable hΔ_meas).const_smul s
        have hC_int : Integrable (s • fun ω ↦ clampSym β (Δ ω)) P :=
          Integrable.of_bound hC_meas.aestronglyMeasurable β (ae_of_all _ fun ω ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul]
            exact abs_clampSym_le hβ.le _)
        refine condExp_indicator_le_of_ae_imp (ℱ.le t) (hinTube_meas t) hC_int
          stronglyMeasurable_const (integrable_const constDrift) ?_
        filter_upwards [ae_condExp_sub_le_of_truncation (m := ℱ t) (P := P) hΔ_meas hβ
          (fun ω ↦ hhard t htN ω i),
          condExp_smul (μ := P) (m := ℱ t) s (fun ω' ↦ clampSym β (Δ ω')),
          htrend t htN i, hjump t htN i] with ω htr hsm htrnd hjmp hmem
        rw [hsm, Pi.smul_apply, smul_eq_mul]
        have h1 : |s * P[fun ω' ↦ clampSym β (Δ ω') | ℱ t] ω - s * P[Δ | ℱ t] ω| ≤ M * γ := by
          rw [← mul_sub, abs_mul, hs_abs, one_mul]
          exact htr.trans (mul_le_mul_of_nonneg_left (hjmp hmem) hM)
        have h2 : |s * P[Δ | ℱ t] ω -
            s * f ((t : ℝ) / (n : ℝ)) (fun j ↦ Y t ω j / (n : ℝ)) i| ≤ δ₁ := by
          rw [← mul_sub, abs_mul, hs_abs, one_mul]; exact htrnd hmem
        have h3 : |s * f ((t : ℝ) / (n : ℝ)) (fun j ↦ Y t ω j / (n : ℝ)) i -
            s * f ((t : ℝ) / (n : ℝ)) (y ((t : ℝ) / (n : ℝ))) i| ≤ L * e t := by
          rw [← mul_sub, abs_mul, hs_abs, one_mul]
          exact hlip t htN (fun j ↦ Y t ω j / (n : ℝ)) (e t) (he_nonneg t) (he_le_r t htN.le)
            (fun j ↦ hmem t le_rfl j) i
        have h4 : |s * f ((t : ℝ) / (n : ℝ)) (y ((t : ℝ) / (n : ℝ))) i -
            s * ((n : ℝ) *
              (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i))| ≤ δ_euler := by
          rw [← mul_sub, abs_mul, hs_abs, one_mul, abs_sub_comm]; exact heuler t htN i
        have hinc : (n : ℝ) * (e (t + 1) - e t) = L * e t + c := demEnvelope_increment_eq hn t
        have h1' := (le_abs_self _).trans h1
        have h2' := (le_abs_self _).trans h2
        have h3' := (le_abs_self _).trans h3
        have h4' := (le_abs_self _).trans h4
        dsimp only [constDrift, c] at hinc ⊢
        linarith
      · rw [show stepFn i s t = 0 from funext fun ω ↦ by simp [stepFn, htN], condExp_zero]
  let exitEvt : Set Ω :=
    {ω | ∃ t ≤ N, ∃ i, e t < |Y t ω i / (n : ℝ) - y ((t : ℝ) / (n : ℝ)) i|}
  have hsubset : exitEvt ⊆
      badJump ∪
        ⋃ i : ι,
          ({ω | (n : ℝ) * ε₀ ≤ ∑ k ∈ Finset.range N, stepFn i 1 k ω} ∪
            {ω | (n : ℝ) * ε₀ ≤ ∑ k ∈ Finset.range N, stepFn i (-1) k ω}) := by
    intro ω hω
    by_cases hbad : ω ∈ badJump
    · exact Or.inl hbad
    · right
      have hex : ∃ t, ∃ i, e t < |Y t ω i / (n : ℝ) - y ((t : ℝ) / (n : ℝ)) i| := by
        rcases hω with ⟨t, _, i, hi⟩; exact ⟨t, i, hi⟩
      let τ : ℕ := Nat.find hex
      have hτ_spec := Nat.find_spec hex
      have hτ_le_N : τ ≤ N := by
        rcases hω with ⟨t, htN, i, hi⟩; exact (Nat.find_min' hex ⟨i, hi⟩).trans htN
      have hτ_min : ∀ k < τ, ω ∈ inTube k := fun k hk s hsk j ↦ by
        have hnot := Nat.find_min hex (lt_of_le_of_lt hsk hk); push Not at hnot; exact hnot j
      have hτ_not_inTube : ∀ k, τ ≤ k → ω ∉ inTube k := fun k hk hmem ↦ by
        rcases hτ_spec with ⟨i, hi⟩; exact not_le_of_gt hi (hmem τ hk i)
      rcases hτ_spec with ⟨i, hi⟩
      rw [Set.mem_iUnion]
      refine ⟨i, ?_⟩
      have hval_sign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          e τ < s * (Y τ ω i / (n : ℝ) - y ((τ : ℝ) / (n : ℝ)) i) := by
        rcases le_or_gt 0 (Y τ ω i / (n : ℝ) - y ((τ : ℝ) / (n : ℝ)) i) with hpos | hneg
        · exact ⟨1, Or.inl rfl, by rwa [one_mul, ← abs_of_nonneg hpos]⟩
        · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg hneg] at hi; linarith⟩
      rcases hval_sign with ⟨s, hs_or, hs_gt⟩
      have hs_abs : |s| = 1 := by rcases hs_or with rfl | rfl <;> norm_num
      have hW_const : ∀ k, τ ≤ k →
          ∑ r ∈ Finset.range k, stepFn i s r ω = ∑ r ∈ Finset.range τ, stepFn i s r ω := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ k hk ih =>
          rw [Finset.sum_range_succ, ih]
          have hnot : ¬ (k < N ∧ ω ∈ inTube k) := fun h ↦ hτ_not_inTube k hk h.2
          simp [stepFn, hnot]
      have hW_tel : ∀ k ≤ τ,
          ∑ r ∈ Finset.range k, stepFn i s r ω =
            s * (Y k ω i - (n : ℝ) * y ((k : ℝ) / (n : ℝ)) i) -
              s * (Y 0 ω i - (n : ℝ) * y 0 i) - (n : ℝ) * (e k - e 0) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hk_lt_τ : k < τ := Nat.lt_of_succ_le hk
          have hk_lt_N : k < N := lt_of_lt_of_le hk_lt_τ hτ_le_N
          have hk_in : ω ∈ inTube k := hτ_min k hk_lt_τ
          have hno_jump : |Y (k + 1) ω i - Y k ω i| ≤ β := by
            by_contra hgt; push Not at hgt; apply hbad
            simp only [badJump, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
              Set.mem_ofPred_eq]
            exact ⟨i, k, hk_lt_N, hk_in, hgt⟩
          rw [Finset.sum_range_succ, ih hk_lt_τ.le]
          dsimp only [stepFn]
          split_ifs with hcond
          · rw [clampSym_eq_self hno_jump]; ring
          · exact absurd ⟨hk_lt_N, hk_in⟩ hcond
      have hW_ge : (n : ℝ) * ε₀ ≤ ∑ r ∈ Finset.range N, stepFn i s r ω := by
        rw [hW_const N hτ_le_N, hW_tel τ le_rfl]
        have hinit_s : s * (Y 0 ω i / (n : ℝ) - y 0 i) ≤ δ₀ := by
          have h1 : s * (Y 0 ω i / (n : ℝ) - y 0 i) ≤ |s * (Y 0 ω i / (n : ℝ) - y 0 i)| :=
            le_abs_self _
          rw [abs_mul, hs_abs, one_mul] at h1
          exact h1.trans (hinit ω i)
        have hinit_scaled : s * (Y 0 ω i - (n : ℝ) * y 0 i) ≤ (n : ℝ) * δ₀ := by
          rw [show s * (Y 0 ω i - (n : ℝ) * y 0 i) =
              (n : ℝ) * (s * (Y 0 ω i / (n : ℝ) - y 0 i)) by field_simp [hn_pos.ne']]
          exact mul_le_mul_of_nonneg_left hinit_s hn_pos.le
        have hτ_scaled : (n : ℝ) * e τ < s * (Y τ ω i - (n : ℝ) * y ((τ : ℝ) / (n : ℝ)) i) := by
          rw [show s * (Y τ ω i - (n : ℝ) * y ((τ : ℝ) / (n : ℝ)) i) =
              (n : ℝ) * (s * (Y τ ω i / (n : ℝ) - y ((τ : ℝ) / (n : ℝ)) i)) by
            field_simp [hn_pos.ne']]
          exact mul_lt_mul_of_pos_left hs_gt hn_pos
        rw [show e 0 = δ₀ + ε₀ from rfl]
        linarith
      rcases hs_or with rfl | rfl
      · exact Or.inl hW_ge
      · exact Or.inr hW_ge
  refine (measureReal_mono hsubset).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add hbadJump_le ((measureReal_iUnion_fintype_le (μ := P) _).trans ?_)
  have hK_eq : K = β + B + L * r + δ₁ + δ_euler + M * γ := by dsimp only [K, c]; ring
  calc ∑ i : ι,
        P.real ({ω | (n : ℝ) * ε₀ ≤ ∑ k ∈ Finset.range N, stepFn i 1 k ω} ∪
          {ω | (n : ℝ) * ε₀ ≤ ∑ k ∈ Finset.range N, stepFn i (-1) k ω})
      ≤ ∑ _i : ι, 2 * Real.exp (-((n : ℝ) * ε₀) ^ 2 / (2 * (N : ℝ) * K ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ (measureReal_union_le _ _).trans (by
          linarith [hsuper_tail i 1 (by norm_num), hsuper_tail i (-1) (by norm_num)])
    _ = 2 * (Fintype.card ι : ℝ) *
          Real.exp (-((n : ℝ) * ε₀) ^ 2 /
            (2 * (N : ℝ) * (β + B + L * r + δ₁ + δ_euler + M * γ) ^ 2)) := by
        rw [hK_eq]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Deterministic-increment specialization of Wormald's Differential Equation Method**:
when all one-step increments deterministically satisfy `|Y (t + 1) ω i - Y t ω i| ≤ β`,
setting `γ = 0` and `M = β` in `wormald_trajectory_tail_bound` eliminates the jump-tail term. -/
theorem wormald_trajectory_tail_bound_of_bounded {ι : Type*} [Fintype ι]
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → (ι → ℝ)} (hY : ∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ Y t ω i))
    {y : ℝ → (ι → ℝ)} {f : ℝ → (ι → ℝ) → (ι → ℝ)}
    {n N : ℕ} (hn : 0 < n)
    {L r B δ₀ δ₁ δ_euler ε₀ β : ℝ}
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hB : 0 ≤ B) (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    (hδ_euler : 0 ≤ δ_euler) (hε₀ : 0 < ε₀) (hβ : 0 < β)
    (heuler : ∀ t < N, ∀ i,
      |(n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i) -
        f ((t : ℝ) / (n : ℝ)) (y ((t : ℝ) / (n : ℝ))) i| ≤ δ_euler)
    (hstep_bound : ∀ t < N, ∀ i,
      |(n : ℝ) * (y (((t + 1 : ℕ) : ℝ) / (n : ℝ)) i - y ((t : ℝ) / (n : ℝ)) i)| ≤ B)
    (hlip : ∀ t < N, ∀ (x : ι → ℝ) (e : ℝ), 0 ≤ e → e ≤ r →
      (∀ j, |x j - y ((t : ℝ) / (n : ℝ)) j| ≤ e) →
      ∀ i, |f ((t : ℝ) / (n : ℝ)) x i - f ((t : ℝ) / (n : ℝ)) (y ((t : ℝ) / (n : ℝ))) i| ≤ L * e)
    (hinit : ∀ ω i, |Y 0 ω i / (n : ℝ) - y 0 i| ≤ δ₀)
    (henv_le : demEnvelope L (δ₁ + δ_euler) (δ₀ + ε₀) n N ≤ r)
    (htrend : ∀ t < N, ∀ i, ∀ᵐ ω ∂P,
      (∀ s ≤ t, ∀ j,
        |Y s ω j / (n : ℝ) - y ((s : ℝ) / (n : ℝ)) j| ≤
          demEnvelope L (δ₁ + δ_euler) (δ₀ + ε₀) n s) →
      |P[fun ω' ↦ Y (t + 1) ω' i - Y t ω' i | ℱ t] ω -
        f ((t : ℝ) / (n : ℝ)) (fun j ↦ Y t ω j / (n : ℝ)) i| ≤ δ₁)
    (hbound : ∀ t < N, ∀ ω i, |Y (t + 1) ω i - Y t ω i| ≤ β) :
    P.real {ω | ∃ t ≤ N, ∃ i,
      demEnvelope L (δ₁ + δ_euler) (δ₀ + ε₀) n t <
        |Y t ω i / (n : ℝ) - y ((t : ℝ) / (n : ℝ)) i|} ≤
      2 * (Fintype.card ι : ℝ) *
        Real.exp (-((n : ℝ) * ε₀) ^ 2 /
          (2 * (N : ℝ) * (β + B + L * r + δ₁ + δ_euler) ^ 2)) := by
  have hjump : ∀ t < N, ∀ i, ∀ᵐ ω ∂P,
      (∀ s ≤ t, ∀ j,
        |Y s ω j / (n : ℝ) - y ((s : ℝ) / (n : ℝ)) j| ≤
          demEnvelope L (δ₁ + δ_euler + β * 0) (δ₀ + ε₀) n s) →
      P[Set.indicator {ω' | β < |Y (t + 1) ω' i - Y t ω' i|} (fun _ ↦ (1 : ℝ)) | ℱ t] ω ≤ 0 := by
    intro t ht i
    have hempty : Set.indicator {ω' | β < |Y (t + 1) ω' i - Y t ω' i|} (fun _ ↦ (1 : ℝ)) =
        (0 : Ω → ℝ) := by
      ext ω'
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.zero_apply, ite_eq_right_iff]
      exact fun hgt ↦ absurd (hbound t ht ω' i) (not_le_of_gt hgt)
    rw [hempty, condExp_zero]
    exact ae_of_all _ fun _ _ ↦ le_rfl
  simpa only [mul_zero, add_zero, zero_add] using
    wormald_trajectory_tail_bound (P := P) hY hn hL hr hB hδ₀ hδ₁ hδ_euler hε₀ hβ le_rfl le_rfl
      heuler hstep_bound hlip hinit (by simpa only [mul_zero, add_zero] using henv_le)
      (by simpa only [mul_zero, add_zero] using htrend) hbound hjump

end Wormald

/-! ### Subcritical negative-drift supermartingale termination bound -/

section NegativeDrift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma measurableSet_allPos {ℱ : Filtration ℕ mΩ} {Φ : ℕ → Ω → ℝ}
    (hΦ : StronglyAdapted ℱ Φ) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | ∀ s ≤ t, 0 < Φ s ω} := by
  have heq : {ω | ∀ s ≤ t, 0 < Φ s ω} = ⋂ s ∈ Finset.range (t + 1), {ω | 0 < Φ s ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun s hs ↦
    measurableSet_lt measurable_const
      ((hΦ s).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))).measurable

/-- **Subcritical negative-drift supermartingale termination bound**: let `Φ : ℕ → Ω → ℝ` be an
`ℱ`-adapted nonnegative process starting at `Φ 0 ≤ a` whose increments are hard-bounded by `M` and
whose large jumps exceeding `β` (`0 < β ≤ M`) have conditional probability at most `γ` while `Φ`
stays strictly positive. If the conditional drift before hitting `0` is at most `-d` with effective
drift `d' := d - M * γ > 0` and `a < d' * m`, then
`P.real {ω | ∀ t ≤ m, 0 < Φ t ω} ≤ m * γ + exp (-(d' * m - a)² / (2 * m * (β + d')²))`. -/
theorem supermartingale_negative_drift_exit_prob_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Φ : ℕ → Ω → ℝ} (hΦ : StronglyAdapted ℱ Φ)
    (hΦ_nonneg : ∀ t ω, 0 ≤ Φ t ω)
    {a : ℝ} (hΦ0 : ∀ ω, Φ 0 ω ≤ a)
    {m : ℕ}
    {d β M γ : ℝ} (hβ : 0 < β) (hβM : β ≤ M) (hγ : 0 ≤ γ)
    (hd' : 0 < d - M * γ) (ha_lt : a < (d - M * γ) * (m : ℝ))
    (hhard : ∀ t < m, ∀ ω, |Φ (t + 1) ω - Φ t ω| ≤ M)
    (hdrift : ∀ t < m, ∀ᵐ ω ∂P,
      (∀ s ≤ t, 0 < Φ s ω) → P[fun ω' ↦ Φ (t + 1) ω' - Φ t ω' | ℱ t] ω ≤ -d)
    (hjump : ∀ t < m, ∀ᵐ ω ∂P,
      (∀ s ≤ t, 0 < Φ s ω) →
        P[Set.indicator {ω' | β < |Φ (t + 1) ω' - Φ t ω'|} (fun _ ↦ (1 : ℝ)) | ℱ t] ω ≤ γ) :
    P.real {ω | ∀ t ≤ m, 0 < Φ t ω} ≤
      (m : ℝ) * γ +
        Real.exp (-((d - M * γ) * (m : ℝ) - a) ^ 2 /
          (2 * (m : ℝ) * (β + (d - M * γ)) ^ 2)) := by
  classical
  set d' : ℝ := d - M * γ
  have hM : 0 ≤ M := hβ.le.trans hβM
  have hβd' : 0 ≤ β + d' := by linarith
  let alive : ℕ → Set Ω := fun t ↦ {ω | ∀ s ≤ t, 0 < Φ s ω}
  have halive_meas : ∀ t, MeasurableSet[ℱ t] (alive t) := fun t ↦ measurableSet_allPos hΦ t
  let badJump : Set Ω := ⋃ t ∈ Finset.range m, (alive t ∩ {ω | β < |Φ (t + 1) ω - Φ t ω|})
  have hbadJump_le : P.real badJump ≤ (m : ℝ) * γ :=
    (measureReal_biUnion_finset_le (μ := P) (Finset.range m) _).trans <|
      (Finset.sum_le_sum fun t ht ↦ by
        have htm : t < m := Finset.mem_range.mp ht
        have hA_meas : MeasurableSet[mΩ] {ω | β < |Φ (t + 1) ω - Φ t ω|} :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp
            (((hΦ (t + 1)).mono (ℱ.le (t + 1))).measurable.sub
              ((hΦ t).mono (ℱ.le t)).measurable))
        exact measureReal_inter_le_of_condExp_le_nonneg (ℱ.le t) (halive_meas t) hA_meas hγ
          (hjump t htm)).trans_eq (by simp)
  let step : ℕ → Ω → ℝ := fun t ω ↦
    if t < m ∧ ω ∈ alive t then clampSym β (Φ (t + 1) ω - Φ t ω) + d' else 0
  have hW_azuma :
      P.real {ω | d' * (m : ℝ) - a ≤ ∑ k ∈ Finset.range m, step k ω} ≤
        Real.exp (-(d' * (m : ℝ) - a) ^ 2 / (2 * (m : ℝ) * (β + d') ^ 2)) := by
    refine measureReal_sum_range_ge_le_exp (ℱ := ℱ) hβd' (sub_nonneg.mpr ha_lt.le) m ?_ ?_ ?_
    · intro t
      by_cases htm : t < m
      · have heq : step t =
            (alive t).indicator (fun ω ↦ clampSym β (Φ (t + 1) ω - Φ t ω) + d') := by
          ext ω; by_cases hmem : ω ∈ alive t <;> simp [step, htm, hmem]
        rw [heq]
        have hdiff : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Φ (t + 1) ω - Φ t ω) :=
          (hΦ (t + 1)).sub ((hΦ t).mono (ℱ.mono (Nat.le_succ t)))
        exact (((continuous_clampSym β).comp_stronglyMeasurable hdiff).add
          stronglyMeasurable_const).indicator (ℱ.mono (Nat.le_succ t) _ (halive_meas t))
      · rw [show step t = 0 from funext fun ω ↦ by simp [step, htm]]
        exact stronglyMeasurable_const
    · intro t ω
      dsimp only [step]
      split_ifs with hcond
      · have htri := abs_add_le (clampSym β (Φ (t + 1) ω - Φ t ω)) d'
        rw [abs_of_pos hd'] at htri
        linarith [abs_clampSym_le hβ.le (Φ (t + 1) ω - Φ t ω)]
      · rw [abs_zero]; exact hβd'
    · intro t
      by_cases htm : t < m
      · let Δ : Ω → ℝ := fun ω ↦ Φ (t + 1) ω - Φ t ω
        have hstep_ind : step t = (alive t).indicator
            ((fun ω ↦ clampSym β (Δ ω)) - (fun _ ↦ -d')) := by
          ext ω; by_cases hmem : ω ∈ alive t <;> simp [step, htm, hmem, Δ]
        rw [hstep_ind]
        have hΔ_meas : StronglyMeasurable[mΩ] Δ :=
          ((hΦ (t + 1)).mono (ℱ.le (t + 1))).sub ((hΦ t).mono (ℱ.le t))
        have hC_int : Integrable (fun ω ↦ clampSym β (Δ ω)) P :=
          Integrable.of_bound
            ((continuous_clampSym β).comp_stronglyMeasurable hΔ_meas).aestronglyMeasurable β
            (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_clampSym_le hβ.le _)
        refine condExp_indicator_le_of_ae_imp (ℱ.le t) (halive_meas t) hC_int
          stronglyMeasurable_const (integrable_const (-d')) ?_
        filter_upwards [ae_condExp_sub_le_of_truncation (m := ℱ t) (P := P) hΔ_meas hβ
          (fun ω ↦ hhard t htm ω), hdrift t htm, hjump t htm] with ω htr hdr hjmp hmem
        have h1 : P[fun ω' ↦ clampSym β (Δ ω') | ℱ t] ω - P[Δ | ℱ t] ω ≤ M * γ :=
          (le_abs_self _).trans (htr.trans (mul_le_mul_of_nonneg_left (hjmp hmem) hM))
        have h2 := hdr hmem
        dsimp only [d']
        linarith
      · rw [show step t = 0 from funext fun ω ↦ by simp [step, htm], condExp_zero]
  have hsubset : alive m ⊆ badJump ∪ {ω | d' * (m : ℝ) - a ≤ ∑ k ∈ Finset.range m, step k ω} := by
    intro ω hω
    by_cases hbad : ω ∈ badJump
    · exact Or.inl hbad
    · right
      have htel : ∀ k ≤ m, ∑ r ∈ Finset.range k, step r ω = Φ k ω - Φ 0 ω + d' * (k : ℝ) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hk_lt_m : k < m := Nat.lt_of_succ_le hk
          have hk_alive : ω ∈ alive k := fun s hsk ↦ hω s (hsk.trans hk_lt_m.le)
          have hno_jump : |Φ (k + 1) ω - Φ k ω| ≤ β := by
            by_contra hgt; push Not at hgt; apply hbad
            simp only [badJump, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
              Set.mem_ofPred_eq]
            exact ⟨k, hk_lt_m, hk_alive, hgt⟩
          rw [Finset.sum_range_succ, ih hk_lt_m.le]
          dsimp only [step]
          split_ifs with hcond
          · rw [clampSym_eq_self hno_jump]; push_cast; ring
          · exact absurd ⟨hk_lt_m, hk_alive⟩ hcond
      simp only [Set.mem_ofPred_eq]
      linarith [htel m le_rfl, hΦ_nonneg m ω, hΦ0 ω]
  exact (measureReal_mono hsubset).trans
    ((measureReal_union_le _ _).trans (add_le_add hbadJump_le hW_azuma))

end NegativeDrift

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def demCoinMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private lemma isProbabilityMeasure_demCoinMeasure : IsProbabilityMeasure demCoinMeasure := by
  dsimp only [demCoinMeasure]
  infer_instance

private def demCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · subst hi; simp
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by by_cases hn : n = 0 <;> simp [hn]

/-- Positive `[Nontrivial]` witness applying `wormald_trajectory_tail_bound_of_bounded` to a
non-degenerate symmetric Rademacher step on `Fin 1` (with `Y 1 true 0 = 1 ≠ -1 = Y 1 false 0`)
around the constant ODE trajectory `y ≡ 0`, obtaining the strictly nontrivial probability bound
`P.real {ω | ∃ t ≤ 1, ∃ i, 1 / 2 < |Y t ω i / 2|} ≤ 2 * Real.exp (-1 / 2)`. -/
private theorem exists_nontrivial_wormald_random_walk_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Y : ℕ → Bool → (Fin 1 → ℝ)),
      IsProbabilityMeasure P ∧
      Y 1 true 0 ≠ Y 1 false 0 ∧
      (∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ Y t ω i)) ∧
      P.real {ω | ∃ t ≤ 1, ∃ i : Fin 1,
        demEnvelope 0 (0 + 0) (0 + 1 / 2) 2 t <
          |Y t ω i / (2 : ℝ) - (0 : ℝ)|} ≤
        2 * (Fintype.card (Fin 1) : ℝ) *
          Real.exp (-((2 : ℝ) * (1 / 2 : ℝ)) ^ 2 /
            (2 * (1 : ℝ) * (1 + 0 + 0 * 1 + 0 + 0) ^ 2)) := by
  have : IsProbabilityMeasure demCoinMeasure := isProbabilityMeasure_demCoinMeasure
  let Y : ℕ → Bool → (Fin 1 → ℝ) := fun t b _ ↦ if t = 0 then 0 else if b then 1 else -1
  have hY : ∀ t i, StronglyMeasurable[demCoinFiltration t] (fun ω ↦ Y t ω i) := fun t i ↦ by
    cases t with
    | zero => exact stronglyMeasurable_const
    | succ k => exact (measurable_of_finite (fun ω ↦ Y (k + 1) ω i)).stronglyMeasurable
  have htrend : ∀ t < 1, ∀ i : Fin 1, ∀ᵐ ω ∂demCoinMeasure,
      (∀ s ≤ t, ∀ j : Fin 1,
        |Y s ω j / (2 : ℝ) - (0 : ℝ)| ≤ demEnvelope 0 (0 + 0) (0 + 1 / 2) 2 s) →
      |demCoinMeasure[fun ω' ↦ Y (t + 1) ω' i - Y t ω' i | demCoinFiltration t] ω - 0| ≤ 0 := by
    intro t ht i
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    change ∀ᵐ ω ∂demCoinMeasure,
      (∀ s ≤ 0, ∀ j : Fin 1,
        |Y s ω j / (2 : ℝ) - (0 : ℝ)| ≤ demEnvelope 0 (0 + 0) (0 + 1 / 2) 2 s) →
      |demCoinMeasure[fun ω' ↦ Y 1 ω' i - Y 0 ω' i | ⊥] ω - 0| ≤ 0
    rw [show demCoinMeasure[fun ω' ↦ Y 1 ω' i - Y 0 ω' i | ⊥] =
        fun _ ↦ ∫ ω', (Y 1 ω' i - Y 0 ω' i) ∂demCoinMeasure by simp [condExp_bot]]
    have hint_zero : ∫ ω', (Y 1 ω' i - Y 0 ω' i) ∂demCoinMeasure = 0 := by
      simp only [Y, ↓reduceIte, one_ne_zero, sub_zero]
      dsimp only [demCoinMeasure]
      rw [integral_bernoulliMeasure]
      norm_num
    rw [hint_zero]
    exact ae_of_all _ fun _ _ ↦ by norm_num
  have hbound : ∀ t < 1, ∀ ω (i : Fin 1), |Y (t + 1) ω i - Y t ω i| ≤ 1 := fun t ht ω _ ↦ by
    obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    cases ω <;> norm_num [Y]
  have htail := wormald_trajectory_tail_bound_of_bounded (P := demCoinMeasure)
    (y := fun _ _ ↦ (0 : ℝ)) (f := fun _ _ _ ↦ (0 : ℝ))
    (n := 2) (N := 1) (L := 0) (r := 1) (B := 0) (δ₀ := 0) (δ₁ := 0) (δ_euler := 0)
    (ε₀ := 1 / 2) (β := 1) hY (by norm_num) le_rfl (by norm_num) le_rfl le_rfl le_rfl le_rfl
    (by norm_num) (by norm_num) (fun _ _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num)
    (fun _ _ _ _ _ _ _ _ ↦ by norm_num) (fun _ _ ↦ by simp [Y])
    (by simp [demEnvelope]; norm_num) htrend hbound
  refine ⟨demCoinMeasure, demCoinFiltration, Y, this, by norm_num [Y], hY, ?_⟩
  simpa only [Nat.cast_ofNat, Nat.cast_one] using htail

/-- Sharpness witness for `supermartingale_negative_drift_exit_prob_le` showing that the strict
negative-drift hypothesis `d > 0` cannot be relaxed to `d = 0`: the constant process `Φ t ≡ 1`
satisfies zero conditional drift (`P[Φ (t + 1) - Φ t | ℱ t] = 0`) and bounded increments, yet
never hits `0`, so `P.real {ω | ∀ t ≤ m, 0 < Φ t ω} = 1` for every `m : ℕ`. -/
private theorem exists_zero_drift_never_hitting_zero_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Φ : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      StronglyAdapted ℱ Φ ∧
      (∀ t ω, 0 ≤ Φ t ω) ∧
      (∀ t ω, |Φ (t + 1) ω - Φ t ω| ≤ 1) ∧
      (∀ t, P[fun ω' ↦ Φ (t + 1) ω' - Φ t ω' | ℱ t] =ᵐ[P] 0) ∧
      (∀ m : ℕ, P.real {ω | ∀ t ≤ m, 0 < Φ t ω} = 1) := by
  have : IsProbabilityMeasure demCoinMeasure := isProbabilityMeasure_demCoinMeasure
  let Φ : ℕ → Bool → ℝ := fun _ _ ↦ 1
  refine ⟨demCoinMeasure, demCoinFiltration, Φ, this,
    fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ by norm_num [Φ], fun _ _ ↦ by norm_num [Φ],
    fun t ↦ by rw [show (fun ω' ↦ Φ (t + 1) ω' - Φ t ω') = 0 from funext fun _ ↦ by simp [Φ],
      condExp_zero],
    fun m ↦ by
      rw [show {ω : Bool | ∀ t ≤ m, 0 < Φ t ω} = Set.univ from Set.ext fun _ ↦ by simp [Φ],
        Measure.real, measure_univ, ENNReal.toReal_one]⟩

end Witnesses

end PaperLib.ProbabilityTheory
