module

public import PaperLib.Analysis.Polynomial.SikkemaCore

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Sikkema's Sharp Constant for Bernstein Polynomial Approximation

This module completes Sikkema's sharp first-modulus theorem for the algebraic Bernstein polynomial
operator on $[0, 1]$ (`Polynomial.sikkemaConst`), combining the foundational modulus, fourth
central moment, Hoeffding tail, and De Casteljau results in
`PaperLib.Analysis.Polynomial.SikkemaCore` with Robbins–Stirling plus Kullback–Leibler geometric
tail majorants for $n \ge 36$, and establishing exact optimality across all $n \ge 1$ via
continuous piecewise-linear witness functions near Sikkema's degree-$6$ extremal node
$x_0 = (5 - \sqrt{6}) / 6$:

- **Robbins–Stirling and Kullback–Leibler tail majorant ($n \ge 36$)**: Robbins' factorial upper
  bound $n! \le \sqrt{2\pi n}\,(n / e)^n \exp\bigl(\frac{1}{12 n}\bigr)$, quadratic Kullback–Leibler
  bound via the mean value theorem, geometric binomial tail majorization, and uniform
  $10$-subinterval certification on $[21 / 100, 1 / 2]$.
- **Sikkema's universal inequality**: `Polynomial.bernsteinStepSum_le_sikkemaConst`,
  `Polynomial.abs_eval_bernsteinOperator_sub_le_sikkema_of_le`, and
  `Polynomial.abs_eval_bernsteinOperator_sub_le_sikkema`.
- **Exact optimality and sharpness witnesses**: `Polynomial.sikkema_sharp_lower`,
  `Polynomial.iSup_bernsteinStepSum_eq_sikkemaConst`, and
  `Polynomial.not_forall_abs_eval_bernsteinOperator_sub_le_of_lt_sikkema`.

## Main declarations

- `Polynomial.bernsteinStepSum_le_sikkemaConst`: $S_n(x) \le \kappa_{\mathrm{Sik}}$ for all
  $n \ge 1$ and $x \in [0, 1]$.
- `Polynomial.abs_eval_bernsteinOperator_sub_le_sikkema_of_le`,
  `Polynomial.abs_eval_bernsteinOperator_sub_le_sikkema`: Sikkema's sharp error bound
  $|B_n(f)(x) - f(x)| \le \kappa_{\mathrm{Sik}}\,\omega(f, 1 / \sqrt{n})$.
- `Polynomial.sikkema_sharp_lower`, `Polynomial.iSup_bernsteinStepSum_eq_sikkemaConst`,
  `Polynomial.not_forall_abs_eval_bernsteinOperator_sub_le_of_lt_sikkema`: exact optimality on
  continuous functions and exact supremum evaluation.
-/

@[expose] public section

namespace Polynomial

open Finset Real
open PaperLib.Polynomial

section RobbinsStirlingAndLargeDegrees

private def expLowerPow4Rat (c : ℚ) : ℚ :=
  let u := c / 4
  (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ^ 4

private noncomputable def expLowerPow4 (c : ℝ) : ℝ :=
  let u := c / 4
  (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ^ 4

private lemma expLowerPow4_ratCast (c : ℚ) : (expLowerPow4Rat c : ℝ) = expLowerPow4 (c : ℝ) := by
  dsimp [expLowerPow4Rat, expLowerPow4]
  push_cast
  rfl

private lemma expLowerPow4_pos {c : ℝ} (hc : 0 ≤ c) : 0 < expLowerPow4 c := by
  dsimp [expLowerPow4]
  positivity

private lemma expLowerPow4_le_exp {c : ℝ} (hc : 0 ≤ c) : expLowerPow4 c ≤ Real.exp c := by
  dsimp [expLowerPow4]
  set u := c / 4
  have hu : 0 ≤ u := by positivity
  have h1 : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    linarith
  calc (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ^ 4
      ≤ (Real.exp u) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
    _ = Real.exp c := by rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; ring

/-- Robbins' upper bound on $n!$ for $n \ge 1$:
$n! \le \sqrt{2 \pi n}\,(n / e)^n\,\exp\bigl(\frac{1}{12 n}\bigr)$. -/
private lemma factorial_le_robbins {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ≤
      Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
        Real.exp (1 / (12 * (n : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have hpos_seq : 0 < Stirling.stirlingSeq (m + 1) := Stirling.stirlingSeq'_pos m
  have htel : ∀ N : ℕ,
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 1 + N)) ≤
        1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 1 + N : ℕ) : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (m + 1 + N)
      have hfrac : (1 : ℝ) / (12 * ((m + 1 + N : ℕ) : ℝ) * (((m + 1 + N : ℕ) : ℝ) + 1)) =
          1 / (12 * ((m + 1 + N : ℕ) : ℝ)) - 1 / (12 * (((m + 1 + N : ℕ) : ℝ) + 1)) := by
        have hp1 : (0 : ℝ) < ((m + 1 + N : ℕ) : ℝ) := by positivity
        have hp2 : (0 : ℝ) < ((m + 1 + N : ℕ) : ℝ) + 1 := by positivity
        field_simp [hp1.ne', hp2.ne']; ring
      rw [hfrac] at hstep
      have hcast : ((m + 1 + N + 1 : ℕ) : ℝ) = ((m + 1 + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [show m + 1 + (N + 1) = m + 1 + N + 1 by omega, hcast]; linarith
  have hlim_seq : Filter.Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (m + 1 + N)))
      Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) := by
    have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat (m + 1))
    have hcomp : (Stirling.stirlingSeq ∘ fun N : ℕ ↦ N + (m + 1)) =
        fun N : ℕ ↦ Stirling.stirlingSeq (m + 1 + N) := by ext N; simp [add_comm]
    rw [hcomp] at h1
    exact (Real.continuousAt_log (by positivity)).tendsto.comp h1
  have hlim_lhs : Filter.Tendsto
      (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (m + 1)) -
        Real.log (Stirling.stirlingSeq (m + 1 + N)))
      Filter.atTop
      (nhds (Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub hlim_seq
  have hlim_inv : Filter.Tendsto (fun N : ℕ ↦ 1 / (12 * ((m + 1 + N : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsub : (fun N : ℕ ↦ 1 / (12 * ((m + 1 + N : ℕ) : ℝ))) =
        (fun k : ℕ ↦ (1 / 12 : ℝ) / (k : ℝ)) ∘ (fun N : ℕ ↦ N + (m + 1)) := by
      ext N; simp only [Function.comp_apply, show m + 1 + N = N + (m + 1) by omega]; ring
    rw [hsub]
    exact (tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)).comp
      (Filter.tendsto_add_atTop_nat (m + 1))
  have hlim_rhs : Filter.Tendsto
      (fun N : ℕ ↦ 1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 1 + N : ℕ) : ℝ)))
      Filter.atTop (nhds (1 / (12 * ((m + 1 : ℕ) : ℝ)) - 0)) :=
    tendsto_const_nhds.sub hlim_inv
  have hlog_le := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall htel)
  rw [sub_zero] at hlog_le
  have hseq_le : Stirling.stirlingSeq (m + 1) ≤
      Real.sqrt Real.pi * Real.exp (1 / (12 * ((m + 1 : ℕ) : ℝ))) := by
    have hexp := Real.exp_le_exp.mpr
      (show Real.log (Stirling.stirlingSeq (m + 1)) ≤
        Real.log (Real.sqrt Real.pi) + 1 / (12 * ((m + 1 : ℕ) : ℝ)) by linarith)
    rwa [Real.exp_log hpos_seq, Real.exp_add, Real.exp_log (by positivity)] at hexp
  have hden_pos :
      0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  rw [Stirling.stirlingSeq, div_le_iff₀ hden_pos] at hseq_le
  have hsq : Real.sqrt Real.pi * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) =
      Real.sqrt (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
  calc (Nat.factorial (m + 1) : ℝ)
      ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * ((m + 1 : ℕ) : ℝ))) *
          (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) :=
        hseq_le
    _ = (Real.sqrt Real.pi * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ))) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) *
          Real.exp (1 / (12 * ((m + 1 : ℕ) : ℝ))) := by ring
    _ = Real.sqrt (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) *
          Real.exp (1 / (12 * ((m + 1 : ℕ) : ℝ))) := by rw [hsq]

private lemma inv_sqrt_two_pi_le : 1 / Real.sqrt (2 * Real.pi) ≤ 2 / 5 := by
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ h2pi_pos]
  have hsq : (1 : ℝ) ≤ (2 / 5 * Real.sqrt (2 * Real.pi)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  nlinarith [show 0 ≤ 2 / 5 * Real.sqrt (2 * Real.pi) by positivity]

private lemma kl_log_le_neg_sq_of_le {x q v : ℝ} (hx0 : 0 < x) (hq1 : q < 1) (hxq : x ≤ q)
    (hv : 0 < v) (hvar : ∀ t ∈ Set.Icc x q, t * (1 - t) ≤ v) :
    q * Real.log (x / q) + (1 - q) * Real.log ((1 - x) / (1 - q)) ≤ -(q - x) ^ 2 / (2 * v) := by
  have hq0 : 0 < q := hx0.trans_le hxq
  have hx1 : x < 1 := hxq.trans_lt hq1
  let ψ : ℝ → ℝ := fun t ↦ q * Real.log t + (1 - q) * Real.log (1 - t) + (q - t) ^ 2 / (2 * v)
  have hψ_deriv : ∀ t ∈ Set.Icc x q,
      HasDerivAt ψ ((q - t) * (1 / (t * (1 - t)) - 1 / v)) t := fun t ht ↦ by
    have ht0 : 0 < t := hx0.trans_le ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hq1)
    have hd1 : HasDerivAt (fun s ↦ q * Real.log s) (q * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul q
    have hd2 : HasDerivAt (fun s ↦ (1 - q) * Real.log (1 - s)) ((1 - q) * (-(1 - t)⁻¹)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
        HasDerivAt.sub (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id t)
      rw [zero_sub] at hsub
      simpa [mul_comm] using ((Real.hasDerivAt_log ht1.ne').comp t hsub).const_mul (1 - q)
    have hd3 : HasDerivAt (fun s ↦ (q - s) ^ 2 / (2 * v)) (-(q - t) / v) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ q - s) (0 - 1) t :=
        HasDerivAt.sub (hasDerivAt_const t q) (hasDerivAt_id t)
      rw [zero_sub] at hsub
      refine ((hsub.pow 2).div_const (2 * v)).congr_deriv ?_
      field_simp [hv.ne']; ring
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    field_simp [ht0.ne', ht1.ne', hv.ne']; ring
  have hmono : MonotoneOn ψ (Set.Icc x q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x q)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hψ_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hmem : t ∈ Set.Icc x q := ⟨ht.1.le, ht.2.le⟩
    rw [(hψ_deriv t hmem).deriv]
    have ht0 : 0 < t := hx0.trans ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr (ht.2.trans hq1)
    have hinv : 1 / v ≤ 1 / (t * (1 - t)) :=
      one_div_le_one_div_of_le (mul_pos ht0 ht1) (hvar t hmem)
    exact mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hinv)
  have hψ_le : ψ x ≤ ψ q := hmono ⟨le_rfl, hxq⟩ ⟨hxq, le_rfl⟩ hxq
  dsimp [ψ] at hψ_le
  rw [Real.log_div hx0.ne' hq0.ne', Real.log_div (sub_pos.mpr hx1).ne' (sub_pos.mpr hq1).ne']
  have h0 : (q - q) ^ 2 / (2 * v) = 0 := by ring
  have hneg_eq : -(q - x) ^ 2 / (2 * v) = -((q - x) ^ 2 / (2 * v)) := neg_div _ _
  rw [h0] at hψ_le
  rw [hneg_eq]
  nlinarith

private lemma eval_bernsteinPolynomial_le_stirling_kl {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {x v : ℝ} (hx0 : 0 < x) (hxq : x ≤ (k : ℝ) / n) (hv : 0 < v)
    (hvar : ∀ t ∈ Set.Icc x ((k : ℝ) / n), t * (1 - t) ≤ v) :
    (bernsteinPolynomial ℝ n k).eval x ≤
      1 / Real.sqrt (2 * Real.pi * n * ((k : ℝ) / n) * (1 - (k : ℝ) / n)) *
        Real.exp (1 / (12 * (n : ℝ)) - (n : ℝ) * ((k : ℝ) / n - x) ^ 2 / (2 * v)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
  set q : ℝ := (k : ℝ) / n
  have hq0 : 0 < q := div_pos hk_pos hn_pos
  have hq1 : q < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hkn)
  have hx1 : x < 1 := hxq.trans_lt hq1
  have h1q : 1 - q = ((n - k : ℕ) : ℝ) / n := by
    dsimp [q]; rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']
  have hfn := factorial_le_robbins (show 1 ≤ n by omega)
  have hfk := Stirling.le_factorial_stirling k
  have hfnk := Stirling.le_factorial_stirling (n - k)
  have hchoose_eq : (n.choose k : ℝ) =
      (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k) : ℝ)) := by
    rw [eq_div_iff (by positivity), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn.le
  have hstirling_den_pos :
      0 < (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) *
        (Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) := by
    positivity
  have hchoose_le : (n.choose k : ℝ) ≤
      1 / Real.sqrt (2 * Real.pi * n * q * (1 - q)) *
        ((1 / q) ^ k * (1 / (1 - q)) ^ (n - k)) * Real.exp (1 / (12 * (n : ℝ))) := by
    rw [hchoose_eq]
    refine (div_le_div₀ (by positivity) hfn hstirling_den_pos
      (mul_le_mul hfk hfnk (by positivity) (by positivity))).trans_eq ?_
    have hexp_cancel : ((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
        (1 / q) ^ k * (1 / (1 - q)) ^ (n - k) := by
      have hn_split : ((n : ℝ) / Real.exp 1) ^ n =
          ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkn.le]
      rw [hn_split, mul_div_mul_comm, ← div_pow, ← div_pow]
      have h1 : ((n : ℝ) / Real.exp 1) / ((k : ℝ) / Real.exp 1) = 1 / q := by
        dsimp [q]; field_simp [hk_pos.ne', hn_pos.ne', (Real.exp_pos 1).ne']
      have h2 : ((n : ℝ) / Real.exp 1) / (((n - k : ℕ) : ℝ) / Real.exp 1) = 1 / (1 - q) := by
        rw [h1q]; field_simp [hnk_pos.ne', hn_pos.ne', (Real.exp_pos 1).ne']
      rw [h1, h2]
    have hsqrt_cancel : Real.sqrt (2 * Real.pi * n) /
        (Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * (n - k : ℕ))) =
        1 / Real.sqrt (2 * Real.pi * n * q * (1 - q)) := by
      have hprod_eq : Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * (n - k : ℕ)) =
          Real.sqrt (2 * Real.pi * n) * Real.sqrt (2 * Real.pi * n * q * (1 - q)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; rw [h1q]; dsimp [q]; field_simp [hn_pos.ne']
      rw [hprod_eq, div_mul_eq_div_div,
        div_self (by positivity : Real.sqrt (2 * Real.pi * n) ≠ 0)]
    calc (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n *
            Real.exp (1 / (12 * (n : ℝ)))) /
          ((Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) *
            (Real.sqrt (2 * Real.pi * (n - k : ℕ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)))
        = (Real.sqrt (2 * Real.pi * n) /
            (Real.sqrt (2 * Real.pi * k) * Real.sqrt (2 * Real.pi * (n - k : ℕ)))) *
          (((n : ℝ) / Real.exp 1) ^ n /
            (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) *
          Real.exp (1 / (12 * (n : ℝ))) := by ring
      _ = _ := by rw [hsqrt_cancel, hexp_cancel]
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  have hpow_kl : (1 / q) ^ k * (1 / (1 - q)) ^ (n - k) * x ^ k * (1 - x) ^ (n - k) ≤
      Real.exp (-(n : ℝ) * (q - x) ^ 2 / (2 * v)) := by
    have hrew : (1 / q) ^ k * (1 / (1 - q)) ^ (n - k) * x ^ k * (1 - x) ^ (n - k) =
        (x / q) ^ k * ((1 - x) / (1 - q)) ^ (n - k) := by
      calc (1 / q) ^ k * (1 / (1 - q)) ^ (n - k) * x ^ k * (1 - x) ^ (n - k)
          = (x * (1 / q)) ^ k * ((1 - x) * (1 / (1 - q))) ^ (n - k) := by
            rw [mul_pow, mul_pow]; ring
        _ = (x / q) ^ k * ((1 - x) / (1 - q)) ^ (n - k) := by ring
    rw [hrew]
    have hkl := mul_le_mul_of_nonneg_left (kl_log_le_neg_sq_of_le hx0 hq1 hxq hv hvar) hn_pos.le
    have hkl_lhs : (n : ℝ) * (q * Real.log (x / q) + (1 - q) * Real.log ((1 - x) / (1 - q))) =
        (k : ℝ) * Real.log (x / q) + ((n - k : ℕ) : ℝ) * Real.log ((1 - x) / (1 - q)) := by
      have hnq : (n : ℝ) * q = k := mul_div_cancel₀ _ hn_pos.ne'
      have hn1q : (n : ℝ) * (1 - q) = ((n - k : ℕ) : ℝ) := by
        rw [h1q, mul_div_cancel₀ _ hn_pos.ne']
      calc (n : ℝ) * (q * Real.log (x / q) + (1 - q) * Real.log ((1 - x) / (1 - q)))
          = ((n : ℝ) * q) * Real.log (x / q) +
              ((n : ℝ) * (1 - q)) * Real.log ((1 - x) / (1 - q)) := by ring
        _ = _ := by rw [hnq, hn1q]
    have hkl_rhs : (n : ℝ) * (-(q - x) ^ 2 / (2 * v)) = -(n : ℝ) * (q - x) ^ 2 / (2 * v) := by
      ring
    rw [hkl_lhs, hkl_rhs] at hkl
    have hexp := Real.exp_le_exp.mpr hkl
    rwa [Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hx0 hq0),
      Real.exp_nat_mul, Real.exp_log (div_pos (sub_pos.mpr hx1) (sub_pos.mpr hq1))] at hexp
  calc (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)
      ≤ (1 / Real.sqrt (2 * Real.pi * n * q * (1 - q)) *
          ((1 / q) ^ k * (1 / (1 - q)) ^ (n - k)) * Real.exp (1 / (12 * (n : ℝ)))) *
          x ^ k * (1 - x) ^ (n - k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hchoose_le (by positivity))
          (by positivity)
    _ = 1 / Real.sqrt (2 * Real.pi * n * q * (1 - q)) * Real.exp (1 / (12 * (n : ℝ))) *
          ((1 / q) ^ k * (1 / (1 - q)) ^ (n - k) * x ^ k * (1 - x) ^ (n - k)) := by ring
    _ ≤ 1 / Real.sqrt (2 * Real.pi * n * q * (1 - q)) *
          Real.exp (1 / (12 * (n : ℝ))) * Real.exp (-(n : ℝ) * (q - x) ^ 2 / (2 * v)) :=
        mul_le_mul_of_nonneg_left hpow_kl (by positivity)
    _ = 1 / Real.sqrt (2 * Real.pi * n * q * (1 - q)) *
          Real.exp (1 / (12 * (n : ℝ)) - (n : ℝ) * (q - x) ^ 2 / (2 * v)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma eval_bernsteinPolynomial_succ_le_ratio {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (bernsteinPolynomial ℝ n (k + 1)).eval x ≤
      (x * (1 - (k : ℝ) / n)) / (((k : ℝ) / n) * (1 - x)) *
        (bernsteinPolynomial ℝ n k).eval x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hx1_pos : 0 < 1 - x := sub_pos.mpr hx1
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  have hchoose_id : (n.choose (k + 1) : ℝ) * (k + 1 : ℕ) = (n.choose k : ℝ) * (n - k : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hchoose_le : (n.choose (k + 1) : ℝ) * (k : ℝ) ≤ (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg _)).trans_eq
      hchoose_id
  have hpow1 : x ^ (k + 1) = x * x ^ k := pow_succ' x k
  have hpow2 : (1 - x) ^ (n - k) = (1 - x) * (1 - x) ^ (n - (k + 1)) := by
    rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
  have h1q : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub (by omega : k ≤ n)]; field_simp [hn_pos.ne']
  have hratio : (x * (1 - (k : ℝ) / n)) / (((k : ℝ) / n) * (1 - x)) =
      (x * ((n - k : ℕ) : ℝ)) / ((k : ℝ) * (1 - x)) := by
    rw [h1q]; field_simp [hn_pos.ne', hk_pos.ne', hx1_pos.ne']
  rw [hratio, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hk_pos hx1_pos), hpow1, hpow2]
  calc (n.choose (k + 1) : ℝ) * (x * x ^ k) * (1 - x) ^ (n - (k + 1)) * ((k : ℝ) * (1 - x))
      = ((n.choose (k + 1) : ℝ) * k) * (x * x ^ k * ((1 - x) * (1 - x) ^ (n - (k + 1)))) := by ring
    _ ≤ ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) *
          (x * x ^ k * ((1 - x) * (1 - x) ^ (n - (k + 1)))) :=
        mul_le_mul_of_nonneg_right hchoose_le (by positivity)
    _ = x * ((n - k : ℕ) : ℝ) * ((n.choose k : ℝ) * x ^ k * ((1 - x) * (1 - x) ^ (n - (k + 1)))) :=
        by ring

private lemma sum_Icc_upper_bernstein_le_geometric {n k₀ : ℕ} (hk0 : 1 ≤ k₀) (hkn : k₀ ≤ n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hqx : x < (k₀ : ℝ) / n) :
    ∑ k ∈ Icc k₀ n, (bernsteinPolynomial ℝ n k).eval x ≤
      (((k₀ : ℝ) / n) * (1 - x)) / ((k₀ : ℝ) / n - x) *
        (bernsteinPolynomial ℝ n k₀).eval x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set q₀ : ℝ := (k₀ : ℝ) / n
  have hq0_pos : 0 < q₀ := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
  have hx1_pos : 0 < 1 - x := sub_pos.mpr hx1
  set r : ℝ := (x * (1 - q₀)) / (q₀ * (1 - x))
  have h1q0 : 0 ≤ 1 - q₀ := sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hkn))
  have hr_nonneg : 0 ≤ r := div_nonneg (mul_nonneg hx0 h1q0) (mul_pos hq0_pos hx1_pos).le
  have hr_lt : r < 1 := by
    dsimp [r]; rw [div_lt_one (mul_pos hq0_pos hx1_pos)]; nlinarith
  have hgeom : ∀ j : ℕ, k₀ + j ≤ n →
      (bernsteinPolynomial ℝ n (k₀ + j)).eval x ≤
        r ^ j * (bernsteinPolynomial ℝ n k₀).eval x := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hstep := eval_bernsteinPolynomial_succ_le_ratio (k := k₀ + j) (by omega)
        (by omega) hx0 hx1
      have hqj_ge : q₀ ≤ ((k₀ + j : ℕ) : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right k₀ j) hn_pos.le
      have hqj_pos : 0 < ((k₀ + j : ℕ) : ℝ) / n := lt_of_lt_of_le hq0_pos hqj_ge
      have hrat_le : (x * (1 - ((k₀ + j : ℕ) : ℝ) / n)) / ((((k₀ + j : ℕ) : ℝ) / n) * (1 - x)) ≤
          r := by
        dsimp [r]
        rw [div_le_div_iff₀ (mul_pos hqj_pos hx1_pos) (mul_pos hq0_pos hx1_pos)]
        have hsub_le : 1 - ((k₀ + j : ℕ) : ℝ) / n ≤ 1 - q₀ := sub_le_sub_left hqj_ge 1
        have h1 : x * (1 - ((k₀ + j : ℕ) : ℝ) / n) * (q₀ * (1 - x)) ≤
            x * (1 - q₀) * (q₀ * (1 - x)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le hx0) (by positivity)
        have h2 : x * (1 - q₀) * (q₀ * (1 - x)) ≤
            x * (1 - q₀) * (((k₀ + j : ℕ) : ℝ) / n * (1 - x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqj_ge hx1_pos.le)
            (mul_nonneg hx0 h1q0)
        exact h1.trans h2
      rw [show k₀ + (j + 1) = (k₀ + j) + 1 by omega, pow_succ']
      have hbj_nn : 0 ≤ (bernsteinPolynomial ℝ n (k₀ + j)).eval x :=
        bernstein_nonneg (n := n) (ν := k₀ + j) (x := ⟨x, hx0, hx1.le⟩)
      calc (bernsteinPolynomial ℝ n ((k₀ + j) + 1)).eval x
          ≤ r * (bernsteinPolynomial ℝ n (k₀ + j)).eval x :=
            hstep.trans (mul_le_mul_of_nonneg_right hrat_le hbj_nn)
        _ ≤ r * (r ^ j * (bernsteinPolynomial ℝ n k₀).eval x) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hr_nonneg
        _ = r * r ^ j * (bernsteinPolynomial ℝ n k₀).eval x := by ring
  have hsum_bij : ∑ k ∈ Icc k₀ n, (bernsteinPolynomial ℝ n k).eval x =
      ∑ j ∈ range (n - k₀ + 1), (bernsteinPolynomial ℝ n (k₀ + j)).eval x := by
    refine Finset.sum_bij (fun k _ ↦ k - k₀)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun j hj ↦ ⟨k₀ + j, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
        by have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel_left k₀ j⟩) fun k hk ↦ ?_
    rw [Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1]
  rw [hsum_bij]
  have hsum_geom : ∑ j ∈ range (n - k₀ + 1), r ^ j ≤ 1 / (1 - r) := by
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    rw [le_div_iff₀ h1r_pos]
    have hid : (∑ j ∈ range (n - k₀ + 1), r ^ j) * (1 - r) = 1 - r ^ (n - k₀ + 1) := by
      have h := mul_neg_geom_sum r (n - k₀ + 1)
      linarith
    rw [hid]
    linarith [pow_nonneg hr_nonneg (n - k₀ + 1)]
  have h1r_eq : 1 / (1 - r) = (q₀ * (1 - x)) / (q₀ - x) := by
    have hq_sub : 0 < q₀ - x := sub_pos.mpr hqx
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    rw [div_eq_div_iff h1r_pos.ne' hq_sub.ne']
    have hr_mul : r * (q₀ * (1 - x)) = x * (1 - q₀) :=
      div_mul_cancel₀ _ (mul_pos hq0_pos hx1_pos).ne'
    calc 1 * (q₀ - x) = (q₀ * (1 - x) - x * (1 - q₀)) := by ring
      _ = q₀ * (1 - x) - r * (q₀ * (1 - x)) := by rw [hr_mul]
      _ = q₀ * (1 - x) * (1 - r) := by ring
  have hb0_nn : 0 ≤ (bernsteinPolynomial ℝ n k₀).eval x :=
    bernstein_nonneg (n := n) (ν := k₀) (x := ⟨x, hx0, hx1.le⟩)
  calc ∑ j ∈ range (n - k₀ + 1), (bernsteinPolynomial ℝ n (k₀ + j)).eval x
      ≤ ∑ j ∈ range (n - k₀ + 1), r ^ j * (bernsteinPolynomial ℝ n k₀).eval x :=
        Finset.sum_le_sum fun j hj ↦ hgeom j (by have := Finset.mem_range.mp hj; omega)
    _ = (∑ j ∈ range (n - k₀ + 1), r ^ j) * (bernsteinPolynomial ℝ n k₀).eval x := by
        rw [Finset.sum_mul]
    _ ≤ (1 / (1 - r)) * (bernsteinPolynomial ℝ n k₀).eval x :=
        mul_le_mul_of_nonneg_right hsum_geom hb0_nn
    _ = ((q₀ * (1 - x)) / (q₀ - x)) * (bernsteinPolynomial ℝ n k₀).eval x := by rw [h1r_eq]

private lemma upper_tail_one_le_of_ge_36 {n : ℕ} (hn : 36 ≤ n) {y y_hi v : ℝ}
    (hy0 : 0 < y) (hy_hi : y ≤ y_hi) (hy_top : y_hi + 7 / 36 < 1) (hv : 0 < v)
    (hvar : ∀ t, y ≤ t → t < 1 → t * (1 - t) ≤ v) :
    ∑ k ∈ (range (n + 1)).filter (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * ((k : ℝ) / n - y)),
        (bernsteinPolynomial ℝ n k).eval y ≤
      (1 - y) * (2 / 5) * Real.sqrt ((y_hi + 7 / 36) / (1 - (y_hi + 7 / 36))) *
        Real.exp (1 / 432 - 1 / (2 * v)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsn_ge6 : (6 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hy1 : y < 1 := by linarith
  let k₀ : ℕ := ⌊(n : ℝ) * y + Real.sqrt n⌋₊ + 1
  have hk0_pos : 1 ≤ k₀ := Nat.le_add_left 1 _
  have hk0_gt : (n : ℝ) * y + Real.sqrt n < k₀ := by
    dsimp [k₀]; push_cast; exact Nat.lt_floor_add_one _
  have hk0_le_real : (k₀ : ℝ) ≤ (n : ℝ) * y + Real.sqrt n + 1 := by
    dsimp [k₀]; push_cast
    have hfl : (⌊(n : ℝ) * y + Real.sqrt n⌋₊ : ℝ) ≤ (n : ℝ) * y + Real.sqrt n :=
      Nat.floor_le (by positivity)
    linarith
  have hq0_gt : y + 1 / Real.sqrt n < (k₀ : ℝ) / n := by
    rw [lt_div_iff₀ hn_pos]
    have hsn_sq : (n : ℝ) * (1 / Real.sqrt n) = Real.sqrt n := by
      field_simp [hsn_pos.ne']; exact (Real.sq_sqrt hn_pos.le).symm
    nlinarith
  have hq0_le_hi : (k₀ : ℝ) / n ≤ y_hi + 7 / 36 := by
    have h1 : (k₀ : ℝ) / n ≤ y + 1 / Real.sqrt n + 1 / (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have hsn_sq : (1 / Real.sqrt n) * (n : ℝ) = Real.sqrt n := by
        field_simp [hsn_pos.ne']; exact (Real.sq_sqrt hn_pos.le).symm
      have hn_inv : (1 / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel hn_pos.ne'
      nlinarith
    have hinv_sn : 1 / Real.sqrt n ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hsn_ge6
    have hinv_n : 1 / (n : ℝ) ≤ 1 / 36 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
    linarith
  have hq0_lt1 : (k₀ : ℝ) / n < 1 := hq0_le_hi.trans_lt hy_top
  have hk0_lt_n : k₀ < n := by
    have h := (div_lt_one hn_pos).mp hq0_lt1
    exact_mod_cast h
  have hfilt_sub : (range (n + 1)).filter
        (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * ((k : ℝ) / n - y)) ⊆ Icc k₀ n := fun k hk ↦ by
    rcases Finset.mem_filter.mp hk with ⟨hkr, hk2⟩
    refine Finset.mem_Icc.mpr ⟨?_, Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)⟩
    have hmul := mul_lt_mul_of_pos_left hk2 hsn_pos
    have hsn_eq : Real.sqrt n * (Real.sqrt n * ((k : ℝ) / n - y)) = (k : ℝ) - (n : ℝ) * y := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    rw [mul_one, hsn_eq] at hmul
    have hk_gt : (n : ℝ) * y + Real.sqrt n < k := by linarith
    have hk_ge_fl : ⌊(n : ℝ) * y + Real.sqrt n⌋₊ < k := (Nat.floor_lt (by positivity)).mpr hk_gt
    dsimp [k₀]; omega
  have hsum_le_icc : ∑ k ∈ (range (n + 1)).filter
        (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * ((k : ℝ) / n - y)),
        (bernsteinPolynomial ℝ n k).eval y ≤
      ∑ k ∈ Icc k₀ n, (bernsteinPolynomial ℝ n k).eval y :=
    Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun k _ _ ↦
      bernstein_nonneg (n := n) (ν := k) (x := ⟨y, hy0.le, hy1.le⟩)
  have hgeom := sum_Icc_upper_bernstein_le_geometric hk0_pos hk0_lt_n.le hy0.le hy1
    (by linarith [one_div_pos.mpr hsn_pos])
  have hstirl := eval_bernsteinPolynomial_le_stirling_kl hk0_pos hk0_lt_n hy0
    (by linarith [one_div_pos.mpr hsn_pos]) hv
    (fun t ht ↦ hvar t ht.1 (ht.2.trans_lt hq0_lt1))
  set q₀ : ℝ := (k₀ : ℝ) / n
  have hq0_pos : 0 < q₀ := by linarith [one_div_pos.mpr hsn_pos]
  have h1q0_pos : 0 < 1 - q₀ := sub_pos.mpr hq0_lt1
  have hsub_gt : 1 / Real.sqrt n < q₀ - y := by linarith [hq0_gt]
  have hsub_pos : 0 < q₀ - y := (one_div_pos.mpr hsn_pos).trans hsub_gt
  have hpref : (q₀ * (1 - y)) / (q₀ - y) *
      (1 / Real.sqrt (2 * Real.pi * n * q₀ * (1 - q₀))) ≤
      (1 - y) * (2 / 5) * Real.sqrt ((y_hi + 7 / 36) / (1 - (y_hi + 7 / 36))) := by
    have hdiv_le : (q₀ * (1 - y)) / (q₀ - y) ≤ Real.sqrt n * q₀ * (1 - y) := by
      have h1 : 1 / (q₀ - y) ≤ Real.sqrt n := by
        rw [div_le_iff₀ hsub_pos, ← div_le_iff₀' hsn_pos]
        exact hsub_gt.le
      calc (q₀ * (1 - y)) / (q₀ - y) = (1 / (q₀ - y)) * (q₀ * (1 - y)) := by ring
        _ ≤ Real.sqrt n * (q₀ * (1 - y)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Real.sqrt n * q₀ * (1 - y) := by ring
    have hrad_eq : Real.sqrt n * q₀ / Real.sqrt (2 * Real.pi * n * q₀ * (1 - q₀)) =
        (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (q₀ / (1 - q₀)) := by
      have h1 : Real.sqrt (2 * Real.pi * n * q₀ * (1 - q₀)) =
          Real.sqrt (2 * Real.pi) * Real.sqrt n * Real.sqrt q₀ * Real.sqrt (1 - q₀) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity)]
      rw [h1, Real.sqrt_div hq0_pos.le, div_mul_div_comm, one_mul,
        div_eq_div_iff (by positivity) (by positivity)]
      have hq_sq : Real.sqrt q₀ * Real.sqrt q₀ = q₀ := Real.mul_self_sqrt hq0_pos.le
      calc Real.sqrt n * q₀ * (Real.sqrt (2 * Real.pi) * Real.sqrt (1 - q₀))
          = (Real.sqrt q₀ * Real.sqrt q₀) *
              (Real.sqrt n * Real.sqrt (2 * Real.pi) * Real.sqrt (1 - q₀)) := by rw [hq_sq]; ring
        _ = Real.sqrt q₀ *
              (Real.sqrt (2 * Real.pi) * Real.sqrt n * Real.sqrt q₀ * Real.sqrt (1 - q₀)) := by
            ring
    have hratio_mono : q₀ / (1 - q₀) ≤ (y_hi + 7 / 36) / (1 - (y_hi + 7 / 36)) := by
      rw [div_le_div_iff₀ h1q0_pos (by linarith)]
      nlinarith [hq0_le_hi]
    have hsqrt_mono : Real.sqrt (q₀ / (1 - q₀)) ≤
        Real.sqrt ((y_hi + 7 / 36) / (1 - (y_hi + 7 / 36))) := Real.sqrt_le_sqrt hratio_mono
    calc (q₀ * (1 - y)) / (q₀ - y) * (1 / Real.sqrt (2 * Real.pi * n * q₀ * (1 - q₀)))
        ≤ (Real.sqrt n * q₀ * (1 - y)) * (1 / Real.sqrt (2 * Real.pi * n * q₀ * (1 - q₀))) :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = (1 - y) * (Real.sqrt n * q₀ / Real.sqrt (2 * Real.pi * n * q₀ * (1 - q₀))) := by ring
      _ = (1 - y) * ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (q₀ / (1 - q₀))) := by rw [hrad_eq]
      _ ≤ (1 - y) * ((2 / 5) * Real.sqrt ((y_hi + 7 / 36) / (1 - (y_hi + 7 / 36)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul inv_sqrt_two_pi_le hsqrt_mono (by positivity) (by positivity))
            (by linarith)
      _ = (1 - y) * (2 / 5) * Real.sqrt ((y_hi + 7 / 36) / (1 - (y_hi + 7 / 36))) := by ring
  have hexp_le : Real.exp (1 / (12 * (n : ℝ)) - (n : ℝ) * (q₀ - y) ^ 2 / (2 * v)) ≤
      Real.exp (1 / 432 - 1 / (2 * v)) := by
    refine Real.exp_le_exp.mpr ?_
    have h12n : 1 / (12 * (n : ℝ)) ≤ 1 / 432 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have : (36 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
    have hnq_ge1 : 1 ≤ (n : ℝ) * (q₀ - y) ^ 2 := by
      have hsq_ge : (1 / Real.sqrt n) ^ 2 ≤ (q₀ - y) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsub_gt.le 2
      have h1 : (n : ℝ) * (1 / Real.sqrt n) ^ 2 = 1 := by
        rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, mul_one_div_cancel hn_pos.ne']
      nlinarith
    have hdiv_ge : 1 / (2 * v) ≤ (n : ℝ) * (q₀ - y) ^ 2 / (2 * v) :=
      div_le_div_of_nonneg_right hnq_ge1 (by positivity)
    linarith
  have hcoef_nn : 0 ≤ (q₀ * (1 - y)) / (q₀ - y) :=
    div_nonneg (mul_nonneg hq0_pos.le (by linarith)) hsub_pos.le
  calc ∑ k ∈ (range (n + 1)).filter (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * ((k : ℝ) / n - y)),
          (bernsteinPolynomial ℝ n k).eval y
      ≤ ((q₀ * (1 - y)) / (q₀ - y)) * (bernsteinPolynomial ℝ n k₀).eval y :=
        hsum_le_icc.trans hgeom
    _ ≤ ((q₀ * (1 - y)) / (q₀ - y)) *
          (1 / Real.sqrt (2 * Real.pi * n * q₀ * (1 - q₀)) *
            Real.exp (1 / (12 * (n : ℝ)) - (n : ℝ) * (q₀ - y) ^ 2 / (2 * v))) :=
        mul_le_mul_of_nonneg_left hstirl hcoef_nn
    _ = ((q₀ * (1 - y)) / (q₀ - y) * (1 / Real.sqrt (2 * Real.pi * n * q₀ * (1 - q₀)))) *
          Real.exp (1 / (12 * (n : ℝ)) - (n : ℝ) * (q₀ - y) ^ 2 / (2 * v)) := by ring
    _ ≤ ((1 - y) * (2 / 5) * Real.sqrt ((y_hi + 7 / 36) / (1 - (y_hi + 7 / 36)))) *
          Real.exp (1 / 432 - 1 / (2 * v)) :=
        mul_le_mul hpref hexp_le (by positivity)
          (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Real.sqrt_nonneg _))

private lemma lower_tail_eq_upper_tail_one_sub (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ (range (n + 1)).filter (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * (x - (k : ℝ) / n)),
        (bernsteinPolynomial ℝ n k).eval x =
      ∑ j ∈ (range (n + 1)).filter
          (fun (j : ℕ) ↦ (1 : ℝ) < Real.sqrt n * ((j : ℝ) / n - (1 - x))),
        (bernsteinPolynomial ℝ n j).eval (1 - x) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, hk2⟩
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    have hrew : ((n - k : ℕ) : ℝ) / n - (1 - x) = x - (k : ℝ) / n := by
      rw [Nat.cast_sub hkn]; field_simp [hn_pos.ne']; ring
    rwa [hrew]
  · intro k₁ hk₁ k₂ hk₂ h
    have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1)
    have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1)
    omega
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjr, hj2⟩
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr)
    refine ⟨n - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    have hrew : x - ((n - j : ℕ) : ℝ) / n = (j : ℝ) / n - (1 - x) := by
      rw [Nat.cast_sub hjn]; field_simp [hn_pos.ne']; ring
    rwa [hrew]
  · intro k hk
    have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X,
      Nat.choose_symm hkn, Nat.sub_sub_self hkn]
    ring

private def sikkemaLargeSu : List ℕ := [88, 93, 99, 105, 111, 118, 125, 133, 142, 151]

private def sikkemaLargeSl : List ℕ := [796, 464, 355, 296, 257, 229, 207, 190, 175, 162]

private def checkLargeBin (j : ℕ) : Bool :=
  let a : ℚ := 21 / 100 + 29 / 1000 * j
  let b : ℚ := 21 / 100 + 29 / 1000 * (j + 1)
  let qu : ℚ := b + 7 / 36
  let ql : ℚ := (1 - a) + 7 / 36
  let su : ℚ := (sikkemaLargeSu.getD j 0 : ℚ) / 100
  let sl : ℚ := (sikkemaLargeSl.getD j 0 : ℚ) / 100
  let cu : ℚ := 863 / 432
  let cl : ℚ := 1 / (2 * b * (1 - b)) - 1 / 432
  decide (qu / (1 - qu) ≤ su ^ 2) &&
    decide (ql / (1 - ql) ≤ sl ^ 2) &&
    decide (1 + (1 - a) * (2 / 5) * su / expLowerPow4Rat cu +
      b * (2 / 5) * sl / expLowerPow4Rat cl + 1 / 1000 ≤ 6355 / 5832)

private lemma checkLargeBin_all : (∀ j ∈ List.range 10, checkLargeBin j = true) := by
  decide +kernel

private lemma sikkemaLargeCert_real {j : ℕ} (hj : j < 10) :
    let a : ℝ := 21 / 100 + 29 / 1000 * (j : ℝ)
    let b : ℝ := 21 / 100 + 29 / 1000 * ((j : ℝ) + 1)
    let su : ℝ := (sikkemaLargeSu.getD j 0 : ℝ) / 100
    let sl : ℝ := (sikkemaLargeSl.getD j 0 : ℝ) / 100
    let cl : ℝ := 1 / (2 * b * (1 - b)) - 1 / 432
    (b + 7 / 36) / (1 - (b + 7 / 36)) ≤ su ^ 2 ∧
      ((1 - a) + 7 / 36) / (1 - ((1 - a) + 7 / 36)) ≤ sl ^ 2 ∧
      1 + (1 - a) * (2 / 5) * su / expLowerPow4 (863 / 432) +
        b * (2 / 5) * sl / expLowerPow4 cl + 1 / 1000 ≤ 6355 / 5832 := by
  have hcert := checkLargeBin_all j (List.mem_range.mpr hj)
  simp only [checkLargeBin, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcert
  have r1 := Rat.cast_le (K := ℝ).mpr h1
  have r2 := Rat.cast_le (K := ℝ).mpr h2
  have r3 := Rat.cast_le (K := ℝ).mpr h3
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_pow, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_natCast, expLowerPow4_ratCast] at r1 r2 r3
  exact ⟨r1, r2, r3⟩

/-- For every $n \ge 36$ and $x \in [21 / 100, 1 / 2]$, $S_n(x) \le \kappa_{\mathrm{Sik}}$. -/
theorem bernsteinStepSum_le_sikkemaConst_of_ge_36 {n : ℕ} (hn : 36 ≤ n) {x : ℝ}
    (hxL : 21 / 100 ≤ x) (hxH : x ≤ 1 / 2) :
    bernsteinStepSum n x ≤ sikkemaConst := by
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set u : ℝ := (x - 21 / 100) * 1000 / 29
  have hu0 : 0 ≤ u := by positivity
  have hu10 : u ≤ 10 := by dsimp [u]; linarith
  let j : ℕ := min ⌊u⌋₊ 9
  have hj_lt : j < 10 := by omega
  obtain ⟨hsu_r, hsl_r, hsum_real⟩ := sikkemaLargeCert_real hj_lt
  set a : ℝ := 21 / 100 + 29 / 1000 * (j : ℝ)
  set b : ℝ := 21 / 100 + 29 / 1000 * ((j : ℝ) + 1)
  set su : ℝ := (sikkemaLargeSu.getD j 0 : ℝ) / 100
  set sl : ℝ := (sikkemaLargeSl.getD j 0 : ℝ) / 100
  set cl : ℝ := 1 / (2 * b * (1 - b)) - 1 / 432
  have hxa : a ≤ x := by
    have hj_le_u : (j : ℝ) ≤ u := by
      dsimp [j]
      rcases le_total ⌊u⌋₊ 9 with hle | hge
      · rw [min_eq_left hle]; exact Nat.floor_le hu0
      · rw [min_eq_right hge]
        exact (show (9 : ℝ) ≤ ⌊u⌋₊ by exact_mod_cast hge).trans (Nat.floor_le hu0)
    dsimp [a, u] at hj_le_u ⊢; linarith
  have hxb : x ≤ b := by
    have hu_le_j1 : u ≤ (j : ℝ) + 1 := by
      dsimp [j]
      rcases lt_or_ge ⌊u⌋₊ 9 with hlt | hge
      · rw [min_eq_left hlt.le]; exact (Nat.lt_floor_add_one u).le
      · rw [min_eq_right hge]; norm_num; exact hu10
    dsimp [b, u] at hu_le_j1 ⊢; linarith
  have ha_ge : 21 / 100 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hb_le : b ≤ 1 / 2 := by
    have hj9 : (j : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ hj_lt
    dsimp [b]; linarith
  have hsu_nn : 0 ≤ su := by dsimp [su]; positivity
  have hsl_nn : 0 ≤ sl := by dsimp [sl]; positivity
  have hupper := upper_tail_one_le_of_ge_36 hn (by linarith) hxb (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 4) (fun t _ _ ↦ by nlinarith [sq_nonneg (t - 1 / 2)])
  have hsu_real : Real.sqrt ((b + 7 / 36) / (1 - (b + 7 / 36))) ≤ su := by
    rw [← Real.sqrt_sq hsu_nn]; exact Real.sqrt_le_sqrt hsu_r
  have hexp_u : Real.exp (1 / 432 - 1 / (2 * (1 / 4 : ℝ))) ≤ 1 / expLowerPow4 (863 / 432) := by
    rw [show (1 / 432 - 1 / (2 * (1 / 4 : ℝ))) = -(863 / 432 : ℝ) by norm_num, Real.exp_neg,
      one_div]
    exact inv_anti₀ (expLowerPow4_pos (by norm_num)) (expLowerPow4_le_exp (by norm_num))
  have hexp_u_pos : 0 ≤ 1 / expLowerPow4 (863 / 432) :=
    (one_div_pos.mpr (expLowerPow4_pos (by norm_num))).le
  have hupper_bd : ∑ k ∈ (range (n + 1)).filter
        (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * ((k : ℝ) / n - x)),
        (bernsteinPolynomial ℝ n k).eval x ≤
      (1 - a) * (2 / 5) * su / expLowerPow4 (863 / 432) := by
    calc _ ≤ (1 - x) * (2 / 5) * Real.sqrt ((b + 7 / 36) / (1 - (b + 7 / 36))) *
              Real.exp (1 / 432 - 1 / (2 * (1 / 4 : ℝ))) := hupper
      _ ≤ (1 - a) * (2 / 5) * su * (1 / expLowerPow4 (863 / 432)) := by
          refine mul_le_mul ?_ hexp_u (by positivity) (by nlinarith)
          refine mul_le_mul ?_ hsu_real (by positivity) (by linarith)
          linarith
      _ = _ := by ring
  let v_l : ℝ := b * (1 - b)
  have hvl_pos : 0 < v_l := mul_pos (by linarith) (by linarith)
  have hlower_raw := upper_tail_one_le_of_ge_36 hn (y := 1 - x) (y_hi := 1 - a)
    (v := v_l) (by linarith) (by linarith) (by linarith) hvl_pos fun t ht _ ↦ by
      have ht_ge : 1 - b ≤ t := by linarith
      dsimp [v_l]; nlinarith
  have hsl_real : Real.sqrt (((1 - a) + 7 / 36) / (1 - ((1 - a) + 7 / 36))) ≤ sl := by
    rw [← Real.sqrt_sq hsl_nn]; exact Real.sqrt_le_sqrt hsl_r
  have hcl_nn : 0 ≤ cl := by
    have hvl_le : v_l ≤ 1 / 4 := by dsimp [v_l]; nlinarith [sq_nonneg (b - 1 / 2)]
    have hinv_ge : (2 : ℝ) ≤ 1 / (2 * v_l) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hcl_eq : cl = 1 / (2 * v_l) - 1 / 432 := by dsimp [cl, v_l]; ring
    linarith
  have hexp_l : Real.exp (1 / 432 - 1 / (2 * v_l)) ≤ 1 / expLowerPow4 cl := by
    have hc_eq : 1 / 432 - 1 / (2 * v_l) = -cl := by dsimp [cl, v_l]; ring
    rw [hc_eq, Real.exp_neg, one_div]
    exact inv_anti₀ (expLowerPow4_pos hcl_nn) (expLowerPow4_le_exp hcl_nn)
  have hlower_bd : ∑ k ∈ (range (n + 1)).filter
        (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * (x - (k : ℝ) / n)),
        (bernsteinPolynomial ℝ n k).eval x ≤
      b * (2 / 5) * sl / expLowerPow4 cl := by
    rw [lower_tail_eq_upper_tail_one_sub n (by omega) x]
    calc _ ≤ (1 - (1 - x)) * (2 / 5) *
              Real.sqrt (((1 - a) + 7 / 36) / (1 - ((1 - a) + 7 / 36))) *
              Real.exp (1 / 432 - 1 / (2 * v_l)) := hlower_raw
      _ ≤ b * (2 / 5) * sl * (1 / expLowerPow4 cl) := by
          rw [sub_sub_cancel]
          refine mul_le_mul ?_ hexp_l (by positivity) (by positivity)
          refine mul_le_mul ?_ hsl_real (by positivity) (by linarith)
          linarith
      _ = _ := by ring
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hb_nn_at : ∀ k : ℕ, 0 ≤ (bernsteinPolynomial ℝ n k).eval x := fun k ↦
    bernstein_nonneg (n := n) (ν := k) (x := ⟨x, hx_mem⟩)
  have ht1_le : bernsteinTailSum n 1 x ≤
      (1 - a) * (2 / 5) * su / expLowerPow4 (863 / 432) +
        b * (2 / 5) * sl / expLowerPow4 cl := by
    let Fu := (range (n + 1)).filter (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * ((k : ℝ) / n - x))
    let Fl := (range (n + 1)).filter (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * (x - (k : ℝ) / n))
    have hsub : (range (n + 1)).filter (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * |x - (k : ℝ) / n|) ⊆
        Fu ∪ Fl := fun k hk ↦ by
      rcases Finset.mem_filter.mp hk with ⟨hkr, hk2⟩
      rw [Finset.mem_union]
      rcases lt_abs.mp ((div_lt_iff₀' hsn_pos).mpr hk2) with h1 | h2
      · right
        exact Finset.mem_filter.mpr ⟨hkr, (div_lt_iff₀' hsn_pos).mp h1⟩
      · left
        refine Finset.mem_filter.mpr ⟨hkr, (div_lt_iff₀' hsn_pos).mp ?_⟩
        linarith
    have hunion : ∑ k ∈ Fu ∪ Fl, (bernsteinPolynomial ℝ n k).eval x ≤
        (∑ k ∈ Fu, (bernsteinPolynomial ℝ n k).eval x) +
          ∑ k ∈ Fl, (bernsteinPolynomial ℝ n k).eval x := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ k ∈ Fu ∩ Fl, (bernsteinPolynomial ℝ n k).eval x :=
        Finset.sum_nonneg fun k _ ↦ hb_nn_at k
      linarith
    have hle1 : bernsteinTailSum n 1 x ≤ ∑ k ∈ Fu ∪ Fl, (bernsteinPolynomial ℝ n k).eval x := by
      rw [bernsteinTailSum_def, Nat.cast_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hb_nn_at k
    linarith [hle1.trans hunion]
  have hlay := bernsteinStepSum_le_one_add_sum_tail (by omega : 1 ≤ n) hx_mem
  have hsplit : ∑ m ∈ Ico 1 n, bernsteinTailSum n m x =
      bernsteinTailSum n 1 x + ∑ m ∈ Ico 2 n, bernsteinTailSum n m x := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) (by omega : 2 ≤ n),
      Nat.Ico_succ_singleton, Finset.sum_singleton]
  have ht2 := sum_Ico_two_bernsteinTailSum_le (by omega : 1 ≤ n) hx_mem
  linarith [rational_lt_sikkemaConst]

end RobbinsStirlingAndLargeDegrees

section SikkemaUniversalAndOptimality

/-- Pointwise Bernstein error bound in terms of `bernsteinStepSum` and `modulusOnIcc`: for every
$n \ge 1$, every $f : \mathbb{R} \to \mathbb{R}$ with $|f|$ bounded above on $[0, 1]$, and every
$x \in [0, 1]$,
$|(B_n f)(x) - f(x)| \le S_n(x)\,\omega(f, 1 / \sqrt{n})$. -/
theorem abs_eval_bernsteinOperator_sub_le_bernsteinStepSum {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hbdd : BddAbove (Set.image (fun u ↦ |f u|) (Set.Icc 0 1))) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinOperator n f).eval x - f x| ≤
      bernsteinStepSum n x * modulusOnIcc f (1 / Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hδ_pos : 0 < 1 / Real.sqrt n := one_div_pos.mpr hsn_pos
  have hfx_eq : f x = ∑ k ∈ range (n + 1), f x * (bernsteinPolynomial ℝ n k).eval x := by
    rw [← Finset.mul_sum, ← eval_finsetSum, bernsteinPolynomial.sum, eval_one, mul_one]
  have heval : (bernsteinOperator n f).eval x - f x =
      ∑ k ∈ range (n + 1), (f ((k : ℝ) / n) - f x) * (bernsteinPolynomial ℝ n k).eval x := by
    symm
    calc ∑ k ∈ range (n + 1), (f ((k : ℝ) / n) - f x) * (bernsteinPolynomial ℝ n k).eval x
        = (∑ k ∈ range (n + 1), f ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x) -
            ∑ k ∈ range (n + 1), f x * (bernsteinPolynomial ℝ n k).eval x := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (bernsteinOperator n f).eval x - f x := by
          rw [← hfx_eq, eval_bernsteinOperator,
            Fin.sum_univ_eq_sum_range
              (fun k : ℕ ↦ f ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x) (n + 1)]
  rw [heval, bernsteinStepSum_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk_mem : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
      (div_le_one hn_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩
  have hb_nn : 0 ≤ (bernsteinPolynomial ℝ n k).eval x :=
    bernstein_nonneg (n := n) (ν := k) (x := ⟨x, hx⟩)
  rw [abs_mul, abs_of_nonneg hb_nn, abs_sub_comm]
  have hstep := abs_sub_le_natCeil_div_mul hδ_pos
    (fun u hu v hv huv ↦ abs_sub_le_modulusOnIcc hbdd hu hv huv) hx hk_mem
  have hdiv_eq : |x - (k : ℝ) / n| / (1 / Real.sqrt n) = Real.sqrt n * |x - (k : ℝ) / n| := by
    field_simp [hsn_pos.ne']
  rw [hdiv_eq] at hstep
  calc |f x - f ((k : ℝ) / n)| * (bernsteinPolynomial ℝ n k).eval x
      ≤ ((⌈Real.sqrt n * |x - (k : ℝ) / n|⌉₊ : ℝ) * modulusOnIcc f (1 / Real.sqrt n)) *
          (bernsteinPolynomial ℝ n k).eval x := mul_le_mul_of_nonneg_right hstep hb_nn
    _ = (⌈Real.sqrt n * |x - (k : ℝ) / n|⌉₊ : ℝ) * (bernsteinPolynomial ℝ n k).eval x *
          modulusOnIcc f (1 / Real.sqrt n) := by ring

/-- **Sikkema's Universal Step-Sum Inequality**: for every $n \ge 1$ and $x \in [0, 1]$,
$S_n(x) \le \kappa_{\mathrm{Sik}}$. -/
theorem bernsteinStepSum_le_sikkemaConst {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinStepSum n x ≤ sikkemaConst := by
  suffices hhalf : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 → bernsteinStepSum n y ≤ sikkemaConst by
    rcases le_total x (1 / 2) with hx_le | hx_ge
    · exact hhalf x hx.1 hx_le
    · rw [← bernsteinStepSum_one_sub (by omega : n ≠ 0) x]
      exact hhalf (1 - x) (by linarith [hx.2]) (by linarith)
  intro y hy0 hy_half
  rcases lt_or_ge y (21 / 100) with hy_small | hy_mid
  · exact bernsteinStepSum_le_sikkemaConst_of_mul_le_one_sixth hn ⟨hy0, by linarith⟩ (by nlinarith)
  · rcases le_or_gt n 35 with hn35 | hn36
    · exact bernsteinStepSum_le_sikkemaConst_of_le_35 hn hn35 hy_mid hy_half
    · exact bernsteinStepSum_le_sikkemaConst_of_ge_36 (by omega) hy_mid hy_half

/-- **Sikkema's Sharp First-Modulus Theorem** (for bounded functions on $[0, 1]$): for every
$n \ge 1$, every $f : \mathbb{R} \to \mathbb{R}$ with $|f|$ bounded above on $[0, 1]$, and every
$x \in [0, 1]$, $|(B_n f)(x) - f(x)| \le \kappa_{\mathrm{Sik}}\,\omega(f, 1 / \sqrt{n})$. -/
theorem abs_eval_bernsteinOperator_sub_le_sikkema_of_le {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hbdd : BddAbove (Set.image (fun u ↦ |f u|) (Set.Icc 0 1))) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinOperator n f).eval x - f x| ≤
      sikkemaConst * modulusOnIcc f (1 / Real.sqrt n) :=
  (abs_eval_bernsteinOperator_sub_le_bernsteinStepSum hn hbdd hx).trans
    (mul_le_mul_of_nonneg_right (bernsteinStepSum_le_sikkemaConst hn hx)
      (modulusOnIcc_nonneg f (by positivity)))

/-- **Sikkema's Sharp First-Modulus Theorem** on `ContinuousOn f (Set.Icc 0 1)`: for every
$n \ge 1$, every $f : \mathbb{R} \to \mathbb{R}$ continuous on $[0, 1]$, and every $x \in [0, 1]$,
$|(B_n f)(x) - f(x)| \le \kappa_{\mathrm{Sik}}\,\omega(f, 1 / \sqrt{n})$. -/
theorem abs_eval_bernsteinOperator_sub_le_sikkema {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(bernsteinOperator n f).eval x - f x| ≤
      sikkemaConst * modulusOnIcc f (1 / Real.sqrt n) :=
  abs_eval_bernsteinOperator_sub_le_sikkema_of_le hn
    (bddAbove_abs_image_Icc_of_continuousOn hf) hx

private noncomputable def sawtoothTwoStep (η t : ℝ) : ℝ :=
  min 1 (max 0 (t / η)) + min 1 (max 0 ((t - 1) / η))

private lemma continuous_sawtoothTwoStep (η : ℝ) : Continuous (sawtoothTwoStep η) := by
  unfold sawtoothTwoStep
  fun_prop

private lemma sawtoothTwoStep_zero {η : ℝ} (hη : 0 < η) : sawtoothTwoStep η 0 = 0 := by
  have hneg : (-1 : ℝ) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hη.le
  simp [sawtoothTwoStep, max_eq_left hneg]

private lemma sawtoothTwoStep_eq_one {η t : ℝ} (hη : 0 < η) (ht_lo : η ≤ t) (ht_hi : t ≤ 1) :
    sawtoothTwoStep η t = 1 := by
  have h1 : 1 ≤ t / η := (one_le_div hη).mpr ht_lo
  have h2 : (t - 1) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  simp [sawtoothTwoStep, max_eq_right (zero_le_one.trans h1), min_eq_left h1, max_eq_left h2]

private lemma sawtoothTwoStep_eq_two {η t : ℝ} (hη : 0 < η) (ht : 1 + η ≤ t) :
    sawtoothTwoStep η t = 2 := by
  have h1 : 1 ≤ t / η := (one_le_div hη).mpr (by linarith)
  have h2 : 1 ≤ (t - 1) / η := (one_le_div hη).mpr (by linarith)
  simp only [sawtoothTwoStep, max_eq_right (zero_le_one.trans h1), min_eq_left h1,
    max_eq_right (zero_le_one.trans h2), min_eq_left h2]
  norm_num

private lemma sawtoothTwoStep_mono {η : ℝ} (hη : 0 < η) : Monotone (sawtoothTwoStep η) := by
  intro a b hab
  dsimp [sawtoothTwoStep]
  have hdiv1 : a / η ≤ b / η := div_le_div_of_nonneg_right hab hη.le
  have hdiv2 : (a - 1) / η ≤ (b - 1) / η :=
    div_le_div_of_nonneg_right (sub_le_sub_right hab 1) hη.le
  exact add_le_add (min_le_min_left 1 (max_le_max_left 0 hdiv1))
    (min_le_min_left 1 (max_le_max_left 0 hdiv2))

private lemma abs_sawtoothTwoStep_sub_le_one {η a b : ℝ} (hη0 : 0 < η) (hab : |a - b| ≤ 1) :
    |sawtoothTwoStep η a - sawtoothTwoStep η b| ≤ 1 := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm]
    exact this (by rwa [abs_sub_comm]) (le_of_not_ge hba)
  have hab1 : a ≤ b + 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hab; linarith
  have hge := sawtoothTwoStep_mono hη0 hba
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  dsimp [sawtoothTwoStep]
  have ht1 : min 1 (max 0 (a / η)) ≤ 1 := min_le_left _ _
  have ht2 : min 1 (max 0 ((a - 1) / η)) ≤ min 1 (max 0 (b / η)) :=
    min_le_min_left 1 (max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) hη0.le))
  have ht3 : 0 ≤ min 1 (max 0 ((b - 1) / η)) := le_min zero_le_one (le_max_left _ _)
  linarith

private lemma eval_bernsteinOperator_six_eq {f : ℝ → ℝ} {x : ℝ}
    (hf0 : f 0 = 2) (hf1 : f (1 / 6) = 1) (hf2 : f (2 / 6) = 1) (hf3 : f (3 / 6) = 1)
    (hf4 : f (4 / 6) = 1) (hf5 : f (5 / 6) = 2) (hf6 : f 1 = 2) :
    (bernsteinOperator 6 f).eval x = 1 + (1 - x) ^ 6 + 6 * x ^ 5 * (1 - x) + x ^ 6 := by
  have hf2' : f (1 / 3) = 1 := by rw [show (1 / 3 : ℝ) = 2 / 6 by norm_num]; exact hf2
  have hf3' : f (1 / 2) = 1 := by rw [show (1 / 2 : ℝ) = 3 / 6 by norm_num]; exact hf3
  have hf4' : f (2 / 3) = 1 := by rw [show (2 / 3 : ℝ) = 4 / 6 by norm_num]; exact hf4
  rw [eval_bernsteinOperator,
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ f ((k : ℝ) / (6 : ℕ)) * (bernsteinPolynomial ℝ 6 k).eval x) 7]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [bernsteinPolynomial, Nat.choose, hf0, hf1, hf5, hf6]
  rw [hf2', hf3', hf4']
  ring

/-- **Sikkema's Sharpness Lower Bound on Continuous Functions**: for every $\varepsilon > 0$, there
exist $x_\varepsilon \in [0, 1]$ and a continuous function $f_\varepsilon : \mathbb{R} \to
\mathbb{R}$ such that $\omega(f_\varepsilon, 1 / \sqrt{6}) = 1$ and
$|(B_6 f_\varepsilon)(x_\varepsilon) - f_\varepsilon(x_\varepsilon)| >
(\kappa_{\mathrm{Sik}} - \varepsilon)\,\omega(f_\varepsilon, 1 / \sqrt{6})$. -/
theorem sikkema_sharp_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ f : ℝ → ℝ, Continuous f ∧
      modulusOnIcc f (1 / Real.sqrt (6 : ℕ)) = 1 ∧
      (sikkemaConst - ε) * modulusOnIcc f (1 / Real.sqrt (6 : ℕ)) <
        |(bernsteinOperator 6 f).eval x - f x| := by
  have hs6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_gt : (24494 / 10000 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24494 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs6_lt : Real.sqrt 6 < 245 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 245 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let x₀ : ℝ := (5 - Real.sqrt 6) / 6
  let gB : ℝ → ℝ := fun u ↦ 1 + (1 - u) ^ 6 + 6 * u ^ 5 * (1 - u) + u ^ 6
  have hgB_x0 : gB x₀ = sikkemaConst := sikkema_poly_six_eval_extremizer
  have hgB_cont : ContinuousAt gB x₀ := (by fun_prop : Continuous gB).continuousAt
  have hgap_x0 : (1 / 100 : ℝ) < x₀ - 1 / Real.sqrt 6 := by
    dsimp [x₀]
    rw [lt_sub_iff_add_lt]
    have h1 : 1 / Real.sqrt 6 < 4083 / 10000 := by rw [div_lt_iff₀ hs6_pos]; linarith
    linarith
  obtain ⟨δ₀, hδ0_pos, hδ0_ball⟩ := Metric.continuousAt_iff.mp hgB_cont ε hε
  let δ : ℝ := min (δ₀ / 2) (1 / 200)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_200 : δ ≤ 1 / 200 := min_le_right _ _
  let x : ℝ := x₀ - δ
  have hx_lt_x0 : x < x₀ := by dsimp [x]; linarith
  have hx_gt_inv : 1 / Real.sqrt 6 < x := by dsimp [x]; linarith
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> dsimp [x, x₀] <;> linarith
  have hgB_x_gt : sikkemaConst - ε < gB x := by
    have hdist : dist x x₀ < δ₀ := by
      rw [Real.dist_eq]
      have hsub : x - x₀ = -δ := by dsimp [x]; ring
      rw [hsub, abs_neg, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0_pos)
    have hclose := hδ0_ball hdist
    rw [Real.dist_eq, hgB_x0, abs_lt] at hclose
    linarith
  have hx_lo : 408 / 1000 < x := by
    have h1 : (408 / 1000 : ℝ) < 1 / Real.sqrt 6 := by rw [lt_div_iff₀ hs6_pos]; linarith
    linarith
  have hx_hi : x < 426 / 1000 := by dsimp [x, x₀]; linarith
  let η : ℝ := min (1 / 20) (min ((Real.sqrt 6 * x - 1) / 2)
    ((Real.sqrt 6 * (5 / 6 - x) - 1) / 2))
  have h_t0_gt1 : 1 < Real.sqrt 6 * x := by
    calc (1 : ℝ) = Real.sqrt 6 * (1 / Real.sqrt 6) := (mul_one_div_cancel hs6_pos.ne').symm
      _ < Real.sqrt 6 * x := mul_lt_mul_of_pos_left hx_gt_inv hs6_pos
  have h_t5_gt1 : 1 < Real.sqrt 6 * (5 / 6 - x) := by
    have hsub : 1 / Real.sqrt 6 < 5 / 6 - x := by
      have hid : 5 / 6 - x₀ = 1 / Real.sqrt 6 := by
        dsimp [x₀]; field_simp [hs6_pos.ne']; nlinarith [hs6_sq]
      linarith
    calc (1 : ℝ) = Real.sqrt 6 * (1 / Real.sqrt 6) := (mul_one_div_cancel hs6_pos.ne').symm
      _ < Real.sqrt 6 * (5 / 6 - x) := mul_lt_mul_of_pos_left hsub hs6_pos
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hη_le_20 : η ≤ 1 / 20 := min_le_left _ _
  have hη_t0 : 1 + η ≤ Real.sqrt 6 * x := by
    have h : η ≤ (Real.sqrt 6 * x - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hη_t5 : 1 + η ≤ Real.sqrt 6 * (5 / 6 - x) := by
    have h : η ≤ (Real.sqrt 6 * (5 / 6 - x) - 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let f : ℝ → ℝ := fun u ↦ sawtoothTwoStep η (Real.sqrt 6 * |u - x|)
  have hf_cont : Continuous f := by
    unfold f
    exact (continuous_sawtoothTwoStep η).comp (by fun_prop)
  have hf_bdd : BddAbove (Set.image (fun u ↦ |f u|) (Set.Icc 0 1)) :=
    bddAbove_abs_image_Icc_of_continuousOn hf_cont.continuousOn
  have hmod_le : modulusOnIcc f (1 / Real.sqrt (6 : ℕ)) ≤ 1 := by
    rw [modulusOnIcc_def]
    refine csSup_le ?_ ?_
    · exact ⟨|f 0 - f 0|, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩,
        by rw [sub_self, abs_zero]; positivity, rfl⟩
    · rintro _ ⟨u, -, v, -, huv, rfl⟩
      dsimp [f]
      refine abs_sawtoothTwoStep_sub_le_one hη_pos ?_
      have htri : |(|u - x| - |v - x|)| ≤ |u - v| := by
        simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (u - x) (v - x)
      rw [← mul_sub, abs_mul, abs_of_pos hs6_pos]
      calc Real.sqrt 6 * |(|u - x| - |v - x|)|
          ≤ Real.sqrt 6 * |u - v| := mul_le_mul_of_nonneg_left htri hs6_pos.le
        _ ≤ Real.sqrt 6 * (1 / Real.sqrt 6) :=
            mul_le_mul_of_nonneg_left (by simpa using huv) hs6_pos.le
        _ = 1 := mul_one_div_cancel hs6_pos.ne'
  have hval_x : f x = 0 := by
    dsimp [f]; rw [sub_self, abs_zero, mul_zero]; exact sawtoothTwoStep_zero hη_pos
  have hmod_ge : 1 ≤ modulusOnIcc f (1 / Real.sqrt (6 : ℕ)) := by
    let u₁ : ℝ := x + 1 / Real.sqrt 6
    have hu1_mem : u₁ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      dsimp [u₁]
      have h1 : 1 / Real.sqrt 6 < 41 / 100 := by rw [div_lt_iff₀ hs6_pos]; linarith
      linarith
    have hdist_u1 : |u₁ - x| ≤ 1 / Real.sqrt (6 : ℕ) := by
      dsimp [u₁]; rw [add_sub_cancel_left]
      simpa using (abs_of_pos (one_div_pos.mpr hs6_pos)).le
    have hval_u1 : f u₁ = 1 := by
      dsimp [f, u₁]
      rw [add_sub_cancel_left, abs_of_pos (one_div_pos.mpr hs6_pos),
        mul_one_div_cancel hs6_pos.ne']
      exact sawtoothTwoStep_eq_one hη_pos (by linarith) le_rfl
    have hle := abs_sub_le_modulusOnIcc hf_bdd hu1_mem hx_mem hdist_u1
    rw [hval_u1, hval_x, sub_zero, abs_one] at hle
    exact hle
  have hmod_eq : modulusOnIcc f (1 / Real.sqrt (6 : ℕ)) = 1 := le_antisymm hmod_le hmod_ge
  have hf_mid : ∀ u : ℝ, 1 / 20 ≤ |u - x| → |u - x| ≤ 1 / 3 → f u = 1 := fun u hlo hhi ↦ by
    dsimp [f]
    refine sawtoothTwoStep_eq_one hη_pos ?_ ?_
    · calc η ≤ 1 / 20 := hη_le_20
        _ ≤ (24494 / 10000) * (1 / 20) := by norm_num
        _ ≤ Real.sqrt 6 * |u - x| := mul_le_mul hs6_gt.le hlo (by norm_num) hs6_pos.le
    · calc Real.sqrt 6 * |u - x| ≤ (245 / 100) * (1 / 3) :=
            mul_le_mul hs6_lt.le hhi (abs_nonneg _) (by positivity)
        _ ≤ 1 := by norm_num
  have hf0 : f 0 = 2 := by
    dsimp [f]; rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
    exact sawtoothTwoStep_eq_two hη_pos hη_t0
  have hf1 : f (1 / 6) = 1 := hf_mid (1 / 6)
    (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have hf2 : f (2 / 6) = 1 := hf_mid (2 / 6)
    (by rw [abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have hf3 : f (3 / 6) = 1 := hf_mid (3 / 6)
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  have hf4 : f (4 / 6) = 1 := hf_mid (4 / 6)
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos (by linarith)]; linarith)
  have hf5 : f (5 / 6) = 2 := by
    dsimp [f]; rw [abs_of_pos (by linarith)]; exact sawtoothTwoStep_eq_two hη_pos hη_t5
  have hf6 : f 1 = 2 := by
    dsimp [f]; rw [abs_of_pos (by linarith)]
    exact sawtoothTwoStep_eq_two hη_pos
      (hη_t5.trans (mul_le_mul_of_nonneg_left (by linarith) hs6_pos.le))
  have heval_B6 : (bernsteinOperator 6 f).eval x = gB x :=
    eval_bernsteinOperator_six_eq hf0 hf1 hf2 hf3 hf4 hf5 hf6
  refine ⟨x, hx_mem, f, hf_cont, hmod_eq, ?_⟩
  rw [hmod_eq, mul_one, heval_B6, hval_x, sub_zero]
  exact hgB_x_gt.trans_le (le_abs_self _)

/-- Exact evaluation of the step-sum supremum:
$\sup_{n \ge 1}\,\sup_{x \in [0, 1]} S_n(x) = \kappa_{\mathrm{Sik}}$, attained at $n = 6$ as
$x \to (5 - \sqrt{6}) / 6^-$. -/
theorem iSup_bernsteinStepSum_eq_sikkemaConst :
    (⨆ (n : ℕ) (_ : 1 ≤ n) (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 1), bernsteinStepSum n x) =
      sikkemaConst := by
  have hbdd_inner : ∀ (n : ℕ), 1 ≤ n →
      BddAbove (Set.range fun x : ℝ ↦ ⨆ (_ : x ∈ Set.Icc (0 : ℝ) 1), bernsteinStepSum n x) :=
    fun n hn ↦ ⟨sikkemaConst, by
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [hx, bernsteinStepSum_le_sikkemaConst hn hx]
      · simp [hx, le_trans zero_le_one one_lt_sikkemaConst.le]⟩
  have hbdd_outer : BddAbove (Set.range fun n : ℕ ↦
      ⨆ (_ : 1 ≤ n) (x : ℝ) (_ : x ∈ Set.Icc (0 : ℝ) 1), bernsteinStepSum n x) :=
    ⟨sikkemaConst, by
      rintro _ ⟨n, rfl⟩
      by_cases hn : 1 ≤ n
      · simp only [hn, ciSup_unique]
        exact ciSup_le fun x ↦ by
          by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
          · simp [hx, bernsteinStepSum_le_sikkemaConst hn hx]
          · simp [hx, le_trans zero_le_one one_lt_sikkemaConst.le]
      · simp [hn, le_trans zero_le_one one_lt_sikkemaConst.le]⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun n ↦ ?_
    by_cases hn : 1 ≤ n
    · simp only [hn, ciSup_unique]
      refine ciSup_le fun x ↦ ?_
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [hx, bernsteinStepSum_le_sikkemaConst hn hx]
      · simp [hx, le_trans zero_le_one one_lt_sikkemaConst.le]
    · simp [hn, le_trans zero_le_one one_lt_sikkemaConst.le]
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨x, hx, f, hf_cont, hmod, hgt⟩ := sikkema_sharp_lower (half_pos hε)
    have hf_bdd := bddAbove_abs_image_Icc_of_continuousOn hf_cont.continuousOn
    have hstep := abs_eval_bernsteinOperator_sub_le_bernsteinStepSum (n := 6) (by omega) hf_bdd hx
    rw [hmod, mul_one] at hgt hstep
    have hlt_S6 : sikkemaConst - ε / 2 < bernsteinStepSum 6 x := hgt.trans_le hstep
    have hle_sup : bernsteinStepSum 6 x ≤
        ⨆ (n : ℕ) (_ : 1 ≤ n) (y : ℝ) (_ : y ∈ Set.Icc (0 : ℝ) 1), bernsteinStepSum n y := by
      have h1 : bernsteinStepSum 6 x ≤
          ⨆ (y : ℝ) (_ : y ∈ Set.Icc (0 : ℝ) 1), bernsteinStepSum 6 y := by
        have hx_eq : (⨆ (_ : x ∈ Set.Icc (0 : ℝ) 1), bernsteinStepSum 6 x) =
            bernsteinStepSum 6 x := by simp [hx]
        rw [← hx_eq]
        exact le_ciSup (hbdd_inner 6 (by omega)) x
      have h2 : (⨆ (y : ℝ) (_ : y ∈ Set.Icc (0 : ℝ) 1), bernsteinStepSum 6 y) =
          (⨆ (_ : 1 ≤ 6) (y : ℝ) (_ : y ∈ Set.Icc (0 : ℝ) 1), bernsteinStepSum 6 y) := by simp
      exact h1.trans (h2.trans_le (le_ciSup hbdd_outer 6))
    linarith

/-- **Optimality of Sikkema's Constant**: no constant $C < \kappa_{\mathrm{Sik}}$ satisfies
$|(B_n f)(x) - f(x)| \le C\,\omega(f, 1 / \sqrt{n})$ for all $n \ge 1$, all continuous
$f : \mathbb{R} \to \mathbb{R}$, and all $x \in [0, 1]$ (in fact, already $n = 6$ refutes every
$C < \kappa_{\mathrm{Sik}}$). -/
theorem not_forall_abs_eval_bernsteinOperator_sub_le_of_lt_sikkema {C : ℝ}
    (hC : C < sikkemaConst) :
    ¬ ∀ (n : ℕ), 1 ≤ n → ∀ (f : ℝ → ℝ), ContinuousOn f (Set.Icc (0 : ℝ) 1) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |(bernsteinOperator n f).eval x - f x| ≤
          C * modulusOnIcc f (1 / Real.sqrt n) := by
  intro hall
  obtain ⟨x, hx, f, hf_cont, hmod, hgt⟩ :=
    sikkema_sharp_lower (show 0 < (sikkemaConst - C) / 2 by linarith)
  have hle := hall 6 (by omega) f hf_cont.continuousOn x hx
  rw [hmod, mul_one] at hgt hle
  linarith

end SikkemaUniversalAndOptimality

end Polynomial
