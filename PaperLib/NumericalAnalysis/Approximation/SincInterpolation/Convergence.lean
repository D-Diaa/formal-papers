/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.SincInterpolation.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.NumericalAnalysis.Approximation.SincInterpolation.Discretization

/-!
# Stenger Sinc Convergence Theorem and Coordinate-Transformed Variants

This module establishes the geometric truncation tail bound for finite Sinc series
(`PaperLib.Approximation.norm_sincInfC_sub_sincApproxC_le`), the combined discretization and
truncation error bound (`PaperLib.Approximation.norm_sub_sincApproxC_le_of_step`), Stenger's
root-exponential convergence theorem on `ℝ` (`PaperLib.Approximation.stenger_sinc_convergence` and
`PaperLib.Approximation.stenger_sinc_convergence_real`), coordinate-transformed Sinc approximation
on `(a, b)` and endpoint-zero-extended `[a, b]`
(`PaperLib.Approximation.transformed_sinc_convergence` and
`PaperLib.Approximation.transformed_sinc_convergence_closed`), and the canonical log-ratio
coordinate transformation (`PaperLib.Approximation.logRatioTransform`,
`PaperLib.Approximation.logRatioInv`). All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Approximation.transformedSincApprox`: coordinate-transformed truncated Sinc approximant
  on `(a, b)` via a bijection `ψ : ℝ → (a, b)`.
* `PaperLib.Approximation.closedTransformedSincApprox`: endpoint-zero-extended transformed Sinc
  approximant on `[a, b]`.
* `PaperLib.Approximation.logRatioTransform`: canonical log-ratio map
  `ξ ↦ (a + b * Real.exp ξ) / (1 + Real.exp ξ)` from `ℝ` to `(a, b)`.
* `PaperLib.Approximation.logRatioInv`: inverse log-ratio map
  `x ↦ Real.log ((x - a) / (b - x))` from `(a, b)` to `ℝ`.

## Main results

* `PaperLib.Approximation.norm_sincInfC_sub_sincApproxC_le`: geometric truncation tail bound for
  `sincInfC f h x - sincApproxC f h N x`.
* `PaperLib.Approximation.norm_sub_sincApproxC_le_of_step`: combined discretization and truncation
  error bound at an arbitrary step size `h > 0`.
* `PaperLib.Approximation.stenger_sinc_convergence`,
  `PaperLib.Approximation.stenger_sinc_convergence_real`: Stenger's
  `O(N^(1/2) exp(-(π d β N)^(1/2)))` convergence bound on `ℝ` for `f ∈ H^1(𝒟_d)` with real-line
  exponential decay.
* `PaperLib.Approximation.transformed_sinc_convergence`,
  `PaperLib.Approximation.transformed_sinc_convergence_closed`: uniform root-exponential convergence
  on `(a, b)` and, under boundary vanishing `f a = f b = 0`, on `[a, b]`.
* `PaperLib.Approximation.logRatioTransform_mem_Ioo`,
  `PaperLib.Approximation.logRatioInv_left_inv`,
  `PaperLib.Approximation.logRatioTransform_right_inv`,
  `PaperLib.Approximation.strictMono_logRatioTransform`,
  `PaperLib.Approximation.continuous_logRatioTransform`,
  `PaperLib.Approximation.continuousOn_logRatioInv`: bijection, strict monotonicity, and
  continuity properties of the log-ratio coordinate transformation.

## References

* F. Stenger, *Numerical Methods Based on Sinc and Analytic Functions*, Springer Series in
  Computational Mathematics **20**, Springer-Verlag, New York, 1993, Theorem 4.2.1,
  doi:10.1007/978-1-4612-2706-9.
* F. Stenger, *Numerical Methods Based on Whittaker Cardinal, or Sinc Functions*, SIAM Rev.
  **23** (1981), 165–224, doi:10.1137/1023037.
* F. Stenger, *Handbook of Sinc Numerical Methods*, CRC Press, Boca Raton, FL, 2010,
  doi:10.1201/b10375.
* J. Lund and K. L. Bowers, *Sinc Methods for Quadrature and Differential Equations*, SIAM,
  Philadelphia, PA, 1992, doi:10.1137/1.9781611971637.
* M. Sugihara, *Recent developments in numerical methods based on Sinc and analytic functions*,
  J. Comput. Appl. Math. **164–165** (2004), 673–689.
* T. Okayama, T. Matsuo, and M. Sugihara, *Error estimates with explicit constants for Sinc
  approximation, Sinc quadrature and Sinc indefinite integration*, Numer. Math. **124** (2013),
  361–394, doi:10.1007/s00211-013-0515-y.

## Tags

sinc interpolation, Stenger convergence, strip Hardy space, log-ratio transformation
-/

public section

open Complex MeasureTheory Filter Set
open Approximation
open scoped Topology

namespace PaperLib.Approximation

/-! ### 1. Truncation Tail Bound and Combined Step-Size Error Estimate -/

private lemma summable_exp_neg_mul_nat {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ ↦ Real.exp (-a * (j : ℝ))) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr fun j ↦ by
      rw [← Real.exp_nat_mul]; congr 1; ring

private lemma tsum_tail_exp_neg_le {α β h : ℝ} (_hα : 0 ≤ α) (hβ : 0 < β) (hh : 0 < h) (N : ℕ) :
    (∑' k : ℕ, α * Real.exp (-β * (((N + 1 + k : ℕ) : ℝ) * h))) ≤
      (α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) := by
  set q : ℝ := Real.exp (-(β * h))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hβ hh))
  have hterm : (fun k : ℕ ↦ α * Real.exp (-β * (((N + 1 + k : ℕ) : ℝ) * h))) =
      fun k : ℕ ↦ (α * Real.exp (-β * (N : ℝ) * h) * q) * q ^ k := by
    ext k
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
  have hexp_gt : 1 < Real.exp (β * h) := Real.one_lt_exp_iff.mpr (mul_pos hβ hh)
  have hq_eq : q / (1 - q) = (Real.exp (β * h) - 1)⁻¹ := by
    have hq_inv : q = (Real.exp (β * h))⁻¹ := Real.exp_neg (β * h)
    have hexp_ne : Real.exp (β * h) ≠ 0 := (Real.exp_pos _).ne'
    have hsub_ne : Real.exp (β * h) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
    rw [hq_inv]
    field_simp
  have hprod : α * Real.exp (-β * (N : ℝ) * h) * q * (1 - q)⁻¹ =
      (α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) := by
    rw [← div_eq_mul_inv, mul_div_assoc (α * Real.exp (-β * (N : ℝ) * h)) q (1 - q), hq_eq]
    ring
  exact hprod.le

private lemma tendsto_sum_symmIcc_conv {α : Type*} [NormedAddCommGroup α] {a : ℤ → α}
    (ha : Summable a) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), a k) atTop (𝓝 (∑' k : ℤ, a k)) := by
  have hIcc : Tendsto (fun K : ℕ ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun K hK k hk ↦ Finset.mem_Icc.mpr ?_⟩
    have hnat : k.natAbs ≤ K := (Finset.le_sup hk).trans hK
    omega
  exact ha.hasSum.comp hIcc

private lemma sum_int_Icc_eq_add_tail {E : Type*} [AddCommGroup E] (a : ℤ → E) (N k : ℕ) :
    (∑ j ∈ Finset.Icc (-((k + N : ℕ) : ℤ)) (((k + N : ℕ) : ℤ)), a j) =
      (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a j) +
        (∑ i ∈ Finset.range k, a ((N + 1 + i : ℕ) : ℤ)) +
        (∑ i ∈ Finset.range k, a (-((N + 1 + i : ℕ) : ℤ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
      let m : ℕ := k + N
      have hL : Finset.Icc (-((k + 1 + N : ℕ) : ℤ)) (((k + 1 + N : ℕ) : ℤ)) =
          insert (-((k + 1 + N : ℕ) : ℤ))
            (Finset.Icc (-(m : ℤ)) (((k + 1 + N : ℕ) : ℤ))) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hmemL : -((k + 1 + N : ℕ) : ℤ) ∉
          Finset.Icc (-(m : ℤ)) (((k + 1 + N : ℕ) : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      have hR : Finset.Icc (-(m : ℤ)) (((k + 1 + N : ℕ) : ℤ)) =
          insert (((k + 1 + N : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hmemR : (((k + 1 + N : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hidx : (N + 1 + k : ℕ) = k + 1 + N := by omega
      rw [hL, Finset.sum_insert hmemL, hR, Finset.sum_insert hmemR, ih,
        Finset.sum_range_succ, Finset.sum_range_succ, hidx]
      abel

private lemma tsum_int_Icc_tail_eq_sum_nat {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (a : ℤ → E) (ha : Summable a) (N : ℕ) :
    (∑' j : ℤ, a j) - (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a j) =
      (∑' k : ℕ, a ((N + 1 + k : ℕ) : ℤ)) +
        (∑' k : ℕ, a (-((N + 1 + k : ℕ) : ℤ))) := by
  have hsum_pos : Summable (fun k : ℕ ↦ a ((N + 1 + k : ℕ) : ℤ)) :=
    ha.comp_injective fun _ _ h ↦ by omega
  have hsum_neg : Summable (fun k : ℕ ↦ a (-((N + 1 + k : ℕ) : ℤ))) :=
    ha.comp_injective fun _ _ h ↦ by omega
  have hlim_lhs :
      Tendsto (fun k : ℕ ↦
          (∑ j ∈ Finset.Icc (-((k + N : ℕ) : ℤ)) (((k + N : ℕ) : ℤ)), a j) -
            (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a j))
        atTop (𝓝 ((∑' j : ℤ, a j) - (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a j))) :=
    ((tendsto_sum_symmIcc_conv ha).comp (tendsto_add_atTop_nat N)).sub tendsto_const_nhds
  have hlim_rhs :
      Tendsto (fun k : ℕ ↦
          (∑ i ∈ Finset.range k, a ((N + 1 + i : ℕ) : ℤ)) +
            (∑ i ∈ Finset.range k, a (-((N + 1 + i : ℕ) : ℤ))))
        atTop (𝓝 ((∑' k : ℕ, a ((N + 1 + k : ℕ) : ℤ)) +
          (∑' k : ℕ, a (-((N + 1 + k : ℕ) : ℤ))))) :=
    hsum_pos.hasSum.tendsto_sum_nat.add hsum_neg.hasSum.tendsto_sum_nat
  have heq :
      (fun k : ℕ ↦
        (∑ j ∈ Finset.Icc (-((k + N : ℕ) : ℤ)) (((k + N : ℕ) : ℤ)), a j) -
          (∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a j)) =
      fun k : ℕ ↦
        (∑ i ∈ Finset.range k, a ((N + 1 + i : ℕ) : ℤ)) +
          (∑ i ∈ Finset.range k, a (-((N + 1 + i : ℕ) : ℤ))) := by
    ext k
    rw [sum_int_Icc_eq_add_tail, add_assoc, add_sub_cancel_left]
  rw [heq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma norm_tsum_tail_sinc_le {f : ℂ → ℂ} {α β h : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hh : 0 < h)
    (hfexp : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ α * Real.exp (-β * |x|))
    (N : ℕ) (x : ℝ)
    (hmaj_sum : Summable (fun k : ℕ ↦ α * Real.exp (-β * (((N + 1 + k : ℕ) : ℝ) * h))))
    {idx : ℕ → ℤ}
    (hsum_idx : Summable (fun k : ℕ ↦ f ((idx k * h : ℝ) : ℂ) * (sincSeries (idx k) h x : ℂ)))
    (hidx_abs : ∀ k : ℕ, |((idx k : ℤ) : ℝ)| = ((N + 1 + k : ℕ) : ℝ)) :
    ‖∑' k : ℕ, f ((idx k * h : ℝ) : ℂ) * (sincSeries (idx k) h x : ℂ)‖ ≤
      (α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) := by
  refine (norm_tsum_le_tsum_norm hsum_idx.norm).trans
    ((Summable.tsum_le_tsum (fun k ↦ ?_) hsum_idx.norm hmaj_sum).trans
      (tsum_tail_exp_neg_le hα hβ hh N))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (norm_nonneg _) (abs_sincSeries_le_one _ h x)).trans ?_
  refine (hfexp _).trans_eq ?_
  rw [abs_mul, hidx_abs, abs_of_pos hh]

/-- Truncation tail bound for `sincInfC f h x - sincApproxC f h N x`. -/
theorem norm_sincInfC_sub_sincApproxC_le {f : ℂ → ℂ} {α β h : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hh : 0 < h)
    (hfexp : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ α * Real.exp (-β * |x|)) (N : ℕ) (x : ℝ) :
    ‖sincInfC f h x - sincApproxC f h N x‖ ≤
      (2 * α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) := by
  let term : ℤ → ℂ := fun j ↦ f ((j * h : ℝ) : ℂ) * (sincSeries j h x : ℂ)
  have hsum : Summable term := summable_sincInfC_of_expDecay hα hβ hh hfexp x
  rw [sincInfC_def, sincApproxC_def, tsum_int_Icc_tail_eq_sum_nat term hsum N]
  have hsum_pos : Summable (fun k : ℕ ↦ term ((N + 1 + k : ℕ) : ℤ)) :=
    hsum.comp_injective fun _ _ hab ↦ by omega
  have hsum_neg : Summable (fun k : ℕ ↦ term (-((N + 1 + k : ℕ) : ℤ))) :=
    hsum.comp_injective fun _ _ hab ↦ by omega
  have hmaj_sum : Summable (fun k : ℕ ↦ α * Real.exp (-β * (((N + 1 + k : ℕ) : ℝ) * h))) := by
    have heq : (fun k : ℕ ↦ α * Real.exp (-β * (((N + 1 + k : ℕ) : ℝ) * h))) =
        fun k : ℕ ↦ (α * Real.exp (-β * ((N + 1 : ℕ) : ℝ) * h)) *
          Real.exp (-(β * h) * (k : ℝ)) := by
      ext k
      rw [mul_assoc α, ← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [heq]
    exact (summable_exp_neg_mul_nat (mul_pos hβ hh)).mul_left _
  have hpos_bound : ‖∑' k : ℕ, term ((N + 1 + k : ℕ) : ℤ)‖ ≤
      (α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) :=
    norm_tsum_tail_sinc_le hα hβ hh hfexp N x hmaj_sum hsum_pos fun k ↦ by
      push_cast; rw [abs_of_nonneg (by positivity)]
  have hneg_bound : ‖∑' k : ℕ, term (-((N + 1 + k : ℕ) : ℤ))‖ ≤
      (α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) :=
    norm_tsum_tail_sinc_le hα hβ hh hfexp N x hmaj_sum hsum_neg fun k ↦ by
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
  calc ‖(∑' k : ℕ, term ((N + 1 + k : ℕ) : ℤ)) +
          (∑' k : ℕ, term (-((N + 1 + k : ℕ) : ℤ)))‖
      ≤ ‖∑' k : ℕ, term ((N + 1 + k : ℕ) : ℤ)‖ +
          ‖∑' k : ℕ, term (-((N + 1 + k : ℕ) : ℤ))‖ := norm_add_le _ _
    _ ≤ (α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) +
          (α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) :=
        add_le_add hpos_bound hneg_bound
    _ = (2 * α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) := by ring

/-- Combined discretization and truncation error bound for `sincApproxC f h N x` at an arbitrary
step size `h > 0`. -/
theorem norm_sub_sincApproxC_le_of_step {f : ℂ → ℂ} {d M α β : ℝ}
    (hd : 0 < d) (hM0 : 0 ≤ M) (hα : 0 ≤ α) (hβ : 0 < β)
    (hf : IsStripHardyOne f d)
    (hM : ∀ y ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (y : ℂ) * I)‖ ≤ M)
    (hfexp : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ α * Real.exp (-β * |x|))
    {h : ℝ} (hh : 0 < h) (N : ℕ) (x : ℝ) :
    ‖f (x : ℂ) - sincApproxC f h N x‖ ≤
      (2 * M / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / h)))) *
        Real.exp (-Real.pi * d / h) +
        (2 * α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) := by
  have hsplit : f (x : ℂ) - sincApproxC f h N x =
      (f (x : ℂ) - sincInfC f h x) + (sincInfC f h x - sincApproxC f h N x) := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_sub_sincInfC_le hd hM0 hα hβ hf hM hfexp hh x)
    (norm_sincInfC_sub_sincApproxC_le hα hβ hh hfexp N x))

/-! ### 2. Stenger's Real-Line Sinc Convergence Theorem -/

/-- **Stenger's Real-Line Sinc Convergence Theorem**: if `f ∈ H^1(𝒟_d)` (`0 < d`) satisfies
`|f(x)| ≤ α exp(-β |x|)` on `ℝ` (`α, β > 0`), then for `h = √(π d / (β N))` (`N ≥ 1`),
$$\sup_{-\infty < x < \infty} \left|f(x) - \sum_{j=-N}^N f(j h)\,S(j, h)(x)\right|
\le C N^{1/2} \exp\left[-(\pi d \beta N)^{1/2}\right]$$
for a constant `C ≥ 0` independent of `N` and `x`. -/
theorem stenger_sinc_convergence {f : ℂ → ℂ} {α β d : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    (hfH1 : IsStripHardyOne f d)
    (hfexp : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ α * Real.exp (-β * |x|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := stengerOptimalStep d β N
      (∀ x : ℝ, ‖f (x : ℂ) - sincApproxC f h N x‖ ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d * β * N) ^ (1 / 2 : ℝ)))) ∧
      (⨆ x : ℝ, ‖f (x : ℂ) - sincApproxC f h N x‖) ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d * β * N) ^ (1 / 2 : ℝ))) := by
  -- Step 1: Fix the uniform horizontal `L¹` bound `M` and define the `N`-independent constant `C`.
  obtain ⟨M, hM0, hM⟩ := hfH1.exists_horiz_l1_bound hd
  let u₀ : ℝ := Real.sqrt (Real.pi * d * β)
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr (by positivity)
  have h1exp_u₀ : 0 < 1 - Real.exp (-2 * u₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let C : ℝ := 2 * M / (Real.pi * d * (1 - Real.exp (-2 * u₀))) + 2 * α / u₀
  refine ⟨C, by positivity, fun N hN ↦ ?_⟩
  -- Step 2: Relate `h = stengerOptimalStep d β N`, `u = (π d β N)^(1/2)`, and `u₀ = √(π d β)`.
  set h : ℝ := stengerOptimalStep d β N
  have hh : 0 < h := stengerOptimalStep_pos hd hβ hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_one : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN_half_ge : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN_one (by norm_num)
  have hN_half_pos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  set u : ℝ := Real.sqrt (Real.pi * d * β * (N : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = Real.pi * d * β * N := Real.sq_sqrt (by positivity)
  have hu_rpow : (Real.pi * d * β * (N : ℝ)) ^ (1 / 2 : ℝ) = u :=
    (Real.sqrt_eq_rpow (Real.pi * d * β * N)).symm
  have hu_prod : u = u₀ * (N : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [u, u₀]
    rw [Real.sqrt_mul (by positivity) N, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have h_h_eq : h = Real.pi * d / u := by
    have hsq1 : h ^ 2 = Real.pi * d / (β * N) := stengerOptimalStep_sq hd.le hβ.le N
    have hsq2 : (Real.pi * d / u) ^ 2 = Real.pi * d / (β * N) := by
      rw [div_pow, hu_sq]
      field_simp [Real.pi_ne_zero, hd.ne', hβ.ne', hN_pos.ne']
    exact (sq_eq_sq₀ hh.le (by positivity)).mp (hsq1.trans hsq2.symm)
  have hpi_d_div_h : Real.pi * d / h = u := by
    rw [h_h_eq]
    field_simp [Real.pi_ne_zero, hd.ne', hu_pos.ne']
  have hbeta_N_h : β * (N : ℝ) * h = u := by
    have h1 : β * (N : ℝ) * h * u = u * u := by
      rw [h_h_eq, mul_assoc (β * (N : ℝ)), div_mul_cancel₀ _ hu_pos.ne', ← sq u, hu_sq]
      ring
    exact mul_right_cancel₀ hu_pos.ne' h1
  have hbeta_h_eq : β * h = u₀ / (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hu₀_sq : u₀ * u₀ = Real.pi * d * β := Real.mul_self_sqrt (by positivity)
    rw [h_h_eq, hu_prod]
    calc β * (Real.pi * d / (u₀ * (N : ℝ) ^ (1 / 2 : ℝ)))
        = (Real.pi * d * β / u₀) / (N : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ = u₀ / (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← hu₀_sq, mul_div_cancel_right₀ _ hu₀_pos.ne']
  -- Step 3: Bound the discretization and truncation terms separately and sum via `C`.
  have hu₀_le_u : u₀ ≤ u := by
    rw [hu_prod]
    exact le_mul_of_one_le_right hu₀_pos.le hN_half_ge
  have hexp_den_le : 1 - Real.exp (-2 * u₀) ≤ 1 - Real.exp (-2 * Real.pi * d / h) := by
    rw [show -2 * Real.pi * d / h = -2 * (Real.pi * d / h) by ring, hpi_d_div_h]
    linarith [Real.exp_le_exp.mpr (by linarith : -2 * u ≤ -2 * u₀)]
  have hterm1 : (2 * M / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / h)))) *
      Real.exp (-Real.pi * d / h) ≤
      (2 * M / (Real.pi * d * (1 - Real.exp (-2 * u₀)))) *
        (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-u) := by
    rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring, hpi_d_div_h]
    calc (2 * M / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / h)))) * Real.exp (-u)
        ≤ (2 * M / (Real.pi * d * (1 - Real.exp (-2 * u₀)))) * Real.exp (-u) := by gcongr
      _ ≤ (2 * M / (Real.pi * d * (1 - Real.exp (-2 * u₀)))) *
            ((N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-u)) := by
          gcongr
          exact le_mul_of_one_le_left (Real.exp_pos _).le hN_half_ge
      _ = (2 * M / (Real.pi * d * (1 - Real.exp (-2 * u₀)))) *
            (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-u) := by ring
  have hbeta_h_le_exp : β * h ≤ Real.exp (β * h) - 1 := by
    linarith [Real.add_one_le_exp (β * h)]
  have hterm2 : (2 * α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) ≤
      (2 * α / u₀) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-u) := by
    have h_div : 2 * α / (Real.exp (β * h) - 1) ≤ 2 * α / (β * h) := by gcongr
    have h2ab : 2 * α / (β * h) = (2 * α / u₀) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hbeta_h_eq]
      field_simp [hu₀_pos.ne', hN_half_pos.ne']
    rw [show -β * (N : ℝ) * h = -(β * (N : ℝ) * h) by ring, hbeta_N_h]
    calc (2 * α / (Real.exp (β * h) - 1)) * Real.exp (-u)
        ≤ (2 * α / (β * h)) * Real.exp (-u) := by gcongr
      _ = (2 * α / u₀) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-u) := by rw [h2ab]
  have hpt : ∀ x : ℝ, ‖f (x : ℂ) - sincApproxC f h N x‖ ≤
      C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d * β * N) ^ (1 / 2 : ℝ))) := by
    intro x
    rw [hu_rpow]
    calc ‖f (x : ℂ) - sincApproxC f h N x‖
        ≤ (2 * M / (Real.pi * d * (1 - Real.exp (-2 * Real.pi * d / h)))) *
            Real.exp (-Real.pi * d / h) +
            (2 * α / (Real.exp (β * h) - 1)) * Real.exp (-β * (N : ℝ) * h) :=
          norm_sub_sincApproxC_le_of_step hd hM0 hα.le hβ hfH1 hM hfexp hh N x
      _ ≤ (2 * M / (Real.pi * d * (1 - Real.exp (-2 * u₀)))) *
            (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-u) +
            (2 * α / u₀) * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-u) :=
          add_le_add hterm1 hterm2
      _ = C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-u) := by ring
  exact ⟨hpt, ciSup_le hpt⟩

/-- Real-valued specialization of Stenger's Sinc convergence theorem for `g : ℝ → ℝ` admitting
a holomorphic strip extension `F : ℂ → ℂ` in $H^1(\mathscr{D}_d)$ with real-line exponential
decay. -/
theorem stenger_sinc_convergence_real {g : ℝ → ℝ} {F : ℂ → ℂ} {α β d : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    (hgF : ∀ x : ℝ, F (x : ℂ) = (g x : ℂ))
    (hFH1 : IsStripHardyOne F d)
    (hFexp : ∀ x : ℝ, ‖F (x : ℂ)‖ ≤ α * Real.exp (-β * |x|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := stengerOptimalStep d β N
      (∀ x : ℝ, |g x - sincApprox g h N x| ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d * β * N) ^ (1 / 2 : ℝ)))) ∧
      (⨆ x : ℝ, |g x - sincApprox g h N x|) ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d * β * N) ^ (1 / 2 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := stenger_sinc_convergence hα hβ hd hFH1 hFexp
  refine ⟨C, hC0, fun N hN ↦ ?_⟩
  obtain ⟨hpt, hsup⟩ := hC N hN
  have heq : ∀ x : ℝ, |g x - sincApprox g (stengerOptimalStep d β N) N x| =
      ‖F (x : ℂ) - sincApproxC F (stengerOptimalStep d β N) N x‖ := by
    intro x
    have happrox : sincApproxC F (stengerOptimalStep d β N) N x =
        ((sincApprox g (stengerOptimalStep d β N) N x : ℝ) : ℂ) := by
      simp only [sincApproxC_def, sincApprox_def, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.ofReal_mul, hgF]
    rw [hgF x, happrox, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [heq]
  exact ⟨hpt, hsup⟩

/-! ### 3. Coordinate-Transformed Sinc Convergence on `(a, b)` and `[a, b]` -/

/-- Coordinate-transformed truncated Sinc approximant
$\sum_{j=-N}^N f(\psi(j h))\,S(j, h)(\psi^{-1}(x))$. -/
@[expose]
noncomputable def transformedSincApprox (f ψ ψInv : ℝ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  sincApprox (f ∘ ψ) h N (ψInv x)

/-- Defining formula for `PaperLib.Approximation.transformedSincApprox`. -/
theorem transformedSincApprox_def (f ψ ψInv : ℝ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) :
    transformedSincApprox f ψ ψInv h N x =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (ψ (j * h)) * sincSeries j h (ψInv x) := rfl

/-- Continuity of `PaperLib.Approximation.transformedSincApprox` whenever `ψInv` is continuous. -/
@[fun_prop]
theorem continuous_transformedSincApprox (f ψ : ℝ → ℝ) {ψInv : ℝ → ℝ}
    (hψInv : Continuous ψInv) (h : ℝ) (N : ℕ) :
    Continuous (transformedSincApprox f ψ ψInv h N) := by
  have hsum : transformedSincApprox f ψ ψInv h N =
      fun x ↦ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (ψ (j * h)) * sincSeries j h (ψInv x) :=
    funext (transformedSincApprox_def f ψ ψInv h N)
  rw [hsum]
  fun_prop

/-- Zero-extended closed-interval variant of `PaperLib.Approximation.transformedSincApprox` on
`[a, b]`: uses `transformedSincApprox` on `(a, b)` and `0` at the endpoints `x = a` and
`x = b`. -/
@[expose]
noncomputable def closedTransformedSincApprox (f ψ ψInv : ℝ → ℝ) (a b h : ℝ) (N : ℕ) (x : ℝ) :
    ℝ :=
  if x ∈ Set.Ioo a b then transformedSincApprox f ψ ψInv h N x else 0

/-- Defining formula for `PaperLib.Approximation.closedTransformedSincApprox`. -/
theorem closedTransformedSincApprox_def (f ψ ψInv : ℝ → ℝ) (a b h : ℝ) (N : ℕ) (x : ℝ) :
    closedTransformedSincApprox f ψ ψInv a b h N x =
      if x ∈ Set.Ioo a b then transformedSincApprox f ψ ψInv h N x else 0 := rfl

/-- Evaluation of `PaperLib.Approximation.closedTransformedSincApprox` at interior points
`x ∈ Set.Ioo a b`. -/
theorem closedTransformedSincApprox_of_mem_Ioo {f ψ ψInv : ℝ → ℝ} {a b h : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ioo a b) :
    closedTransformedSincApprox f ψ ψInv a b h N x = transformedSincApprox f ψ ψInv h N x := by
  simp [closedTransformedSincApprox_def, hx]

/-- Vanishing of `PaperLib.Approximation.closedTransformedSincApprox` outside `Set.Ioo a b`. -/
theorem closedTransformedSincApprox_of_notMem_Ioo {f ψ ψInv : ℝ → ℝ} {a b h : ℝ} {N : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ioo a b) :
    closedTransformedSincApprox f ψ ψInv a b h N x = 0 := by
  simp [closedTransformedSincApprox_def, hx]

/-- **Coordinate-Transformed Sinc Convergence Theorem on `(a, b)`**: if $\psi : \mathbb{R} \to
(a, b)$ is a bijection with inverse $\psi^{-1}$ and $f \circ \psi$ extends holomorphically to
$H^1(\mathscr{D}_{d'})$ with exponential decay `α' exp(-β' |ξ|)` (`α', β', d' > 0`), then for
`h = √(π d' / (β' N))` (`N ≥ 1`),
$$\sup_{a < x < b} \left|f(x) - \sum_{j=-N}^N f(\psi(j h))\,S(j, h)(\psi^{-1}(x))\right|
\le C N^{1/2} \exp\left[-(\pi d' \beta' N)^{1/2}\right].$$ -/
theorem transformed_sinc_convergence {f ψ ψInv : ℝ → ℝ} {F : ℂ → ℂ} {a b α' β' d' : ℝ}
    (hα' : 0 < α') (hβ' : 0 < β') (hd' : 0 < d')
    (hψ_mem : ∀ ξ : ℝ, ψ ξ ∈ Set.Ioo a b)
    (hψ_right : ∀ x ∈ Set.Ioo a b, ψ (ψInv x) = x)
    (hF_eq : ∀ ξ : ℝ, F (ξ : ℂ) = (f (ψ ξ) : ℂ))
    (hFH1 : IsStripHardyOne F d')
    (hFexp : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ α' * Real.exp (-β' * |ξ|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := stengerOptimalStep d' β' N
      (∀ x ∈ Set.Ioo a b, |f x - transformedSincApprox f ψ ψInv h N x| ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ)))) ∧
      (⨆ x : Set.Ioo a b, |f x - transformedSincApprox f ψ ψInv h N x|) ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := stenger_sinc_convergence_real hα' hβ' hd' hF_eq hFH1 hFexp
  refine ⟨C, hC0, fun N hN ↦ ?_⟩
  obtain ⟨hpt, _⟩ := hC N hN
  have hpt_Ioo : ∀ x ∈ Set.Ioo a b,
      |f x - transformedSincApprox f ψ ψInv (stengerOptimalStep d' β' N) N x| ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ))) := by
    intro x hx
    change |f x - sincApprox (fun y ↦ f (ψ y)) (stengerOptimalStep d' β' N) N (ψInv x)| ≤ _
    nth_rw 1 [← hψ_right x hx]
    exact hpt (ψInv x)
  have : Nonempty (Set.Ioo a b) := ⟨⟨ψ 0, hψ_mem 0⟩⟩
  exact ⟨hpt_Ioo, ciSup_le fun ⟨x, hx⟩ ↦ hpt_Ioo x hx⟩

/-- **Endpoint-Zero-Extended Closed-Interval Sinc Convergence Theorem on `[a, b]`**: under the
hypotheses of `PaperLib.Approximation.transformed_sinc_convergence` together with `f a = 0` and
`f b = 0`, zero-extending the transformed Sinc approximant at the endpoints yields uniform
convergence over the entire closed interval `[a, b]`. -/
theorem transformed_sinc_convergence_closed {f ψ ψInv : ℝ → ℝ} {F : ℂ → ℂ} {a b α' β' d' : ℝ}
    (hα' : 0 < α') (hβ' : 0 < β') (hd' : 0 < d')
    (hψ_mem : ∀ ξ : ℝ, ψ ξ ∈ Set.Ioo a b)
    (hψ_right : ∀ x ∈ Set.Ioo a b, ψ (ψInv x) = x)
    (hfa : f a = 0) (hfb : f b = 0)
    (hF_eq : ∀ ξ : ℝ, F (ξ : ℂ) = (f (ψ ξ) : ℂ))
    (hFH1 : IsStripHardyOne F d')
    (hFexp : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ α' * Real.exp (-β' * |ξ|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := stengerOptimalStep d' β' N
      (∀ x ∈ Set.Icc a b, |f x - closedTransformedSincApprox f ψ ψInv a b h N x| ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ)))) ∧
      (⨆ x : Set.Icc a b, |f x - closedTransformedSincApprox f ψ ψInv a b h N x|) ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := transformed_sinc_convergence hα' hβ' hd' hψ_mem hψ_right hF_eq hFH1 hFexp
  have hab : a < b := (hψ_mem 0).1.trans (hψ_mem 0).2
  refine ⟨C, hC0, fun N hN ↦ ?_⟩
  obtain ⟨hpt_Ioo, _⟩ := hC N hN
  have hpt_Icc : ∀ x ∈ Set.Icc a b,
      |f x - closedTransformedSincApprox f ψ ψInv a b (stengerOptimalStep d' β' N) N x| ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ))) := by
    intro x hx
    by_cases hxIoo : x ∈ Set.Ioo a b
    · rw [closedTransformedSincApprox_of_mem_Ioo hxIoo]
      exact hpt_Ioo x hxIoo
    · have hfx : f x = 0 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · exact hfa
        · rcases eq_or_lt_of_le hx.2 with rfl | hxb
          · exact hfb
          · exact False.elim (hxIoo ⟨hax, hxb⟩)
      rw [closedTransformedSincApprox_of_notMem_Ioo hxIoo, hfx, sub_zero, abs_zero]
      positivity
  have : Nonempty (Set.Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab.le⟩⟩
  exact ⟨hpt_Icc, ciSup_le fun ⟨x, hx⟩ ↦ hpt_Icc x hx⟩

/-! ### 4. Canonical Log-Ratio Coordinate Transformation -/

/-- Canonical Sinc log-ratio coordinate map $\psi(\xi) = \frac{a + b \mathrm{e}^\xi}{1 +
\mathrm{e}^\xi}$ mapping $\mathbb{R}$ bijectively onto $(a, b)$. -/
@[expose]
noncomputable def logRatioTransform (a b ξ : ℝ) : ℝ :=
  (a + b * Real.exp ξ) / (1 + Real.exp ξ)

/-- Defining formula for `PaperLib.Approximation.logRatioTransform`. -/
theorem logRatioTransform_def (a b ξ : ℝ) :
    logRatioTransform a b ξ = (a + b * Real.exp ξ) / (1 + Real.exp ξ) := rfl

/-- Inverse log-ratio map $\psi^{-1}(x) = \log\!\left(\frac{x - a}{b - x}\right)$ mapping
$(a, b)$ bijectively onto $\mathbb{R}$. -/
@[expose]
noncomputable def logRatioInv (a b x : ℝ) : ℝ :=
  Real.log ((x - a) / (b - x))

/-- Defining formula for `PaperLib.Approximation.logRatioInv`. -/
theorem logRatioInv_def (a b x : ℝ) :
    logRatioInv a b x = Real.log ((x - a) / (b - x)) := rfl

/-- `PaperLib.Approximation.logRatioTransform` maps every `ξ : ℝ` into `Set.Ioo a b` when
`a < b`. -/
theorem logRatioTransform_mem_Ioo {a b : ℝ} (hab : a < b) (ξ : ℝ) :
    logRatioTransform a b ξ ∈ Set.Ioo a b := by
  have hexp : 0 < Real.exp ξ := Real.exp_pos ξ
  have hden : 0 < 1 + Real.exp ξ := by linarith
  rw [logRatioTransform_def, Set.mem_Ioo, lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> nlinarith

/-- Continuity of `PaperLib.Approximation.logRatioTransform a b` on `ℝ`. -/
@[fun_prop]
theorem continuous_logRatioTransform (a b : ℝ) : Continuous (logRatioTransform a b) := by
  have hfun : logRatioTransform a b = fun ξ ↦ (a + b * Real.exp ξ) / (1 + Real.exp ξ) :=
    funext (logRatioTransform_def a b)
  rw [hfun]
  exact (continuous_const.add (continuous_const.mul Real.continuous_exp)).div
    (continuous_const.add Real.continuous_exp) fun ξ ↦ by positivity

/-- Strict monotonicity of `PaperLib.Approximation.logRatioTransform a b` when `a < b`. -/
theorem strictMono_logRatioTransform {a b : ℝ} (hab : a < b) :
    StrictMono (logRatioTransform a b) := by
  intro x y hxy
  rw [logRatioTransform_def, logRatioTransform_def, ← sub_pos]
  have hx : 0 < 1 + Real.exp x := by positivity
  have hy : 0 < 1 + Real.exp y := by positivity
  have hdiff : (a + b * Real.exp y) / (1 + Real.exp y) - (a + b * Real.exp x) / (1 + Real.exp x) =
      (b - a) * (Real.exp y - Real.exp x) / ((1 + Real.exp y) * (1 + Real.exp x)) := by
    field_simp [hx.ne', hy.ne']
    ring
  rw [hdiff]
  exact div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr (Real.exp_lt_exp.mpr hxy)))
    (mul_pos hy hx)

/-- Continuity of `PaperLib.Approximation.logRatioInv a b` on `Set.Ioo a b`. -/
@[fun_prop]
theorem continuousOn_logRatioInv (a b : ℝ) :
    ContinuousOn (logRatioInv a b) (Set.Ioo a b) := by
  have hfun : logRatioInv a b = fun x ↦ Real.log ((x - a) / (b - x)) :=
    funext (logRatioInv_def a b)
  rw [hfun]
  refine ContinuousOn.log ?_ fun x hx ↦ ne_of_gt (div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
  exact (continuousOn_id.sub continuousOn_const).div (continuousOn_const.sub continuousOn_id)
    fun x hx ↦ (sub_pos.mpr hx.2).ne'

/-- Left inverse identity `logRatioInv a b (logRatioTransform a b ξ) = ξ` for `a < b`. -/
theorem logRatioInv_left_inv {a b : ℝ} (hab : a < b) (ξ : ℝ) :
    logRatioInv a b (logRatioTransform a b ξ) = ξ := by
  have hden : 1 + Real.exp ξ ≠ 0 := by positivity
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [logRatioInv_def, logRatioTransform_def]
  have hnum : (a + b * Real.exp ξ) / (1 + Real.exp ξ) - a =
      (b - a) * Real.exp ξ / (1 + Real.exp ξ) := by
    field_simp [hden]
    ring
  have hden2 : b - (a + b * Real.exp ξ) / (1 + Real.exp ξ) =
      (b - a) / (1 + Real.exp ξ) := by
    field_simp [hden]
    ring
  rw [hnum, hden2]
  have hratio : ((b - a) * Real.exp ξ / (1 + Real.exp ξ)) / ((b - a) / (1 + Real.exp ξ)) =
      Real.exp ξ := by
    field_simp [hden, hba]
  rw [hratio, Real.log_exp]

/-- Right inverse identity `logRatioTransform a b (logRatioInv a b x) = x` for
`x ∈ Set.Ioo a b`. -/
theorem logRatioTransform_right_inv {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    logRatioTransform a b (logRatioInv a b x) = x := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  rw [logRatioTransform_def, logRatioInv_def, Real.exp_log (div_pos hxa hbx)]
  field_simp [hbx.ne', show b - x + (x - a) ≠ 0 by linarith [hx.1, hx.2]]
  ring

/-- Value of `PaperLib.Approximation.logRatioTransform` at `ξ = 0` is the midpoint
`(a + b) / 2`. -/
@[simp]
theorem logRatioTransform_zero (a b : ℝ) : logRatioTransform a b 0 = (a + b) / 2 := by
  rw [logRatioTransform_def, Real.exp_zero]
  ring

/-- Value of `PaperLib.Approximation.logRatioInv` at the midpoint `(a + b) / 2` is `0`
(`a ≠ b`). -/
@[simp]
theorem logRatioInv_midpoint {a b : ℝ} (hab : a ≠ b) :
    logRatioInv a b ((a + b) / 2) = 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hnum : (a + b) / 2 - a = (b - a) / 2 := by ring
  have hden : b - (a + b) / 2 = (b - a) / 2 := by ring
  rw [logRatioInv_def, hnum, hden, div_self (div_ne_zero hba two_ne_zero), Real.log_one]

/-- Value of `PaperLib.Approximation.closedTransformedSincApprox` at the left endpoint `a`. -/
@[simp]
theorem closedTransformedSincApprox_left (f ψ ψInv : ℝ → ℝ) (a b h : ℝ) (N : ℕ) :
    closedTransformedSincApprox f ψ ψInv a b h N a = 0 := by
  simp [closedTransformedSincApprox_def]

/-- Value of `PaperLib.Approximation.closedTransformedSincApprox` at the right endpoint `b`. -/
@[simp]
theorem closedTransformedSincApprox_right (f ψ ψInv : ℝ → ℝ) (a b h : ℝ) (N : ℕ) :
    closedTransformedSincApprox f ψ ψInv a b h N b = 0 := by
  simp [closedTransformedSincApprox_def]

/-- Nodal interpolation of `PaperLib.Approximation.transformedSincApprox` at `ψ (k * h)` (`h ≠ 0`,
`-N ≤ k ≤ N`). -/
@[simp]
theorem transformedSincApprox_node (f ψ ψInv : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) {N : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) (hleft : ψInv (ψ (k * h)) = k * h) :
    transformedSincApprox f ψ ψInv h N (ψ (k * h)) = f (ψ (k * h)) := by
  rw [transformedSincApprox_def]
  have hterm : ∀ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      f (ψ (j * h)) * sincSeries j h (ψInv (ψ (k * h))) =
        if j = k then f (ψ (j * h)) else 0 := by
    intro j _
    rw [hleft, sincSeries_intCast_mul j k hh]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hk]

/-! ### 5. Non-Vacuity Check -/

example :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := stengerOptimalStep 1 1 N
      ∀ x : ℝ, ‖Complex.exp (-((x : ℂ) ^ 2)) -
          sincApproxC (fun z : ℂ ↦ Complex.exp (-z ^ 2)) h N x‖ ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * 1 * 1 * N) ^ (1 / 2 : ℝ))) := by
  have hdec : ∀ x : ℝ, ‖Complex.exp (-((x : ℂ) ^ 2))‖ ≤
      Real.exp (1 / 4) * Real.exp (-1 * |x|) := fun x ↦ by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_abs x, sq_nonneg (|x| - 1 / 2)]
  obtain ⟨C, hC0, hC⟩ :=
    stenger_sinc_convergence (Real.exp_pos _) one_pos one_pos
      (isStripHardyOne_gaussian one_pos) hdec
  exact ⟨C, hC0, fun N hN ↦ (hC N hN).1⟩

end PaperLib.Approximation

end
