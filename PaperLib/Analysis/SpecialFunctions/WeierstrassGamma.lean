module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Weierstrass Product for Reciprocal Gamma and Second Derivative at One

This module establishes the Weierstrass canonical-factor infinite product representation of
`1 / Γ` on `ℂ` and `ℝ`, together with the exact evaluation `Γ''(1) = γ^2 + π^2 / 6`, under
standard Lean axioms.

## Main declarations

- `Complex.multipliable_one_add_div_mul_exp`, `Complex.one_div_Gamma_eq_tprod`: unconditional
  convergence and Weierstrass product for `(Complex.Gamma s)⁻¹`.
- `Real.multipliable_one_add_div_mul_exp`, `Real.one_div_Gamma_eq_tprod`: unconditional
  convergence and Weierstrass product for `(Real.Gamma x)⁻¹`.
- `Complex.iteratedDeriv_two_Gamma_one`, `Real.iteratedDeriv_two_Gamma_one`: exact evaluation of
  `Γ''(1) = γ^2 + π^2 / 6` on `ℂ` and `ℝ`.
-/

public section

noncomputable section

open Finset Filter
open scoped Nat Topology

namespace Complex

private lemma norm_one_sub_mul_exp_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 - w) * exp w - 1‖ ≤ 3 * ‖w‖ ^ 2 := by
  have heq : (1 - w) * exp w - 1 = (exp w - 1 - w) - w * (exp w - 1) := by ring
  rw [heq]
  have h1 : ‖exp w - 1 - w‖ ≤ ‖w‖ ^ 2 := norm_exp_sub_one_sub_id_le hw
  have h2 : ‖w * (exp w - 1)‖ ≤ ‖w‖ * (2 * ‖w‖) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_exp_sub_one_le hw) (norm_nonneg w)
  have htri : ‖(exp w - 1 - w) - w * (exp w - 1)‖ ≤ ‖exp w - 1 - w‖ + ‖w * (exp w - 1)‖ :=
    norm_sub_le _ _
  linarith

/-- For every complex number `s`, the Weierstrass canonical-factor product
`∏' n : ℕ, (1 + s / (n + 1)) * exp (-s / (n + 1))` converges unconditionally. -/
theorem multipliable_one_add_div_mul_exp (s : ℂ) :
    Multipliable fun n : ℕ ↦ (1 + s / ((n : ℂ) + 1)) * exp (-s / ((n : ℂ) + 1)) := by
  have hrew : (fun n : ℕ ↦ (1 + s / ((n : ℂ) + 1)) * exp (-s / ((n : ℂ) + 1))) =
      fun n : ℕ ↦ 1 + ((1 + s / ((n : ℂ) + 1)) * exp (-s / ((n : ℂ) + 1)) - 1) := by
    ext n; ring
  rw [hrew]
  refine Complex.multipliable_one_add_of_summable ?_
  have hdom : Summable fun n : ℕ ↦ (3 * ‖s‖ ^ 2) / ((n : ℝ) + 1) ^ 2 := by
    have hinv : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
      have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa [Nat.cast_add, Nat.cast_one] using hs
    exact (hinv.mul_left (3 * ‖s‖ ^ 2)).congr fun n ↦ by ring
  refine hdom.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (⌈‖s‖⌉₊)] with n hn
  have hn' : (⌈‖s‖⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hceil : ‖s‖ ≤ (n : ℝ) + 1 := (Nat.le_ceil ‖s‖).trans (by linarith)
  have hw : ‖-s / ((n : ℂ) + 1)‖ ≤ 1 := by
    rw [norm_div, norm_neg, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
      simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)]
    exact (div_le_one (by positivity)).mpr hceil
  have heq : (1 + s / ((n : ℂ) + 1)) * exp (-s / ((n : ℂ) + 1)) - 1 =
      (1 - (-s / ((n : ℂ) + 1))) * exp (-s / ((n : ℂ) + 1)) - 1 := by ring
  rw [heq]
  have hbd := norm_one_sub_mul_exp_sub_one_le hw
  rw [norm_div, norm_neg, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1), div_pow] at hbd
  simpa [mul_div_assoc'] using hbd

private lemma gammaSeq_inv_eq (s : ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (GammaSeq s N)⁻¹ = s * exp (s * (((harmonic N : ℝ) - Real.log N : ℝ) : ℂ)) *
      ∏ n ∈ Finset.range N, ((1 + s / ((n : ℂ) + 1)) * exp (-s / ((n : ℂ) + 1))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfact_ne : (N ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hprod_j : ∏ j ∈ Finset.range (N + 1), (s + j) =
      s * (N ! : ℂ) * ∏ n ∈ Finset.range N, (1 + s / ((n : ℂ) + 1)) := by
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero]
    have hsplit : ∀ n ∈ Finset.range N,
        s + ((n + 1 : ℕ) : ℂ) = ((n : ℂ) + 1) * (1 + s / ((n : ℂ) + 1)) := fun n _ ↦ by
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hn]
      push_cast
      ring
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    have hfac : ∏ n ∈ Finset.range N, ((n : ℂ) + 1) = (N ! : ℂ) := by
      have hgen : ∀ M : ℕ, ∏ n ∈ Finset.range M, ((n : ℂ) + 1) = (M ! : ℂ) := fun M ↦ by
        induction M with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
          push_cast
          ring
      exact hgen N
    rw [hfac]
    ring
  have hexp_prod : ∏ n ∈ Finset.range N, exp (-s / ((n : ℂ) + 1)) =
      exp (-s * ((harmonic N : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [harmonic, Rat.cast_sum, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Rat.cast_inv, Rat.cast_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
    push_cast
    ring
  have hcpow_inv : ((N : ℂ) ^ s)⁻¹ = exp (-s * (Real.log N : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hN_ne, ← Complex.exp_neg,
      show Complex.log (N : ℂ) = (Real.log N : ℂ) by
        simp [Complex.ofReal_log hN_pos.le]]
    ring_nf
  rw [GammaSeq, inv_div, div_mul_eq_div_div, hprod_j]
  have hcancel : s * (N ! : ℂ) * (∏ n ∈ Finset.range N, (1 + s / ((n : ℂ) + 1))) /
      (N : ℂ) ^ s / (N ! : ℂ) =
      s * (∏ n ∈ Finset.range N, (1 + s / ((n : ℂ) + 1))) * ((N : ℂ) ^ s)⁻¹ := by
    field_simp [hfact_ne]
  rw [hcancel, hcpow_inv, Finset.prod_mul_distrib, hexp_prod]
  have hcomb : exp (s * (((harmonic N : ℝ) - Real.log N : ℝ) : ℂ)) *
      exp (-s * ((harmonic N : ℝ) : ℂ)) = exp (-s * (Real.log N : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    s * (∏ n ∈ Finset.range N, (1 + s / ((n : ℂ) + 1))) * exp (-s * (Real.log N : ℂ))
      = s * exp (-s * (Real.log N : ℂ)) *
          ∏ n ∈ Finset.range N, (1 + s / ((n : ℂ) + 1)) := by ring
    _ = s * (exp (s * (((harmonic N : ℝ) - Real.log N : ℝ) : ℂ)) *
          exp (-s * ((harmonic N : ℝ) : ℂ))) *
          ∏ n ∈ Finset.range N, (1 + s / ((n : ℂ) + 1)) := by rw [hcomb]
    _ = s * exp (s * (((harmonic N : ℝ) - Real.log N : ℝ) : ℂ)) *
          ((∏ n ∈ Finset.range N, (1 + s / ((n : ℂ) + 1))) *
            exp (-s * ((harmonic N : ℝ) : ℂ))) := by ring

/-- **Weierstrass product for the reciprocal complex Gamma function**:
for every `s : ℂ`,
`(Γ s)⁻¹ = s * exp (γ * s) * ∏' n : ℕ, (1 + s / (n + 1)) * exp (-s / (n + 1))`. -/
theorem one_div_Gamma_eq_tprod (s : ℂ) :
    (Gamma s)⁻¹ = s * exp ((Real.eulerMascheroniConstant : ℂ) * s) *
      ∏' n : ℕ, (1 + s / ((n : ℂ) + 1)) * exp (-s / ((n : ℂ) + 1)) := by
  by_cases hs : ∀ m : ℕ, s ≠ -(m : ℂ)
  · have hlhs : Tendsto (fun N : ℕ ↦ (GammaSeq s N)⁻¹) atTop (𝓝 (Gamma s)⁻¹) :=
      (GammaSeq_tendsto_Gamma s).inv₀ (Gamma_ne_zero hs)
    have hharm : Tendsto (fun N : ℕ ↦ s * exp (s * (((harmonic N : ℝ) - Real.log N : ℝ) : ℂ)))
        atTop (𝓝 (s * exp ((Real.eulerMascheroniConstant : ℂ) * s))) := by
      have h1 : Tendsto (fun N : ℕ ↦ (((harmonic N : ℝ) - Real.log N : ℝ) : ℂ)) atTop
          (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log
      have h2 := (Complex.continuous_exp.tendsto (s * (Real.eulerMascheroniConstant : ℂ))).comp
        ((tendsto_const_nhds (x := s)).mul h1)
      simpa [mul_comm s (Real.eulerMascheroniConstant : ℂ)] using
        (tendsto_const_nhds (x := s)).mul h2
    have hprod : Tendsto (fun N : ℕ ↦
          ∏ n ∈ Finset.range N, ((1 + s / ((n : ℂ) + 1)) * exp (-s / ((n : ℂ) + 1))))
        atTop (𝓝 (∏' n : ℕ, (1 + s / ((n : ℂ) + 1)) * exp (-s / ((n : ℂ) + 1)))) :=
      (multipliable_one_add_div_mul_exp s).hasProd.tendsto_prod_nat
    have hrhs : Tendsto (fun N : ℕ ↦ (GammaSeq s N)⁻¹) atTop
        (𝓝 (s * exp ((Real.eulerMascheroniConstant : ℂ) * s) *
          ∏' n : ℕ, (1 + s / ((n : ℂ) + 1)) * exp (-s / ((n : ℂ) + 1)))) := by
      refine (hharm.mul hprod).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (gammaSeq_inv_eq s hN).symm
    exact tendsto_nhds_unique hlhs hrhs
  · push Not at hs
    obtain ⟨m, rfl⟩ := hs
    rcases m with _ | k
    · simp [Gamma_zero]
    · have hG : (Gamma (-((k + 1 : ℕ) : ℂ)))⁻¹ = 0 := by
        rw [Gamma_neg_nat_eq_zero (k + 1), inv_zero]
      have hk_zero : (1 + (-((k + 1 : ℕ) : ℂ)) / ((k : ℂ) + 1)) *
          exp (-(-((k + 1 : ℕ) : ℂ)) / ((k : ℂ) + 1)) = 0 := by
        have hk_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have h1 : 1 + (-((k + 1 : ℕ) : ℂ)) / ((k : ℂ) + 1) = 0 := by
          push_cast
          field_simp [hk_ne]
          ring
        rw [h1, zero_mul]
      have htprod : (∏' n : ℕ, (1 + (-((k + 1 : ℕ) : ℂ)) / ((n : ℂ) + 1)) *
          exp (-(-((k + 1 : ℕ) : ℂ)) / ((n : ℂ) + 1))) = 0 := by
        have ht1 :=
          (multipliable_one_add_div_mul_exp (-((k + 1 : ℕ) : ℂ))).hasProd.tendsto_prod_nat
        have ht0 : Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N,
            ((1 + (-((k + 1 : ℕ) : ℂ)) / ((n : ℂ) + 1)) *
              exp (-(-((k + 1 : ℕ) : ℂ)) / ((n : ℂ) + 1)))) atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop k] with N hN
          exact (Finset.prod_eq_zero (Finset.mem_range.mpr hN) hk_zero).symm
        exact tendsto_nhds_unique ht1 ht0
      rw [hG, htprod, mul_zero]

/-- Second derivative of the complex Gamma function at `s = 1`:
`Γ''(1) = γ^2 + π^2 / 6`. -/
theorem iteratedDeriv_two_Gamma_one :
    iteratedDeriv 2 Gamma 1 = (Real.eulerMascheroniConstant : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 / 6 := by
  have hev : deriv Gamma =ᶠ[𝓝 (1 : ℂ)] fun s : ℂ ↦ Gamma s * digamma s := by
    have hne : ∀ᶠ s in 𝓝 (1 : ℂ), Gamma s ≠ 0 :=
      (differentiableAt_Gamma 1 (fun m hm ↦ by
        have hre := congrArg re hm
        simp only [one_re, neg_re, natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.eventually_ne (by simp)
    filter_upwards [hne] with s hs
    rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ hs]
  have hd : HasDerivAt (fun s : ℂ ↦ Gamma s * digamma s)
      ((-(Real.eulerMascheroniConstant : ℂ)) * (-(Real.eulerMascheroniConstant : ℂ)) +
        (1 : ℂ) * ((Real.pi : ℂ) ^ 2 / 6)) 1 := by
    have hG : HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) 1 := by
      simpa using hasDerivAt_Gamma_one
    have hdig_eq : polygamma 0 = digamma := funext polygamma_zero
    have hreg : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k hk ↦ by
      have hre := congrArg re hk
      simp only [add_re, one_re, natCast_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h0 : HasDerivAt (polygamma 0) (deriv (polygamma 0) 1) 1 :=
      (differentiableAt_polygamma 0 hreg).hasDerivAt
    have hd1 : deriv (polygamma 0) 1 = (Real.pi : ℂ) ^ 2 / 6 := by
      rw [hdig_eq, ← polygamma_one, polygamma_one_one]
    have hD : HasDerivAt digamma ((Real.pi : ℂ) ^ 2 / 6) 1 := by
      rw [← hdig_eq, ← hd1]
      exact h0
    simpa [Gamma_one, digamma_one] using hG.fun_mul hD
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd.deriv]
  ring

end Complex

namespace Real

/-- For every real number `x`, the Weierstrass canonical-factor product
`∏' n : ℕ, (1 + x / (n + 1)) * exp (-x / (n + 1))` converges unconditionally. -/
theorem multipliable_one_add_div_mul_exp (x : ℝ) :
    Multipliable fun n : ℕ ↦ (1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1)) := by
  have hrew : (fun n : ℕ ↦ (1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1))) =
      fun n : ℕ ↦ 1 + ((1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1)) - 1) := by
    ext n; ring
  rw [hrew]
  refine multipliable_one_add_of_summable ?_
  have hdom : Summable fun n : ℕ ↦ (3 * |x| ^ 2) / ((n : ℝ) + 1) ^ 2 := by
    have hinv : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
      have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa [Nat.cast_add, Nat.cast_one] using hs
    exact (hinv.mul_left (3 * |x| ^ 2)).congr fun n ↦ by ring
  refine hdom.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (⌈|x|⌉₊)] with n hn
  have hn' : (⌈|x|⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hceil : |x| ≤ (n : ℝ) + 1 := (Nat.le_ceil |x|).trans (by linarith)
  have hw : ‖-x / ((n : ℝ) + 1)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos]
    exact (div_le_one hpos).mpr hceil
  have h1 : ‖exp (-x / ((n : ℝ) + 1)) - 1 - (-x / ((n : ℝ) + 1))‖ ≤
      ‖-x / ((n : ℝ) + 1)‖ ^ 2 := Real.norm_exp_sub_one_sub_id_le hw
  have h2 : ‖exp (-x / ((n : ℝ) + 1)) - 1‖ ≤ 2 * ‖-x / ((n : ℝ) + 1)‖ := by
    have htri := norm_add_le (exp (-x / ((n : ℝ) + 1)) - 1 - (-x / ((n : ℝ) + 1)))
      (-x / ((n : ℝ) + 1))
    rw [sub_add_cancel] at htri
    nlinarith [norm_nonneg (-x / ((n : ℝ) + 1))]
  have heq : (1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1)) - 1 =
      (exp (-x / ((n : ℝ) + 1)) - 1 - (-x / ((n : ℝ) + 1))) -
        (-x / ((n : ℝ) + 1)) * (exp (-x / ((n : ℝ) + 1)) - 1) := by ring
  rw [heq]
  have hsub : ‖(exp (-x / ((n : ℝ) + 1)) - 1 - (-x / ((n : ℝ) + 1))) -
      (-x / ((n : ℝ) + 1)) * (exp (-x / ((n : ℝ) + 1)) - 1)‖ ≤
      3 * (|x| / ((n : ℝ) + 1)) ^ 2 := by
    have hm : ‖(-x / ((n : ℝ) + 1)) * (exp (-x / ((n : ℝ) + 1)) - 1)‖ ≤
        ‖-x / ((n : ℝ) + 1)‖ * (2 * ‖-x / ((n : ℝ) + 1)‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have hnorm : ‖-x / ((n : ℝ) + 1)‖ = |x| / ((n : ℝ) + 1) := by
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos]
    have htri := norm_sub_le (exp (-x / ((n : ℝ) + 1)) - 1 - (-x / ((n : ℝ) + 1)))
      ((-x / ((n : ℝ) + 1)) * (exp (-x / ((n : ℝ) + 1)) - 1))
    rw [hnorm] at h1 hm
    linarith
  simpa [div_pow, mul_div_assoc'] using hsub

/-- **Weierstrass product for the reciprocal real Gamma function**:
for every `x : ℝ`,
`(Γ x)⁻¹ = x * exp (γ * x) * ∏' n : ℕ, (1 + x / (n + 1)) * exp (-x / (n + 1))`. -/
theorem one_div_Gamma_eq_tprod (x : ℝ) :
    (Gamma x)⁻¹ = x * exp (eulerMascheroniConstant * x) *
      ∏' n : ℕ, (1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1)) := by
  have hp : HasProd (fun n : ℕ ↦
      (((1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1)) : ℝ) : ℂ))
      ((∏' n : ℕ, (1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    have hreal := (multipliable_one_add_div_mul_exp x).hasProd
    have hc : Tendsto (fun s : Finset ℕ ↦ ((∏ n ∈ s,
        ((1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1))) : ℝ) : ℂ)) atTop
        (𝓝 ((∏' n : ℕ, (1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1)) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hreal
    simpa [HasProd, Complex.ofReal_prod] using hc
  have htprod : ((∏' n : ℕ, (1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1)) : ℝ) : ℂ) =
      ∏' n : ℕ, (1 + (x : ℂ) / ((n : ℂ) + 1)) * Complex.exp (-(x : ℂ) / ((n : ℂ) + 1)) := by
    have hp' : HasProd (fun n : ℕ ↦
        (1 + (x : ℂ) / ((n : ℂ) + 1)) * Complex.exp (-(x : ℂ) / ((n : ℂ) + 1)))
        ((∏' n : ℕ, (1 + x / ((n : ℝ) + 1)) * exp (-x / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
      refine hp.congr fun n ↦ ?_
      push_cast
      rfl
    exact hp'.tprod_eq.symm
  rw [← Complex.ofReal_inj]
  push_cast
  rw [← Complex.Gamma_ofReal, htprod]
  simpa [Complex.ofReal_mul] using Complex.one_div_Gamma_eq_tprod (x : ℂ)

/-- Second derivative of the real Gamma function at `x = 1`:
`Γ''(1) = γ^2 + π^2 / 6`. -/
theorem iteratedDeriv_two_Gamma_one :
    iteratedDeriv 2 Gamma 1 = eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  have hre_eq : (fun x : ℝ ↦ (Complex.Gamma (x : ℂ)).re) = Gamma := by
    ext x; rw [Complex.Gamma_ofReal, Complex.ofReal_re]
  have h1 : deriv Gamma =ᶠ[𝓝 (1 : ℝ)] fun x : ℝ ↦ (deriv Complex.Gamma (x : ℂ)).re := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx_pos : 0 < x := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      linarith
    have hx_ne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hc : HasDerivAt Complex.Gamma (deriv Complex.Gamma (x : ℂ)) (x : ℂ) :=
      (Complex.differentiableAt_Gamma (x : ℂ) hx_ne).hasDerivAt
    have hr : HasDerivAt Gamma (deriv Complex.Gamma (x : ℂ)).re x := by
      have hr0 := hc.real_of_complex
      simpa [hre_eq] using hr0
    exact hr.deriv
  have hd_diff : DifferentiableAt ℂ (deriv Complex.Gamma) 1 := by
    have hball : DifferentiableOn ℂ Complex.Gamma (Metric.ball (1 : ℂ) (1 / 2)) := by
      intro z hz
      refine (Complex.differentiableAt_Gamma z fun m hm ↦ ?_).differentiableWithinAt
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hre := Complex.abs_re_le_norm (z - 1)
      rw [Complex.sub_re, Complex.one_re] at hre
      have hz_re : (1 / 2 : ℝ) < z.re := by linarith [(abs_lt.mp (hre.trans_lt hz)).1]
      have hzm := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hzm
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (hball.deriv Metric.isOpen_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
  have h2 : HasDerivAt (fun x : ℝ ↦ (deriv Complex.Gamma (x : ℂ)).re)
      (iteratedDeriv 2 Complex.Gamma 1).re 1 := by
    have hc : HasDerivAt (deriv Complex.Gamma) (iteratedDeriv 2 Complex.Gamma 1) 1 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hd_diff.hasDerivAt
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1 hc.comp_ofReal
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq, h2.deriv,
    Complex.iteratedDeriv_two_Gamma_one]
  norm_cast

end Real
