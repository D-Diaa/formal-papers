module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import Mathlib.Analysis.Complex.Liouville

/-!
# Algebraic Singularity Transfer and Knuth--Wilf Darboux Asymptotics

This module formalizes the one-singularity algebraic Darboux transfer theorem on the complex unit
disk following G. Darboux (1878) and the short differentiation-and-Cauchy-estimate proof of
D. E. Knuth and H. S. Wilf (1989), together with rescaling to an arbitrary dominant singularity
$z_0 \neq 0$, explicit square-root ($\beta = 1/2$) specializations, multiplicative $(1 + O(1/n))$
refinements, and Cauchy--Hadamard root-test limits.

## Main declarations

* `Asymptotics.darbouxBinomCoeff`, `Asymptotics.darbouxBinomCoeff_def`,
  `Asymptotics.hasFPowerSeriesOnBall_one_sub_cpow`, `Asymptotics.hasSum_darbouxBinomCoeff`,
  `Asymptotics.darbouxBinomCoeff_eq_gamma_div`, `Asymptotics.isBigO_darbouxBinomCoeff_sub`:
  Taylor coefficients $(-1)^n \binom{\beta}{n}$ of $(1 - z)^\beta$ on the open unit disk, their
  exact Gamma-ratio representation away from $\beta \in \mathbb{N}$, and their
  $O(n^{-\mathrm{Re}\,\beta - 2})$ Stirling asymptotic expansion.
* `Asymptotics.isBigO_darboux_unit_disk`, `Asymptotics.isBigO_darboux_unit_disk_div_sub_one`,
  `Asymptotics.tendsto_darboux_unit_disk_root`, `Asymptotics.limsup_darboux_unit_disk_root`:
  Knuth--Wilf Darboux singularity transfer for functions holomorphic on a neighborhood of
  $\{z \in \mathbb{C} : \|z\| \le 1 \wedge z \neq 1\}$ with local algebraic branch expansion
  $f(z) = f_0(z) + (1 - z)^\beta f_1(z)$ near $z = 1$.
* `Complex.gamma_neg_one_half`, `Asymptotics.isBigO_darboux_at_point`,
  `Asymptotics.isBigO_darboux_at_point_div_sub_one`, `Asymptotics.tendsto_darboux_at_point_root`,
  `Asymptotics.limsup_darboux_at_point_root`, `Asymptotics.isBigO_darboux_sqrt_at_one`,
  `Asymptotics.isBigO_darboux_sqrt_at_one_div_sub_one`,
  `Asymptotics.tendsto_darboux_sqrt_at_one_root`, `Asymptotics.limsup_darboux_sqrt_at_one_root`,
  `Asymptotics.isBigO_darboux_sqrt_at_point`,
  `Asymptotics.isBigO_darboux_sqrt_at_point_div_sub_one`,
  `Asymptotics.tendsto_darboux_sqrt_at_point_root`,
  `Asymptotics.limsup_darboux_sqrt_at_point_root`: rescaled singularity transfer at $z_0 \neq 0$
  and square-root ($\beta = 1/2$, $\Gamma(-1/2) = -2\sqrt{\pi}$) specializations.
* `Asymptotics.isBigO_darbouxBinomCoeff_one_half_sub`,
  `Asymptotics.tendsto_darbouxBinomCoeff_one_half_root`,
  `Asymptotics.tendsto_darbouxBinomCoeff_one_root_zero`,
  `Asymptotics.not_tendsto_darbouxBinomCoeff_one_root`,
  `Asymptotics.not_isBigO_darbouxBinomCoeff_one_div_sub_one`: concrete positive witness at
  $\beta = 1/2$ and sharpness witnesses at $\beta = 1 \in \mathbb{N}$.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology NNReal ENNReal

namespace Complex

/-- Exact evaluation $\Gamma(-1/2) = -2\sqrt{\pi}$ obtained from the functional equation
$\Gamma(-1/2 + 1) = (-1/2)\Gamma(-1/2)$ and $\Gamma(1/2) = \sqrt{\pi}$. -/
theorem gamma_neg_one_half : Complex.Gamma (-1 / 2 : ℂ) = -2 * (Real.sqrt Real.pi : ℂ) := by
  have h1 : Complex.Gamma ((-1 / 2 : ℂ) + 1) = (-1 / 2 : ℂ) * Complex.Gamma (-1 / 2 : ℂ) :=
    Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
  rw [show (-1 / 2 : ℂ) + 1 = (1 / 2 : ℂ) by norm_num, Complex.Gamma_one_half_eq] at h1
  have hpi : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [hpi] at h1
  linear_combination -2 * h1.symm

end Complex

namespace Asymptotics

/-! ### 1. Complex Binomial Taylor Coefficients and Gamma-Ratio Asymptotics -/

/-- The $n$-th Maclaurin coefficient $(-1)^n \binom{\beta}{n}$ of the principal complex binomial
branch $(1 - z)^\beta$ on the open unit disk $\|z\| < 1$. -/
noncomputable def darbouxBinomCoeff (β : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Ring.choose β n

/-- Definitional unfolding of `Asymptotics.darbouxBinomCoeff`. -/
theorem darbouxBinomCoeff_def (β : ℂ) (n : ℕ) :
    darbouxBinomCoeff β n = (-1 : ℂ) ^ n * Ring.choose β n :=
  rfl

/-- Representation of `darbouxBinomCoeff β n` via `Ring.multichoose (-β) n`. -/
theorem darbouxBinomCoeff_eq_multichoose (β : ℂ) (n : ℕ) :
    darbouxBinomCoeff β n = Ring.multichoose (-β) n := by
  rw [darbouxBinomCoeff_def, ← neg_neg β, Ring.choose_neg' (-β) n, neg_neg, Units.smul_def,
    zsmul_eq_mul]
  simp [Int.negOnePow_def, ← mul_assoc, ← mul_pow]

/-- Representation of `darbouxBinomCoeff β n` via `Ring.choose (n - β - 1) n`. -/
theorem darbouxBinomCoeff_eq_choose_sub (β : ℂ) (n : ℕ) :
    darbouxBinomCoeff β n = Ring.choose ((n : ℂ) - β - 1) n := by
  rw [darbouxBinomCoeff_eq_multichoose, Ring.multichoose_eq]
  congr 1
  ring

@[simp, grind =]
theorem darbouxBinomCoeff_zero (β : ℂ) : darbouxBinomCoeff β 0 = 1 := by
  simp [darbouxBinomCoeff_def]

@[simp, grind =]
theorem darbouxBinomCoeff_one (β : ℂ) : darbouxBinomCoeff β 1 = -β := by
  simp [darbouxBinomCoeff_def]

/-- Multiplicative step recurrence
`darbouxBinomCoeff β (n + 1) = darbouxBinomCoeff β n * ((n - β) / (n + 1))`. -/
theorem darbouxBinomCoeff_succ (β : ℂ) (n : ℕ) :
    darbouxBinomCoeff β (n + 1) = darbouxBinomCoeff β n * (((n : ℂ) - β) / ((n : ℂ) + 1)) := by
  rw [darbouxBinomCoeff_eq_multichoose, darbouxBinomCoeff_eq_multichoose]
  have hfac_succ : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (-β) (n + 1)
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (-β) n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_succ_right,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
    ← Polynomial.ascPochhammer_smeval_eq_eval, ← h2, nsmul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  apply mul_left_cancel₀ hfac_succ
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    ((n : ℂ) + 1) * (n.factorial : ℂ) * Ring.multichoose (-β) (n + 1) =
        (n.factorial : ℂ) * Ring.multichoose (-β) n * (-β + (n : ℂ)) := h1
    _ = ((n : ℂ) + 1) * (n.factorial : ℂ) *
          (Ring.multichoose (-β) n * (((n : ℂ) - β) / ((n : ℂ) + 1))) := by
        field_simp [hn1]
        ring

@[simp, grind =]
theorem darbouxBinomCoeff_natCast (k n : ℕ) :
    darbouxBinomCoeff (k : ℂ) n = (-1 : ℂ) ^ n * (Nat.choose k n : ℂ) := by
  rw [darbouxBinomCoeff_def, Ring.choose_natCast]

/-- When $\beta = k \in \mathbb{N}$ is a nonnegative integer, $(1 - z)^k$ is a polynomial of degree
$k$, so its Maclaurin coefficients vanish for all $n > k$. -/
theorem darbouxBinomCoeff_natCast_of_lt {k n : ℕ} (h : k < n) :
    darbouxBinomCoeff (k : ℂ) n = 0 := by
  rw [darbouxBinomCoeff_natCast, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero]

/-- On the open unit disk `Metric.eball (0 : ℂ) 1`, the principal power `(1 - z) ^ β` has formal
power series `FormalMultilinearSeries.ofScalars ℂ (darbouxBinomCoeff β)` centered at `0`. -/
theorem hasFPowerSeriesOnBall_one_sub_cpow (β : ℂ) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ (1 - z) ^ β)
      (.ofScalars ℂ (darbouxBinomCoeff β)) 0 1 := by
  convert Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (-β) using 1
  · ext z
    rw [one_div, Complex.cpow_neg, inv_inv]
  · congr 1
    ext n
    rw [darbouxBinomCoeff_eq_choose_sub]
    congr 1
    ring

/-- Pointwise Maclaurin series expansion `(1 - z) ^ β = ∑' n, darbouxBinomCoeff β n * z ^ n` on the
open unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_darbouxBinomCoeff (β : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ darbouxBinomCoeff β n * z ^ n) ((1 - z) ^ β) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    (hasFPowerSeriesOnBall_one_sub_cpow β).hasSum hmem

/-- `tsum` form of `Asymptotics.hasSum_darbouxBinomCoeff` on `Metric.ball (0 : ℂ) 1`. -/
theorem tsum_darbouxBinomCoeff (β : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑' n : ℕ, darbouxBinomCoeff β n * z ^ n) = (1 - z) ^ β :=
  (hasSum_darbouxBinomCoeff β hz).tsum_eq

/-- Exact Gamma-function representation of `darbouxBinomCoeff β n` for $\beta \notin \mathbb{N}$:
$$\mathrm{darbouxBinomCoeff}(\beta, n) = \frac{\Gamma(n - \beta)}{\Gamma(-\beta)\,\Gamma(n + 1)}.$$
-/
theorem darbouxBinomCoeff_eq_gamma_div {β : ℂ} (hβ : ∀ k : ℕ, β ≠ k) (n : ℕ) :
    darbouxBinomCoeff β n =
      Complex.Gamma ((n : ℂ) - β) / (Complex.Gamma (-β) * Complex.Gamma ((n : ℂ) + 1)) := by
  have hGβ : Complex.Gamma (-β) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro k hk
    exact hβ k (neg_inj.mp hk)
  induction n with
  | zero =>
    simp only [darbouxBinomCoeff_zero, Nat.cast_zero, zero_sub, zero_add, Complex.Gamma_one,
      mul_one, div_self hGβ]
  | succ n ih =>
    have hsub_ne : (n : ℂ) - β ≠ 0 := sub_ne_zero.mpr (Ne.symm (hβ n))
    have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hGn1_ne : Complex.Gamma ((n : ℂ) + 1) ≠ 0 := by
      apply Complex.Gamma_ne_zero_of_re_pos
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      positivity
    rw [darbouxBinomCoeff_succ, ih, Nat.cast_add, Nat.cast_one,
      show (n : ℂ) + 1 - β = ((n : ℂ) - β) + 1 by ring,
      Complex.Gamma_add_one ((n : ℂ) - β) hsub_ne,
      Complex.Gamma_add_one ((n : ℂ) + 1) hn1_ne]
    field_simp [hGβ, hn1_ne, hGn1_ne]

/-- Stirling Gamma-ratio asymptotic expansion of `darbouxBinomCoeff β n` for every
$\beta \in \mathbb{C} \setminus \mathbb{N}$:
$$\mathrm{darbouxBinomCoeff}(\beta, n) - \frac{n^{-\beta - 1}}{\Gamma(-\beta)}
  = O\!\left(n^{-\mathrm{Re}\,\beta - 2}\right).$$ -/
theorem isBigO_darbouxBinomCoeff_sub {β : ℂ} (hβ : ∀ k : ℕ, β ≠ k) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦ darbouxBinomCoeff β n - (Complex.Gamma (-β))⁻¹ * (n : ℂ) ^ (-β - 1))
      (fun n : ℕ ↦ (n : ℝ) ^ (-β.re - 2)) := by
  set R : ℝ := max ‖-β‖ 1
  have hR : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
  have ha : ‖-β‖ ≤ R := le_max_left _ _
  have hb : ‖(1 : ℂ)‖ ≤ R := by
    rw [norm_one]
    exact le_max_right _ _
  set C : ℝ := ‖(Complex.Gamma (-β))⁻¹‖ * (16 + 12 * R ^ 2 + 4 * R)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max ⌈8 + 6 * R ^ 2 + 2 * R⌉₊ 1)] with n hn
  have hn_ceil : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ 1).trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mp ((le_max_right _ 1).trans hn)
  rw [darbouxBinomCoeff_eq_gamma_div hβ n]
  have hrew :
      Complex.Gamma ((n : ℂ) - β) / (Complex.Gamma (-β) * Complex.Gamma ((n : ℂ) + 1)) -
          (Complex.Gamma (-β))⁻¹ * (n : ℂ) ^ (-β - 1) =
        (Complex.Gamma (-β))⁻¹ *
          (Complex.Gamma ((n : ℂ) + (-β)) / Complex.Gamma ((n : ℂ) + 1) -
            (n : ℂ) ^ ((-β) - 1)) := by
    rw [sub_eq_add_neg (n : ℂ) β, div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
    ring
  rw [hrew, norm_mul]
  have hgam := PaperLib.Complex.norm_gamma_ratio_sub_cpow_le hR hn_ceil ha hb
  have hcpow_norm : ‖(n : ℂ) ^ (-β - 1)‖ / (n : ℝ) = (n : ℝ) ^ (-β.re - 2) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hrpow_pos : 0 < (n : ℝ) ^ (-β.re - 2) := Real.rpow_pos_of_pos hn_pos _
  rw [Real.norm_of_nonneg hrpow_pos.le]
  calc
    ‖(Complex.Gamma (-β))⁻¹‖ *
        ‖Complex.Gamma ((n : ℂ) + -β) / Complex.Gamma ((n : ℂ) + 1) - (n : ℂ) ^ (-β - 1)‖ ≤
        ‖(Complex.Gamma (-β))⁻¹‖ *
          ((16 + 12 * R ^ 2 + 4 * R) * ‖(n : ℂ) ^ (-β - 1)‖ / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hgam (norm_nonneg _)
    _ = C * (‖(n : ℂ) ^ (-β - 1)‖ / (n : ℝ)) := by ring
    _ = C * (n : ℝ) ^ (-β.re - 2) := by rw [hcpow_norm]

/-! ### 2. Knuth--Wilf Darboux Singularity Transfer on the Unit Disk -/

private noncomputable def negDslopeAtOne (u : ℂ → ℂ) : ℂ → ℂ :=
  fun z ↦ -dslope u 1 z

private lemma apply_eq_add_one_sub_mul_negDslopeAtOne (u : ℂ → ℂ) (z : ℂ) :
    u z = u 1 + (1 - z) * negDslopeAtOne u z := by
  have h := sub_smul_dslope u 1 z
  simp only [negDslopeAtOne, smul_eq_mul] at h ⊢
  linear_combination -h

private lemma iterate_negDslopeAtOne_expansion (u : ℂ → ℂ) (K : ℕ) (z : ℂ) :
    u z = (∑ j ∈ Finset.range K, (negDslopeAtOne^[j] u 1) * (1 - z) ^ j) +
      (1 - z) ^ K * (negDslopeAtOne^[K] u z) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', pow_succ]
    nth_rw 1 [ih]
    have hstep := apply_eq_add_one_sub_mul_negDslopeAtOne (negDslopeAtOne^[K] u) z
    linear_combination (1 - z) ^ K * hstep

private lemma analyticOnNhd_iterate_negDslopeAtOne {u : ℂ → ℂ} {s : Set ℂ}
    (hu : AnalyticOnNhd ℂ u s) (k : ℕ) :
    AnalyticOnNhd ℂ (negDslopeAtOne^[k] u) s := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro z hz
    exact (ih.dslope 1 z hz).neg

private lemma differentiableOn_iteratedDeriv_of_isOpen {h : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k h) U := by
  rw [iteratedDeriv_eq_iterate]
  induction k with
  | zero => exact hh
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv hU

private noncomputable def oneSubCpowDerivCoeff (α : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => oneSubCpowDerivCoeff α k * (-(α - (k : ℂ)))

private lemma iteratedDeriv_one_sub_cpow {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    (α : ℂ) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ (1 - w) ^ α) z =
      oneSubCpowDerivCoeff α k * (1 - z) ^ (α - (k : ℂ)) := by
  have hopen : IsOpen {w : ℂ | 1 - w ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have heq : Set.EqOn (iteratedDeriv k (fun w : ℂ ↦ (1 - w) ^ α))
      (fun w ↦ oneSubCpowDerivCoeff α k * (1 - w) ^ (α - (k : ℂ)))
      {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
    induction k with
    | zero =>
      intro w _
      simp [oneSubCpowDerivCoeff]
    | succ k ih =>
      intro w hw
      rw [iteratedDeriv_succ]
      have hloc : deriv (iteratedDeriv k (fun u : ℂ ↦ (1 - u) ^ α)) w =
          deriv (fun u : ℂ ↦ oneSubCpowDerivCoeff α k * (1 - u) ^ (α - (k : ℂ))) w :=
        Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hw) ih)
      rw [hloc, deriv_const_mul_field']
      dsimp only
      have hd : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ (α - (k : ℂ)))
          ((α - (k : ℂ)) * (1 - w) ^ ((α - (k : ℂ)) - 1) * (-1)) w := by
        have hsub : HasDerivAt (fun u : ℂ ↦ 1 - u) (-1) w := by
          simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
        exact hsub.cpow_const hw
      rw [hd.deriv, oneSubCpowDerivCoeff, Nat.cast_add, Nat.cast_one,
        show α - ((k : ℂ) + 1) = (α - (k : ℂ)) - 1 by ring]
      ring
  exact heq hz

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_sub_mem_slitPlane_of_norm_le_one_ne_one {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  rcases h with ⟨hre, him⟩
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
    neg_eq_zero] at hre him
  have hre_le : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have hre1 : z.re = 1 := le_antisymm hre_le (by linarith)
  apply hne
  apply Complex.ext
  · simpa using hre1
  · simpa using him

private lemma hasFPowerSeriesOnBall_of_hasSum_ball_one {r : ℕ → ℂ} {g : ℂ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ r n * z ^ n) (g z)) :
    HasFPowerSeriesOnBall g (.ofScalars ℂ r) 0 1 where
  r_le := by
    refine le_of_forall_lt_imp_le_of_dense fun ρ hρ ↦ ?_
    lift ρ to ℝ≥0 using hρ.ne_top
    have hρ1 : (ρ : ℝ) < 1 := by exact_mod_cast hρ
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact hρ1
    have htend : Tendsto (fun n ↦ ‖r n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa using (hsum _ hmem).summable.tendsto_atTop_zero.norm
    have hev : ∀ᶠ n in atTop, ‖FormalMultilinearSeries.ofScalars ℂ r n‖ * (ρ : ℝ) ^ n ≤ 1 := by
      filter_upwards [htend.eventually (ge_mem_nhds zero_lt_one)] with n hn
      rw [FormalMultilinearSeries.ofScalars_norm]
      simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ρ.coe_nonneg] using hn
    exact (FormalMultilinearSeries.ofScalars ℂ r).le_radius_of_eventually_le 1 hev
  r_pos := zero_lt_one
  hasSum := by
    intro y hy
    have hy_ball : y ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hy
      rwa [Metric.mem_ball, dist_zero_right]
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum y hy_ball

private lemma iteratedDeriv_zero_eq_factorial_mul_of_hasSum_ball_one {r : ℕ → ℂ} {g : ℂ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ r n * z ^ n) (g z)) (n : ℕ) :
    iteratedDeriv n g 0 = (n.factorial : ℂ) * r n := by
  have hfps := hasFPowerSeriesOnBall_of_hasSum_ball_one hsum
  have han : AnalyticAt ℂ g 0 := hfps.analyticAt
  have huniq := hfps.hasFPowerSeriesAt.eq_formalMultilinearSeries han.hasFPowerSeriesAt
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) huniq
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hc
  rw [hc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma descFactorial_mul_norm_le_of_iteratedDeriv_bound {r : ℕ → ℂ} {g : ℂ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ r n * z ^ n) (g z))
    {m : ℕ} {M : ℝ}
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖iteratedDeriv m g z‖ ≤ M)
    {n : ℕ} (hmn : m ≤ n) :
    (n.descFactorial m : ℝ) * ‖r n‖ ≤ M := by
  have hfps := hasFPowerSeriesOnBall_of_hasSum_ball_one hsum
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
    have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
      ext z
      simp [Metric.mem_eball, Metric.mem_ball, edist_zero_right, dist_zero_right, ← ofReal_norm,
        ENNReal.ofReal_lt_one]
    rw [← heball]
    exact hfps.analyticOnNhd.differentiableOn
  set G : ℂ → ℂ := iteratedDeriv m g
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_iteratedDeriv_of_isOpen Metric.isOpen_ball hg_diff m
  have hiter_eq : iteratedDeriv (n - m) G 0 = iteratedDeriv n g 0 := by
    simp only [G, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, Nat.sub_add_cancel hmn]
  have hrho : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ‖iteratedDeriv n g 0‖ ≤ ((n - m).factorial : ℝ) * M / ρ ^ (n - m) := by
    intro ρ ⟨hρ0, hρ1⟩
    have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball hρ1
    have hG_dc : DiffContOnCl ℂ G (Metric.ball (0 : ℂ) ρ) :=
      ((hG_diff.mono hsub).mono closure_ball_subset_closedBall).diffContOnCl
    have hG_sph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖G z‖ ≤ M := fun z hz ↦
      hbound z (hsub (sphere_subset_closedBall hz))
    rw [← hiter_eq]
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n - m) hρ0 hG_dc hG_sph
  have htend : Tendsto (fun ρ : ℝ ↦ ((n - m).factorial : ℝ) * M / ρ ^ (n - m))
      (𝓝[<] 1) (𝓝 (((n - m).factorial : ℝ) * M / (1 : ℝ) ^ (n - m))) := by
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    exact continuousAt_const.div (continuousAt_id.pow (n - m)) (by positivity)
  rw [one_pow, div_one] at htend
  have hle_fac : ‖iteratedDeriv n g 0‖ ≤ ((n - m).factorial : ℝ) * M :=
    ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hrho)
  rw [iteratedDeriv_zero_eq_factorial_mul_of_hasSum_ball_one hsum n, norm_mul,
    Complex.norm_natCast] at hle_fac
  have hfac_split : (n.factorial : ℝ) = ((n - m).factorial : ℝ) * (n.descFactorial m : ℝ) := by
    have hnat := Nat.factorial_mul_descFactorial hmn
    exact_mod_cast hnat.symm
  have hsub_fac_pos : (0 : ℝ) < ((n - m).factorial : ℝ) := by positivity
  rw [hfac_split, mul_assoc] at hle_fac
  exact le_of_mul_le_mul_left hle_fac hsub_fac_pos

private lemma two_inv_pow_mul_pow_le_descFactorial {m n : ℕ} (hn : 2 * m ≤ n) :
    ((n : ℝ) / 2) ^ m ≤ (n.descFactorial m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul, mul_comm ((n - m : ℕ) : ℝ),
      Nat.cast_sub (by omega : m ≤ n)]
    have hm_real : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
    have hfac : (n : ℝ) / 2 ≤ (n : ℝ) - (m : ℝ) := by linarith
    exact mul_le_mul (ih (by omega)) hfac (by positivity) (Nat.cast_nonneg _)

private lemma isBigO_darbouxBinomCoeff_of_pos (β : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦ darbouxBinomCoeff (β + (j : ℂ)) n)
      (fun n : ℕ ↦ (n : ℝ) ^ (-β.re - 2)) := by
  by_cases hnat : ∃ k : ℕ, β + (j : ℂ) = (k : ℂ)
  · rcases hnat with ⟨k, hk⟩
    refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    rw [hk, darbouxBinomCoeff_natCast_of_lt (by omega), norm_zero, zero_mul]
  · push Not at hnat
    have hsub := isBigO_darbouxBinomCoeff_sub hnat
    have hrem_le : IsBigO Filter.atTop
        (fun n : ℕ ↦ (n : ℝ) ^ (-(β + (j : ℂ)).re - 2))
        (fun n : ℕ ↦ (n : ℝ) ^ (-β.re - 2)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      simp only [Complex.add_re, Complex.natCast_re]
      have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hlead : IsBigO Filter.atTop
        (fun n : ℕ ↦ (Complex.Gamma (-(β + (j : ℂ))))⁻¹ * (n : ℂ) ^ (-(β + (j : ℂ)) - 1))
        (fun n : ℕ ↦ (n : ℝ) ^ (-β.re - 2)) := by
      refine IsBigO.of_bound ‖(Complex.Gamma (-(β + (j : ℂ))))⁻¹‖ ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hn_eq : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
      rw [norm_mul, hn_eq, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) (norm_nonneg _)
      simp only [Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.natCast_re,
        Complex.one_re]
      have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    simpa using (hsub.trans hrem_le).add hlead

private lemma exists_bound_iteratedDeriv_near_one {g f₀ h_K : ℂ → ℂ} {δ₁ : ℝ} {m K : ℕ} {β : ℂ}
    (hδ₁_pos : 0 < δ₁) (hδ₁_le_one : δ₁ ≤ 1) (hK_re : (m : ℝ) ≤ (β + (K : ℂ)).re)
    (hf₀_ball : AnalyticOnNhd ℂ f₀ (Metric.ball 1 δ₁))
    (hh_K_an : AnalyticOnNhd ℂ h_K (Metric.ball 1 δ₁))
    (hg_eq_loc : Set.EqOn g (fun z ↦ f₀ z + (1 - z) ^ (β + (K : ℂ)) * h_K z)
      (Metric.ball (1 : ℂ) δ₁ ∩ Metric.ball (0 : ℂ) 1)) :
    ∃ M₁ : ℝ, ∀ z ∈ Metric.ball (1 : ℂ) (δ₁ / 2) ∩ Metric.ball (0 : ℂ) 1,
      ‖iteratedDeriv m g z‖ ≤ M₁ := by
  set B_half : Set ℂ := Metric.closedBall (1 : ℂ) (δ₁ / 2)
  have hB_half_compact : IsCompact B_half := isCompact_closedBall (1 : ℂ) (δ₁ / 2)
  have hB_half_sub : B_half ⊆ Metric.ball (1 : ℂ) δ₁ :=
    Metric.closedBall_subset_ball (half_lt_self hδ₁_pos)
  have hf₀_m_cont : ContinuousOn (iteratedDeriv m f₀) B_half :=
    ((differentiableOn_iteratedDeriv_of_isOpen Metric.isOpen_ball
      hf₀_ball.differentiableOn m).continuousOn).mono hB_half_sub
  obtain ⟨M₀, hM₀⟩ := hB_half_compact.exists_bound_of_continuousOn hf₀_m_cont
  have hh_deriv_bound : ∀ k : ℕ, ∃ B_k : ℝ, 0 ≤ B_k ∧
      ∀ z ∈ B_half, ‖iteratedDeriv k h_K z‖ ≤ B_k := fun k ↦ by
    have hc : ContinuousOn (iteratedDeriv k h_K) B_half :=
      ((differentiableOn_iteratedDeriv_of_isOpen Metric.isOpen_ball
        hh_K_an.differentiableOn k).continuousOn).mono hB_half_sub
    obtain ⟨Bk, hBk⟩ := hB_half_compact.exists_bound_of_continuousOn hc
    exact ⟨max Bk 0, le_max_right _ _, fun z hz ↦ (hBk z hz).trans (le_max_left _ _)⟩
  choose Bh hBh_nonneg hBh using hh_deriv_bound
  refine ⟨max M₀ 0 + ∑ k ∈ Finset.range (m + 1),
    (m.choose k : ℝ) *
      (‖oneSubCpowDerivCoeff (β + (K : ℂ)) k‖ *
        Real.exp (|(β + (K : ℂ) - (k : ℂ)).im| * Real.pi)) *
      Bh (m - k), fun z ⟨hz1, hz0⟩ ↦ ?_⟩
  have hU₁_open : IsOpen (Metric.ball (1 : ℂ) δ₁ ∩ Metric.ball (0 : ℂ) 1) :=
    Metric.isOpen_ball.inter Metric.isOpen_ball
  have hz_U₁ : z ∈ Metric.ball (1 : ℂ) δ₁ ∩ Metric.ball (0 : ℂ) 1 :=
    ⟨Metric.ball_subset_ball (half_lt_self hδ₁_pos).le hz1, hz0⟩
  have hz_B : z ∈ B_half := Metric.ball_subset_closedBall hz1
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_mem_ball hz0
  rw [hg_eq_loc.iteratedDeriv_of_isOpen hU₁_open m hz_U₁]
  have hf₀_cd : ContDiffAt ℂ m f₀ z := (hf₀_ball z (hB_half_sub hz_B)).contDiffAt
  have hh_cd : ContDiffAt ℂ m h_K z := (hh_K_an z (hB_half_sub hz_B)).contDiffAt
  set φ_pow : ℂ → ℂ := fun w ↦ (1 - w) ^ (β + (K : ℂ))
  have hpow_cd : ContDiffAt ℂ m φ_pow z :=
    ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hslit).contDiffAt
  have hprod_cd : ContDiffAt ℂ m (φ_pow * h_K) z := hpow_cd.mul hh_cd
  have hg_loc_eq : (fun w ↦ f₀ w + (1 - w) ^ (β + (K : ℂ)) * h_K w) = f₀ + (φ_pow * h_K) := rfl
  rw [hg_loc_eq, iteratedDeriv_add hf₀_cd hprod_cd, iteratedDeriv_mul hpow_cd hh_cd]
  refine (norm_add_le _ _).trans (add_le_add ((hM₀ z hz_B).trans (le_max_left _ _)) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [Finset.mem_range_succ_iff] at hk
  rw [norm_mul, norm_mul, Complex.norm_natCast,
    iteratedDeriv_one_sub_cpow hslit (β + (K : ℂ)) k, norm_mul]
  have hz_ne1 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  rw [Complex.norm_cpow_of_ne_zero hz_ne1, div_eq_mul_inv, ← Real.exp_neg,
    show -((1 - z).arg * (β + (K : ℂ) - (k : ℂ)).im) =
      -(β + (K : ℂ) - (k : ℂ)).im * (1 - z).arg by ring]
  have h1z_le_one : ‖1 - z‖ ≤ 1 := by
    have hd : ‖1 - z‖ < δ₁ / 2 := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz1
    linarith
  have hexp_re_pos : 0 ≤ (β + (K : ℂ) - (k : ℂ)).re := by
    have hk_le : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have hrpow_le : ‖1 - z‖ ^ (β + (K : ℂ) - (k : ℂ)).re ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) h1z_le_one hexp_re_pos
  have hexp_le : Real.exp (-(β + (K : ℂ) - (k : ℂ)).im * (1 - z).arg) ≤
      Real.exp (|(β + (K : ℂ) - (k : ℂ)).im| * Real.pi) := by
    apply Real.exp_le_exp.mpr
    calc
      -(β + (K : ℂ) - (k : ℂ)).im * (1 - z).arg ≤
          |-(β + (K : ℂ) - (k : ℂ)).im * (1 - z).arg| := le_abs_self _
      _ = |(β + (K : ℂ) - (k : ℂ)).im| * |(1 - z).arg| := by rw [abs_mul, abs_neg]
      _ ≤ |(β + (K : ℂ) - (k : ℂ)).im| * Real.pi :=
        mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
  have hpow_norm_le :
      ‖oneSubCpowDerivCoeff (β + (K : ℂ)) k‖ *
          (‖1 - z‖ ^ (β + (K : ℂ) - (k : ℂ)).re *
            Real.exp (-(β + (K : ℂ) - (k : ℂ)).im * (1 - z).arg)) ≤
        ‖oneSubCpowDerivCoeff (β + (K : ℂ)) k‖ *
          Real.exp (|(β + (K : ℂ) - (k : ℂ)).im| * Real.pi) := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (mul_le_mul hrpow_le hexp_le (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
  refine mul_le_mul ?_ (hBh (m - k) z hz_B) (norm_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left hpow_norm_le (Nat.cast_nonneg _)

/-- **Knuth--Wilf Darboux Singularity Transfer on the Unit Disk**
(G. Darboux, 1878; D. E. Knuth & H. S. Wilf, 1989): let $f(z) = \sum_{n=0}^\infty c_n z^n$ on the
open unit disk $\|z\| < 1$, suppose $f$ extends holomorphically to an open set $V$ containing
$\{z \in \mathbb{C} : \|z\| \le 1 \wedge z \neq 1\}$, and assume that on
$B(1, \delta) \cap B(0, 1)$ ($\delta > 0$) one has
$$f(z) = f_0(z) + (1 - z)^\beta f_1(z)$$
with $f_0, f_1$ analytic at $1$ and $\beta \in \mathbb{C} \setminus \mathbb{N}$. Then
$$c_n - \frac{f_1(1)}{\Gamma(-\beta)}\, n^{-\beta - 1}
  = O\!\left(n^{-\mathrm{Re}\,\beta - 2}\right) \qquad (n \to \infty).$$ -/
theorem isBigO_darboux_unit_disk {c : ℕ → ℂ} {f f₀ f₁ : ℂ → ℂ} {V : Set ℂ} {δ : ℝ} {β : ℂ}
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V)
    (hV_sub : {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ 1} ⊆ V)
    (hf_diff : DifferentiableOn ℂ f V)
    (hf₀ : AnalyticAt ℂ f₀ 1) (hf₁ : AnalyticAt ℂ f₁ 1)
    (hδ : 0 < δ)
    (hf_decomp : ∀ z ∈ Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1,
      f z = f₀ z + (1 - z) ^ β * f₁ z)
    (hβ : ∀ k : ℕ, β ≠ k) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦ c n - (f₁ 1 / Complex.Gamma (-β)) * (n : ℂ) ^ (-β - 1))
      (fun n : ℕ ↦ (n : ℝ) ^ (-β.re - 2)) := by
  obtain ⟨δ₀, hδ₀, hf₀_an⟩ := Metric.mem_nhds_iff.mp hf₀.eventually_analyticAt
  obtain ⟨r₁, hr₁, hf₁_an⟩ := Metric.mem_nhds_iff.mp hf₁.eventually_analyticAt
  set δ₁ : ℝ := min δ (min δ₀ (min r₁ 1))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (lt_min hδ₀ (lt_min hr₁ zero_lt_one))
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_le_r₁ : δ₁ ≤ r₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁_le_one : δ₁ ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hf₀_ball : AnalyticOnNhd ℂ f₀ (Metric.ball 1 δ₁) :=
    fun z hz ↦ hf₀_an (Metric.ball_subset_ball hδ₁_le_δ₀ hz)
  have hf₁_ball : AnalyticOnNhd ℂ f₁ (Metric.ball 1 δ₁) :=
    fun z hz ↦ hf₁_an (Metric.ball_subset_ball hδ₁_le_r₁ hz)
  -- Step 1: Choose differentiation order `m` and Taylor expansion order `K = K' + 1`.
  set m : ℕ := ⌈max (0 : ℝ) (β.re + 2)⌉₊ + 1
  set K' : ℕ := m + ⌈max (0 : ℝ) (-β.re)⌉₊ + 1
  set K : ℕ := K' + 1
  set b : ℕ → ℂ := fun j ↦ negDslopeAtOne^[j] f₁ 1
  set h_K : ℂ → ℂ := negDslopeAtOne^[K] f₁
  have hb0 : b 0 = f₁ 1 := rfl
  have hh_K_an : AnalyticOnNhd ℂ h_K (Metric.ball 1 δ₁) :=
    analyticOnNhd_iterate_negDslopeAtOne hf₁_ball K
  -- Step 2: Subtract the singular model `S_K` and identify its Maclaurin series on `ball 0 1`.
  set g : ℂ → ℂ := fun z ↦ f z - ∑ j ∈ Finset.range K, b j * (1 - z) ^ (β + (j : ℂ))
  set r : ℕ → ℂ := fun n ↦ c n - ∑ j ∈ Finset.range K, b j * darbouxBinomCoeff (β + (j : ℂ)) n
  have hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ r n * z ^ n) (g z) := by
    intro z hz
    have hsum_S : HasSum
        (fun n ↦ (∑ j ∈ Finset.range K, b j * darbouxBinomCoeff (β + (j : ℂ)) n) * z ^ n)
        (∑ j ∈ Finset.range K, b j * (1 - z) ^ (β + (j : ℂ))) := by
      have hterm : ∀ j ∈ Finset.range K,
          HasSum (fun n ↦ b j * darbouxBinomCoeff (β + (j : ℂ)) n * z ^ n)
            (b j * (1 - z) ^ (β + (j : ℂ))) := by
        intro j _
        simpa [mul_assoc] using (hasSum_darbouxBinomCoeff (β + (j : ℂ)) hz).mul_left (b j)
      simpa [Finset.sum_mul] using hasSum_sum hterm
    simpa [r, g, sub_mul] using (hf_sum z hz).sub hsum_S
  -- Step 3: Local representation `g = f₀ + (1 - z) ^ (β + K) * h_K` on `ball 1 δ₁ ∩ ball 0 1`.
  set U₁ : Set ℂ := Metric.ball (1 : ℂ) δ₁ ∩ Metric.ball (0 : ℂ) 1
  set g_loc : ℂ → ℂ := fun z ↦ f₀ z + (1 - z) ^ (β + (K : ℂ)) * h_K z
  have hg_eq_loc : Set.EqOn g g_loc U₁ := by
    intro z ⟨hz1, hz0⟩
    have hz_ne1 : 1 - z ≠ 0 := by
      rw [Metric.mem_ball, dist_zero_right] at hz0
      intro h0
      have hz_eq1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hz_eq1, norm_one] at hz0
      exact lt_irrefl 1 hz0
    have hf_z := hf_decomp z ⟨Metric.ball_subset_ball hδ₁_le_δ hz1, hz0⟩
    have hf₁_z := iterate_negDslopeAtOne_expansion f₁ K z
    have hpow_j : ∀ j : ℕ, (1 - z) ^ β * (1 - z) ^ j = (1 - z) ^ (β + (j : ℂ)) := fun j ↦ by
      rw [← Complex.cpow_natCast (1 - z) j, ← Complex.cpow_add β (j : ℂ) hz_ne1]
    simp only [g, g_loc, b, h_K]
    rw [hf_z, hf₁_z, mul_add, Finset.mul_sum]
    have hsum_eq :
        (∑ j ∈ Finset.range K, (1 - z) ^ β * (negDslopeAtOne^[j] f₁ 1 * (1 - z) ^ j)) =
          ∑ j ∈ Finset.range K, negDslopeAtOne^[j] f₁ 1 * (1 - z) ^ (β + (j : ℂ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, mul_comm ((1 - z) ^ β), mul_assoc, hpow_j j]
    rw [hsum_eq, ← mul_assoc, hpow_j K]
    ring
  -- Step 4: Bound `‖iteratedDeriv m g z‖` on `ball 1 (δ₁ / 2) ∩ ball 0 1`.
  have hK_re : (m : ℝ) ≤ (β + (K : ℂ)).re := by
    have hceil : -β.re ≤ (⌈max (0 : ℝ) (-β.re)⌉₊ : ℝ) :=
      (le_max_right 0 (-β.re)).trans (Nat.le_ceil _)
    simp only [K, K', Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re,
      Complex.one_re]
    linarith
  obtain ⟨M₁, hM₁_bound⟩ :=
    exists_bound_iteratedDeriv_near_one hδ₁_pos hδ₁_le_one hK_re hf₀_ball hh_K_an hg_eq_loc
  -- Step 5: Bound `‖iteratedDeriv m g z‖` on compact `closedBall 0 1 \ ball 1 (δ₁ / 2)`.
  set W : Set ℂ := V ∩ {z : ℂ | 1 - z ∈ Complex.slitPlane}
  have hW_open : IsOpen W :=
    hV_open.inter (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))
  have hg_diff_W : DifferentiableOn ℂ g W := by
    refine (hf_diff.mono Set.inter_subset_left).sub ?_
    have hsum_diff : DifferentiableOn ℂ
        (∑ j ∈ Finset.range K, fun z : ℂ ↦ b j * (1 - z) ^ (β + (j : ℂ))) W := by
      refine DifferentiableOn.sum fun j _ z hz ↦ ?_
      have hd : DifferentiableAt ℂ (fun w : ℂ ↦ b j * (1 - w) ^ (β + (j : ℂ))) z :=
        (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow
          (differentiableAt_const _) hz.2).const_mul (b j)
      exact hd.differentiableWithinAt
    have hfn_eq : (∑ j ∈ Finset.range K, fun z : ℂ ↦ b j * (1 - z) ^ (β + (j : ℂ))) =
        fun z : ℂ ↦ ∑ j ∈ Finset.range K, b j * (1 - z) ^ (β + (j : ℂ)) := by
      ext z
      simp
    rwa [hfn_eq] at hsum_diff
  set K_arc : Set ℂ := Metric.closedBall (0 : ℂ) 1 \ Metric.ball (1 : ℂ) (δ₁ / 2)
  have hK_arc_compact : IsCompact K_arc :=
    (isCompact_closedBall (0 : ℂ) 1).diff Metric.isOpen_ball
  have hK_arc_sub : K_arc ⊆ W := by
    intro z ⟨hz_cb, hz_nb⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz_cb
    have hz_ne1 : z ≠ 1 := by
      intro h1
      exact hz_nb (h1 ▸ Metric.mem_ball_self (half_pos hδ₁_pos))
    exact ⟨hV_sub ⟨hz_cb, hz_ne1⟩, one_sub_mem_slitPlane_of_norm_le_one_ne_one hz_cb hz_ne1⟩
  have hg_m_cont_K : ContinuousOn (iteratedDeriv m g) K_arc :=
    ((differentiableOn_iteratedDeriv_of_isOpen hW_open hg_diff_W m).continuousOn).mono hK_arc_sub
  obtain ⟨M₂, hM₂⟩ := hK_arc_compact.exists_bound_of_continuousOn hg_m_cont_K
  set M : ℝ := max (max M₁ M₂) 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖iteratedDeriv m g z‖ ≤ M := by
    intro z hz0
    by_cases hz1 : z ∈ Metric.ball (1 : ℂ) (δ₁ / 2)
    · exact (hM₁_bound z ⟨hz1, hz0⟩).trans ((le_max_left M₁ M₂).trans (le_max_left _ _))
    · exact (hM₂ z ⟨Metric.ball_subset_closedBall hz0, hz1⟩).trans
        ((le_max_right M₁ M₂).trans (le_max_left _ _))
  -- Step 6: Cauchy bound gives `r n = O(n ^ (-m)) = O(n ^ (-β.re - 2))`.
  have hr_bigO : IsBigO Filter.atTop r (fun n : ℕ ↦ (n : ℝ) ^ (-β.re - 2)) := by
    refine IsBigO.of_bound (M * (2 : ℝ) ^ m) ?_
    filter_upwards [eventually_ge_atTop (max (2 * m) 1)] with n hn
    have h2m : 2 * m ≤ n := (le_max_left _ _).trans hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hcauchy :=
      descFactorial_mul_norm_le_of_iteratedDeriv_bound hg_sum hM_ball (by omega : m ≤ n)
    have hdesc_ge := two_inv_pow_mul_pow_le_descFactorial h2m
    have hr_le_m : ‖r n‖ ≤ M * (2 : ℝ) ^ m * (n : ℝ) ^ (-(m : ℝ)) := by
      have h1 : ((n : ℝ) / 2) ^ m * ‖r n‖ ≤ M :=
        (mul_le_mul_of_nonneg_right hdesc_ge (norm_nonneg _)).trans hcauchy
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hnmp : (0 : ℝ) < (n : ℝ) ^ m := by positivity
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ h2pos] at h1
      rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
      calc
        ‖r n‖ = ((n : ℝ) ^ m * ‖r n‖) * ((n : ℝ) ^ m)⁻¹ := by field_simp [hnmp.ne']
        _ ≤ (M * (2 : ℝ) ^ m) * ((n : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hnmp.le)
    have hm_exp : -(m : ℝ) ≤ -β.re - 2 := by
      have hceil : β.re + 2 ≤ (⌈max (0 : ℝ) (β.re + 2)⌉₊ : ℝ) :=
        (le_max_right 0 (β.re + 2)).trans (Nat.le_ceil _)
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    exact hr_le_m.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 hm_exp) (by positivity))
  -- Step 7: Reassemble `c n - (f₁ 1 / Γ(-β)) * n ^ (-β - 1)` from `r n`, `j = 0`, and `1 ≤ j < K`.
  have h0_term : IsBigO Filter.atTop
      (fun n : ℕ ↦ f₁ 1 * (darbouxBinomCoeff β n - (Complex.Gamma (-β))⁻¹ * (n : ℂ) ^ (-β - 1)))
      (fun n : ℕ ↦ (n : ℝ) ^ (-β.re - 2)) :=
    (isBigO_darbouxBinomCoeff_sub hβ).const_mul_left (f₁ 1)
  have htail_terms : IsBigO Filter.atTop
      (fun n : ℕ ↦ ∑ j ∈ Finset.range K',
        b (j + 1) * darbouxBinomCoeff (β + ((j + 1 : ℕ) : ℂ)) n)
      (fun n : ℕ ↦ (n : ℝ) ^ (-β.re - 2)) := by
    have hsum_O : IsBigO Filter.atTop
        (∑ j ∈ Finset.range K', fun n : ℕ ↦
          b (j + 1) * darbouxBinomCoeff (β + ((j + 1 : ℕ) : ℂ)) n)
        (fun n : ℕ ↦ (n : ℝ) ^ (-β.re - 2)) :=
      IsBigO.sum fun j _ ↦
        (isBigO_darbouxBinomCoeff_of_pos β (Nat.succ_le_succ (Nat.zero_le j))).const_mul_left
          (b (j + 1))
    have hfn_eq : (∑ j ∈ Finset.range K', fun n : ℕ ↦
          b (j + 1) * darbouxBinomCoeff (β + ((j + 1 : ℕ) : ℂ)) n) =
        fun n : ℕ ↦ ∑ j ∈ Finset.range K',
          b (j + 1) * darbouxBinomCoeff (β + ((j + 1 : ℕ) : ℂ)) n := by
      ext n
      simp
    rwa [hfn_eq] at hsum_O
  refine (hr_bigO.add (h0_term.add htail_terms)).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  change r n + (f₁ 1 * (darbouxBinomCoeff β n - (Complex.Gamma (-β))⁻¹ * (n : ℂ) ^ (-β - 1)) +
      ∑ j ∈ Finset.range K', b (j + 1) * darbouxBinomCoeff (β + ((j + 1 : ℕ) : ℂ)) n) =
    c n - (f₁ 1 / Complex.Gamma (-β)) * (n : ℂ) ^ (-β - 1)
  simp only [r, K, Finset.sum_range_succ', Nat.cast_zero, add_zero, hb0, div_eq_mul_inv]
  ring

/-! ### 3. Multiplicative Form, Root Limits, Rescaling at $z_0 \neq 0$, and $\beta = 1/2$ -/

private lemma isBigO_div_sub_one_of_isBigO_zpow_cpow_sub {c : ℕ → ℂ} {z₀ A β : ℂ}
    (hz₀ : z₀ ≠ 0) (hA : A ≠ 0)
    (hO : IsBigO Filter.atTop
      (fun n : ℕ ↦ c n - z₀ ^ (-(n : ℤ)) * A * (n : ℂ) ^ (-β - 1))
      (fun n : ℕ ↦ ‖z₀‖ ^ (-(n : ℤ)) * (n : ℝ) ^ (-β.re - 2))) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦ c n / (z₀ ^ (-(n : ℤ)) * A * (n : ℂ) ^ (-β - 1)) - 1)
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  obtain ⟨C, hC⟩ := hO.bound
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  refine IsBigO.of_bound (|C| / ‖A‖) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with n hn_bound hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow_ne : (n : ℂ) ^ (-β - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn_ne]
    exact Complex.exp_ne_zero _
  have hzpow_ne : z₀ ^ (-(n : ℤ)) ≠ 0 := zpow_ne_zero _ hz₀
  set L : ℂ := z₀ ^ (-(n : ℤ)) * A * (n : ℂ) ^ (-β - 1)
  have hL_ne : L ≠ 0 := mul_ne_zero (mul_ne_zero hzpow_ne hA) hcpow_ne
  have hdiv_eq : c n / L - 1 = (c n - L) / L := by field_simp [hL_ne]
  have hL_norm : ‖L‖ = ‖z₀‖ ^ (-(n : ℤ)) * ‖A‖ * (n : ℝ) ^ (-β.re - 1) := by
    have hn_eq : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
    simp only [L, norm_mul, norm_zpow, hn_eq, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
  have hzpow_pos : 0 < ‖z₀‖ ^ (-(n : ℤ)) := zpow_pos hz₀_pos _
  have hrpow1_pos : 0 < (n : ℝ) ^ (-β.re - 1) := Real.rpow_pos_of_pos hn_pos _
  have hrpow2_pos : 0 < (n : ℝ) ^ (-β.re - 2) := Real.rpow_pos_of_pos hn_pos _
  have hL_pos : 0 < ‖L‖ := by
    rw [hL_norm]
    positivity
  have hC_le : C ≤ |C| := le_abs_self C
  have hrhs_nonneg : 0 ≤ ‖z₀‖ ^ (-(n : ℤ)) * (n : ℝ) ^ (-β.re - 2) := by positivity
  rw [Real.norm_of_nonneg hrhs_nonneg] at hn_bound
  have hn_bound' : ‖c n - L‖ ≤ |C| * (‖z₀‖ ^ (-(n : ℤ)) * (n : ℝ) ^ (-β.re - 2)) :=
    hn_bound.trans (mul_le_mul_of_nonneg_right hC_le hrhs_nonneg)
  rw [hdiv_eq, norm_div, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hrpow_div : (n : ℝ) ^ (-β.re - 2) / (n : ℝ) ^ (-β.re - 1) = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_sub hn_pos, show (-β.re - 2) - (-β.re - 1) = -1 by ring,
      Real.rpow_neg_one]
  calc
    ‖c n - L‖ / ‖L‖ ≤ (|C| * (‖z₀‖ ^ (-(n : ℤ)) * (n : ℝ) ^ (-β.re - 2))) / ‖L‖ :=
      div_le_div_of_nonneg_right hn_bound' hL_pos.le
    _ = (|C| / ‖A‖) * ((n : ℝ) ^ (-β.re - 2) / (n : ℝ) ^ (-β.re - 1)) := by
      rw [hL_norm]
      field_simp [hzpow_pos.ne', hA_pos.ne', hrpow1_pos.ne']
    _ = (|C| / ‖A‖) * (n : ℝ)⁻¹ := by rw [hrpow_div]

private lemma tendsto_norm_rpow_inv_of_isBigO_div_sub_one {c : ℕ → ℂ} {z₀ A β : ℂ}
    (hz₀ : z₀ ≠ 0) (hA : A ≠ 0)
    (hdiv : IsBigO Filter.atTop
      (fun n : ℕ ↦ c n / (z₀ ^ (-(n : ℤ)) * A * (n : ℂ) ^ (-β - 1)) - 1)
      (fun n : ℕ ↦ (n : ℝ)⁻¹)) :
    Tendsto (fun n : ℕ ↦ ‖c n‖ ^ (1 / (n : ℝ))) atTop (𝓝 ‖z₀‖⁻¹) := by
  set L : ℕ → ℂ := fun n ↦ z₀ ^ (-(n : ℤ)) * A * (n : ℂ) ^ (-β - 1)
  have hinv_zero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsub_zero : Tendsto (fun n : ℕ ↦ c n / L n - 1) atTop (𝓝 0) :=
    hdiv.trans_tendsto hinv_zero
  have hq_one : Tendsto (fun n : ℕ ↦ c n / L n) atTop (𝓝 1) := by
    simpa using hsub_zero.add_const (1 : ℂ)
  have hq_norm_one : Tendsto (fun n : ℕ ↦ ‖c n / L n‖) atTop (𝓝 1) := by
    simpa using hq_one.norm
  have hlog_q : Tendsto (fun n : ℕ ↦ Real.log ‖c n / L n‖) atTop (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp hq_norm_one
  have hlog_n_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hz₀_inv_pos : 0 < ‖z₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz₀)
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hlog_lim : Tendsto
      (fun n : ℕ ↦ Real.log ‖z₀‖⁻¹ + Real.log ‖c n / L n‖ * (n : ℝ)⁻¹ +
        Real.log ‖A‖ * (n : ℝ)⁻¹ + (-β.re - 1) * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 (Real.log ‖z₀‖⁻¹)) := by
    have t1 : Tendsto (fun n : ℕ ↦ Real.log ‖c n / L n‖ * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using hlog_q.mul hinv_zero
    have t2 : Tendsto (fun n : ℕ ↦ Real.log ‖A‖ * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinv_zero
    have t3 : Tendsto (fun n : ℕ ↦ (-β.re - 1) * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hlog_n_div
    simpa using ((tendsto_const_nhds.add t1).add t2).add t3
  have hlog_cn : Tendsto (fun n : ℕ ↦ Real.log ‖c n‖ * (1 / (n : ℝ)))
      atTop (𝓝 (Real.log ‖z₀‖⁻¹)) := by
    refine hlog_lim.congr' ?_
    filter_upwards [hq_norm_one.eventually (lt_mem_nhds zero_lt_one), eventually_ge_atTop 1]
      with n hqn_pos hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL_ne : L n ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hz₀) hA) ?_
      rw [Complex.cpow_def_of_ne_zero hn_ne]
      exact Complex.exp_ne_zero _
    have hcn_eq : c n = (c n / L n) * L n := (div_mul_cancel₀ _ hL_ne).symm
    have hL_norm : ‖L n‖ = (‖z₀‖⁻¹) ^ n * ‖A‖ * (n : ℝ) ^ (-β.re - 1) := by
      have hn_eq : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
      dsimp only [L]
      rw [norm_mul, norm_mul, norm_zpow, zpow_neg, zpow_natCast, ← inv_pow, hn_eq,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    have hpow_z0_pos : 0 < (‖z₀‖⁻¹) ^ n := pow_pos hz₀_inv_pos n
    have hrpow_pos : 0 < (n : ℝ) ^ (-β.re - 1) := Real.rpow_pos_of_pos hn_pos _
    have hcn_norm : ‖c n‖ = ‖c n / L n‖ * ((‖z₀‖⁻¹) ^ n * ‖A‖ * (n : ℝ) ^ (-β.re - 1)) := by
      calc
        ‖c n‖ = ‖(c n / L n) * L n‖ := by rw [← hcn_eq]
        _ = ‖c n / L n‖ * ‖L n‖ := norm_mul _ _
        _ = ‖c n / L n‖ * ((‖z₀‖⁻¹) ^ n * ‖A‖ * (n : ℝ) ^ (-β.re - 1)) := by rw [hL_norm]
    rw [hcn_norm, Real.log_mul hqn_pos.ne' (by positivity),
      Real.log_mul (by positivity) hrpow_pos.ne',
      Real.log_mul hpow_z0_pos.ne' hA_pos.ne',
      Real.log_pow, Real.log_rpow hn_pos, one_div]
    field_simp [hn_pos.ne']
    ring
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (Real.log ‖c n‖ * (1 / (n : ℝ))))
      atTop (𝓝 (Real.exp (Real.log ‖z₀‖⁻¹))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog_cn
  rw [Real.exp_log hz₀_inv_pos] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [hq_norm_one.eventually (lt_mem_nhds zero_lt_one), eventually_ge_atTop 1]
    with n hqn_pos hn1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_ne : L n ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hz₀) hA) ?_
    rw [Complex.cpow_def_of_ne_zero hn_ne]
    exact Complex.exp_ne_zero _
  have hcn_pos : 0 < ‖c n‖ := by
    have h1 : 0 < ‖c n / L n‖ * ‖L n‖ := mul_pos hqn_pos (norm_pos_iff.mpr hL_ne)
    rwa [← norm_mul, div_mul_cancel₀ _ hL_ne] at h1
  rw [Real.rpow_def_of_pos hcn_pos]

/-- Multiplicative $(1 + O(1/n))$ form of `Asymptotics.isBigO_darboux_unit_disk` when the leading
branch amplitude $f_1(1)$ is nonzero. -/
theorem isBigO_darboux_unit_disk_div_sub_one {c : ℕ → ℂ} {f f₀ f₁ : ℂ → ℂ} {V : Set ℂ} {δ : ℝ}
    {β : ℂ} (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ 1} ⊆ V) (hf_diff : DifferentiableOn ℂ f V)
    (hf₀ : AnalyticAt ℂ f₀ 1) (hf₁ : AnalyticAt ℂ f₁ 1) (hδ : 0 < δ)
    (hf_decomp : ∀ z ∈ Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1,
      f z = f₀ z + (1 - z) ^ β * f₁ z)
    (hβ : ∀ k : ℕ, β ≠ k) (hf₁_ne : f₁ 1 ≠ 0) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦ c n / ((f₁ 1 / Complex.Gamma (-β)) * (n : ℂ) ^ (-β - 1)) - 1)
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have hGβ : Complex.Gamma (-β) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ hβ k (neg_inj.mp hk)
  have hO1 : IsBigO Filter.atTop
      (fun n : ℕ ↦ c n - (1 : ℂ) ^ (-(n : ℤ)) * (f₁ 1 / Complex.Gamma (-β)) * (n : ℂ) ^ (-β - 1))
      (fun n : ℕ ↦ ‖(1 : ℂ)‖ ^ (-(n : ℤ)) * (n : ℝ) ^ (-β.re - 2)) := by
    simpa using isBigO_darboux_unit_disk hf_sum hV_open hV_sub hf_diff hf₀ hf₁ hδ hf_decomp hβ
  simpa using isBigO_div_sub_one_of_isBigO_zpow_cpow_sub one_ne_zero (div_ne_zero hf₁_ne hGβ) hO1

/-- Root-test limit $\lim_{n \to \infty} \|c_n\|^{1/n} = 1$ under the hypotheses of
`Asymptotics.isBigO_darboux_unit_disk` when $f_1(1) \neq 0$. -/
theorem tendsto_darboux_unit_disk_root {c : ℕ → ℂ} {f f₀ f₁ : ℂ → ℂ} {V : Set ℂ} {δ : ℝ} {β : ℂ}
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ 1} ⊆ V) (hf_diff : DifferentiableOn ℂ f V)
    (hf₀ : AnalyticAt ℂ f₀ 1) (hf₁ : AnalyticAt ℂ f₁ 1) (hδ : 0 < δ)
    (hf_decomp : ∀ z ∈ Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1,
      f z = f₀ z + (1 - z) ^ β * f₁ z)
    (hβ : ∀ k : ℕ, β ≠ k) (hf₁_ne : f₁ 1 ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ ‖c n‖ ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  have hGβ : Complex.Gamma (-β) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ hβ k (neg_inj.mp hk)
  have hdiv1 : IsBigO Filter.atTop
      (fun n : ℕ ↦
        c n / ((1 : ℂ) ^ (-(n : ℤ)) * (f₁ 1 / Complex.Gamma (-β)) * (n : ℂ) ^ (-β - 1)) - 1)
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    simpa using isBigO_darboux_unit_disk_div_sub_one hf_sum hV_open hV_sub hf_diff hf₀ hf₁ hδ
      hf_decomp hβ hf₁_ne
  simpa using tendsto_norm_rpow_inv_of_isBigO_div_sub_one one_ne_zero (div_ne_zero hf₁_ne hGβ) hdiv1

/-- Cauchy--Hadamard `limsup` identity $\limsup_{n \to \infty} \|c_n\|^{1/n} = 1$ under the
hypotheses of `Asymptotics.isBigO_darboux_unit_disk` when $f_1(1) \neq 0$. -/
theorem limsup_darboux_unit_disk_root {c : ℕ → ℂ} {f f₀ f₁ : ℂ → ℂ} {V : Set ℂ} {δ : ℝ} {β : ℂ}
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ 1} ⊆ V) (hf_diff : DifferentiableOn ℂ f V)
    (hf₀ : AnalyticAt ℂ f₀ 1) (hf₁ : AnalyticAt ℂ f₁ 1) (hδ : 0 < δ)
    (hf_decomp : ∀ z ∈ Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1,
      f z = f₀ z + (1 - z) ^ β * f₁ z)
    (hβ : ∀ k : ℕ, β ≠ k) (hf₁_ne : f₁ 1 ≠ 0) :
    Filter.limsup (fun n : ℕ ↦ (‖c n‖ : ℝ) ^ (1 / (n : ℝ))) Filter.atTop = 1 :=
  (tendsto_darboux_unit_disk_root hf_sum hV_open hV_sub hf_diff hf₀ hf₁ hδ hf_decomp hβ
    hf₁_ne).limsup_eq

/-- **Rescaled Darboux Singularity Transfer at $z_0 \neq 0$**: let
$f(z) = \sum_{n=0}^\infty c_n z^n$ on $B(0, \|z_0\|)$, suppose $f$ extends holomorphically to an
open set $V$ containing $\{z \in \mathbb{C} : \|z\| \le \|z_0\| \wedge z \neq z_0\}$, and assume
that on $B(z_0, \delta) \cap B(0, \|z_0\|)$ ($\delta > 0$) one has
$f(z) = g_0(z) + (1 - z / z_0)^\beta g_1(z)$ with $g_0, g_1$ analytic at $z_0$ and
$\beta \in \mathbb{C} \setminus \mathbb{N}$. Then
$c_n - z_0^{-n}\frac{g_1(z_0)}{\Gamma(-\beta)} n^{-\beta - 1}
  = O(\|z_0\|^{-n} n^{-\mathrm{Re}\,\beta - 2})$ as $n \to \infty$. -/
theorem isBigO_darboux_at_point {c : ℕ → ℂ} {f g₀ g₁ : ℂ → ℂ} {V : Set ℂ} {z₀ : ℂ} {δ : ℝ} {β : ℂ}
    (hz₀ : z₀ ≠ 0) (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ ‖z₀‖ ∧ z ≠ z₀} ⊆ V)
    (hf_diff : DifferentiableOn ℂ f V) (hg₀ : AnalyticAt ℂ g₀ z₀) (hg₁ : AnalyticAt ℂ g₁ z₀)
    (hδ : 0 < δ) (hf_decomp : ∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) ‖z₀‖,
      f z = g₀ z + (1 - z / z₀) ^ β * g₁ z)
    (hβ : ∀ k : ℕ, β ≠ k) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦ c n - z₀ ^ (-(n : ℤ)) * (g₁ z₀ / Complex.Gamma (-β)) * (n : ℂ) ^ (-β - 1))
      (fun n : ℕ ↦ ‖z₀‖ ^ (-(n : ℤ)) * (n : ℝ) ^ (-β.re - 2)) := by
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  set c' : ℕ → ℂ := fun n ↦ c n * z₀ ^ n
  set F : ℂ → ℂ := fun w ↦ f (z₀ * w)
  set f₀ : ℂ → ℂ := fun w ↦ g₀ (z₀ * w)
  set f₁ : ℂ → ℂ := fun w ↦ g₁ (z₀ * w)
  set V' : Set ℂ := (fun w : ℂ ↦ z₀ * w) ⁻¹' V
  set δ' : ℝ := δ / ‖z₀‖
  have hF_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ c' n * w ^ n) (F w) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hzw : z₀ * w ∈ Metric.ball (0 : ℂ) ‖z₀‖ := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul]
      exact (mul_lt_mul_of_pos_left hw hz₀_pos).trans_eq (mul_one _)
    simpa only [c', F, mul_assoc, ← mul_pow] using hf_sum (z₀ * w) hzw
  have hV'_open : IsOpen V' := hV_open.preimage (continuous_const.mul continuous_id)
  have hV'_sub : {w : ℂ | ‖w‖ ≤ 1 ∧ w ≠ 1} ⊆ V' := by
    intro w ⟨hw_le, hw_ne⟩
    refine hV_sub ⟨(norm_mul z₀ w).trans_le
      ((mul_le_mul_of_nonneg_left hw_le hz₀_pos.le).trans_eq (mul_one _)), fun hzw ↦
      hw_ne (mul_left_cancel₀ hz₀ (hzw.trans (mul_one z₀).symm))⟩
  have hF_diff : DifferentiableOn ℂ F V' :=
    hf_diff.comp (differentiable_id.const_mul z₀).differentiableOn fun _ hw ↦ hw
  have hf₀_an : AnalyticAt ℂ f₀ 1 :=
    (mul_one z₀ ▸ hg₀).comp (analyticAt_const.mul analyticAt_id)
  have hf₁_an : AnalyticAt ℂ f₁ 1 :=
    (mul_one z₀ ▸ hg₁).comp (analyticAt_const.mul analyticAt_id)
  have hF_decomp : ∀ w ∈ Metric.ball (1 : ℂ) δ' ∩ Metric.ball (0 : ℂ) 1,
      F w = f₀ w + (1 - w) ^ β * f₁ w := by
    intro w ⟨hw1, hw0⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw1
    rw [Metric.mem_ball, dist_zero_right] at hw0
    have hzw1 : z₀ * w ∈ Metric.ball z₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm, show z₀ * w - z₀ = z₀ * (w - 1) by ring, norm_mul]
      exact (mul_lt_mul_of_pos_left hw1 hz₀_pos).trans_eq (mul_div_cancel₀ δ hz₀_pos.ne')
    have hzw0 : z₀ * w ∈ Metric.ball (0 : ℂ) ‖z₀‖ := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul]
      exact (mul_lt_mul_of_pos_left hw0 hz₀_pos).trans_eq (mul_one _)
    simpa only [F, f₀, f₁, mul_div_cancel_left₀ w hz₀] using hf_decomp (z₀ * w) ⟨hzw1, hzw0⟩
  have hunit := isBigO_darboux_unit_disk hF_sum hV'_open hV'_sub hF_diff hf₀_an hf₁_an
    (div_pos hδ hz₀_pos) hF_decomp hβ
  obtain ⟨C, hC⟩ := hunit.bound
  refine IsBigO.of_bound |C| ?_
  filter_upwards [hC, eventually_ge_atTop 1] with n hn_b hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hf₁_1 : f₁ 1 = g₁ z₀ := by simp [f₁]
  rw [hf₁_1] at hn_b
  have hrew :
      c n - z₀ ^ (-(n : ℤ)) * (g₁ z₀ / Complex.Gamma (-β)) * (n : ℂ) ^ (-β - 1) =
        z₀ ^ (-(n : ℤ)) * (c' n - (g₁ z₀ / Complex.Gamma (-β)) * (n : ℂ) ^ (-β - 1)) := by
    have hz_canc : z₀ ^ (-(n : ℤ)) * z₀ ^ n = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hz₀)]
    simp only [c']
    linear_combination -c n * hz_canc
  have hrpow_pos : 0 < (n : ℝ) ^ (-β.re - 2) := Real.rpow_pos_of_pos hn_pos _
  have hzpow_pos : 0 < ‖z₀‖ ^ (-(n : ℤ)) := zpow_pos hz₀_pos _
  rw [Real.norm_of_nonneg hrpow_pos.le] at hn_b
  rw [hrew, norm_mul, norm_zpow, Real.norm_of_nonneg (mul_pos hzpow_pos hrpow_pos).le]
  calc
    ‖z₀‖ ^ (-(n : ℤ)) * ‖c' n - (g₁ z₀ / Complex.Gamma (-β)) * (n : ℂ) ^ (-β - 1)‖ ≤
        ‖z₀‖ ^ (-(n : ℤ)) * (|C| * (n : ℝ) ^ (-β.re - 2)) :=
      mul_le_mul_of_nonneg_left
        (hn_b.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hrpow_pos.le)) hzpow_pos.le
    _ = |C| * (‖z₀‖ ^ (-(n : ℤ)) * (n : ℝ) ^ (-β.re - 2)) := by ring

/-- Multiplicative $(1 + O(1/n))$ form of `Asymptotics.isBigO_darboux_at_point` when
$g_1(z_0) \neq 0$. -/
theorem isBigO_darboux_at_point_div_sub_one {c : ℕ → ℂ} {f g₀ g₁ : ℂ → ℂ} {V : Set ℂ} {z₀ : ℂ}
    {δ : ℝ} {β : ℂ} (hz₀ : z₀ ≠ 0)
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ ‖z₀‖ ∧ z ≠ z₀} ⊆ V)
    (hf_diff : DifferentiableOn ℂ f V) (hg₀ : AnalyticAt ℂ g₀ z₀) (hg₁ : AnalyticAt ℂ g₁ z₀)
    (hδ : 0 < δ) (hf_decomp : ∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) ‖z₀‖,
      f z = g₀ z + (1 - z / z₀) ^ β * g₁ z)
    (hβ : ∀ k : ℕ, β ≠ k) (hg₁_ne : g₁ z₀ ≠ 0) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦
        c n / (z₀ ^ (-(n : ℤ)) * (g₁ z₀ / Complex.Gamma (-β)) * (n : ℂ) ^ (-β - 1)) - 1)
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have hGβ : Complex.Gamma (-β) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ hβ k (neg_inj.mp hk)
  exact isBigO_div_sub_one_of_isBigO_zpow_cpow_sub hz₀ (div_ne_zero hg₁_ne hGβ)
    (isBigO_darboux_at_point hz₀ hf_sum hV_open hV_sub hf_diff hg₀ hg₁ hδ hf_decomp hβ)

/-- Root-test limit $\lim_{n \to \infty} \|c_n\|^{1/n} = \|z_0\|^{-1}$ for a dominant algebraic
singularity at $z_0 \neq 0$ when $g_1(z_0) \neq 0$. -/
theorem tendsto_darboux_at_point_root {c : ℕ → ℂ} {f g₀ g₁ : ℂ → ℂ} {V : Set ℂ} {z₀ : ℂ} {δ : ℝ}
    {β : ℂ} (hz₀ : z₀ ≠ 0)
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ ‖z₀‖ ∧ z ≠ z₀} ⊆ V)
    (hf_diff : DifferentiableOn ℂ f V) (hg₀ : AnalyticAt ℂ g₀ z₀) (hg₁ : AnalyticAt ℂ g₁ z₀)
    (hδ : 0 < δ) (hf_decomp : ∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) ‖z₀‖,
      f z = g₀ z + (1 - z / z₀) ^ β * g₁ z)
    (hβ : ∀ k : ℕ, β ≠ k) (hg₁_ne : g₁ z₀ ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ ‖c n‖ ^ (1 / (n : ℝ))) Filter.atTop (nhds ‖z₀‖⁻¹) := by
  have hGβ : Complex.Gamma (-β) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ hβ k (neg_inj.mp hk)
  exact tendsto_norm_rpow_inv_of_isBigO_div_sub_one hz₀ (div_ne_zero hg₁_ne hGβ)
    (isBigO_darboux_at_point_div_sub_one hz₀ hf_sum hV_open hV_sub hf_diff hg₀ hg₁ hδ
      hf_decomp hβ hg₁_ne)

/-- Cauchy--Hadamard `limsup` identity $\limsup_{n \to \infty} \|c_n\|^{1/n} = \|z_0\|^{-1}$ under
the hypotheses of `Asymptotics.isBigO_darboux_at_point` when $g_1(z_0) \neq 0$. -/
theorem limsup_darboux_at_point_root {c : ℕ → ℂ} {f g₀ g₁ : ℂ → ℂ} {V : Set ℂ} {z₀ : ℂ} {δ : ℝ}
    {β : ℂ} (hz₀ : z₀ ≠ 0)
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ ‖z₀‖ ∧ z ≠ z₀} ⊆ V)
    (hf_diff : DifferentiableOn ℂ f V) (hg₀ : AnalyticAt ℂ g₀ z₀) (hg₁ : AnalyticAt ℂ g₁ z₀)
    (hδ : 0 < δ) (hf_decomp : ∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) ‖z₀‖,
      f z = g₀ z + (1 - z / z₀) ^ β * g₁ z)
    (hβ : ∀ k : ℕ, β ≠ k) (hg₁_ne : g₁ z₀ ≠ 0) :
    Filter.limsup (fun n : ℕ ↦ (‖c n‖ : ℝ) ^ (1 / (n : ℝ))) Filter.atTop = ‖z₀‖⁻¹ :=
  (tendsto_darboux_at_point_root hz₀ hf_sum hV_open hV_sub hf_diff hg₀ hg₁ hδ hf_decomp hβ
    hg₁_ne).limsup_eq

private lemma one_half_ne_natCast (k : ℕ) : (1 / 2 : ℂ) ≠ (k : ℂ) := by
  intro hk
  have hre := congrArg Complex.re hk
  simp only [Complex.one_re, Complex.div_ofNat_re, Complex.natCast_re] at hre
  have h2 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
  have hnat : 1 = 2 * k := by exact_mod_cast h2
  omega

private lemma div_gamma_neg_one_half (w : ℂ) :
    w / Complex.Gamma (-(1 / 2 : ℂ)) = -w / (2 * (Real.sqrt Real.pi : ℂ)) := by
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show -(1 / 2 : ℂ) = (-1 / 2 : ℂ) by norm_num, Complex.gamma_neg_one_half]
  field_simp [hsqrt]

/-- Square-root ($\beta = 1/2$) specialization of `Asymptotics.isBigO_darboux_unit_disk` at $z = 1$,
using $\Gamma(-1/2) = -2\sqrt{\pi}$:
$$c_n - \left(-\frac{f_1(1)}{2\sqrt{\pi}}\right) n^{-3/2} = O\!\left(n^{-5/2}\right).$$ -/
theorem isBigO_darboux_sqrt_at_one {c : ℕ → ℂ} {f f₀ f₁ : ℂ → ℂ} {V : Set ℂ} {δ : ℝ}
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ 1} ⊆ V) (hf_diff : DifferentiableOn ℂ f V)
    (hf₀ : AnalyticAt ℂ f₀ 1) (hf₁ : AnalyticAt ℂ f₁ 1) (hδ : 0 < δ)
    (hf_decomp : ∀ z ∈ Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1,
      f z = f₀ z + (1 - z) ^ (1 / 2 : ℂ) * f₁ z) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦ c n - (-f₁ 1 / (2 * (Real.sqrt Real.pi : ℂ))) * (n : ℂ) ^ (-3 / 2 : ℂ))
      (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 2 : ℝ)) := by
  have h := isBigO_darboux_unit_disk hf_sum hV_open hV_sub hf_diff hf₀ hf₁ hδ hf_decomp
    one_half_ne_natCast
  rw [div_gamma_neg_one_half (f₁ 1), show -(1 / 2 : ℂ) - 1 = (-3 / 2 : ℂ) by norm_num] at h
  have hre : -(1 / 2 : ℂ).re - 2 = (-5 / 2 : ℝ) := by norm_num
  rwa [hre] at h

/-- Multiplicative $(1 + O(1/n))$ form of `Asymptotics.isBigO_darboux_sqrt_at_one` when
$f_1(1) \neq 0$. -/
theorem isBigO_darboux_sqrt_at_one_div_sub_one {c : ℕ → ℂ} {f f₀ f₁ : ℂ → ℂ} {V : Set ℂ} {δ : ℝ}
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ 1} ⊆ V) (hf_diff : DifferentiableOn ℂ f V)
    (hf₀ : AnalyticAt ℂ f₀ 1) (hf₁ : AnalyticAt ℂ f₁ 1) (hδ : 0 < δ)
    (hf_decomp : ∀ z ∈ Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1,
      f z = f₀ z + (1 - z) ^ (1 / 2 : ℂ) * f₁ z)
    (hf₁_ne : f₁ 1 ≠ 0) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦
        c n / ((-f₁ 1 / (2 * (Real.sqrt Real.pi : ℂ))) * (n : ℂ) ^ (-3 / 2 : ℂ)) - 1)
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have h := isBigO_darboux_unit_disk_div_sub_one hf_sum hV_open hV_sub hf_diff hf₀ hf₁ hδ
    hf_decomp one_half_ne_natCast hf₁_ne
  rwa [div_gamma_neg_one_half (f₁ 1), show -(1 / 2 : ℂ) - 1 = (-3 / 2 : ℂ) by norm_num] at h

/-- Root-test limit $\lim_{n \to \infty} \|c_n\|^{1/n} = 1$ for a square-root branch at $z = 1$
when $f_1(1) \neq 0$. -/
theorem tendsto_darboux_sqrt_at_one_root {c : ℕ → ℂ} {f f₀ f₁ : ℂ → ℂ} {V : Set ℂ} {δ : ℝ}
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ 1} ⊆ V) (hf_diff : DifferentiableOn ℂ f V)
    (hf₀ : AnalyticAt ℂ f₀ 1) (hf₁ : AnalyticAt ℂ f₁ 1) (hδ : 0 < δ)
    (hf_decomp : ∀ z ∈ Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1,
      f z = f₀ z + (1 - z) ^ (1 / 2 : ℂ) * f₁ z)
    (hf₁_ne : f₁ 1 ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ ‖c n‖ ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) :=
  tendsto_darboux_unit_disk_root hf_sum hV_open hV_sub hf_diff hf₀ hf₁ hδ hf_decomp
    one_half_ne_natCast hf₁_ne

/-- Cauchy--Hadamard `limsup` identity $\limsup_{n \to \infty} \|c_n\|^{1/n} = 1$ for a square-root
branch at $z = 1$ when $f_1(1) \neq 0$. -/
theorem limsup_darboux_sqrt_at_one_root {c : ℕ → ℂ} {f f₀ f₁ : ℂ → ℂ} {V : Set ℂ} {δ : ℝ}
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ 1} ⊆ V) (hf_diff : DifferentiableOn ℂ f V)
    (hf₀ : AnalyticAt ℂ f₀ 1) (hf₁ : AnalyticAt ℂ f₁ 1) (hδ : 0 < δ)
    (hf_decomp : ∀ z ∈ Metric.ball (1 : ℂ) δ ∩ Metric.ball (0 : ℂ) 1,
      f z = f₀ z + (1 - z) ^ (1 / 2 : ℂ) * f₁ z)
    (hf₁_ne : f₁ 1 ≠ 0) :
    Filter.limsup (fun n : ℕ ↦ (‖c n‖ : ℝ) ^ (1 / (n : ℝ))) Filter.atTop = 1 :=
  limsup_darboux_unit_disk_root hf_sum hV_open hV_sub hf_diff hf₀ hf₁ hδ hf_decomp
    one_half_ne_natCast hf₁_ne

/-- Square-root ($\beta = 1/2$) specialization of `Asymptotics.isBigO_darboux_at_point` at a
dominant singularity $z_0 \neq 0$:
$$c_n - z_0^{-n}\left(-\frac{g_1(z_0)}{2\sqrt{\pi}}\right) n^{-3/2}
  = O\!\left(\|z_0\|^{-n}\, n^{-5/2}\right).$$ -/
theorem isBigO_darboux_sqrt_at_point {c : ℕ → ℂ} {f g₀ g₁ : ℂ → ℂ} {V : Set ℂ} {z₀ : ℂ} {δ : ℝ}
    (hz₀ : z₀ ≠ 0) (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ ‖z₀‖ ∧ z ≠ z₀} ⊆ V)
    (hf_diff : DifferentiableOn ℂ f V) (hg₀ : AnalyticAt ℂ g₀ z₀) (hg₁ : AnalyticAt ℂ g₁ z₀)
    (hδ : 0 < δ) (hf_decomp : ∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) ‖z₀‖,
      f z = g₀ z + (1 - z / z₀) ^ (1 / 2 : ℂ) * g₁ z) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦
        c n - z₀ ^ (-(n : ℤ)) * (-g₁ z₀ / (2 * (Real.sqrt Real.pi : ℂ))) *
          (n : ℂ) ^ (-3 / 2 : ℂ))
      (fun n : ℕ ↦ ‖z₀‖ ^ (-(n : ℤ)) * (n : ℝ) ^ (-5 / 2 : ℝ)) := by
  have h := isBigO_darboux_at_point hz₀ hf_sum hV_open hV_sub hf_diff hg₀ hg₁ hδ hf_decomp
    one_half_ne_natCast
  rw [div_gamma_neg_one_half (g₁ z₀), show -(1 / 2 : ℂ) - 1 = (-3 / 2 : ℂ) by norm_num] at h
  have hre : -(1 / 2 : ℂ).re - 2 = (-5 / 2 : ℝ) := by norm_num
  rwa [hre] at h

/-- Multiplicative $(1 + O(1/n))$ form of `Asymptotics.isBigO_darboux_sqrt_at_point` when
$g_1(z_0) \neq 0$. -/
theorem isBigO_darboux_sqrt_at_point_div_sub_one {c : ℕ → ℂ} {f g₀ g₁ : ℂ → ℂ} {V : Set ℂ}
    {z₀ : ℂ} {δ : ℝ} (hz₀ : z₀ ≠ 0)
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ ‖z₀‖ ∧ z ≠ z₀} ⊆ V)
    (hf_diff : DifferentiableOn ℂ f V) (hg₀ : AnalyticAt ℂ g₀ z₀) (hg₁ : AnalyticAt ℂ g₁ z₀)
    (hδ : 0 < δ) (hf_decomp : ∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) ‖z₀‖,
      f z = g₀ z + (1 - z / z₀) ^ (1 / 2 : ℂ) * g₁ z)
    (hg₁_ne : g₁ z₀ ≠ 0) :
    IsBigO Filter.atTop
      (fun n : ℕ ↦
        c n / (z₀ ^ (-(n : ℤ)) * (-g₁ z₀ / (2 * (Real.sqrt Real.pi : ℂ))) *
          (n : ℂ) ^ (-3 / 2 : ℂ)) - 1)
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have h := isBigO_darboux_at_point_div_sub_one hz₀ hf_sum hV_open hV_sub hf_diff hg₀ hg₁ hδ
    hf_decomp one_half_ne_natCast hg₁_ne
  rwa [div_gamma_neg_one_half (g₁ z₀), show -(1 / 2 : ℂ) - 1 = (-3 / 2 : ℂ) by norm_num] at h

/-- Root-test limit $\lim_{n \to \infty} \|c_n\|^{1/n} = \|z_0\|^{-1}$ for a square-root branch at
$z_0 \neq 0$ when $g_1(z_0) \neq 0$. -/
theorem tendsto_darboux_sqrt_at_point_root {c : ℕ → ℂ} {f g₀ g₁ : ℂ → ℂ} {V : Set ℂ} {z₀ : ℂ}
    {δ : ℝ} (hz₀ : z₀ ≠ 0)
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ ‖z₀‖ ∧ z ≠ z₀} ⊆ V)
    (hf_diff : DifferentiableOn ℂ f V) (hg₀ : AnalyticAt ℂ g₀ z₀) (hg₁ : AnalyticAt ℂ g₁ z₀)
    (hδ : 0 < δ) (hf_decomp : ∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) ‖z₀‖,
      f z = g₀ z + (1 - z / z₀) ^ (1 / 2 : ℂ) * g₁ z)
    (hg₁_ne : g₁ z₀ ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ ‖c n‖ ^ (1 / (n : ℝ))) Filter.atTop (nhds ‖z₀‖⁻¹) :=
  tendsto_darboux_at_point_root hz₀ hf_sum hV_open hV_sub hf_diff hg₀ hg₁ hδ hf_decomp
    one_half_ne_natCast hg₁_ne

/-- Cauchy--Hadamard `limsup` identity $\limsup_{n \to \infty} \|c_n\|^{1/n} = \|z_0\|^{-1}$ for a
square-root branch at $z_0 \neq 0$ when $g_1(z_0) \neq 0$. -/
theorem limsup_darboux_sqrt_at_point_root {c : ℕ → ℂ} {f g₀ g₁ : ℂ → ℂ} {V : Set ℂ} {z₀ : ℂ}
    {δ : ℝ} (hz₀ : z₀ ≠ 0)
    (hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, HasSum (fun n ↦ c n * z ^ n) (f z))
    (hV_open : IsOpen V) (hV_sub : {z : ℂ | ‖z‖ ≤ ‖z₀‖ ∧ z ≠ z₀} ⊆ V)
    (hf_diff : DifferentiableOn ℂ f V) (hg₀ : AnalyticAt ℂ g₀ z₀) (hg₁ : AnalyticAt ℂ g₁ z₀)
    (hδ : 0 < δ) (hf_decomp : ∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) ‖z₀‖,
      f z = g₀ z + (1 - z / z₀) ^ (1 / 2 : ℂ) * g₁ z)
    (hg₁_ne : g₁ z₀ ≠ 0) :
    Filter.limsup (fun n : ℕ ↦ (‖c n‖ : ℝ) ^ (1 / (n : ℝ))) Filter.atTop = ‖z₀‖⁻¹ :=
  limsup_darboux_at_point_root hz₀ hf_sum hV_open hV_sub hf_diff hg₀ hg₁ hδ hf_decomp
    one_half_ne_natCast hg₁_ne

/-! ### 4. Concrete Positive and Hypothesis-Sharpness Witnesses -/

private lemma one_sub_slitPlane_witness :
    IsOpen {z : ℂ | 1 - z ∈ Complex.slitPlane} ∧
      {z : ℂ | ‖z‖ ≤ 1 ∧ z ≠ 1} ⊆ {z : ℂ | 1 - z ∈ Complex.slitPlane} ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ))
        {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
  ⟨Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id),
    fun _ ⟨hz, hne⟩ ↦ one_sub_mem_slitPlane_of_norm_le_one_ne_one hz hne,
    fun _ hz ↦ (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow
      (differentiableAt_const _) hz).differentiableWithinAt⟩

/-- Positive intended-domain witness: instantiating `Asymptotics.isBigO_darboux_sqrt_at_one` on the
principal square-root branch $f(z) = (1 - z)^{1/2}$ over the slit-plane domain
$V = \{z \in \mathbb{C} : 1 - z \in \mathrm{slitPlane}\}$ yields
$\mathrm{darbouxBinomCoeff}(1/2, n) - (-1/(2\sqrt{\pi})) n^{-3/2} = O(n^{-5/2})$. -/
theorem isBigO_darbouxBinomCoeff_one_half_sub :
    IsBigO Filter.atTop
      (fun n : ℕ ↦
        darbouxBinomCoeff (1 / 2 : ℂ) n -
          (-1 / (2 * (Real.sqrt Real.pi : ℂ))) * (n : ℂ) ^ (-3 / 2 : ℂ))
      (fun n : ℕ ↦ (n : ℝ) ^ (-5 / 2 : ℝ)) := by
  obtain ⟨hV_open, hV_sub, hf_diff⟩ := one_sub_slitPlane_witness
  exact isBigO_darboux_sqrt_at_one (f₀ := fun _ ↦ 0) (f₁ := fun _ ↦ 1) (δ := 1)
    (fun _ hz ↦ hasSum_darbouxBinomCoeff (1 / 2 : ℂ) hz) hV_open hV_sub hf_diff
    analyticAt_const analyticAt_const zero_lt_one (fun _ _ ↦ by ring)

/-- Positive root-test witness for $(1 - z)^{1/2}$:
$\lim_{n \to \infty} \|\mathrm{darbouxBinomCoeff}(1/2, n)\|^{1/n} = 1$. -/
theorem tendsto_darbouxBinomCoeff_one_half_root :
    Filter.Tendsto
      (fun n : ℕ ↦ ‖darbouxBinomCoeff (1 / 2 : ℂ) n‖ ^ (1 / (n : ℝ)))
      Filter.atTop (nhds 1) := by
  obtain ⟨hV_open, hV_sub, hf_diff⟩ := one_sub_slitPlane_witness
  exact tendsto_darboux_sqrt_at_one_root (f₀ := fun _ ↦ 0) (f₁ := fun _ ↦ 1) (δ := 1)
    (fun _ hz ↦ hasSum_darbouxBinomCoeff (1 / 2 : ℂ) hz) hV_open hV_sub hf_diff
    analyticAt_const analyticAt_const zero_lt_one (fun _ _ ↦ by ring) one_ne_zero

/-- Sharpness of the non-integer-exponent hypothesis $\forall k : \mathbb{N},\; \beta \neq k$:
for the polynomial $(1 - z)^1$ ($\beta = 1 \in \mathbb{N}$), all analytic and decomposition
hypotheses of `Asymptotics.tendsto_darboux_unit_disk_root` hold with $f_0 = 0$, $f_1 = 1 \neq 0$,
and $V = \mathbb{C}$, yet $\|\mathrm{darbouxBinomCoeff}(1, n)\|^{1/n} = 0$ for all $n \ge 2$ and
therefore converges to $0$ rather than $1$. -/
theorem tendsto_darbouxBinomCoeff_one_root_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ ‖darbouxBinomCoeff ((1 : ℕ) : ℂ) n‖ ^ (1 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hexp_ne : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero (by positivity)
  rw [darbouxBinomCoeff_natCast_of_lt (by omega : 1 < n), norm_zero, Real.zero_rpow hexp_ne]

/-- At $\beta = 1 \in \mathbb{N}$, $\|\mathrm{darbouxBinomCoeff}(1, n)\|^{1/n}$ does not converge to
$1$, confirming that `hβ : ∀ k : ℕ, β ≠ k` cannot be dropped in
`Asymptotics.tendsto_darboux_unit_disk_root`. -/
theorem not_tendsto_darbouxBinomCoeff_one_root :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ ‖darbouxBinomCoeff ((1 : ℕ) : ℂ) n‖ ^ (1 / (n : ℝ)))
      Filter.atTop (nhds 1) :=
  fun h1 ↦ zero_ne_one (tendsto_nhds_unique tendsto_darbouxBinomCoeff_one_root_zero h1)

/-- At $\beta = 1 \in \mathbb{N}$, the multiplicative $(1 + O(1/n))$ conclusion of
`Asymptotics.isBigO_darboux_unit_disk_div_sub_one` also fails. -/
theorem not_isBigO_darbouxBinomCoeff_one_div_sub_one :
    ¬ IsBigO Filter.atTop
      (fun n : ℕ ↦
        darbouxBinomCoeff ((1 : ℕ) : ℂ) n /
          (((1 : ℂ) / Complex.Gamma (-((1 : ℕ) : ℂ))) * (n : ℂ) ^ (-((1 : ℕ) : ℂ) - 1)) - 1)
      (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  intro hO
  have htend := hO.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hconst : Tendsto
      (fun n : ℕ ↦
        darbouxBinomCoeff ((1 : ℕ) : ℂ) n /
          (((1 : ℂ) / Complex.Gamma (-((1 : ℕ) : ℂ))) * (n : ℂ) ^ (-((1 : ℕ) : ℂ) - 1)) - 1)
      atTop (𝓝 (-1 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [darbouxBinomCoeff_natCast_of_lt (by omega : 1 < n), zero_div, zero_sub]
  have heq : (-1 : ℂ) = 0 := tendsto_nhds_unique hconst htend
  norm_num at heq

end Asymptotics
