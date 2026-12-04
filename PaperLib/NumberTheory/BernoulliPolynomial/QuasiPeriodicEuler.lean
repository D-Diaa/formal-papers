module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier
import Mathlib.Analysis.PSeries

/-!
# Quasi-Periodic Euler Functions and Half-Integer Fourier Series

This module develops the anti-periodic (quasi-periodic) Euler functions $\overline{E}_n(t)$ on
$\mathbb{Q}$ and $\mathbb{R}$ (regularized to $0$ at $t \in \mathbb{Z}$ when $n = 0$), their exact
bridges to midpoint-regularized periodic Bernoulli functions $\widetilde{B}_{n+1}$, integer shift
anti-periodicity, parity reflection, alternating multiplication formulas for odd moduli, continuity
and one-sided limits at integer jump points, unit-interval Fourier integrals of affine-modulated
kernels $e^{\pi i (a x + y)} \overline{E}_n(a x + y)$, and bilateral half-integer Fourier series
expansions (unconditional for $n \ge 1$ and via symmetric partial sums for all $n \in \mathbb{N}$).

## Main declarations

- `Rat.quasiPeriodicEuler`, `Real.quasiPeriodicEuler`, `Real.quasiPeriodicEuler_ratCast`:
  quasi-periodic Euler functions on $\mathbb{Q}$ and $\mathbb{R}$ and compatibility under
  $\mathbb{Q} \hookrightarrow \mathbb{R}$.
- `Real.quasiPeriodicEuler_eq_periodicBernoulli_sub`,
  `Real.quasiPeriodicEuler_eq_neg_mul_periodicBernoulli_sub`: exact bridges expressing
  $\overline{E}_n(t)$ in terms of `Real.periodicBernoulli (n + 1)` for all $n \in \mathbb{N}$ and
  $t \in \mathbb{R}$.
- `Real.quasiPeriodicEuler_add_one`, `Real.quasiPeriodicEuler_add_intCast`,
  `Real.quasiPeriodicEuler_neg`, `Real.quasiPeriodicEuler_neg_eq_ite`,
  `Real.quasiPeriodicEuler_raabe_odd`: unit anti-periodicity, integer shift law, parity and
  piecewise reflection, and alternating multiplication formula for odd moduli $q$.
- `Real.continuous_quasiPeriodicEuler_of_one_le`,
  `Real.continuousAt_quasiPeriodicEuler_zero_of_fract_ne_zero`,
  `Real.tendsto_quasiPeriodicEuler_zero_nhdsGT_intCast`,
  `Real.tendsto_quasiPeriodicEuler_zero_nhdsLT_intCast`: continuity on $\mathbb{R}$ for $n \ge 1$,
  continuity off $\mathbb{Z}$ at $n = 0$, and one-sided limits at $k \in \mathbb{Z}$.
- `Bernoulli.periodic_exp_pi_mul_quasiPeriodicEuler`,
  `Bernoulli.ae_continuousAt_exp_pi_mul_quasiPeriodicEuler`,
  `Bernoulli.integral_exp_pi_mul_quasiPeriodicEuler_mul_exp`,
  `Bernoulli.integral_exp_pi_mul_affine_quasiPeriodicEuler_mul_exp`,
  `Bernoulli.hasSum_quasiPeriodicEuler_fourier`,
  `Bernoulli.tendsto_symmSum_quasiPeriodicEuler_fourier`: regularity and unit-interval Fourier
  coefficients of modulated quasi-periodic Euler kernels, together with bilateral half-integer
  Fourier expansions.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Real Interval Topology Polynomial

section PrivateHelpers

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (q : ℕ) (f : ℕ → M) :
    ∑ s ∈ Finset.range (2 * q), f s = ∑ j ∈ Finset.range q, (f (2 * j) + f (2 * j + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

private lemma eulerFun_ratCast (n : ℕ) (q : ℚ) :
    eulerFun n (q : ℝ) = (((Polynomial.euler n).eval q : ℚ) : ℝ) := by
  rw [eulerFun_def, Polynomial.aeval_def]
  generalize Polynomial.euler n = p
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [Polynomial.eval₂_add, Polynomial.eval_add, h₁, h₂, Rat.cast_add]
  | monomial k c =>
    have hc : algebraMap ℚ ℝ c = (c : ℝ) := calc
      algebraMap ℚ ℝ c = algebraMap ℚ ℝ (Rat.cast c) := by rw [Rat.cast_id]
      _ = (c : ℝ) := map_ratCast (algebraMap ℚ ℝ) c
    rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial, hc]
    push_cast; rfl

private lemma polynomial_hasDerivAt_real (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval t) (P.derivative.eval x) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]; rw [Polynomial.derivative_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial k c =>
    simp_rw [Polynomial.eval_monomial]
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
    exact ((hasDerivAt_pow k x).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_eulerFun_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (eulerFun (n + 1)) (((n : ℝ) + 1) * eulerFun n x) x := by
  have hfn : eulerFun (n + 1) =
      fun t : ℝ ↦ ((Polynomial.euler (n + 1)).map (algebraMap ℚ ℝ)).eval t := by
    ext t; rw [eulerFun_def, Polynomial.aeval_def, Polynomial.eval_map]
  rw [hfn]
  refine (polynomial_hasDerivAt_real ((Polynomial.euler (n + 1)).map (algebraMap ℚ ℝ))
    x).congr_deriv ?_
  rw [Polynomial.derivative_map, Polynomial.derivative_euler_add_one]
  simp [eulerFun_def, Polynomial.aeval_def, Polynomial.eval_map]

@[fun_prop] private lemma continuous_eulerFun (n : ℕ) : Continuous (eulerFun n) := by
  have hpoly : eulerFun n = fun u : ℝ ↦ ((Polynomial.euler n).map (algebraMap ℚ ℝ)).eval u := by
    ext u; rw [eulerFun_def, Polynomial.aeval_def, Polynomial.eval_map]
  rw [hpoly]; exact ((Polynomial.euler n).map (algebraMap ℚ ℝ)).continuous

private lemma exp_neg_two_pi_I_mul_sub_half (k : ℤ) :
    Complex.exp (-(2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2))) = -1 := by
  rw [show -(2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2)) =
      ((-k : ℤ) : ℂ) * (2 * (π : ℂ) * I) + (π : ℂ) * I by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

private lemma two_pi_I_mul_sub_half_ne_zero (k : ℤ) :
    2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2) ≠ 0 := by
  refine mul_ne_zero two_pi_I_ne_zero fun h ↦ ?_
  have h2 : (2 : ℂ) * ((k : ℂ) - 1 / 2) = 0 := by rw [h, mul_zero]
  have hodd : (2 * k - 1 : ℤ) = 0 :=
    mod_cast (by linear_combination h2 : (2 : ℂ) * (k : ℂ) - 1 = 0)
  omega

private lemma exp_pi_I_mul_intCast (a : ℤ) :
    Complex.exp ((π : ℂ) * I * (a : ℂ)) = (-1 : ℂ) ^ a := by
  rw [show (π : ℂ) * I * (a : ℂ) = (a : ℂ) * ((π : ℂ) * I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma norm_exp_pi_I_mul_ofReal (t : ℝ) :
    ‖Complex.exp ((π : ℂ) * I * (t : ℂ))‖ = 1 := by
  rw [show (π : ℂ) * I * (t : ℂ) = ((π * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_two_pi_I_mul_ofReal (t : ℝ) :
    ‖Complex.exp (2 * (π : ℂ) * I * (t : ℂ))‖ = 1 := by
  rw [show 2 * (π : ℂ) * I * (t : ℂ) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

end PrivateHelpers

public section

namespace Rat

/-- The $n$-th quasi-periodic Euler function $\overline{E}_n(t) \in \mathbb{Q}$ for
$t \in \mathbb{Q}$, vanishing at integers when $n = 0$ and given by
$(-1)^{\lfloor t \rfloor} E_n(\{t\})$ otherwise. -/
@[expose] noncomputable def quasiPeriodicEuler (n : ℕ) (t : ℚ) : ℚ :=
  if Int.fract t = 0 ∧ n = 0 then 0
  else (-1 : ℚ) ^ ⌊t⌋ * (Polynomial.euler n).eval (Int.fract t)

/-- Definitional unfolding of `Rat.quasiPeriodicEuler`. -/
theorem quasiPeriodicEuler_def (n : ℕ) (t : ℚ) :
    Rat.quasiPeriodicEuler n t =
      if Int.fract t = 0 ∧ n = 0 then 0
      else (-1 : ℚ) ^ ⌊t⌋ * (Polynomial.euler n).eval (Int.fract t) := rfl

/-- At $n = 0$, `Rat.quasiPeriodicEuler` vanishes whenever $\{t\} = 0$. -/
@[simp, grind =] theorem quasiPeriodicEuler_zero_of_fract_eq_zero {t : ℚ} (ht : Int.fract t = 0) :
    Rat.quasiPeriodicEuler 0 t = 0 := by simp [Rat.quasiPeriodicEuler, ht]

/-- At $n = 0$, `Rat.quasiPeriodicEuler` vanishes at every integer $k \in \mathbb{Z}$. -/
@[grind =] theorem quasiPeriodicEuler_zero_intCast (k : ℤ) :
    Rat.quasiPeriodicEuler 0 (k : ℚ) = 0 := by simp

/-- When $\{t\} \ne 0$, $\overline{E}_0(t) = (-1)^{\lfloor t \rfloor}$ on $\mathbb{Q}$. -/
theorem quasiPeriodicEuler_zero_of_fract_ne_zero {t : ℚ} (ht : Int.fract t ≠ 0) :
    Rat.quasiPeriodicEuler 0 t = (-1 : ℚ) ^ ⌊t⌋ := by simp [Rat.quasiPeriodicEuler, ht]

/-- When $\{t\} \ne 0$, $\overline{E}_n(t) = (-1)^{\lfloor t \rfloor} E_n(\{t\})$ on
$\mathbb{Q}$. -/
theorem quasiPeriodicEuler_of_fract_ne_zero (n : ℕ) {t : ℚ} (ht : Int.fract t ≠ 0) :
    Rat.quasiPeriodicEuler n t = (-1 : ℚ) ^ ⌊t⌋ * (Polynomial.euler n).eval (Int.fract t) := by
  simp [Rat.quasiPeriodicEuler, ht]

/-- When $n \ne 0$, $\overline{E}_n(t) = (-1)^{\lfloor t \rfloor} E_n(\{t\})$ for all
$t \in \mathbb{Q}$. -/
theorem quasiPeriodicEuler_of_ne_zero {n : ℕ} (hn : n ≠ 0) (t : ℚ) :
    Rat.quasiPeriodicEuler n t = (-1 : ℚ) ^ ⌊t⌋ * (Polynomial.euler n).eval (Int.fract t) := by
  simp [Rat.quasiPeriodicEuler, hn]

/-- Evaluation of $\overline{E}_n(0)$ on $\mathbb{Q}$: $0$ if $n = 0$, and $E_n(0)$ otherwise. -/
theorem quasiPeriodicEuler_eval_zero (n : ℕ) :
    Rat.quasiPeriodicEuler n 0 = if n = 0 then 0 else (Polynomial.euler n).eval 0 := by
  by_cases hn : n = 0 <;> simp [Rat.quasiPeriodicEuler, hn]

end Rat

namespace Real

/-- The $n$-th quasi-periodic Euler function $\overline{E}_n(t) \in \mathbb{R}$ for
$t \in \mathbb{R}$, vanishing at integers when $n = 0$ and given by
$(-1)^{\lfloor t \rfloor} E_n(\{t\})$ otherwise. -/
@[expose] noncomputable def quasiPeriodicEuler (n : ℕ) (t : ℝ) : ℝ :=
  if Int.fract t = 0 ∧ n = 0 then 0 else (-1 : ℝ) ^ ⌊t⌋ * eulerFun n (Int.fract t)

/-- Definitional unfolding of `Real.quasiPeriodicEuler`. -/
theorem quasiPeriodicEuler_def (n : ℕ) (t : ℝ) :
    Real.quasiPeriodicEuler n t =
      if Int.fract t = 0 ∧ n = 0 then 0 else (-1 : ℝ) ^ ⌊t⌋ * eulerFun n (Int.fract t) := rfl

/-- At $n = 0$, `Real.quasiPeriodicEuler` vanishes whenever $\{t\} = 0$. -/
@[simp, grind =] theorem quasiPeriodicEuler_zero_of_fract_eq_zero {t : ℝ} (ht : Int.fract t = 0) :
    Real.quasiPeriodicEuler 0 t = 0 := by simp [Real.quasiPeriodicEuler, ht]

/-- At $n = 0$, `Real.quasiPeriodicEuler` vanishes at every integer $k \in \mathbb{Z}$. -/
@[grind =] theorem quasiPeriodicEuler_zero_intCast (k : ℤ) :
    Real.quasiPeriodicEuler 0 (k : ℝ) = 0 := by simp

/-- When $\{t\} \ne 0$, $\overline{E}_0(t) = (-1)^{\lfloor t \rfloor}$ on $\mathbb{R}$. -/
theorem quasiPeriodicEuler_zero_of_fract_ne_zero {t : ℝ} (ht : Int.fract t ≠ 0) :
    Real.quasiPeriodicEuler 0 t = (-1 : ℝ) ^ ⌊t⌋ := by simp [Real.quasiPeriodicEuler, ht]

/-- When $\{t\} \ne 0$, $\overline{E}_n(t) = (-1)^{\lfloor t \rfloor} E_n(\{t\})$ on
$\mathbb{R}$. -/
theorem quasiPeriodicEuler_of_fract_ne_zero (n : ℕ) {t : ℝ} (ht : Int.fract t ≠ 0) :
    Real.quasiPeriodicEuler n t = (-1 : ℝ) ^ ⌊t⌋ * eulerFun n (Int.fract t) := by
  simp [Real.quasiPeriodicEuler, ht]

/-- When $n \ne 0$, $\overline{E}_n(t) = (-1)^{\lfloor t \rfloor} E_n(\{t\})$ for all
$t \in \mathbb{R}$. -/
theorem quasiPeriodicEuler_of_ne_zero {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    Real.quasiPeriodicEuler n t = (-1 : ℝ) ^ ⌊t⌋ * eulerFun n (Int.fract t) := by
  simp [Real.quasiPeriodicEuler, hn]

/-- Away from $n = 0$ with $\{t\} = 0$, `Real.quasiPeriodicEuler` agrees with
$(-1)^{\lfloor t \rfloor} E_n(\{t\})$. -/
theorem quasiPeriodicEuler_eq_mul_eulerFun_fract {n : ℕ} {t : ℝ}
    (h : ¬ (Int.fract t = 0 ∧ n = 0)) :
    Real.quasiPeriodicEuler n t = (-1 : ℝ) ^ ⌊t⌋ * eulerFun n (Int.fract t) := by
  simp [Real.quasiPeriodicEuler, h]

/-- On the open unit interval $(0, 1)$, $\overline{E}_n(t) = E_n(t)$ for every
$n \in \mathbb{N}$. -/
theorem quasiPeriodicEuler_eq_of_mem_Ioo (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.quasiPeriodicEuler n t = eulerFun n t := by
  rcases ht with ⟨ht0, ht1⟩
  have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using ht0.le, by simpa using ht1⟩
  have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0.le, ht1⟩
  rw [quasiPeriodicEuler_of_fract_ne_zero n (hfr.symm ▸ ht0.ne'), hfl, hfr, zpow_zero, one_mul]

/-- Evaluation of $\overline{E}_n(0)$ on $\mathbb{R}$: $0$ if $n = 0$, and $E_n(0)$ otherwise. -/
theorem quasiPeriodicEuler_eval_zero (n : ℕ) :
    Real.quasiPeriodicEuler n 0 = if n = 0 then 0 else eulerFun n 0 := by
  by_cases hn : n = 0 <;> simp [Real.quasiPeriodicEuler, hn]

/-- Compatibility of `Rat.quasiPeriodicEuler` and `Real.quasiPeriodicEuler` under $\mathbb{Q} \to
\mathbb{R}$. -/
@[simp, norm_cast] theorem quasiPeriodicEuler_ratCast (n : ℕ) (t : ℚ) :
    ((Rat.quasiPeriodicEuler n t : ℚ) : ℝ) = Real.quasiPeriodicEuler n (t : ℝ) := by
  rw [Rat.quasiPeriodicEuler_def, Real.quasiPeriodicEuler_def,
    ← Rat.cast_fract (α := ℝ) t, ← Rat.floor_cast (α := ℝ) t]
  by_cases h : Int.fract t = 0 ∧ n = 0
  · simp [h.1, h.2]
  · have hR : ¬ (((Int.fract t : ℚ) : ℝ) = 0 ∧ n = 0) := fun ⟨h1, h2⟩ ↦
      h ⟨Rat.cast_eq_zero.mp h1, h2⟩
    rw [ite_eq_right h, ite_eq_right hR, Rat.cast_mul, Rat.cast_zpow, Rat.cast_neg, Rat.cast_one,
      eulerFun_ratCast]

/-- Concrete evaluation $\overline{E}_0(2^{-1}) = 1$. -/
@[simp, grind =] theorem quasiPeriodicEuler_zero_half : Real.quasiPeriodicEuler 0 2⁻¹ = 1 := by
  rw [quasiPeriodicEuler_eq_of_mem_Ioo 0 ⟨by norm_num, by norm_num⟩, eulerFun_zero]

/-- Concrete evaluation $\overline{E}_1(0) = -1 / 2$. -/
@[simp, grind =] theorem quasiPeriodicEuler_one_zero : Real.quasiPeriodicEuler 1 0 = -1 / 2 := by
  rw [quasiPeriodicEuler_eval_zero]; norm_num

/-- Concrete evaluation $\overline{E}_1(2^{-1}) = 0$. -/
@[simp, grind =] theorem quasiPeriodicEuler_one_half : Real.quasiPeriodicEuler 1 2⁻¹ = 0 := by
  rw [quasiPeriodicEuler_eq_of_mem_Ioo 1 ⟨by norm_num, by norm_num⟩, eulerFun_one]; ring

/-- Concrete evaluation $\overline{E}_2(2^{-1}) = -1 / 4$. -/
@[simp, grind =] theorem quasiPeriodicEuler_two_half :
    Real.quasiPeriodicEuler 2 2⁻¹ = -1 / 4 := by
  rw [quasiPeriodicEuler_eq_of_mem_Ioo 2 ⟨by norm_num, by norm_num⟩, eulerFun_two]; ring

/-- Borel measurability of `Real.quasiPeriodicEuler n` on $\mathbb{R}$. -/
theorem measurable_quasiPeriodicEuler (n : ℕ) : Measurable (Real.quasiPeriodicEuler n) := by
  let piece : ℤ → ℝ → ℝ := fun m t ↦
    Set.indicator (Ioo (m : ℝ) ((m : ℝ) + 1))
        (fun x ↦ (-1 : ℝ) ^ m * eulerFun n (x - (m : ℝ))) t +
      Set.indicator {(m : ℝ)} (fun _ ↦ Real.quasiPeriodicEuler n (m : ℝ)) t
  have hmeas_piece : ∀ m : ℤ, Measurable (piece m) := fun m ↦
    ((Continuous.measurable (by fun_prop)).indicator measurableSet_Ioo).add
      (measurable_const.indicator (measurableSet_singleton _))
  refine measurable_of_tendsto_metrizable
    (f := fun N : ℕ ↦ fun t : ℝ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), piece m t)
    (fun N ↦ Finset.measurable_sum _ fun m _ ↦ hmeas_piece m)
    (tendsto_pi_nhds.mpr fun t ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.Ici_mem_atTop ⌊t⌋.natAbs] with N hN
  have ht_mem : ⌊t⌋ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    rw [Finset.mem_Icc]
    have h1 : |⌊t⌋| ≤ (N : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hN
    have h2 := abs_le.mp h1; omega
  rw [Finset.sum_eq_single ⌊t⌋]
  · dsimp only [piece]
    by_cases hfr0 : Int.fract t = 0
    · have ht_eq : t = (⌊t⌋ : ℝ) := by linarith [Int.floor_add_fract t]
      rw [Set.indicator_of_notMem (by rw [ht_eq]; simp),
        Set.indicator_of_mem (by rw [ht_eq]; simp), zero_add, ← ht_eq]
    · have hfr_pos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm hfr0)
      have hfr_lt : Int.fract t < 1 := Int.fract_lt_one t
      have hmem_ioo : t ∈ Ioo (⌊t⌋ : ℝ) ((⌊t⌋ : ℝ) + 1) := by
        have hd := Int.floor_add_fract t; exact ⟨by linarith, by linarith⟩
      have hnot_sing : t ∉ ({(⌊t⌋ : ℝ)} : Set ℝ) := by
        rw [mem_singleton_iff]; linarith [hmem_ioo.1]
      rw [Set.indicator_of_mem hmem_ioo, Set.indicator_of_notMem hnot_sing, add_zero,
        quasiPeriodicEuler_of_fract_ne_zero n hfr0, Int.fract]
  · intro m _ hm_ne; dsimp only [piece]
    have hnot_ioo : t ∉ Ioo (m : ℝ) ((m : ℝ) + 1) := fun hm_ioo ↦
      hm_ne (Int.floor_eq_iff.mpr ⟨hm_ioo.1.le, hm_ioo.2⟩).symm
    have hnot_sing : t ∉ ({(m : ℝ)} : Set ℝ) := by
      rw [mem_singleton_iff]; rintro rfl; exact hm_ne (Int.floor_intCast m).symm
    rw [Set.indicator_of_notMem hnot_ioo, Set.indicator_of_notMem hnot_sing, add_zero]
  · exact fun hnot ↦ absurd ht_mem hnot

/-- Exact bridge expressing `Real.quasiPeriodicEuler` in terms of `Real.periodicBernoulli` at $t$
and $t / 2$ for all $n \in \mathbb{N}$ and all $t \in \mathbb{R}$. -/
theorem quasiPeriodicEuler_eq_periodicBernoulli_sub (n : ℕ) (t : ℝ) :
    Real.quasiPeriodicEuler n t =
      2 / ((n : ℝ) + 1) *
        (Real.periodicBernoulli (n + 1) t -
          2 ^ (n + 1) * Real.periodicBernoulli (n + 1) (t / 2)) := by
  set m : ℤ := ⌊t⌋; set r : ℝ := Int.fract t
  have htr : t = (m : ℝ) + r := (Int.floor_add_fract t).symm
  have hr0 : 0 ≤ r := Int.fract_nonneg t
  have hr1 : r < 1 := Int.fract_lt_one t
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm_pow : (-1 : ℝ) ^ m = 1 := by rw [hk, ← two_mul, zpow_mul]; norm_num
    have ht2 : t / 2 = r / 2 + (k : ℝ) := by rw [htr, hk]; push_cast; ring
    have hfr_half : Int.fract (r / 2) = r / 2 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    by_cases h0 : r = 0 ∧ n = 0
    · rcases h0 with ⟨hrz, rfl⟩
      rw [quasiPeriodicEuler_zero_of_fract_eq_zero hrz, ht2, hrz]
      simp [Real.periodicBernoulli_one_of_fract_eq_zero hrz]
    · rw [quasiPeriodicEuler_eq_mul_eulerFun_fract h0, hm_pow, one_mul, eulerFun_eq_bernoulliFun,
        Real.periodicBernoulli_eq_bernoulliFun_fract (by simpa [Nat.add_eq_right] using h0),
        ht2, Real.periodicBernoulli_add_intCast,
        Real.periodicBernoulli_eq_bernoulliFun_fract (fun ⟨hfr0, hn1⟩ ↦ by
          rw [hfr_half] at hfr0; exact h0 ⟨by linarith, by omega⟩), hfr_half]
  · have hm_pow : (-1 : ℝ) ^ m = -1 := by rw [hk, zpow_add₀ (by norm_num), zpow_mul]; norm_num
    have ht2 : t / 2 = (r + 1) / 2 + (k : ℝ) := by rw [htr, hk]; push_cast; ring
    have hfr_half : Int.fract ((r + 1) / 2) = (r + 1) / 2 :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    have hne_half : Int.fract ((r + 1) / 2) ≠ 0 := by rw [hfr_half]; linarith
    by_cases h0 : r = 0 ∧ n = 0
    · rcases h0 with ⟨hrz, rfl⟩
      rw [quasiPeriodicEuler_zero_of_fract_eq_zero hrz,
        Real.periodicBernoulli_one_of_fract_eq_zero hrz, ht2, Real.periodicBernoulli_add_intCast,
        Real.periodicBernoulli_of_fract_ne_zero 1 hne_half, hfr_half, hrz]
      simp [bernoulliFun_one]
    · rw [quasiPeriodicEuler_eq_mul_eulerFun_fract h0, hm_pow, neg_one_mul,
        eulerFun_eq_bernoulliFun,
        Real.periodicBernoulli_eq_bernoulliFun_fract (by simpa [Nat.add_eq_right] using h0),
        ht2, Real.periodicBernoulli_add_intCast,
        Real.periodicBernoulli_of_fract_ne_zero (n + 1) hne_half, hfr_half]
      have hdup := bernoulliFun_duplication (n + 1) (Int.fract t)
      have hfr_r : Int.fract t = r := rfl
      rw [hfr_r] at hdup ⊢; linear_combination (2 / ((n : ℝ) + 1)) * hdup

/-- Exact difference bridge expressing `Real.quasiPeriodicEuler` in terms of
`Real.periodicBernoulli (n + 1)` at $t / 2$ and $(t + 1) / 2$ for all $n \in \mathbb{N}$ and all
$t \in \mathbb{R}$. -/
theorem quasiPeriodicEuler_eq_neg_mul_periodicBernoulli_sub (n : ℕ) (t : ℝ) :
    Real.quasiPeriodicEuler n t =
      -(2 ^ (n + 1) / ((n : ℝ) + 1)) *
        (Real.periodicBernoulli (n + 1) (t / 2) -
          Real.periodicBernoulli (n + 1) ((t + 1) / 2)) := by
  have hraabe := Real.periodicBernoulli_raabe (n + 1) 2 (by decide) (t / 2)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hraabe
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one, Nat.cast_ofNat,
    show t / 2 + 1 / (2 : ℝ) = (t + 1) / 2 by ring, show (2 : ℝ) * (t / 2) = t by ring,
    show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega, zpow_neg, zpow_natCast] at hraabe
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hbt : Real.periodicBernoulli (n + 1) t =
      2 ^ n * (Real.periodicBernoulli (n + 1) (t / 2) +
        Real.periodicBernoulli (n + 1) ((t + 1) / 2)) := by
    calc Real.periodicBernoulli (n + 1) t
      _ = 2 ^ n * ((2 ^ n)⁻¹ * Real.periodicBernoulli (n + 1) t) := by field_simp [h2n]
      _ = 2 ^ n * (Real.periodicBernoulli (n + 1) (t / 2) +
            Real.periodicBernoulli (n + 1) ((t + 1) / 2)) := by rw [← hraabe]
  rw [quasiPeriodicEuler_eq_periodicBernoulli_sub, hbt, pow_succ]; ring

/-- Integer-shift quasi-periodicity $\overline{E}_n(t + k) = (-1)^k \overline{E}_n(t)$ on
$\mathbb{R}$. -/
theorem quasiPeriodicEuler_add_intCast (n : ℕ) (t : ℝ) (k : ℤ) :
    Real.quasiPeriodicEuler n (t + (k : ℝ)) = (-1 : ℝ) ^ k * Real.quasiPeriodicEuler n t := by
  rw [quasiPeriodicEuler_def, quasiPeriodicEuler_def, Int.fract_add_intCast, Int.floor_add_intCast]
  split_ifs with h <;> [simp; (rw [zpow_add₀ (by norm_num)]; ring)]

/-- Unit anti-periodicity $\overline{E}_n(t + 1) = -\overline{E}_n(t)$ on $\mathbb{R}$. -/
@[simp, grind =] theorem quasiPeriodicEuler_add_one (n : ℕ) (t : ℝ) :
    Real.quasiPeriodicEuler n (t + 1) = -Real.quasiPeriodicEuler n t := by
  simpa using quasiPeriodicEuler_add_intCast n t 1

/-- The $n$-th quasi-periodic Euler function is $1$-antiperiodic on $\mathbb{R}$. -/
theorem antiperiodic_quasiPeriodicEuler (n : ℕ) :
    Function.Antiperiodic (Real.quasiPeriodicEuler n) 1 := quasiPeriodicEuler_add_one n

/-- Parity reflection $\overline{E}_n(-t) = (-1)^{n+1} \overline{E}_n(t)$ for all
$n \in \mathbb{N}$ and all $t \in \mathbb{R}$. -/
theorem quasiPeriodicEuler_neg (n : ℕ) (t : ℝ) :
    Real.quasiPeriodicEuler n (-t) = (-1 : ℝ) ^ (n + 1) * Real.quasiPeriodicEuler n t := by
  rw [quasiPeriodicEuler_eq_periodicBernoulli_sub, quasiPeriodicEuler_eq_periodicBernoulli_sub,
    neg_div, Real.periodicBernoulli_neg, Real.periodicBernoulli_neg]; ring

/-- At every integer $k \in \mathbb{Z}$, $\overline{E}_n(-k) = \overline{E}_n(k)$. -/
theorem quasiPeriodicEuler_neg_intCast (n : ℕ) (k : ℤ) :
    Real.quasiPeriodicEuler n (-(k : ℝ)) = Real.quasiPeriodicEuler n (k : ℝ) := by
  have hshift : (-(k : ℝ)) = (k : ℝ) + ((-2 * k : ℤ) : ℝ) := by push_cast; ring
  rw [hshift, quasiPeriodicEuler_add_intCast, zpow_mul]; norm_num

/-- For every even index $n$ and integer $k \in \mathbb{Z}$, $\overline{E}_n(k) = 0$. -/
theorem quasiPeriodicEuler_intCast_eq_zero_of_even {n : ℕ} (hn : Even n) (k : ℤ) :
    Real.quasiPeriodicEuler n (k : ℝ) = 0 := by
  have h1 := quasiPeriodicEuler_neg_intCast n k
  have h2 := quasiPeriodicEuler_neg n (k : ℝ)
  rw [pow_succ, hn.neg_one_pow, one_mul, neg_one_mul] at h2; linarith

/-- Piecewise reflection formula for `Real.quasiPeriodicEuler`: $\overline{E}_n(-t)$ equals
$\overline{E}_n(t)$ when $t \in \mathbb{Z}$, and $(-1)^{n+1} \overline{E}_n(t)$ otherwise. -/
theorem quasiPeriodicEuler_neg_eq_ite (n : ℕ) (t : ℝ) [Decidable (∃ k : ℤ, t = (k : ℝ))] :
    Real.quasiPeriodicEuler n (-t) =
      if ∃ k : ℤ, t = (k : ℝ) then Real.quasiPeriodicEuler n t
      else (-1 : ℝ) ^ (n + 1) * Real.quasiPeriodicEuler n t := by
  split_ifs with h
  · rcases h with ⟨k, rfl⟩; exact quasiPeriodicEuler_neg_intCast n k
  · exact quasiPeriodicEuler_neg n t

/-- Fractional-part piecewise reflection formula for `Real.quasiPeriodicEuler`. -/
theorem quasiPeriodicEuler_neg_eq_ite_fract (n : ℕ) (t : ℝ) :
    Real.quasiPeriodicEuler n (-t) =
      if Int.fract t = 0 then Real.quasiPeriodicEuler n t
      else (-1 : ℝ) ^ (n + 1) * Real.quasiPeriodicEuler n t := by
  classical
  rw [quasiPeriodicEuler_neg_eq_ite n t]
  have hiff : (∃ k : ℤ, t = (k : ℝ)) ↔ Int.fract t = 0 :=
    ⟨fun ⟨k, hk⟩ ↦ hk ▸ Int.fract_intCast k, fun h0 ↦ ⟨⌊t⌋, by linarith [Int.floor_add_fract t]⟩⟩
  by_cases h0 : Int.fract t = 0
  · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0]
  · rw [ite_eq_right (mt hiff.mp h0), ite_eq_right h0]

/-- Alternating multiplication formula for `Real.quasiPeriodicEuler` at odd modulus $q$:
$\sum_{r=0}^{q-1} (-1)^r \overline{E}_n(t + r / q) = q^{-n} \overline{E}_n(q t)$. -/
theorem quasiPeriodicEuler_raabe_odd {q : ℕ} (hq : Odd q) (n : ℕ) (t : ℝ) :
    ∑ r ∈ Finset.range q, (-1 : ℝ) ^ r * Real.quasiPeriodicEuler n (t + (r : ℝ) / (q : ℝ)) =
      (q : ℝ) ^ (-(n : ℤ)) * Real.quasiPeriodicEuler n ((q : ℝ) * t) := by
  have hq_pos : 0 < q := hq.pos
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let g : ℕ → ℝ := fun s ↦ Real.periodicBernoulli (n + 1) (t / 2 + (s : ℝ) / (2 * (q : ℝ)))
  have hterm : ∀ r : ℕ, (-1 : ℝ) ^ r * Real.quasiPeriodicEuler n (t + (r : ℝ) / (q : ℝ)) =
        -(2 ^ (n + 1) / ((n : ℝ) + 1)) *
          ((-1 : ℝ) ^ r * g r + (-1 : ℝ) ^ (q + r) * g (q + r)) := fun r ↦ by
    rw [quasiPeriodicEuler_eq_neg_mul_periodicBernoulli_sub, pow_add (-1 : ℝ) q r, hq.neg_one_pow]
    have ha1 : (t + (r : ℝ) / (q : ℝ)) / 2 = t / 2 + (r : ℝ) / (2 * (q : ℝ)) := by field_simp [hq0]
    have ha2 : (t + (r : ℝ) / (q : ℝ) + 1) / 2 =
        t / 2 + ((q + r : ℕ) : ℝ) / (2 * (q : ℝ)) := by push_cast; field_simp [hq0]; ring
    dsimp only [g]; rw [ha1, ha2]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h2q : ∑ r ∈ Finset.range q, (-1 : ℝ) ^ r * g r +
      ∑ r ∈ Finset.range q, (-1 : ℝ) ^ (q + r) * g (q + r) =
      ∑ s ∈ Finset.range (2 * q), (-1 : ℝ) ^ s * g s := by
    rw [← Finset.sum_range_add (fun s ↦ (-1 : ℝ) ^ s * g s) q q, two_mul]
  rw [h2q, sum_range_two_mul]
  have hpair : ∀ j : ℕ, (-1 : ℝ) ^ (2 * j) * g (2 * j) + (-1 : ℝ) ^ (2 * j + 1) * g (2 * j + 1) =
        Real.periodicBernoulli (n + 1) (t / 2 + (j : ℝ) / (q : ℝ)) -
          Real.periodicBernoulli (n + 1) ((t / 2 + 1 / (2 * (q : ℝ))) + (j : ℝ) / (q : ℝ)) :=
    fun j ↦ by
      have hev : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, hev]; norm_num
      dsimp only [g]
      have hj1 : t / 2 + ((2 * j : ℕ) : ℝ) / (2 * (q : ℝ)) = t / 2 + (j : ℝ) / (q : ℝ) := by
        push_cast; field_simp [hq0]
      have hj2 : t / 2 + ((2 * j + 1 : ℕ) : ℝ) / (2 * (q : ℝ)) =
          (t / 2 + 1 / (2 * (q : ℝ))) + (j : ℝ) / (q : ℝ) := by push_cast; field_simp [hq0]; ring
      rw [hev, hodd, hj1, hj2]; ring
  simp_rw [hpair]
  rw [Finset.sum_sub_distrib, Real.periodicBernoulli_raabe (n + 1) q hq_pos (t / 2),
    Real.periodicBernoulli_raabe (n + 1) q hq_pos (t / 2 + 1 / (2 * (q : ℝ))),
    show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega,
    show (q : ℝ) * (t / 2) = ((q : ℝ) * t) / 2 by ring,
    show (q : ℝ) * (t / 2 + 1 / (2 * (q : ℝ))) = ((q : ℝ) * t + 1) / 2 by field_simp [hq0],
    quasiPeriodicEuler_eq_neg_mul_periodicBernoulli_sub n ((q : ℝ) * t)]; ring

/-- Continuity of `Real.quasiPeriodicEuler n` on $\mathbb{R}$ for every $n \ge 1$. -/
theorem continuous_quasiPeriodicEuler_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Continuous (Real.quasiPeriodicEuler n) := by
  have hcontB : Continuous (Real.periodicBernoulli (n + 1)) := by
    have hEq : Real.periodicBernoulli (n + 1) =
        fun x : ℝ ↦ (Bernoulli.lerchFourier ((n + 1 : ℕ) : ℂ) x (0 : ℤ)).re := funext fun x ↦ by
      rw [Bernoulli.lerchFourier_natCast_eq_periodicBernoulli (by omega) x 0, Complex.ofReal_re]
    rw [hEq]; exact Complex.continuous_re.comp (Bernoulli.continuous_lerchFourier_right
      (by simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < n + 1)) _)
  have hfn : Real.quasiPeriodicEuler n = fun t : ℝ ↦ 2 / ((n : ℝ) + 1) *
      (Real.periodicBernoulli (n + 1) t - 2 ^ (n + 1) * Real.periodicBernoulli (n + 1) (t / 2)) :=
    funext (quasiPeriodicEuler_eq_periodicBernoulli_sub n)
  rw [hfn]
  exact continuous_const.mul (hcontB.sub (continuous_const.mul (hcontB.comp (by fun_prop))))

/-- Continuity of `Real.quasiPeriodicEuler n` at every non-integer point $x_0$ ($\{x_0\} \ne 0$). -/
theorem continuousAt_quasiPeriodicEuler_of_fract_ne_zero (n : ℕ) {x₀ : ℝ}
    (hx₀ : Int.fract x₀ ≠ 0) : ContinuousAt (Real.quasiPeriodicEuler n) x₀ := by
  have hx₀_pos : 0 < Int.fract x₀ := lt_of_le_of_ne (Int.fract_nonneg x₀) hx₀.symm
  have hx₀_lt : Int.fract x₀ < 1 := Int.fract_lt_one x₀
  set m : ℤ := ⌊x₀⌋
  have hx₀_mem : x₀ ∈ Ioo (m : ℝ) ((m : ℝ) + 1) := by
    have hdecomp := Int.floor_add_fract x₀; exact ⟨by linarith, by linarith⟩
  refine (Continuous.continuousAt (f := fun x : ℝ ↦ (-1 : ℝ) ^ m * eulerFun n (x - (m : ℝ)))
    (by fun_prop)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx₀_mem.1 hx₀_mem.2] with x ⟨hx1, hx2⟩
  have hfl : ⌊x⌋ = m := Int.floor_eq_iff.mpr ⟨hx1.le, hx2⟩
  have hfr : Int.fract x = x - (m : ℝ) := by rw [Int.fract, hfl]
  rw [quasiPeriodicEuler_of_fract_ne_zero n (by rw [hfr]; linarith), hfl, hfr]

/-- At $n = 0$, `Real.quasiPeriodicEuler 0` is continuous at every $x_0$ with $\{x_0\} \ne 0$. -/
theorem continuousAt_quasiPeriodicEuler_zero_of_fract_ne_zero {x₀ : ℝ} (hx₀ : Int.fract x₀ ≠ 0) :
    ContinuousAt (Real.quasiPeriodicEuler 0) x₀ :=
  continuousAt_quasiPeriodicEuler_of_fract_ne_zero 0 hx₀

/-- Right-hand limit $\lim_{x \to k^+} \overline{E}_0(x) = (-1)^k$ at $k \in \mathbb{Z}$. -/
theorem tendsto_quasiPeriodicEuler_zero_nhdsGT_intCast (k : ℤ) :
    Tendsto (Real.quasiPeriodicEuler 0) (𝓝[>] (k : ℝ)) (𝓝 ((-1 : ℝ) ^ k)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (k : ℝ) < (k : ℝ) + 1)] with x ⟨hx1, hx2⟩
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx1.le, hx2⟩
  rw [quasiPeriodicEuler_zero_of_fract_ne_zero (by rw [Int.fract, hfl]; linarith), hfl]

/-- Left-hand limit $\lim_{x \to k^-} \overline{E}_0(x) = -(-1)^k$ at $k \in \mathbb{Z}$. -/
theorem tendsto_quasiPeriodicEuler_zero_nhdsLT_intCast (k : ℤ) :
    Tendsto (Real.quasiPeriodicEuler 0) (𝓝[<] (k : ℝ)) (𝓝 (-((-1 : ℝ) ^ k))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : (k : ℝ) - 1 < (k : ℝ))] with x ⟨hx1, hx2⟩
  have hfl : ⌊x⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hne : Int.fract x ≠ 0 := by rw [Int.fract, hfl]; push_cast; linarith
  rw [quasiPeriodicEuler_zero_of_fract_ne_zero hne, hfl, zpow_sub₀ (by norm_num), zpow_one]; ring

end Real

namespace Rat

/-- Exact bridge expressing `Rat.quasiPeriodicEuler` in terms of `Rat.periodicBernoulli` at $t$
and $t / 2$. -/
theorem quasiPeriodicEuler_eq_periodicBernoulli_sub (n : ℕ) (t : ℚ) :
    Rat.quasiPeriodicEuler n t =
      2 / ((n : ℚ) + 1) * (Rat.periodicBernoulli (n + 1) t -
        2 ^ (n + 1) * Rat.periodicBernoulli (n + 1) (t / 2)) := by
  apply Rat.cast_injective (α := ℝ); push_cast
  exact Real.quasiPeriodicEuler_eq_periodicBernoulli_sub n (t : ℝ)

/-- Exact difference bridge expressing `Rat.quasiPeriodicEuler` in terms of
`Rat.periodicBernoulli (n + 1)` at $t / 2$ and $(t + 1) / 2$. -/
theorem quasiPeriodicEuler_eq_neg_mul_periodicBernoulli_sub (n : ℕ) (t : ℚ) :
    Rat.quasiPeriodicEuler n t =
      -(2 ^ (n + 1) / ((n : ℚ) + 1)) *
        (Rat.periodicBernoulli (n + 1) (t / 2) - Rat.periodicBernoulli (n + 1) ((t + 1) / 2)) := by
  apply Rat.cast_injective (α := ℝ); push_cast
  exact Real.quasiPeriodicEuler_eq_neg_mul_periodicBernoulli_sub n (t : ℝ)

/-- Integer-shift quasi-periodicity $\overline{E}_n(t + k) = (-1)^k \overline{E}_n(t)$ on
$\mathbb{Q}$. -/
theorem quasiPeriodicEuler_add_intCast (n : ℕ) (t : ℚ) (k : ℤ) :
    Rat.quasiPeriodicEuler n (t + (k : ℚ)) = (-1 : ℚ) ^ k * Rat.quasiPeriodicEuler n t := by
  apply Rat.cast_injective (α := ℝ); push_cast
  exact Real.quasiPeriodicEuler_add_intCast n (t : ℝ) k

/-- Unit anti-periodicity $\overline{E}_n(t + 1) = -\overline{E}_n(t)$ on $\mathbb{Q}$. -/
@[simp, grind =] theorem quasiPeriodicEuler_add_one (n : ℕ) (t : ℚ) :
    Rat.quasiPeriodicEuler n (t + 1) = -Rat.quasiPeriodicEuler n t := by
  simpa using quasiPeriodicEuler_add_intCast n t 1

/-- Parity reflection $\overline{E}_n(-t) = (-1)^{n+1} \overline{E}_n(t)$ on $\mathbb{Q}$. -/
theorem quasiPeriodicEuler_neg (n : ℕ) (t : ℚ) :
    Rat.quasiPeriodicEuler n (-t) = (-1 : ℚ) ^ (n + 1) * Rat.quasiPeriodicEuler n t := by
  apply Rat.cast_injective (α := ℝ); push_cast; exact Real.quasiPeriodicEuler_neg n (t : ℝ)

/-- Alternating multiplication formula for `Rat.quasiPeriodicEuler` at odd modulus $q$. -/
theorem quasiPeriodicEuler_raabe_odd {q : ℕ} (hq : Odd q) (n : ℕ) (t : ℚ) :
    ∑ r ∈ Finset.range q, (-1 : ℚ) ^ r * Rat.quasiPeriodicEuler n (t + (r : ℚ) / (q : ℚ)) =
      (q : ℚ) ^ (-(n : ℤ)) * Rat.quasiPeriodicEuler n ((q : ℚ) * t) := by
  apply Rat.cast_injective (α := ℝ); push_cast
  exact Real.quasiPeriodicEuler_raabe_odd hq n (t : ℝ)

end Rat

namespace Bernoulli

/-- Uniform upper bound
$\lvert \overline{E}_n(t) \rvert \le \sup_{u \in [0, 1]} \lvert E_n(u) \rvert$ on $\mathbb{R}$ for
every $n \in \mathbb{N}$. -/
theorem abs_quasiPeriodicEuler_le_sSup (n : ℕ) (t : ℝ) :
    |Real.quasiPeriodicEuler n t| ≤ sSup ((fun u : ℝ ↦ |eulerFun n u|) '' Icc 0 1) := by
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  by_cases h0 : Int.fract t = 0 ∧ n = 0
  · rcases h0 with ⟨hfr0, rfl⟩
    have hbdd0 : BddAbove ((fun u : ℝ ↦ |eulerFun 0 u|) '' Icc 0 1) :=
      (isCompact_Icc.image (continuous_abs.comp (continuous_eulerFun 0))).bddAbove
    rw [Real.quasiPeriodicEuler_zero_of_fract_eq_zero hfr0, abs_zero]
    exact le_trans (abs_nonneg (eulerFun 0 0)) (le_csSup hbdd0 (Set.mem_image_of_mem _ hmem0))
  · have hbdd : BddAbove ((fun u : ℝ ↦ |eulerFun n u|) '' Icc 0 1) :=
      (isCompact_Icc.image (continuous_abs.comp (continuous_eulerFun n))).bddAbove
    rw [Real.quasiPeriodicEuler_eq_mul_eulerFun_fract h0, abs_mul, abs_zpow, abs_neg, abs_one,
      one_zpow, one_mul]
    exact le_csSup hbdd (Set.mem_image_of_mem _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)

/-- Unit $1$-periodicity of the affine-modulated quasi-periodic Euler kernel
$x \mapsto e^{\pi i (a x + y)} \overline{E}_n(a x + y)$ for every $n \in \mathbb{N}$,
$a \in \mathbb{Z}$, and $y \in \mathbb{R}$. -/
theorem periodic_exp_pi_mul_quasiPeriodicEuler (n : ℕ) (a : ℤ) (y : ℝ) :
    Function.Periodic (fun x : ℝ ↦ Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
      (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ)) 1 := by
  intro x; dsimp only
  have hargR : (a : ℝ) * (x + 1) + y = ((a : ℝ) * x + y) + (a : ℝ) := by ring
  have hargC : (π : ℂ) * I * ((a : ℂ) * ((x + 1 : ℝ) : ℂ) + (y : ℂ)) =
      (π : ℂ) * I * (a : ℂ) + (π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ)) := by push_cast; ring
  rw [hargR, Real.quasiPeriodicEuler_add_intCast, hargC, Complex.exp_add, exp_pi_I_mul_intCast]
  push_cast
  have hsq : (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  linear_combination Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
    (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ) * hsq

/-- Uniform norm bound on $\mathbb{R}$ for the affine-modulated quasi-periodic Euler kernel
$x \mapsto e^{\pi i (a x + y)} \overline{E}_n(a x + y)$. -/
theorem norm_exp_pi_mul_quasiPeriodicEuler_le (n : ℕ) (a : ℤ) (y x : ℝ) :
    ‖Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
        (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ)‖ ≤
      sSup ((fun u : ℝ ↦ |eulerFun n u|) '' Icc 0 1) := by
  rw [norm_mul, show (π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ)) =
      (π : ℂ) * I * (((a : ℝ) * x + y : ℝ) : ℂ) by push_cast; ring,
    norm_exp_pi_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_quasiPeriodicEuler_le_sSup n ((a : ℝ) * x + y)

/-- Continuity of $x \mapsto e^{\pi i (a x + y)} \overline{E}_n(a x + y)$ away from the affine
integer lattice $\{x \in \mathbb{R} \mid \exists m \in \mathbb{Z},\, a x + y = m\}$. -/
theorem continuousAt_exp_pi_mul_quasiPeriodicEuler (n : ℕ) (a : ℤ) (y : ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∉ {x : ℝ | ∃ m : ℤ, (a : ℝ) * x + y = (m : ℝ)}) :
    ContinuousAt (fun x : ℝ ↦ Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
      (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ)) x₀ := by
  have hfr : Int.fract ((a : ℝ) * x₀ + y) ≠ 0 := fun h0 ↦
    hx₀ ⟨⌊(a : ℝ) * x₀ + y⌋, by linarith [Int.floor_add_fract ((a : ℝ) * x₀ + y)]⟩
  have h1 : ContinuousAt
      (fun x : ℝ ↦ Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ)))) x₀ :=
    Continuous.continuousAt (by fun_prop)
  have h2 : ContinuousAt
      ((fun u : ℝ ↦ (Real.quasiPeriodicEuler n u : ℂ)) ∘ fun x : ℝ ↦ (a : ℝ) * x + y) x₀ :=
    ContinuousAt.comp (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_quasiPeriodicEuler_of_fract_ne_zero n hfr))
      (Continuous.continuousAt (by fun_prop))
  exact h1.mul h2

/-- For $a \ne 0$, $\{x \in \mathbb{R} \mid \exists m \in \mathbb{Z},\, a x + y = m\}$ is
countable. -/
theorem countable_affine_intCast_locus {a : ℤ} (ha : a ≠ 0) (y : ℝ) :
    ({x : ℝ | ∃ m : ℤ, (a : ℝ) * x + y = (m : ℝ)}).Countable := by
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  refine (Set.countable_range (fun m : ℤ ↦ ((m : ℝ) - y) / (a : ℝ))).mono fun x ⟨m, hm⟩ ↦ ?_
  exact ⟨m, by field_simp [haR]; linarith⟩

/-- For $a \ne 0$, $\{x \in \mathbb{R} \mid \exists m \in \mathbb{Z},\, a x + y = m\}$ has
Lebesgue measure zero. -/
theorem measure_affine_intCast_locus_eq_zero {a : ℤ} (ha : a ≠ 0) (y : ℝ) :
    volume {x : ℝ | ∃ m : ℤ, (a : ℝ) * x + y = (m : ℝ)} = 0 :=
  (countable_affine_intCast_locus ha y).measure_zero volume

/-- For $a \ne 0$, $x \mapsto e^{\pi i (a x + y)} \overline{E}_n(a x + y)$ is continuous almost
everywhere with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem ae_continuousAt_exp_pi_mul_quasiPeriodicEuler (n : ℕ) {a : ℤ} (ha : a ≠ 0) (y : ℝ) :
    ∀ᵐ x ∂volume, ContinuousAt (fun t : ℝ ↦
      Complex.exp ((π : ℂ) * I * ((a : ℂ) * (t : ℂ) + (y : ℂ))) *
        (Real.quasiPeriodicEuler n ((a : ℝ) * t + y) : ℂ)) x := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_affine_intCast_locus_eq_zero ha y)
  by_contra hnot; exact hx (continuousAt_exp_pi_mul_quasiPeriodicEuler n a y hnot)

/-- Strong Lebesgue measurability of $x \mapsto e^{\pi i (a x + y)} \overline{E}_n(a x + y)$ for
all $n \in \mathbb{N}$, $a \in \mathbb{Z}$, and $y \in \mathbb{R}$. -/
theorem aestronglyMeasurable_exp_pi_mul_quasiPeriodicEuler (n : ℕ) (a : ℤ) (y : ℝ) :
    AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
      (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ)) volume :=
  ((Continuous.measurable (by fun_prop)).mul (Complex.continuous_ofReal.measurable.comp
    ((Real.measurable_quasiPeriodicEuler n).comp
      (Continuous.measurable (by fun_prop))))).aestronglyMeasurable

/-- Square-integrability of $x \mapsto e^{\pi i (a x + y)} \overline{E}_n(a x + y)$ on every
interval $(c, d] \subset \mathbb{R}$. -/
theorem memLp_exp_pi_mul_quasiPeriodicEuler_Ioc (n : ℕ) (a : ℤ) (y c d : ℝ) :
    MemLp (fun x : ℝ ↦ Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
      (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ)) 2 (volume.restrict (Ioc c d)) :=
  MemLp.of_bound (aestronglyMeasurable_exp_pi_mul_quasiPeriodicEuler n a y).restrict
    (sSup ((fun u : ℝ ↦ |eulerFun n u|) '' Icc 0 1))
    (Filter.Eventually.of_forall (norm_exp_pi_mul_quasiPeriodicEuler_le n a y))

/-- Interval integrability on $[c, d]$ of the Fourier integrand of the modulated kernel
$e^{\pi i (a x + y)} \overline{E}_n(a x + y) e^{-2\pi i k x}$. -/
theorem intervalIntegrable_exp_pi_mul_quasiPeriodicEuler_mul_exp (n : ℕ) (a : ℤ) (y : ℝ) (k : ℤ)
    (c d : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
      (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ) *
      Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))) volume c d := by
  have hmeas := (aestronglyMeasurable_exp_pi_mul_quasiPeriodicEuler n a y).mul
    (Continuous.aestronglyMeasurable (f := fun x : ℝ ↦
      Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))) (by fun_prop))
  have hbnd : ∀ x : ℝ, ‖Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
      (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ) *
      Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))‖ ≤
        sSup ((fun u : ℝ ↦ |eulerFun n u|) '' Icc 0 1) := fun x ↦ by
    rw [norm_mul, show -2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ) =
        2 * (π : ℂ) * I * ((-((k : ℝ) * x) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul_ofReal, mul_one]
    exact norm_exp_pi_mul_quasiPeriodicEuler_le n a y x
  exact ⟨MemLp.integrable le_rfl (MemLp.of_bound hmeas.restrict _ (Eventually.of_forall hbnd)),
    MemLp.integrable le_rfl (MemLp.of_bound hmeas.restrict _ (Eventually.of_forall hbnd))⟩

private lemma integral_eulerFun_mul_exp_half (n : ℕ) (k : ℤ) :
    (∫ x in (0 : ℝ)..1, (eulerFun n x : ℂ) *
        Complex.exp (-(2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2)) * (x : ℂ))) =
      2 * (n.factorial : ℂ) / (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2)) ^ (n + 1) := by
  set c : ℂ := 2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2)
  have hc : c ≠ 0 := two_pi_I_mul_sub_half_ne_zero k
  have hnegc : -c ≠ 0 := neg_ne_zero.mpr hc
  have hexp1 : Complex.exp (-c) = -1 := exp_neg_two_pi_I_mul_sub_half k
  induction n with
  | zero =>
    simp only [eulerFun_zero, Complex.ofReal_one, one_mul, Nat.factorial_zero, Nat.cast_one,
      mul_one, zero_add, pow_one]
    rw [integral_exp_mul_complex hnegc]
    simp only [Complex.ofReal_one, mul_one, hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hc]; ring
  | succ n ih =>
    let u : ℝ → ℂ := fun x ↦ (eulerFun (n + 1) x : ℂ)
    let u' : ℝ → ℂ := fun x ↦ (((n : ℝ) + 1) * eulerFun n x : ℂ)
    let v : ℝ → ℂ := fun x ↦ Complex.exp (-c * (x : ℂ)) / (-c)
    let v' : ℝ → ℂ := fun x ↦ Complex.exp (-c * (x : ℂ))
    have hu : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x _ ↦
      (Complex.ofRealCLM.hasDerivAt.scomp x (hasDerivAt_eulerFun_succ n x)).congr_deriv
        (by simp [u', Complex.real_smul])
    have hv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := fun x _ ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ -c * (t : ℂ)) (-c) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
      exact ((Complex.hasDerivAt_exp _).comp x hd |>.div_const (-c)).congr_deriv
        (mul_div_cancel_right₀ _ hnegc)
    have hu'_int : IntervalIntegrable u' volume 0 1 :=
      Continuous.intervalIntegrable (by dsimp only [u']; fun_prop) 0 1
    have hv'_int : IntervalIntegrable v' volume 0 1 :=
      Continuous.intervalIntegrable (by dsimp only [v']; fun_prop) 0 1
    rw [show (∫ x in (0 : ℝ)..1, (eulerFun (n + 1) x : ℂ) * Complex.exp (-c * (x : ℂ))) =
        ∫ x in (0 : ℝ)..1, u x * v' x from rfl,
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int]
    have hbnd : u 1 * v 1 - u 0 * v 0 = 0 := by
      dsimp only [u, v]
      simp only [Complex.ofReal_one, mul_one, hexp1, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero]
      have hsumC : (eulerFun (n + 1) 1 : ℂ) + (eulerFun (n + 1) 0 : ℂ) = 0 :=
        mod_cast (by simpa using eulerFun_add_one_add (n + 1) 0)
      field_simp [hc]; linear_combination hsumC
    have hpull : (fun x : ℝ ↦ u' x * v x) = fun x : ℝ ↦
        (-(((n : ℂ) + 1) / c)) * ((eulerFun n x : ℂ) * Complex.exp (-c * (x : ℂ))) := by
      ext x; dsimp only [u', v]; push_cast; field_simp [hc]
    rw [hbnd, zero_sub, hpull, intervalIntegral.integral_const_mul, ih, Nat.factorial_succ]
    push_cast; field_simp [hc]; ring

/-- Unit-interval Fourier integral of the modulated quasi-periodic Euler function
$e^{\pi i x} \overline{E}_n(x)$ at integer frequency $k \in \mathbb{Z}$. -/
theorem integral_exp_pi_mul_quasiPeriodicEuler_mul_exp (n : ℕ) (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp ((π : ℂ) * I * (x : ℂ)) * (Real.quasiPeriodicEuler n x : ℂ) *
        Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))) =
      2 * (n.factorial : ℂ) / (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2)) ^ (n + 1) := by
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      Complex.exp ((π : ℂ) * I * (x : ℂ)) * (Real.quasiPeriodicEuler n x : ℂ) *
          Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ)) =
        (eulerFun n x : ℂ) *
          Complex.exp (-(2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2)) * (x : ℂ)) := by
    have hdiff : volume (uIoc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1) = 0 := by
      rw [uIoc_of_le zero_le_one]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 : ℝ))
      simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, mem_singleton_iff] at hx ⊢
      rcases hx with ⟨⟨hx0, hx1⟩, hnot⟩
      by_contra hne; exact hnot ⟨hx0, lt_of_le_of_ne hx1 hne⟩
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hdiff
    push Not at hx; rcases hx with ⟨hx_mem, hx_neq⟩
    refine ⟨hx_mem, fun hx_ioo ↦ hx_neq ?_⟩
    rw [Real.quasiPeriodicEuler_eq_of_mem_Ioo n hx_ioo,
      mul_comm (Complex.exp _) (eulerFun n x : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [intervalIntegral.integral_congr_ae hae]; exact integral_eulerFun_mul_exp_half n k

private lemma sum_intervalIntegral_unit_steps {f : ℝ → ℂ} (m : ℕ) (y : ℝ)
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) :
    (∫ t in y..(y + (m : ℝ)), f t) =
      ∑ r ∈ Finset.range m, ∫ t in (y + (r : ℝ))..(y + ((r + 1 : ℕ) : ℝ)), f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih,
      intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)]

private lemma integral_exp_pi_mul_pos_quasiPeriodicEuler_mul_exp (n : ℕ) {m : ℕ} (hm : 0 < m)
    (y : ℝ) (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp ((π : ℂ) * I * ((m : ℂ) * (x : ℂ) + (y : ℂ))) *
        (Real.quasiPeriodicEuler n ((m : ℝ) * x + y) : ℂ) *
        Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))) =
      if (m : ℤ) ∣ k then
        2 * (n.factorial : ℂ) *
            Complex.exp (2 * (π : ℂ) * I * ((k / (m : ℤ) : ℤ) : ℂ) * (y : ℂ)) /
          (2 * (π : ℂ) * I * (((k / (m : ℤ) : ℤ) : ℂ) - 1 / 2)) ^ (n + 1)
      else 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let H : ℝ → ℂ := fun t ↦ Complex.exp ((π : ℂ) * I * (t : ℂ)) * (Real.quasiPeriodicEuler n t : ℂ)
  have hH_per : Function.Periodic H 1 := by
    simpa [H] using periodic_exp_pi_mul_quasiPeriodicEuler n 1 0
  have hH_meas : AEStronglyMeasurable H volume := by
    simpa [H] using aestronglyMeasurable_exp_pi_mul_quasiPeriodicEuler n 1 0
  let F : ℝ → ℂ := fun t ↦
    H t * Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (((t - y) / (m : ℝ) : ℝ) : ℂ))
  have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦ by
    have hmeas : AEStronglyMeasurable F volume :=
      hH_meas.mul (Continuous.aestronglyMeasurable (by fun_prop))
    have hbnd : ∀ t : ℝ, ‖F t‖ ≤ sSup ((fun u : ℝ ↦ |eulerFun n u|) '' Icc 0 1) := fun t ↦ by
      dsimp only [F, H]
      rw [norm_mul, show -2 * (π : ℂ) * I * (k : ℂ) * (((t - y) / (m : ℝ) : ℝ) : ℂ) =
          2 * (π : ℂ) * I * ((-((k : ℝ) * ((t - y) / (m : ℝ))) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I_mul_ofReal, mul_one]
      simpa using norm_exp_pi_mul_quasiPeriodicEuler_le n 1 0 t
    exact ⟨MemLp.integrable le_rfl (MemLp.of_bound hmeas.restrict _ (Eventually.of_forall hbnd)),
      MemLp.integrable le_rfl (MemLp.of_bound hmeas.restrict _ (Eventually.of_forall hbnd))⟩
  have hchg : (∫ x in (0 : ℝ)..1, Complex.exp ((π : ℂ) * I * ((m : ℂ) * (x : ℂ) + (y : ℂ))) *
        (Real.quasiPeriodicEuler n ((m : ℝ) * x + y) : ℂ) *
        Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))) =
      ((m : ℝ)⁻¹ : ℝ) • ∫ t in y..(y + (m : ℝ)), F t := by
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) F hmR y
    simp only [mul_zero, zero_add, mul_one, add_comm (m : ℝ) y] at hcomp
    rw [← hcomp]; refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp only [F, H]
    have hx_sub : ((m : ℝ) * x + y - y) / (m : ℝ) = x := by field_simp [hmR]; ring
    rw [hx_sub]; push_cast; rfl
  rw [hchg, sum_intervalIntegral_unit_steps m y hF_int]
  set ζ : ℂ := Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) / (m : ℂ))
  have hstep : ∀ r : ℕ, (∫ t in (y + (r : ℝ))..(y + ((r + 1 : ℕ) : ℝ)), F t) =
      ζ ^ r * ∫ s in y..(y + 1), F s := fun r ↦ by
    have hshift := intervalIntegral.integral_comp_add_right (a := y) (b := y + 1) F (r : ℝ)
    rw [show y + ((r + 1 : ℕ) : ℝ) = y + 1 + (r : ℝ) by push_cast; ring, ← hshift]
    have hcongr : (fun s : ℝ ↦ F (s + (r : ℝ))) = fun s : ℝ ↦ ζ ^ r * F s := by
      ext s; dsimp only [F]
      have hHr : H (s + (r : ℝ)) = H s := by simpa using hH_per.nat_mul r s
      rw [hHr, ← Complex.exp_nat_mul]
      have hexp_eq : (r : ℂ) * (-2 * (π : ℂ) * I * (k : ℂ) / (m : ℂ)) +
            (-2 * (π : ℂ) * I * (k : ℂ) * (((s - y) / (m : ℝ) : ℝ) : ℂ)) =
          -2 * (π : ℂ) * I * (k : ℂ) * (((s + (r : ℝ) - y) / (m : ℝ) : ℝ) : ℂ) := by
        push_cast; field_simp [hmC]; ring
      rw [mul_left_comm _ (H s), ← Complex.exp_add, hexp_eq]
    rw [hcongr, intervalIntegral.integral_const_mul]
  simp_rw [hstep, ← Finset.sum_mul]
  by_cases hdvd : (m : ℤ) ∣ k
  · rw [ite_eq_left hdvd]; rcases hdvd with ⟨l, hk_eq⟩
    have hquot : k / (m : ℤ) = l := by
      rw [hk_eq, Int.mul_ediv_cancel_left l (Int.natCast_ne_zero.mpr hm.ne')]
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]; rw [hk_eq, Int.cast_mul, Int.cast_natCast,
        show -2 * (π : ℂ) * I * ((m : ℂ) * (l : ℂ)) / (m : ℂ) =
          ((-l : ℤ) : ℂ) * (2 * (π : ℂ) * I) by push_cast; field_simp [hmC],
        Complex.exp_int_mul_two_pi_mul_I]
    simp only [hζ1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hquot]
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
      inv_mul_cancel₀ hmC, one_mul]
    let G : ℝ → ℂ := fun s ↦ H s * Complex.exp (-2 * (π : ℂ) * I * (l : ℂ) * (s : ℂ))
    have hG_per : Function.Periodic G 1 := fun s ↦ by
      dsimp only [G]; rw [hH_per s, show -2 * (π : ℂ) * I * (l : ℂ) * ((s + 1 : ℝ) : ℂ) =
          ((-l : ℤ) : ℂ) * (2 * (π : ℂ) * I) + (-2 * (π : ℂ) * I * (l : ℂ) * (s : ℂ)) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have hFG : (fun s : ℝ ↦ F s) =
        fun s : ℝ ↦ Complex.exp (2 * (π : ℂ) * I * (l : ℂ) * (y : ℂ)) * G s := by
      ext s; dsimp only [F, G]
      rw [hk_eq, Int.cast_mul, Int.cast_natCast, mul_left_comm _ (H s), ← Complex.exp_add]
      congr 2; push_cast; field_simp [hmC]; ring
    rw [hFG, intervalIntegral.integral_const_mul]
    have hper_int := hG_per.intervalIntegral_add_eq y 0; simp only [zero_add] at hper_int
    rw [hper_int, show (∫ s in (0 : ℝ)..1, G s) = ∫ x in (0 : ℝ)..1,
        Complex.exp ((π : ℂ) * I * (x : ℂ)) * (Real.quasiPeriodicEuler n x : ℂ) *
          Complex.exp (-2 * (π : ℂ) * I * (l : ℂ) * (x : ℂ)) from rfl,
      integral_exp_pi_mul_quasiPeriodicEuler_mul_exp n l, mul_div_assoc, mul_comm (Complex.exp _)]
    ring
  · rw [ite_eq_right hdvd]
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨l, hl⟩
      have hkl : -(k : ℂ) = (m : ℂ) * (l : ℂ) := by
        have hmul := (div_eq_iff hmC).mp hl
        apply mul_left_cancel₀ two_pi_I_ne_zero; linear_combination hmul
      have hZ : -k = (m : ℤ) * l := mod_cast hkl
      exact hdvd ⟨-l, by linear_combination -hZ⟩
    have hζ_pow : ζ ^ m = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul,
        show (m : ℂ) * (-2 * (π : ℂ) * I * (k : ℂ) / (m : ℂ)) =
          ((-k : ℤ) : ℂ) * (2 * (π : ℂ) * I) by push_cast; field_simp [hmC],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, zero_mul, smul_zero]

/-- Unit-interval Fourier integral of the affine-modulated quasi-periodic Euler kernel
$e^{\pi i (a x + y)} \overline{E}_n(a x + y)$ for any nonzero integer $a \in \mathbb{Z}$,
real shift $y \in \mathbb{R}$, $n \in \mathbb{N}$, and frequency $k \in \mathbb{Z}$: vanishes when
$a \nmid k$, and equals
$\frac{2\,n!\,e^{2\pi i (k / a) y}}{(2\pi i ((k / a) - 1/2))^{n+1}}$ when $a \mid k$. -/
theorem integral_exp_pi_mul_affine_quasiPeriodicEuler_mul_exp (n : ℕ) {a : ℤ} (ha : a ≠ 0)
    (y : ℝ) (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
        (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ) *
        Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))) =
      if a ∣ k then
        2 * (n.factorial : ℂ) *
            Complex.exp (2 * (π : ℂ) * I * ((k / a : ℤ) : ℂ) * (y : ℂ)) /
          (2 * (π : ℂ) * I * (((k / a : ℤ) : ℂ) - 1 / 2)) ^ (n + 1)
      else 0 := by
  rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩
  · exact integral_exp_pi_mul_pos_quasiPeriodicEuler_mul_exp n
      (Nat.pos_of_ne_zero fun h0 ↦ ha (by simp [h0])) y k
  · have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ ha (by simp [h0])
    let H : ℝ → ℂ := fun t ↦ Complex.exp ((π : ℂ) * I * (t : ℂ)) * (Real.quasiPeriodicEuler n t : ℂ)
    have hH_per : Function.Periodic H 1 := by
      simpa [H] using periodic_exp_pi_mul_quasiPeriodicEuler n 1 0
    let G : ℝ → ℂ := fun x ↦ Complex.exp ((π : ℂ) * I * ((-((m : ℤ) : ℂ)) * (x : ℂ) + (y : ℂ))) *
      (Real.quasiPeriodicEuler n ((-((m : ℤ) : ℝ)) * x + y) : ℂ) *
      Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))
    have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) G (1 : ℝ)
    simp only [sub_self, sub_zero] at hsub
    have hcongr : (fun x : ℝ ↦ G (1 - x)) = fun x : ℝ ↦
        Complex.exp ((π : ℂ) * I * ((m : ℂ) * (x : ℂ) + (y : ℂ))) *
          (Real.quasiPeriodicEuler n ((m : ℝ) * x + y) : ℂ) *
          Complex.exp (-2 * (π : ℂ) * I * ((-k : ℤ) : ℂ) * (x : ℂ)) := by
      ext x; dsimp only [G]
      have h1 : Complex.exp ((π : ℂ) * I * ((-((m : ℤ) : ℂ)) * ((1 - x : ℝ) : ℂ) + (y : ℂ))) *
            (Real.quasiPeriodicEuler n ((-((m : ℤ) : ℝ)) * (1 - x) + y) : ℂ) =
          H (((m : ℝ) * x + y) + ((-m : ℤ) : ℝ)) := by
        dsimp only [H]; push_cast; congr 3 <;> ring
      have h2 : H (((m : ℝ) * x + y) + ((-m : ℤ) : ℝ)) = H ((m : ℝ) * x + y) := by
        simpa using hH_per.int_mul (-m : ℤ) ((m : ℝ) * x + y)
      have h3 : Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * ((1 - x : ℝ) : ℂ)) =
          Complex.exp (-2 * (π : ℂ) * I * ((-k : ℤ) : ℂ) * (x : ℂ)) := by
        rw [show -2 * (π : ℂ) * I * (k : ℂ) * ((1 - x : ℝ) : ℂ) =
            ((-k : ℤ) : ℂ) * (2 * (π : ℂ) * I) +
              (-2 * (π : ℂ) * I * ((-k : ℤ) : ℂ) * (x : ℂ)) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      rw [h1, h2, h3]; dsimp only [H]; push_cast; rfl
    have hG_lhs : (∫ x in (0 : ℝ)..1,
        Complex.exp ((π : ℂ) * I * (((-(m : ℤ) : ℤ) : ℂ) * (x : ℂ) + (y : ℂ))) *
          (Real.quasiPeriodicEuler n (((-(m : ℤ) : ℤ) : ℝ) * x + y) : ℂ) *
          Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))) = ∫ x in (0 : ℝ)..1, G x := by
      simp only [G, Int.cast_neg]
    rw [hG_lhs, ← hsub, intervalIntegral.integral_congr fun x _ ↦ congrFun hcongr x,
      integral_exp_pi_mul_pos_quasiPeriodicEuler_mul_exp n hm y (-k)]
    have hdvd_iff : ((m : ℤ) ∣ -k) ↔ (-(m : ℤ) ∣ k) := by rw [dvd_neg, neg_dvd]
    by_cases hmk : -(m : ℤ) ∣ k
    · rw [ite_eq_left (hdvd_iff.mpr hmk), ite_eq_left hmk]
      rcases hmk with ⟨l, rfl⟩
      have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
      have hq1 : -(-(m : ℤ) * l) / (m : ℤ) = l := by
        rw [show -(-(m : ℤ) * l) = (m : ℤ) * l by ring, Int.mul_ediv_cancel_left l hmZ]
      rw [hq1, Int.mul_ediv_cancel_left l ha]
    · rw [ite_eq_right (mt hdvd_iff.mp hmk), ite_eq_right hmk]

/-- When $a \nmid k$ ($a \ne 0$), the $k$-th unit-interval Fourier coefficient of
$e^{\pi i (a x + y)} \overline{E}_n(a x + y)$ vanishes. -/
theorem integral_exp_pi_mul_affine_quasiPeriodicEuler_mul_exp_of_not_dvd (n : ℕ) {a : ℤ}
    (ha : a ≠ 0) (y : ℝ) {k : ℤ} (hk : ¬ (a ∣ k)) :
    (∫ x in (0 : ℝ)..1, Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
        (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ) *
        Complex.exp (-2 * (π : ℂ) * I * (k : ℂ) * (x : ℂ))) = 0 := by
  rw [integral_exp_pi_mul_affine_quasiPeriodicEuler_mul_exp n ha y k, ite_eq_right hk]

/-- At frequency $k = a \ell$ ($a \ne 0$, $\ell \in \mathbb{Z}$), the unit-interval Fourier
integral of $e^{\pi i (a x + y)} \overline{E}_n(a x + y)$ equals
$\frac{2\,n!\,e^{2\pi i \ell y}}{(2\pi i (\ell - 1/2))^{n+1}}$. -/
theorem integral_exp_pi_mul_affine_quasiPeriodicEuler_mul_exp_mul (n : ℕ) {a : ℤ} (ha : a ≠ 0)
    (y : ℝ) (l : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp ((π : ℂ) * I * ((a : ℂ) * (x : ℂ) + (y : ℂ))) *
        (Real.quasiPeriodicEuler n ((a : ℝ) * x + y) : ℂ) *
        Complex.exp (-2 * (π : ℂ) * I * ((a * l : ℤ) : ℂ) * (x : ℂ))) =
      2 * (n.factorial : ℂ) * Complex.exp (2 * (π : ℂ) * I * (l : ℂ) * (y : ℂ)) /
        (2 * (π : ℂ) * I * ((l : ℂ) - 1 / 2)) ^ (n + 1) := by
  rw [integral_exp_pi_mul_affine_quasiPeriodicEuler_mul_exp n ha y (a * l),
    ite_eq_left (dvd_mul_right a l), Int.mul_ediv_cancel_left l ha]

/-- Pointwise unconditional bilateral half-integer Fourier expansion of
`Real.quasiPeriodicEuler n x` for every $n \ge 1$ and $x \in \mathbb{R}$. -/
theorem hasSum_quasiPeriodicEuler_fourier {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasSum (fun k : ℤ ↦ 2 * (n.factorial : ℂ) *
        Complex.exp (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2) * (x : ℂ)) /
      (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2)) ^ (n + 1)) (Real.quasiPeriodicEuler n x : ℂ) := by
  have hk2 : 2 ≤ n + 1 := by omega
  have h1 := hasSum_exp_div_intCast_pow hk2 (x / 2)
  have h2 := hasSum_exp_div_intCast_pow hk2 ((x + 1) / 2)
  rw [← Real.periodicBernoulli_eq_bernoulliFun_fract (fun h ↦ by omega)] at h1 h2
  set c : ℂ := ((2 : ℂ) ^ (n + 1) * (n.factorial : ℂ)) / (2 * (π : ℂ) * I) ^ (n + 1)
  have hmul := (h1.sub h2).mul_left c
  have hval : c * (-(2 * (π : ℂ) * I) ^ (n + 1) / ((n + 1).factorial : ℂ) *
        (Real.periodicBernoulli (n + 1) (x / 2) : ℂ) -
      -(2 * (π : ℂ) * I) ^ (n + 1) / ((n + 1).factorial : ℂ) *
        (Real.periodicBernoulli (n + 1) ((x + 1) / 2) : ℂ)) =
      (Real.quasiPeriodicEuler n x : ℂ) := by
    rw [Real.quasiPeriodicEuler_eq_neg_mul_periodicBernoulli_sub, Nat.factorial_succ]
    dsimp only [c]
    have h2pi : (2 * (π : ℂ) * I) ^ (n + 1) ≠ 0 := pow_ne_zero _ two_pi_I_ne_zero
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℂ) + 1 ≠ 0 := mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)
    push_cast; field_simp [h2pi, hfac, hn1]; ring
  rw [hval] at hmul
  let g : ℤ → ℂ := fun m ↦ if m = 0 then 0 else
    c * (Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * ((x / 2 : ℝ) : ℂ)) / (m : ℂ) ^ (n + 1) -
      Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (((x + 1) / 2 : ℝ) : ℂ)) / (m : ℂ) ^ (n + 1))
  have hsupp_g : Function.support g ⊆ {m : ℤ | m ≠ 0} := fun m hm ↦ by
    rw [Set.mem_ofPred]; rintro rfl; exact hm (by simp [g])
  have hg_Z : HasSum g (Real.quasiPeriodicEuler n x : ℂ) :=
    (hasSum_subtype_iff_of_support_subset hsupp_g).mp
      (hmul.congr_fun fun m ↦ by dsimp only [Function.comp_apply, g]; rw [ite_eq_right m.2])
  have hinj : Function.Injective (fun k : ℤ ↦ 2 * k - 1) := fun a b hab ↦ by
    dsimp only at hab; omega
  have hout : ∀ m ∉ Set.range (fun k : ℤ ↦ 2 * k - 1), g m = 0 := fun m hm ↦ by
    rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · dsimp only [g]; split_ifs with hj0; · rfl
      have hexp_eq :
          Complex.exp (2 * (π : ℂ) * I * ((j + j : ℤ) : ℂ) * (((x + 1) / 2 : ℝ) : ℂ)) =
            Complex.exp (2 * (π : ℂ) * I * ((j + j : ℤ) : ℂ) * ((x / 2 : ℝ) : ℂ)) := by
        rw [show 2 * (π : ℂ) * I * ((j + j : ℤ) : ℂ) * (((x + 1) / 2 : ℝ) : ℂ) =
            (j : ℂ) * (2 * (π : ℂ) * I) +
              2 * (π : ℂ) * I * ((j + j : ℤ) : ℂ) * ((x / 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      rw [hexp_eq, sub_self, mul_zero]
    · exact False.elim (hm ⟨j + 1, by dsimp only; omega⟩)
  refine ((hinj.hasSum_iff hout).mpr hg_Z).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply, g]; rw [ite_eq_right (by omega : (2 * k - 1 : ℤ) ≠ 0)]
  have hexp1 : 2 * (π : ℂ) * I * ((2 * k - 1 : ℤ) : ℂ) * ((x / 2 : ℝ) : ℂ) =
      2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2) * (x : ℂ) := by push_cast; ring
  have hexp2 : Complex.exp (2 * (π : ℂ) * I * ((2 * k - 1 : ℤ) : ℂ) * (((x + 1) / 2 : ℝ) : ℂ)) =
      -Complex.exp (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2) * (x : ℂ)) := by
    rw [show 2 * (π : ℂ) * I * ((2 * k - 1 : ℤ) : ℂ) * (((x + 1) / 2 : ℝ) : ℂ) =
        ((k - 1 : ℤ) : ℂ) * (2 * (π : ℂ) * I) + (π : ℂ) * I +
          2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2) * (x : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    ring
  have hpow2 : (((2 * k - 1 : ℤ) : ℂ)) ^ (n + 1) =
      (2 : ℂ) ^ (n + 1) * ((k : ℂ) - 1 / 2) ^ (n + 1) := by rw [← mul_pow]; congr 1; push_cast; ring
  rw [hexp1, hexp2, hpow2]; dsimp only [c]
  have h2pi : (2 * (π : ℂ) * I) ^ (n + 1) ≠ 0 := pow_ne_zero _ two_pi_I_ne_zero
  have hkh : ((k : ℂ) - 1 / 2) ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ fun h0 ↦ two_pi_I_mul_sub_half_ne_zero k (by rw [h0, mul_zero])
  have h2n : (2 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [mul_pow]; field_simp [h2pi, hkh, h2n]; ring

/-- Absolute summability of the half-integer Fourier series of `Real.quasiPeriodicEuler n x` for
every $n \ge 1$ and $x \in \mathbb{R}$. -/
theorem summable_norm_quasiPeriodicEuler_fourier {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Summable fun k : ℤ ↦ ‖2 * (n.factorial : ℂ) *
        Complex.exp (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2) * (x : ℂ)) /
      (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2)) ^ (n + 1)‖ := by
  have hmaj : Summable fun k : ℤ ↦ (2 * (n.factorial : ℝ) / (2 * π) ^ (n + 1)) *
      (1 / |(k : ℝ) + (-1 / 2 : ℝ)| ^ ((n + 1 : ℕ) : ℝ)) :=
    ((Real.summable_one_div_int_add_rpow (-1 / 2 : ℝ) ((n + 1 : ℕ) : ℝ)).mpr
      (by exact_mod_cast (by omega : 1 < n + 1))).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
    show 2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2) * (x : ℂ) =
      2 * (π : ℂ) * I * ((((k : ℝ) - 1 / 2) * x : ℝ) : ℂ) by push_cast; ring,
    norm_exp_two_pi_I_mul_ofReal, mul_one, norm_pow, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one, show ((k : ℂ) - 1 / 2) = (((k : ℝ) + (-1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, Real.rpow_natCast, mul_pow, mul_one_div, div_div]

private lemma tendsto_Icc_neg_natCast_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) Filter.atTop Filter.atTop := by
  rw [tendsto_atTop_atTop]; intro s
  by_cases hs : s.Nonempty
  · obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ z ∈ s, |z| ≤ (M : ℤ) := ⟨s.sup Int.natAbs, fun z hz ↦ by
      have hZ : (z.natAbs : ℤ) ≤ ((s.sup Int.natAbs : ℕ) : ℤ) :=
        mod_cast Finset.le_sup (f := Int.natAbs) hz
      rwa [Int.natCast_natAbs] at hZ⟩
    exact ⟨M, fun N hN z hz ↦ Finset.mem_Icc.mpr (by have := abs_le.mp (hM z hz); omega)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩

private lemma symmSum_quasiPeriodicEuler_zero_eq (N : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 2 * ((0 : ℕ).factorial : ℂ) *
        Complex.exp (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2) * (x : ℂ)) /
      (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2)) ^ 1) =
      (-2 : ℂ) * (lerchFourierSymmSum (2 * N) (x / 2) - lerchFourierSymmSum (2 * N) ((x + 1) / 2)) +
        2 * Complex.exp (2 * (π : ℂ) * I * ((-(N : ℤ) : ℂ) - 1 / 2) * (x : ℂ)) /
          (2 * (π : ℂ) * I * ((-(N : ℤ) : ℂ) - 1 / 2)) := by
  have hsplit_top : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      insert (-(N : ℤ)) (Finset.Icc (-(N : ℤ) + 1) (N : ℤ)) := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_mem : (-(N : ℤ)) ∉ Finset.Icc (-(N : ℤ) + 1) (N : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit_top, Finset.sum_insert hnot_mem]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, pow_one, Int.cast_neg, Int.cast_natCast]
  rw [add_comm]; congr 1
  rw [lerchFourierSymmSum_def, lerchFourierSymmSum_def]
  set S : Finset ℤ := (Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ)).erase 0
  let f : ℤ → ℂ := fun m ↦ (1 / ((π : ℂ) * I * (m : ℂ))) *
    (Complex.exp (2 * (π : ℂ) * I * (((m : ℝ) * (x / 2) : ℝ) : ℂ)) -
      Complex.exp (2 * (π : ℂ) * I * (((m : ℝ) * ((x + 1) / 2) : ℝ) : ℂ)))
  have hcomb : (-2 : ℂ) * (-(1 / (2 * (π : ℂ) * I)) *
        ∑ m ∈ S, Complex.exp (2 * (π : ℂ) * I * (((m : ℝ) * (x / 2) : ℝ) : ℂ)) / (m : ℂ) -
      -(1 / (2 * (π : ℂ) * I)) *
        ∑ m ∈ S, Complex.exp (2 * (π : ℂ) * I * (((m : ℝ) * ((x + 1) / 2) : ℝ) : ℂ)) / (m : ℂ)) =
      ∑ m ∈ S, f m := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [f]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi, I_ne_zero]
  rw [hcomb]
  have hf_even : ∀ m ∈ S, ¬ Odd m → f m = 0 := fun m _ hnot_odd ↦ by
    rcases Int.even_or_odd m with ⟨j, rfl⟩ | hodd
    · dsimp only [f]
      have hexp : Complex.exp (2 * (π : ℂ) * I * ((((j + j : ℤ) : ℝ) * ((x + 1) / 2) : ℝ) : ℂ)) =
          Complex.exp (2 * (π : ℂ) * I * ((((j + j : ℤ) : ℝ) * (x / 2) : ℝ) : ℂ)) := by
        rw [show 2 * (π : ℂ) * I * ((((j + j : ℤ) : ℝ) * ((x + 1) / 2) : ℝ) : ℂ) =
            (j : ℂ) * (2 * (π : ℂ) * I) +
              2 * (π : ℂ) * I * ((((j + j : ℤ) : ℝ) * (x / 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      rw [hexp, sub_self, mul_zero]
    · exact absurd hodd hnot_odd
  have hfilter : ∑ m ∈ S, f m = ∑ m ∈ S.filter (fun m : ℤ ↦ Odd m), f m :=
    (Finset.sum_filter_of_ne fun m hm hfm ↦ by by_contra hn; exact hfm (hf_even m hm hn)).symm
  rw [hfilter]; symm
  refine Finset.sum_bij (fun m _ ↦ (m + 1) / 2) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_filter] at hm; rcases hm with ⟨hmS, ⟨k, rfl⟩⟩
    have hmIcc := Finset.mem_of_mem_erase hmS
    rw [Finset.mem_Icc] at hmIcc ⊢; rcases hmIcc with ⟨hm1, hm2⟩; push_cast at hm1 hm2; omega
  · intro m₁ hm₁ m₂ hm₂ hEq; rw [Finset.mem_filter] at hm₁ hm₂
    rcases hm₁.2 with ⟨k₁, rfl⟩; rcases hm₂.2 with ⟨k₂, rfl⟩; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    refine ⟨2 * k - 1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, ?_⟩,
      ⟨k - 1, by omega⟩⟩, by omega⟩
    rw [Finset.mem_Icc]; exact ⟨by push_cast; omega, by push_cast; omega⟩
  · intro m hm; rw [Finset.mem_filter] at hm; rcases hm.2 with ⟨j, rfl⟩
    rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega]; dsimp only [f]
    have hexp1 : 2 * (π : ℂ) * I * ((((2 * j + 1 : ℤ) : ℝ) * (x / 2) : ℝ) : ℂ) =
        2 * (π : ℂ) * I * (((j + 1 : ℤ) : ℂ) - 1 / 2) * (x : ℂ) := by push_cast; ring
    have hexp2 :
        Complex.exp (2 * (π : ℂ) * I * ((((2 * j + 1 : ℤ) : ℝ) * ((x + 1) / 2) : ℝ) : ℂ)) =
          -Complex.exp (2 * (π : ℂ) * I * (((j + 1 : ℤ) : ℂ) - 1 / 2) * (x : ℂ)) := by
      rw [show 2 * (π : ℂ) * I * ((((2 * j + 1 : ℤ) : ℝ) * ((x + 1) / 2) : ℝ) : ℂ) =
          (j : ℂ) * (2 * (π : ℂ) * I) + (π : ℂ) * I +
            2 * (π : ℂ) * I * (((j + 1 : ℤ) : ℂ) - 1 / 2) * (x : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
      ring
    rw [hexp1, hexp2]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hjh : ((j + 1 : ℤ) : ℂ) - 1 / 2 ≠ 0 :=
      right_ne_zero_of_mul (two_pi_I_mul_sub_half_ne_zero (j + 1))
    rw [show ((2 * j + 1 : ℤ) : ℂ) = 2 * (((j + 1 : ℤ) : ℂ) - 1 / 2) by push_cast; ring]
    field_simp [hpi, I_ne_zero, hjh]; ring

/-- Pointwise convergence of the symmetric partial sums
$\sum_{k = -N}^N \frac{2\,n!\,e^{2\pi i (k - 1/2) x}}{(2\pi i (k - 1/2))^{n+1}}$ to
`Real.quasiPeriodicEuler n x` for every $n \in \mathbb{N}$ (including $n = 0$) and every
$x \in \mathbb{R}$. -/
theorem tendsto_symmSum_quasiPeriodicEuler_fourier (n : ℕ) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        2 * (n.factorial : ℂ) *
            Complex.exp (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2) * (x : ℂ)) /
          (2 * (π : ℂ) * I * ((k : ℂ) - 1 / 2)) ^ (n + 1))
      Filter.atTop (nhds (Real.quasiPeriodicEuler n x : ℂ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp_rw [zero_add, symmSum_quasiPeriodicEuler_zero_eq]
    have h2N : Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N two_pos) tendsto_id
    have hmain : Tendsto (fun N : ℕ ↦ (-2 : ℂ) * (lerchFourierSymmSum (2 * N) (x / 2) -
          lerchFourierSymmSum (2 * N) ((x + 1) / 2)))
        Filter.atTop (nhds (Real.quasiPeriodicEuler 0 x : ℂ)) := by
      have hmul := tendsto_const_nhds (x := (-2 : ℂ)).mul
        (((tendsto_lerchFourierSymmSum (x / 2)).comp h2N).sub
          ((tendsto_lerchFourierSymmSum ((x + 1) / 2)).comp h2N))
      have heq : (-2 : ℂ) * ((Real.periodicBernoulli 1 (x / 2) : ℂ) -
            (Real.periodicBernoulli 1 ((x + 1) / 2) : ℂ)) = (Real.quasiPeriodicEuler 0 x : ℂ) := by
        rw [Real.quasiPeriodicEuler_eq_neg_mul_periodicBernoulli_sub 0 x]; push_cast; norm_num
      rwa [heq] at hmul
    have htail : Tendsto (fun N : ℕ ↦
          2 * Complex.exp (2 * (π : ℂ) * I * ((-(N : ℤ) : ℂ) - 1 / 2) * (x : ℂ)) /
            (2 * (π : ℂ) * I * ((-(N : ℤ) : ℂ) - 1 / 2))) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun N : ℕ ↦ 1 / (π * ((N : ℝ) + 1 / 2))) (fun N ↦ ?_) ?_
      · rw [norm_div, norm_mul, Complex.norm_ofNat,
          show 2 * (π : ℂ) * I * ((-(N : ℤ) : ℂ) - 1 / 2) * (x : ℂ) =
            2 * (π : ℂ) * I * (((-(N : ℝ) - 1 / 2) * x : ℝ) : ℂ) by push_cast; ring,
          norm_exp_two_pi_I_mul_ofReal, mul_one, norm_mul, norm_mul, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one,
          show ((-(N : ℤ) : ℂ) - 1 / 2) = ((-((N : ℝ) + 1 / 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
        have hpi := Real.pi_ne_zero; have hN : (N : ℝ) + 1 / 2 ≠ 0 := by positivity
        exact le_of_eq (by field_simp [hpi, hN])
      · exact tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop Real.pi_pos
          (tendsto_atTop_add_const_right _ (1 / 2) tendsto_natCast_atTop_atTop))
    simpa using hmain.add htail
  · exact (hasSum_quasiPeriodicEuler_fourier hn x).comp tendsto_Icc_neg_natCast_atTop

end Bernoulli
