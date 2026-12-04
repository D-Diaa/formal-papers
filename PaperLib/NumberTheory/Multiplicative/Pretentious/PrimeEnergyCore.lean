/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Pretentious.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Sieve.TwoStepPrime
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Short-Interval Twisted $L^2$ Variance and $L^4$ Prime Additive Energy

This module defines the short-interval additive twisted $L^2$ variance
`PaperLib.Pretentious.shortIntervalTwistedL2`, proves the Fourier orthogonality, Parseval,
and Bessel identities on unit intervals, and establishes **Pillar 2A**:

* `PaperLib.Pretentious.exists_prime_additive_energy_le`: dyadic prime lower bound and
  $L^4$ prime additive energy upper bound $E_4(P) \le C_E |P|^4 / H$ via the Prime Number
  Theorem and the Brun–Selberg two-step prime bound.
* `PaperLib.Pretentious.primeShift_L2_le_sqrt_sup_shortIntervalTwistedL2`: reduction of the
  dyadic prime-shift $L^2$ average to $\sup_\alpha V_f(X, 3Hh, \alpha)^{1/2}$.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace PaperLib.Pretentious

/-! ### Short-interval twisted $L^2$ variance -/

/-- Short-interval additive twisted $L^2$ variance at frequency `α`:
`V_f(X, H, α) = (1 / X) * ∑_{y ∈ (⌊X⌋, ⌊2X⌋]} |(1 / H) * ∑_{m ∈ [y, y + H)} f(m) e(-α m)|^2`. -/
def shortIntervalTwistedL2 (f : ℕ → ℂ) (X : ℝ) (H : ℕ) (α : ℝ) : ℝ :=
  (1 / X) * ∑ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
    ‖(1 / (H : ℂ)) * ∑ m ∈ Finset.Ico y (y + H),
      f m * CircleMethod.stdExp (-(α * (m : ℝ)))‖ ^ 2

/-- Definitional unfolding of `PaperLib.Pretentious.shortIntervalTwistedL2`. -/
theorem shortIntervalTwistedL2_def (f : ℕ → ℂ) (X : ℝ) (H : ℕ) (α : ℝ) :
    shortIntervalTwistedL2 f X H α =
      (1 / X) * ∑ y ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        ‖(1 / (H : ℂ)) * ∑ m ∈ Finset.Ico y (y + H),
          f m * CircleMethod.stdExp (-(α * (m : ℝ)))‖ ^ 2 := by rfl

/-- Nonnegativity of `PaperLib.Pretentious.shortIntervalTwistedL2` for `0 ≤ X`. -/
theorem shortIntervalTwistedL2_nonneg (f : ℕ → ℂ) {X : ℝ} (hX : 0 ≤ X) (H : ℕ) (α : ℝ) :
    0 ≤ shortIntervalTwistedL2 f X H α :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### Fourier orthogonality, Parseval, Bessel, and elementary sum helpers -/

/-- Orthogonality of `CircleMethod.stdExp (k * t)` over `[0, 1]`. -/
theorem integral_stdExp_int_mul (k : ℤ) :
    ∫ t in (0 : ℝ)..1, CircleMethod.stdExp ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ c⁻¹ * CircleMethod.stdExp ((k : ℝ) * s))
          (CircleMethod.stdExp ((k : ℝ) * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have h3 := ((CircleMethod.hasDerivAt_stdExp ((k : ℝ) * t)).scomp t h1).const_mul c⁻¹
      have hv : c⁻¹ * ((k : ℝ) •
          (2 * Real.pi * Complex.I * CircleMethod.stdExp ((k : ℝ) * t))) =
          CircleMethod.stdExp ((k : ℝ) * t) := by
        rw [Complex.real_smul, Complex.ofReal_intCast,
          show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * CircleMethod.stdExp ((k : ℝ) * t)) =
            c * CircleMethod.stdExp ((k : ℝ) * t) by dsimp [c]; ring, inv_mul_cancel_left₀ hc]
      rwa [hv] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ CircleMethod.stdExp ((k : ℝ) * t)).intervalIntegrable
        0 1), mul_one, mul_zero, CircleMethod.stdExp_intCast, CircleMethod.stdExp_zero, sub_self]

/-- Orthogonality of `CircleMethod.stdExp (k * t)` over any unit interval `[a, a + 1]`. -/
theorem integral_stdExp_int_mul_interval (k : ℤ) (a : ℝ) :
    ∫ t in a..(a + 1), CircleMethod.stdExp ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  have hper : Function.Periodic (fun t : ℝ ↦ CircleMethod.stdExp ((k : ℝ) * t)) 1 := fun t ↦ by
    dsimp only; rw [show (k : ℝ) * (t + 1) = (k : ℝ) * t + (k : ℤ) by ring,
      CircleMethod.stdExp_add_intCast]
  have h1 := hper.intervalIntegral_add_eq a 0
  rw [zero_add] at h1; exact h1.trans (integral_stdExp_int_mul k)

/-- Parseval identity for finite integer exponential polynomials over `[a, a + 1]`. -/
theorem parseval_int_stdExp_neg (I : Finset ℤ) (d : ℤ → ℂ) (a : ℝ) :
    ∫ t in a..(a + 1), ‖∑ n ∈ I, d n * CircleMethod.stdExp (-(t * (n : ℝ)))‖ ^ 2 =
      ∑ n ∈ I, ‖d n‖ ^ 2 := by
  have hG : (fun t : ℝ ↦ ‖∑ n ∈ I, d n * CircleMethod.stdExp (-(t * (n : ℝ)))‖ ^ 2) =
      fun t ↦ Complex.reCLM (∑ n ∈ I, ∑ m ∈ I,
        d n * star (d m) * CircleMethod.stdExp (((m - n : ℤ) : ℝ) * t)) := funext fun t ↦ by
    have hx : ((‖∑ n ∈ I, d n * CircleMethod.stdExp (-(t * (n : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ I, ∑ m ∈ I, d n * star (d m) * CircleMethod.stdExp (((m - n : ℤ) : ℝ) * t) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_mul, CircleMethod.star_stdExp, neg_neg,
        show (d n * CircleMethod.stdExp (-(t * (n : ℝ)))) *
            (CircleMethod.stdExp (t * (m : ℝ)) * star (d m)) =
          d n * star (d m) * (CircleMethod.stdExp (t * (m : ℝ)) *
            CircleMethod.stdExp (-(t * (n : ℝ)))) by ring, ← CircleMethod.stdExp_add]
      congr 2; push_cast; ring
    have hre := congrArg Complex.re hx; rwa [Complex.ofReal_re] at hre
  rw [hG, Complex.reCLM.intervalIntegral_comp_comm
    ((by fun_prop : Continuous fun t : ℝ ↦ ∑ n ∈ I, ∑ m ∈ I,
      d n * star (d m) * CircleMethod.stdExp (((m - n : ℤ) : ℝ) * t)).intervalIntegrable a (a + 1))]
  have hsum : ∫ t in a..(a + 1),
      (∑ n ∈ I, ∑ m ∈ I, d n * star (d m) * CircleMethod.stdExp (((m - n : ℤ) : ℝ) * t)) =
      ∑ n ∈ I, ((‖d n‖ ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [intervalIntegral.integral_finsetSum]
      · trans ∑ m ∈ I, d n * star (d m) * (if m - n = 0 then (1 : ℂ) else 0)
        · exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [intervalIntegral.integral_const_mul, integral_stdExp_int_mul_interval]
        · rw [Finset.sum_eq_single n]
          · simp only [sub_self, ↓reduceIte, mul_one, Complex.star_def, Complex.mul_conj']
            rw [Complex.ofReal_pow]
          · intro m _ hmn; simp [sub_ne_zero.mpr hmn]
          · intro hnot; exact absurd hn hnot
      · intro m _; exact (by fun_prop : Continuous fun t : ℝ ↦ d n * star (d m) *
          CircleMethod.stdExp (((m - n : ℤ) : ℝ) * t)).intervalIntegrable a (a + 1)
    · intro n _; exact (by fun_prop : Continuous fun t : ℝ ↦ ∑ m ∈ I, d n * star (d m) *
        CircleMethod.stdExp (((m - n : ℤ) : ℝ) * t)).intervalIntegrable a (a + 1)
  rw [hsum]; change (∑ n ∈ I, ((‖d n‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _

/-- Parseval identity for finite natural-number exponential polynomials over `[a, a + 1]`. -/
theorem parseval_nat_stdExp_neg (I : Finset ℕ) (d : ℕ → ℂ) (a : ℝ) :
    ∫ t in a..(a + 1), ‖∑ n ∈ I, d n * CircleMethod.stdExp (-(t * (n : ℝ)))‖ ^ 2 =
      ∑ n ∈ I, ‖d n‖ ^ 2 := by
  let dZ : ℤ → ℂ := fun k ↦ if 0 ≤ k then d k.toNat else 0
  have hinj : Set.InjOn (Nat.cast : ℕ → ℤ) (I : Set ℕ) := fun _ _ _ _ h ↦ Nat.cast_injective h
  have hs : ∀ t : ℝ, ∑ n ∈ I, d n * CircleMethod.stdExp (-(t * (n : ℝ))) =
      ∑ k ∈ I.image (Nat.cast : ℕ → ℤ),
        dZ k * CircleMethod.stdExp (-(t * (k : ℝ))) := fun t ↦ by
    rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [dZ]
  simp_rw [hs]
  rw [parseval_int_stdExp_neg (I.image (Nat.cast : ℕ → ℤ)) dZ a, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [dZ]

/-- Bessel's inequality on `[-1/2, 1/2]` for continuous functions `h : ℝ → ℂ`. -/
theorem bessel_stdExp_symm (Y : Finset ℕ) {h : ℝ → ℂ} (hh : Continuous h) :
    ∑ y ∈ Y, ‖∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h t * CircleMethod.stdExp (t * (y : ℝ))‖ ^ 2 ≤
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖h t‖ ^ 2 := by
  let c : ℕ → ℂ := fun y ↦
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h t * CircleMethod.stdExp (t * (y : ℝ))
  let P : ℝ → ℂ := fun t ↦ ∑ y ∈ Y, c y * CircleMethod.stdExp (-(t * (y : ℝ)))
  have hP : Continuous P := by dsimp only [P]; fun_prop
  have hnn : 0 ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖h t - P t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hexp : ∀ t : ℝ, ‖h t - P t‖ ^ 2 = ‖h t‖ ^ 2 - 2 * (h t * star (P t)).re + ‖P t‖ ^ 2 :=
    fun t ↦ by
      have h1 : ((‖h t - P t‖ ^ 2 : ℝ) : ℂ) = ((‖h t‖ ^ 2 : ℝ) : ℂ) -
          (h t * star (P t) + star (h t * star (P t))) + ((‖P t‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sub, star_mul,
          star_star]; ring
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at hre
      have hconj : (star (h t * star (P t))).re = (h t * star (P t)).re := Complex.conj_re _
      linarith
  have hint_P : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖P t‖ ^ 2 = ∑ y ∈ Y, ‖c y‖ ^ 2 := by
    simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using parseval_nat_stdExp_neg Y c (-1 / 2)
  have hint_cross : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (h t * star (P t)).re =
      ∑ y ∈ Y, ‖c y‖ ^ 2 := by
    have hrew : (fun t : ℝ ↦ (h t * star (P t)).re) = fun t ↦
        Complex.reCLM (∑ y ∈ Y, star (c y) * (h t * CircleMethod.stdExp (t * (y : ℝ)))) :=
      funext fun t ↦ by
        congr 1; dsimp only [P]; rw [star_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [star_mul, CircleMethod.star_stdExp, neg_neg]; ring
    rw [hrew, Complex.reCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous fun t ↦ ∑ y ∈ Y,
        star (c y) * (h t * CircleMethod.stdExp (t * (y : ℝ)))).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum]
    · have hs : ∑ y ∈ Y, ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          star (c y) * (h t * CircleMethod.stdExp (t * (y : ℝ))) =
          ∑ y ∈ Y, ((‖c y‖ ^ 2 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun y _ ↦ by
          rw [intervalIntegral.integral_const_mul]; change star (c y) * c y = _
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [hs]; change (∑ y ∈ Y, ((‖c y‖ ^ 2 : ℝ) : ℂ)).re = _
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
    · intro y _; exact (by fun_prop : Continuous fun t ↦
        star (c y) * (h t * CircleMethod.stdExp (t * (y : ℝ)))).intervalIntegrable _ _
  have hc12 : Continuous fun t ↦ ‖h t‖ ^ 2 - 2 * (h t * star (P t)).re := by fun_prop
  have hc1 : Continuous fun t ↦ ‖h t‖ ^ 2 := by fun_prop
  have hc2 : Continuous fun t ↦ 2 * (h t * star (P t)).re := by fun_prop
  have hc3 : Continuous fun t ↦ ‖P t‖ ^ 2 := by fun_prop
  have hint_eq : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖h t - P t‖ ^ 2 =
      (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖h t‖ ^ 2) - ∑ y ∈ Y, ‖c y‖ ^ 2 := by
    simp_rw [hexp]
    rw [intervalIntegral.integral_add (f := fun t ↦ ‖h t‖ ^ 2 - 2 * (h t * star (P t)).re)
        (g := fun t ↦ ‖P t‖ ^ 2) (hc12.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (f := fun t ↦ ‖h t‖ ^ 2)
        (g := fun t ↦ 2 * (h t * star (P t)).re)
        (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hint_cross, hint_P]; ring
  change ∑ y ∈ Y, ‖c y‖ ^ 2 ≤ _; linarith

private lemma integral_mul_le_sqrt_mul_sqrt {u v : ℝ → ℝ} (hu_cont : Continuous u)
    (hv_cont : Continuous v) (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t) :
    ∫ t in (0 : ℝ)..1, u t * v t ≤
      Real.sqrt (∫ t in (0 : ℝ)..1, u t ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..1, v t ^ 2) := by
  set A := ∫ t in (0 : ℝ)..1, u t ^ 2
  set B := ∫ t in (0 : ℝ)..1, u t * v t
  set C := ∫ t in (0 : ℝ)..1, v t ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ mul_nonneg (hu t) (hv t)
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * B + C := fun r ↦ by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (r * u t - v t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    simp_rw [show ∀ t : ℝ, (r * u t - v t) ^ 2 = r ^ 2 * u t ^ 2 - 2 * r * (u t * v t) + v t ^ 2
      from fun _ ↦ by ring] at hnn
    have hc12 : Continuous fun t ↦ r ^ 2 * u t ^ 2 - 2 * r * (u t * v t) := by fun_prop
    have hc1 : Continuous fun t ↦ r ^ 2 * u t ^ 2 := by fun_prop
    have hc2 : Continuous fun t ↦ 2 * r * (u t * v t) := by fun_prop
    have hc3 : Continuous fun t ↦ v t ^ 2 := by fun_prop
    rw [intervalIntegral.integral_add (f := fun t ↦ r ^ 2 * u t ^ 2 - 2 * r * (u t * v t))
        (g := fun t ↦ v t ^ 2) (hc12.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (f := fun t ↦ r ^ 2 * u t ^ 2)
        (g := fun t ↦ 2 * r * (u t * v t))
        (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hsq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBne)
        have hq := hquad ((C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_sub] at hq
        have : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBpos.ne']
        linarith
      rw [hB0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (B / A)
      rw [show (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A by
        field_simp [hApos.ne']; ring, div_nonneg_iff] at hq
      rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- On `[-1/2, 1/2]`, `Real.distInt β` equals `|β|`. -/
theorem distInt_eq_abs_of_abs_le_half {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    Real.distInt β = |β| := by
  refine le_antisymm (by simpa using Real.distInt_le_abs_sub_int β 0) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq β; rw [hm]
  have h1 := abs_le.mp hβ
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    rw [abs_of_nonneg (by linarith : 0 ≤ β - (m : ℝ))]; linarith
  · simp
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
    rw [abs_of_nonpos (by linarith : β - (m : ℝ) ≤ 0)]; linarith

/-- Elementary telescoping tail bound `∑_{n = a + 1}^N 1 / n^2 ≤ 1 / a` for `1 ≤ a`. -/
theorem sum_Icc_inv_sq_le {a : ℕ} (ha : 1 ≤ a) (N : ℕ) :
    ∑ n ∈ Finset.Icc (a + 1) N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  by_cases hN : N < a + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hsub : ∀ n : ℕ, a + 1 ≤ n →
        (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := fun n hn ↦ by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one],
        div_sub_div _ _ (by linarith) (by linarith),
        div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))]
      nlinarith
    have htele : ∀ k : ℕ, a ≤ k →
        ∑ n ∈ Finset.Icc (a + 1) k, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
          1 / (a : ℝ) - 1 / (k : ℝ) := by
      intro k hk; induction k with
      | zero => omega
      | succ k ihk =>
        by_cases hka : k + 1 = a
        · rw [hka, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
        · have hak : a ≤ k := by omega
          have hIcc : Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ihk hak, Nat.add_sub_cancel]; ring
    calc ∑ n ∈ Finset.Icc (a + 1) N, (1 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc (a + 1) N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum fun n hn ↦ hsub n (Finset.mem_Icc.mp hn).1
      _ = 1 / (a : ℝ) - 1 / (N : ℝ) := htele N (by omega)
      _ ≤ 1 / (a : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

/-! ### Pillar 2A: Dyadic prime lower bound, additive prime energy, and Parseval reduction -/

private lemma exists_primesInRange_card_ge :
    ∃ H₁ : ℕ, 2 ≤ H₁ ∧ ∀ H : ℕ, H₁ ≤ H →
      let P := Pretentious.primesInRange (H : ℝ) (2 * (H : ℝ))
      P.Nonempty ∧ (H : ℝ) / (4 * Real.log (H : ℝ)) ≤ (P.card : ℝ) := by
  obtain ⟨c, C, hc, hC, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  set M : ℝ := max 1 (Real.log (6 * C) / c + 1)
  set H₁ : ℕ := max 2 ⌈Real.exp (M ^ 2)⌉₊
  refine ⟨H₁, le_max_left _ _, fun H hH ↦ ?_⟩
  have hH2 : 2 ≤ H := le_trans (le_max_left _ _) hH
  have hHR2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hH_exp : Real.exp (M ^ 2) ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hH))
  have herr : ∀ x : ℝ, (H : ℝ) ≤ x → C * Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 / 6 := by
    intro x hx
    have hM_le : M ≤ Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le <| by
      rw [← Real.log_exp (M ^ 2)]; exact Real.log_le_log (Real.exp_pos _) (hH_exp.trans hx)
    have h2 : Real.log (6 * C) / c ≤ Real.sqrt (Real.log x) :=
      (by linarith [le_max_right 1 (Real.log (6 * C) / c + 1)] :
        Real.log (6 * C) / c ≤ M).trans hM_le
    rw [div_le_iff₀ hc] at h2
    have hexp_le : Real.exp (-c * Real.sqrt (Real.log x)) ≤ (6 * C)⁻¹ := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 6 * C), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc C * Real.exp (-c * Real.sqrt (Real.log x)) ≤ C * (6 * C)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le hC.le
      _ = 1 / 6 := by field_simp [hC.ne']
  have h1 := (abs_le.mp (htheta (H : ℝ) hHR2)).2
  have h2 := (abs_le.mp (htheta (2 * (H : ℝ)) (by linarith))).1
  have he1 : C * (H : ℝ) * Real.exp (-c * Real.sqrt (Real.log (H : ℝ))) ≤ (H : ℝ) / 6 := by
    have := mul_le_mul_of_nonneg_right (herr (H : ℝ) le_rfl) (by linarith : (0 : ℝ) ≤ H); linarith
  have he2 : C * (2 * (H : ℝ)) * Real.exp (-c * Real.sqrt (Real.log (2 * (H : ℝ)))) ≤
      (H : ℝ) / 3 := by
    have := mul_le_mul_of_nonneg_right (herr (2 * (H : ℝ)) (by linarith))
      (by linarith : (0 : ℝ) ≤ 2 * (H : ℝ)); linarith
  set P := Pretentious.primesInRange (H : ℝ) (2 * (H : ℝ))
  have htheta_eq : Chebyshev.theta (2 * (H : ℝ)) - Chebyshev.theta (H : ℝ) =
      ∑ p ∈ P, Real.log (p : ℝ) := by
    have h2H : ⌊2 * (H : ℝ)⌋₊ = 2 * H := by
      rw [show 2 * (H : ℝ) = ((2 * H : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    rw [Chebyshev.theta, Chebyshev.theta, h2H, Nat.floor_natCast, ← Finset.sum_sdiff_eq_sub
      (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (by omega)))]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Ioc,
      Pretentious.mem_primesInRange]
    constructor
    · rintro ⟨⟨⟨_, hle⟩, hp⟩, hnot⟩
      refine ⟨hp, ?_, by exact_mod_cast hle⟩
      have hgt : H < p := by by_contra h; push Not at h; exact hnot ⟨⟨hp.pos, h⟩, hp⟩
      exact_mod_cast hgt
    · rintro ⟨hp, hgt, hle⟩
      refine ⟨⟨⟨hp.pos, by exact_mod_cast hle⟩, hp⟩, ?_⟩
      rintro ⟨⟨_, hleH⟩, _⟩
      have : (p : ℝ) ≤ (H : ℝ) := by exact_mod_cast hleH
      linarith
  have hlog2H : Real.log (2 * (H : ℝ)) ≤ 2 * Real.log (H : ℝ) := by
    rw [Real.log_mul two_ne_zero (by linarith)]; linarith [Real.log_le_log two_pos hHR2]
  have hdiff_le : Chebyshev.theta (2 * (H : ℝ)) - Chebyshev.theta (H : ℝ) ≤
      (P.card : ℝ) * (2 * Real.log (H : ℝ)) := by
    rw [htheta_eq]
    calc ∑ p ∈ P, Real.log (p : ℝ) ≤ ∑ _p ∈ P, (2 * Real.log (H : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦
            (Real.log_le_log (by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).1.pos)
              (Pretentious.mem_primesInRange.mp hp).2.2).trans hlog2H
      _ = (P.card : ℝ) * (2 * Real.log (H : ℝ)) := by simp
  have hcard_ge : (H : ℝ) / (4 * Real.log (H : ℝ)) ≤ (P.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  exact ⟨Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (by positivity) hcard_ge)),
    hcard_ge⟩

private lemma prod_primeFactors_inv_one_sub_inv_eq_div_totient {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, ((1 : ℝ) - (p : ℝ)⁻¹)⁻¹) = (q : ℝ) / (q.totient : ℝ) := by
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, ((1 : ℝ) - (p : ℝ)⁻¹) := by
    simpa [one_div] using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [Finset.prod_inv_distrib, inv_eq_one_div, div_eq_div_iff
    (right_ne_zero_of_mul (htot ▸ htot_pos.ne')) htot_pos.ne', htot, one_mul, mul_comm]

private lemma primeShiftPairCount_le {H d : ℕ} (hH : 2 ≤ H) (hd : 1 ≤ d) :
    let P := Pretentious.primesInRange (H : ℝ) (2 * (H : ℝ))
    ((P.filter (fun p ↦ p + d ∈ P)).card : ℝ) ≤
      (2 : ℝ) ^ 19 * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * ((H : ℝ) / (Real.log (H : ℝ)) ^ 2) := by
  classical
  dsimp only; set P := Pretentious.primesInRange (H : ℝ) (2 * (H : ℝ))
  have hHR2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by linarith)
  have hsub : (P.filter (fun p ↦ p + d ∈ P)).card ≤
      Nat.twoStepPrimeCount 1 (d : ℤ) (2 * (H : ℝ)) := by
    rw [Nat.twoStepPrimeCount_def]; refine Finset.card_le_card fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpP, hpdP⟩
    rcases Pretentious.mem_primesInRange.mp hpP with ⟨hp_pr, _, hp_le⟩
    rcases Pretentious.mem_primesInRange.mp hpdP with ⟨hpd_pr, _, _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_pr.pos,
      (Nat.le_floor_iff (by positivity)).mpr hp_le⟩, hp_pr, ?_, ?_⟩
    · simp only [Nat.cast_one, one_mul]; exact_mod_cast (by omega : 0 < p + d)
    · simp only [Nat.cast_one, one_mul]; rwa [← Int.natCast_add, Int.natAbs_natCast]
  have h2step := Nat.twoStepPrimeCount_le (k := 1) le_rfl (r := (d : ℤ))
    (by exact_mod_cast (by omega : d ≠ 0)) (y := 2 * (H : ℝ)) (by linarith)
  simp only [mul_one, Int.natAbs_natCast] at h2step
  have htot_ratio : (((2 * d : ℕ) : ℝ) / ((2 * d).totient : ℝ)) ≤
      2 * ((d : ℝ) / (d.totient : ℝ)) := by
    have hphi_le : d.totient ≤ (2 * d).totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd (dvd_mul_left d 2))
    have htot_d_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
    have hphi_leR : (d.totient : ℝ) ≤ ((2 * d).totient : ℝ) := by exact_mod_cast hphi_le
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg d) htot_d_pos hphi_leR) zero_le_two
  have hdiv_log : 2 * (H : ℝ) / (Real.log (2 * (H : ℝ))) ^ 2 ≤
      2 * ((H : ℝ) / (Real.log (H : ℝ)) ^ 2) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (sq_pos_of_pos hlogH_pos)
      (pow_le_pow_left₀ hlogH_pos.le (Real.log_le_log (by linarith) (by linarith)) 2)) zero_le_two
  calc ((P.filter (fun p ↦ p + d ∈ P)).card : ℝ)
      ≤ (Nat.twoStepPrimeCount 1 (d : ℤ) (2 * (H : ℝ)) : ℝ) := by exact_mod_cast hsub
    _ ≤ (2 : ℝ) ^ 16 * (((2 * d : ℕ) : ℝ) / ((2 * d).totient : ℝ)) ^ 2 *
          (2 * (H : ℝ) / (Real.log (2 * (H : ℝ))) ^ 2) := h2step
    _ ≤ (2 : ℝ) ^ 16 * (2 * ((d : ℝ) / (d.totient : ℝ))) ^ 2 *
          (2 * ((H : ℝ) / (Real.log (H : ℝ)) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) htot_ratio 2) (by positivity))
          hdiv_log (by positivity) (by positivity)
    _ = _ := by ring

private lemma sum_div_totient_pow_four_le (H : ℕ) :
    ∑ d ∈ Finset.Icc 1 H, ((d : ℝ) / (d.totient : ℝ)) ^ 4 ≤ Real.exp 32 * (H : ℝ) := by
  classical
  have hpf_prod : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) → (∏ p ∈ t, p).primeFactors = t := by
    intro t ht; ext p; simp only [Nat.mem_primeFactors]
    exact ⟨fun ⟨hp, hdvd, _⟩ ↦ by
      rcases (hp.prime.dvd_finsetProd_iff id).mp hdvd with ⟨q, hqt, hpq⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hp (ht q hqt)).mp hpq],
      fun hpt ↦ ⟨ht p hpt, Finset.dvd_prod_of_mem id hpt,
        (Finset.prod_pos fun q hq ↦ (ht q hq).pos).ne'⟩⟩
  have hterm : ∀ d ∈ Finset.Icc 1 H, ((d : ℝ) / (d.totient : ℝ)) ^ 4 ≤
      ∑ m ∈ d.divisors.filter Squarefree, (32 : ℝ) ^ m.primeFactors.card / (m : ℝ) := fun d hd ↦ by
    rw [← prod_primeFactors_inv_one_sub_inv_eq_div_totient (Finset.mem_Icc.mp hd).1,
      ← Finset.prod_pow]
    have hfac : ∀ p ∈ d.primeFactors,
        ((1 : ℝ) - (p : ℝ)⁻¹)⁻¹ ^ 4 ≤ 1 + 32 / (p : ℝ) := fun p hp ↦ by
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have h1 : ((1 : ℝ) - (p : ℝ)⁻¹)⁻¹ ^ 4 = (p : ℝ) ^ 4 / ((p : ℝ) - 1) ^ 4 := by field_simp
      have h2 : 1 + 32 / (p : ℝ) = ((p : ℝ) + 32) / (p : ℝ) := by field_simp
      rw [h1, h2, div_le_div_iff₀ (pow_pos (by linarith) 4) (by linarith)]
      set t : ℝ := (p : ℝ) - 2
      have ht : 0 ≤ t := by dsimp [t]; linarith
      have hpoly : (t + 2 + 32) * (t + 2 - 1) ^ 4 - (t + 2) ^ 4 * (t + 2) =
          28 * t ^ 4 + 102 * t ^ 3 + 128 * t ^ 2 + 57 * t + 2 := by ring
      rw [show (p : ℝ) = t + 2 by dsimp [t]; ring]
      nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac).trans (le_of_eq ?_)
    rw [Finset.prod_one_add]
    refine Finset.sum_bij (fun s _ ↦ ∏ p ∈ s, p) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
      (fun m hm ↦ ?_) (fun s hs ↦ ?_)
    · have hss := Finset.mem_powerset.mp hs
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Finset.prod_dvd_prod_of_subset _ _ id hss).trans (Nat.prod_primeFactors_dvd d),
          by have := (Finset.mem_Icc.mp hd).1; omega⟩,
        Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp r hr hne ↦
          Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
            (Nat.prime_of_mem_primeFactors (hss hp))
            (Nat.prime_of_mem_primeFactors (hss hr))).mpr hne))
          fun p hp ↦ (Nat.prime_of_mem_primeFactors (hss hp)).squarefree⟩
    · rw [← hpf_prod s₁ (fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₁ hp)),
        ← hpf_prod s₂ (fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs₂ hp)), h]
    · rcases Finset.mem_filter.mp hm with ⟨hmd, hmsq⟩
      exact ⟨m.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono
        (Nat.dvd_of_mem_divisors hmd) (by have := (Finset.mem_Icc.mp hd).1; omega)),
        Nat.prod_primeFactors_of_squarefree hmsq⟩
    · rw [hpf_prod s (fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)),
        Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_div_distrib]
  have hswap : ∑ d ∈ Finset.Icc 1 H,
      ∑ m ∈ d.divisors.filter Squarefree, (32 : ℝ) ^ m.primeFactors.card / (m : ℝ) =
      ∑ m ∈ (Finset.Icc 1 H).filter Squarefree,
        ((32 : ℝ) ^ m.primeFactors.card / (m : ℝ)) *
          (((Finset.Icc 1 H).filter (fun d ↦ m ∣ d)).card : ℝ) := by
    have h1 : ∀ d ∈ Finset.Icc 1 H,
        ∑ m ∈ d.divisors.filter Squarefree, (32 : ℝ) ^ m.primeFactors.card / (m : ℝ) =
          ∑ m ∈ (Finset.Icc 1 H).filter Squarefree,
            if m ∣ d then (32 : ℝ) ^ m.primeFactors.card / (m : ℝ) else 0 := fun d hd ↦ by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hdH⟩
      exact ⟨fun ⟨⟨hmd, _⟩, hmsq⟩ ↦ ⟨⟨⟨Nat.pos_of_ne_zero hmsq.ne_zero,
        (Nat.le_of_dvd (by omega) hmd).trans hdH⟩, hmsq⟩, hmd⟩,
        fun ⟨⟨_, hmsq⟩, hmd⟩ ↦ ⟨⟨hmd, by omega⟩, hmsq⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmult : ∀ m : ℕ, 1 ≤ m →
      (((Finset.Icc 1 H).filter (fun d ↦ m ∣ d)).card : ℝ) ≤ (H : ℝ) / (m : ℝ) := fun m hm ↦ by
    have hcard : ((Finset.Icc 1 H).filter (fun d ↦ m ∣ d)).card ≤ H / m :=
      (Finset.card_le_card_of_injOn (fun d ↦ d / m) (fun d hd ↦ by
        rcases Finset.mem_filter.mp hd with ⟨hdIcc, hmd⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hdIcc).1 hmd)
          (by omega), Nat.div_le_div_right (Finset.mem_Icc.mp hdIcc).2⟩)
        (fun d₁ hd₁ d₂ hd₂ h ↦ by
          dsimp only at h; rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2, h])).trans (by simp)
    exact le_trans (by exact_mod_cast hcard) Nat.cast_div_le
  have hsqf : ∑ m ∈ (Finset.Icc 1 H).filter Squarefree,
      (32 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 2) ≤ Real.exp 32 := by
    set PH := (Finset.Icc 1 H).filter Nat.Prime
    have hinj : Set.InjOn Nat.primeFactors
        (((Finset.Icc 1 H).filter Squarefree : Finset ℕ) : Set ℕ) :=
      fun m₁ hm₁ m₂ hm₂ h ↦ by
        rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hm₁).2,
          ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hm₂).2, h]
    have hsub : ((Finset.Icc 1 H).filter Squarefree).image Nat.primeFactors ⊆ PH.powerset :=
      Finset.image_subset_iff.mpr fun m hm ↦ Finset.mem_powerset.mpr fun p hp ↦ by
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1 with ⟨hm1, hmH⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le,
          (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hmH⟩, hpr⟩
    have hval : ∀ m ∈ (Finset.Icc 1 H).filter Squarefree,
        (32 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 2) =
          ∏ p ∈ m.primeFactors, ((32 : ℝ) / ((p : ℝ) ^ 2)) := fun m hm ↦ by
      have hm_eq : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod]
        exact_mod_cast (Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hm).2).symm
      rw [hm_eq, ← Finset.prod_pow, ← Finset.prod_const, ← Finset.prod_div_distrib]
    have hPH_sub : PH ⊆ Finset.Icc 2 H := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
      exact Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp hpI).2⟩
    calc _ = ∑ s ∈ ((Finset.Icc 1 H).filter Squarefree).image Nat.primeFactors,
              ∏ p ∈ s, ((32 : ℝ) / ((p : ℝ) ^ 2)) := by
            rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl hval
      _ ≤ ∑ s ∈ PH.powerset, ∏ p ∈ s, ((32 : ℝ) / ((p : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = ∏ p ∈ PH, (1 + (32 : ℝ) / ((p : ℝ) ^ 2)) := (Finset.prod_one_add _).symm
      _ ≤ ∏ p ∈ PH, Real.exp ((32 : ℝ) / ((p : ℝ) ^ 2)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ by
            linarith [Real.add_one_le_exp ((32 : ℝ) / ((p : ℝ) ^ 2))]
      _ = Real.exp (∑ p ∈ PH, (32 : ℝ) / ((p : ℝ) ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 32 := Real.exp_le_exp.mpr <| by
          have h1 : ∑ p ∈ PH, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hPH_sub
              (fun (_ : ℕ) _ _ ↦ by positivity : ∀ p ∈ Finset.Icc 2 H, p ∉ PH →
                (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) ^ 2))
            exact hle.trans (by simpa using sum_Icc_inv_sq_le (a := 1) le_rfl H)
          have h2 : ∑ p ∈ PH, (32 : ℝ) / ((p : ℝ) ^ 2) =
              32 * ∑ p ∈ PH, (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          linarith
  calc ∑ d ∈ Finset.Icc 1 H, ((d : ℝ) / (d.totient : ℝ)) ^ 4
      ≤ ∑ m ∈ (Finset.Icc 1 H).filter Squarefree,
          ((32 : ℝ) ^ m.primeFactors.card / (m : ℝ)) *
            (((Finset.Icc 1 H).filter (fun d ↦ m ∣ d)).card : ℝ) :=
        (Finset.sum_le_sum hterm).trans_eq hswap
    _ ≤ ∑ m ∈ (Finset.Icc 1 H).filter Squarefree,
          ((32 : ℝ) ^ m.primeFactors.card / (m : ℝ)) * ((H : ℝ) / (m : ℝ)) :=
        Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
          (hmult m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1) (by positivity)
    _ = (H : ℝ) * ∑ m ∈ (Finset.Icc 1 H).filter Squarefree,
          (32 : ℝ) ^ m.primeFactors.card / ((m : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ Real.exp 32 * (H : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) H]

private lemma additiveEnergy_eq_diag_add_two_sum {H : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, H < p ∧ p ≤ 2 * H) :
    (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      P.card ^ 2 + 2 * ∑ d ∈ Finset.Icc 1 H, (P.filter (fun p ↦ p + d ∈ P)).card ^ 2 := by
  classical
  set Q := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2)
  set Q₀ := Q.filter (fun q ↦ q.1.1 = q.2.1)
  set Q₁ := Q.filter (fun q ↦ q.1.1 < q.2.1)
  set Q₂ := Q.filter (fun q ↦ q.2.1 < q.1.1)
  have hQ_part : Q.card = Q₀.card + Q₁.card + Q₂.card := by
    have hu : Q = Q₀ ∪ Q₁ ∪ Q₂ := by
      ext q; simp only [Q₀, Q₁, Q₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hq; rcases lt_trichotomy q.1.1 q.2.1 with h | h | h
        · exact Or.inl (Or.inr ⟨hq, h⟩)
        · exact Or.inl (Or.inl ⟨hq, h⟩)
        · exact Or.inr ⟨hq, h⟩
      · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
    rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun q h01 h2 ↦ by
      have := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega),
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun q h0 h1 ↦ by
        have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega)]
  have hQ₀ : Q₀.card = P.card ^ 2 := by
    rw [sq, ← Finset.card_product]
    refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦
      (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
      (fun q₁ h₁ q₂ h₂ h ↦ by
        have hs₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have hs₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        have he₁ := (Finset.mem_filter.mp h₁).2; have he₂ := (Finset.mem_filter.mp h₂).2
        have h1 : q₁.1.1 = q₂.1.1 := congrArg Prod.fst h
        have h2 : q₁.1.2 = q₂.1.2 := congrArg Prod.snd h
        exact Prod.ext h (Prod.ext (by omega) (by omega)))
      (fun p hp ↦ ⟨(p, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, hp⟩, rfl⟩, rfl⟩, rfl⟩)
  have hQ₂ : Q₂.card = Q₁.card := Finset.card_bij (fun q _ ↦ (q.2, q.1))
    (fun q hq ↦ by simp only [Q₁, Q₂, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
                   exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.symm⟩, hq.2⟩)
    (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
    (fun q hq ↦ ⟨(q.2, q.1), by simp only [Q₁, Q₂, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
                                exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, hq.1.2.symm⟩, hq.2⟩, rfl⟩)
  have hQ₁ : Q₁.card = ∑ d ∈ Finset.Icc 1 H, (P.filter (fun p ↦ p + d ∈ P)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q ↦ q.2.1 - q.1.1) (t := Finset.Icc 1 H)
      fun q hq ↦ by
        have hlt := (Finset.mem_filter.mp hq).2
        have hP' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have h1 := hP q.1.1 (Finset.mem_product.mp (Finset.mem_product.mp hP').1).1
        have h2 := hP q.2.1 (Finset.mem_product.mp (Finset.mem_product.mp hP').2).1
        dsimp only
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩]
    refine Finset.sum_congr rfl fun d hd ↦ ?_; rw [sq, ← Finset.card_product]
    refine Finset.card_bij (fun q _ ↦ (q.1.1, q.2.2)) (fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq₁, hdeq⟩
      rcases Finset.mem_filter.mp hq₁ with ⟨hqQ, hlt⟩
      rcases Finset.mem_filter.mp hqQ with ⟨hqP, hsum⟩
      rcases Finset.mem_product.mp hqP with ⟨hq12, hq34⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp hq12).1, (show q.1.1 + d = q.2.1 by omega) ▸
          (Finset.mem_product.mp hq34).1⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hq34).2, (show q.2.2 + d = q.1.2 by omega) ▸
          (Finset.mem_product.mp hq12).2⟩⟩)
      (fun q₁ h₁ q₂ h₂ h ↦ by
        have hd₁ := (Finset.mem_filter.mp h₁).2
        have hlt₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have hs₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2
        have hd₂ := (Finset.mem_filter.mp h₂).2
        have hlt₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        have hs₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        have h3 : q₁.2.1 = q₂.2.1 := by omega
        have h4 : q₁.1.2 = q₂.1.2 := by omega
        exact Prod.ext (Prod.ext h1 h4) (Prod.ext h3 h2))
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hp1, hp4⟩
        have hd1 := (Finset.mem_Icc.mp hd).1
        refine ⟨((p.1, p.2 + d), (p.1 + d, p.2)), ?_, rfl⟩
        simp only [Q₁, Q, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨⟨⟨(Finset.mem_filter.mp hp1).1, (Finset.mem_filter.mp hp4).2⟩,
          ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp4).1⟩⟩, by omega⟩, by omega⟩,
          by omega⟩)
  rw [hQ_part, hQ₀, hQ₂, hQ₁]; ring

/-- **Pillar 2A (Part 1)**: Dyadic prime lower bound and $L^4$ prime additive energy bound.
For all sufficiently large `H`, the dyadic prime set `P = (H, 2H] ∩ ℙ` is nonempty, satisfies
`H / (4 log H) ≤ |P|`, and has additive energy `E_4(P) ≤ C_E * |P|^4 / H`. -/
theorem exists_prime_additive_energy_le :
    ∃ (C_E : ℝ) (H_E : ℕ), 0 < C_E ∧ 2 ≤ H_E ∧ ∀ H : ℕ, H_E ≤ H →
      let P := Pretentious.primesInRange (H : ℝ) (2 * (H : ℝ))
      P.Nonempty ∧
      (H : ℝ) / (4 * Real.log (H : ℝ)) ≤ (P.card : ℝ) ∧
      ((((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
          (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) ≤
        C_E * (P.card : ℝ) ^ 4 / (H : ℝ) := by
  obtain ⟨H₁, hH₁2, hcard⟩ := exists_primesInRange_card_ge
  set C_s : ℝ := (2 : ℝ) ^ 19; set H_E : ℕ := max H₁ (256 ^ 2)
  set C_E : ℝ := 1 + 512 * C_s ^ 2 * Real.exp 32
  refine ⟨C_E, H_E, by positivity, le_trans hH₁2 (le_max_left _ _), fun H hH ↦ ?_⟩
  have hH_H₁ : H₁ ≤ H := le_trans (le_max_left _ _) hH
  have hH_big : 256 ^ 2 ≤ H := le_trans (le_max_right _ _) hH
  have hHR_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  rcases hcard H hH_H₁ with ⟨hP_ne, hP_card⟩
  set P := Pretentious.primesInRange (H : ℝ) (2 * (H : ℝ))
  refine ⟨hP_ne, hP_card, ?_⟩
  have hE_cast : ((((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
      (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) = (P.card : ℝ) ^ 2 +
        2 * ∑ d ∈ Finset.Icc 1 H, ((P.filter (fun p ↦ p + d ∈ P)).card : ℝ) ^ 2 := by
    exact_mod_cast additiveEnergy_eq_diag_add_two_sum P fun p hp ↦
      ⟨by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).2.1,
       by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).2.2⟩
  rw [hE_cast]
  have hsum_pair : ∑ d ∈ Finset.Icc 1 H, ((P.filter (fun p ↦ p + d ∈ P)).card : ℝ) ^ 2 ≤
      C_s ^ 2 * Real.exp 32 * ((H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 4) :=
    calc _ ≤ ∑ d ∈ Finset.Icc 1 H,
            (C_s * ((d : ℝ) / (d.totient : ℝ)) ^ 2 * ((H : ℝ) / (Real.log (H : ℝ)) ^ 2)) ^ 2 :=
          Finset.sum_le_sum fun d hd ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
            (primeShiftPairCount_le (le_trans hH₁2 hH_H₁) (Finset.mem_Icc.mp hd).1) 2
      _ = C_s ^ 2 * ((H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 *
            ∑ d ∈ Finset.Icc 1 H, ((d : ℝ) / (d.totient : ℝ)) ^ 4 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ C_s ^ 2 * ((H : ℝ) / (Real.log (H : ℝ)) ^ 2) ^ 2 * (Real.exp 32 * (H : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_div_totient_pow_four_le H) (by positivity)
      _ = _ := by ring
  have hH_div_log4 : (H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 4 ≤ 256 * (P.card : ℝ) ^ 4 / (H : ℝ) := by
    have h4 : (H : ℝ) ^ 4 / (Real.log (H : ℝ)) ^ 4 ≤ 256 * (P.card : ℝ) ^ 4 := by
      have hpow := pow_le_pow_left₀ (by positivity) hP_card 4
      have : ((H : ℝ) / (4 * Real.log (H : ℝ))) ^ 4 =
          ((H : ℝ) ^ 4 / (Real.log (H : ℝ)) ^ 4) / 256 := by ring
      linarith
    calc (H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 4 = ((H : ℝ) ^ 4 / (Real.log (H : ℝ)) ^ 4) / (H : ℝ) :=
          by field_simp [hHR_pos.ne']
      _ ≤ (256 * (P.card : ℝ) ^ 4) / (H : ℝ) := div_le_div_of_nonneg_right h4 hHR_pos.le
      _ = _ := by ring
  have hdiag : (P.card : ℝ) ^ 2 ≤ (P.card : ℝ) ^ 4 / (H : ℝ) := by
    have hlog_le : (Real.log (H : ℝ)) ^ 2 ≤ 16 * Real.sqrt (H : ℝ) := by
      have h1 := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (Real.log (H : ℝ) / 4)] :
          Real.log (H : ℝ) / 4 ≤ Real.exp (Real.log (H : ℝ) / 4)) 2
      have h2 : (Real.exp (Real.log (H : ℝ) / 4)) ^ 2 = Real.sqrt (H : ℝ) := by
        rw [← Real.exp_nat_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hHR_pos]; congr 1; ring
      linarith
    have hsqrt_le : 256 * Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
      have h256 : (256 : ℝ) ≤ Real.sqrt (H : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hH_big)
      nlinarith [Real.mul_self_sqrt hHR_pos.le, Real.sqrt_nonneg (H : ℝ)]
    have hH_le_Psq : (H : ℝ) ≤ (P.card : ℝ) ^ 2 := le_trans (by
      rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith)
      (pow_le_pow_left₀ (by positivity) hP_card 2)
    rw [le_div_iff₀ hHR_pos]; nlinarith [sq_nonneg (P.card : ℝ)]
  have hoff : 2 * ∑ d ∈ Finset.Icc 1 H, ((P.filter (fun p ↦ p + d ∈ P)).card : ℝ) ^ 2 ≤
      512 * C_s ^ 2 * Real.exp 32 * (P.card : ℝ) ^ 4 / (H : ℝ) := by
    calc _ ≤ 2 * (C_s ^ 2 * Real.exp 32 * ((H : ℝ) ^ 3 / (Real.log (H : ℝ)) ^ 4)) := by linarith
      _ ≤ 2 * (C_s ^ 2 * Real.exp 32 * (256 * (P.card : ℝ) ^ 4 / (H : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hH_div_log4 (by positivity)) zero_le_two
      _ = _ := by ring
  have hsp : C_E * (P.card : ℝ) ^ 4 / (H : ℝ) =
      (P.card : ℝ) ^ 4 / (H : ℝ) + 512 * C_s ^ 2 * Real.exp 32 * (P.card : ℝ) ^ 4 / (H : ℝ) := by
    dsimp only [C_E]; ring
  linarith

private lemma integral_norm_primeExpSum_pow_four_eq (P : Finset ℕ) {h : ℕ} (hh : 1 ≤ h) :
    ∫ α in (0 : ℝ)..1,
        ‖∑ p ∈ P, CircleMethod.stdExp (α * ((p * h : ℕ) : ℝ))‖ ^ 4 =
      ((((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
        (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  classical
  let e4 : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ → ℂ := fun q α ↦ CircleMethod.stdExp
    (((((q.1.1 + q.1.2 : ℕ) : ℤ) - ((q.2.1 + q.2.2 : ℕ) : ℤ)) * (h : ℤ) : ℤ) * α)
  have hre : (fun α : ℝ ↦ ‖∑ p ∈ P, CircleMethod.stdExp (α * ((p * h : ℕ) : ℝ))‖ ^ 4) =
      fun α ↦ Complex.reCLM (∑ q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P), e4 q α) := funext fun α ↦ by
    set S := ∑ p ∈ P, CircleMethod.stdExp (α * ((p * h : ℕ) : ℝ))
    have h4 : ((‖S‖ ^ 4 : ℝ) : ℂ) = (S * S) * (star S * star S) := by
      have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
      calc ((‖S‖ ^ 4 : ℝ) : ℂ) = ((‖S‖ ^ 2 : ℝ) : ℂ) * ((‖S‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = (S * S) * (star S * star S) := by rw [hsq]; ring
    have hSS : S * S = ∑ p ∈ P ×ˢ P,
        CircleMethod.stdExp (α * ((((p.1 + p.2 : ℕ) : ℝ)) * (h : ℝ))) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
    have hst : star S * star S = ∑ p ∈ P ×ˢ P,
        CircleMethod.stdExp (-(α * ((((p.1 + p.2 : ℕ) : ℝ)) * (h : ℝ)))) := by
      rw [← star_mul, hSS, star_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ CircleMethod.star_stdExp _
    have hexp : ((‖S‖ ^ 4 : ℝ) : ℂ) = ∑ q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P), e4 q α := by
      rw [h4, hSS, hst, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [e4]; rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
    have h1 := congrArg Complex.re hexp; rwa [Complex.ofReal_re] at h1
  rw [hre, Complex.reCLM.intervalIntegral_comp_comm
    ((by dsimp only [e4]; fun_prop : Continuous fun α ↦
      ∑ q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P), e4 q α).intervalIntegrable 0 1),
    intervalIntegral.integral_finsetSum]
  · change (∑ q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P), ∫ α in (0 : ℝ)..1, e4 q α).re = _
    trans (∑ q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P),
        if q.1.1 + q.1.2 = q.2.1 + q.2.2 then (1 : ℂ) else 0).re
    · congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [e4]; rw [integral_stdExp_int_mul]
      have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
      by_cases hq : q.1.1 + q.1.2 = q.2.1 + q.2.2
      · simp only [hq, sub_self, zero_mul, ↓reduceIte]
      · have hnz : (((q.1.1 + q.1.2 : ℕ) : ℤ) - ((q.2.1 + q.2.2 : ℕ) : ℤ)) * (h : ℤ) ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hq)) hh0
        simp only [hnz, hq, ↓reduceIte]
    · have hsum_c : (∑ q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P),
          if q.1.1 + q.1.2 = q.2.1 + q.2.2 then (1 : ℂ) else 0) =
          ((((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
            (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℂ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_c, Complex.natCast_re]
  · intro q _
    exact (by dsimp only [e4]; fun_prop : Continuous fun α ↦ e4 q α).intervalIntegrable 0 1

/-- **Pillar 2A (Part 2)**: Reduction of the dyadic prime-shift $L^2$ average to the
supremum of the short-interval twisted $L^2$ variance via Plancherel and Cauchy–Schwarz. -/
theorem primeShift_L2_le_sqrt_sup_shortIntervalTwistedL2 :
    ∃ (C_A : ℝ) (H_E : ℕ), 0 < C_A ∧ 2 ≤ H_E ∧
      ∀ {f : ℕ → ℂ}, (∀ n, ‖f n‖ ≤ 1) →
      ∀ {h H : ℕ} {X M : ℝ}, 1 ≤ h → H_E ≤ H → 1 ≤ X →
        (3 * (H : ℝ) * (h : ℝ)) ≤ X → 0 ≤ M →
        (∀ α : ℝ, shortIntervalTwistedL2 f X (3 * H * h) α ≤ M) →
        let P := Pretentious.primesInRange (H : ℝ) (2 * (H : ℝ))
        (1 / X) * ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
          ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, starRingEnd ℂ (f (n + p * h))‖ ^ 2 ≤
          C_A * Real.sqrt (h : ℝ) * Real.sqrt M + ((H : ℝ) * (h : ℝ)) / X := by
  classical
  obtain ⟨C_E, H_E, hC_E, hH_E2, hE⟩ := exists_prime_additive_energy_le
  refine ⟨Real.sqrt (54 * C_E), H_E, Real.sqrt_pos.mpr (by positivity), hH_E2,
    fun {f} hf {h H} {X M} hh hH hX _ hM hV ↦ ?_⟩
  rcases hE H hH with ⟨hP_ne, _, hE_bd⟩
  set P := Pretentious.primesInRange (H : ℝ) (2 * (H : ℝ)); set H'' : ℕ := 3 * H * h
  have hP_posR : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hP_ne
  have hH_pos : 0 < H := by omega
  have hH_ne : (H : ℝ) ≠ 0 := by exact_mod_cast hH_pos.ne'
  have hh_ne : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  have hHh_pos : 0 < H * h := mul_pos hH_pos (by omega)
  have hX_pos : (0 : ℝ) < X := by linarith
  have hdrop : ∀ n : ℕ, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, starRingEnd ℂ (f (n + p * h))‖ =
      ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ := fun n ↦ by
    have hst : starRingEnd ℂ ((1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)) =
        (1 / (P.card : ℂ)) * ∑ p ∈ P, starRingEnd ℂ (f (n + p * h)) := by simp [map_mul, map_sum]
    rw [← hst, Complex.norm_conj]
  simp_rw [hdrop]
  set N_lo := ⌊X⌋₊; set N_hi := ⌊2 * X⌋₊
  set S_bdry := (Finset.Ioc N_lo N_hi).filter (· ≤ N_lo + H * h)
  set S_int := (Finset.Ioc N_lo N_hi).filter (N_lo + H * h < ·)
  have hsplit : ∑ n ∈ Finset.Ioc N_lo N_hi, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2 =
      (∑ n ∈ S_bdry, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2) +
        ∑ n ∈ S_int, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2 := by
    have hu : Finset.Ioc N_lo N_hi = S_bdry ∪ S_int := by
      ext n; simp only [S_bdry, S_int, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hn ↦ (le_or_gt n (N_lo + H * h)).elim (fun h1 ↦ Or.inl ⟨hn, h1⟩)
        (fun h2 ↦ Or.inr ⟨hn, h2⟩), fun hn ↦ hn.elim And.left And.left⟩
    conv_lhs => rw [hu]
    exact Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
  have hbdry : ∑ n ∈ S_bdry, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2 ≤
      (H : ℝ) * (h : ℝ) := by
    have hcard : S_bdry.card ≤ H * h :=
      (Finset.card_le_card (t := Finset.Ioc N_lo (N_lo + H * h)) fun n hn ↦
        Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1,
          (Finset.mem_filter.mp hn).2⟩).trans (by simp)
    calc _ ≤ ∑ _n ∈ S_bdry, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            have h1 : ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ≤ 1 := by
              rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
              calc (P.card : ℝ)⁻¹ * ‖∑ p ∈ P, f (n + p * h)‖ ≤ (P.card : ℝ)⁻¹ * ∑ _p ∈ P, (1 : ℝ) :=
                    mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
                      (Finset.sum_le_sum fun _ _ ↦ hf _)) (by positivity)
                _ = 1 := by simp [inv_mul_cancel₀ hP_posR.ne']
            nlinarith [norm_nonneg ((1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h))]
      _ = (S_bdry.card : ℝ) := by simp
      _ ≤ (H : ℝ) * (h : ℝ) := by exact_mod_cast hcard
  have havg : ((H : ℝ) * (h : ℝ)) *
      ∑ n ∈ S_int, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2 ≤
      ∑ y ∈ Finset.Ioc N_lo N_hi, ∑ n ∈ Finset.Ico y (y + H * h),
        ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2 := by
    calc _ = ∑ n ∈ S_int, ∑ y ∈ Finset.Ioc N_lo N_hi,
            if n ∈ Finset.Ico y (y + H * h) then
              ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2 else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : (Finset.Ioc N_lo N_hi).filter (fun y ↦ n ∈ Finset.Ico y (y + H * h)) =
              Finset.Ioc (n - H * h) n := by
            ext y; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
            have := (Finset.mem_filter.mp hn).2; omega
          rw [hfilt, Nat.card_Ioc, show n - (n - H * h) = H * h by
            have := (Finset.mem_filter.mp hn).2; omega, Nat.cast_mul]
      _ = ∑ y ∈ Finset.Ioc N_lo N_hi, ∑ n ∈ S_int,
            if n ∈ Finset.Ico y (y + H * h) then
              ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2 else 0 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun y _ ↦ by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ (Finset.mem_filter.mp hn).2)
            (fun _ _ _ ↦ sq_nonneg _)
  let A : ℕ → ℝ → ℂ := fun y α ↦
    ∑ m ∈ Finset.Ico y (y + H''), f m * CircleMethod.stdExp (-(α * (m : ℝ)))
  let B : ℝ → ℂ := fun α ↦
    (1 / (P.card : ℂ)) * ∑ p ∈ P, CircleMethod.stdExp (α * ((p * h : ℕ) : ℝ))
  have hplanch : ∀ y : ℕ, ∑ n ∈ Finset.Ico y (y + H * h),
      ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2 ≤
      ∫ α in (0 : ℝ)..1, ‖A y α‖ ^ 2 * ‖B α‖ ^ 2 := fun y ↦ by
    set I_z : Finset ℤ := Finset.Icc ((y : ℤ) - ((2 * H * h : ℕ) : ℤ)) (((y + H'' : ℕ) : ℤ))
    let c : ℤ → ℂ := fun k ↦ (1 / (P.card : ℂ)) * ∑ p ∈ P,
      if (k + ((p * h : ℕ) : ℤ)) ∈ (Finset.Ico y (y + H'')).image (Nat.cast : ℕ → ℤ)
      then f (k + ((p * h : ℕ) : ℤ)).toNat else 0
    have hprod_eq : ∀ α : ℝ, A y α * B α =
        ∑ k ∈ I_z, c k * CircleMethod.stdExp (-(α * (k : ℝ))) := fun α ↦ by
      have hLHS : A y α * B α = (1 / (P.card : ℂ)) * ∑ m ∈ Finset.Ico y (y + H''), ∑ p ∈ P,
          f m * CircleMethod.stdExp (-(α * (((m : ℤ) - ((p * h : ℕ) : ℤ) : ℤ) : ℝ))) := by
        dsimp only [A, B]
        rw [← mul_assoc, mul_comm (∑ m ∈ _, _) (1 / (P.card : ℂ)), mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [mul_assoc, ← CircleMethod.stdExp_add]; congr 2; push_cast; ring
      have hRHS : ∑ k ∈ I_z, c k * CircleMethod.stdExp (-(α * (k : ℝ))) =
          (1 / (P.card : ℂ)) * ∑ p ∈ P, ∑ k ∈ I_z,
            if (k + ((p * h : ℕ) : ℤ)) ∈ (Finset.Ico y (y + H'')).image (Nat.cast : ℕ → ℤ)
            then f (k + ((p * h : ℕ) : ℤ)).toNat * CircleMethod.stdExp (-(α * (k : ℝ))) else 0 := by
        dsimp only [c]; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]; exact Finset.sum_comm
      rw [hLHS, hRHS, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_le : p * h ≤ 2 * H * h := Nat.mul_le_mul_right h
        (by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).2.2)
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ ↦ (m : ℤ) - ((p * h : ℕ) : ℤ)) (fun m hm ↦ by
        rcases Finset.mem_Ico.mp hm with ⟨hmy, hmhi⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [sub_add_cancel]; exact Finset.mem_image_of_mem _ hm)
        (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hk).2 with ⟨m, hm, hmeq⟩
          exact ⟨m, hm, by omega⟩) (fun _ _ ↦ by simp [sub_add_cancel])
    have hparseval : ∫ α in (0 : ℝ)..1, ‖A y α‖ ^ 2 * ‖B α‖ ^ 2 = ∑ k ∈ I_z, ‖c k‖ ^ 2 := by
      have hsq : (fun α : ℝ ↦ ‖A y α‖ ^ 2 * ‖B α‖ ^ 2) =
          fun α ↦ ‖∑ k ∈ I_z, c k * CircleMethod.stdExp (-(α * (k : ℝ)))‖ ^ 2 := funext fun α ↦ by
        rw [← hprod_eq α]; exact (by rw [norm_mul, mul_pow] : ‖A y α * B α‖ ^ 2 = _).symm
      rw [hsq]; simpa using parseval_int_stdExp_neg I_z c 0
    rw [hparseval]
    have hinj : Set.InjOn (Nat.cast : ℕ → ℤ) ((Finset.Ico y (y + H * h) : Finset ℕ) : Set ℕ) :=
      fun _ _ _ _ h ↦ Nat.cast_injective h
    calc ∑ n ∈ Finset.Ico y (y + H * h), ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2
        = ∑ n ∈ Finset.Ico y (y + H * h), ‖c (n : ℤ)‖ ^ 2 := Finset.sum_congr rfl fun n hn ↦ by
          rcases Finset.mem_Ico.mp hn with ⟨hny, hnhi⟩
          congr 2; dsimp only [c]; congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_le : p * h ≤ 2 * H * h := Nat.mul_le_mul_right h
            (by exact_mod_cast (Pretentious.mem_primesInRange.mp hp).2.2)
          have hmem : (n + p * h) ∈ Finset.Ico y (y + H'') := by
            have : H'' = H * h + 2 * H * h := by dsimp [H'']; ring
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hcast : ((n : ℤ) + ((p * h : ℕ) : ℤ)) = ((n + p * h : ℕ) : ℤ) := by push_cast; ring
          rw [hcast, ite_eq_left_iff.mpr (fun hnot ↦ (hnot (Finset.mem_image_of_mem _ hmem)).elim),
            Int.toNat_natCast]
      _ = ∑ k ∈ (Finset.Ico y (y + H * h)).image (Nat.cast : ℕ → ℤ), ‖c k‖ ^ 2 :=
          (Finset.sum_image (f := fun k ↦ ‖c k‖ ^ 2) hinj).symm
      _ ≤ ∑ k ∈ I_z, ‖c k‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
          rcases Finset.mem_Ico.mp hn with ⟨hny, hnhi⟩
          have : H * h ≤ H'' := by dsimp [H'']; nlinarith
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ ↦ sq_nonneg _)
  let I : ℝ → ℝ := fun α ↦
    (1 / ((H : ℝ) * (h : ℝ))) * ((1 / X) * ∑ y ∈ Finset.Ioc N_lo N_hi, ‖A y α‖ ^ 2)
  have hI_cont : Continuous I := by dsimp only [I, A]; fun_prop
  have hI_nn : ∀ α, 0 ≤ I α := fun _ ↦
    mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hH''_cast : (H'' : ℝ) = 3 * ((H : ℝ) * (h : ℝ)) := by dsimp [H'']; push_cast; ring
  have hI_le_M : ∀ α : ℝ, I α ≤ 9 * ((H : ℝ) * (h : ℝ)) * M := fun α ↦ by
    have hI_eq : I α = 9 * ((H : ℝ) * (h : ℝ)) * shortIntervalTwistedL2 f X H'' α := by
      rw [shortIntervalTwistedL2_def]
      have ht : ∀ y : ℕ, ‖(1 / (H'' : ℂ)) * A y α‖ ^ 2 =
          ((H'' : ℝ) ^ 2)⁻¹ * ‖A y α‖ ^ 2 := fun _ ↦ by
        rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      change (1 / ((H : ℝ) * (h : ℝ))) * ((1 / X) * ∑ y ∈ Finset.Ioc N_lo N_hi, ‖A y α‖ ^ 2) =
        9 * ((H : ℝ) * (h : ℝ)) *
          ((1 / X) * ∑ y ∈ Finset.Ioc N_lo N_hi, ‖(1 / (H'' : ℂ)) * A y α‖ ^ 2)
      simp_rw [ht, ← Finset.mul_sum, hH''_cast]; field_simp [hH_ne, hh_ne, hX_pos.ne']; ring
    rw [hI_eq]; exact mul_le_mul_of_nonneg_left (hV α) (by positivity)
  have hI_int_le : ∫ α in (0 : ℝ)..1, I α ≤ 6 := by
    have hint_A : ∀ y : ℕ, ∫ α in (0 : ℝ)..1, ‖A y α‖ ^ 2 ≤ (H'' : ℝ) := fun y ↦ by
      have h1 : ∫ α in (0 : ℝ)..1, ‖A y α‖ ^ 2 = ∑ m ∈ Finset.Ico y (y + H''), ‖f m‖ ^ 2 := by
        simpa [A] using parseval_nat_stdExp_neg (Finset.Ico y (y + H'')) f 0
      rw [h1]
      calc ∑ m ∈ Finset.Ico y (y + H''), ‖f m‖ ^ 2
          ≤ ∑ _m ∈ Finset.Ico y (y + H''), (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
            nlinarith [hf m, norm_nonneg (f m)]
        _ = (H'' : ℝ) := by simp
    have hI_int : ∫ α in (0 : ℝ)..1, I α = (1 / ((H : ℝ) * (h : ℝ))) * ((1 / X) *
        ∑ y ∈ Finset.Ioc N_lo N_hi, ∫ α in (0 : ℝ)..1, ‖A y α‖ ^ 2) := by
      dsimp only [I]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum]
      intro y _; exact (by dsimp only [A]; fun_prop :
        Continuous fun α ↦ ‖A y α‖ ^ 2).intervalIntegrable 0 1
    have hcard_Y : ((Finset.Ioc N_lo N_hi).card : ℝ) ≤ 2 * X := by
      rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
      linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * X), Nat.lt_floor_add_one X]
    rw [hI_int]
    calc _ ≤ (1 / ((H : ℝ) * (h : ℝ))) * ((1 / X) * ∑ _y ∈ Finset.Ioc N_lo N_hi, (H'' : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ ↦ hint_A y) (by positivity)) (by positivity)
      _ = ((Finset.Ioc N_lo N_hi).card : ℝ) * (3 / X) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hH''_cast]
          field_simp [hH_ne, hh_ne, hX_pos.ne']
      _ ≤ (2 * X) * (3 / X) := mul_le_mul_of_nonneg_right hcard_Y (by positivity)
      _ = 6 := by field_simp [hX_pos.ne']; ring
  have hI_sq_le : ∫ α in (0 : ℝ)..1, I α ^ 2 ≤ 54 * ((H : ℝ) * (h : ℝ)) * M :=
    calc _ ≤ ∫ α in (0 : ℝ)..1, (9 * ((H : ℝ) * (h : ℝ)) * M) * I α :=
          intervalIntegral.integral_mono_on zero_le_one ((hI_cont.pow 2).intervalIntegrable 0 1)
            ((hI_cont.const_mul _).intervalIntegrable 0 1)
            (fun α _ ↦ by rw [sq]; exact mul_le_mul_of_nonneg_right (hI_le_M α) (hI_nn α))
      _ = (9 * ((H : ℝ) * (h : ℝ)) * M) * ∫ α in (0 : ℝ)..1, I α :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by nlinarith [show 0 ≤ 9 * ((H : ℝ) * (h : ℝ)) * M by positivity]
  have hB4_le : ∫ α in (0 : ℝ)..1, (‖B α‖ ^ 2) ^ 2 ≤ C_E / (H : ℝ) := by
    have hrew : (fun α : ℝ ↦ (‖B α‖ ^ 2) ^ 2) = fun α ↦
        ((P.card : ℝ) ^ 4)⁻¹ * ‖∑ p ∈ P, CircleMethod.stdExp (α * ((p * h : ℕ) : ℝ))‖ ^ 4 := by
      ext α; dsimp only [B]
      rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, mul_pow, mul_pow, inv_pow, ← pow_mul]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_norm_primeExpSum_pow_four_eq P hh]
    calc _ ≤ ((P.card : ℝ) ^ 4)⁻¹ * (C_E * (P.card : ℝ) ^ 4 / (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hE_bd (by positivity)
      _ = C_E / (H : ℝ) := by field_simp [hP_posR.ne']
  have hint_eq : (1 / ((H : ℝ) * (h : ℝ))) * ((1 / X) *
      ∑ y ∈ Finset.Ioc N_lo N_hi, ∫ α in (0 : ℝ)..1, ‖A y α‖ ^ 2 * ‖B α‖ ^ 2) =
      ∫ α in (0 : ℝ)..1, I α * ‖B α‖ ^ 2 := by
    have h1 : ∑ y ∈ Finset.Ioc N_lo N_hi, ∫ α in (0 : ℝ)..1, ‖A y α‖ ^ 2 * ‖B α‖ ^ 2 =
        ∫ α in (0 : ℝ)..1, (∑ y ∈ Finset.Ioc N_lo N_hi, ‖A y α‖ ^ 2) * ‖B α‖ ^ 2 := by
      rw [← intervalIntegral.integral_finsetSum]; · congr 1; ext α; rw [Finset.sum_mul]
      · intro y _; exact (by dsimp only [A, B]; fun_prop :
          Continuous fun α ↦ ‖A y α‖ ^ 2 * ‖B α‖ ^ 2).intervalIntegrable 0 1
    rw [h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; ext α; dsimp only [I]; ring
  have hCS : ∫ α in (0 : ℝ)..1, I α * ‖B α‖ ^ 2 ≤
      Real.sqrt (54 * C_E) * Real.sqrt (h : ℝ) * Real.sqrt M :=
    calc _ ≤ Real.sqrt (∫ α in (0 : ℝ)..1, I α ^ 2) *
            Real.sqrt (∫ α in (0 : ℝ)..1, (‖B α‖ ^ 2) ^ 2) :=
          integral_mul_le_sqrt_mul_sqrt hI_cont
            (by dsimp only [B]; fun_prop : Continuous fun α ↦ ‖B α‖ ^ 2) hI_nn (fun _ ↦ sq_nonneg _)
      _ ≤ Real.sqrt (54 * ((H : ℝ) * (h : ℝ)) * M) * Real.sqrt (C_E / (H : ℝ)) :=
          mul_le_mul (Real.sqrt_le_sqrt hI_sq_le) (Real.sqrt_le_sqrt hB4_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((54 * C_E) * (h : ℝ) * M) := by
          rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hH_ne]
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hint_le : (1 / X) * ∑ n ∈ S_int, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2 ≤
      Real.sqrt (54 * C_E) * Real.sqrt (h : ℝ) * Real.sqrt M :=
    calc _ = (1 / ((H : ℝ) * (h : ℝ))) * ((1 / X) * (((H : ℝ) * (h : ℝ)) *
            ∑ n ∈ S_int, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2)) := by
          field_simp [hH_ne, hh_ne, hX_pos.ne']
      _ ≤ (1 / ((H : ℝ) * (h : ℝ))) * ((1 / X) * ∑ y ∈ Finset.Ioc N_lo N_hi,
            ∫ α in (0 : ℝ)..1, ‖A y α‖ ^ 2 * ‖B α‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (havg.trans (Finset.sum_le_sum fun y _ ↦ hplanch y)) (by positivity)) (by positivity)
      _ = ∫ α in (0 : ℝ)..1, I α * ‖B α‖ ^ 2 := hint_eq
      _ ≤ _ := hCS
  rw [hsplit, mul_add]
  have hbdry' : (1 / X) * ∑ n ∈ S_bdry, ‖(1 / (P.card : ℂ)) * ∑ p ∈ P, f (n + p * h)‖ ^ 2 ≤
      ((H : ℝ) * (h : ℝ)) / X := by
    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hbdry hX_pos.le
  linarith

end PaperLib.Pretentious
