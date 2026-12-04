/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwill
public import PaperLib.NumberTheory.Pretentious.Basic
public import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.NumberTheory.Sieve.TuranKubilius
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Nat.Factors

/-!
# Matomäki–Radziwiłł Ramaré–Turán–Kubilius Bilinear Decomposition and Value Splitting

This module develops the combinatorial prime-factorization decomposition and small- and
large-values mean-square bounds accompanying
`PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwill` in the
Matomäki–Radziwiłł theorem on multiplicative functions in almost all short intervals
(Annals of Mathematics 183, 2016):

* **Turán–Kubilius prime-factor-free exceptional-set bound**:
  `Pretentious.hasPrimeFactorInRange`, Meissel–Mertens prime-reciprocal bounds
  `Pretentious.sum_inv_primesInRange_eq_mertensSecondSum_sub` and
  `Pretentious.abs_sum_inv_primesInRange_sub_log_log_le`, the Turán–Kubilius sieve count
  `Pretentious.card_noPrimeFactorInRange_le`, and the $L^2$ Dirichlet-polynomial bound
  `Pretentious.integral_dyadicDirichletPoly_noPrimeFactor_le`.
* **Ramaré identity & dyadic bilinear prime-factorization decomposition**:
  `Pretentious.ramare_identity_completelyMultiplicative`,
  `Pretentious.dyadicDirichletPoly_ramare_eq`, and the repeated-prime decoupling bound
  `Pretentious.norm_ramare_decouple_error_le`.
* **Small-values bilinear mean-square bound & high-moment large-values bound**:
  `Pretentious.integral_bilinear_primePoly_smallValues_le`,
  `Pretentious.primeDirichletPoly`, and
  `Pretentious.measureReal_primeDirichletPoly_largeValues_le`.

## References

* K. Matomäki, M. Radziwiłł, *Multiplicative functions in short intervals*,
  Annals of Mathematics **183** (2016), 1015–1056, Sections 3–4.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Filter

namespace Pretentious

/-! ### Turán–Kubilius Prime-Factor-Free Exceptional-Set Bound -/

/-- Predicate asserting that `n` has at least one prime divisor in `primesInRange P Q`. -/
def hasPrimeFactorInRange (P Q : ℝ) (n : ℕ) : Prop :=
  ∃ p ∈ primesInRange P Q, p ∣ n

theorem hasPrimeFactorInRange_def (P Q : ℝ) (n : ℕ) :
    hasPrimeFactorInRange P Q n = ∃ p ∈ primesInRange P Q, p ∣ n := by rfl

theorem hasPrimeFactorInRange_iff (P Q : ℝ) (n : ℕ) :
    hasPrimeFactorInRange P Q n ↔ ∃ p ∈ primesInRange P Q, p ∣ n := Iff.rfl

/-- Decidability of `Pretentious.hasPrimeFactorInRange`. -/
local instance instDecidableHasPrimeFactorInRange (P Q : ℝ) (n : ℕ) :
    Decidable (hasPrimeFactorInRange P Q n) :=
  inferInstanceAs (Decidable (∃ p ∈ primesInRange P Q, p ∣ n))

/-- Prime-reciprocal sum over `primesInRange P Q` as a difference of Mertens's second sum. -/
theorem sum_inv_primesInRange_eq_mertensSecondSum_sub {P Q : ℝ} (hP : 0 ≤ P) (hPQ : P ≤ Q) :
    (∑ p ∈ primesInRange P Q, (1 : ℝ) / (p : ℝ)) =
      EulerProduct.mertensSecondSum Q - EulerProduct.mertensSecondSum P := by
  rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq]
  have hsdiff : primesInRange P Q = Nat.primesLE ⌊Q⌋₊ \ Nat.primesLE ⌊P⌋₊ := by
    ext p; rw [mem_primesInRange, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    refine ⟨fun ⟨hp, hgt, hle⟩ ↦ ⟨⟨(Nat.le_floor_iff (le_trans hP hPQ)).mpr hle, hp⟩,
        fun ⟨hple, _⟩ ↦ not_lt_of_ge (le_trans (Nat.cast_le.mpr hple) (Nat.floor_le hP)) hgt⟩,
      fun ⟨⟨hle, hp⟩, hnot⟩ ↦
        ⟨hp, ?_, le_trans (Nat.cast_le.mpr hle) (Nat.floor_le (le_trans hP hPQ))⟩⟩
    by_contra hleP; push Not at hleP; exact hnot ⟨(Nat.le_floor_iff hP).mpr hleP, hp⟩
  rw [hsdiff, Finset.sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hPQ))]

/-- Meissel–Mertens quantitative estimate for `∑_{P < p ≤ Q} 1 / p`. -/
theorem abs_sum_inv_primesInRange_sub_log_log_le {P Q : ℝ} (hP : 2 ≤ P) (hPQ : P ≤ Q) :
    |(∑ p ∈ primesInRange P Q, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log Q) - Real.log (Real.log P))| ≤
      30 / Real.log P := by
  rw [sum_inv_primesInRange_eq_mertensSecondSum_sub (by linarith) hPQ]
  have h1 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    (le_trans hP hPQ)
  have h2 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hP
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hlog_le : Real.log P ≤ Real.log Q := Real.log_le_log (by linarith) hPQ
  rw [show EulerProduct.mertensSecondSum Q - EulerProduct.mertensSecondSum P -
        (Real.log (Real.log Q) - Real.log (Real.log P)) =
      (EulerProduct.mertensSecondSum Q - Real.log (Real.log Q) -
        EulerProduct.meisselMertensConstant) -
      (EulerProduct.mertensSecondSum P - Real.log (Real.log P) -
        EulerProduct.meisselMertensConstant) by ring]
  calc |_ - _| ≤ _ + _ := abs_sub _ _
    _ ≤ 15 / Real.log Q + 15 / Real.log P := add_le_add h1 h2
    _ ≤ 15 / Real.log P + 15 / Real.log P := by gcongr
    _ = 30 / Real.log P := by ring

/-- **Turán–Kubilius prime-factor-free exceptional-set bound**. -/
theorem card_noPrimeFactorInRange_le {X P Q : ℝ} (hX : 0 ≤ X) (hQ : 0 ≤ Q)
    (hA : 0 < ∑ p ∈ primesInRange P Q, (1 : ℝ) / (p : ℝ)) :
    (((Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊).filter
        (fun n : ℕ ↦ ¬ hasPrimeFactorInRange P Q n)).card : ℝ) ≤
      4 * X / (∑ p ∈ primesInRange P Q, (1 : ℝ) / (p : ℝ)) +
        2 * Q ^ 2 / (∑ p ∈ primesInRange P Q, (1 : ℝ) / (p : ℝ)) ^ 2 := by
  set Pset := primesInRange P Q
  set A : ℝ := ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)
  set M : ℕ := ⌊4 * X⌋₊
  have hP_hyp : ∀ p ∈ Pset, p.Prime ∧ ¬ p ∣ 1 := fun p hp ↦
    ⟨(mem_primesInRange.mp hp).1,
      fun hdvd ↦ absurd (Nat.dvd_one.mp hdvd) (mem_primesInRange.mp hp).1.ne_one⟩
  have htk := Nat.sum_norm_progressionAdditiveSum_sub_sq_le M 1 0 Pset hP_hyp (fun _ ↦ (1 : ℂ))
  have hmean : Nat.progressionPrimeMean Pset (fun _ ↦ (1 : ℂ)) = (A : ℂ) := by
    rw [Nat.progressionPrimeMean_def]; simp only [A, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast]
  set E := (Finset.Ioc ⌊X⌋₊ M).filter (fun n : ℕ ↦ ¬ hasPrimeFactorInRange P Q n)
  have hE_sum : A ^ 2 * (E.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 M,
      ‖Nat.progressionAdditiveSum Pset 1 0 (fun _ ↦ (1 : ℂ)) n -
        Nat.progressionPrimeMean Pset (fun _ ↦ (1 : ℂ))‖ ^ 2 := by
    calc A ^ 2 * (E.card : ℝ) = ∑ _n ∈ E, A ^ 2 := by simp [mul_comm]
      _ = ∑ n ∈ E, ‖Nat.progressionAdditiveSum Pset 1 0 (fun _ ↦ (1 : ℂ)) n -
            Nat.progressionPrimeMean Pset (fun _ ↦ (1 : ℂ))‖ ^ 2 :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hfilt : Pset.filter (· ∣ n) = ∅ := Finset.filter_eq_empty_iff.mpr fun p hp hdvd ↦
            (Finset.mem_filter.mp hn).2 ⟨p, hp, hdvd⟩
          rw [Nat.progressionAdditiveSum_def, hmean]
          simp [hfilt, Complex.norm_real, Real.norm_of_nonneg hA.le]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
          simp only [E, Finset.mem_filter, Finset.mem_Ioc] at hn
          exact Finset.mem_Icc.mpr ⟨by omega, hn.1.2⟩) (fun _ _ _ ↦ sq_nonneg _)
  have hP_card : (Pset.card : ℝ) ≤ Q := by
    have hsub : Pset ⊆ Finset.Icc 1 ⌊Q⌋₊ := fun p hp ↦ by
      dsimp only [Pset] at hp; rw [primesInRange_def] at hp; exact (Finset.mem_filter.mp hp).1
    calc (Pset.card : ℝ) ≤ ((Finset.Icc 1 ⌊Q⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊Q⌋₊ : ℝ) := by simp
      _ ≤ Q := Nat.floor_le hQ
  simp only [norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at htk
  have hcomb : A ^ 2 * (E.card : ℝ) ≤ 4 * X * A + 2 * Q ^ 2 := by
    have hM_le : (M : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
    have hP_sq : (Pset.card : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_card 2
    nlinarith [le_trans hE_sum htk]
  calc (E.card : ℝ) = (A ^ 2 * (E.card : ℝ)) / A ^ 2 := by field_simp [hA.ne']
    _ ≤ (4 * X * A + 2 * Q ^ 2) / A ^ 2 := div_le_div_of_nonneg_right hcomb (sq_nonneg A)
    _ = 4 * X / A + 2 * Q ^ 2 / A ^ 2 := by field_simp [hA.ne']

/-- $L^2$ mean-square Dirichlet-polynomial bound for the prime-factor-free exceptional part. -/
theorem integral_dyadicDirichletPoly_noPrimeFactor_le
    {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {X P Q T : ℝ} (hX : 1 ≤ X) (hQ : 0 ≤ Q) (hT : 0 ≤ T)
    (hA : 0 < ∑ p ∈ primesInRange P Q, (1 : ℝ) / (p : ℝ)) :
    (∫ t in (-T)..T,
        ‖dyadicDirichletPoly
          (fun n ↦ if hasPrimeFactorInRange P Q n then 0 else f n) X t‖ ^ 2) ≤
      16 * (2 * T / X + 4) *
        (4 / (∑ p ∈ primesInRange P Q, (1 : ℝ) / (p : ℝ)) +
          2 * Q ^ 2 / (X * (∑ p ∈ primesInRange P Q, (1 : ℝ) / (p : ℝ)) ^ 2)) := by
  set A : ℝ := ∑ p ∈ primesInRange P Q, (1 : ℝ) / (p : ℝ)
  set g : ℕ → ℂ := fun n ↦ if hasPrimeFactorInRange P Q n then 0 else f n
  set E := (Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊).filter (fun n : ℕ ↦ ¬ hasPrimeFactorInRange P Q n)
  have hmv := integral_dyadicDirichletPoly_norm_sq_le g hX (by linarith : -T ≤ T)
  have hsum_le : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, ‖g n‖ ^ 2 / (n : ℝ) ^ 2 ≤
      (E.card : ℝ) / X ^ 2 := by
    rw [show ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, ‖g n‖ ^ 2 / (n : ℝ) ^ 2 =
        ∑ n ∈ E, ‖f n‖ ^ 2 / (n : ℝ) ^ 2 by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [g]; split_ifs <;> simp]
    calc ∑ n ∈ E, ‖f n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ ∑ _n ∈ E, (1 / X ^ 2) := Finset.sum_le_sum fun n hn ↦ by
          have hgt : X < (n : ℝ) :=
            (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
          exact div_le_div₀ zero_le_one (by nlinarith [hf n, norm_nonneg (f n)])
            (sq_pos_of_pos (by linarith)) (pow_le_pow_left₀ (by linarith) hgt.le 2)
      _ = (E.card : ℝ) / X ^ 2 := by simp [div_eq_mul_inv]
  rw [show T - -T = 2 * T by ring] at hmv
  calc (∫ t in (-T)..T, ‖dyadicDirichletPoly g X t‖ ^ 2)
      ≤ 16 * (2 * T + 4 * X) * ((E.card : ℝ) / X ^ 2) :=
        le_trans hmv (mul_le_mul_of_nonneg_left hsum_le (by linarith))
    _ ≤ 16 * (2 * T + 4 * X) * ((4 * X / A + 2 * Q ^ 2 / A ^ 2) / X ^ 2) := by
        gcongr; exact card_noPrimeFactorInRange_le (by linarith) hQ hA
    _ = 16 * (2 * T / X + 4) * (4 / A + 2 * Q ^ 2 / (X * A ^ 2)) := by
        field_simp [(show X ≠ 0 by linarith), hA.ne']

/-! ### Ramaré Identity & Dyadic Bilinear Prime-Factorization Decomposition -/

/-- **Ramaré's identity** for a completely multiplicative arithmetic function `f`. -/
theorem ramare_identity_completelyMultiplicative
    (f : ArithmeticFunction ℂ) (hf : f.IsCompletelyMultiplicative)
    (Pset : Finset ℕ) (n : ℕ) (hn : 1 ≤ (Pset.filter (· ∣ n)).card) :
    f n = ∑ p ∈ Pset with p ∣ n, (f p * f (n / p)) / ((Pset.filter (· ∣ n)).card : ℂ) := by
  have hcard_ne : (((Pset.filter (· ∣ n)).card : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcongr : ∑ p ∈ Pset with p ∣ n, (f p * f (n / p)) / ((Pset.filter (· ∣ n)).card : ℂ) =
      ∑ _p ∈ Pset.filter (· ∣ n), f n / ((Pset.filter (· ∣ n)).card : ℂ) :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [← hf.map_mul, Nat.mul_div_cancel' (Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_ne]

/-- Exact Ramaré bilinear factorization of a dyadic Dirichlet polynomial restricted to
integers having a prime factor in `Pset`. -/
theorem dyadicDirichletPoly_ramare_eq
    (f : ArithmeticFunction ℂ) (hf : f.IsCompletelyMultiplicative)
    (Pset : Finset ℕ) (hPset : ∀ p ∈ Pset, p.Prime) (X t : ℝ) :
    ∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊).filter (fun n : ℕ ↦ ∃ p ∈ Pset, p ∣ n),
        f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
      ∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
        ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
          (f m / ((Pset.filter (· ∣ p * m)).card : ℂ)) *
            (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
  set S := (Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊).filter (fun n : ℕ ↦ ∃ p ∈ Pset, p ∣ n)
  have h1 : ∑ n ∈ S, f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
      ∑ n ∈ S, ∑ p ∈ Pset with p ∣ n,
        (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
          ((f (n / p) / ((Pset.filter (· ∣ n)).card : ℂ)) *
            ((n / p : ℕ) : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) :=
    Finset.sum_congr rfl fun n hn ↦ by
      obtain ⟨p₀, hp₀, hdvd₀⟩ := (Finset.mem_filter.mp hn).2
      rw [ramare_identity_completelyMultiplicative f hf Pset n
        (Finset.one_le_card.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hdvd₀⟩⟩), Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hdvd : p ∣ n := (Finset.mem_filter.mp hp).2
      have hnp : (n : ℂ) = ((p : ℝ) : ℂ) * (((n / p : ℕ) : ℝ) : ℂ) := by
        push_cast; exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hnp, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg (n / p))]
      simp only [Complex.ofReal_natCast]; ring
  rw [h1]
  have hswap :
      ∑ n ∈ S, ∑ p ∈ Pset with p ∣ n,
          (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            ((f (n / p) / ((Pset.filter (· ∣ n)).card : ℂ)) *
              ((n / p : ℕ) : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        ∑ p ∈ Pset, ∑ n ∈ S with p ∣ n,
          (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            ((f (n / p) / ((Pset.filter (· ∣ n)).card : ℂ)) *
              ((n / p : ℕ) : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  have hp_pos : 0 < p := (hPset p hp).pos
  refine Finset.sum_bij (fun n _ ↦ n / p) ?_ ?_ ?_ ?_
  · intro n hn; simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    have hpm : p * (n / p) = n := Nat.mul_div_cancel' hn.2
    exact Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp_pos).mpr (by linarith [hn.1.1.1]),
      (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith [hn.1.1.2])⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
      ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
  · intro m hm; simp only [Finset.mem_Ioc] at hm
    refine ⟨p * m, ?_, Nat.mul_div_cancel_left m hp_pos⟩
    simp only [S, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨⟨by linarith [(Nat.div_lt_iff_lt_mul hp_pos).mp hm.1],
      by linarith [(Nat.le_div_iff_mul_le hp_pos).mp hm.2]⟩,
      ⟨p, hp, dvd_mul_right p m⟩⟩, dvd_mul_right p m⟩
  · intro n hn; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]

private lemma sum_inv_sq_le_two_div {Pset : Finset ℕ} {P : ℝ} (hP : 1 ≤ P)
    (hgt : ∀ p ∈ Pset, P < (p : ℝ)) :
    ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / P := by
  by_cases hne : Pset.Nonempty
  · set a : ℕ := ⌊P⌋₊
    have ha1 : 1 ≤ a := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hP)
    set M : ℕ := Pset.sup id
    have hsub : Pset ⊆ Finset.Ioc a M := fun p hp ↦
      Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr (hgt p hp), Finset.le_sup (f := id) hp⟩
    have hle_aM : a ≤ M := by
      obtain ⟨p₀, hp₀⟩ := hne; have := Finset.mem_Ioc.mp (hsub hp₀); omega
    have htele : ∑ k ∈ Finset.Ioc a M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
      calc ∑ k ∈ Finset.Ioc a M, (1 : ℝ) / (k : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Ioc a M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
              rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
              have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
              have hkm_pos : (0 : ℝ) < (k : ℝ) - 1 := by
                have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
                linarith
              rw [show 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) by
                field_simp; ring]
              exact one_div_le_one_div_of_le (mul_pos hkm_pos hk_pos) (by nlinarith)
        _ = 1 / (a : ℝ) - 1 / (M : ℝ) := by
          have hI : Finset.Ioc a M = (Finset.range (M - a)).image (fun i ↦ a + 1 + i) := by
            ext k; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - (a + 1), by omega, by omega⟩,
              fun ⟨i, hi, heq⟩ ↦ by omega⟩
          rw [hI, Finset.sum_image (by intro i _ j _ h; dsimp only at h; omega)]
          have hrew : ∑ i ∈ Finset.range (M - a),
                (1 / (((a + 1 + i - 1 : ℕ) : ℝ)) - 1 / (((a + 1 + i : ℕ) : ℝ))) =
              ∑ i ∈ Finset.range (M - a),
                (1 / (((a + i : ℕ) : ℝ)) - 1 / (((a + (i + 1) : ℕ) : ℝ))) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [show a + 1 + i - 1 = a + i by omega, show a + 1 + i = a + (i + 1) by omega]
          rw [hrew, Finset.sum_range_sub' (fun i ↦ 1 / ((a + i : ℕ) : ℝ))]
          simp [Nat.add_sub_of_le hle_aM]
        _ ≤ 1 / (a : ℝ) := sub_le_self _ (by positivity)
    have ha_ge : P / 2 ≤ (a : ℝ) := by
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      linarith [Nat.lt_floor_add_one P]
    calc ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Ioc a M, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ ≤ 1 / (a : ℝ) := htele
      _ ≤ 1 / (P / 2) := one_div_le_one_div_of_le (by linarith) ha_ge
      _ = 2 / P := by field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [one_div, Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)

/-- Pointwise bound `≤ 4 / P` on the repeated-prime-factor error when decoupling
`ω_{Pset}(pm)` into `ω_{Pset}(m) + 1` in the Ramaré bilinear decomposition. -/
theorem norm_ramare_decouple_error_le
    (f : ArithmeticFunction ℂ) (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (Pset : Finset ℕ) (hPset : ∀ p ∈ Pset, p.Prime) {X P : ℝ} (hX : 1 ≤ X) (hP : 1 ≤ P)
    (hPset_gt : ∀ p ∈ Pset, P < (p : ℝ)) (t : ℝ) :
    ‖(∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
        ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
          (f m / ((Pset.filter (· ∣ p * m)).card : ℂ)) *
            (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) -
      (∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
        ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
          (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
            (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤
      4 / P := by
  have hnorm_cpow : ∀ (n : ℕ), 1 ≤ n →
      ‖(n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ = 1 / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
      show Complex.log (n : ℂ) = (Real.log n : ℂ) from (Complex.ofReal_log hn_pos.le).symm,
      show (Real.log n : ℂ) * (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        ((-Real.log n : ℝ) : ℂ) + ((-(Real.log n * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.exp_neg, Real.exp_log hn_pos, one_div]
  have hp_bound : ∀ p ∈ Pset,
      ‖(f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
        (∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
          (f m / ((Pset.filter (· ∣ p * m)).card : ℂ) -
           f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
            (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ≤
      2 / (p : ℝ) ^ 2 := fun p hp ↦ by
    have hp_pr : p.Prime := hPset p hp
    have hp_pos : 0 < p := hp_pr.pos
    have hfp : ‖f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ≤ 1 / (p : ℝ) := by
      rw [norm_mul, hnorm_cpow p hp_pr.one_lt.le]
      exact le_trans (mul_le_mul_of_nonneg_right (hf p) (by positivity)) (le_of_eq (one_mul _))
    set Mp := (Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p)).filter (p ∣ ·)
    have hinner_eq :
        ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
          (f m / ((Pset.filter (· ∣ p * m)).card : ℂ) -
           f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
            (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        ∑ m ∈ Mp, (f m / ((Pset.filter (· ∣ p * m)).card : ℂ) -
           f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
            (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hdvd
      · rfl
      · have hfilt : Pset.filter (· ∣ p * m) = insert p (Pset.filter (· ∣ m)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hq, hqpm⟩ ↦ ((hPset q hq).dvd_mul.mp hqpm).elim
            (fun hqp ↦ Or.inl ((Nat.prime_dvd_prime_iff_eq (hPset q hq) hp_pr).mp hqp))
            (fun hqm ↦ Or.inr ⟨hq, hqm⟩),
            fun hq ↦ hq.elim (fun hqp ↦ by rw [hqp]; exact ⟨hp, dvd_mul_right p m⟩)
              (fun ⟨hq, hqm⟩ ↦ ⟨hq, dvd_mul_of_dvd_right hqm p⟩)⟩
        rw [hfilt, Finset.card_insert_of_notMem (by simp [hdvd]), sub_self, zero_mul]
    rw [norm_mul, hinner_eq]
    have hM_card : (Mp.card : ℝ) ≤ 4 * X / (p : ℝ) ^ 2 := by
      have hinj : Mp.card ≤ (Finset.Icc 1 (⌊4 * X⌋₊ / p ^ 2)).card :=
        Finset.card_le_card_of_injOn (fun m ↦ m / p) (fun m hm ↦ by
          have hm' := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
          have hm_ioc := Finset.mem_Ioc.mp hm'.1
          have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm_ioc.1
          have hq1 : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm_pos hm'.2) hp_pos
          have hq2 : m / p ≤ ⌊4 * X⌋₊ / p ^ 2 := by
            rw [Nat.le_div_iff_mul_le (pow_pos hp_pos 2)]
            have h1 := (Nat.le_div_iff_mul_le hp_pos).mp hm_ioc.2
            have h2 : (m / p) * p ^ 2 = m * p := by
              calc (m / p) * p ^ 2 = (p * (m / p)) * p := by ring
                _ = m * p := by rw [Nat.mul_div_cancel' hm'.2]
            linarith
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq1, hq2⟩))
        (fun m₁ hm₁ m₂ hm₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
          dsimp only at heq
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq])
      have hdiv_le : ((⌊4 * X⌋₊ / p ^ 2 : ℕ) : ℝ) ≤ (⌊4 * X⌋₊ : ℝ) / (p : ℝ) ^ 2 := by
        have := Nat.cast_div_le (m := ⌊4 * X⌋₊) (n := p ^ 2) (α := ℝ)
        push_cast at this; exact this
      calc (Mp.card : ℝ) ≤ ((Finset.Icc 1 (⌊4 * X⌋₊ / p ^ 2)).card : ℝ) := by
            exact_mod_cast hinj
        _ = ((⌊4 * X⌋₊ / p ^ 2 : ℕ) : ℝ) := by simp
        _ ≤ (⌊4 * X⌋₊ : ℝ) / (p : ℝ) ^ 2 := hdiv_le
        _ ≤ 4 * X / (p : ℝ) ^ 2 := by gcongr; exact Nat.floor_le (by linarith)
    have hinner_le :
        ‖∑ m ∈ Mp, (f m / ((Pset.filter (· ∣ p * m)).card : ℂ) -
          f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
            (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))‖ ≤
        2 / (p : ℝ) := by
      calc ‖∑ m ∈ Mp, _‖ ≤ ∑ m ∈ Mp, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Mp, ((1 / 2 : ℝ) * ((p : ℝ) / X)) := Finset.sum_le_sum fun m hm ↦ by
          simp only [Mp, Finset.mem_filter, Finset.mem_Ioc] at hm
          have hm1 : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hm.1.1)
          have hpm_gt : X < (p : ℝ) * (m : ℝ) := by
            have h1 : ⌊X⌋₊ < p * m := by
              have hdiv := (Nat.div_lt_iff_lt_mul hp_pos).mp hm.1.1
              rw [mul_comm] at hdiv; exact hdiv
            have h2 := (Nat.floor_lt (by linarith : 0 ≤ X)).mp h1
            push_cast at h2; exact h2
          have hω_eq : (Pset.filter (· ∣ p * m)).card = (Pset.filter (· ∣ m)).card := by
            congr 1; ext q; simp only [Finset.mem_filter]
            refine and_congr_right fun hq ↦ ⟨fun hd ↦ ?_, fun hd ↦ dvd_mul_of_dvd_right hd p⟩
            rcases (hPset q hq).dvd_mul.mp hd with hqp | hqm
            · rw [(Nat.prime_dvd_prime_iff_eq (hPset q hq) hp_pr).mp hqp]; exact hm.2
            · exact hqm
          set k : ℕ := (Pset.filter (· ∣ m)).card
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hm.2⟩⟩
          have hcoeff : ‖f m / (k : ℂ) - f m / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / 2 := by
            have hsub_nn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by push_cast; linarith))
            rw [show f m / (k : ℂ) - f m / ((k + 1 : ℕ) : ℂ) =
                f m * ((1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg hsub_nn]
            have hdiff_k : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
              rw [show 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by
                push_cast; field_simp; ring]
              exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
            exact le_trans (mul_le_mul (hf m) hdiff_k hsub_nn zero_le_one)
              (le_of_eq (one_mul _))
          rw [norm_mul, hω_eq, hnorm_cpow m hm1]
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          have hdiv_le : 1 / (m : ℝ) ≤ (p : ℝ) / X :=
            (div_le_div_iff₀ hm_pos (by linarith)).mpr (by linarith)
          exact mul_le_mul hcoeff hdiv_le (by positivity) (by norm_num)
        _ = (Mp.card : ℝ) * ((1 / 2) * ((p : ℝ) / X)) := by simp
        _ ≤ (4 * X / (p : ℝ) ^ 2) * ((1 / 2) * ((p : ℝ) / X)) := by gcongr
        _ = 2 / (p : ℝ) := by
          field_simp [Nat.cast_ne_zero.mpr hp_pos.ne', (show X ≠ 0 by linarith)]; ring
    calc ‖_‖ * ‖_‖ ≤ (1 / (p : ℝ)) * (2 / (p : ℝ)) :=
          mul_le_mul hfp hinner_le (norm_nonneg _) (by positivity)
      _ = 2 / (p : ℝ) ^ 2 := by ring
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ p ∈ Pset, _‖ ≤ ∑ p ∈ Pset, ‖(f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
        (∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
          (f m / ((Pset.filter (· ∣ p * m)).card : ℂ) -
           f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
            (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ :=
      le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by
        congr 1; rw [← mul_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)))
    _ ≤ ∑ p ∈ Pset, 2 / (p : ℝ) ^ 2 := Finset.sum_le_sum hp_bound
    _ = 2 * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * (2 / P) := by gcongr; exact sum_inv_sq_le_two_div hP hPset_gt
    _ = 4 / P := by ring

/-! ### Small-Values Bilinear Mean-Square Bound & High-Moment Large-Values Bound -/

/-- **Matomäki–Radziwiłł small-values bilinear mean-square bound**. -/
theorem integral_bilinear_primePoly_smallValues_le {ι : Type*} (J : Finset ι)
    (P : ι → ℝ → ℂ) (M : ι → ℕ) (b : ι → ℕ → ℂ) (η w : ι → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hP_meas : ∀ j ∈ J, Measurable (P j))
    (hw : ∀ j ∈ J, 0 < w j) :
    (∫ t in {t ∈ Set.Icc (-T) T | ∀ j ∈ J, ‖P j t‖ ≤ η j},
        ‖∑ j ∈ J, P j t * LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ^ 2) ≤
      16 * (∑ j ∈ J, (w j)⁻¹) *
        ∑ j ∈ J, w j * η j ^ 2 * (2 * T + (M j : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (M j), ‖b j m‖ ^ 2 := by
  set 𝒯 : Set ℝ := {t ∈ Set.Icc (-T) T | ∀ j ∈ J, ‖P j t‖ ≤ η j}
  have h𝒯_sub : 𝒯 ⊆ Set.Icc (-T) T := fun _ ht ↦ ht.1
  have h𝒯_meas : MeasurableSet 𝒯 := by
    rw [show 𝒯 = Set.Icc (-T) T ∩ ⋂ j ∈ J, {t : ℝ | ‖P j t‖ ≤ η j} by ext t; simp [𝒯]]
    exact measurableSet_Icc.inter (Finset.measurableSet_biInter J fun j hj ↦
      measurableSet_le (hP_meas j hj).norm measurable_const)
  have hQ_int : ∀ j ∈ J,
      IntegrableOn (fun t ↦ ‖LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ^ 2)
        (Set.Icc (-T) T) volume := fun _ _ ↦
    ((LargeSieve.continuous_dirichletPoly _ _).norm.pow 2).continuousOn.integrableOn_compact
      isCompact_Icc
  have hw_inv_nn : 0 ≤ ∑ j ∈ J, (w j)⁻¹ :=
    Finset.sum_nonneg fun k hk ↦ inv_nonneg.mpr (hw k hk).le
  have hpw : ∀ t ∈ 𝒯,
      ‖∑ j ∈ J, P j t * LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ^ 2 ≤
        (∑ j ∈ J, (w j)⁻¹) * ∑ j ∈ J, w j * η j ^ 2 *
          ‖LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ^ 2 := fun t ht ↦ by
    have htri : ‖∑ j ∈ J, P j t * LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ≤
        ∑ j ∈ J, (Real.sqrt (w j))⁻¹ * (Real.sqrt (w j) * (‖P j t‖ *
          ‖LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖)) :=
      le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun j hj ↦ by
        rw [norm_mul, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw j hj)).ne', one_mul]))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq J (fun j ↦ (Real.sqrt (w j))⁻¹)
      (fun j ↦ Real.sqrt (w j) * (‖P j t‖ *
        ‖LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖))
    have hsum1 : ∑ j ∈ J, ((Real.sqrt (w j))⁻¹) ^ 2 = ∑ j ∈ J, (w j)⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ by rw [inv_pow, Real.sq_sqrt (hw j hj).le]
    have hsq1 : ‖∑ j ∈ J, P j t * LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ^ 2 ≤
        (∑ j ∈ J, (w j)⁻¹) * ∑ j ∈ J, (Real.sqrt (w j) * (‖P j t‖ *
          ‖LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖)) ^ 2 := by
      rw [← hsum1]; exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
    refine le_trans hsq1 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) hw_inv_nn)
    rw [mul_pow, Real.sq_sqrt (hw j hj).le, mul_pow, mul_assoc]
    have hP_le : ‖P j t‖ ^ 2 ≤ η j ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ht.2 j hj) 2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP_le (sq_nonneg _)) (hw j hj).le
  have hrhs_int : IntegrableOn (fun t ↦ (∑ j ∈ J, (w j)⁻¹) *
      ∑ j ∈ J, w j * η j ^ 2 * ‖LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ^ 2)
      𝒯 volume :=
    (integrable_finsetSum J fun j hj ↦ ((hQ_int j hj).mono_set h𝒯_sub).const_mul _).const_mul _
  have hlhs_int : IntegrableOn
      (fun t ↦ ‖∑ j ∈ J, P j t * LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ^ 2)
      𝒯 volume :=
    Integrable.mono' hrhs_int
      (((Finset.measurable_sum J fun j hj ↦
        (hP_meas j hj).mul (LargeSieve.continuous_dirichletPoly _ _).measurable).norm.pow_const
          2).aestronglyMeasurable.restrict)
      (by filter_upwards [ae_restrict_mem h𝒯_meas] with t ht
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw t ht)
  calc (∫ t in 𝒯, ‖∑ j ∈ J, P j t * LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ^ 2)
      ≤ ∫ t in 𝒯, (∑ j ∈ J, (w j)⁻¹) * ∑ j ∈ J, w j * η j ^ 2 *
          ‖LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ^ 2 :=
        setIntegral_mono_on hlhs_int hrhs_int h𝒯_meas hpw
    _ = (∑ j ∈ J, (w j)⁻¹) * ∑ j ∈ J, w j * η j ^ 2 *
          ∫ t in 𝒯, ‖LargeSieve.dirichletPoly (Finset.Icc 1 (M j)) (b j) t‖ ^ 2 := by
      rw [integral_const_mul,
        integral_finsetSum J (fun j hj ↦ ((hQ_int j hj).mono_set h𝒯_sub).const_mul _)]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    _ ≤ (∑ j ∈ J, (w j)⁻¹) * ∑ j ∈ J, w j * η j ^ 2 *
          (16 * (2 * T + (M j : ℝ)) * ∑ m ∈ Finset.Icc 1 (M j), ‖b j m‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw j hj).le (sq_nonneg _))) hw_inv_nn
      have hle_Icc := setIntegral_mono_set (hQ_int j hj)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall h𝒯_sub)
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at hle_Icc
      have hmv := integral_dirichletPoly_Icc_norm_sq_le (M j) (b j) (by linarith : -T ≤ T)
      rw [show T - -T = 2 * T by ring] at hmv
      exact le_trans hle_Icc hmv
    _ = 16 * (∑ j ∈ J, (w j)⁻¹) * ∑ j ∈ J, w j * η j ^ 2 * (2 * T + (M j : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (M j), ‖b j m‖ ^ 2 := by
      have h16 : ∑ j ∈ J, w j * η j ^ 2 *
          (16 * (2 * T + (M j : ℝ)) * ∑ m ∈ Finset.Icc 1 (M j), ‖b j m‖ ^ 2) =
          16 * ∑ j ∈ J, w j * η j ^ 2 * (2 * T + (M j : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (M j), ‖b j m‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h16]; ring

/-- Prime Dirichlet polynomial `P_S(t) = ∑_{p ∈ S} f(p) p^{-1 - it}`. -/
def primeDirichletPoly (S : Finset ℕ) (f : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ S, f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))

theorem primeDirichletPoly_def (S : Finset ℕ) (f : ℕ → ℂ) (t : ℝ) :
    primeDirichletPoly S f t =
      ∑ p ∈ S, f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by rfl

@[simp]
theorem primeDirichletPoly_empty (f : ℕ → ℂ) (t : ℝ) :
    primeDirichletPoly ∅ f t = 0 := by simp [primeDirichletPoly_def]

private lemma continuous_primeDirichletPoly (S : Finset ℕ) (f : ℕ → ℂ)
    (hS : ∀ p ∈ S, 1 ≤ p) : Continuous (primeDirichletPoly S f) := by
  rw [show primeDirichletPoly S f = fun t : ℝ ↦
      ∑ p ∈ S, f p * Complex.exp (Complex.log (p : ℂ) * (-(1 : ℂ) - Complex.I * (t : ℂ))) from
    funext fun t ↦ by
      rw [primeDirichletPoly_def]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := hS p hp; omega))]]
  exact continuous_finsetSum S fun _ _ ↦ by fun_prop

private lemma exists_perm_comp_eq_of_map_eq :
    ∀ {r : ℕ} {α : Type*} (v w : Fin r → α),
      Finset.univ.val.map v = Finset.univ.val.map w → ∃ σ : Equiv.Perm (Fin r), v = w ∘ σ
  | 0, _, _, _, _ => ⟨Equiv.refl _, funext fun i ↦ Fin.elim0 i⟩
  | r + 1, α, v, w, h => by
    have hmem : v 0 ∈ Finset.univ.val.map w := by
      rw [← h]
      exact Multiset.mem_map.mpr ⟨(0 : Fin (r + 1)), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
    let w' : Fin (r + 1) → α := w ∘ Equiv.swap 0 j
    have hw'0 : w' 0 = v 0 := by simp [w', hj]
    have hmap_w' : Finset.univ.val.map w' = Finset.univ.val.map w := by
      have hbi : (Finset.univ : Finset (Fin (r + 1))).val.map (Equiv.swap 0 j) =
          (Finset.univ : Finset (Fin (r + 1))).val := by
        have h1 := congrArg Finset.val (Finset.map_univ_equiv (Equiv.swap (0 : Fin (r + 1)) j))
        simp only [Finset.map_val] at h1; exact h1
      change Finset.univ.val.map (w ∘ Equiv.swap 0 j) = Finset.univ.val.map w
      rw [← Multiset.map_map, hbi]
    have hsplit : ∀ (u : Fin (r + 1) → α),
        Finset.univ.val.map u = u 0 ::ₘ Finset.univ.val.map (u ∘ Fin.succ) := fun u ↦ by
      have huniv : (Finset.univ : Finset (Fin (r + 1))) =
          insert 0 (Finset.univ.map ⟨Fin.succ, Fin.succ_injective r⟩) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk, true_and, true_iff]
        exact Fin.cases (Or.inl rfl) (fun k ↦ Or.inr ⟨k, rfl⟩) i
      have hval : (Finset.univ : Finset (Fin (r + 1))).val =
          (0 : Fin (r + 1)) ::ₘ (Finset.univ.map ⟨Fin.succ, Fin.succ_injective r⟩).val := by
        conv_lhs => rw [huniv]; exact Finset.insert_val_of_notMem (by simp [Fin.succ_ne_zero])
      rw [hval, Multiset.map_cons, Finset.map_val, Multiset.map_map]; rfl
    have htail : Finset.univ.val.map (v ∘ Fin.succ) = Finset.univ.val.map (w' ∘ Fin.succ) := by
      have h1 : Finset.univ.val.map v = Finset.univ.val.map w' := h.trans hmap_w'.symm
      rw [hsplit v, hsplit w', hw'0] at h1; simpa using h1
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_map_eq (v ∘ Fin.succ) (w' ∘ Fin.succ) htail
    let τ' : Equiv.Perm (Fin (r + 1)) :=
      { toFun := Fin.cases 0 (fun k ↦ (τ k).succ)
        invFun := Fin.cases 0 (fun k ↦ (τ.symm k).succ)
        left_inv := fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i
        right_inv := fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i }
    refine ⟨τ'.trans (Equiv.swap 0 j), funext fun i ↦ ?_⟩
    exact Fin.cases (by change v 0 = w ((Equiv.swap 0 j) (τ' 0)); simp [τ', hj])
      (fun k ↦ by
        change (v ∘ Fin.succ) k = w ((Equiv.swap 0 j) (τ' k.succ))
        rw [hτ]; simp [τ', w']) i

private lemma card_prime_tuple_prod_eq_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r n : ℕ) :
    ((Fintype.piFinset (fun _ : Fin r ↦ S)).filter
      (fun v ↦ ∏ i : Fin r, v i = n)).card ≤ r.factorial := by
  set U := (Fintype.piFinset (fun _ : Fin r ↦ S)).filter (fun v ↦ ∏ i : Fin r, v i = n)
  by_cases hne : U.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hsub : U ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin r) ↦ v₀ ∘ σ) := fun v hv ↦ by
      have hperm : ∀ u ∈ U, (List.ofFn u).Perm n.primeFactorsList := fun u hu ↦ by
        simp only [U, Finset.mem_filter, Fintype.mem_piFinset] at hu
        exact Nat.primeFactorsList_unique (by rw [List.prod_ofFn]; exact hu.2)
          fun p hp ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hS _ (hu.1 i)
      have hms : Finset.univ.val.map v = Finset.univ.val.map v₀ := by
        have hlist : ∀ u : Fin r → ℕ, (List.ofFn u : Multiset ℕ) = Finset.univ.val.map u :=
          fun u ↦ by rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl
        rw [← hlist v, ← hlist v₀]
        exact Quotient.sound ((hperm v hv).trans (hperm v₀ hv₀).symm)
      obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_map_eq v v₀ hms
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ.symm⟩
    calc U.card ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin r) ↦ v₀ ∘ σ)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin r))).card := Finset.card_image_le
      _ = r.factorial := by simp [Fintype.card_perm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- **Matomäki–Radziwiłł high-moment large-values measure bound**. -/
theorem measureReal_primeDirichletPoly_largeValues_le
    (S : Finset ℕ) (f : ℕ → ℂ) (R r : ℕ) {η T : ℝ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_sub : S ⊆ Finset.Ioc R (2 * R))
    (hf : ∀ p ∈ S, ‖f p‖ ≤ 1) (hη : 0 < η) (hT : 0 < T) :
    volume.real {t ∈ Set.Icc (-T) T | η < ‖primeDirichletPoly S f t‖} ≤
      16 * η ^ (-(2 * r : ℤ)) * (2 * T + (((2 * R) ^ r : ℕ) : ℝ)) *
        (r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by
  set N : ℕ := (2 * R) ^ r
  set U := Fintype.piFinset (fun _ : Fin r ↦ S)
  set c : ℕ → ℂ := fun n ↦
    ∑ v ∈ U.filter (fun v ↦ ∏ i : Fin r, v i = n), ∏ i : Fin r, (f (v i) / (v i : ℂ))
  have hprod_mem : ∀ v ∈ U, ∏ i : Fin r, v i ∈ Finset.Icc 1 N := fun v hv ↦ by
    have hvS : ∀ i : Fin r, v i ∈ S := Fintype.mem_piFinset.mp hv
    exact Finset.mem_Icc.mpr ⟨Finset.one_le_prod fun i _ ↦ (hS_prime _ (hvS i)).one_lt.le,
      le_trans (Finset.prod_le_prod fun i _ ↦ (Finset.mem_Ioc.mp (hS_sub (hvS i))).2)
        (by simp [N])⟩
  have hpow_eq : ∀ t : ℝ,
      (primeDirichletPoly S f t) ^ r = LargeSieve.dirichletPoly (Finset.Icc 1 N) c t := fun t ↦ by
    rw [primeDirichletPoly_def, Finset.sum_pow',
      LargeSieve.dirichletPoly_eq_sum_cpow (fun n hn ↦ (Finset.mem_Icc.mp hn).1),
      ← Finset.sum_fiberwise_of_maps_to (s := U) (t := Finset.Icc 1 N)
        (g := fun v : Fin r → ℕ ↦ ∏ i : Fin r, v i) hprod_mem]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvS : ∀ i : Fin r, v i ∈ S := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1
    have hfactor : ∀ i : Fin r, f (v i) * (v i : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
        (f (v i) / (v i : ℂ)) * (v i : ℂ) ^ (-Complex.I * (t : ℂ)) := fun i ↦ by
      have hne : (v i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_prime _ (hvS i)).ne_zero
      rw [show -(1 : ℂ) - Complex.I * (t : ℂ) = -(1 : ℂ) + (-Complex.I * (t : ℂ)) by ring,
        Complex.cpow_add _ _ hne, Complex.cpow_neg_one, div_eq_mul_inv]; ring
    simp_rw [hfactor, Finset.prod_mul_distrib]; congr 1; rw [← (Finset.mem_filter.mp hv).2]
    have hcpow_prod : ∀ (s : Finset (Fin r)),
        ∏ i ∈ s, (v i : ℂ) ^ (-Complex.I * (t : ℂ)) =
          ((∏ i ∈ s, v i : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ)) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul]
        simpa using (Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (v a))
          (Nat.cast_nonneg (∏ i ∈ s, v i)) (-Complex.I * (t : ℂ))).symm
    exact hcpow_prod Finset.univ
  have hc_sq : ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 ≤
      (r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by
    calc ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, (r.factorial : ℝ) *
            ∑ v ∈ U.filter (fun v ↦ ∏ i : Fin r, v i = n),
              ∏ i : Fin r, ((1 : ℝ) / (v i : ℝ) ^ 2) := Finset.sum_le_sum fun n _ ↦ by
          set Un := U.filter (fun v ↦ ∏ i : Fin r, v i = n)
          have hcard_le : (Un.card : ℝ) ≤ (r.factorial : ℝ) := by
            exact_mod_cast card_prime_tuple_prod_eq_le S hS_prime r n
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Un (fun _ ↦ (1 : ℝ))
            (fun v ↦ ‖∏ i : Fin r, (f (v i) / (v i : ℂ))‖)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
          calc ‖c n‖ ^ 2 ≤ (∑ v ∈ Un, ‖∏ i : Fin r, (f (v i) / (v i : ℂ))‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ ≤ (Un.card : ℝ) * ∑ v ∈ Un, ‖∏ i : Fin r, (f (v i) / (v i : ℂ))‖ ^ 2 := hcs
            _ ≤ (r.factorial : ℝ) * ∑ v ∈ Un, ∏ i : Fin r, ((1 : ℝ) / (v i : ℝ) ^ 2) := by
              refine mul_le_mul hcard_le (Finset.sum_le_sum fun v hv ↦ ?_)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
              rw [norm_prod, ← Finset.prod_pow]
              gcongr with i
              have hvi : v i ∈ S := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 i
              rw [norm_div, Complex.norm_natCast, div_pow]
              exact div_le_div_of_nonneg_right
                (by nlinarith [hf _ hvi, norm_nonneg (f (v i))]) (sq_nonneg _)
      _ = (r.factorial : ℝ) * ∑ v ∈ U, ∏ i : Fin r, ((1 : ℝ) / (v i : ℝ) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hprod_mem]
      _ = (r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by
        rw [← Finset.sum_pow' S (fun p ↦ (1 : ℝ) / (p : ℝ) ^ 2) r]
  have hmoment : (∫ t in (-T)..T, ‖primeDirichletPoly S f t‖ ^ (2 * r)) ≤
      16 * (2 * T + (N : ℝ)) * (r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by
    simp_rw [show ∀ t : ℝ, ‖primeDirichletPoly S f t‖ ^ (2 * r) =
        ‖LargeSieve.dirichletPoly (Finset.Icc 1 N) c t‖ ^ 2 from fun t ↦ by
      rw [← hpow_eq t, norm_pow, ← pow_mul, mul_comm r 2]]
    have hmv := integral_dirichletPoly_Icc_norm_sq_le N c (by linarith : -T ≤ T)
    rw [show T - -T = 2 * T by ring] at hmv
    calc _ ≤ 16 * (2 * T + (N : ℝ)) *
          ((r.factorial : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r) :=
          le_trans hmv (mul_le_mul_of_nonneg_left hc_sq (by positivity))
      _ = _ := by ring
  set E : Set ℝ := {t ∈ Set.Icc (-T) T | η < ‖primeDirichletPoly S f t‖}
  have hE_sub : E ⊆ Set.Icc (-T) T := fun _ ht ↦ ht.1
  have hcont := continuous_primeDirichletPoly S f (fun p hp ↦ (hS_prime p hp).one_lt.le)
  have hE_meas : MeasurableSet E :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hcont.measurable.norm)
  have hint_Icc : IntegrableOn (fun t ↦ ‖primeDirichletPoly S f t‖ ^ (2 * r))
      (Set.Icc (-T) T) volume :=
    (hcont.norm.pow (2 * r)).continuousOn.integrableOn_compact isCompact_Icc
  have hcheb :
      η ^ (2 * r) * volume.real E ≤ ∫ t in (-T)..T, ‖primeDirichletPoly S f t‖ ^ (2 * r) := by
    rw [show η ^ (2 * r) * volume.real E = ∫ _t in E, η ^ (2 * r) by
        rw [setIntegral_const, smul_eq_mul, mul_comm],
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact le_trans (setIntegral_mono_on
        (integrableOn_const
          (hs := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hE_sub)))
        (hint_Icc.mono_set hE_sub) hE_meas fun _ ht ↦ pow_le_pow_left₀ hη.le ht.2.le (2 * r))
      (setIntegral_mono_set hint_Icc
        (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) _)
        (Filter.Eventually.of_forall hE_sub))
  have hηpow : (0 : ℝ) < η ^ (2 * r) := pow_pos hη (2 * r)
  rw [zpow_neg, show (2 * r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  calc volume.real E = (η ^ (2 * r))⁻¹ * (η ^ (2 * r) * volume.real E) := by
        field_simp [hηpow.ne']
    _ ≤ (η ^ (2 * r))⁻¹ * (16 * (2 * T + (N : ℝ)) * (r.factorial : ℝ) *
          (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r) :=
      mul_le_mul_of_nonneg_left (le_trans hcheb hmoment) (inv_nonneg.mpr hηpow.le)
    _ = 16 * (η ^ (2 * r))⁻¹ * (2 * T + (N : ℝ)) * (r.factorial : ℝ) *
          (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by ring

end Pretentious
