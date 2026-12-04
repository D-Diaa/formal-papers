/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Ideal
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.VonMangoldt

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Psi
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Quantitative One-Line Truncated Perron Formula and Rectangular Contour Shifts

This module establishes quantitative one-line truncated Perron bounds for ideal arithmetic
functions dominated by the ideal von Mangoldt function $\Lambda_K$, together with rectangular
contour-shift identities across one or two simple poles and explicit side-integral estimates.

## Main declarations

- `TauCeti.LFunctions.norm_normCoeff_vonMangoldt_le_finrank_mul_natVonMangoldt`,
  `TauCeti.LFunctions.norm_normCoeff_vonMangoldt_le`,
  `TauCeti.LFunctions.norm_normCoeff_le_finrank_mul_natVonMangoldt`,
  `TauCeti.LFunctions.sum_normCoeff_vonMangoldt_div_rpow_le`: fiber and pole bounds for the
  norm-regrouped ideal von Mangoldt function.
- `TauCeti.LFunctions.exists_perron_oneLine_error_nonint`,
  `TauCeti.LFunctions.exists_perron_oneLine_error_natCast_step`,
  `TauCeti.LFunctions.exists_perron_oneLine_error_natCast`,
  `TauCeti.LFunctions.exists_perron_oneLine_error_all`: quantitative truncated Perron error bounds
  on $\mathrm{Re}(s) = 1$.
- `TauCeti.LFunctions.perronRectVerticalIntegral`,
  `TauCeti.LFunctions.perronRectHorizontalIntegral`,
  `TauCeti.LFunctions.perron_rect_shift_one_pole`,
  `TauCeti.LFunctions.perron_rect_shift_two_poles`: rectangular contour integrals and shifts.
- `TauCeti.LFunctions.norm_perronRectVerticalIntegral_neg_le`,
  `TauCeti.LFunctions.norm_perronRectHorizontalIntegral_le`: contour side bounds.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set Topology
open scoped BigOperators nonZeroDivisors NumberField Real

namespace TauCeti.LFunctions

section NumberFieldPerron

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Number-Field Ideal von Mangoldt Fiber Bounds -/

/-- **Ideal von Mangoldt fiber bound.** For every `n : ℕ`, the norm-regrouped ideal von Mangoldt
coefficient of `K` satisfies `‖normCoeff K Λ_K n‖ ≤ [K : ℚ] * ArithmeticFunction.vonMangoldt n`. -/
theorem norm_normCoeff_vonMangoldt_le_finrank_mul_natVonMangoldt (n : ℕ) :
    ‖TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n‖ ≤
      (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  classical
  rw [TauCeti.normCoeff_vonMangoldt, Complex.norm_real,
    Real.norm_of_nonneg (TauCeti.primeVonMangoldtCoeff_nonneg _ _)]
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hFact : Fact p.Prime := ⟨hp⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
    have hspan_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int).isMaximal hp0
    set F := (TauCeti.normFiber K (p ^ k)).filter (fun I ↦ IsPrimePow I.1)
    set S := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
    let φ : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K) := fun I ↦
      if h : IsPrimePow I.1 then (TauCeti.primePowerBase ⟨I, h⟩).asIdeal else ⊥
    have hsum_F : TauCeti.primeVonMangoldtCoeff K Set.univ (p ^ k) =
        ∑ I ∈ F, TauCeti.primeVonMangoldtWeight K Set.univ I := by
      rw [TauCeti.primeVonMangoldtCoeff_apply]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun I hI hIF ↦ ?_).symm
      exact TauCeti.primeVonMangoldtWeight_eq_zero_of_not_isPrimePow
        fun h ↦ hIF (Finset.mem_filter.mpr ⟨hI, h⟩)
    have hF_prop : ∀ I ∈ F, ∃ hI : IsPrimePow I.1,
        TauCeti.rationalPrimeBelow (TauCeti.primePowerBase ⟨I, hI⟩) = p ∧
        φ I = (TauCeti.primePowerBase ⟨I, hI⟩).asIdeal ∧ φ I ∈ S ∧
        TauCeti.primeVonMangoldtWeight K Set.univ I =
          (((φ I).inertiaDeg ℤ : ℕ) : ℝ) * Real.log p := by
      intro I hI
      obtain ⟨hnorm, hpp⟩ := Finset.mem_filter.mp hI
      rw [TauCeti.mem_normFiber] at hnorm
      let A : TauCeti.IdealPrimePower K := ⟨I, hpp⟩
      let v := TauCeti.primePowerBase A
      have hv_prime : v.asIdeal.IsPrime := v.isPrime
      have hpow_eq : TauCeti.rationalPrimeBelow v ^
          (v.asIdeal.inertiaDeg ℤ * TauCeti.primePowerExponent A) = p ^ k := by
        rw [pow_mul, ← TauCeti.absNorm_eq_rationalPrimeBelow_pow v,
          ← TauCeti.absNorm_eq_absNorm_primePowerBase_pow A]
        exact hnorm
      have hexp_pos : 0 < v.asIdeal.inertiaDeg ℤ * TauCeti.primePowerExponent A :=
        Nat.mul_pos (Ideal.inertiaDeg_pos v.asIdeal ℤ) (TauCeti.primePowerExponent_pos A)
      have hrp : TauCeti.rationalPrimeBelow v = p :=
        (Nat.prime_dvd_prime_iff_eq (TauCeti.prime_rationalPrimeBelow v) hp).mp
          ((TauCeti.prime_rationalPrimeBelow v).dvd_of_dvd_pow
            (hpow_eq ▸ dvd_pow_self _ hexp_pos.ne'))
      have hφ_eq : φ I = v.asIdeal := dite_eq_left hpp
      have hmemS : φ I ∈ S := by
        rw [hφ_eq, IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)]
        exact ⟨v.isPrime, ⟨by rw [TauCeti.under_eq_span_rationalPrimeBelow v, hrp]⟩⟩
      have hwt : TauCeti.primeVonMangoldtWeight K Set.univ I =
          (((φ I).inertiaDeg ℤ : ℕ) : ℝ) * Real.log p := by
        rw [TauCeti.primeVonMangoldtWeight_univ]
        change ((TauCeti.IdealArithmeticFunction.vonMangoldt :
          TauCeti.IdealArithmeticFunction K) (A : (Ideal (𝓞 K))⁰)).re = _
        rw [TauCeti.IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow
          (TauCeti.prime_primePowerBase A) (TauCeti.primePowerExponent_pos A)
          (TauCeti.primePowerBase_pow_primePowerExponent A), Complex.ofReal_re, hφ_eq,
          TauCeti.absNorm_eq_rationalPrimeBelow_pow v, hrp, Nat.cast_pow, Real.log_pow]
      exact ⟨hpp, hrp, hφ_eq, hmemS, hwt⟩
    have hInj : Set.InjOn φ F := by
      intro I₁ hI₁ I₂ hI₂ hφ
      obtain ⟨h₁, hrp₁, hφ₁, -, -⟩ := hF_prop I₁ hI₁
      obtain ⟨h₂, -, hφ₂, -, -⟩ := hF_prop I₂ hI₂
      let A₁ : TauCeti.IdealPrimePower K := ⟨I₁, h₁⟩
      let A₂ : TauCeti.IdealPrimePower K := ⟨I₂, h₂⟩
      have hbase : TauCeti.primePowerBase A₁ = TauCeti.primePowerBase A₂ :=
        HeightOneSpectrum.ext (hφ₁.symm.trans (hφ.trans hφ₂))
      have hv_prime : (TauCeti.primePowerBase A₁).asIdeal.IsPrime :=
        (TauCeti.primePowerBase A₁).isPrime
      have hpeq : p ^ ((TauCeti.primePowerBase A₁).asIdeal.inertiaDeg ℤ *
          TauCeti.primePowerExponent A₁) =
          p ^ ((TauCeti.primePowerBase A₁).asIdeal.inertiaDeg ℤ *
            TauCeti.primePowerExponent A₂) := by
        rw [pow_mul, pow_mul, ← hrp₁, ← TauCeti.absNorm_eq_rationalPrimeBelow_pow,
          ← TauCeti.absNorm_eq_absNorm_primePowerBase_pow A₁,
          (TauCeti.mem_normFiber K).mp (Finset.mem_filter.mp hI₁).1,
          ← (TauCeti.mem_normFiber K).mp (Finset.mem_filter.mp hI₂).1,
          TauCeti.absNorm_eq_absNorm_primePowerBase_pow A₂, ← hbase,
          TauCeti.absNorm_eq_rationalPrimeBelow_pow, hrp₁]
      have hexp : TauCeti.primePowerExponent A₁ = TauCeti.primePowerExponent A₂ :=
        Nat.eq_of_mul_eq_mul_left (Ideal.inertiaDeg_pos _ ℤ)
          (Nat.pow_right_injective hp.two_le hpeq)
      exact congrArg Subtype.val (TauCeti.idealPrimePower_eq_of_base_eq_of_exponent_eq hbase hexp)
    have hsum_deg : ∑ q ∈ S, q.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
      let e : {q : Ideal (𝓞 K) // q ∈ S} ≃ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
        Equiv.subtypeEquivRight fun q ↦ by
          rw [← Finset.mem_coe, IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K)]
      calc ∑ q ∈ S, q.inertiaDeg ℤ
          = ∑ q : {q : Ideal (𝓞 K) // q ∈ S}, q.1.inertiaDeg ℤ := (Finset.sum_coe_sort S _).symm
        _ = ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.inertiaDeg ℤ :=
              Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        _ ≤ ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
              q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ :=
              Finset.sum_le_sum fun q _ ↦ Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos ℤ q.1)
        _ = Module.finrank ℤ (𝓞 K) :=
              Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
        _ = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
    calc TauCeti.primeVonMangoldtCoeff K Set.univ (p ^ k)
        = ∑ I ∈ F, (((φ I).inertiaDeg ℤ : ℕ) : ℝ) * Real.log p :=
            hsum_F.trans (Finset.sum_congr rfl fun I hI ↦ (hF_prop I hI).2.2.2.2)
      _ = ∑ q ∈ F.image φ, ((q.inertiaDeg ℤ : ℕ) : ℝ) * Real.log p :=
            (Finset.sum_image (f := fun q : Ideal (𝓞 K) ↦
              ((q.inertiaDeg ℤ : ℕ) : ℝ) * Real.log p) hInj).symm
      _ ≤ ∑ q ∈ S, ((q.inertiaDeg ℤ : ℕ) : ℝ) * Real.log p :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.image_subset_iff.mpr fun I hI ↦ (hF_prop I hI).2.2.2.1)
              (fun _ _ _ ↦ by positivity)
      _ = ((∑ q ∈ S, q.inertiaDeg ℤ : ℕ) : ℝ) * Real.log p := by rw [← Finset.sum_mul, Nat.cast_sum]
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log p :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_deg) hlogp
  · rw [TauCeti.primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow _ hn]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

/-- For every `n ≥ 1`, the norm-regrouped ideal von Mangoldt coefficient is bounded by
`[K : ℚ] * Real.log n`. -/
theorem norm_normCoeff_vonMangoldt_le (n : ℕ) (hn : 1 ≤ n) :
    ‖TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n‖ ≤
      (Module.finrank ℚ K : ℝ) * Real.log n := by
  have hle : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := by
    rw [← ArithmeticFunction.vonMangoldt_sum]
    exact Finset.single_le_sum (f := fun d ↦ ArithmeticFunction.vonMangoldt d)
      (fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      (Nat.mem_divisors_self n (Nat.one_le_iff_ne_zero.mp hn))
  exact (norm_normCoeff_vonMangoldt_le_finrank_mul_natVonMangoldt (K := K) n).trans
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-- Any ideal arithmetic function pointwise dominated by `Λ_K` has norm coefficients bounded by
`[K : ℚ] * ArithmeticFunction.vonMangoldt n`. -/
theorem norm_normCoeff_le_finrank_mul_natVonMangoldt (f : IdealArithmeticFunction K)
    (hf : ∀ I, ‖f I‖ ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖)
    (n : ℕ) :
    ‖TauCeti.normCoeff K f n‖ ≤ (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  calc ‖TauCeti.normCoeff K f n‖
      ≤ ∑ I ∈ TauCeti.normFiber K n, ‖f I‖ := by
          rw [TauCeti.normCoeff_eq_sum_normFiber]; exact norm_sum_le _ _
    _ ≤ ∑ I ∈ TauCeti.normFiber K n,
          ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖ :=
          Finset.sum_le_sum fun I _ ↦ hf I
    _ = ‖TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n‖ := by
          rw [TauCeti.norm_normCoeff_eq_sum_norm_of_nonneg]
          exact fun I ↦ Complex.le_def.mpr
            ⟨IdealArithmeticFunction.vonMangoldt_re_nonneg,
              IdealArithmeticFunction.vonMangoldt_im.symm⟩
    _ ≤ (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n :=
          norm_normCoeff_vonMangoldt_le_finrank_mul_natVonMangoldt n

private lemma exists_tsum_natVonMangoldt_div_rpow_le :
    ∃ C₀ > (0 : ℝ), ∀ c : ℝ, 0 < c → c ≤ 1 →
      Summable (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c)) ∧
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c) ≤ C₀ / c := by
  have hne_z1 : ∀ c ∈ Set.Icc (0 : ℝ) 1, riemannZeta₁ ((1 + c : ℝ) : ℂ) ≠ 0 := by
    intro c hc
    rcases eq_or_lt_of_le hc.1 with rfl | hcpos
    · simp
    · have hz_ne : ((1 + c : ℝ) : ℂ) ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hzeta := riemannZeta_ne_zero_of_one_lt_re (s := ((1 + c : ℝ) : ℂ)) (by simp [hcpos])
      rw [riemannZeta_eq_inv_sub_mul hz_ne] at hzeta
      exact right_ne_zero_of_mul hzeta
  have hmap : Continuous (fun c : ℝ ↦ ((1 + c : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
  have hcont_g : ContinuousOn
      (fun c : ℝ ↦ deriv riemannZeta₁ ((1 + c : ℝ) : ℂ) / riemannZeta₁ ((1 + c : ℝ) : ℂ))
      (Set.Icc 0 1) :=
    ((differentiable_riemannZeta₁.deriv.continuous.comp hmap).continuousOn).div
      ((differentiable_riemannZeta₁.continuous.comp hmap).continuousOn) hne_z1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g
  refine ⟨1 + max M 0, by positivity, fun c hc0 hc1 ↦ ?_⟩
  set z : ℂ := ((1 + c : ℝ) : ℂ)
  have hL : LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) z :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [z, hc0])
  have hterm_eq (n : ℕ) :
      LSeries.term (fun m : ℕ ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) z n =
        ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c) : ℝ) : ℂ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
        Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hsum : Summable (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c)) :=
    (Complex.reCLM.summable hL).congr fun n ↦ by
      rw [Complex.reCLM_apply, hterm_eq n, Complex.ofReal_re]
  refine ⟨hsum, ?_⟩
  have htsum_eq : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c) =
      (-deriv riemannZeta z / riemannZeta z).re := by
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp [z, hc0])]
    change _ = (∑' n : ℕ, LSeries.term (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) z n).re
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hL]
    exact tsum_congr fun n ↦ by rw [Complex.reCLM_apply, hterm_eq n, Complex.ofReal_re]
  have hz_ne : z ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this; linarith
  have hz1_ne : riemannZeta₁ z ≠ 0 := hne_z1 c ⟨hc0.le, hc1⟩
  have hsub_eq : z - 1 = (c : ℂ) := by simp [z]
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hlogderiv : -deriv riemannZeta z / riemannZeta z =
      (c : ℂ)⁻¹ - deriv riemannZeta₁ z / riemannZeta₁ z := by
    rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz_ne,
      riemannZeta_eq_inv_sub_mul hz_ne, hsub_eq]
    field_simp [hc_ne, hz1_ne]
    ring
  rw [htsum_eq]
  refine (Complex.re_le_norm _).trans ?_
  rw [hlogderiv]
  refine (norm_sub_le _ _).trans ?_
  have hcinv : ‖(c : ℂ)⁻¹‖ = c⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have hgM : ‖deriv riemannZeta₁ z / riemannZeta₁ z‖ ≤ max M 0 / c :=
    ((hM c ⟨hc0.le, hc1⟩).trans (le_max_left _ _)).trans
      ((le_div_iff₀ hc0).mpr (mul_le_of_le_one_right (le_max_right _ _) hc1))
  rw [hcinv, add_div, one_div]
  linarith

/-- **Uniform pole bound for the ideal von Mangoldt Dirichlet series.** There exists `C > 0`
depending only on `K` such that for all `0 < c ≤ 1`,
`∑' n, ‖normCoeff K Λ_K n‖ / n ^ (1 + c) ≤ C / c`. -/
theorem sum_normCoeff_vonMangoldt_div_rpow_le :
    ∃ C > (0 : ℝ), ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∑' n : ℕ, ‖TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n‖ /
        (n : ℝ) ^ (1 + c) ≤ C / c := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_tsum_natVonMangoldt_div_rpow_le
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨(Module.finrank ℚ K : ℝ) * C₀, mul_pos hd_pos hC₀, fun c hc0 hc1 ↦ ?_⟩
  obtain ⟨hsum_rat, hle_rat⟩ := hbd c hc0 hc1
  have hdom : ∀ n : ℕ,
      ‖TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n‖ / (n : ℝ) ^ (1 + c) ≤
        (Module.finrank ℚ K : ℝ) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c)) := by
    intro n
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (norm_normCoeff_vonMangoldt_le_finrank_mul_natVonMangoldt n)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hsum_K := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom (hsum_rat.mul_left _)
  calc ∑' n : ℕ, ‖TauCeti.normCoeff K TauCeti.IdealArithmeticFunction.vonMangoldt n‖ /
          (n : ℝ) ^ (1 + c)
      ≤ ∑' n : ℕ, (Module.finrank ℚ K : ℝ) *
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c)) :=
          Summable.tsum_le_tsum hdom hsum_K (hsum_rat.mul_left _)
    _ = (Module.finrank ℚ K : ℝ) *
          ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c) := tsum_mul_left
    _ ≤ (Module.finrank ℚ K : ℝ) * (C₀ / c) := mul_le_mul_of_nonneg_left hle_rat hd_pos.le
    _ = (Module.finrank ℚ K : ℝ) * C₀ / c := by ring

/-! ### 2. Quantitative Truncated Perron Formula on the 1-Line -/

private def idealShift (f : IdealArithmeticFunction K) (s : ℂ) : IdealArithmeticFunction K :=
  fun I ↦ f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s

private lemma normCoeff_idealShift (f : IdealArithmeticFunction K) (s : ℂ) (n : ℕ) :
    TauCeti.normCoeff K (idealShift f s) n = TauCeti.normCoeff K f n / (n : ℂ) ^ s := by
  have heq : idealShift f s =
      fun I ↦ f I * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s)⁻¹ := by
    funext I; simp [idealShift, div_eq_mul_inv]
  rw [heq, TauCeti.normCoeff_fun_mul_comp_absNorm K f (fun m : ℕ ↦ ((m : ℂ) ^ s)⁻¹) n,
    div_eq_mul_inv]

private lemma norm_normCoeff_idealShift_le (f : IdealArithmeticFunction K)
    (hf : ∀ I, ‖f I‖ ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖)
    {s : ℂ} (hs : s.re = 1) (n : ℕ) :
    ‖TauCeti.normCoeff K (idealShift f s) n‖ ≤
      (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [normCoeff_idealShift, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hs, Real.rpow_one]
    exact div_le_div_of_nonneg_right (norm_normCoeff_le_finrank_mul_natVonMangoldt f hf n)
      (Nat.cast_nonneg n)

private lemma norm_normCoeff_idealShift_near_le (f : IdealArithmeticFunction K)
    (hf : ∀ I, ‖f I‖ ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖)
    {s : ℂ} (hs : s.re = 1) {x : ℝ} (hx : 2 ≤ x) {n : ℕ} (hlo : x / 2 < (n : ℝ))
    (hhi : (n : ℝ) < 2 * x) :
    ‖TauCeti.normCoeff K (idealShift f s) n‖ ≤ 4 * (Module.finrank ℚ K : ℝ) * Real.log x / x := by
  have hx_pos : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogn : Real.log (n : ℝ) ≤ 2 * Real.log x := by
    calc Real.log (n : ℝ) ≤ Real.log (2 * x) := Real.log_le_log hn_pos hhi.le
      _ = Real.log 2 + Real.log x := Real.log_mul two_ne_zero hx_pos.ne'
      _ ≤ 2 * Real.log x := by linarith
  have hinvn : ((n : ℝ))⁻¹ ≤ 2 / x := by
    rw [inv_eq_one_div, div_le_div_iff₀ hn_pos hx_pos]; linarith
  calc ‖TauCeti.normCoeff K (idealShift f s) n‖
      ≤ (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n / (n : ℝ) :=
          norm_normCoeff_idealShift_le f hf hs n
    _ ≤ (Module.finrank ℚ K : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
          gcongr; exact ArithmeticFunction.vonMangoldt_le_log
    _ = (Module.finrank ℚ K : ℝ) * Real.log (n : ℝ) * ((n : ℝ))⁻¹ := by ring
    _ ≤ (Module.finrank ℚ K : ℝ) * (2 * Real.log x) * (2 / x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogn (Nat.cast_nonneg _)) hinvn
            (inv_nonneg.mpr hn_pos.le) (by positivity)
    _ = 4 * (Module.finrank ℚ K : ℝ) * Real.log x / x := by ring

private lemma div_rpow_le_two_of_half_lt {x y c : ℝ} (hx : 0 < x) (hy : x / 2 < y)
    (hc0 : 0 < c) (hc1 : c ≤ 1) : (x / y) ^ c ≤ 2 := by
  have hy_pos : 0 < y := by linarith
  calc (x / y) ^ c ≤ (2 : ℝ) ^ c :=
        Real.rpow_le_rpow (div_nonneg hx.le hy_pos.le)
          ((div_le_iff₀ hy_pos).mpr (by linarith)) hc0.le
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hc1
    _ = 2 := Real.rpow_one 2

private lemma LSeries_shift_eq_idealShift (f : IdealArithmeticFunction K) (s w : ℂ) :
    LSeries (TauCeti.normCoeff K f) (s + w) = LSeries (TauCeti.normCoeff K (idealShift f s)) w := by
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, normCoeff_idealShift, div_div,
      ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]

private lemma LSeriesSummable_idealShift (f : IdealArithmeticFunction K)
    (hf : ∀ I, ‖f I‖ ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖)
    {s : ℂ} (hs : s.re = 1) {c : ℝ} (hc0 : 0 < c) :
    LSeriesSummable (TauCeti.normCoeff K (idealShift f s)) (c : ℂ) := by
  have hL : LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
      ((1 + c : ℝ) : ℂ) := ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hc0])
  refine (hL.norm.mul_left (Module.finrank ℚ K : ℝ)).of_norm_bounded fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [hn, ↓reduceIte, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc ‖TauCeti.normCoeff K (idealShift f s) n‖ / (n : ℝ) ^ c
        ≤ ((Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n / (n : ℝ)) /
            (n : ℝ) ^ c :=
            div_le_div_of_nonneg_right (norm_normCoeff_idealShift_le f hf hs n)
              (Real.rpow_nonneg hn_pos.le c)
      _ = (Module.finrank ℚ K : ℝ) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c)) := by
            rw [Real.rpow_add hn_pos, Real.rpow_one]; ring

private lemma one_le_abs_natCast_sub {a b : ℕ} (hne : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h)), neg_sub]
    have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h
    linarith
  · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))]
    have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h
    linarith

private lemma abs_log_div_ge_of_lt_two_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy2 : y < 2 * x) : |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [abs_of_pos (sub_pos.mpr hlt), abs_of_pos (Real.log_pos ((one_lt_div hy).mpr hlt)),
      show Real.log (x / y) = -Real.log (y / x) by rw [← Real.log_inv, inv_div]]
    have h1 : (x - y) / x ≤ -Real.log (y / x) := by
      have : 1 - y / x = (x - y) / x := by field_simp [hx.ne']
      linarith
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hlt.le) hx (by linarith)).trans h1
  · simp
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [abs_of_neg (sub_neg.mpr hgt), abs_of_neg (Real.log_neg (div_pos hx hy)
      ((div_lt_one hy).mpr hgt)), neg_sub]
    have h1 : (y - x) / y ≤ -Real.log (x / y) := by
      have : 1 - x / y = (y - x) / y := by field_simp [hy.ne']
      linarith
    exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hgt.le) hy hy2.le).trans h1

private lemma harmonic_sum_le_one_add_log :
    ∀ M : ℕ, 1 ≤ M → ∑ k ∈ Finset.Icc 1 M, ((k : ℝ))⁻¹ ≤ 1 + Real.log M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
    have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ))⁻¹ := by
      push_cast; field_simp [hm1_pos.ne']; ring
    linarith

private lemma round_toNat_props {x : ℝ} (hx : 2 ≤ x) :
    let N₀ : ℕ := (round x).toNat
    ((N₀ : ℝ) = (round x : ℝ)) ∧ 2 ≤ N₀ ∧ x / 2 < (N₀ : ℝ) ∧ (N₀ : ℝ) < 2 * x ∧
      |x - (N₀ : ℝ)| = Real.distInt x := by
  have habs := abs_le.mp (abs_sub_round x)
  have hr_ge : (2 : ℤ) ≤ round x := by
    have h2 : (1 : ℤ) < round x := by exact_mod_cast (by linarith : (1 : ℝ) < (round x : ℝ))
    omega
  have hcast : (((round x).toNat : ℕ) : ℝ) = (round x : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  exact ⟨hcast, by omega, by linarith, by linarith, by rw [hcast, Real.distInt_def]⟩

private lemma exists_perron_off_nearest_bound :
    ∃ C₁ > (0 : ℝ), ∀ (f : IdealArithmeticFunction K),
      (∀ I, ‖f I‖ ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖) →
      ∀ {s : ℂ}, s.re = 1 → ∀ {x c T : ℝ}, 2 ≤ x → 0 < c → c ≤ 1 → 1 ≤ T →
        let N₀ : ℕ := (round x).toNat
        let err : ℕ → ℝ := fun n ↦
          if n = N₀ then 0
          else ‖TauCeti.normCoeff K (idealShift f s) n‖ *
            ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|))
        Summable err ∧ ∑' n : ℕ, err n ≤ C₁ * (x ^ c / (T * c) + (Real.log x) ^ 2 / T) := by
  obtain ⟨C₀, hC₀, hbd_rat⟩ := exists_tsum_natVonMangoldt_div_rpow_le
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₁ : ℝ := max (d * C₀ / (Real.pi * Real.log 2)) (256 * d / Real.pi)
  refine ⟨C₁, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun f hf s hs x c T hx hc0 hc1 hT ↦ ?_⟩
  classical
  set N₀ : ℕ := (round x).toNat
  set err : ℕ → ℝ := fun n ↦ if n = N₀ then 0 else ‖TauCeti.normCoeff K (idealShift f s) n‖ *
    ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|))
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  obtain ⟨_, _, _, hN₀_hi, hN₀_dist⟩ := round_toNat_props hx
  obtain ⟨hsum_rat, hle_rat⟩ := hbd_rat c hc0 hc1
  let isNear : ℕ → Prop := fun n ↦ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x ∧ n ≠ N₀
  let errFar : ℕ → ℝ := fun n ↦ if isNear n then 0 else err n
  let errNear : ℕ → ℝ := fun n ↦ if isNear n then err n else 0
  have herr_split (n : ℕ) : err n = errFar n + errNear n := by
    dsimp only [errFar, errNear]; split_ifs <;> ring
  have hfar_le (n : ℕ) : errFar n ≤
      (d * x ^ c / (Real.pi * Real.log 2 * T)) *
        (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c)) := by
    dsimp only [errFar]
    split_ifs with hnear
    · positivity
    · dsimp only [err]
      split_ifs with hN
      · positivity
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          have hfar_case : (n : ℝ) ≤ x / 2 ∨ 2 * x ≤ (n : ℝ) := by
            by_contra hnot; push Not at hnot; exact hnear ⟨hnot.1, hnot.2, hN⟩
          have hlog_ge : Real.log 2 ≤ |Real.log (x / n)| := by
            rcases hfar_case with hle | hge
            · have h2 : 2 ≤ x / n := (le_div_iff₀ hn_pos).mpr (by linarith)
              rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
              exact Real.log_le_log (by norm_num) h2
            · have hhalf : x / n ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
              have hneg : Real.log (x / n) ≤ -Real.log 2 := by
                have h := Real.log_le_log (div_pos hx_pos hn_pos) hhalf
                rwa [one_div, Real.log_inv] at h
              rw [abs_of_nonpos (by linarith)]; linarith
          have h1 := norm_normCoeff_idealShift_le f hf hs n
          rw [Real.div_rpow hx_pos.le hn_pos.le]
          calc ‖TauCeti.normCoeff K (idealShift f s) n‖ *
                (x ^ c / (n : ℝ) ^ c / (Real.pi * T * |Real.log (x / n)|))
              ≤ (d * ArithmeticFunction.vonMangoldt n / (n : ℝ)) *
                (x ^ c / (n : ℝ) ^ c / (Real.pi * T * Real.log 2)) := by gcongr
            _ = (d * x ^ c / (Real.pi * Real.log 2 * T)) *
                (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c)) := by
                  rw [Real.rpow_add hn_pos, Real.rpow_one]; ring
  have hsum_far : Summable errFar :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [errFar, err]; split_ifs <;> positivity)
      hfar_le (hsum_rat.mul_left _)
  have htsum_far : ∑' n : ℕ, errFar n ≤ (d * C₀ / (Real.pi * Real.log 2)) * (x ^ c / (T * c)) := by
    calc ∑' n : ℕ, errFar n
        ≤ ∑' n : ℕ, (d * x ^ c / (Real.pi * Real.log 2 * T)) *
            (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c)) :=
            Summable.tsum_le_tsum hfar_le hsum_far (hsum_rat.mul_left _)
      _ = (d * x ^ c / (Real.pi * Real.log 2 * T)) *
            ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + c) := tsum_mul_left
      _ ≤ (d * x ^ c / (Real.pi * Real.log 2 * T)) * (C₀ / c) :=
            mul_le_mul_of_nonneg_left hle_rat (by positivity)
      _ = (d * C₀ / (Real.pi * Real.log 2)) * (x ^ c / (T * c)) := by ring
  set M : ℕ := ⌊2 * x⌋₊
  have hM_ge : 1 ≤ M := Nat.le_floor (by push_cast; linarith : ((1 : ℕ) : ℝ) ≤ 2 * x)
  have hM_le : (M : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  set S_near : Finset ℕ := (Finset.Icc 1 M).filter isNear
  have hsupp_near : ∀ n ∉ S_near, errNear n = 0 := fun n hn ↦ by
    dsimp only [errNear]
    split_ifs with hnear
    · exfalso
      apply hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.le_floor hnear.2.1.le⟩, hnear⟩
      have h2 : (1 : ℕ) < n := by exact_mod_cast (by linarith [hnear.1] : (1 : ℝ) < (n : ℝ))
      omega
    · rfl
  have hsum_near : Summable errNear := summable_of_ne_finset_zero hsupp_near
  have hnear_term (n : ℕ) (hn : n ∈ S_near) :
      errNear n ≤ (32 * d / Real.pi) * (Real.log x / T) * (|(n : ℝ) - (N₀ : ℝ)|)⁻¹ := by
    have hnear : isNear n := (Finset.mem_filter.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [hnear.1]
    have hge1 : (1 : ℝ) ≤ |(n : ℝ) - (N₀ : ℝ)| := one_le_abs_natCast_sub hnear.2.2
    have hdiff_pos : 0 < |(n : ℝ) - (N₀ : ℝ)| := by linarith
    have hdist_ge : (1 / 2 : ℝ) * |(n : ℝ) - (N₀ : ℝ)| ≤ |x - (n : ℝ)| := by
      have htri := abs_sub_abs_le_abs_sub ((n : ℝ) - (N₀ : ℝ)) (x - (N₀ : ℝ))
      have heq : |(n : ℝ) - (N₀ : ℝ) - (x - (N₀ : ℝ))| = |x - (n : ℝ)| := by
        rw [show (n : ℝ) - (N₀ : ℝ) - (x - (N₀ : ℝ)) = -(x - (n : ℝ)) by ring, abs_neg]
      have hhalf : |x - (N₀ : ℝ)| ≤ 1 / 2 := hN₀_dist ▸ Real.distInt_le_half x
      linarith
    have hlog_ge : |(n : ℝ) - (N₀ : ℝ)| / (4 * x) ≤ |Real.log (x / n)| := by
      have hdiv : |(n : ℝ) - (N₀ : ℝ)| / (4 * x) ≤ |x - (n : ℝ)| / (2 * x) := by
        rw [show |(n : ℝ) - (N₀ : ℝ)| / (4 * x) = ((1 / 2 : ℝ) * |(n : ℝ) - (N₀ : ℝ)|) / (2 * x)
          by ring]
        exact div_le_div_of_nonneg_right hdist_ge (by positivity)
      exact hdiv.trans (abs_log_div_ge_of_lt_two_mul hx_pos hn_pos hnear.2.1)
    have ha_le := norm_normCoeff_idealShift_near_le f hf hs hx hnear.1 hnear.2.1
    have hrpow_le := div_rpow_le_two_of_half_lt hx_pos hnear.1 hc0 hc1
    dsimp only [errNear, err]
    rw [ite_eq_left hnear, ite_eq_right hnear.2.2]
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    calc ‖TauCeti.normCoeff K (idealShift f s) n‖ *
          ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|))
        ≤ (4 * d * Real.log x / x) *
          (2 / (Real.pi * T * (|(n : ℝ) - (N₀ : ℝ)| / (4 * x)))) := by
            gcongr
      _ = (32 * d / Real.pi) * (Real.log x / T) * (|(n : ℝ) - (N₀ : ℝ)|)⁻¹ := by
            field_simp [hx_pos.ne', hT_pos.ne', Real.pi_ne_zero, hdiff_pos.ne']; ring
  have hsum_inv_diff : ∑ n ∈ S_near, (|(n : ℝ) - (N₀ : ℝ)|)⁻¹ ≤ 8 * Real.log x := by
    set S_lt := S_near.filter (fun n ↦ n < N₀)
    set S_gt := S_near.filter (fun n ↦ N₀ < n)
    have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : S_lt ∪ S_gt = S_near := by
      ext n; simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
      refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
      rcases lt_or_gt_of_ne (Finset.mem_filter.mp h).2.2.2 with hlt | hgt
      exacts [Or.inl ⟨h, hlt⟩, Or.inr ⟨h, hgt⟩]
    have hN₀_le_M : N₀ ≤ M := Nat.le_floor hN₀_hi.le
    have hlt_le : ∑ n ∈ S_lt, (|(n : ℝ) - (N₀ : ℝ)|)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ))⁻¹ := by
      have hinj : Set.InjOn (fun n ↦ N₀ - n) S_lt := fun a ha b hb hab ↦ by
        dsimp only at hab
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
      have hsub : S_lt.image (fun n ↦ N₀ - n) ⊆ Finset.Icc 1 M := fun k hk ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        have := (Finset.mem_filter.mp hn).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ n ∈ S_lt, (|(n : ℝ) - (N₀ : ℝ)|)⁻¹
          = ∑ n ∈ S_lt, (((N₀ - n : ℕ) : ℝ))⁻¹ := Finset.sum_congr rfl fun n hn ↦ by
              have hlt := (Finset.mem_filter.mp hn).2
              rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt)), neg_sub, Nat.cast_sub hlt.le]
        _ = ∑ k ∈ S_lt.image (fun n ↦ N₀ - n), ((k : ℝ))⁻¹ :=
              (Finset.sum_image (f := fun k : ℕ ↦ ((k : ℝ))⁻¹) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ))⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hgt_le : ∑ n ∈ S_gt, (|(n : ℝ) - (N₀ : ℝ)|)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ))⁻¹ := by
      have hinj : Set.InjOn (fun n ↦ n - N₀) S_gt := fun a ha b hb hab ↦ by
        dsimp only at hab
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
      have hsub : S_gt.image (fun n ↦ n - N₀) ⊆ Finset.Icc 1 M := fun k hk ↦ by
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        have := (Finset.mem_filter.mp hn).2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ n ∈ S_gt, (|(n : ℝ) - (N₀ : ℝ)|)⁻¹
          = ∑ n ∈ S_gt, (((n - N₀ : ℕ) : ℝ))⁻¹ := Finset.sum_congr rfl fun n hn ↦ by
              have hgt := (Finset.mem_filter.mp hn).2
              rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt)), Nat.cast_sub hgt.le]
        _ = ∑ k ∈ S_gt.image (fun n ↦ n - N₀), ((k : ℝ))⁻¹ :=
              (Finset.sum_image (f := fun k : ℕ ↦ ((k : ℝ))⁻¹) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ))⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hhalf_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h; linarith
    have hharm : ∑ k ∈ Finset.Icc 1 M, ((k : ℝ))⁻¹ ≤ 4 * Real.log x := by
      calc ∑ k ∈ Finset.Icc 1 M, ((k : ℝ))⁻¹
          ≤ 1 + Real.log M := harmonic_sum_le_one_add_log M hM_ge
        _ ≤ 1 + Real.log (2 * x) := by gcongr
        _ = 1 + (Real.log 2 + Real.log x) := by rw [Real.log_mul two_ne_zero hx_pos.ne']
        _ ≤ 4 * Real.log x := by linarith
    rw [← hunion, Finset.sum_union hdisj]; linarith
  have htsum_near : ∑' n : ℕ, errNear n ≤ (256 * d / Real.pi) * ((Real.log x) ^ 2 / T) := by
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [tsum_eq_sum hsupp_near]
    calc ∑ n ∈ S_near, errNear n
        ≤ ∑ n ∈ S_near, (32 * d / Real.pi) * (Real.log x / T) * (|(n : ℝ) - (N₀ : ℝ)|)⁻¹ :=
            Finset.sum_le_sum hnear_term
      _ = (32 * d / Real.pi) * (Real.log x / T) * ∑ n ∈ S_near, (|(n : ℝ) - (N₀ : ℝ)|)⁻¹ := by
            rw [← Finset.mul_sum]
      _ ≤ (32 * d / Real.pi) * (Real.log x / T) * (8 * Real.log x) :=
            mul_le_mul_of_nonneg_left hsum_inv_diff (by positivity)
      _ = (256 * d / Real.pi) * ((Real.log x) ^ 2 / T) := by ring
  refine ⟨(hsum_far.add hsum_near).congr fun n ↦ (herr_split n).symm, ?_⟩
  calc ∑' n : ℕ, err n
      = (∑' n : ℕ, errFar n) + ∑' n : ℕ, errNear n := by
          rw [tsum_congr herr_split, hsum_far.tsum_add hsum_near]
    _ ≤ (d * C₀ / (Real.pi * Real.log 2)) * (x ^ c / (T * c)) +
          (256 * d / Real.pi) * ((Real.log x) ^ 2 / T) := add_le_add htsum_far htsum_near
    _ ≤ C₁ * (x ^ c / (T * c)) + C₁ * ((Real.log x) ^ 2 / T) := by
          gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = C₁ * (x ^ c / (T * c) + (Real.log x) ^ 2 / T) := by ring

private lemma norm_tsum_perron_sub_step_le_split (f : IdealArithmeticFunction K)
    {s : ℂ} {x c T : ℝ} (hx : 2 ≤ x) (hc0 : 0 < c) (hT : 1 ≤ T)
    (hL : LSeriesSummable (TauCeti.normCoeff K (idealShift f s)) (c : ℂ))
    {err : ℕ → ℝ} (hsum_err : Summable err)
    (herr_ne : ∀ n : ℕ, n ≠ (round x).toNat →
      ‖TauCeti.normCoeff K (idealShift f s) n‖ *
        ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) ≤ err n)
    (herr_at : err (round x).toNat = 0) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ u in -T..T, LSeries (TauCeti.normCoeff K f) (s + (c : ℂ) + u * Complex.I) *
          TauCeti.perronIntegrand x c u) -
      ∑ I ∈ TauCeti.idealsLE K x,
        (f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
          TauCeti.perronStep (x / Ideal.absNorm (I : Ideal (𝓞 K)))‖ ≤
      ‖TauCeti.normCoeff K (idealShift f s) (round x).toNat *
        (TauCeti.truncatedPerronKernel (x / (round x).toNat) c T -
          TauCeti.perronStep (x / (round x).toNat))‖ + ∑' n : ℕ, err n := by
  classical
  set N₀ : ℕ := (round x).toNat
  have hint_eq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ u in -T..T, LSeries (TauCeti.normCoeff K f) (s + (c : ℂ) + u * Complex.I) *
        TauCeti.perronIntegrand x c u) =
      ∑' n : ℕ, TauCeti.normCoeff K (idealShift f s) n *
        TauCeti.truncatedPerronKernel (x / n) c T := by
    have hcongr (u : ℝ) : LSeries (TauCeti.normCoeff K f) (s + (c : ℂ) + u * Complex.I) =
        LSeries (TauCeti.normCoeff K (idealShift f s)) ((c : ℂ) + u * Complex.I) := by
      rw [add_assoc, LSeries_shift_eq_idealShift]
    simp_rw [hcongr]
    exact TauCeti.truncatedPerron_LSeries (by linarith) hc0 (by linarith) hL
  have hstep_eq : ∑ I ∈ TauCeti.idealsLE K x, (f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
      TauCeti.perronStep (x / Ideal.absNorm (I : Ideal (𝓞 K))) =
      ∑' n : ℕ, TauCeti.normCoeff K (idealShift f s) n * TauCeti.perronStep (x / n) :=
    (TauCeti.tsum_normCoeff_mul_perronStep (idealShift f s) x).symm
  let D : ℕ → ℂ := fun n ↦
    TauCeti.normCoeff K (idealShift f s) n * TauCeti.truncatedPerronKernel (x / n) c T -
      TauCeti.normCoeff K (idealShift f s) n * TauCeti.perronStep (x / n)
  let B : ℕ → ℝ := fun n ↦ (if n = N₀ then ‖D N₀‖ else 0) + err n
  have hsing : Summable (fun n : ℕ ↦ if n = N₀ then ‖D N₀‖ else 0) :=
    summable_of_ne_finset_zero (s := {N₀}) fun n hn ↦
      ite_eq_right (Finset.notMem_singleton.mp hn)
  have hB_sum : Summable B := hsing.add hsum_err
  have hD_le : ∀ n : ℕ, ‖D n‖ ≤ B n := fun n ↦ by
    dsimp only [B]
    by_cases h : n = N₀
    · rw [h, ite_eq_left rfl, herr_at, add_zero]
    · rw [ite_eq_right h, zero_add]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp only [D, Nat.cast_zero, div_zero, TauCeti.truncatedPerronKernel_zero,
          TauCeti.perronStep_of_lt_one zero_lt_one, mul_zero, sub_self, norm_zero]
        exact (by positivity : (0 : ℝ) ≤ _).trans (herr_ne 0 h)
      · obtain ⟨_, _, _, _, hdist⟩ := round_toNat_props hx
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
        have hxn_ne : x / n ≠ 1 := fun heq ↦ by
          have hxn : x = (n : ℝ) := (div_eq_one_iff_eq hn_pos.ne').mp heq
          have hge1 := one_le_abs_natCast_sub h
          have hhalf : |x - (N₀ : ℝ)| ≤ 1 / 2 := hdist ▸ Real.distInt_le_half x
          rw [hxn] at hhalf; linarith
        have h1 : ‖D n‖ ≤ ‖TauCeti.normCoeff K (idealShift f s) n‖ *
            ((x / n) ^ c / (Real.pi * T * |Real.log (x / n)|)) := by
          dsimp only [D]
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_left
            (TauCeti.norm_truncatedPerronKernel_sub_step_le (div_pos (by linarith) hn_pos)
              hxn_ne hc0 (by linarith)) (norm_nonneg _)
        exact h1.trans (herr_ne n h)
  have hD_norm : Summable (fun n ↦ ‖D n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hD_le hB_sum
  have hstep_sum : Summable
      (fun n : ℕ ↦ TauCeti.normCoeff K (idealShift f s) n * TauCeti.perronStep (x / n)) :=
    summable_of_ne_finset_zero (s := Finset.range (⌊x⌋₊ + 1)) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
      rw [TauCeti.perronStep_of_lt_one ((div_lt_one hn_pos).mpr (Nat.lt_of_floor_lt hn)), mul_zero]
  have hkern_sum : Summable (fun n : ℕ ↦
      TauCeti.normCoeff K (idealShift f s) n * TauCeti.truncatedPerronKernel (x / n) c T) := by
    simpa [D] using (Summable.of_norm hD_norm).add hstep_sum
  rw [hint_eq, hstep_eq, ← hkern_sum.tsum_sub hstep_sum]
  calc ‖∑' n : ℕ, D n‖
      ≤ ∑' n : ℕ, ‖D n‖ := norm_tsum_le_tsum_norm hD_norm
    _ ≤ ∑' n : ℕ, B n := Summable.tsum_le_tsum hD_le hD_norm hB_sum
    _ = ‖D N₀‖ + ∑' n : ℕ, err n := by rw [hsing.tsum_add hsum_err, tsum_ite_eq]
    _ = ‖TauCeti.normCoeff K (idealShift f s) N₀ *
          (TauCeti.truncatedPerronKernel (x / N₀) c T - TauCeti.perronStep (x / N₀))‖ +
        ∑' n : ℕ, err n := by simp only [D, mul_sub]

/-- **Quantitative one-line truncated Perron formula (non-integer cutoff).** For any ideal
arithmetic function dominated by `Λ_K`, any `s` with `Re s = 1`, and any non-integer `x ≥ 2`,
the truncated Perron integral approximates the inclusive ideal sum up to
`O(x ^ c / (T * c) + (log x) ^ 2 / T + log x / (T * distInt x))`. -/
theorem exists_perron_oneLine_error_nonint :
    ∃ C > (0 : ℝ), ∀ (f : IdealArithmeticFunction K),
      (∀ I, ‖f I‖ ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖) →
      ∀ {s : ℂ}, s.re = 1 → ∀ {x c T : ℝ}, 2 ≤ x → 0 < c → c ≤ 1 → 1 ≤ T →
        0 < Real.distInt x →
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ u in -T..T, LSeries (TauCeti.normCoeff K f) (s + (c : ℂ) + u * Complex.I) *
              TauCeti.perronIntegrand x c u) -
          ∑ I ∈ TauCeti.idealsLE K x, f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s‖ ≤
          C * (x ^ c / (T * c) + (Real.log x) ^ 2 / T + Real.log x / (T * Real.distInt x)) := by
  obtain ⟨C₁, hC₁, hoff_bd⟩ := exists_perron_off_nearest_bound (K := K)
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  set C : ℝ := max C₁ (16 * d / Real.pi)
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun f hf s hs x c T hx hc0 hc1 hT hdist ↦ ?_⟩
  obtain ⟨hsum_err, htsum_err⟩ := hoff_bd f hf hs hx hc0 hc1 hT
  have hstep_eq : ∑ I ∈ TauCeti.idealsLE K x, (f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
      TauCeti.perronStep (x / Ideal.absNorm (I : Ideal (𝓞 K))) =
      ∑ I ∈ TauCeti.idealsLE K x, f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s := by
    have hoff : ∀ I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≠ x := fun I hI ↦ by
      have hz : Real.distInt x = 0 := by rw [← hI]; exact Real.distInt_natCast _
      linarith
    simpa [idealShift, TauCeti.idealSummatory_apply] using
      TauCeti.sum_idealsLE_mul_perronStep_of_forall_absNorm_ne hoff (idealShift f s)
  have hsplit := norm_tsum_perron_sub_step_le_split f hx hc0 hT
    (LSeriesSummable_idealShift f hf hs hc0) hsum_err (fun _ hn ↦ by simp [hn]) (by simp)
  rw [hstep_eq] at hsplit
  set N₀ : ℕ := (round x).toNat
  obtain ⟨_, _, hN₀_lo, hN₀_hi, hN₀_dist⟩ := round_toNat_props hx
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hxn_ne : x / N₀ ≠ 1 := fun heq ↦ by
    have hz : Real.distInt x = 0 := by
      rw [(div_eq_one_iff_eq hN₀_pos.ne').mp heq]; exact Real.distInt_natCast N₀
    linarith
  have hlog_ge : Real.distInt x / (2 * x) ≤ |Real.log (x / N₀)| :=
    hN₀_dist ▸ abs_log_div_ge_of_lt_two_mul hx_pos hN₀_pos hN₀_hi
  have ha_N₀ := norm_normCoeff_idealShift_near_le f hf hs hx hN₀_lo hN₀_hi
  have hrpow_N₀ := div_rpow_le_two_of_half_lt hx_pos hN₀_lo hc0 hc1
  have hN₀_bd : ‖TauCeti.normCoeff K (idealShift f s) N₀ *
      (TauCeti.truncatedPerronKernel (x / N₀) c T - TauCeti.perronStep (x / N₀))‖ ≤
      (16 * d / Real.pi) * (Real.log x / (T * Real.distInt x)) := by
    rw [norm_mul]
    calc ‖TauCeti.normCoeff K (idealShift f s) N₀‖ *
          ‖TauCeti.truncatedPerronKernel (x / N₀) c T - TauCeti.perronStep (x / N₀)‖
        ≤ (4 * d * Real.log x / x) *
          ((x / N₀) ^ c / (Real.pi * T * |Real.log (x / N₀)|)) :=
            mul_le_mul ha_N₀
              (TauCeti.norm_truncatedPerronKernel_sub_step_le (div_pos hx_pos hN₀_pos)
                hxn_ne hc0 hT_pos) (norm_nonneg _)
              (div_nonneg (mul_nonneg (by positivity) hlogx_nn) hx_pos.le)
      _ ≤ (4 * d * Real.log x / x) *
          (2 / (Real.pi * T * (Real.distInt x / (2 * x)))) := by gcongr
      _ = (16 * d / Real.pi) * (Real.log x / (T * Real.distInt x)) := by
            field_simp [hx_pos.ne', hT_pos.ne', Real.pi_ne_zero, hdist.ne']; ring
  calc _ ≤ (16 * d / Real.pi) * (Real.log x / (T * Real.distInt x)) +
            C₁ * (x ^ c / (T * c) + (Real.log x) ^ 2 / T) :=
            hsplit.trans (add_le_add hN₀_bd htsum_err)
    _ ≤ C * (Real.log x / (T * Real.distInt x)) +
          C * (x ^ c / (T * c) + (Real.log x) ^ 2 / T) := by
          gcongr; exacts [le_max_right _ _, le_max_left _ _]
    _ = C * (x ^ c / (T * c) + (Real.log x) ^ 2 / T + Real.log x / (T * Real.distInt x)) := by ring

private lemma arctan_le_self_of_nonneg {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t - Real.arctan t) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_id.sub Real.continuous_arctan).continuousOn
      (differentiable_id.sub Real.differentiable_arctan).differentiableOn fun t _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ t - Real.arctan t) (1 - 1 / (1 + t ^ 2)) t :=
          (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
        rw [hd.deriv]
        have : 1 / (1 + t ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
        linarith
  have h := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  simp only [Real.arctan_zero, sub_zero] at h
  linarith

/-- **Quantitative one-line truncated Perron formula (integer cutoff, step-weighted).** At an
integer cutoff `N ≥ 2`, comparing with the step-weighted ideal sum yields an endpoint error
`O(c * log N / (T * N))`. -/
theorem exists_perron_oneLine_error_natCast_step :
    ∃ C > (0 : ℝ), ∀ (f : IdealArithmeticFunction K),
      (∀ I, ‖f I‖ ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖) →
      ∀ {s : ℂ}, s.re = 1 → ∀ {N : ℕ}, 2 ≤ N → ∀ {c T : ℝ}, 0 < c → c ≤ 1 → 1 ≤ T →
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ u in -T..T, LSeries (TauCeti.normCoeff K f) (s + (c : ℂ) + u * Complex.I) *
              TauCeti.perronIntegrand N c u) -
          ∑ I ∈ TauCeti.idealsLE K N,
            (f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
              TauCeti.perronStep ((N : ℝ) / Ideal.absNorm (I : Ideal (𝓞 K)))‖ ≤
          C * ((N : ℝ) ^ c / (T * c) + (Real.log N) ^ 2 / T + c * Real.log N / (T * N)) := by
  obtain ⟨C₁, hC₁, hoff_bd⟩ := exists_perron_off_nearest_bound (K := K)
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  set C : ℝ := max C₁ (d / Real.pi)
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun f hf s hs N hN c T hc0 hc1 hT ↦ ?_⟩
  have hx : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hT_pos : 0 < T := by linarith
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  obtain ⟨hsum_err, htsum_err⟩ := hoff_bd f hf hs hx hc0 hc1 hT
  have hround : (round (N : ℝ)).toNat = N := by
    rw [show (N : ℝ) = ((N : ℤ) : ℝ) by norm_cast, round_intCast, Int.toNat_natCast]
  have hsplit := norm_tsum_perron_sub_step_le_split f hx hc0 hT
    (LSeriesSummable_idealShift f hf hs hc0) hsum_err
    (fun n hn ↦ by rw [ite_eq_right hn]) (by simp)
  rw [hround] at hsplit htsum_err
  rw [div_self hN_pos.ne', TauCeti.perronStep_one,
    TauCeti.truncatedPerronKernel_one hc0.ne' T] at hsplit
  have harc_diff : ‖((Real.pi⁻¹ * Real.arctan (T / c) : ℝ) : ℂ) - 1 / 2‖ ≤ c / (Real.pi * T) := by
    have hcomp := Real.arctan_div_add_arctan_div (div_pos hT_pos hc0)
    have hreal : Real.pi⁻¹ * Real.arctan (T / c) - 1 / 2 = -Real.pi⁻¹ * Real.arctan (c / T) := by
      have : Real.arctan (T / c) = Real.pi / 2 - Real.arctan (c / T) := by linarith
      rw [this]; field_simp [Real.pi_ne_zero]; ring
    have heq : ((Real.pi⁻¹ * Real.arctan (T / c) : ℝ) : ℂ) - 1 / 2 =
        ((-Real.pi⁻¹ * Real.arctan (c / T) : ℝ) : ℂ) := by rw [← hreal]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
        (Real.arctan_nonneg.mpr (div_nonneg hc0.le hT_pos.le)))]
    exact (mul_le_mul_of_nonneg_left (arctan_le_self_of_nonneg (div_nonneg hc0.le hT_pos.le))
      (inv_nonneg.mpr Real.pi_pos.le)).trans_eq (by ring)
  have ha_N : ‖TauCeti.normCoeff K (idealShift f s) N‖ ≤ d * Real.log N / N :=
    (norm_normCoeff_idealShift_le f hf hs N).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hd_pos.le) hN_pos.le)
  have hN_bd : ‖TauCeti.normCoeff K (idealShift f s) N *
      (((Real.pi⁻¹ * Real.arctan (T / c) : ℝ) : ℂ) - 1 / 2)‖ ≤
      (d / Real.pi) * (c * Real.log N / (T * N)) := by
    rw [norm_mul]
    exact (mul_le_mul ha_N harc_diff (norm_nonneg _)
      (div_nonneg (mul_nonneg hd_pos.le hlogN_nn) hN_pos.le)).trans_eq (by ring)
  calc _ ≤ (d / Real.pi) * (c * Real.log N / (T * N)) +
            C₁ * ((N : ℝ) ^ c / (T * c) + (Real.log N) ^ 2 / T) :=
            hsplit.trans (add_le_add hN_bd htsum_err)
    _ ≤ C * (c * Real.log N / (T * N)) +
          C * ((N : ℝ) ^ c / (T * c) + (Real.log N) ^ 2 / T) := by
          gcongr; exacts [le_max_right _ _, le_max_left _ _]
    _ = C * ((N : ℝ) ^ c / (T * c) + (Real.log N) ^ 2 / T + c * Real.log N / (T * N)) := by ring

/-- **Quantitative one-line truncated Perron formula (integer cutoff, inclusive sum).** At an
integer cutoff `N ≥ 2`, comparing with the inclusive ideal sum adds `O(log N / N)`. -/
theorem exists_perron_oneLine_error_natCast :
    ∃ C > (0 : ℝ), ∀ (f : IdealArithmeticFunction K),
      (∀ I, ‖f I‖ ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖) →
      ∀ {s : ℂ}, s.re = 1 → ∀ {N : ℕ}, 2 ≤ N → ∀ {c T : ℝ}, 0 < c → c ≤ 1 → 1 ≤ T →
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ u in -T..T, LSeries (TauCeti.normCoeff K f) (s + (c : ℂ) + u * Complex.I) *
              TauCeti.perronIntegrand N c u) -
          ∑ I ∈ TauCeti.idealsLE K N, f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s‖ ≤
          C * ((N : ℝ) ^ c / (T * c) + (Real.log N) ^ 2 / T +
            Real.log N / N + c * Real.log N / (T * N)) := by
  obtain ⟨C₁, hC₁, hstep⟩ := exists_perron_oneLine_error_natCast_step (K := K)
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  set C : ℝ := max C₁ (d / 2)
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun f hf s hs N hN c T hc0 hc1 hT ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : 0 < T := by linarith
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set J := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ u in -T..T, LSeries (TauCeti.normCoeff K f) (s + (c : ℂ) + u * Complex.I) *
      TauCeti.perronIntegrand N c u)
  set S_inc := ∑ I ∈ TauCeti.idealsLE K N, f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s
  set S_stp := ∑ I ∈ TauCeti.idealsLE K N,
    (f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
      TauCeti.perronStep ((N : ℝ) / Ideal.absNorm (I : Ideal (𝓞 K)))
  have hrel : S_stp = S_inc - TauCeti.normCoeff K (idealShift f s) N / 2 := by
    simpa [S_stp, S_inc, idealShift, TauCeti.idealSummatory_apply] using
      TauCeti.sum_idealsLE_mul_perronStep_natCast (idealShift f s) N
  have htri : ‖J - S_inc‖ ≤ ‖J - S_stp‖ + ‖TauCeti.normCoeff K (idealShift f s) N / 2‖ := by
    rw [show J - S_inc = (J - S_stp) - TauCeti.normCoeff K (idealShift f s) N / 2 by
      rw [hrel]; ring]
    exact norm_sub_le _ _
  have hhalf_bd : ‖TauCeti.normCoeff K (idealShift f s) N / 2‖ ≤ (d / 2) * (Real.log N / N) := by
    rw [norm_div, Complex.norm_ofNat]
    have ha := (norm_normCoeff_idealShift_le f hf hs N).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hd_pos.le) hN_pos.le)
    linarith [show d * Real.log N / N / 2 = (d / 2) * (Real.log N / N) by ring]
  calc ‖J - S_inc‖
      ≤ C₁ * ((N : ℝ) ^ c / (T * c) + (Real.log N) ^ 2 / T + c * Real.log N / (T * N)) +
          (d / 2) * (Real.log N / N) :=
          htri.trans (add_le_add (hstep f hf hs hN hc0 hc1 hT) hhalf_bd)
    _ ≤ C * ((N : ℝ) ^ c / (T * c) + (Real.log N) ^ 2 / T + c * Real.log N / (T * N)) +
          C * (Real.log N / N) := by gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = C * ((N : ℝ) ^ c / (T * c) + (Real.log N) ^ 2 / T +
          Real.log N / N + c * Real.log N / (T * N)) := by ring

private lemma norm_truncatedPerronKernel_le_log {y c T : ℝ} (hy : 0 < y) (hc0 : 0 < c)
    (hT : 0 ≤ T) :
    ‖TauCeti.truncatedPerronKernel y c T‖ ≤ (2 / Real.pi) * y ^ c * Real.log (1 + T / c) := by
  have hnorm_pi : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpt : ∀ u : ℝ, ‖TauCeti.perronIntegrand y c u‖ ≤ y ^ c * (2 / (c + |u|)) := fun u ↦ by
    rw [TauCeti.norm_perronIntegrand hy]
    have hsq : (c + |u|) / 2 ≤ Real.sqrt (c ^ 2 + u ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (c + |u|) ^ 2 = c ^ 2 + 2 * c * |u| + u ^ 2 := by rw [add_sq, sq_abs]
      nlinarith [sq_nonneg (c - |u|), sq_abs u]
    have hpos1 : 0 < (c + |u|) / 2 := by linarith [abs_nonneg u]
    refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) hpos1 hsq).trans_eq ?_
    field_simp [(add_pos_of_pos_of_nonneg hc0 (abs_nonneg u)).ne']
  have hcont_inv : Continuous (fun u : ℝ ↦ 2 / (c + |u|)) :=
    continuous_const.div (continuous_const.add continuous_abs) fun u ↦
      (add_pos_of_pos_of_nonneg hc0 (abs_nonneg u)).ne'
  have hint_pos : ∫ u in (0 : ℝ)..T, (c + u)⁻¹ = Real.log (1 + T / c) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t : ℝ ↦ Real.log (c + t)) (c + u)⁻¹ u := fun u hu ↦ by
      rw [Set.uIcc_of_le hT] at hu
      simpa using ((hasDerivAt_id u).const_add c).log (by linarith [hu.1] : c + u ≠ 0)
    have hcont : ContinuousOn (fun u : ℝ ↦ (c + u)⁻¹) (Set.uIcc 0 T) :=
      (continuousOn_const.add continuousOn_id).inv₀ fun u hu ↦ by
        rw [Set.uIcc_of_le hT] at hu; change c + u ≠ 0; linarith [hu.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      add_zero, ← Real.log_div (by linarith) hc0.ne', add_div, div_self hc0.ne']
  have hint_abs_pos : ∫ u in (0 : ℝ)..T, (2 / (c + |u|)) = 2 * Real.log (1 + T / c) := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ 2 / (c + |u|)) (fun u : ℝ ↦ 2 * (c + u)⁻¹)
        (Set.uIcc 0 T) := fun u hu ↦ by
      rw [Set.uIcc_of_le hT] at hu; dsimp only; rw [abs_of_nonneg hu.1, div_eq_mul_inv]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hint_pos]
  have hint_abs_neg : ∫ u in (-T)..(0 : ℝ), (2 / (c + |u|)) = 2 * Real.log (1 + T / c) := by
    have h := intervalIntegral.integral_comp_neg (f := fun u : ℝ ↦ 2 / (c + |u|)) (a := -T) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at h
    rw [h, hint_abs_pos]
  have hint_full : ∫ u in (-T)..T, (2 / (c + |u|)) = 4 * Real.log (1 + T / c) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont_inv.intervalIntegrable _ _) (hcont_inv.intervalIntegrable _ _),
      hint_abs_neg, hint_abs_pos]
    ring
  rw [TauCeti.truncatedPerronKernel_def, norm_mul, hnorm_pi]
  calc (2 * Real.pi)⁻¹ * ‖∫ u in -T..T, TauCeti.perronIntegrand y c u‖
      ≤ (2 * Real.pi)⁻¹ * ∫ u in -T..T, y ^ c * (2 / (c + |u|)) := by
          gcongr
          exact intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (.of_forall fun u _ ↦ hpt u) ((continuous_const.mul hcont_inv).intervalIntegrable _ _)
    _ = (2 * Real.pi)⁻¹ * (y ^ c * (4 * Real.log (1 + T / c))) := by
          rw [intervalIntegral.integral_const_mul, hint_full]
    _ = (2 / Real.pi) * y ^ c * Real.log (1 + T / c) := by ring

/-- **Quantitative one-line truncated Perron formula (unrestricted cutoff).** For every `x ≥ 2`,
without any distance-to-integer assumption, the nearest-integer term contributes at most
`O(log x * (1 + log (1 + T / c)) / x)`. -/
theorem exists_perron_oneLine_error_all :
    ∃ C > (0 : ℝ), ∀ (f : IdealArithmeticFunction K),
      (∀ I, ‖f I‖ ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖) →
      ∀ {s : ℂ}, s.re = 1 → ∀ {x c T : ℝ}, 2 ≤ x → 0 < c → c ≤ 1 → 1 ≤ T →
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ u in -T..T, LSeries (TauCeti.normCoeff K f) (s + (c : ℂ) + u * Complex.I) *
              TauCeti.perronIntegrand x c u) -
          ∑ I ∈ TauCeti.idealsLE K x, f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s‖ ≤
          C * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
            Real.log x * (1 + Real.log (1 + T / c)) / x) := by
  obtain ⟨C₁, hC₁, hoff_bd⟩ := exists_perron_off_nearest_bound (K := K)
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  set C : ℝ := max C₁ (12 * d)
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun f hf s hs x c T hx hc0 hc1 hT ↦ ?_⟩
  obtain ⟨hsum_err, htsum_err⟩ := hoff_bd f hf hs hx hc0 hc1 hT
  have hsplit := norm_tsum_perron_sub_step_le_split f hx hc0 hT
    (LSeriesSummable_idealShift f hf hs hc0) hsum_err (fun _ hn ↦ by simp [hn]) (by simp)
  set N₀ : ℕ := (round x).toNat
  obtain ⟨_, _, hN₀_lo, hN₀_hi, hN₀_dist⟩ := round_toNat_props hx
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set J := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ u in -T..T, LSeries (TauCeti.normCoeff K f) (s + (c : ℂ) + u * Complex.I) *
      TauCeti.perronIntegrand x c u)
  set S_inc := ∑ I ∈ TauCeti.idealsLE K x, f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s
  set S_stp := ∑ I ∈ TauCeti.idealsLE K x,
    (f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s) *
      TauCeti.perronStep (x / Ideal.absNorm (I : Ideal (𝓞 K)))
  have hstep_vs_inc : S_stp - S_inc =
      TauCeti.normCoeff K (idealShift f s) N₀ * (if (N₀ : ℝ) = x then (-1 / 2 : ℂ) else 0) := by
    by_cases heq : (N₀ : ℝ) = x
    · rw [ite_eq_left heq]
      have hnat := TauCeti.sum_idealsLE_mul_perronStep_natCast (idealShift f s) N₀
      simp only [S_stp, S_inc, ← heq, idealShift, TauCeti.idealSummatory_apply] at hnat ⊢
      rw [hnat]; ring
    · rw [ite_eq_right heq, mul_zero, sub_eq_zero]
      have hoff : ∀ I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≠ x := fun I hI ↦ by
        have hge1 := one_le_abs_natCast_sub
          (fun h : Ideal.absNorm (I : Ideal (𝓞 K)) = N₀ ↦ heq (h ▸ hI))
        have hhalf : |x - (N₀ : ℝ)| ≤ 1 / 2 := hN₀_dist ▸ Real.distInt_le_half x
        rw [hI] at hge1; linarith
      simpa [S_stp, S_inc, idealShift, TauCeti.idealSummatory_apply] using
        TauCeti.sum_idealsLE_mul_perronStep_of_forall_absNorm_ne hoff (idealShift f s)
  have ha_N₀ := norm_normCoeff_idealShift_near_le f hf hs hx hN₀_lo hN₀_hi
  have hrpow_N₀ := div_rpow_le_two_of_half_lt hx_pos hN₀_lo hc0 hc1
  have hlogTc_nn : 0 ≤ Real.log (1 + T / c) := Real.log_nonneg (by linarith [div_pos hT_pos hc0])
  have hkern_N₀ : ‖TauCeti.truncatedPerronKernel (x / N₀) c T - TauCeti.perronStep (x / N₀)‖ +
      ‖if (N₀ : ℝ) = x then (-1 / 2 : ℂ) else 0‖ ≤ 3 * (1 + Real.log (1 + T / c)) := by
    have hk := norm_truncatedPerronKernel_le_log (div_pos hx_pos hN₀_pos) hc0 hT_pos.le
    have h4pi : 2 / Real.pi * (x / N₀) ^ c ≤ 2 := by
      have hpi_ge : (2 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      calc 2 / Real.pi * (x / N₀) ^ c ≤ 2 / 2 * 2 := by gcongr
        _ = 2 := by norm_num
    have h1 := hk.trans (mul_le_mul_of_nonneg_right h4pi hlogTc_nn)
    have h2 : ‖TauCeti.perronStep (x / N₀)‖ ≤ 1 := TauCeti.norm_perronStep_le_one _
    have h3 : ‖if (N₀ : ℝ) = x then (-1 / 2 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> norm_num
    have hsub := norm_sub_le (TauCeti.truncatedPerronKernel (x / N₀) c T)
      (TauCeti.perronStep (x / N₀))
    linarith
  have hN₀_total :
      ‖TauCeti.normCoeff K (idealShift f s) N₀ *
          (TauCeti.truncatedPerronKernel (x / N₀) c T - TauCeti.perronStep (x / N₀))‖ +
        ‖TauCeti.normCoeff K (idealShift f s) N₀ *
          (if (N₀ : ℝ) = x then (-1 / 2 : ℂ) else 0)‖ ≤
      12 * d * (Real.log x * (1 + Real.log (1 + T / c)) / x) := by
    rw [norm_mul, norm_mul, ← mul_add]
    exact (mul_le_mul ha_N₀ hkern_N₀ (by positivity)
      (div_nonneg (mul_nonneg (by positivity) hlogx_nn) hx_pos.le)).trans_eq (by ring)
  have htri : ‖J - S_inc‖ ≤ ‖J - S_stp‖ +
      ‖TauCeti.normCoeff K (idealShift f s) N₀ * (if (N₀ : ℝ) = x then (-1 / 2 : ℂ) else 0)‖ := by
    rw [show J - S_inc = (J - S_stp) + (S_stp - S_inc) by ring, hstep_vs_inc]
    exact norm_add_le _ _
  calc ‖J - S_inc‖
      ≤ 12 * d * (Real.log x * (1 + Real.log (1 + T / c)) / x) +
          C₁ * (x ^ c / (T * c) + (Real.log x) ^ 2 / T) := by
          linarith [htri, hsplit, hN₀_total, htsum_err]
    _ ≤ C * (Real.log x * (1 + Real.log (1 + T / c)) / x) +
          C * (x ^ c / (T * c) + (Real.log x) ^ 2 / T) := by
          gcongr; exacts [le_max_right _ _, le_max_left _ _]
    _ = C * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
          Real.log x * (1 + Real.log (1 + T / c)) / x) := by ring

end NumberFieldPerron

/-! ### 3. Rectangular Contour Shift Identities -/

section ContourShift

/-- Vertical truncated Perron contour integral
`(2π)⁻¹ ∫_{-T}^{T} F(σ + i u) x^{σ + i u} / (σ + i u) du`. -/
def perronRectVerticalIntegral (F : ℂ → ℂ) (x σ T : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ u in -T..T, F ((σ : ℂ) + u * Complex.I) * TauCeti.perronIntegrand x σ u

/-- Definitional equation for `TauCeti.LFunctions.perronRectVerticalIntegral`. -/
theorem perronRectVerticalIntegral_def (F : ℂ → ℂ) (x σ T : ℝ) :
    perronRectVerticalIntegral F x σ T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ u in -T..T, F ((σ : ℂ) + u * Complex.I) * TauCeti.perronIntegrand x σ u := by rfl

/-- Horizontal Perron contour integral
`(2π i)⁻¹ ∫_a^b F(σ + i y) x^{σ + i y} / (σ + i y) dσ`. -/
def perronRectHorizontalIntegral (F : ℂ → ℂ) (x a b y : ℝ) : ℂ :=
  ((2 * Real.pi * Complex.I : ℂ))⁻¹ *
    ∫ σ in a..b, F ((σ : ℂ) + y * Complex.I) *
      ((x : ℂ) ^ ((σ : ℂ) + y * Complex.I) / ((σ : ℂ) + y * Complex.I))

/-- Definitional equation for `TauCeti.LFunctions.perronRectHorizontalIntegral`. -/
theorem perronRectHorizontalIntegral_def (F : ℂ → ℂ) (x a b y : ℝ) :
    perronRectHorizontalIntegral F x a b y =
      ((2 * Real.pi * Complex.I : ℂ))⁻¹ *
        ∫ σ in a..b, F ((σ : ℂ) + y * Complex.I) *
          ((x : ℂ) ^ ((σ : ℂ) + y * Complex.I) / ((σ : ℂ) + y * Complex.I)) := by rfl

private def rectBoundaryIntegral (g : ℂ → ℂ) (a b y₁ y₂ : ℝ) : ℂ :=
  ((∫ σ in a..b, g ((σ : ℂ) + y₁ * I)) - ∫ σ in a..b, g ((σ : ℂ) + y₂ * I)) +
    I * (∫ u in y₁..y₂, g ((b : ℂ) + u * I)) - I * ∫ u in y₁..y₂, g ((a : ℂ) + u * I)

private lemma rectBoundaryIntegral_add_of_eq {f g₁ g₂ : ℂ → ℂ} {a b y₁ y₂ : ℝ}
    (hc₁ : ∀ p : ℝ → ℂ, Continuous p → ∀ u v : ℝ,
      (∀ t ∈ Set.uIcc u v, p t ∈ Set.uIcc a b ×ℂ Set.uIcc y₁ y₂ ∧
        ((p t).re = a ∨ (p t).re = b ∨ (p t).im = y₁ ∨ (p t).im = y₂)) →
      ContinuousOn (fun t ↦ g₁ (p t)) (Set.uIcc u v))
    (hc₂ : ∀ p : ℝ → ℂ, Continuous p → ∀ u v : ℝ,
      (∀ t ∈ Set.uIcc u v, p t ∈ Set.uIcc a b ×ℂ Set.uIcc y₁ y₂ ∧
        ((p t).re = a ∨ (p t).re = b ∨ (p t).im = y₁ ∨ (p t).im = y₂)) →
      ContinuousOn (fun t ↦ g₂ (p t)) (Set.uIcc u v))
    (heq : ∀ w ∈ Set.uIcc a b ×ℂ Set.uIcc y₁ y₂,
      (w.re = a ∨ w.re = b ∨ w.im = y₁ ∨ w.im = y₂) → f w = g₁ w + g₂ w) :
    rectBoundaryIntegral f a b y₁ y₂ =
      rectBoundaryIntegral g₁ a b y₁ y₂ + rectBoundaryIntegral g₂ a b y₁ y₂ := by
  have hseg {p : ℝ → ℂ} {u v : ℝ} (hp : Continuous p)
      (hmem : ∀ t ∈ Set.uIcc u v, p t ∈ Set.uIcc a b ×ℂ Set.uIcc y₁ y₂ ∧
        ((p t).re = a ∨ (p t).re = b ∨ (p t).im = y₁ ∨ (p t).im = y₂)) :
      ∫ t in u..v, f (p t) = (∫ t in u..v, g₁ (p t)) + ∫ t in u..v, g₂ (p t) := by
    rw [← intervalIntegral.integral_add (hc₁ p hp u v hmem).intervalIntegrable
      (hc₂ p hp u v hmem).intervalIntegrable]
    exact intervalIntegral.integral_congr fun t ht ↦ heq (p t) (hmem t ht).1 (hmem t ht).2
  have hbot := hseg (p := fun σ : ℝ ↦ (σ : ℂ) + y₁ * I) (u := a) (v := b)
    (Complex.continuous_ofReal.add continuous_const) fun σ hσ ↦
      ⟨⟨by simpa using hσ, by simp⟩, Or.inr (Or.inr (Or.inl (by simp)))⟩
  have htop := hseg (p := fun σ : ℝ ↦ (σ : ℂ) + y₂ * I) (u := a) (v := b)
    (Complex.continuous_ofReal.add continuous_const) fun σ hσ ↦
      ⟨⟨by simpa using hσ, by simp⟩, Or.inr (Or.inr (Or.inr (by simp)))⟩
  have hright := hseg (p := fun u : ℝ ↦ (b : ℂ) + u * I) (u := y₁) (v := y₂)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun u hu ↦
      ⟨⟨by simp, by simpa using hu⟩, Or.inr (Or.inl (by simp))⟩
  have hleft := hseg (p := fun u : ℝ ↦ (a : ℂ) + u * I) (u := y₁) (v := y₂)
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun u hu ↦
      ⟨⟨by simp, by simpa using hu⟩, Or.inl (by simp)⟩
  dsimp only [rectBoundaryIntegral]
  rw [hbot, htop, hright, hleft]; ring

private lemma integral_inv_sub_horizontal {a b y : ℝ} {w₀ : ℂ} (hy : y ≠ w₀.im) :
    ∫ σ in a..b, (((σ : ℂ) + y * I) - w₀)⁻¹ =
      ((1 / 2 : ℂ) * (Real.log ((b - w₀.re) ^ 2 + (y - w₀.im) ^ 2) : ℂ) -
        I * (Real.arctan ((b - w₀.re) / (y - w₀.im)) : ℂ)) -
      ((1 / 2 : ℂ) * (Real.log ((a - w₀.re) ^ 2 + (y - w₀.im) ^ 2) : ℂ) -
        I * (Real.arctan ((a - w₀.re) / (y - w₀.im)) : ℂ)) := by
  have hd : y - w₀.im ≠ 0 := sub_ne_zero.mpr hy
  have hd2 : 0 < (y - w₀.im) ^ 2 := sq_pos_of_ne_zero hd
  have hne (σ : ℝ) : ((σ : ℂ) + y * I) - w₀ ≠ 0 := fun h ↦
    hy (sub_eq_zero.mp (by simpa using congrArg Complex.im h))
  have hcont : Continuous fun σ : ℝ ↦ (((σ : ℂ) + y * I) - w₀)⁻¹ :=
    ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀ hne
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (1 / 2 : ℂ) * (Real.log ((t - w₀.re) ^ 2 + (y - w₀.im) ^ 2) : ℂ) -
      I * (Real.arctan ((t - w₀.re) / (y - w₀.im)) : ℂ))
    (fun σ _ ↦ ?_) (hcont.intervalIntegrable a b)
  have hpos : 0 < (σ - w₀.re) ^ 2 + (y - w₀.im) ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) hd2
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((t - w₀.re) ^ 2 + (y - w₀.im) ^ 2))
      (2 * (σ - w₀.re) / ((σ - w₀.re) ^ 2 + (y - w₀.im) ^ 2)) σ :=
    (by simpa using (((hasDerivAt_id σ).sub_const w₀.re).pow 2).add_const ((y - w₀.im) ^ 2) :
      HasDerivAt (fun t : ℝ ↦ (t - w₀.re) ^ 2 + (y - w₀.im) ^ 2) (2 * (σ - w₀.re)) σ).log hpos.ne'
  have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - w₀.re) / (y - w₀.im)))
      ((y - w₀.im) / ((σ - w₀.re) ^ 2 + (y - w₀.im) ^ 2)) σ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - w₀.re) / (y - w₀.im)) (1 / (y - w₀.im)) σ := by
      simpa using ((hasDerivAt_id σ).sub_const w₀.re).div_const (y - w₀.im)
    refine ((Real.hasDerivAt_arctan ((σ - w₀.re) / (y - w₀.im))).comp σ h1).congr_deriv ?_
    field_simp [hd, hpos.ne']; ring
  refine ((hlog.ofReal_comp.const_mul (1 / 2 : ℂ)).sub
      (harc.ofReal_comp.const_mul I)).congr_deriv ?_
  rw [show ((σ : ℂ) + y * I) - w₀ = ((σ - w₀.re : ℝ) : ℂ) + ((y - w₀.im : ℝ) : ℂ) * I by
    apply Complex.ext <;> simp]
  refine eq_inv_of_mul_eq_one_left ?_
  set a' : ℂ := ((σ - w₀.re : ℝ) : ℂ)
  set b' : ℂ := ((y - w₀.im : ℝ) : ℂ)
  have hposC : a' ^ 2 + b' ^ 2 ≠ 0 := by
    dsimp only [a', b']; exact_mod_cast hpos.ne'
  have hcast1 : ((2 * (σ - w₀.re) / ((σ - w₀.re) ^ 2 + (y - w₀.im) ^ 2) : ℝ) : ℂ) =
      2 * a' / (a' ^ 2 + b' ^ 2) := by
    dsimp only [a', b']; push_cast; ring
  have hcast2 : (((y - w₀.im) / ((σ - w₀.re) ^ 2 + (y - w₀.im) ^ 2) : ℝ) : ℂ) =
      b' / (a' ^ 2 + b' ^ 2) := by
    dsimp only [a', b']; push_cast; ring
  rw [hcast1, hcast2]
  field_simp [hposC]
  linear_combination -b' ^ 2 * Complex.I_sq

private lemma integral_inv_sub_vertical {x y₁ y₂ : ℝ} {w₀ : ℂ} (hx : x ≠ w₀.re) :
    ∫ u in y₁..y₂, (((x : ℂ) + u * I) - w₀)⁻¹ =
      ((Real.arctan ((y₂ - w₀.im) / (x - w₀.re)) : ℂ) -
        (I / 2) * (Real.log ((x - w₀.re) ^ 2 + (y₂ - w₀.im) ^ 2) : ℂ)) -
      ((Real.arctan ((y₁ - w₀.im) / (x - w₀.re)) : ℂ) -
        (I / 2) * (Real.log ((x - w₀.re) ^ 2 + (y₁ - w₀.im) ^ 2) : ℂ)) := by
  have hd : x - w₀.re ≠ 0 := sub_ne_zero.mpr hx
  have hd2 : 0 < (x - w₀.re) ^ 2 := sq_pos_of_ne_zero hd
  have hne (u : ℝ) : ((x : ℂ) + u * I) - w₀ ≠ 0 := fun h ↦
    hx (sub_eq_zero.mp (by simpa using congrArg Complex.re h))
  have hcont : Continuous fun u : ℝ ↦ (((x : ℂ) + u * I) - w₀)⁻¹ :=
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const).inv₀ hne
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (Real.arctan ((t - w₀.im) / (x - w₀.re)) : ℂ) -
      (I / 2) * (Real.log ((x - w₀.re) ^ 2 + (t - w₀.im) ^ 2) : ℂ))
    (fun u _ ↦ ?_) (hcont.intervalIntegrable y₁ y₂)
  have hpos : 0 < (x - w₀.re) ^ 2 + (u - w₀.im) ^ 2 := add_pos_of_pos_of_nonneg hd2 (sq_nonneg _)
  have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - w₀.im) / (x - w₀.re)))
      ((x - w₀.re) / ((x - w₀.re) ^ 2 + (u - w₀.im) ^ 2)) u := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - w₀.im) / (x - w₀.re)) (1 / (x - w₀.re)) u := by
      simpa using ((hasDerivAt_id u).sub_const w₀.im).div_const (x - w₀.re)
    refine ((Real.hasDerivAt_arctan ((u - w₀.im) / (x - w₀.re))).comp u h1).congr_deriv ?_
    field_simp [hd, hpos.ne']
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((x - w₀.re) ^ 2 + (t - w₀.im) ^ 2))
      (2 * (u - w₀.im) / ((x - w₀.re) ^ 2 + (u - w₀.im) ^ 2)) u :=
    (by simpa using (((hasDerivAt_id u).sub_const w₀.im).pow 2).const_add ((x - w₀.re) ^ 2) :
      HasDerivAt (fun t : ℝ ↦ (x - w₀.re) ^ 2 + (t - w₀.im) ^ 2) (2 * (u - w₀.im)) u).log hpos.ne'
  refine (harc.ofReal_comp.sub (hlog.ofReal_comp.const_mul (I / 2))).congr_deriv ?_
  rw [show ((x : ℂ) + u * I) - w₀ = ((x - w₀.re : ℝ) : ℂ) + ((u - w₀.im : ℝ) : ℂ) * I by
    apply Complex.ext <;> simp]
  refine eq_inv_of_mul_eq_one_left ?_
  set a' : ℂ := ((x - w₀.re : ℝ) : ℂ)
  set b' : ℂ := ((u - w₀.im : ℝ) : ℂ)
  have hposC : a' ^ 2 + b' ^ 2 ≠ 0 := by
    dsimp only [a', b']; exact_mod_cast hpos.ne'
  have hcast1 : (((x - w₀.re) / ((x - w₀.re) ^ 2 + (u - w₀.im) ^ 2) : ℝ) : ℂ) =
      a' / (a' ^ 2 + b' ^ 2) := by
    dsimp only [a', b']; push_cast; ring
  have hcast2 : ((2 * (u - w₀.im) / ((x - w₀.re) ^ 2 + (u - w₀.im) ^ 2) : ℝ) : ℂ) =
      2 * b' / (a' ^ 2 + b' ^ 2) := by
    dsimp only [a', b']; push_cast; ring
  rw [hcast1, hcast2]
  field_simp [hposC]
  linear_combination -b' ^ 2 * Complex.I_sq

private lemma rectBoundaryIntegral_inv_sub {a b y₁ y₂ : ℝ} {w₀ : ℂ}
    (ha : a < w₀.re) (hb : w₀.re < b) (hy₁ : y₁ < w₀.im) (hy₂ : w₀.im < y₂) :
    rectBoundaryIntegral (fun w ↦ (w - w₀)⁻¹) a b y₁ y₂ = 2 * Real.pi * I := by
  rw [rectBoundaryIntegral, integral_inv_sub_horizontal hy₁.ne,
    integral_inv_sub_horizontal hy₂.ne', integral_inv_sub_vertical hb.ne',
    integral_inv_sub_vertical ha.ne]
  have h1 : (Real.arctan ((b - w₀.re) / (y₂ - w₀.im)) : ℂ) +
      Real.arctan ((y₂ - w₀.im) / (b - w₀.re)) = Real.pi / 2 :=
    mod_cast Real.arctan_div_add_arctan_div (div_pos (sub_pos.mpr hb) (sub_pos.mpr hy₂))
  have h2 : (Real.arctan ((b - w₀.re) / (w₀.im - y₁)) : ℂ) +
      Real.arctan ((w₀.im - y₁) / (b - w₀.re)) = Real.pi / 2 :=
    mod_cast Real.arctan_div_add_arctan_div (div_pos (sub_pos.mpr hb) (sub_pos.mpr hy₁))
  have h3 : (Real.arctan ((w₀.re - a) / (y₂ - w₀.im)) : ℂ) +
      Real.arctan ((y₂ - w₀.im) / (w₀.re - a)) = Real.pi / 2 :=
    mod_cast Real.arctan_div_add_arctan_div (div_pos (sub_pos.mpr ha) (sub_pos.mpr hy₂))
  have h4 : (Real.arctan ((w₀.re - a) / (w₀.im - y₁)) : ℂ) +
      Real.arctan ((w₀.im - y₁) / (w₀.re - a)) = Real.pi / 2 :=
    mod_cast Real.arctan_div_add_arctan_div (div_pos (sub_pos.mpr ha) (sub_pos.mpr hy₁))
  have hneg (u v : ℝ) : Real.arctan (u / (-v)) = -Real.arctan (u / v) := by
    rw [div_neg, Real.arctan_neg]
  have hneg' (u v : ℝ) : Real.arctan ((-u) / v) = -Real.arctan (u / v) := by
    rw [neg_div, Real.arctan_neg]
  rw [show y₁ - w₀.im = -(w₀.im - y₁) by ring, show a - w₀.re = -(w₀.re - a) by ring]
  rw [hneg (b - w₀.re) (w₀.im - y₁), hneg' (w₀.im - y₁) (b - w₀.re),
    hneg' (w₀.re - a) (y₂ - w₀.im), hneg (y₂ - w₀.im) (w₀.re - a)]
  simp only [neg_div_neg_eq, neg_sq]
  push_cast
  linear_combination I * h1 + I * h2 + I * h3 + I * h4 -
    (1 / 2 : ℂ) * ((Real.log ((b - w₀.re) ^ 2 + (y₂ - w₀.im) ^ 2) : ℂ) -
      (Real.log ((b - w₀.re) ^ 2 + (w₀.im - y₁) ^ 2) : ℂ) -
      (Real.log ((w₀.re - a) ^ 2 + (y₂ - w₀.im) ^ 2) : ℂ) +
      (Real.log ((w₀.re - a) ^ 2 + (w₀.im - y₁) ^ 2) : ℂ)) * Complex.I_sq

private lemma rectBoundaryIntegral_div_sub {g : ℂ → ℂ} {a b y₁ y₂ : ℝ} {w₀ : ℂ}
    (ha : a < w₀.re) (hb : w₀.re < b) (hy₁ : y₁ < w₀.im) (hy₂ : w₀.im < y₂)
    (hg : DifferentiableOn ℂ g (Set.uIcc a b ×ℂ Set.uIcc y₁ y₂)) :
    rectBoundaryIntegral (fun w ↦ g w / (w - w₀)) a b y₁ y₂ = 2 * Real.pi * I * g w₀ := by
  have hopen : IsOpen ((Set.Ioo a b) ×ℂ (Set.Ioo y₁ y₂)) :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hw₀_mem : w₀ ∈ (Set.Ioo a b) ×ℂ (Set.Ioo y₁ y₂) := ⟨⟨ha, hb⟩, ⟨hy₁, hy₂⟩⟩
  have hmem_nhds : Set.uIcc a b ×ℂ Set.uIcc y₁ y₂ ∈ 𝓝 w₀ :=
    Filter.mem_of_superset (hopen.mem_nhds hw₀_mem) fun z hz ↦ by
      rw [Set.uIcc_of_le (ha.trans hb).le, Set.uIcc_of_le (hy₁.trans hy₂).le]
      exact ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
  have hcauchy : rectBoundaryIntegral (dslope g w₀) a b y₁ y₂ = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope g w₀)
      ⟨a, y₁⟩ ⟨b, y₂⟩ (by simpa using (Complex.differentiableOn_dslope hmem_nhds).mpr hg)
    simpa [rectBoundaryIntegral, smul_eq_mul] using h
  have hne_bd : ∀ w : ℂ, (w.re = a ∨ w.re = b ∨ w.im = y₁ ∨ w.im = y₂) → w ≠ w₀ := by
    rintro w (h | h | h | h) rfl <;> linarith
  have hadd := rectBoundaryIntegral_add_of_eq (a := a) (b := b) (y₁ := y₁) (y₂ := y₂)
    (f := fun w ↦ g w / (w - w₀)) (g₁ := dslope g w₀) (g₂ := fun w ↦ g w₀ * (w - w₀)⁻¹)
    (fun p hp u v hmem ↦ ((Complex.differentiableOn_dslope hmem_nhds).mpr hg).continuousOn.comp
      hp.continuousOn fun t ht ↦ (hmem t ht).1)
    (fun p hp u v hmem ↦ continuousOn_const.mul ((hp.continuousOn.sub continuousOn_const).inv₀
      fun t ht ↦ sub_ne_zero.mpr (hne_bd _ (hmem t ht).2)))
    (fun w _ hbd ↦ by
      rw [dslope_of_ne _ (hne_bd w hbd), slope_def_field, sub_div, div_eq_mul_inv (g w₀)]; ring)
  have hmul : rectBoundaryIntegral (fun w ↦ g w₀ * (w - w₀)⁻¹) a b y₁ y₂ =
      g w₀ * rectBoundaryIntegral (fun w ↦ (w - w₀)⁻¹) a b y₁ y₂ := by
    dsimp only [rectBoundaryIntegral]
    simp only [intervalIntegral.integral_const_mul]; ring
  rw [hadd, hcauchy, zero_add, hmul, rectBoundaryIntegral_inv_sub ha hb hy₁ hy₂]; ring

private lemma perronRect_combo_eq (F : ℂ → ℂ) (x δ c T : ℝ) :
    perronRectVerticalIntegral F x c T - perronRectVerticalIntegral F x (-δ) T -
      perronRectHorizontalIntegral F x (-δ) c T +
      perronRectHorizontalIntegral F x (-δ) c (-T) =
    ((2 * Real.pi * I : ℂ))⁻¹ *
      rectBoundaryIntegral (fun w ↦ F w * ((x : ℂ) ^ w / w)) (-δ) c (-T) T := by
  rw [perronRectVerticalIntegral_def, perronRectVerticalIntegral_def,
    perronRectHorizontalIntegral_def, perronRectHorizontalIntegral_def, rectBoundaryIntegral]
  simp only [TauCeti.perronIntegrand_def]
  have hfac : ((2 * Real.pi * I : ℂ))⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  rw [← hfac]; ring

/-- **Rectangular contour shift across a single simple pole at `0`.** If `F` is holomorphic on
the closed rectangle `[-δ, c] × [-T, T]` (`δ, c, T, x > 0`), shifting the vertical Perron contour
from `Re w = c` to `Re w = -δ` picks up the residue `F 0`. -/
theorem perron_rect_shift_one_pole {F : ℂ → ℂ} {x δ c T : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hT : 0 < T) (hx : 0 < x)
    (hF : DifferentiableOn ℂ F (Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T)) :
    perronRectVerticalIntegral F x c T - perronRectVerticalIntegral F x (-δ) T -
      perronRectHorizontalIntegral F x (-δ) c T +
      perronRectHorizontalIntegral F x (-δ) c (-T) = F 0 := by
  have hcpow : Differentiable ℂ (fun w : ℂ ↦ (x : ℂ) ^ w) :=
    differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hres := rectBoundaryIntegral_div_sub (g := fun w ↦ F w * (x : ℂ) ^ w)
    (a := -δ) (b := c) (y₁ := -T) (y₂ := T) (w₀ := 0)
    (by simp [hδ]) (by simp [hc]) (by simp [hT]) (by simp [hT]) (hF.mul hcpow.differentiableOn)
  simp only [sub_zero, Complex.cpow_zero, mul_one, mul_div_assoc] at hres
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [perronRect_combo_eq, hres, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- **Rectangular contour shift across two simple poles at `0` and `w₀`.** If
`F(w) = H(w) + (w - w₀)⁻¹` on `[-δ, c] × [-T, T]` with `H` holomorphic and `w₀ ≠ 0` inside the
open rectangle, shifting the vertical Perron contour picks up `F 0 + x ^ w₀ / w₀`. -/
theorem perron_rect_shift_two_poles {F H : ℂ → ℂ} {x δ c T : ℝ} {w₀ : ℂ}
    (hδ : 0 < δ) (hc : 0 < c) (hT : 0 < T) (hx : 0 < x)
    (hw₀_re_lo : -δ < w₀.re) (hw₀_re_hi : w₀.re < c)
    (hw₀_im_lo : -T < w₀.im) (hw₀_im_hi : w₀.im < T) (hw₀_ne : w₀ ≠ 0)
    (hH : DifferentiableOn ℂ H (Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T))
    (hF : ∀ w ∈ Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T, w ≠ w₀ → F w = H w + (w - w₀)⁻¹) :
    perronRectVerticalIntegral F x c T - perronRectVerticalIntegral F x (-δ) T -
      perronRectHorizontalIntegral F x (-δ) c T +
      perronRectHorizontalIntegral F x (-δ) c (-T) = F 0 + (x : ℂ) ^ w₀ / w₀ := by
  have hcpow : Differentiable ℂ (fun w : ℂ ↦ (x : ℂ) ^ w) :=
    differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  let g₁ : ℂ → ℂ := fun w ↦ (H w - w₀⁻¹) * (x : ℂ) ^ w
  let g₂ : ℂ → ℂ := fun w ↦ (x : ℂ) ^ w / w₀
  have hg₁ : DifferentiableOn ℂ g₁ (Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T) :=
    (hH.sub (differentiableOn_const _)).mul hcpow.differentiableOn
  have hg₂ : DifferentiableOn ℂ g₂ (Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T) :=
    hcpow.differentiableOn.div_const w₀
  have h0_mem : (0 : ℂ) ∈ Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hF0 : F 0 = H 0 - w₀⁻¹ := by
    rw [hF 0 h0_mem hw₀_ne.symm, zero_sub, inv_neg, sub_eq_add_neg]
  have hne0 : ∀ w : ℂ, (w.re = -δ ∨ w.re = c ∨ w.im = -T ∨ w.im = T) → w ≠ 0 := by
    rintro w (h | h | h | h) rfl <;> simp at h <;> linarith
  have hnew : ∀ w : ℂ, (w.re = -δ ∨ w.re = c ∨ w.im = -T ∨ w.im = T) → w ≠ w₀ := by
    rintro w (h | h | h | h) rfl <;> linarith
  have hadd := rectBoundaryIntegral_add_of_eq (a := -δ) (b := c) (y₁ := -T) (y₂ := T)
    (f := fun w ↦ F w * ((x : ℂ) ^ w / w))
    (g₁ := fun w ↦ g₁ w / (w - 0)) (g₂ := fun w ↦ g₂ w / (w - w₀))
    (fun p hp u v hmem ↦ (hg₁.continuousOn.comp hp.continuousOn fun t ht ↦ (hmem t ht).1).div
      (hp.continuousOn.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (hne0 _ (hmem t ht).2))
    (fun p hp u v hmem ↦ (hg₂.continuousOn.comp hp.continuousOn fun t ht ↦ (hmem t ht).1).div
      (hp.continuousOn.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (hnew _ (hmem t ht).2))
    (fun w hmem hbd ↦ by
      rw [hF w hmem (hnew w hbd)]
      dsimp only [g₁, g₂]
      have h1 := hne0 w hbd; have h2 := sub_ne_zero.mpr (hnew w hbd)
      field_simp [h1, h2, hw₀_ne]; ring)
  have hres₁ := rectBoundaryIntegral_div_sub (g := g₁) (a := -δ) (b := c) (y₁ := -T) (y₂ := T)
    (w₀ := 0) (by simp [hδ]) (by simp [hc]) (by simp [hT]) (by simp [hT]) hg₁
  have hres₂ := rectBoundaryIntegral_div_sub (g := g₂) (a := -δ) (b := c) (y₁ := -T) (y₂ := T)
    (w₀ := w₀) hw₀_re_lo hw₀_re_hi hw₀_im_lo hw₀_im_hi hg₂
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [perronRect_combo_eq, hadd, hres₁, hres₂, show g₁ 0 = F 0 by simp [g₁, hF0],
    show g₂ w₀ = (x : ℂ) ^ w₀ / w₀ from rfl, ← mul_add, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-! ### 4. Contour Side Integral Estimates -/

/-- **Left vertical contour side estimate.** On `Re w = -δ` (`0 < δ ≤ T`), a uniform bound `M` on
`‖F(-δ + i u)‖` gives
`‖perronRectVerticalIntegral F x (-δ) T‖ ≤ M * x ^ (-δ) * (1 + log (T / δ)) / π`. -/
theorem norm_perronRectVerticalIntegral_neg_le {F : ℂ → ℂ} {x δ T M : ℝ}
    (hδ : 0 < δ) (hT : δ ≤ T) (hx : 1 ≤ x) (hM : 0 ≤ M)
    (hF : ∀ u ∈ Set.Icc (-T) T, ‖F ((-δ : ℂ) + u * Complex.I)‖ ≤ M) :
    ‖perronRectVerticalIntegral F x (-δ) T‖ ≤
      M * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hT_pos : 0 < T := lt_of_lt_of_le hδ hT
  have hnorm_pi : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcont_sq : Continuous (fun u : ℝ ↦ (Real.sqrt (δ ^ 2 + u ^ 2))⁻¹) :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).inv₀ fun u ↦
      (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg u))).ne'
  have hint_mid : ∫ u in (-δ)..δ, (Real.sqrt (δ ^ 2 + u ^ 2))⁻¹ ≤ 2 := by
    calc ∫ u in (-δ)..δ, (Real.sqrt (δ ^ 2 + u ^ 2))⁻¹
        ≤ ∫ _ in (-δ)..δ, δ⁻¹ :=
            intervalIntegral.integral_mono_on (by linarith) (hcont_sq.intervalIntegrable _ _)
              intervalIntegrable_const fun u _ ↦
                inv_anti₀ hδ ((Real.sqrt_sq hδ.le).symm.le.trans
                  (Real.sqrt_le_sqrt (by linarith [sq_nonneg u])))
      _ = 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hδ.ne']; ring
  have hint_pos : ∫ u in δ..T, (Real.sqrt (δ ^ 2 + u ^ 2))⁻¹ ≤ Real.log (T / δ) := by
    have hcont_inv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.uIcc δ T) :=
      continuousOn_id.inv₀ fun u hu ↦ by rw [Set.uIcc_of_le hT] at hu; simp; linarith [hu.1]
    have hlog_int : ∫ u in δ..T, u⁻¹ = Real.log (T / δ) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log)
        (fun u hu ↦ Real.hasDerivAt_log (by rw [Set.uIcc_of_le hT] at hu; linarith [hu.1]))
        hcont_inv.intervalIntegrable, ← Real.log_div hT_pos.ne' hδ.ne']
    rw [← hlog_int]
    exact intervalIntegral.integral_mono_on hT (hcont_sq.intervalIntegrable _ _)
      hcont_inv.intervalIntegrable fun u hu ↦
        inv_anti₀ (lt_of_lt_of_le hδ hu.1) ((Real.sqrt_sq (lt_of_lt_of_le hδ hu.1).le).symm.le.trans
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])))
  have hint_neg : ∫ u in (-T)..(-δ), (Real.sqrt (δ ^ 2 + u ^ 2))⁻¹ ≤ Real.log (T / δ) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ ↦ (Real.sqrt (δ ^ 2 + u ^ 2))⁻¹) (a := -T) (b := -δ)
    simp only [neg_neg, neg_sq] at h
    rw [h]; exact hint_pos
  have hint_all : ∫ u in (-T)..T, (Real.sqrt (δ ^ 2 + u ^ 2))⁻¹ ≤ 2 * (1 + Real.log (T / δ)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -T) (b := -δ)
      (c := δ) (hcont_sq.intervalIntegrable _ _) (hcont_sq.intervalIntegrable _ _)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -T) (b := δ)
      (c := T) (hcont_sq.intervalIntegrable _ _) (hcont_sq.intervalIntegrable _ _)
    linarith
  rw [perronRectVerticalIntegral_def, norm_mul, hnorm_pi]
  calc (2 * Real.pi)⁻¹ *
        ‖∫ u in -T..T, F (((-δ : ℝ) : ℂ) + u * Complex.I) * TauCeti.perronIntegrand x (-δ) u‖
      ≤ (2 * Real.pi)⁻¹ * ∫ u in -T..T, (M * x ^ (-δ)) * (Real.sqrt (δ ^ 2 + u ^ 2))⁻¹ := by
          gcongr
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (.of_forall fun u hu ↦ ?_) ((continuous_const.mul hcont_sq).intervalIntegrable _ _)
          rw [norm_mul, TauCeti.norm_perronIntegrand hx_pos, neg_sq, div_eq_mul_inv, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by simpa using hF u ⟨hu.1.le, hu.2⟩)
              (Real.rpow_nonneg hx_pos.le (-δ))) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (2 * Real.pi)⁻¹ * ((M * x ^ (-δ)) * ∫ u in -T..T, (Real.sqrt (δ ^ 2 + u ^ 2))⁻¹) := by
          rw [intervalIntegral.integral_const_mul]
    _ ≤ (2 * Real.pi)⁻¹ * ((M * x ^ (-δ)) * (2 * (1 + Real.log (T / δ)))) := by gcongr
    _ = M * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi := by ring

/-- **Horizontal contour side estimate.** On a horizontal segment `σ ∈ [-δ, c]` at height `y ≠ 0`,
a uniform bound `M` on `‖F(σ + i y)‖` gives
`‖perronRectHorizontalIntegral F x (-δ) c y‖ ≤ M * x ^ c / (2 * π * |y| * log x)`. -/
theorem norm_perronRectHorizontalIntegral_le {F : ℂ → ℂ} {x δ c y M : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hy : 0 < |y|) (hx : 1 < x) (hM : 0 ≤ M)
    (hF : ∀ σ ∈ Set.Icc (-δ) c, ‖F ((σ : ℂ) + y * Complex.I)‖ ≤ M) :
    ‖perronRectHorizontalIntegral F x (-δ) c y‖ ≤
      M * x ^ c / (2 * Real.pi * |y| * Real.log x) := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hnorm_pi : ‖((2 * Real.pi * Complex.I : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one,
      show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_rpow : ∫ σ in (-δ)..c, x ^ σ = (x ^ c - x ^ (-δ)) / Real.log x := by
    have hderiv : ∀ σ ∈ Set.uIcc (-δ) c,
        HasDerivAt (fun u : ℝ ↦ x ^ u / Real.log x) (x ^ σ) σ := fun σ _ ↦ by
      refine (((hasDerivAt_id σ).const_rpow hx_pos).div_const (Real.log x)).congr_deriv ?_
      simp only [id_eq]; field_simp [hlogx.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_const_rpow hx_pos.ne').intervalIntegrable _ _), sub_div]
  rw [perronRectHorizontalIntegral_def, norm_mul, hnorm_pi]
  calc (2 * Real.pi)⁻¹ *
        ‖∫ σ in (-δ)..c, F ((σ : ℂ) + y * Complex.I) *
          ((x : ℂ) ^ ((σ : ℂ) + y * Complex.I) / ((σ : ℂ) + y * Complex.I))‖
      ≤ (2 * Real.pi)⁻¹ * ∫ σ in (-δ)..c, (M / |y|) * x ^ σ := by
          gcongr
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (.of_forall fun σ hσ ↦ ?_)
            ((continuous_const.mul (Real.continuous_const_rpow hx_pos.ne')).intervalIntegrable _ _)
          rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
            add_zero]
          have hden : |y| ≤ ‖(σ : ℂ) + y * Complex.I‖ := by
            simpa using Complex.abs_im_le_norm ((σ : ℂ) + y * Complex.I)
          exact (mul_le_mul (hF σ ⟨hσ.1.le, hσ.2⟩)
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le σ) hy hden)
            (by positivity) hM).trans_eq (by ring)
    _ = (2 * Real.pi)⁻¹ * ((M / |y|) * ((x ^ c - x ^ (-δ)) / Real.log x)) := by
          rw [intervalIntegral.integral_const_mul, hint_rpow]
    _ ≤ (2 * Real.pi)⁻¹ * ((M / |y|) * (x ^ c / Real.log x)) := by
          gcongr; linarith [Real.rpow_pos_of_pos hx_pos (-δ)]
    _ = M * x ^ c / (2 * Real.pi * |y| * Real.log x) := by ring

end ContourShift

end TauCeti.LFunctions
