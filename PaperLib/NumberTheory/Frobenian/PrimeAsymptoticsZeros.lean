module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
public import PaperLib.NumberTheory.Frobenian.PrimeAsymptoticsContour
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ClassFieldHecke.AbelianChebotarevAux
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Ray-Class Von Mangoldt Bound and Critical-Strip Zero-Sum Estimate

This module establishes the two technical auxiliary bounds required in the effective Prime Number
Theorem for ray-class characters (`NumberTheory.exists_abs_rayClassLogDeriv_sum_sub_le`):

* `NumberTheory.norm_rayClassLogDerivCoeff_le`: uniform bound
  `‖rayClassLogDerivCoeff χ n‖ ≤ [E : ℚ] * ArithmeticFunction.vonMangoldt n` via fiber-counting
  over rational primes and inertia degrees (`TauCeti.normCoeff_eq_sum_normFiber`).
* `NumberTheory.rayClassHeckeL_eq_zero_of_analyticOrderNatAt_ne_zero`,
  `NumberTheory.finset_sum_analyticOrderNatAt_le_bandZeroCount`: non-vanishing-order conversion
  and local band zero-count inequality against `TauCeti.LFunctions.rayClassBandZeroCount`.
* `NumberTheory.sum_zeros_side_le`: dyadic/unit-band summation bound for critical-strip zeros
  above height `T_lo ≥ 1` weighted by `bilatLaplace (trapWeight δ)`, using
  `NumberTheory.log_add_four_le_eight_rpow` and
  `NumberTheory.summable_succ_rpow_neg_three_halves`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField nonZeroDivisors Pointwise Topology

namespace NumberTheory

/-- Uniform von Mangoldt bound on ray-class logarithmic-derivative coefficients:
for any number field `E`, modulus `𝔪`, ray class character `χ : RayClassCharacter 𝔪`, and `n : ℕ`,
`‖rayClassLogDerivCoeff χ n‖ ≤ [E : ℚ] * Λ(n)`. -/
theorem norm_rayClassLogDerivCoeff_le (E : Type) [Field E] [NumberField E]
    {𝔪 : Modulus E} (χ : RayClassCharacter 𝔪) (n : ℕ) :
    ‖rayClassLogDerivCoeff χ n‖ ≤
      (Module.finrank ℚ E : ℝ) * ArithmeticFunction.vonMangoldt n := by
  classical
  set fn :=
    (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction
  rw [rayClassLogDerivCoeff_def, TauCeti.normCoeff_eq_sum_normFiber]
  set S := (TauCeti.normFiber E n).filter fun A ↦ fn.vonMangoldtTransform A ≠ 0
  have hS : ∑ A ∈ TauCeti.normFiber E n, fn.vonMangoldtTransform A =
      ∑ A ∈ S, fn.vonMangoldtTransform A := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun A hA hnot ↦ by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hA, hne⟩)
  rw [hS]
  rcases S.eq_empty_or_nonempty with hEmp | ⟨A₀, hA₀⟩
  · rw [hEmp, Finset.sum_empty, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  · have hA₀_mem := Finset.mem_filter.mp hA₀
    obtain ⟨I₀, k₀, hI₀_prime, hk₀_pos, hI₀k₀⟩ :=
      ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff fn).mp hA₀_mem.2).1
    let instI0Prime : I₀.IsPrime := Ideal.isPrime_of_prime hI₀_prime
    let P₀ : HeightOneSpectrum (𝓞 E) := ⟨I₀, instI0Prime, hI₀_prime.ne_zero⟩
    set p : ℕ := TauCeti.rationalPrimeBelow P₀
    have hp_prime : p.Prime := TauCeti.prime_rationalPrimeBelow P₀
    have hn_eq : n = p ^ (Ideal.inertiaDeg I₀ ℤ * k₀) := by
      have hAn := (TauCeti.mem_normFiber E).mp hA₀_mem.1
      rw [← hAn, ← hI₀k₀, map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow P₀, ← pow_mul]
    have hexp_pos : Ideal.inertiaDeg I₀ ℤ * k₀ ≠ 0 :=
      (mul_pos (Ideal.inertiaDeg_pos I₀ ℤ) hk₀_pos).ne'
    have hΛ : ArithmeticFunction.vonMangoldt n = Real.log p := by
      rw [hn_eq, ArithmeticFunction.vonMangoldt_apply_pow hexp_pos,
        ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
    rw [hΛ]
    let instPZ_prime : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp_prime.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp_prime)
    have hpZ_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      simp [hp_prime.ne_zero]
    let instPZ_max : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
      instPZ_prime.isMaximal hpZ_ne
    have hmap : ∀ A ∈ S,
        ∃ I ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 E),
        ∃ k : ℕ, 0 < k ∧ I ^ k = A.1 ∧
          ‖fn.vonMangoldtTransform A‖ ≤ (I.inertiaDeg ℤ : ℝ) * Real.log p := fun A hA ↦ by
      have hA_mem := Finset.mem_filter.mp hA
      obtain ⟨I, k, hI_prime, hk_pos, hIk⟩ :=
        ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff fn).mp hA_mem.2).1
      let instIPrime : I.IsPrime := Ideal.isPrime_of_prime hI_prime
      let P : HeightOneSpectrum (𝓞 E) := ⟨I, instIPrime, hI_prime.ne_zero⟩
      set q : ℕ := TauCeti.rationalPrimeBelow P
      have hq_prime : q.Prime := TauCeti.prime_rationalPrimeBelow P
      have hn_q : n = q ^ (Ideal.inertiaDeg I ℤ * k) := by
        have hAn := (TauCeti.mem_normFiber E).mp hA_mem.1
        rw [← hAn, ← hIk, map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow P, ← pow_mul]
      have hqp : q = p := by
        have hdvd : q ∣ p ^ (Ideal.inertiaDeg I₀ ℤ * k₀) := by
          rw [← hn_eq, hn_q]
          exact dvd_pow_self q (mul_pos (Ideal.inertiaDeg_pos I ℤ) hk_pos).ne'
        exact (hp_prime.eq_one_or_self_of_dvd q (hq_prime.dvd_of_dvd_pow hdvd)).resolve_left
          hq_prime.ne_one
      have hunder : Ideal.under ℤ I = Ideal.span {(p : ℤ)} := by
        have h := TauCeti.under_eq_span_rationalPrimeBelow P
        rwa [show TauCeti.rationalPrimeBelow P = q from rfl, hqp] at h
      have hI_mem : I ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 E) :=
        (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)).mpr
          ⟨P.isPrime, ⟨hunder.symm⟩⟩
      let P1 : (Ideal (𝓞 E))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI_prime.ne_zero⟩
      have hA_eq : A = P1 ^ k := Subtype.ext (by simp [P1, hIk])
      have hbd : ‖fn.vonMangoldtTransform A‖ ≤ (I.inertiaDeg ℤ : ℝ) * Real.log p := by
        rw [hA_eq,
          IdealArithmeticFunction.vonMangoldtTransform_apply_prime_pow fn hI_prime hk_pos,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlog_eq : Real.log (Ideal.absNorm I) = (I.inertiaDeg ℤ : ℝ) * Real.log p := by
          rw [show Ideal.absNorm I = Ideal.absNorm P.asIdeal from rfl,
            TauCeti.absNorm_eq_rationalPrimeBelow_pow P,
            show TauCeti.rationalPrimeBelow P = q from rfl, hqp, Nat.cast_pow, Real.log_pow]
        have hlog_nn : 0 ≤ Real.log (Ideal.absNorm I) := by
          rw [hlog_eq]
          positivity [Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_lt.le)]
        rw [abs_of_nonneg hlog_nn, ← hlog_eq]
        refine (mul_le_mul_of_nonneg_right ?_ hlog_nn).trans_eq (one_mul _)
        dsimp only [fn]; rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.norm_le_one _
      exact ⟨I, hI_mem, k, hk_pos, hIk, hbd⟩
    choose f hf_mem fk hfk_pos hfk_eq hf_bd using fun A : S ↦ hmap A.1 A.2
    have hf_inj : Function.Injective f := by
      intro A₁ A₂ heq
      have h1 : Ideal.absNorm (A₁.1 : Ideal (𝓞 E)) = n :=
        (TauCeti.mem_normFiber E).mp (Finset.mem_filter.mp A₁.2).1
      have h2 : Ideal.absNorm (A₂.1 : Ideal (𝓞 E)) = n :=
        (TauCeti.mem_normFiber E).mp (Finset.mem_filter.mp A₂.2).1
      have hN1 : 1 < Ideal.absNorm (f A₁) := by
        have hmem := (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)).mp (hf_mem A₁)
        let instLies : (f A₁).LiesOver (Ideal.span {(p : ℤ)}) := hmem.2
        let P : HeightOneSpectrum (𝓞 E) :=
          ⟨f A₁, hmem.1, Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)})
            hpZ_ne (f A₁)⟩
        exact NumberField.HeightOneSpectrum.one_lt_absNorm P
      have hpow : Ideal.absNorm (f A₁) ^ fk A₁ = Ideal.absNorm (f A₁) ^ fk A₂ := by
        rw [← map_pow, hfk_eq A₁, h1, ← h2, ← hfk_eq A₂, heq, map_pow]
      have hk_eq : fk A₁ = fk A₂ := Nat.pow_right_injective hN1 hpow
      exact Subtype.ext (Subtype.ext (by rw [← hfk_eq A₁, ← hfk_eq A₂, heq, hk_eq]))
    have hsum_norm : ∑ A ∈ S, ‖fn.vonMangoldtTransform A‖ ≤
        ∑ I ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 E),
          (I.inertiaDeg ℤ : ℝ) * Real.log p := by
      rw [← Finset.sum_coe_sort S]
      have h1 : ∑ A : S, ‖fn.vonMangoldtTransform A.1‖ ≤
          ∑ A : S, ((f A).inertiaDeg ℤ : ℝ) * Real.log p :=
        Finset.sum_le_sum fun A _ ↦ hf_bd A
      refine h1.trans ?_
      have himg : ∑ A : S, ((f A).inertiaDeg ℤ : ℝ) * Real.log p =
          ∑ I ∈ Finset.univ.image f, (I.inertiaDeg ℤ : ℝ) * Real.log p :=
        (Finset.sum_image (f := fun I : Ideal (𝓞 E) ↦ (I.inertiaDeg ℤ : ℝ) * Real.log p)
          (s := Finset.univ) (g := f) (fun a _ b _ h ↦ hf_inj h)).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun I hI ↦ by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hI; exact hf_mem A)
        fun I _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_lt.le))
    have hsum_deg :
        ∑ I ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 E), I.inertiaDeg ℤ ≤
          Module.finrank ℚ E := by
      let instFintypePrimes : Fintype ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 E)) :=
        Fintype.ofFinite _
      have hid := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 E)
      rw [← IsFractionRing.finrank_eq ℤ ℚ (𝓞 E) E] at hid
      rw [← hid]
      calc ∑ I ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 E), I.inertiaDeg ℤ
          = ∑ P : (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 E), P.1.inertiaDeg ℤ := by
              symm
              refine Finset.sum_bij (fun P _ ↦ P.1)
                (fun P _ ↦ (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)).mpr P.2)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun I hI ↦ ⟨⟨I, (IsDedekindDomain.mem_primesOverFinset_iff hpZ_ne (𝓞 E)).mp hI⟩,
                  Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        _ ≤ ∑ P : (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 E),
              P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ := by
            refine Finset.sum_le_sum fun P _ ↦ ?_
            have hP_prime : P.1.IsPrime := P.2.1
            have hP_over : P.1.LiesOver (Ideal.span {(p : ℤ)}) := P.2.2
            exact Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos (R := ℤ) (q := P.1))
    calc ‖∑ A ∈ S, fn.vonMangoldtTransform A‖
        ≤ ∑ A ∈ S, ‖fn.vonMangoldtTransform A‖ := norm_sum_le _ _
      _ ≤ ∑ I ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 E),
            (I.inertiaDeg ℤ : ℝ) * Real.log p := hsum_norm
      _ = (∑ I ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 E),
              (I.inertiaDeg ℤ : ℝ)) * Real.log p := (Finset.sum_mul _ _ _).symm
      _ ≤ (Module.finrank ℚ E : ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_deg)
            (Real.log_nonneg (Nat.one_le_cast.mpr hp_prime.one_lt.le))

/-- Any point `ρ ≠ 1` where `analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0` is a zero of
`rayClassHeckeL χ`. -/
theorem rayClassHeckeL_eq_zero_of_analyticOrderNatAt_ne_zero {E : Type}
    [Field E] [NumberField E] {𝔪 : Modulus E} (χ : RayClassCharacter 𝔪) {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hne : analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0) : rayClassHeckeL χ ρ = 0 := by
  by_contra hz
  have h0 := (NumberField.Chebotarev.analyticOnNhd_rayClassHeckeL_compl_one χ ρ
    hρ1).analyticOrderAt_eq_zero.mpr hz
  exact hne (by simp [analyticOrderNatAt, h0])

/-- The total analytic vanishing order of `rayClassHeckeL χ` on any finite subset of the unit
horizontal band `criticalHorizontalBand t 1` is at most `rayClassBandZeroCount χ t 1`. -/
theorem finset_sum_analyticOrderNatAt_le_bandZeroCount {E : Type} [Field E] [NumberField E]
    {𝔪 : Modulus E} (χ : RayClassCharacter 𝔪) {t : ℝ} {S : Finset ℂ}
    (hS : ∀ ρ ∈ S, ρ ∈ criticalHorizontalBand t 1) :
    (∑ ρ ∈ S, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
      (rayClassBandZeroCount χ t 1 : ℝ) := by
  classical
  norm_cast; rw [rayClassBandZeroCount_def]
  have hbd : Bornology.IsBounded (criticalHorizontalBand t 1) :=
    (isBounded_zeroBox 0 (|t| + 1)).subset fun ρ hρ ↦ by
      obtain ⟨h0, h1, him⟩ := (mem_criticalHorizontalBand_iff t 1 ρ).mp hρ
      refine (mem_zeroBox_iff 0 (|t| + 1) ρ).mpr ⟨h0.le, h1.le, ?_⟩
      linarith [abs_sub_abs_le_abs_sub ρ.im t]
  have hfm : MeromorphicOn (rayClassHeckeL χ) Set.univ := by
    rw [rayClassHeckeL_def]; exact (meromorphicNFOn_heckeLFunctionC _).meromorphicOn
  have hfin := TauCeti.zeroCount_support_finite
    (MeromorphicOn.divisor_finite_inter_support (f := rayClassHeckeL χ) hbd (subset_univ _))
  rw [TauCeti.zeroCount_def, finsum_mem_eq_sum _ hfin]
  have hS1 : (1 : ℂ) ∉ S := fun h ↦ by
    have hlt := ((mem_criticalHorizontalBand_iff t 1 1).mp (hS 1 h)).2.1; simp at hlt
  have hdiv : ∀ ρ ∈ S, (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat =
      analyticOrderNatAt (rayClassHeckeL χ) ρ := fun ρ hρ ↦ by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hfm
      (NumberField.Chebotarev.analyticOnNhd_rayClassHeckeL_compl_one χ ρ fun h ↦ hS1 (h ▸ hρ))
      (Set.mem_univ ρ), Int.toNat_natCast]
  set S' := S.filter fun ρ ↦ analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0
  have heq : ∑ ρ ∈ S, analyticOrderNatAt (rayClassHeckeL χ) ρ =
      ∑ ρ ∈ S', (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat := by
    rw [← Finset.sum_filter_of_ne (p := fun ρ ↦ analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0)
      fun _ _ h ↦ h]
    exact Finset.sum_congr rfl fun ρ hρ ↦ (hdiv ρ (Finset.mem_filter.mp hρ).1).symm
  rw [heq]
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ hfin.mem_toFinset.mpr ?_
  obtain ⟨hρS, hne⟩ := Finset.mem_filter.mp hρ
  exact ⟨hS ρ hρS, by rw [Function.mem_support, hdiv ρ hρS]; exact hne⟩

/-- Unit-band zero summation bound for `rayClassHeckeL χ` above height `T_lo ≥ 1` on either half
plane (`sgn = 1` or `sgn = -1`), weighted by
`a_X * ‖ord(ρ) * bilatLaplace (trapWeight δ) (-ρ a_X)‖`. -/
theorem sum_zeros_side_le {E : Type} [Field E] [NumberField E]
    {𝔪 : Modulus E} (χ : RayClassCharacter 𝔪) {C_LO δ a_X η M T_lo sgn : ℝ}
    (hCLO : 0 < C_LO) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (haX : 1 ≤ a_X) (hη : δ * a_X = η)
    (hη_pos : 0 < η) (hM : 0 ≤ M) (hT : 1 ≤ T_lo) (hsgn : sgn = 1 ∨ sgn = -1)
    (hband : ∀ t : ℝ, (rayClassBandZeroCount χ t 1 : ℝ) ≤
      C_LO * (Real.log (modulusAnalyticConductor E 𝔪 : ℝ) +
        (Module.finrank ℚ E : ℝ) * Real.log (|t| + 3)))
    {S : Finset ℂ}
    (hS : ∀ ρ ∈ S, ρ ∈ criticalStrip ∧ T_lo ≤ sgn * ρ.im ∧ 1 < sgn * ρ.im ∧
      Real.exp (ρ.re * a_X) ≤ M) :
    ∑ ρ ∈ S, a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖ ≤
      (24 * M / η) * C_LO *
        (Real.log (modulusAnalyticConductor E 𝔪 : ℝ) + 8 * (Module.finrank ℚ E : ℝ)) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) * T_lo ^ (-(1 / 4 : ℝ)) := by
  classical
  set Q : ℝ := (modulusAnalyticConductor E 𝔪 : ℝ)
  set nE : ℕ := Module.finrank ℚ E
  have hQ1 : 1 ≤ Q := Nat.one_le_cast.mpr (one_le_modulusAnalyticConductor E 𝔪)
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  set S' := S.filter fun ρ ↦ analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0
  have hdrop : ∑ ρ ∈ S, a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
      bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖ =
      ∑ ρ ∈ S', a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
        bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot ↦ ?_
    have h0 : analyticOrderNatAt (rayClassHeckeL χ) ρ = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hρ, hne⟩)
    simp [h0]
  rw [hdrop]
  let kidx (ρ : ℂ) : ℕ := Nat.floor (sgn * ρ.im)
  set Khi : ℕ := S'.sup kidx + 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := kidx) (t := Finset.range Khi) fun ρ hρ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := kidx) hρ))]
  have hk_step : ∀ k ∈ Finset.range Khi,
      ∑ ρ ∈ S'.filter (fun ρ ↦ kidx ρ = k),
        a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖ ≤
      ((24 * M / η) * C_LO * (Real.log Q + 8 * (nE : ℝ)) *
        T_lo ^ (-(1 / 4 : ℝ))) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun k _ ↦ by
    rcases (S'.filter (fun ρ ↦ kidx ρ = k)).eq_empty_or_nonempty with hEmp | ⟨ρ₀, hρ₀⟩
    · rw [hEmp, Finset.sum_empty]; positivity
    · have hk1 : 1 ≤ k := by
        obtain ⟨hρ₀', hk⟩ := Finset.mem_filter.mp hρ₀
        have hgt := (hS ρ₀ (Finset.mem_filter.mp hρ₀').1).2.2.1
        rw [← hk]; exact Nat.le_floor (by exact_mod_cast hgt.le)
      have hk_T : T_lo / 2 ≤ (k : ℝ) := by
        obtain ⟨hρ₀', hk⟩ := Finset.mem_filter.mp hρ₀
        have hTρ := (hS ρ₀ (Finset.mem_filter.mp hρ₀').1).2.1
        have hlt : sgn * ρ₀.im < (k : ℝ) + 1 := hk ▸ Nat.lt_floor_add_one _
        rcases le_or_gt T_lo 2 with hT2 | hT2
        · linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk1]
        · linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hterm_le : ∀ ρ ∈ S'.filter (fun ρ ↦ kidx ρ = k),
          a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
            bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖ ≤
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
            (4 * M / (η * (k : ℝ) ^ 2)) := fun ρ hρ ↦ by
        obtain ⟨hρ', hk⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hcs, _, hgt, hexpM⟩ := hS ρ (Finset.mem_filter.mp hρ').1
        have hcs' := (mem_criticalStrip_iff ρ).mp hcs
        have hk_le : (k : ℝ) ≤ sgn * ρ.im := hk ▸ Nat.floor_le (by linarith)
        have him_ge : (k : ℝ) ≤ |ρ.im| := by
          rcases hsgn with rfl | rfl
          · exact (by linarith : (k : ℝ) ≤ ρ.im).trans (le_abs_self _)
          · exact (by linarith : (k : ℝ) ≤ -ρ.im).trans (neg_le_abs _)
        have hnorm_ge : (k : ℝ) * a_X ≤ ‖ρ * (a_X : ℂ)‖ :=
          (mul_le_mul_of_nonneg_right him_ge (by linarith)).trans
            ((by simp [abs_mul, abs_of_pos (by linarith : 0 < a_X)] :
              |ρ.im| * a_X = |(ρ * (a_X : ℂ)).im|).trans_le (Complex.abs_im_le_norm _))
        have hbl := norm_bilatLaplace_trapWeight_neg_le_div_norm_sq hδ0 hδ1
          (z := ρ * (a_X : ℂ)) (by simp only [Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]; positivity [hcs'.1])
        have hre_eq : (ρ * (a_X : ℂ)).re = ρ.re * a_X := by simp
        rw [hre_eq] at hbl
        have hden_eq : δ * ((k : ℝ) * a_X) ^ 2 = η * a_X * (k : ℝ) ^ 2 := by
          calc δ * ((k : ℝ) * a_X) ^ 2 = (δ * a_X) * a_X * (k : ℝ) ^ 2 := by ring
            _ = η * a_X * (k : ℝ) ^ 2 := by rw [hη]
        have hbl2 : ‖bilatLaplace (trapWeight δ) (-(ρ * (a_X : ℂ)))‖ ≤
            4 * M / (η * a_X * (k : ℝ) ^ 2) := by
          rw [← hden_eq]
          exact hbl.trans (div_le_div₀ (by positivity) (by gcongr) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm_ge 2) hδ0.le))
        rw [norm_mul, Complex.norm_natCast, show -ρ * (a_X : ℂ) = -(ρ * (a_X : ℂ)) by ring]
        calc a_X * ((analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
              ‖bilatLaplace (trapWeight δ) (-(ρ * (a_X : ℂ)))‖)
            ≤ a_X * ((analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
              (4 * M / (η * a_X * (k : ℝ) ^ 2))) := by gcongr
          _ = (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ) *
              (4 * M / (η * (k : ℝ) ^ 2)) := by
              have ha_ne : a_X ≠ 0 := by linarith
              field_simp [ha_ne]
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [← Finset.sum_mul]
      set ctr : ℝ := sgn * ((k : ℝ) + 1 / 2)
      have hcnt := finset_sum_analyticOrderNatAt_le_bandZeroCount χ (t := ctr)
        (S := S'.filter fun ρ ↦ kidx ρ = k) fun ρ hρ ↦ by
          obtain ⟨hρ', hk⟩ := Finset.mem_filter.mp hρ
          have hcs' := (mem_criticalStrip_iff ρ).mp (hS ρ (Finset.mem_filter.mp hρ').1).1
          have hk_lo : (k : ℝ) ≤ sgn * ρ.im := hk ▸ Nat.floor_le (by
            have hlt := (hS ρ (Finset.mem_filter.mp hρ').1).2.2.1; linarith)
          have hk_hi : sgn * ρ.im < (k : ℝ) + 1 := hk ▸ Nat.lt_floor_add_one _
          refine (mem_criticalHorizontalBand_iff ctr 1 ρ).mpr ⟨hcs'.1, hcs'.2, ?_⟩
          dsimp only [ctr]
          rcases hsgn with rfl | rfl <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hctr_abs : |ctr| + 3 ≤ (k : ℝ) + 4 := by
        dsimp only [ctr]
        rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul,
          abs_of_pos (by positivity)]
        linarith
      have hbd_cnt := hcnt.trans (hband ctr)
      have hbd_cnt' : (∑ ρ ∈ S'.filter fun ρ ↦ kidx ρ = k,
          (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
          C_LO * (Real.log Q + (nE : ℝ) * Real.log ((k : ℝ) + 4)) := by
        refine hbd_cnt.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [abs_nonneg ctr]) hctr_abs)
            (Nat.cast_nonneg _))) hCLO.le)
      have hk1_cast : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk_rpow : (k : ℝ) ^ (-(7 / 4 : ℝ)) ≤
          6 * T_lo ^ (-(1 / 4 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [show (k : ℝ) ^ (-(7 / 4 : ℝ)) =
            (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (-(3 / 2 : ℝ)) by
          rw [← Real.rpow_add hk_pos]; norm_num]
        have h1 : (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 2 * T_lo ^ (-(1 / 4 : ℝ)) := by
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hk_T
            (by norm_num : -(1 / 4 : ℝ) ≤ 0)
          have h2le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
              (Real.rpow_one 2)
          rw [div_eq_mul_inv T_lo 2, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg] at hpow
          exact hpow.trans ((mul_le_mul_of_nonneg_left h2le
            (Real.rpow_nonneg (by positivity) _)).trans_eq (mul_comm _ _))
        have h2 : (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have hk_half : ((k + 1 : ℕ) : ℝ) / 2 ≤ (k : ℝ) := by push_cast; linarith
          have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hk_half
            (by norm_num : -(3 / 2 : ℝ) ≤ 0)
          have h2le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
            have h2sq : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
              rw [← Real.rpow_add (by norm_num), show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num,
                Real.rpow_natCast]; norm_num
            nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (3 / 2 : ℝ)]
          rw [div_eq_mul_inv ((k + 1 : ℕ) : ℝ) 2, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg] at hpow
          exact hpow.trans ((mul_le_mul_of_nonneg_left h2le
            (Real.rpow_nonneg (by positivity) _)).trans_eq (mul_comm _ _))
        calc (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (-(3 / 2 : ℝ))
            ≤ (2 * T_lo ^ (-(1 / 4 : ℝ))) * (3 * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 6 * T_lo ^ (-(1 / 4 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
      have hdiv1 : 1 / (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (-(7 / 4 : ℝ)) :=
        (show 1 / (k : ℝ) ^ 2 = (k : ℝ) ^ (-(2 : ℝ)) by
          rw [Real.rpow_neg hk_pos.le, Real.rpow_two]; ring).trans_le
          (Real.rpow_le_rpow_of_exponent_le hk1_cast (by norm_num))
      have hdiv2 : ((k : ℝ) ^ (1 / 4 : ℝ)) / (k : ℝ) ^ 2 = (k : ℝ) ^ (-(7 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_sub hk_pos]; norm_num
      have hlog_bd : (Real.log Q + (nE : ℝ) * Real.log ((k : ℝ) + 4)) / (k : ℝ) ^ 2 ≤
          (Real.log Q + 8 * (nE : ℝ)) * (6 * T_lo ^ (-(1 / 4 : ℝ)) *
            ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
        rw [add_div]
        have hA := mul_le_mul_of_nonneg_left hdiv1 hlogQ_nn
        rw [← div_eq_mul_one_div] at hA
        have hB : (nE : ℝ) * Real.log ((k : ℝ) + 4) / (k : ℝ) ^ 2 ≤
            8 * (nE : ℝ) * (k : ℝ) ^ (-(7 / 4 : ℝ)) := by
          calc _ ≤ (nE : ℝ) * (8 * (k : ℝ) ^ (1 / 4 : ℝ)) / (k : ℝ) ^ 2 := by
                  gcongr; exact log_add_four_le_eight_rpow hk1_cast
            _ = 8 * (nE : ℝ) * (((k : ℝ) ^ (1 / 4 : ℝ)) / (k : ℝ) ^ 2) := by ring
            _ = _ := by rw [hdiv2]
        exact (add_le_add hA hB).trans ((by ring : Real.log Q * (k : ℝ) ^ (-(7 / 4 : ℝ)) +
          8 * (nE : ℝ) * (k : ℝ) ^ (-(7 / 4 : ℝ)) =
          (Real.log Q + 8 * (nE : ℝ)) * (k : ℝ) ^ (-(7 / 4 : ℝ))) ▸
          mul_le_mul_of_nonneg_left hk_rpow (by positivity))
      calc (∑ ρ ∈ S'.filter (fun ρ ↦ kidx ρ = k),
              (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) * (4 * M / (η * (k : ℝ) ^ 2))
          ≤ (C_LO * (Real.log Q + (nE : ℝ) * Real.log ((k : ℝ) + 4))) *
              (4 * M / (η * (k : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hbd_cnt' (by positivity)
        _ = (4 * M / η) * C_LO * ((Real.log Q + (nE : ℝ) * Real.log ((k : ℝ) + 4)) /
              (k : ℝ) ^ 2) := by field_simp [hη_pos.ne', hk_pos.ne']
        _ ≤ (4 * M / η) * C_LO * ((Real.log Q + 8 * (nE : ℝ)) * (6 * T_lo ^ (-(1 / 4 : ℝ)) *
              ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hlog_bd (by positivity)
        _ = ((24 * M / η) * C_LO * (Real.log Q + 8 * (nE : ℝ)) *
              T_lo ^ (-(1 / 4 : ℝ))) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  calc ∑ k ∈ Finset.range Khi, ∑ ρ ∈ S'.filter (fun ρ ↦ kidx ρ = k),
        a_X * ‖(analyticOrderNatAt (rayClassHeckeL χ) ρ : ℂ) *
          bilatLaplace (trapWeight δ) (-ρ * (a_X : ℂ))‖
      ≤ ∑ k ∈ Finset.range Khi, ((24 * M / η) * C_LO * (Real.log Q + 8 * (nE : ℝ)) *
          T_lo ^ (-(1 / 4 : ℝ))) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum hk_step
    _ = ((24 * M / η) * C_LO * (Real.log Q + 8 * (nE : ℝ)) * T_lo ^ (-(1 / 4 : ℝ))) *
          ∑ k ∈ Finset.range Khi, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (summable_succ_rpow_neg_three_halves.sum_le_tsum
          (Finset.range Khi) fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)

theorem finset_sum_Icc_eq_add_Ioc {α : Type*} [AddCommMonoid α] (g : ℕ → α)
    {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc 1 b, g n = ∑ n ∈ Finset.Icc 1 a, g n + ∑ n ∈ Finset.Ioc a b, g n := by
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    rw [Finset.mem_Icc] at hk1; rw [Finset.mem_Ioc] at hk2; omega)]

theorem rayClassLogDeriv_small_x_bound (E : Type) [Field E] [NumberField E]
    {𝔪 : Modulus E} (χ : RayClassCharacter 𝔪) {A₀ c C : ℝ} (hc : 0 < c) {x : ℝ} (hx : 2 ≤ x)
    (hbig : x ≤ Real.exp A₀)
    (hC_small_nn : 0 ≤ ((Module.finrank ℚ E : ℝ) * Chebyshev.psi (Real.exp A₀) + Real.exp A₀) *
      Real.exp (c * Real.sqrt A₀) / 2)
    (hC_small_le : ((Module.finrank ℚ E : ℝ) * Chebyshev.psi (Real.exp A₀) + Real.exp A₀) *
      Real.exp (c * Real.sqrt A₀) / 2 + 1 ≤ C) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n) -
      ({1} : Set (RayClassCharacter 𝔪)).indicator (fun _ ↦ (x : ℂ)) χ‖ ≤
    C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hlo : 2 ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) * Real.exp (c * Real.sqrt A₀) := by
    have hlog := Real.sqrt_le_sqrt
      ((Real.log_le_log (by linarith only [hx]) hbig).trans_eq (Real.log_exp A₀))
    refine hx.trans ((le_mul_of_one_le_right (by positivity) ?_).trans_eq (mul_assoc _ _ _).symm)
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hlog hc.le])
  have hnorm_sum : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n‖ ≤
      (Module.finrank ℚ E : ℝ) * Chebyshev.psi (Real.exp A₀) := by
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖rayClassLogDerivCoeff χ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Module.finrank ℚ E : ℝ) * ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum fun n _ ↦ norm_rayClassLogDerivCoeff_le E χ n
      _ = (Module.finrank ℚ E : ℝ) * Chebyshev.psi x := by
          rw [← Finset.mul_sum, Chebyshev.psi]; congr 1
      _ ≤ (Module.finrank ℚ E : ℝ) * Chebyshev.psi (Real.exp A₀) :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_mono hbig) (Nat.cast_nonneg _)
  have hmain_le : ‖({1} : Set (RayClassCharacter 𝔪)).indicator (fun _ ↦ (x : ℂ)) χ‖ ≤
      Real.exp A₀ := by
    by_cases hχ : χ = 1
    · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hχ), Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hx])]; exact hbig
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hχ), norm_zero]
      exact Real.exp_nonneg _
  set C_s := ((Module.finrank ℚ E : ℝ) * Chebyshev.psi (Real.exp A₀) + Real.exp A₀) *
    Real.exp (c * Real.sqrt A₀) / 2
  calc ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n) -
          ({1} : Set (RayClassCharacter 𝔪)).indicator (fun _ ↦ (x : ℂ)) χ‖
      ≤ ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, rayClassLogDerivCoeff χ n‖ +
          ‖({1} : Set (RayClassCharacter 𝔪)).indicator (fun _ ↦ (x : ℂ)) χ‖ := norm_sub_le _ _
    _ ≤ (Module.finrank ℚ E : ℝ) * Chebyshev.psi (Real.exp A₀) + Real.exp A₀ :=
        add_le_add hnorm_sum hmain_le
    _ = C_s * (2 / Real.exp (c * Real.sqrt A₀)) := by
        dsimp only [C_s]; field_simp [(Real.exp_pos _).ne']
    _ ≤ C_s * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.exp_pos _)).mpr hlo) hC_small_nn
    _ ≤ C * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC_small_le]) (by positivity)
    _ = C * x * Real.exp (-c * Real.sqrt (Real.log x)) := (mul_assoc _ _ _).symm

end NumberTheory
