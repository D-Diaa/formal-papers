/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum

import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Euler-Log Ideal Coefficients and Ordered Log-to-Euler Comparison

For every number field $K$ and every unitary ideal weight `w : TauCeti.UnitaryIdealWeight K`, this
module constructs the ideal-level Euler logarithm arithmetic function `eulerLogIdealFn w`, proves
its degree bound on norm fibers and its $L$-series identity on $\mathrm{Re}(s) > 1$, establishes
the uniform-in-$t$ comparison between norm-ordered local Euler logarithms and Dirichlet partial sums
on $\mathrm{Re}(s) = 1$, and transfers uniform-on-compacts Euler-log convergence to norm-ordered
Euler products with an arbitrary finite set of omitted primes.

## Main declarations

* `IdelicZeta.prime_pow_eq_iff`: uniqueness of prime-power factorization for height-one prime
  ideals.
* `IdelicZeta.eulerLogIdealFn`,
  `IdelicZeta.eulerLogIdealFn_apply_of_eq_pow`, `IdelicZeta.eulerLogIdealFn_primeIdealPow`,
  `IdelicZeta.eulerLogIdealFn_apply_of_not_isPrimePow`: the Euler logarithm ideal arithmetic
  function and its evaluation formulas.
* `IdelicZeta.norm_eulerLogIdealFn_le_one`, `IdelicZeta.norm_normCoeff_eulerLogIdealFn_le`,
  `IdelicZeta.LSeriesHasSum_normCoeff_eulerLogIdealFn`: norm and degree bounds and the
  $\mathrm{Re}(s) > 1$ $L$-series sum `w.1.primePowSum s`.
* `IdelicZeta.prod_primesLE_eq_filter_notMem_mul`: splitting norm-ordered prime products along a
  finite prime set.
* `IdelicZeta.tendstoUniformly_sum_log_eulerFactor_sub_sum_eulerLog`,
  `IdelicZeta.tendstoUniformlyOn_orderedEulerProduct_of_tendstoUniformlyOn_eulerLog`: uniform
  Euler-log to Dirichlet partial-sum comparison and norm-ordered Euler product transfer.
-/

public noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Metric
  NumberField Set TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField Real Topology nonZeroDivisors

attribute [local instance 10] Classical.propDecidable

namespace IdelicZeta

section EulerLogCoefficients

variable {K : Type*} [Field K] [NumberField K]

/-- Uniqueness of prime-power factorization for height-one prime ideals of `𝓞 K`. -/
theorem prime_pow_eq_iff {P Q : HeightOneSpectrum (𝓞 K)} {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    P.asIdeal ^ k = Q.asIdeal ^ m ↔ P = Q ∧ k = m := by
  constructor
  · intro h
    let A : IdealPrimePower K :=
      ⟨P.primeIdealPow k, P.asIdeal, k, Ideal.prime_of_isPrime P.ne_bot P.isPrime, hk,
        (coe_primeIdealPow P k).symm⟩
    have hP : primePowerBase A = P := HeightOneSpectrum.ext
      (primePowerBase_asIdeal_eq (Ideal.prime_of_isPrime P.ne_bot P.isPrime)
        (coe_primeIdealPow P k).symm)
    have hQ : primePowerBase A = Q := HeightOneSpectrum.ext
      (primePowerBase_asIdeal_eq (Ideal.prime_of_isPrime Q.ne_bot Q.isPrime)
        (h.symm.trans (coe_primeIdealPow P k).symm))
    have hk' : primePowerExponent A = k :=
      primePowerExponent_eq (Ideal.prime_of_isPrime P.ne_bot P.isPrime) (coe_primeIdealPow P k).symm
    have hm' : primePowerExponent A = m := primePowerExponent_eq
      (Ideal.prime_of_isPrime Q.ne_bot Q.isPrime) (h.symm.trans (coe_primeIdealPow P k).symm)
    exact ⟨hP.symm.trans hQ, hk'.symm.trans hm'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The ideal arithmetic function encoding the formal Euler-product logarithm of a unitary ideal
weight `w`: it evaluates to `w(𝔭) ^ k / k` on prime-power ideals `𝔭 ^ k` (`k ≥ 1`) and `0` on
all other nonzero integral ideals. -/
def eulerLogIdealFn (w : UnitaryIdealWeight K) : IdealArithmeticFunction K :=
  fun I ↦
    if hI : IsPrimePow (I : Ideal (𝓞 K)) then
      let A : IdealPrimePower K := ⟨I, hI⟩
      w.1 (primePowerBase A).asIdeal ^ primePowerExponent A / (primePowerExponent A : ℂ)
    else 0

/-- Evaluation of `eulerLogIdealFn w` on any ideal equal to `P.asIdeal ^ k` with `k ≥ 1`. -/
theorem eulerLogIdealFn_apply_of_eq_pow (w : UnitaryIdealWeight K)
    {I : (Ideal (𝓞 K))⁰} {P : HeightOneSpectrum (𝓞 K)} {k : ℕ} (hk : 1 ≤ k)
    (hI : (I : Ideal (𝓞 K)) = P.asIdeal ^ k) :
    eulerLogIdealFn w I = w.1 P.asIdeal ^ k / (k : ℂ) := by
  have hpp : IsPrimePow (I : Ideal (𝓞 K)) :=
    ⟨P.asIdeal, k, Ideal.prime_of_isPrime P.ne_bot P.isPrime, hk, hI.symm⟩
  simp only [eulerLogIdealFn, hpp, ↓reduceDIte]
  rw [HeightOneSpectrum.ext (primePowerBase_asIdeal_eq
        (Ideal.prime_of_isPrime P.ne_bot P.isPrime) hI.symm :
        (primePowerBase (⟨I, hpp⟩ : IdealPrimePower K)).asIdeal = P.asIdeal),
    primePowerExponent_eq (Ideal.prime_of_isPrime P.ne_bot P.isPrime) hI.symm]

/-- Evaluation of `eulerLogIdealFn w` on `P.primeIdealPow k` for `k ≥ 1`. -/
@[simp]
theorem eulerLogIdealFn_primeIdealPow (w : UnitaryIdealWeight K)
    (P : HeightOneSpectrum (𝓞 K)) {k : ℕ} (hk : 1 ≤ k) :
    eulerLogIdealFn w (P.primeIdealPow k) = w.1 P.asIdeal ^ k / (k : ℂ) :=
  eulerLogIdealFn_apply_of_eq_pow w hk (coe_primeIdealPow P k)

/-- `eulerLogIdealFn w` vanishes on every nonzero ideal that is not a prime power. -/
theorem eulerLogIdealFn_apply_of_not_isPrimePow (w : UnitaryIdealWeight K)
    {I : (Ideal (𝓞 K))⁰} (hI : ¬ IsPrimePow (I : Ideal (𝓞 K))) :
    eulerLogIdealFn w I = 0 := by
  simp only [eulerLogIdealFn, hI, ↓reduceDIte]

/-- Every value of `eulerLogIdealFn w` has norm at most `1`. -/
theorem norm_eulerLogIdealFn_le_one (w : UnitaryIdealWeight K) (I : (Ideal (𝓞 K))⁰) :
    ‖eulerLogIdealFn w I‖ ≤ 1 := by
  by_cases hI : IsPrimePow (I : Ideal (𝓞 K))
  · simp only [eulerLogIdealFn, hI, ↓reduceDIte]
    let A : IdealPrimePower K := ⟨I, hI⟩
    have hk : (1 : ℝ) ≤ primePowerExponent A := by exact_mod_cast primePowerExponent_pos A
    rw [norm_div, norm_pow, Complex.norm_natCast]
    calc ‖w.1 (primePowerBase A).asIdeal‖ ^ primePowerExponent A / (primePowerExponent A : ℝ)
        ≤ 1 ^ primePowerExponent A / 1 := by gcongr; exact w.norm_le_one _
      _ = 1 := by simp
  · rw [eulerLogIdealFn_apply_of_not_isPrimePow w hI, norm_zero]
    exact zero_le_one

/-- **Degree bound on the norm-regrouped Euler-log coefficients.** For every unitary ideal weight
`w` and every `n : ℕ`, `‖normCoeff K (eulerLogIdealFn w) n‖ ≤ [K : ℚ]`. -/
theorem norm_normCoeff_eulerLogIdealFn_le (w : UnitaryIdealWeight K) (n : ℕ) :
    ‖normCoeff K (eulerLogIdealFn w) n‖ ≤ (Module.finrank ℚ K : ℝ) := by
  rw [normCoeff_eq_sum_normFiber]
  let S : Finset ((Ideal (𝓞 K))⁰) :=
    (normFiber K n).filter (fun I ↦ IsPrimePow (I : Ideal (𝓞 K)))
  rw [(Finset.sum_filter_of_ne fun I _ hne ↦ by
    by_contra hnot
    exact hne (eulerLogIdealFn_apply_of_not_isPrimePow w hnot)).symm]
  have hnorm_le : ‖∑ I ∈ S, eulerLogIdealFn w I‖ ≤ (S.card : ℝ) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun I _ ↦ norm_eulerLogIdealFn_le_one w I).trans
      (by simp))
  refine hnorm_le.trans ?_
  exact_mod_cast show S.card ≤ Module.finrank ℚ K by
    rcases S.eq_empty_or_nonempty with hS | ⟨I₀, hI₀⟩
    · simp [hS]
    let A₀ : IdealPrimePower K := ⟨I₀, (Finset.mem_filter.mp hI₀).2⟩
    let p : ℕ := rationalPrimeBelow (primePowerBase A₀)
    have hp : p.Prime := prime_rationalPrimeBelow (primePowerBase A₀)
    have hn₀ :
        n = p ^ (Ideal.inertiaDeg (primePowerBase A₀).asIdeal ℤ * primePowerExponent A₀) := by
      rw [← (mem_normFiber K).mp (Finset.mem_filter.mp hI₀).1,
        absNorm_eq_absNorm_primePowerBase_pow A₀,
        absNorm_eq_rationalPrimeBelow_pow (primePowerBase A₀), ← pow_mul]
    let φ : {x // x ∈ S} → HeightOneSpectrum (𝓞 K) :=
      fun I ↦ primePowerBase ⟨I.1, (Finset.mem_filter.mp I.2).2⟩
    let F : Finset (HeightOneSpectrum (𝓞 K)) := S.attach.image φ
    have hinj : Set.InjOn φ (S.attach : Set {x // x ∈ S}) := by
      intro I _ J _ hbase
      let AI : IdealPrimePower K := ⟨I.1, (Finset.mem_filter.mp I.2).2⟩
      let AJ : IdealPrimePower K := ⟨J.1, (Finset.mem_filter.mp J.2).2⟩
      have hbase' : primePowerBase AI = primePowerBase AJ := hbase
      have hnorm : Ideal.absNorm (primePowerBase AI).asIdeal ^ primePowerExponent AI =
          Ideal.absNorm (primePowerBase AI).asIdeal ^ primePowerExponent AJ := by
        calc Ideal.absNorm (primePowerBase AI).asIdeal ^ primePowerExponent AI
            = n := (absNorm_eq_absNorm_primePowerBase_pow AI).symm.trans
                ((mem_normFiber K).mp (Finset.mem_filter.mp I.2).1)
          _ = Ideal.absNorm (primePowerBase AJ).asIdeal ^ primePowerExponent AJ :=
              ((mem_normFiber K).mp (Finset.mem_filter.mp J.2).1).symm.trans
                (absNorm_eq_absNorm_primePowerBase_pow AJ)
          _ = Ideal.absNorm (primePowerBase AI).asIdeal ^ primePowerExponent AJ := by rw [← hbase']
      exact Subtype.ext (congrArg (fun X : IdealPrimePower K ↦ X.1)
        (idealPrimePower_eq_of_base_eq_of_exponent_eq hbase'
          (Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm _) hnorm)))
    have hfilt : F.filter (fun P ↦ rationalPrimeBelow P = p) = F := by
      refine Finset.filter_true_of_mem fun P hP ↦ ?_
      obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hP
      let AI : IdealPrimePower K := ⟨I.1, (Finset.mem_filter.mp I.2).2⟩
      have hq : (rationalPrimeBelow (primePowerBase AI)).Prime :=
        prime_rationalPrimeBelow (primePowerBase AI)
      have hpos : 0 < Ideal.inertiaDeg (primePowerBase AI).asIdeal ℤ * primePowerExponent AI :=
        Nat.mul_pos (Ideal.inertiaDeg_pos _ ℤ) (primePowerExponent_pos AI)
      have hpow_eq : rationalPrimeBelow (primePowerBase AI) ^
            (Ideal.inertiaDeg (primePowerBase AI).asIdeal ℤ * primePowerExponent AI) =
          p ^ (Ideal.inertiaDeg (primePowerBase A₀).asIdeal ℤ * primePowerExponent A₀) := by
        rw [← hn₀, pow_mul, ← absNorm_eq_rationalPrimeBelow_pow,
          ← absNorm_eq_absNorm_primePowerBase_pow AI]
        exact (mem_normFiber K).mp (Finset.mem_filter.mp I.2).1
      exact (Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow (hpow_eq ▸ dvd_pow_self _ hpos.ne'))
    have hcard_eq : S.card = F.card := by
      rw [← Finset.card_attach (s := S), Finset.card_image_of_injOn hinj]
    rw [hcard_eq, ← hfilt]
    exact card_filter_rationalPrimeBelow_le_finrank F p

private lemma natCast_pow_cpow_eq_cpow_pow (q k : ℕ) (s : ℂ) :
    ((q ^ k : ℕ) : ℂ) ^ s = ((q : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast (q ^ k), ← Complex.ofReal_natCast q,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

/-- On `Re s > 1`, the `L`-series of `normCoeff K (eulerLogIdealFn w)` sums to
`w.1.primePowSum s`. -/
theorem LSeriesHasSum_normCoeff_eulerLogIdealFn (w : UnitaryIdealWeight K)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (normCoeff K (eulerLogIdealFn w)) s (w.1.primePowSum s) := by
  refine regroupByNorm K ?_
  have hsum_id := summable_idealTerm_of_unitary_of_one_lt_re w hs
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum_id
  have hdouble := Complex.summable_taylorSeries_neg_log
    (w.1.summable_div_of_summable_idealTerm hsum_id)
    (w.1.norm_div_lt_one_of_summable_idealTerm hsum_id)
  let ι : HeightOneSpectrum (𝓞 K) × ℕ → (Ideal (𝓞 K))⁰ := fun pe ↦ pe.1.primeIdealPow (pe.2 + 1)
  have hι_inj : Function.Injective ι := by
    rintro ⟨P, e⟩ ⟨Q, f⟩ h
    obtain ⟨rfl, hef⟩ := (prime_pow_eq_iff (Nat.succ_pos e) (Nat.succ_pos f)).mp
      (by simpa only [ι, coe_primeIdealPow] using congrArg Subtype.val h)
    exact Prod.ext rfl (Nat.succ.inj hef)
  have hsupp : ∀ I : (Ideal (𝓞 K))⁰, I ∉ Set.range ι →
      idealTerm K (eulerLogIdealFn w) s I = 0 := fun I hI ↦ by
    rw [idealTerm_def, eulerLogIdealFn_apply_of_not_isPrimePow w, zero_div]
    intro hpp
    let A : IdealPrimePower K := ⟨I, hpp⟩
    refine hI ⟨(primePowerBase A, primePowerExponent A - 1), Subtype.ext ?_⟩
    simp only [ι, coe_primeIdealPow, Nat.sub_add_cancel (primePowerExponent_pos A)]
    exact primePowerBase_pow_primePowerExponent A
  rw [← hι_inj.hasSum_iff hsupp]
  have hcongr : idealTerm K (eulerLogIdealFn w) s ∘ ι =
      (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦
        (w.1 pe.1.asIdeal / (Ideal.absNorm pe.1.asIdeal : ℂ) ^ s) ^ (pe.2 + 1) /
          ((pe.2 : ℂ) + 1)) := funext fun ⟨P, e⟩ ↦ by
    simp only [Function.comp_apply, ι, idealTerm_def,
      eulerLogIdealFn_primeIdealPow w P (Nat.succ_pos e), P.absNorm_primeIdealPow,
      natCast_pow_cpow_eq_cpow_pow, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    rw [div_pow, div_div, mul_comm ((e : ℂ) + 1), ← div_div]
  rw [hcongr, w.1.primePowSum_def]
  exact hdouble.hasSum

private lemma weight_div_absNorm_one_add_I_eq (w : UnitaryIdealWeight K)
    (P : HeightOneSpectrum (𝓞 K)) (t : ℝ) :
    w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t) =
      (w.1 P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-(I * t))) /
        (Ideal.absNorm P.asIdeal : ℂ) := by
  rw [Complex.cpow_add _ _ P.natCast_absNorm_ne_zero, Complex.cpow_one, Complex.cpow_neg]
  ring

private lemma norm_weight_mul_absNorm_neg_I_le_one (w : UnitaryIdealWeight K)
    (P : HeightOneSpectrum (𝓞 K)) (t : ℝ) :
    ‖w.1 P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-(I * t))‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos
    (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm P))]
  simp only [neg_re, mul_re, I_re, zero_mul, ofReal_re, I_im, ofReal_im, mul_zero, sub_self,
    neg_zero, Real.rpow_zero, mul_one]
  exact w.norm_le_one _

/-- Splitting a product over `primesLE K N` into `P ∉ S` and `P ∈ S` once `S ⊆ primesLE K N`. -/
theorem prod_primesLE_eq_filter_notMem_mul {α : Type*} [CommMonoid α]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {N : ℕ}
    (hN : S.sup (fun P ↦ Ideal.absNorm P.asIdeal) ≤ N) (g : HeightOneSpectrum (𝓞 K) → α) :
    ∏ P ∈ primesLE K N, g P = (∏ P ∈ primesLE K N with P ∉ S, g P) * ∏ P ∈ S, g P := by
  have hS_sub : S ⊆ primesLE K N := fun P hP ↦ by
    rw [mem_normLE]
    exact_mod_cast (Finset.le_sup (f := fun P : HeightOneSpectrum (𝓞 K) ↦
      Ideal.absNorm P.asIdeal) hP).trans hN
  have hfil : (primesLE K N).filter (fun P ↦ P ∈ S) = S := by
    ext P
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS_sub h, h⟩⟩
  have hp := (Finset.prod_filter_mul_prod_filter_not (primesLE K N) (fun P ↦ P ∈ S) g).symm
  rw [hfil] at hp
  exact hp.trans (mul_comm _ _)

private lemma sum_Icc_normCoeff_eulerLogIdealFn_eq (w : UnitaryIdealWeight K) (N : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, normCoeff K (eulerLogIdealFn w) n / (n : ℂ) ^ (1 + I * t) =
      ∑ P ∈ primesLE K N,
        ∑ k ∈ Finset.Icc 1 (Nat.log (Ideal.absNorm P.asIdeal) N),
          ((w.1 P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-(I * t))) /
            (Ideal.absNorm P.asIdeal : ℂ)) ^ k / (k : ℂ) := by
  let s : ℂ := 1 + I * t
  let f : IdealArithmeticFunction K := fun I ↦ idealTerm K (eulerLogIdealFn w) s I
  have h1 : ∑ n ∈ Finset.Icc 1 N, normCoeff K (eulerLogIdealFn w) n / (n : ℂ) ^ s =
      idealSummatory K f N := by
    rw [idealSummatory_eq_sum_Icc_normCoeff K f N, Nat.floor_natCast]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hf_eq : f = fun I ↦ eulerLogIdealFn w I * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s) :=
      funext fun I ↦ by simp only [f, idealTerm_def, div_eq_mul_inv, Complex.cpow_neg]
    rw [hf_eq, normCoeff_mul_absNorm_cpow, Complex.cpow_neg, div_eq_mul_inv]
  rw [h1, idealSummatory_eq_primePowerSummatory K f (fun A ↦ f A.1) (fun _ ↦ rfl)
    (fun I hI ↦ by simp [f, idealTerm_def, eulerLogIdealFn_apply_of_not_isPrimePow w hI]) N,
    primePowerSummatory_apply, Finset.sum_sigma' (primesLE K N)
      (fun P ↦ Finset.Icc 1 (Nat.log (Ideal.absNorm P.asIdeal) N))
      (fun P k ↦ ((w.1 P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-(I * t))) /
        (Ideal.absNorm P.asIdeal : ℂ)) ^ k / (k : ℂ))]
  refine Finset.sum_nbij (fun A : IdealPrimePower K ↦ (⟨primePowerBase A, primePowerExponent A⟩ :
      Σ _ : HeightOneSpectrum (𝓞 K), ℕ)) ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_primePowersLE_iff] at hA
    have hpow_le : Ideal.absNorm (primePowerBase A).asIdeal ^ primePowerExponent A ≤ N := by
      exact_mod_cast hA
    refine Finset.mem_sigma.mpr ⟨(mem_normLE _).mpr (by
      exact_mod_cast (Nat.le_self_pow (Nat.ne_of_gt (primePowerExponent_pos A)) _).trans hpow_le),
      Finset.mem_Icc.mpr ⟨primePowerExponent_pos A,
        Nat.le_log_of_pow_le (NumberField.HeightOneSpectrum.one_lt_absNorm _) hpow_le⟩⟩
  · exact fun A _ B _ h ↦ idealPrimePower_eq_of_base_eq_of_exponent_eq (congrArg Sigma.fst h)
      (by simpa using (Sigma.mk.inj_iff.mp h).2)
  · rintro ⟨P, k⟩ hPk
    rw [Finset.mem_coe, Finset.mem_sigma, mem_normLE, Finset.mem_Icc] at hPk
    obtain ⟨hPN, hk1, hklog⟩ := hPk
    have hPN' : Ideal.absNorm P.asIdeal ≤ N := by exact_mod_cast hPN
    have hq_gt : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
    let A : IdealPrimePower K :=
      ⟨P.primeIdealPow k, P.asIdeal, k, Ideal.prime_of_isPrime P.ne_bot P.isPrime, hk1,
        (coe_primeIdealPow P k).symm⟩
    have hbase : primePowerBase A = P := HeightOneSpectrum.ext
      (primePowerBase_asIdeal_eq (Ideal.prime_of_isPrime P.ne_bot P.isPrime)
        (coe_primeIdealPow P k).symm)
    have hexp : primePowerExponent A = k :=
      primePowerExponent_eq (Ideal.prime_of_isPrime P.ne_bot P.isPrime) (coe_primeIdealPow P k).symm
    refine ⟨A, ?_, Sigma.ext hbase (by simp [hexp])⟩
    rw [Finset.mem_coe, mem_primePowersLE_iff, hbase, hexp]
    exact_mod_cast (Nat.pow_le_pow_right hq_gt.le hklog).trans
      (Nat.pow_log_le_self _ (by omega : N ≠ 0))
  · intro A _
    simp only [f, idealTerm_def,
      eulerLogIdealFn_apply_of_eq_pow w (primePowerExponent_pos A)
        (primePowerBase_pow_primePowerExponent A).symm,
      absNorm_eq_absNorm_primePowerBase_pow A, natCast_pow_cpow_eq_cpow_pow]
    rw [← weight_div_absNorm_one_add_I_eq w (primePowerBase A) t, div_pow, div_div,
      mul_comm (primePowerExponent A : ℂ), ← div_div]

private lemma tendsto_sum_primesLE_inv_pow_log_succ :
    Tendsto (fun N : ℕ ↦ ∑ P ∈ primesLE K N,
        2 * ((Ideal.absNorm P.asIdeal : ℝ) ^ (Nat.log (Ideal.absNorm P.asIdeal) N + 1))⁻¹)
      atTop (𝓝 0) := by
  let g : ℕ → HeightOneSpectrum (𝓞 K) → ℝ := fun N P ↦
    if Ideal.absNorm P.asIdeal ≤ N then
      2 * ((Ideal.absNorm P.asIdeal : ℝ) ^ (Nat.log (Ideal.absNorm P.asIdeal) N + 1))⁻¹
    else 0
  have hsum_eq (N : ℕ) :
      ∑ P ∈ primesLE K N,
          2 * ((Ideal.absNorm P.asIdeal : ℝ) ^ (Nat.log (Ideal.absNorm P.asIdeal) N + 1))⁻¹ =
        ∑' P : HeightOneSpectrum (𝓞 K), g N P := by
    rw [tsum_eq_sum (s := primesLE K N)]
    · exact Finset.sum_congr rfl fun P hP ↦ by
        have hPN : Ideal.absNorm P.asIdeal ≤ N := by exact_mod_cast (mem_normLE _).mp hP
        simp [g, hPN]
    · exact fun P hP ↦ by
        have hnot : ¬ Ideal.absNorm P.asIdeal ≤ N := fun h ↦
          hP ((mem_normLE _).mpr (by exact_mod_cast h))
        simp [g, hnot]
  simp_rw [hsum_eq]
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := g) (g := fun _ ↦ (0 : ℝ))
    ((summable_absNorm_rpow_primes_of_one_lt one_lt_two).mul_left 2)
    (fun P ↦ ?_) (Eventually.of_forall fun N P ↦ ?_)
  · simpa using hlim
  · refine squeeze_zero_norm' (a := fun N : ℕ ↦ 2 / (N : ℝ)) ?_
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (max 1 (Ideal.absNorm P.asIdeal))] with N hN
    have hPN : Ideal.absNorm P.asIdeal ≤ N := (le_max_right _ _).trans hN
    have hlt : (N : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) ^
        (Nat.log (Ideal.absNorm P.asIdeal) N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (NumberField.HeightOneSpectrum.one_lt_absNorm P) N
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (le_max_left _ _).trans hN
    have hnn : 0 ≤ 2 * ((Ideal.absNorm P.asIdeal : ℝ) ^
        (Nat.log (Ideal.absNorm P.asIdeal) N + 1))⁻¹ := by positivity
    simp only [g, hPN, ↓reduceIte, Real.norm_of_nonneg hnn, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hNpos hlt.le) (by norm_num)
  · by_cases hPN : Ideal.absNorm P.asIdeal ≤ N
    · have hnn : 0 ≤ 2 * ((Ideal.absNorm P.asIdeal : ℝ) ^
          (Nat.log (Ideal.absNorm P.asIdeal) N + 1))⁻¹ := by positivity
      simp only [g, hPN, ↓reduceIte, Real.norm_of_nonneg hnn]
      have hq_gt : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
      have hlog1 : 1 ≤ Nat.log (Ideal.absNorm P.asIdeal) N :=
        Nat.le_log_of_pow_le hq_gt (by simpa using hPN)
      have hpow : (Ideal.absNorm P.asIdeal : ℝ) ^ (2 : ℕ) ≤
          (Ideal.absNorm P.asIdeal : ℝ) ^ (Nat.log (Ideal.absNorm P.asIdeal) N + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast hq_gt.le) (by omega)
      have hpos2 : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) ^ (2 : ℕ) := by positivity
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos2 hpow) (by norm_num)
    · simp only [g, hPN, ↓reduceIte, norm_zero]
      positivity

/-- **Uniform-in-`t` comparison of norm-ordered local Euler logarithms and Dirichlet partial sums.**
For every unitary ideal weight `w`, the difference between
`∑ P ∈ primesLE K N, log (1 - w(P) / N(P) ^ (1 + I * t))⁻¹` and
`∑ n ∈ Icc 1 N, normCoeff K (eulerLogIdealFn w) n / n ^ (1 + I * t)` tends to `0` as `N → ∞`,
uniformly over all `t : ℝ`. -/
theorem tendstoUniformly_sum_log_eulerFactor_sub_sum_eulerLog (w : UnitaryIdealWeight K) :
    TendstoUniformly
      (fun N : ℕ ↦ fun t : ℝ ↦
        (∑ P ∈ primesLE K N,
          Complex.log (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹) -
        (∑ n ∈ Finset.Icc 1 N,
          normCoeff K (eulerLogIdealFn w) n / (n : ℂ) ^ (1 + I * t)))
      (fun _ ↦ 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_sum_primesLE_inv_pow_log_succ (K := K)).eventually (gt_mem_nhds hε)]
    with N hN t
  rw [dist_zero_left, sum_Icc_normCoeff_eulerLogIdealFn_eq w N t, ← Finset.sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ ↦ ?_)).trans_lt hN
  rw [weight_div_absNorm_one_add_I_eq w P t]
  exact Complex.norm_log_one_sub_div_inv_sub_sum_Icc_le
    (NumberField.HeightOneSpectrum.one_lt_absNorm P)
    (norm_weight_mul_absNorm_neg_I_le_one w P t) (Nat.log (Ideal.absNorm P.asIdeal) N)

/-- **Uniform-on-compacts Euler product convergence from Euler-log convergence.**
If `∑ n ∈ Icc 1 N, normCoeff K (eulerLogIdealFn w) n / n ^ (1 + I * t)` converges uniformly on a
compact set `K₀ ⊆ ℝ` to `L t`, then for any finite set `S` of height-one primes, the deleted
norm-ordered Euler products converge uniformly on `K₀` to
`Complex.exp (L t) * ∏ P ∈ S, (1 - w(P) / N(P) ^ (1 + I * t))`. -/
theorem tendstoUniformlyOn_orderedEulerProduct_of_tendstoUniformlyOn_eulerLog
    (w : UnitaryIdealWeight K) {K₀ : Set ℝ} (hK : IsCompact K₀) {L : ℝ → ℂ}
    (hL : TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦
        ∑ n ∈ Finset.Icc 1 N, normCoeff K (eulerLogIdealFn w) n / (n : ℂ) ^ (1 + I * t))
      L atTop K₀)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦
        ∏ P ∈ primesLE K N with P ∉ S,
          (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹)
      (fun t : ℝ ↦
        Complex.exp (L t) *
          ∏ P ∈ S, (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t)))
      atTop K₀ := by
  have hL_cont : ContinuousOn L K₀ := hL.continuousOn ((Eventually.of_forall fun _ ↦
    continuousOn_finsetSum _ fun n hn ↦ by
      have hn_ne : (n : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)
      exact continuousOn_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn_ne)).continuousOn
        fun _ _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)).frequently)
  have hlog : TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦
        ∑ P ∈ primesLE K N,
          Complex.log (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹)
      L atTop K₀ :=
    (((tendstoUniformly_sum_log_eulerFactor_sub_sum_eulerLog w).tendstoUniformlyOn
      (s := K₀)).add hL |>.congr_right fun _ _ ↦ by simp).congr
      (Eventually.of_forall fun _ _ _ ↦ by simp)
  have hfull : TendstoUniformlyOn
      (fun N : ℕ ↦ fun t : ℝ ↦
        ∏ P ∈ primesLE K N,
          (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹)
      (fun t : ℝ ↦ Complex.exp (L t)) atTop K₀ := by
    obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn hL_cont
    set R : ℝ := max R₀ 0 + 1
    have huc := (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous
      Complex.continuous_exp.continuousOn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_exp⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlog) (min δ 1) (lt_min hδ one_pos)]
      with N hN t ht
    have hdist := hN t ht
    have hL_mem : L t ∈ closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.mpr ((hR₀ t ht).trans (by linarith [le_max_left R₀ 0]))
    have hS_mem : (∑ P ∈ primesLE K N,
        Complex.log (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹) ∈
        closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖(∑ P ∈ primesLE K N,
          Complex.log (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹) -
          L t‖ < 1 := by
        rw [← dist_eq_norm']
        exact hdist.trans_le (min_le_right _ _)
      have h2 := norm_le_insert (L t) (∑ P ∈ primesLE K N,
        Complex.log (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹)
      linarith [(hR₀ t ht).trans (le_max_left R₀ 0), norm_sub_rev (L t) (∑ P ∈ primesLE K N,
        Complex.log (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹)]
    have hexp_eq : Complex.exp (∑ P ∈ primesLE K N,
          Complex.log (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹) =
        ∏ P ∈ primesLE K N,
          (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹ := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun P _ ↦ Complex.exp_log (inv_ne_zero ?_)
      rw [weight_div_absNorm_one_add_I_eq w P t]
      exact Complex.one_sub_div_natCast_ne_zero (NumberField.HeightOneSpectrum.one_lt_absNorm P)
        (norm_weight_mul_absNorm_neg_I_le_one w P t)
    rw [← hexp_eq]
    exact hδ_exp _ hL_mem _ hS_mem (hdist.trans_le (min_le_left _ _))
  set N₀ : ℕ := S.sup (fun P ↦ Ideal.absNorm P.asIdeal)
  set C : ℝ := ((3 : ℝ) / 2) ^ S.card
  have hC_pos : 0 < C := by positivity
  have hS_bound : ∀ t : ℝ,
      ‖∏ P ∈ S, (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))‖ ≤ C := fun t ↦ by
    rw [norm_prod]
    have hfac : ∀ P : HeightOneSpectrum (𝓞 K),
        ‖1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t)‖ ≤ (3 : ℝ) / 2 := by
      intro P
      rw [weight_div_absNorm_one_add_I_eq w P t]
      have hdiv : ‖w.1 P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-(I * t)) /
          (Ideal.absNorm P.asIdeal : ℂ)‖ ≤ 1 / 2 := by
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div₀ zero_le_one (norm_weight_mul_absNorm_neg_I_le_one w P t)
          (by positivity) (two_le_absNorm_asIdeal_real P)
      have hsub := norm_sub_le (1 : ℂ) (w.1 P.asIdeal *
        (Ideal.absNorm P.asIdeal : ℂ) ^ (-(I * t)) / (Ideal.absNorm P.asIdeal : ℂ))
      rw [norm_one] at hsub
      linarith
    change ∏ P ∈ S, ‖1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t)‖ ≤
      ((3 : ℝ) / 2) ^ S.card
    refine Finset.induction_on S (by simp) fun P S' hP ih ↦ ?_
    rw [Finset.prod_insert hP, Finset.card_insert_of_notMem hP, pow_succ']
    exact mul_le_mul (hfac P) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop N₀,
      (Metric.tendstoUniformlyOn_iff.mp hfull) (ε / C) (div_pos hε hC_pos)] with N hN hFull t ht
  have hne : ∏ P ∈ S, (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P _ ↦ by
      rw [weight_div_absNorm_one_add_I_eq w P t]
      exact Complex.one_sub_div_natCast_ne_zero (NumberField.HeightOneSpectrum.one_lt_absNorm P)
        (norm_weight_mul_absNorm_neg_I_le_one w P t)
  have hprod_eq :
      (∏ P ∈ primesLE K N with P ∉ S,
          (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹) =
      (∏ P ∈ primesLE K N,
          (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹) *
        (∏ P ∈ S, (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))) := by
    rw [prod_primesLE_eq_filter_notMem_mul S hN, mul_assoc, Finset.prod_inv_distrib (s := S),
      inv_mul_cancel₀ hne, mul_one]
  rw [hprod_eq, dist_eq_norm, ← sub_mul, norm_mul]
  have hlt : ‖Complex.exp (L t) - ∏ P ∈ primesLE K N,
      (1 - w.1 P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ (1 + I * t))⁻¹‖ < ε / C := by
    simpa [dist_eq_norm] using hFull t ht
  exact ((mul_le_mul_of_nonneg_left (hS_bound t) (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hlt hC_pos)).trans_eq (div_mul_cancel₀ ε hC_pos.ne')

end EulerLogCoefficients

end IdelicZeta
