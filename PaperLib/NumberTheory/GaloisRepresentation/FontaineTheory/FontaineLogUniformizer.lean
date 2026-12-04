/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Perfectoid.BDeRham
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Adic Logarithms over `ℚ`-Algebras and Fontaine's Uniformizer `t = log([ε])` in `B_dR⁺`

Under standard Lean axioms, this module constructs the adic logarithm `log_I(1 + x)` in the adic
completion `AdicCompletion I A` of an arbitrary commutative `ℚ`-algebra `A`, proves its leading
quadratic congruence, unit factorization, principal-ideal uniformizer theorem, multiplicative-to-
additive functional equation, and functoriality, establishes the canonical `ℚ`-algebra structure
on `Localization.Away (p : WittVector p S)` for every characteristic-`p` ring `S` (hence on
`BDeRhamPlus R p`), and specializes the theory to Fontaine's fundamental period
`t(ε) = log([ε]) ∈ BDeRhamPlus R p` together with its cyclotomic generator comparison and Galois
cyclotomic scaling law, complemented by a concrete `ℚ[[X]]` witness and sharpness counterexamples.

## Main declarations

* Canonical `ℚ`-algebra on `W(S)[1/p]` and `BDeRhamPlus R p`:
  `FontaineTheory.FontaineLog.{isUnit_natCast_of_coprime_charP, isUnit_wittNatCast_of_coprime,
  isUnit_natCast_localizationAwayWittP, isUnit_intCast_localizationAwayWittP,
  ratToLocalizationAwayWittP, instAlgebraRatLocalizationAwayWittP, instAlgebraRatBDeRhamPlus}`.
* Adic power-series evaluation and logarithm:
  `FontaineTheory.FontaineLog.{adicSeriesPartialSum, adicEvalModPowₐ, adicEvalPowerSeriesₐ,
  adicLogOneAdd, evalₐ_adicLogOneAdd_eq_sum_Icc, adicLogOneAdd_zero, evalOneₐ_adicLogOneAdd,
  evalₐ_two_adicLogOneAdd, evalₐ_two_adicLogOneAdd_sub_of}`.
* Unit factorization and uniformizer theorem:
  `FontaineTheory.FontaineLog.{logDivX, adicLogUnitFactor, adicLogOneAdd_eq_of_mul_unit,
  span_adicLogOneAdd_eq_span_of, adicLogOneAdd_ne_zero_of_notMem_sq,
  not_isUnit_adicLogOneAdd_of_notMem_sq, ker_evalₐ_span_eq_span_adicLogOneAdd_pow,
  ker_evalOneₐ_span_eq_span_adicLogOneAdd}`.
* Multiplicative-to-additive law, power scaling, and functoriality:
  `FontaineTheory.FontaineLog.{adicLogOneAdd_mul, adicLogOneAdd_neg_of_mul_eq_one,
  adicLogOneAdd_pow, adicMapAlgHom, adicMapAlgHom_adicLogOneAdd,
  adicMapAlgHom_adicLogOneAdd_of_pow}`.
* Fontaine's period `t(ε) = log([ε])`, cyclotomic comparison, and Galois action:
  `FontaineTheory.FontaineLog.{teichmullerSubOne, fontainePeriodT, fontainePeriodT_one,
  fontainePeriodT_mul, fontainePeriodT_pow, span_fontainePeriodT_eq_span_teichmullerSubOne,
  cyclotomicKerGen, span_fontainePeriodT_eq_span_cyclotomicKerGen, preTiltMap, untilt_preTiltMap,
  bDeRhamPlusMap, bDeRhamPlusMap_fontainePeriodT, bDeRhamPlusMap_fontainePeriodT_cyclotomic}`.
* Classical `ℚ[[X]]` witness and sharpness counterexamples:
  `FontaineTheory.FontaineLog.{polyX_notMem_span_sq, ratPolyAdicLogWitness,
  not_exists_int_powerSeries_map_eq_log, not_exists_localizationAwayInt_powerSeries_map_eq_log,
  span_adicLogOneAdd_X_sq_ne_span_X}`.

## References

* J.-M. Fontaine (1994), *Le corps des périodes p-adiques*, Astérisque 223, 59–111 (§1.5.4).
* O. Brinon and B. Conrad (2009), *CMI Summer School Notes on p-Adic Hodge Theory* (§4.4).
* L. Berger (2004), *An introduction to the theory of p-adic representations*, Astérisque 298.
-/

public section

universe u v

open Ideal Polynomial PowerSeries

namespace PaperLib.FontaineTheory.FontaineLog

/-! ### 1. Canonical `ℚ`-Algebra Structure on `W(S)[1/p]` and `BDeRhamPlus R p` -/

section RatAlgebraWittLocalization

/-- Every natural number coprime to `p` maps to a unit in any commutative ring of
characteristic `p`. -/
theorem isUnit_natCast_of_coprime_charP (p : ℕ) (S : Type u) [CommRing S] [CharP S p]
    {n : ℕ} (hn : Nat.Coprime n p) : IsUnit (n : S) := by
  refine IsUnit.of_mul_eq_one (Nat.gcdA n p : S) ?_
  have hbez : ((n.gcd p : ℕ) : ℤ) = (n : ℤ) * Nat.gcdA n p + (p : ℤ) * Nat.gcdB n p :=
    Nat.gcd_eq_gcd_ab n p
  rw [hn.gcd_eq_one, Nat.cast_one] at hbez
  have hcast := congrArg (Int.cast : ℤ → S) hbez
  simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    CharP.cast_eq_zero S p, zero_mul, add_zero] at hcast
  exact hcast.symm

/-- Every natural number coprime to `p` maps to a unit in `WittVector p S` over any commutative
ring `S` of characteristic `p`. -/
theorem isUnit_wittNatCast_of_coprime (p : ℕ) [Fact p.Prime] (S : Type u) [CommRing S]
    [CharP S p] {n : ℕ} (hn : Nat.Coprime n p) : IsUnit (n : WittVector p S) := by
  let u : Sˣ := (isUnit_natCast_of_coprime_charP p S hn).unit
  have hcoeff : (n : WittVector p S).coeff 0 = (u : S) := by
    rw [← WittVector.constantCoeff_apply, map_natCast, IsUnit.unit_spec]
  exact (WittVector.mkUnit hcoeff).isUnit

/-- Every nonzero natural number maps to a unit in `Localization.Away (p : WittVector p S)`
whenever `S` has characteristic `p`. -/
theorem isUnit_natCast_localizationAwayWittP (p : ℕ) [hp : Fact p.Prime] (S : Type u)
    [CommRing S] [CharP S p] {m : ℕ} (hm : m ≠ 0) :
    IsUnit (m : Localization.Away (p : WittVector p S)) := by
  induction m using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hdvd : p ∣ k
    · rcases hdvd with ⟨q, rfl⟩
      have hq0 : q ≠ 0 := fun hq ↦ hm (by rw [hq, mul_zero])
      have hq_lt : q < p * q := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hq0) hp.out.one_lt
      have hu_p : IsUnit (p : Localization.Away (p : WittVector p S)) := by
        rw [← map_natCast (algebraMap (WittVector p S)
          (Localization.Away (p : WittVector p S))) p]
        exact IsLocalization.Away.algebraMap_isUnit (p : WittVector p S)
      rw [Nat.cast_mul]
      exact hu_p.mul (ih q hq_lt hq0)
    · have hcop : Nat.Coprime k p := (hp.out.coprime_iff_not_dvd.mpr hdvd).symm
      rw [← map_natCast (algebraMap (WittVector p S)
        (Localization.Away (p : WittVector p S))) k]
      exact (isUnit_wittNatCast_of_coprime p S hcop).map _

/-- Every nonzero integer maps to a unit in `Localization.Away (p : WittVector p S)`
whenever `S` has characteristic `p`. -/
theorem isUnit_intCast_localizationAwayWittP (p : ℕ) [Fact p.Prime] (S : Type u)
    [CommRing S] [CharP S p] {z : ℤ} (hz : z ≠ 0) :
    IsUnit (z : Localization.Away (p : WittVector p S)) := by
  have hu := isUnit_natCast_localizationAwayWittP p S (Int.natAbs_ne_zero.mpr hz)
  rcases Int.natAbs_eq z with hpos | hneg
  · rw [hpos, Int.cast_natCast]
    exact hu
  · rw [hneg, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

/-- Canonical ring homomorphism `ℚ →+* Localization.Away (p : WittVector p S)` for any
commutative ring `S` of characteristic `p`. -/
@[expose] noncomputable def ratToLocalizationAwayWittP (p : ℕ) [Fact p.Prime] (S : Type u)
    [CommRing S] [CharP S p] : ℚ →+* Localization.Away (p : WittVector p S) :=
  IsLocalization.lift (M := Submonoid.pos ℤ) (S := ℚ)
    (g := Int.castRingHom (Localization.Away (p : WittVector p S)))
    (fun y ↦ isUnit_intCast_localizationAwayWittP p S (ne_of_gt y.2))

/-- Canonical `ℚ`-algebra structure on `Localization.Away (p : WittVector p S)` for every
commutative ring `S` of characteristic `p`. -/
noncomputable scoped instance instAlgebraRatLocalizationAwayWittP (p : ℕ) [Fact p.Prime]
    (S : Type u) [CommRing S] [CharP S p] :
    Algebra ℚ (Localization.Away (p : WittVector p S)) :=
  (ratToLocalizationAwayWittP p S).toAlgebra

/-- Canonical `ℚ`-algebra structure on Fontaine's de Rham period ring `BDeRhamPlus R p`. -/
noncomputable scoped instance instAlgebraRatBDeRhamPlus (R : Type u) [CommRing R] (p : ℕ)
    [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] :
    Algebra ℚ (BDeRhamPlus R p) :=
  inferInstanceAs <| Algebra ℚ <|
    AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p)))

end RatAlgebraWittLocalization

/-! ### 2. Adic Power-Series Evaluation and the Adic Logarithm `adicLogOneAdd` -/

section AdicLogarithm

/-- The `k`-th partial sum `∑_{n=0}^{k-1} coeff n f * x^n` of `f ∈ A⟦X⟧` at `x ∈ A`. -/
@[expose] noncomputable def adicSeriesPartialSum {A : Type u} [CommRing A] (f : A⟦X⟧) (x : A)
    (k : ℕ) : A :=
  ∑ n ∈ Finset.range k, PowerSeries.coeff n f * x ^ n

@[simp]
theorem adicSeriesPartialSum_zero {A : Type u} [CommRing A] (f : A⟦X⟧) (x : A) :
    adicSeriesPartialSum f x 0 = 0 := by
  simp [adicSeriesPartialSum]

@[simp]
theorem adicSeriesPartialSum_succ {A : Type u} [CommRing A] (f : A⟦X⟧) (x : A) (k : ℕ) :
    adicSeriesPartialSum f x (k + 1) =
      adicSeriesPartialSum f x k + PowerSeries.coeff k f * x ^ k :=
  Finset.sum_range_succ _ k

/-- Level-`k` nilpotent power-series evaluation `A⟦X⟧ →ₐ[A] A ⧸ I ^ k` at `x ∈ I`. -/
@[expose] noncomputable def adicEvalModPowₐ {A : Type u} [CommRing A] (I : Ideal A) (x : A)
    (hx : x ∈ I) (k : ℕ) : A⟦X⟧ →ₐ[A] A ⧸ I ^ k :=
  { (MvPowerSeries.constantCoeff (σ := Empty) (R := A ⧸ I ^ k)).comp
      (PowerSeries.substAlgHom (R := A)
        (a := (MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) x) :
          MvPowerSeries Empty (A ⧸ I ^ k)))
        ⟨k, by
          rw [MvPowerSeries.constantCoeff_C, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.pow_mem_pow hx k⟩).toRingHom with
    commutes' := fun a ↦ by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_ofClass, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AlgHom.commutes]
      rfl }

private lemma adicEvalModPowₐ_eq_mk_partialSum {A : Type u} [CommRing A] (I : Ideal A)
    (x : A) (hx : x ∈ I) (k : ℕ) (f : A⟦X⟧) :
    adicEvalModPowₐ I x hx k f = Ideal.Quotient.mk (I ^ k) (adicSeriesPartialSum f x k) := by
  have hsub : PowerSeries.HasSubst
      (MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) x) : MvPowerSeries Empty (A ⧸ I ^ k)) :=
    ⟨k, by
      rw [MvPowerSeries.constantCoeff_C, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hx k⟩
  change MvPowerSeries.constantCoeff (PowerSeries.substAlgHom hsub f) = _
  rw [PowerSeries.coe_substAlgHom, PowerSeries.constantCoeff_subst hsub]
  have hsupp : Function.support (fun d : ℕ ↦
      PowerSeries.coeff d f • MvPowerSeries.constantCoeff
        ((MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) x) :
          MvPowerSeries Empty (A ⧸ I ^ k)) ^ d)) ⊆ ↑(Finset.range k) := by
    intro d hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    apply hd
    dsimp only
    rw [map_pow, MvPowerSeries.constantCoeff_C, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.pow_le_pow_right (Nat.le_of_not_lt hge) (Ideal.pow_mem_pow hx d)),
      smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, adicSeriesPartialSum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_pow, MvPowerSeries.constantCoeff_C, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
    map_mul, map_pow]

/-- Canonical `A`-algebra homomorphism `A⟦X⟧ →ₐ[A] AdicCompletion I A` evaluating formal power
series at `x ∈ I`. -/
@[expose] noncomputable def adicEvalPowerSeriesₐ {A : Type u} [CommRing A] (I : Ideal A) (x : A)
    (hx : x ∈ I) : A⟦X⟧ →ₐ[A] AdicCompletion I A :=
  AdicCompletion.liftAlgHom I (adicEvalModPowₐ I x hx) fun {m n} hle ↦ by
    ext f
    simp only [AlgHom.comp_apply, adicEvalModPowₐ_eq_mk_partialSum]
    change Ideal.Quotient.mk (I ^ m) (adicSeriesPartialSum f x n) =
      Ideal.Quotient.mk (I ^ m) (adicSeriesPartialSum f x m)
    rw [Ideal.Quotient.eq]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, adicSeriesPartialSum_succ]
      have hsub : adicSeriesPartialSum f x (m + d) + PowerSeries.coeff (m + d) f * x ^ (m + d) -
          adicSeriesPartialSum f x m =
          (adicSeriesPartialSum f x (m + d) - adicSeriesPartialSum f x m) +
            PowerSeries.coeff (m + d) f * x ^ (m + d) := by ring
      rw [hsub]
      exact Ideal.add_mem _ ih (Ideal.mul_mem_left _ _
        (Ideal.pow_le_pow_right (Nat.le_add_right m d) (Ideal.pow_mem_pow hx (m + d))))

@[simp]
theorem evalₐ_adicEvalPowerSeriesₐ {A : Type u} [CommRing A] (I : Ideal A) (x : A)
    (hx : x ∈ I) (k : ℕ) (f : A⟦X⟧) :
    AdicCompletion.evalₐ I k (adicEvalPowerSeriesₐ I x hx f) =
      Ideal.Quotient.mk (I ^ k) (adicSeriesPartialSum f x k) := by
  rw [adicEvalPowerSeriesₐ, AdicCompletion.evalₐ_liftAlgHom, adicEvalModPowₐ_eq_mk_partialSum]

@[simp]
theorem adicEvalPowerSeriesₐ_X {A : Type u} [CommRing A] (I : Ideal A) (x : A) (hx : x ∈ I) :
    adicEvalPowerSeriesₐ I x hx PowerSeries.X = AdicCompletion.of I A x := by
  refine AdicCompletion.ext_evalₐ fun k ↦ ?_
  rw [evalₐ_adicEvalPowerSeriesₐ, AdicCompletion.evalₐ_of]
  rcases k with _ | _ | k
  · rw [pow_zero, Ideal.one_eq_top]
    exact Subsingleton.elim _ _
  · rw [adicSeriesPartialSum_succ, adicSeriesPartialSum_zero, PowerSeries.coeff_zero_X,
      zero_mul, add_zero, map_zero, pow_one]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm
  · rw [adicSeriesPartialSum, Finset.sum_eq_single 1]
    · simp
    · intro b _ hb1
      simp [PowerSeries.coeff_X, hb1]
    · intro h1
      exact absurd (Finset.mem_range.mpr (Nat.one_lt_succ_succ k)) h1

@[simp]
theorem adicEvalPowerSeriesₐ_C {A : Type u} [CommRing A] (I : Ideal A) (x : A) (hx : x ∈ I)
    (a : A) :
    adicEvalPowerSeriesₐ I x hx (PowerSeries.C a) = AdicCompletion.of I A a := by
  have hC : (PowerSeries.C a : A⟦X⟧) = algebraMap A A⟦X⟧ a := rfl
  rw [hC, AlgHom.commutes, AdicCompletion.algebraMap_apply]
  rfl

variable {A : Type u} [CommRing A] [Algebra ℚ A]

/-- The adic logarithm `log_I(1 + x) = ∑_{n ≥ 1} (-1)^{n-1} x^n / n` in `AdicCompletion I A`
for a commutative `ℚ`-algebra `A`, an ideal `I : Ideal A`, and an element `x ∈ I`. -/
@[expose] noncomputable def adicLogOneAdd (I : Ideal A) (x : A) (hx : x ∈ I) : AdicCompletion I A :=
  adicEvalPowerSeriesₐ I x hx (PowerSeries.log A)

/-- Explicit inclusive partial-sum formula for `adicLogOneAdd I x hx` modulo `I ^ k`. -/
theorem evalₐ_adicLogOneAdd_eq_sum_Icc (I : Ideal A) (x : A) (hx : x ∈ I) (k : ℕ) :
    AdicCompletion.evalₐ I k (adicLogOneAdd I x hx) =
      Ideal.Quotient.mk (I ^ k)
        (∑ n ∈ Finset.Icc 1 k, (-1 : A) ^ (n - 1) * ((n : ℚ)⁻¹ • x ^ n)) := by
  rw [adicLogOneAdd, evalₐ_adicEvalPowerSeriesₐ]
  rcases k with _ | k
  · rw [pow_zero, Ideal.one_eq_top]
    exact Subsingleton.elim _ _
  · have hsplit : adicSeriesPartialSum (PowerSeries.log A) x (k + 1) =
        ∑ n ∈ Finset.Ico 1 (k + 1), (-1 : A) ^ (n - 1) * ((n : ℚ)⁻¹ • x ^ n) := by
      rw [adicSeriesPartialSum, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
      simp only [PowerSeries.coeff_log, ↓reduceIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hn).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0, Algebra.smul_def]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hsign : (-1 : ℚ) ^ (m + 1 + 1) = (-1 : ℚ) ^ m := by
        rw [pow_succ, pow_succ]
        ring
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, hsign, div_eq_mul_inv, map_mul, map_pow,
        map_neg, map_one, mul_assoc]
    have hicc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnotmem : k + 1 ∉ Finset.Ico 1 (k + 1) := by simp
    have hlast : Ideal.Quotient.mk (I ^ (k + 1))
        ((-1 : A) ^ k * (((k + 1 : ℕ) : ℚ)⁻¹ • x ^ (k + 1))) = 0 := by
      rw [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hx (k + 1))
    rw [hsplit, hicc, Finset.sum_insert hnotmem, map_add, Nat.add_sub_cancel, hlast, zero_add]

@[simp]
theorem adicLogOneAdd_zero (I : Ideal A) :
    adicLogOneAdd I (0 : A) (zero_mem I) = 0 := by
  refine AdicCompletion.ext_evalₐ fun k ↦ ?_
  rw [evalₐ_adicLogOneAdd_eq_sum_Icc, map_zero]
  suffices hsum :
      (∑ n ∈ Finset.Icc 1 k, (-1 : A) ^ (n - 1) * ((n : ℚ)⁻¹ • (0 : A) ^ n)) = 0 by
    rw [hsum, map_zero]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1), smul_zero, mul_zero]

@[simp]
theorem evalOneₐ_adicLogOneAdd (I : Ideal A) (x : A) (hx : x ∈ I) :
    AdicCompletion.evalOneₐ I (adicLogOneAdd I x hx) = 0 := by
  rw [← AdicCompletion.factorₐ_evalₐ_one, adicLogOneAdd, evalₐ_adicEvalPowerSeriesₐ]
  simp [adicSeriesPartialSum]

@[simp]
theorem evalₐ_two_adicLogOneAdd (I : Ideal A) (x : A) (hx : x ∈ I) :
    AdicCompletion.evalₐ I 2 (adicLogOneAdd I x hx) = Ideal.Quotient.mk (I ^ 2) x := by
  rw [adicLogOneAdd, evalₐ_adicEvalPowerSeriesₐ, adicSeriesPartialSum_succ,
    adicSeriesPartialSum_succ, adicSeriesPartialSum_zero]
  simp

/-- Linear leading-term congruence `log_I(1 + x) ≡ x (mod I^2)` in `AdicCompletion I A`. -/
theorem evalₐ_two_adicLogOneAdd_sub_of (I : Ideal A) (x : A) (hx : x ∈ I) :
    AdicCompletion.evalₐ I 2 (adicLogOneAdd I x hx - AdicCompletion.of I A x) = 0 := by
  rw [map_sub, evalₐ_two_adicLogOneAdd, AdicCompletion.evalₐ_of, sub_self]

end AdicLogarithm

/-! ### 3. Unit Factorization and the Adic Uniformizer Theorem -/

section UniformizerTheorem

/-- The formal unit factor `U(X) = ∑_{n=0}^∞ (-1)^n X^n / (n + 1)` of `log(1 + X) = X * U(X)`. -/
@[expose] noncomputable def logDivX (A : Type u) [CommRing A] [Algebra ℚ A] : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ A ((-1 : ℚ) ^ n / (n + 1 : ℚ))

@[simp]
theorem constantCoeff_logDivX (A : Type u) [CommRing A] [Algebra ℚ A] :
    PowerSeries.constantCoeff (logDivX A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, logDivX, PowerSeries.coeff_mk]
  simp

theorem isUnit_logDivX (A : Type u) [CommRing A] [Algebra ℚ A] : IsUnit (logDivX A) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

theorem X_mul_logDivX (A : Type u) [CommRing A] [Algebra ℚ A] :
    PowerSeries.X * logDivX A = PowerSeries.log A := by
  ext n
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, logDivX, PowerSeries.coeff_mk, PowerSeries.coeff_log,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
    congr 1
    have hsign : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
      rw [pow_succ, pow_succ]
      ring
    rw [hsign, Nat.cast_add, Nat.cast_one]

variable {A : Type u} [CommRing A] [Algebra ℚ A]

/-- The canonical unit `u_I(x) ∈ (AdicCompletion I A)ˣ` satisfying `u_I(x) ≡ 1 (mod I)` and
`adicLogOneAdd I x hx = of I A x * u_I(x)`. -/
@[expose] noncomputable def adicLogUnitFactor (I : Ideal A) (x : A) (hx : x ∈ I) :
    (AdicCompletion I A)ˣ :=
  Units.map (adicEvalPowerSeriesₐ I x hx).toRingHom.toMonoidHom (isUnit_logDivX A).unit

@[simp]
theorem evalOneₐ_adicLogUnitFactor (I : Ideal A) (x : A) (hx : x ∈ I) :
    AdicCompletion.evalOneₐ I (adicLogUnitFactor I x hx : AdicCompletion I A) = 1 := by
  have hcoe : (adicLogUnitFactor I x hx : AdicCompletion I A) =
      adicEvalPowerSeriesₐ I x hx (logDivX A) := by
    change adicEvalPowerSeriesₐ I x hx ((isUnit_logDivX A).unit : A⟦X⟧) = _
    rw [IsUnit.unit_spec]
  rw [hcoe, ← AdicCompletion.factorₐ_evalₐ_one, evalₐ_adicEvalPowerSeriesₐ,
    adicSeriesPartialSum_succ, adicSeriesPartialSum_zero, zero_add, pow_zero, mul_one,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_logDivX, map_one, map_one]

theorem adicLogOneAdd_eq_of_mul_unit (I : Ideal A) (x : A) (hx : x ∈ I) :
    adicLogOneAdd I x hx =
      AdicCompletion.of I A x * (adicLogUnitFactor I x hx : AdicCompletion I A) := by
  have hcoe : (adicLogUnitFactor I x hx : AdicCompletion I A) =
      adicEvalPowerSeriesₐ I x hx (logDivX A) := by
    change adicEvalPowerSeriesₐ I x hx ((isUnit_logDivX A).unit : A⟦X⟧) = _
    rw [IsUnit.unit_spec]
  rw [adicLogOneAdd, ← X_mul_logDivX A, map_mul, adicEvalPowerSeriesₐ_X, hcoe]

/-- `adicLogOneAdd I x hx` and `AdicCompletion.of I A x` generate the exact same principal
ideal in `AdicCompletion I A`. -/
theorem span_adicLogOneAdd_eq_span_of (I : Ideal A) (x : A) (hx : x ∈ I) :
    Ideal.span {adicLogOneAdd I x hx} = Ideal.span {AdicCompletion.of I A x} := by
  rw [adicLogOneAdd_eq_of_mul_unit]
  exact Ideal.span_singleton_mul_right_unit (adicLogUnitFactor I x hx).isUnit _

/-- If `x ∈ I` satisfies `x ∉ I ^ 2`, then `adicLogOneAdd I x hx` is nonzero. -/
theorem adicLogOneAdd_ne_zero_of_notMem_sq (I : Ideal A) {x : A} (hx : x ∈ I)
    (hx2 : x ∉ I ^ 2) : adicLogOneAdd I x hx ≠ 0 := by
  intro h0
  have hev := congrArg (AdicCompletion.evalₐ I 2) h0
  rw [evalₐ_two_adicLogOneAdd, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hev
  exact hx2 hev

/-- If `x ∈ I` satisfies `x ∉ I ^ 2`, then `adicLogOneAdd I x hx` is not a unit in
`AdicCompletion I A`. -/
theorem not_isUnit_adicLogOneAdd_of_notMem_sq (I : Ideal A) {x : A} (hx : x ∈ I)
    (hx2 : x ∉ I ^ 2) : ¬IsUnit (adicLogOneAdd I x hx) := by
  intro hu
  have htop : I ≠ ⊤ := by
    intro hI
    apply hx2
    rw [hI, Ideal.top_pow]
    exact Submodule.mem_top
  have _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr htop
  have hu1 : IsUnit (AdicCompletion.evalOneₐ I (adicLogOneAdd I x hx)) :=
    hu.map (AdicCompletion.evalOneₐ I).toRingHom
  rw [evalOneₐ_adicLogOneAdd] at hu1
  exact not_isUnit_zero hu1

/-- For `I = Ideal.span {x}`, the kernel of `AdicCompletion.evalₐ (span {x}) k` is generated by
`(adicLogOneAdd (span {x}) x ...) ^ k` for every `k : ℕ`. -/
theorem ker_evalₐ_span_eq_span_adicLogOneAdd_pow (x : A) (k : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ (Ideal.span {x}) k).toRingHom =
      Ideal.span {(adicLogOneAdd (Ideal.span {x}) x (Ideal.mem_span_singleton_self x)) ^ k} := by
  let I : Ideal A := Ideal.span {x}
  have hker : RingHom.ker (AdicCompletion.evalₐ I k).toRingHom =
      Ideal.span {(AdicCompletion.of I A x) ^ k} := by
    ext z
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    have hev : AdicCompletion.evalₐ I k z = 0 ↔ AdicCompletion.eval I A k z = 0 :=
      ⟨fun h0 ↦ by
        rw [← AdicCompletion.factor_evalₐ_eq_eval I z (by simp), h0, map_zero],
       fun h0 ↦ by
        rw [← AdicCompletion.factor_eval_eq_evalₐ I z (by simp), h0, map_zero]⟩
    rw [hev, ← LinearMap.mem_ker,
      ← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton x),
      Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_pow, AdicCompletion.algebraMap_apply]
    rfl
  rw [hker, adicLogOneAdd_eq_of_mul_unit, mul_pow]
  symm
  exact Ideal.span_singleton_mul_right_unit ((adicLogUnitFactor I x _).isUnit.pow k) _

/-- For `I = Ideal.span {x}`, `RingHom.ker (evalOneₐ (span {x}))` is the principal ideal
generated by `adicLogOneAdd (span {x}) x (mem_span_singleton_self x)`. -/
theorem ker_evalOneₐ_span_eq_span_adicLogOneAdd (x : A) :
    RingHom.ker (AdicCompletion.evalOneₐ (Ideal.span {x})).toRingHom =
      Ideal.span {adicLogOneAdd (Ideal.span {x}) x (Ideal.mem_span_singleton_self x)} := by
  have h1 : RingHom.ker (AdicCompletion.evalₐ (Ideal.span {x}) 1).toRingHom =
      Ideal.span {adicLogOneAdd (Ideal.span {x}) x (Ideal.mem_span_singleton_self x)} :=
    (ker_evalₐ_span_eq_span_adicLogOneAdd_pow x 1).trans (by rw [pow_one])
  rw [← h1]
  ext z
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  have heq : (Ideal.span {x} : Ideal A) ^ 1 = Ideal.span {x} := pow_one _
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨ra, hza⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (Ideal.span {x}) 1 z)
    rw [← AdicCompletion.factorₐ_evalₐ_one, ← hza] at hz
    rw [← hza]
    have hmem : ra ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (heq.symm ▸ hmem)
  · rw [← AdicCompletion.factorₐ_evalₐ_one, hz, map_zero]

end UniformizerTheorem

/-! ### 4. Multiplicative-to-Additive Homomorphism, Power Law, and Functoriality -/

section FunctionalEquationAndFunctoriality

private lemma subst_X0_add_X1_exp_rat :
    PowerSeries.subst
        ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) + MvPowerSeries.X 1)
        (PowerSeries.exp ℚ) =
      PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) (PowerSeries.exp ℚ) *
        PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) (PowerSeries.exp ℚ) := by
  ext e
  rw [PowerSeries.coeff_subst_X_zero_add_X_one, PowerSeries.coeff_subst_X_zero_subst_mul_X_one,
    PowerSeries.coeff_exp, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hfac : ((e 1 + e 0).choose (e 0) : ℚ) * ((e 1).factorial : ℚ) * ((e 0).factorial : ℚ) =
      ((e 1 + e 0).factorial : ℚ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (e 1) (e 0)
  rw [add_comm (e 1) (e 0)] at hfac
  have _ : ((e 0).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have _ : ((e 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have _ : ((e 0 + e 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  linarith

private lemma bivariate_log_mul_rat :
    PowerSeries.subst
        ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) + MvPowerSeries.X 1 +
          MvPowerSeries.X 0 * MvPowerSeries.X 1)
        (PowerSeries.log ℚ) =
      PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) (PowerSeries.log ℚ) +
        PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) (PowerSeries.log ℚ) := by
  let X0 : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let X1 : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  let L0 : MvPowerSeries (Fin 2) ℚ := PowerSeries.subst X0 (PowerSeries.log ℚ)
  let L1 : MvPowerSeries (Fin 2) ℚ := PowerSeries.subst X1 (PowerSeries.log ℚ)
  have hc0 : MvPowerSeries.constantCoeff L0 = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 0) _
      PowerSeries.constantCoeff_log
  have hc1 : MvPowerSeries.constantCoeff L1 = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 1) _
      PowerSeries.constantCoeff_log
  let L : Fin 2 → MvPowerSeries (Fin 2) ℚ := ![L0, L1]
  have hL : MvPowerSeries.HasSubst L :=
    ⟨fun s ↦ by
      fin_cases s
      · simp [L, hc0]
      · simp [L, hc1],
     fun _ ↦ Set.toFinite _⟩
  have hX01 : PowerSeries.HasSubst (X0 + X1) :=
    (PowerSeries.HasSubst.X 0).add (PowerSeries.HasSubst.X 1)
  have hL01 : PowerSeries.HasSubst (L0 + L1) :=
    (PowerSeries.HasSubst.of_constantCoeff_zero hc0).add
      (PowerSeries.HasSubst.of_constantCoeff_zero hc1)
  have hexp := congrArg (MvPowerSeries.substAlgHom hL) subst_X0_add_X1_exp_rat
  rw [map_mul] at hexp
  have hlhs : (MvPowerSeries.substAlgHom hL) (PowerSeries.subst (X0 + X1) (PowerSeries.exp ℚ)) =
      PowerSeries.subst (L0 + L1) (PowerSeries.exp ℚ) := by
    rw [MvPowerSeries.coe_substAlgHom, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply hX01.const hL]
    have heval : MvPowerSeries.subst L (X0 + X1) = L0 + L1 := by
      rw [← MvPowerSeries.coe_substAlgHom hL, map_add, MvPowerSeries.coe_substAlgHom,
        MvPowerSeries.subst_X hL, MvPowerSeries.subst_X hL]
      rfl
    rw [heval]
    rfl
  have hrhs_var : ∀ i : Fin 2,
      (MvPowerSeries.substAlgHom (R := ℚ) hL)
        (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) (PowerSeries.exp ℚ)) =
        1 + MvPowerSeries.X i := fun i ↦ by
    have hXi : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) :=
      PowerSeries.HasSubst.X i
    rw [MvPowerSeries.coe_substAlgHom, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (R := ℚ) hXi.const hL,
      MvPowerSeries.subst_X hL]
    have hLi : L i =
        PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) (PowerSeries.log ℚ) := by
      fin_cases i
      · rfl
      · rfl
    rw [hLi, ← PowerSeries.subst_def,
      ← PowerSeries.subst_comp_subst_apply (R := ℚ) (PowerSeries.HasSubst.log (A := ℚ)) hXi,
      PowerSeries.subst_exp_log ℚ, PowerSeries.subst_add (R := ℚ) hXi,
      ← PowerSeries.coe_substAlgHom (R := ℚ) hXi, map_one,
      PowerSeries.substAlgHom_X]
  rw [hlhs, hrhs_var 0, hrhs_var 1] at hexp
  have hexpsub : PowerSeries.subst (L0 + L1) (PowerSeries.exp ℚ - 1) = X0 + X1 + X0 * X1 := by
    rw [PowerSeries.subst_sub hL01, hexp, ← PowerSeries.coe_substAlgHom hL01, map_one]
    ring
  have hlog := congrArg (PowerSeries.subst · (PowerSeries.log ℚ)) hexpsub
  rw [← PowerSeries.subst_comp_subst_apply (R := ℚ) (S := ℚ) PowerSeries.HasSubst.exp_sub_one hL01,
    PowerSeries.subst_log_exp_sub_one ℚ, PowerSeries.subst_X hL01] at hlog
  exact hlog.symm

/-- Ideal closure of `(1 + x)(1 + y) - 1 = x + y + x * y` for `x, y ∈ I`. -/
theorem oneAddMulSubOne_mem {A : Type u} [CommRing A] {I : Ideal A} {x y : A}
    (hx : x ∈ I) (hy : y ∈ I) : x + y + x * y ∈ I :=
  Ideal.add_mem I (Ideal.add_mem I hx hy) (Ideal.mul_mem_right y I hx)

/-- Multiplicative-to-additive homomorphism identity
`log_I((1 + x)(1 + y)) = log_I(1 + x) + log_I(1 + y)` in `AdicCompletion I A`. -/
theorem adicLogOneAdd_mul {A : Type u} [CommRing A] [Algebra ℚ A] (I : Ideal A)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    adicLogOneAdd I (x + y + x * y) (oneAddMulSubOne_mem hx hy) =
      adicLogOneAdd I x hx + adicLogOneAdd I y hy := by
  refine AdicCompletion.ext_evalₐ fun k ↦ ?_
  rw [map_add]
  let B := A ⧸ I ^ k
  let pt : Fin 2 → MvPowerSeries Empty B :=
    ![MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) x),
      MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) y)]
  have hpt : MvPowerSeries.HasSubst pt :=
    ⟨fun s ↦ by
      fin_cases s
      · change IsNilpotent (MvPowerSeries.constantCoeff
          (MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) x) : MvPowerSeries Empty B))
        rw [MvPowerSeries.constantCoeff_C]
        exact ⟨k, by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.pow_mem_pow hx k⟩
      · change IsNilpotent (MvPowerSeries.constantCoeff
          (MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) y) : MvPowerSeries Empty B))
        rw [MvPowerSeries.constantCoeff_C]
        exact ⟨k, by
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.pow_mem_pow hy k⟩,
     fun _ ↦ Set.toFinite _⟩
  have hspec := congrArg
    (fun F ↦ MvPowerSeries.constantCoeff ((MvPowerSeries.substAlgHom (R := ℚ) hpt) F))
    bivariate_log_mul_rat
  have hspec' : MvPowerSeries.constantCoeff
      ((MvPowerSeries.substAlgHom (R := ℚ) hpt)
        (PowerSeries.subst
          ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) + MvPowerSeries.X 1 +
            MvPowerSeries.X 0 * MvPowerSeries.X 1)
          (PowerSeries.log ℚ))) =
    MvPowerSeries.constantCoeff
      ((MvPowerSeries.substAlgHom (R := ℚ) hpt)
        (PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) (PowerSeries.log ℚ))) +
    MvPowerSeries.constantCoeff
      ((MvPowerSeries.substAlgHom (R := ℚ) hpt)
        (PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) (PowerSeries.log ℚ))) := by
    simpa only [map_add] using hspec
  have hrat_bridge : ∀ (z : A) (hz : z ∈ I),
      MvPowerSeries.constantCoeff
        (PowerSeries.subst (MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) z) :
          MvPowerSeries Empty B) (PowerSeries.log ℚ)) =
      AdicCompletion.evalₐ I k (adicLogOneAdd I z hz) := fun z hz ↦ by
    have hcz : PowerSeries.HasSubst
        (MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) z) : MvPowerSeries Empty B) :=
      ⟨k, by
        rw [MvPowerSeries.constantCoeff_C, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow hz k⟩
    rw [adicLogOneAdd, adicEvalPowerSeriesₐ, AdicCompletion.evalₐ_liftAlgHom]
    change _ = MvPowerSeries.constantCoeff (PowerSeries.substAlgHom hcz (PowerSeries.log A))
    rw [PowerSeries.coe_substAlgHom, PowerSeries.constantCoeff_subst hcz,
      PowerSeries.constantCoeff_subst hcz]
    refine finsum_congr fun d ↦ ?_
    rw [← PowerSeries.map_log (algebraMap ℚ A), PowerSeries.coeff_map,
      IsScalarTower.algebraMap_smul A]
  let X0 : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0
  let X1 : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 1
  have hX01m : PowerSeries.HasSubst (X0 + X1 + X0 * X1) :=
    ((PowerSeries.HasSubst.X 0).add (PowerSeries.HasSubst.X 1)).add
      ((PowerSeries.HasSubst.X 0).mul_left)
  have hev_i : ∀ i : Fin 2,
      (MvPowerSeries.substAlgHom (R := ℚ) hpt)
        (PowerSeries.subst (MvPowerSeries.X i) (PowerSeries.log ℚ)) =
        PowerSeries.subst (pt i) (PowerSeries.log ℚ) := fun i ↦ by
    rw [MvPowerSeries.coe_substAlgHom, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X i).const hpt,
      MvPowerSeries.subst_X hpt]
    rfl
  have hevmul : (MvPowerSeries.substAlgHom (R := ℚ) hpt)
      (PowerSeries.subst (X0 + X1 + X0 * X1) (PowerSeries.log ℚ)) =
      PowerSeries.subst
        (MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) (x + y + x * y))) (PowerSeries.log ℚ) := by
    rw [MvPowerSeries.coe_substAlgHom, PowerSeries.subst_def,
      MvPowerSeries.subst_comp_subst_apply hX01m.const hpt]
    have hpt_poly : MvPowerSeries.subst pt (X0 + X1 + X0 * X1) =
        MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) (x + y + x * y)) := by
      rw [← MvPowerSeries.coe_substAlgHom (R := ℚ) hpt, map_add, map_add, map_mul,
        MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X hpt, MvPowerSeries.subst_X hpt]
      simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_mul, ← map_add]
    rw [hpt_poly]
    rfl
  have hp0 : pt 0 = MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) x) := rfl
  have hp1 : pt 1 = MvPowerSeries.C (Ideal.Quotient.mk (I ^ k) y) := rfl
  rw [hevmul, hev_i 0, hev_i 1, hp0, hp1,
    hrat_bridge _ (oneAddMulSubOne_mem hx hy), hrat_bridge x hx, hrat_bridge y hy] at hspec'
  exact hspec'

/-- Multiplicative inverse rule: if `(1 + x) * (1 + y) = 1` with `x, y ∈ I`, then
`adicLogOneAdd I y hy = -adicLogOneAdd I x hx`. -/
theorem adicLogOneAdd_neg_of_mul_eq_one {A : Type u} [CommRing A] [Algebra ℚ A]
    (I : Ideal A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) (hmul : (1 + x) * (1 + y) = 1) :
    adicLogOneAdd I y hy = -adicLogOneAdd I x hx := by
  have hxy0 : x + y + x * y = 0 := by
    calc
      x + y + x * y = (1 + x) * (1 + y) - 1 := by ring
      _ = 0 := by rw [hmul, sub_self]
  have hsum := adicLogOneAdd_mul I hx hy
  have hzero : adicLogOneAdd I (x + y + x * y) (oneAddMulSubOne_mem hx hy) =
      adicLogOneAdd I 0 (zero_mem I) := by
    congr 1
  rw [hzero, adicLogOneAdd_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum.symm

/-- For `x ∈ I` and `m : ℕ`, `(1 + x) ^ m - 1 ∈ I`. -/
theorem oneAddPowSubOne_mem {A : Type u} [CommRing A] {I : Ideal A} {x : A}
    (hx : x ∈ I) (m : ℕ) : (1 + x) ^ m - 1 ∈ I := by
  induction m with
  | zero => simp [zero_mem I]
  | succ m ih =>
    have hstep : (1 + x) ^ (m + 1) - 1 =
        ((1 + x) ^ m - 1) + x + ((1 + x) ^ m - 1) * x := by ring
    rw [hstep]
    exact oneAddMulSubOne_mem ih hx

/-- Power scaling law `log_I((1 + x)^m) = (m : ℚ) • log_I(1 + x)` for all `m ∈ ℕ`. -/
theorem adicLogOneAdd_pow {A : Type u} [CommRing A] [Algebra ℚ A] (I : Ideal A)
    {x : A} (hx : x ∈ I) (m : ℕ) :
    adicLogOneAdd I ((1 + x) ^ m - 1) (oneAddPowSubOne_mem hx m) =
      (m : ℚ) • adicLogOneAdd I x hx := by
  induction m with
  | zero =>
    have h0 : adicLogOneAdd I ((1 + x) ^ 0 - 1) (oneAddPowSubOne_mem hx 0) =
        adicLogOneAdd I 0 (zero_mem I) := by
      congr 1
      ring
    rw [h0, adicLogOneAdd_zero, Nat.cast_zero, zero_smul]
  | succ m ih =>
    have hstep : (1 + x) ^ (m + 1) - 1 =
        ((1 + x) ^ m - 1) + x + ((1 + x) ^ m - 1) * x := by ring
    have heq : adicLogOneAdd I ((1 + x) ^ (m + 1) - 1) (oneAddPowSubOne_mem hx (m + 1)) =
        adicLogOneAdd I (((1 + x) ^ m - 1) + x + ((1 + x) ^ m - 1) * x)
          (oneAddMulSubOne_mem (oneAddPowSubOne_mem hx m) hx) := by
      congr 1
    rw [heq, adicLogOneAdd_mul I (oneAddPowSubOne_mem hx m) hx, ih,
      Nat.cast_succ, add_smul, one_smul]

/-- Continuous `ℚ`-algebra homomorphism `AdicCompletion I A →ₐ[ℚ] AdicCompletion J B` induced
by any `ℚ`-algebra homomorphism `σ : A →ₐ[ℚ] B` satisfying `σ(I) ⊆ J`. -/
@[expose] noncomputable def adicMapAlgHom {A : Type u} {B : Type v} [CommRing A] [Algebra ℚ A]
    [CommRing B] [Algebra ℚ B] (I : Ideal A) (J : Ideal B) (σ : A →ₐ[ℚ] B)
    (hσ : ∀ a ∈ I, σ a ∈ J) : AdicCompletion I A →ₐ[ℚ] AdicCompletion J B :=
  { (AdicCompletion.liftRingHom J
      (fun k ↦ (Ideal.quotientMap (J ^ k) σ.toRingHom (by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
          exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hσ) k)).comp
        (AdicCompletion.evalₐ I k).toRingHom)
      (fun {m n} hle ↦ by
        ext z
        have htr : Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n z) =
            AdicCompletion.evalₐ I m z := by
          rcases AdicCompletion.mk_surjective I A z with ⟨c, rfl⟩
          rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
          exact AdicCompletion.Ideal.mk_eq_mk I hle c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        rw [← htr]
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n z)
        rw [← hr]
        rfl)) with
    commutes' := fun q ↦ RingHom.map_rat_algebraMap _ q }

@[simp]
theorem evalₐ_adicMapAlgHom {A : Type u} {B : Type v} [CommRing A] [Algebra ℚ A]
    [CommRing B] [Algebra ℚ B] (I : Ideal A) (J : Ideal B) (σ : A →ₐ[ℚ] B)
    (hσ : ∀ a ∈ I, σ a ∈ J) (k : ℕ) (z : AdicCompletion I A) :
    AdicCompletion.evalₐ J k (adicMapAlgHom I J σ hσ z) =
      Ideal.quotientMap (J ^ k) σ.toRingHom (by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
          exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hσ) k)
        (AdicCompletion.evalₐ I k z) := by
  simp only [adicMapAlgHom, AlgHom.coe_mk, AdicCompletion.evalₐ_liftRingHom]
  rfl

@[simp]
theorem adicMapAlgHom_of {A : Type u} {B : Type v} [CommRing A] [Algebra ℚ A]
    [CommRing B] [Algebra ℚ B] (I : Ideal A) (J : Ideal B) (σ : A →ₐ[ℚ] B)
    (hσ : ∀ a ∈ I, σ a ∈ J) (a : A) :
    adicMapAlgHom I J σ hσ (AdicCompletion.of I A a) = AdicCompletion.of J B (σ a) := by
  refine AdicCompletion.ext_evalₐ fun k ↦ ?_
  rw [evalₐ_adicMapAlgHom, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  rfl

/-- Functoriality of the adic logarithm: `σ̂(log_I(1 + x)) = log_J(1 + σ(x))`. -/
theorem adicMapAlgHom_adicLogOneAdd {A : Type u} {B : Type v} [CommRing A] [Algebra ℚ A]
    [CommRing B] [Algebra ℚ B] (I : Ideal A) (J : Ideal B) (σ : A →ₐ[ℚ] B)
    (hσ : ∀ a ∈ I, σ a ∈ J) {x : A} (hx : x ∈ I) :
    adicMapAlgHom I J σ hσ (adicLogOneAdd I x hx) =
      adicLogOneAdd J (σ x) (hσ x hx) := by
  refine AdicCompletion.ext_evalₐ fun k ↦ ?_
  rw [evalₐ_adicMapAlgHom, adicLogOneAdd, adicLogOneAdd, evalₐ_adicEvalPowerSeriesₐ,
    evalₐ_adicEvalPowerSeriesₐ, Ideal.quotientMap_mk]
  congr 1
  simp only [adicSeriesPartialSum, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  rw [PowerSeries.coeff_log, PowerSeries.coeff_log]
  split_ifs
  · exact map_zero σ
  · exact σ.commutes _

/-- Cyclotomic equivariance: if `σ : A →ₐ[ℚ] A` preserves `I` and `1 + σ x = (1 + x) ^ c`
for `c : ℕ`, then `σ̂(log_I(1 + x)) = (c : ℚ) • log_I(1 + x)`. -/
theorem adicMapAlgHom_adicLogOneAdd_of_pow {A : Type u} [CommRing A] [Algebra ℚ A]
    (I : Ideal A) (σ : A →ₐ[ℚ] A) (hσ : ∀ a ∈ I, σ a ∈ I) {x : A} (hx : x ∈ I)
    (c : ℕ) (hpow : 1 + σ x = (1 + x) ^ c) :
    adicMapAlgHom I I σ hσ (adicLogOneAdd I x hx) =
      (c : ℚ) • adicLogOneAdd I x hx := by
  rw [adicMapAlgHom_adicLogOneAdd]
  have hsub : σ x = (1 + x) ^ c - 1 := eq_sub_of_add_eq' hpow
  have heq : adicLogOneAdd I (σ x) (hσ x hx) =
      adicLogOneAdd I ((1 + x) ^ c - 1) (oneAddPowSubOne_mem hx c) := by
    congr 1
  rw [heq, adicLogOneAdd_pow]

end FunctionalEquationAndFunctoriality

/-! ### 5. Fontaine's Period `t(ε) = log([ε]) ∈ BDeRhamPlus R p` and Cyclotomic Action -/

section FontainePeriodT

private lemma fontaineThetaInvertP_algebraMap_eq (R : Type u) [CommRing R] (p : ℕ)
    [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (w : WittVector p (PreTilt R p)) :
    fontaineThetaInvertP R p
        (algebraMap (WittVector p (PreTilt R p))
          (Localization.Away (p : WittVector p (PreTilt R p))) w) =
      algebraMap R (Localization.Away (p : R)) (WittVector.fontaineTheta R p w) :=
  IsLocalization.Away.lift_eq (p : WittVector p (PreTilt R p))
    (by simpa using IsLocalization.Away.algebraMap_isUnit (p : R)) w

/-- The localized Teichmüller difference `[ε] - 1` in `Localization.Away (p : 𝕎 R♭)`. -/
@[expose] noncomputable def teichmullerSubOne (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] (ε : PreTilt R p) :
    Localization.Away (p : WittVector p (PreTilt R p)) :=
  algebraMap (WittVector p (PreTilt R p))
    (Localization.Away (p : WittVector p (PreTilt R p)))
    (WittVector.teichmuller p ε - 1)

section FixedRing

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]

@[simp]
theorem fontaineThetaInvertP_teichmullerSubOne (ε : PreTilt R p) :
    fontaineThetaInvertP R p (teichmullerSubOne R p ε) =
      algebraMap R (Localization.Away (p : R)) ε.untilt - 1 := by
  rw [teichmullerSubOne, map_sub, map_one, map_sub, map_one,
    fontaineThetaInvertP_algebraMap_eq, WittVector.fontaineTheta_teichmuller]

/-- Whenever `ε.untilt = 1`, `[ε] - 1` lies in `RingHom.ker (fontaineThetaInvertP R p)`. -/
theorem teichmullerSubOne_mem_ker (ε : PreTilt R p) (hε : ε.untilt = 1) :
    teichmullerSubOne R p ε ∈ RingHom.ker (fontaineThetaInvertP R p) := by
  rw [RingHom.mem_ker, fontaineThetaInvertP_teichmullerSubOne, hε, map_one, sub_self]

/-- Fontaine's period `t(ε) = log([ε]) ∈ BDeRhamPlus R p` associated to any compatible `p`-power
root system `ε ∈ R♭` with `ε.untilt = 1`. -/
@[expose]
noncomputable def fontainePeriodT (ε : PreTilt R p) (hε : ε.untilt = 1) : BDeRhamPlus R p :=
  adicLogOneAdd (RingHom.ker (fontaineThetaInvertP R p))
    (teichmullerSubOne R p ε) (teichmullerSubOne_mem_ker R p ε hε)

@[simp]
theorem fontainePeriodT_one :
    fontainePeriodT R p 1 (map_one PreTilt.untilt) = 0 := by
  change adicLogOneAdd (RingHom.ker (fontaineThetaInvertP R p))
    (teichmullerSubOne R p 1) _ = 0
  have h1 : teichmullerSubOne R p 1 = 0 := by simp [teichmullerSubOne]
  have heq : adicLogOneAdd (RingHom.ker (fontaineThetaInvertP R p))
      (teichmullerSubOne R p 1) (teichmullerSubOne_mem_ker R p 1 (map_one PreTilt.untilt)) =
      adicLogOneAdd (RingHom.ker (fontaineThetaInvertP R p)) 0 (zero_mem _) := by
    congr 1
  rw [heq, adicLogOneAdd_zero]

/-- Multiplicative-to-additive homomorphism `t(ε₁ * ε₂) = t(ε₁) + t(ε₂)` in `BDeRhamPlus R p`. -/
theorem fontainePeriodT_mul {ε₁ ε₂ : PreTilt R p} (h₁ : ε₁.untilt = 1) (h₂ : ε₂.untilt = 1) :
    fontainePeriodT R p (ε₁ * ε₂) (by rw [map_mul, h₁, h₂, mul_one]) =
      fontainePeriodT R p ε₁ h₁ + fontainePeriodT R p ε₂ h₂ := by
  change adicLogOneAdd _ (teichmullerSubOne R p (ε₁ * ε₂)) _ =
    adicLogOneAdd _ (teichmullerSubOne R p ε₁) _ +
      adicLogOneAdd _ (teichmullerSubOne R p ε₂) _
  have hmul : teichmullerSubOne R p (ε₁ * ε₂) =
      teichmullerSubOne R p ε₁ + teichmullerSubOne R p ε₂ +
        teichmullerSubOne R p ε₁ * teichmullerSubOne R p ε₂ := by
    simp only [teichmullerSubOne, map_sub, map_mul, map_one]
    ring
  have heq : adicLogOneAdd (RingHom.ker (fontaineThetaInvertP R p))
      (teichmullerSubOne R p (ε₁ * ε₂))
      (teichmullerSubOne_mem_ker R p (ε₁ * ε₂) (by rw [map_mul, h₁, h₂, mul_one])) =
    adicLogOneAdd (RingHom.ker (fontaineThetaInvertP R p))
      (teichmullerSubOne R p ε₁ + teichmullerSubOne R p ε₂ +
        teichmullerSubOne R p ε₁ * teichmullerSubOne R p ε₂)
      (oneAddMulSubOne_mem (teichmullerSubOne_mem_ker R p ε₁ h₁)
        (teichmullerSubOne_mem_ker R p ε₂ h₂)) := by
    congr 1
  rw [heq, adicLogOneAdd_mul _ (teichmullerSubOne_mem_ker R p ε₁ h₁)
    (teichmullerSubOne_mem_ker R p ε₂ h₂)]
  rfl

/-- Power scaling `t(ε ^ m) = (m : ℚ) • t(ε)` in `BDeRhamPlus R p`. -/
theorem fontainePeriodT_pow {ε : PreTilt R p} (hε : ε.untilt = 1) (m : ℕ) :
    fontainePeriodT R p (ε ^ m) (by rw [map_pow, hε, one_pow]) =
      (m : ℚ) • fontainePeriodT R p ε hε := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : fontainePeriodT R p (ε ^ (m + 1)) (by rw [map_pow, hε, one_pow]) =
        fontainePeriodT R p (ε ^ m * ε) (by rw [map_mul, map_pow, hε, one_pow, mul_one]) := by
      congr 1
      exact pow_succ ε m
    rw [hstep, fontainePeriodT_mul R p (by rw [map_pow, hε, one_pow]) hε, ih,
      Nat.cast_succ, add_smul, one_smul]

/-- In `BDeRhamPlus R p`, `fontainePeriodT R p ε hε` and `of ([ε] - 1)` generate the same
principal ideal. -/
theorem span_fontainePeriodT_eq_span_teichmullerSubOne (ε : PreTilt R p) (hε : ε.untilt = 1) :
    Ideal.span {fontainePeriodT R p ε hε} =
      Ideal.span {(AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p))
        (Localization.Away (p : WittVector p (PreTilt R p))) (teichmullerSubOne R p ε))} :=
  span_adicLogOneAdd_eq_span_of _ _ _

end FixedRing

/-- The cyclotomic Witt element `ξ_p(ε) = ∑_{i=0}^{p-1} [φ⁻¹(ε)]^i ∈ 𝕎 R♭`. -/
@[expose] noncomputable def cyclotomicKerGen (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] (ε : PreTilt R p) : WittVector p (PreTilt R p) :=
  ∑ i ∈ Finset.range p,
    WittVector.teichmuller p ((frobeniusEquiv (PreTilt R p) p).symm ε) ^ i

/-- If `ζ = (φ⁻¹(ε)).untilt` satisfies `∑_{i=0}^{p-1} ζ^i = 0` in `R`, then `ε.untilt = 1`
and `cyclotomicKerGen R p ε ∈ RingHom.ker (fontaineTheta R p)`. -/
theorem cyclotomicKerGen_mem_ker (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] (ε : PreTilt R p)
    (hcyc : ∑ i ∈ Finset.range p, (((frobeniusEquiv (PreTilt R p) p).symm ε).untilt) ^ i = 0) :
    ε.untilt = 1 ∧ cyclotomicKerGen R p ε ∈ RingHom.ker (WittVector.fontaineTheta R p) := by
  let ε1 := (frobeniusEquiv (PreTilt R p) p).symm ε
  have hp_pow : ε1 ^ p = ε := (frobeniusEquiv (PreTilt R p) p).apply_symm_apply ε
  have huntilt : ε.untilt = 1 := by
    have hgeom : (ε1.untilt - 1) * ∑ i ∈ Finset.range p, (ε1.untilt) ^ i =
        (ε1.untilt) ^ p - 1 := mul_geom_sum (ε1.untilt) p
    rw [hcyc, mul_zero, ← map_pow, hp_pow] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  refine ⟨huntilt, ?_⟩
  rw [RingHom.mem_ker, cyclotomicKerGen, map_sum]
  simpa [WittVector.fontaineTheta_teichmuller] using hcyc

private lemma isUnit_one_sub_of_mem {B : Type u} [CommRing B] (I : Ideal B) {z : B}
    (hz : z ∈ I) : IsUnit (1 - AdicCompletion.of I B z) := by
  let g : AdicCompletion.AdicCauchySequence I B :=
    AdicCompletion.AdicCauchySequence.mk I B (fun k ↦ ∑ m ∈ Finset.range k, z ^ m) (fun k ↦ by
      rw [SModEq.sub_mem, Finset.sum_range_succ, sub_add_cancel_left, neg_mem_iff,
        smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_mem_pow hz k)
  refine IsUnit.of_mul_eq_one (AdicCompletion.mkₐ I g) ?_
  refine AdicCompletion.ext_evalₐ fun k ↦ ?_
  have hgk : g.val k = ∑ m ∈ Finset.range k, z ^ m := rfl
  rw [map_mul, map_sub, map_one, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_mkₐ, hgk,
    ← map_one (Ideal.Quotient.mk (I ^ k)), ← map_sub, ← map_mul]
  have hgeom : (1 - z) * (∑ m ∈ Finset.range k, z ^ m) = 1 - z ^ k := by
    have hg0 := geom_sum_mul z k
    linear_combination -hg0
  rw [hgeom, Ideal.Quotient.eq]
  have hsub : 1 - z ^ k - 1 = -(z ^ k) := by ring
  rw [hsub, neg_mem_iff]
  exact Ideal.pow_mem_pow hz k

/-- Fontaine's uniformizer comparison: when `∑_{i=0}^{p-1} ((φ⁻¹ ε).untilt)^i = 0` in `R`,
`fontainePeriodT R p ε` and the cyclotomic element `ξ_p(ε)` generate the exact same principal
ideal in `BDeRhamPlus R p`. -/
theorem span_fontainePeriodT_eq_span_cyclotomicKerGen (R : Type u) [CommRing R] (p : ℕ)
    [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (ε : PreTilt R p)
    (hcyc : ∑ i ∈ Finset.range p, (((frobeniusEquiv (PreTilt R p) p).symm ε).untilt) ^ i = 0) :
    Ideal.span {fontainePeriodT R p ε (cyclotomicKerGen_mem_ker R p ε hcyc).1} =
      Ideal.span {(AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p))
        (Localization.Away (p : WittVector p (PreTilt R p)))
        (algebraMap (WittVector p (PreTilt R p))
          (Localization.Away (p : WittVector p (PreTilt R p)))
          (cyclotomicKerGen R p ε)))} := by
  let I := RingHom.ker (fontaineThetaInvertP R p)
  let B := Localization.Away (p : WittVector p (PreTilt R p))
  let jW := algebraMap (WittVector p (PreTilt R p)) B
  let ε1 := (frobeniusEquiv (PreTilt R p) p).symm ε
  let Z : WittVector p (PreTilt R p) := WittVector.teichmuller p ε1
  have hp_pow : ε1 ^ p = ε := (frobeniusEquiv (PreTilt R p) p).apply_symm_apply ε
  have hfact_W : WittVector.teichmuller p ε - 1 = (Z - 1) * cyclotomicKerGen R p ε := by
    have hZ_pow : Z ^ p = WittVector.teichmuller p ε := by rw [← map_pow, hp_pow]
    rw [← hZ_pow, cyclotomicKerGen]
    exact (mul_geom_sum Z p).symm
  have hpoly_W : cyclotomicKerGen R p ε - (p : WittVector p (PreTilt R p)) =
      (Z - 1) * ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range i, Z ^ j := by
    rw [cyclotomicKerGen, Finset.mul_sum]
    have hp_sum : (p : WittVector p (PreTilt R p)) = ∑ _i ∈ Finset.range p, 1 := by simp
    rw [hp_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_geom_sum Z i).symm
  have hp_unit : IsUnit (jW (p : WittVector p (PreTilt R p))) :=
    IsLocalization.Away.algebraMap_isUnit (p : WittVector p (PreTilt R p))
  let pinv : B := ↑hp_unit.unit⁻¹
  have hpinv_mul : jW (p : WittVector p (PreTilt R p)) * pinv = 1 := by
    change (hp_unit.unit : B) * ↑hp_unit.unit⁻¹ = 1
    exact Units.mul_inv hp_unit.unit
  have hξ_ker : jW (cyclotomicKerGen R p ε) ∈ I := by
    rw [RingHom.mem_ker, fontaineThetaInvertP_algebraMap_eq,
      RingHom.mem_ker.mp (cyclotomicKerGen_mem_ker R p ε hcyc).2, map_zero]
  let q : B := -pinv * jW (∑ i ∈ Finset.range p, ∑ j ∈ Finset.range i, Z ^ j)
  have hBez_B : jW (Z - 1) * q = 1 - pinv * jW (cyclotomicKerGen R p ε) := by
    have hmap := congrArg jW hpoly_W
    rw [map_sub, map_mul] at hmap
    dsimp only [q]
    linear_combination pinv * hmap + hpinv_mul
  have hu_Z : IsUnit (AdicCompletion.of I B (jW (Z - 1))) := by
    have hu_rhs : IsUnit (1 - AdicCompletion.of I B (pinv * jW (cyclotomicKerGen R p ε))) :=
      isUnit_one_sub_of_mem I (Ideal.mul_mem_left I _ hξ_ker)
    have hmul_comp : AdicCompletion.of I B (jW (Z - 1)) * AdicCompletion.of I B q =
        1 - AdicCompletion.of I B (pinv * jW (cyclotomicKerGen R p ε)) := by
      change algebraMap B (AdicCompletion I B) (jW (Z - 1)) *
          algebraMap B (AdicCompletion I B) q =
        1 - algebraMap B (AdicCompletion I B) (pinv * jW (cyclotomicKerGen R p ε))
      rw [← map_mul, hBez_B, map_sub, map_one]
    exact isUnit_of_mul_isUnit_left (hmul_comp.symm ▸ hu_rhs)
  rw [span_fontainePeriodT_eq_span_teichmullerSubOne]
  have hof_fact : AdicCompletion.of I B (teichmullerSubOne R p ε) =
      AdicCompletion.of I B (jW (cyclotomicKerGen R p ε)) *
        AdicCompletion.of I B (jW (Z - 1)) := by
    change algebraMap B (AdicCompletion I B) (teichmullerSubOne R p ε) =
      algebraMap B (AdicCompletion I B) (jW (cyclotomicKerGen R p ε)) *
        algebraMap B (AdicCompletion I B) (jW (Z - 1))
    rw [← map_mul, teichmullerSubOne, hfact_W, map_mul, mul_comm]
  rw [hof_fact]
  exact Ideal.span_singleton_mul_right_unit hu_Z _

/-- Functorial tilt homomorphism `PreTilt R p →+* PreTilt S p` induced by `g : R →+* S`. -/
@[expose] noncomputable def preTiltMap (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    (g : R →+* S) : PreTilt R p →+* PreTilt S p :=
  Perfection.map p (Ideal.quotientMap (Ideal.span {(p : S)}) g fun x hx ↦ by
    rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨g y, by simp⟩)

private lemma ringHom_pow_apply {T : Type*} [CommRing T] (f : T →+* T) (k : ℕ) (z : T) :
    (f ^ k) z = (f^[k]) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    exact congrArg f ih

private lemma fontaineTheta_wittMap_preTiltMap (p : ℕ) [Fact p.Prime] {R : Type u}
    {S : Type v} [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (g : R →+* S) (x : WittVector p (PreTilt R p)) :
    WittVector.fontaineTheta S p (WittVector.map (preTiltMap p g) x) =
      g (WittVector.fontaineTheta R p x) := by
  let IR : Ideal R := Ideal.span {(p : R)}
  let IS : Ideal S := Ideal.span {(p : S)}
  let gm : ModP R p →+* ModP S p := Ideal.quotientMap IS g fun a ha ↦ by
    rcases Ideal.mem_span_singleton.mp ha with ⟨b, rfl⟩
    exact Ideal.mem_span_singleton.mpr ⟨g b, by simp⟩
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := IS) (M := S) _ fun n ↦ ?_)
  rcases n with _ | n
  · simp [SModEq.zero]
  · rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
    let gn : (R ⧸ IR ^ (n + 1)) →+* (S ⧸ IS ^ (n + 1)) :=
      Ideal.quotientMap (IS ^ (n + 1)) g fun a ha ↦ by
        rw [Ideal.span_singleton_pow] at ha ⊢
        rcases Ideal.mem_span_singleton.mp ha with ⟨b, rfl⟩
        exact Ideal.mem_span_singleton.mpr ⟨g b, by simp⟩
    have hgn : Ideal.Quotient.mk (IS ^ (n + 1)) (g (WittVector.fontaineTheta R p x)) =
        gn (Ideal.Quotient.mk (IR ^ (n + 1)) (WittVector.fontaineTheta R p x)) := rfl
    rw [hgn, WittVector.mk_pow_fontaineTheta, WittVector.mk_pow_fontaineTheta]
    have hghost : ∀ w : WittVector p (R ⧸ IR),
        WittVector.ghostComponentModPPow n (WittVector.map gm w) =
          gn (WittVector.ghostComponentModPPow n w) := fun w ↦ by
      obtain ⟨w0, rfl⟩ := WittVector.map_surjective _ Ideal.Quotient.mk_surjective w
      have hmap : WittVector.map gm (WittVector.map (Ideal.Quotient.mk IR) w0) =
          WittVector.map (Ideal.Quotient.mk IS) (WittVector.map g w0) := by
        ext k
        simp only [WittVector.map_coeff]
        rfl
      rw [hmap, WittVector.ghostComponentModPPow_map_mk, WittVector.ghostComponentModPPow_map_mk]
      change Ideal.Quotient.mk (IS ^ (n + 1))
          (WittVector.ghostComponent n (WittVector.map g w0)) =
        Ideal.Quotient.mk (IS ^ (n + 1)) (g (WittVector.ghostComponent n w0))
      congr 1
      rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
        MvPolynomial.map_aeval, MvPolynomial.aeval_def,
        RingHom.ext_int (g.comp (algebraMap ℤ R)) (algebraMap ℤ S)]
      exact congrArg (fun h ↦ MvPolynomial.eval₂ (algebraMap ℤ S) h _) (funext fun _ ↦ by simp)
    let eR := frobeniusEquiv (PreTilt R p) p
    let eS := frobeniusEquiv (PreTilt S p) p
    have hfrobIter : ∀ (k : ℕ) (z : PreTilt R p),
        eS.symm^[k] (preTiltMap p g z) = preTiltMap p g (eR.symm^[k] z) := by
      intro k
      induction k with
      | zero => exact fun _ ↦ rfl
      | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        refine eS.injective ?_
        rw [RingEquiv.apply_symm_apply]
        change preTiltMap p g _ = (preTiltMap p g (eR.symm _)) ^ p
        rw [← map_pow]
        exact congrArg (preTiltMap p g) (eR.apply_symm_apply _).symm
    dsimp [WittVector.fontaineThetaModPPow]
    rw [← hghost]
    congr 1
    ext k
    simp only [WittVector.map_coeff]
    rw [ringHom_pow_apply (eS.symm : PreTilt S p →+* PreTilt S p) n,
      ringHom_pow_apply (eR.symm : PreTilt R p →+* PreTilt R p) n]
    change PreTilt.coeff 0 (eS.symm^[n] (preTiltMap p g (x.coeff k))) =
      gm (PreTilt.coeff 0 (eR.symm^[n] (x.coeff k)))
    rw [hfrobIter]
    rfl

/-- Compatibility of `PreTilt.untilt` with `preTiltMap p g` along `g : R →+* S`. -/
theorem untilt_preTiltMap (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (g : R →+* S) (ε : PreTilt R p) :
    (preTiltMap p g ε).untilt = g ε.untilt := by
  rw [← WittVector.fontaineTheta_teichmuller, ← WittVector.map_teichmuller,
    fontaineTheta_wittMap_preTiltMap, WittVector.fontaineTheta_teichmuller]

/-- Kernel preservation of localized Witt maps along `g : R →+* S`. -/
theorem awayLift_preTiltMap_mem_ker (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (g : R →+* S) {z : Localization.Away (p : WittVector p (PreTilt R p))}
    (hz : z ∈ RingHom.ker (fontaineThetaInvertP R p)) :
    (Localization.awayLift
      ((algebraMap (WittVector p (PreTilt S p))
          (Localization.Away (p : WittVector p (PreTilt S p)))).comp
        (WittVector.map (preTiltMap p g)))
      (p : WittVector p (PreTilt R p))
      (by simpa using (IsLocalization.Away.algebraMap_isUnit
        (p : WittVector p (PreTilt S p))))) z ∈
      RingHom.ker (fontaineThetaInvertP S p) := by
  let wMap := Localization.awayLift
    ((algebraMap (WittVector p (PreTilt S p))
        (Localization.Away (p : WittVector p (PreTilt S p)))).comp
      (WittVector.map (preTiltMap p g)))
    (p : WittVector p (PreTilt R p))
    (by simpa using IsLocalization.Away.algebraMap_isUnit (p : WittVector p (PreTilt S p)))
  let gLoc : Localization.Away (p : R) →+* Localization.Away (p : S) :=
    Localization.awayLift ((algebraMap S (Localization.Away (p : S))).comp g) (p : R)
      (by simpa using IsLocalization.Away.algebraMap_isUnit (p : S))
  have hcomm : (fontaineThetaInvertP S p).comp wMap = gLoc.comp (fontaineThetaInvertP R p) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
    ext w
    simp only [RingHom.comp_apply]
    have hw1 : wMap (algebraMap (WittVector p (PreTilt R p)) _ w) =
        algebraMap (WittVector p (PreTilt S p)) _ (WittVector.map (preTiltMap p g) w) :=
      IsLocalization.Away.lift_eq (p : WittVector p (PreTilt R p)) _ w
    rw [hw1, fontaineThetaInvertP_algebraMap_eq, fontaineThetaInvertP_algebraMap_eq,
      fontaineTheta_wittMap_preTiltMap]
    exact (IsLocalization.Away.lift_eq (S := Localization.Away (p : R))
      (g := (algebraMap S (Localization.Away (p : S))).comp g) (p : R) _
      (WittVector.fontaineTheta R p w)).symm
  rw [RingHom.mem_ker] at hz ⊢
  have happ := congrArg (fun f : Localization.Away (p : WittVector p (PreTilt R p)) →+*
      Localization.Away (p : S) ↦ f z) hcomm
  dsimp at happ
  rw [hz, map_zero] at happ
  exact happ

/-- Functorial `ℚ`-algebra homomorphism `BDeRhamPlus R p →ₐ[ℚ] BDeRhamPlus S p` induced by
any ring homomorphism `g : R →+* S` between `(p)`-adically complete rings. -/
@[expose] noncomputable def bDeRhamPlusMap (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (g : R →+* S) : BDeRhamPlus R p →ₐ[ℚ] BDeRhamPlus S p :=
  adicMapAlgHom
    (RingHom.ker (fontaineThetaInvertP R p))
    (RingHom.ker (fontaineThetaInvertP S p))
    { (Localization.awayLift
        ((algebraMap (WittVector p (PreTilt S p))
            (Localization.Away (p : WittVector p (PreTilt S p)))).comp
          (WittVector.map (preTiltMap p g)))
        (p : WittVector p (PreTilt R p))
        (by simpa using (IsLocalization.Away.algebraMap_isUnit
          (p : WittVector p (PreTilt S p))))) with
      commutes' := fun q ↦ RingHom.map_rat_algebraMap _ q }
    (fun _ hz ↦ awayLift_preTiltMap_mem_ker p g hz)

@[simp]
theorem bDeRhamPlusMap_of (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (g : R →+* S) (w : WittVector p (PreTilt R p)) :
    bDeRhamPlusMap p g
        (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p))
          (Localization.Away (p : WittVector p (PreTilt R p)))
          (algebraMap (WittVector p (PreTilt R p))
            (Localization.Away (p : WittVector p (PreTilt R p))) w)) =
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP S p))
        (Localization.Away (p : WittVector p (PreTilt S p)))
        (algebraMap (WittVector p (PreTilt S p))
          (Localization.Away (p : WittVector p (PreTilt S p)))
          (WittVector.map (preTiltMap p g) w)) := by
  refine (adicMapAlgHom_of _ _ _ _ _).trans ?_
  congr 1
  simp only [AlgHom.coe_mk, Localization.awayLift, IsLocalization.Away.lift_eq,
    RingHom.comp_apply]

/-- Naturality of Fontaine's period `fontainePeriodT` along any ring homomorphism `g : R →+* S`. -/
theorem bDeRhamPlusMap_fontainePeriodT (p : ℕ) [Fact p.Prime] {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (g : R →+* S) (ε : PreTilt R p) (hε : ε.untilt = 1) :
    bDeRhamPlusMap p g (fontainePeriodT R p ε hε) =
      fontainePeriodT S p (preTiltMap p g ε)
        (by rw [untilt_preTiltMap, hε, map_one]) := by
  refine (adicMapAlgHom_adicLogOneAdd _ _ _ _
    (teichmullerSubOne_mem_ker R p ε hε)).trans ?_
  change adicLogOneAdd _ _ _ = adicLogOneAdd _ _ _
  congr 1
  rw [teichmullerSubOne, teichmullerSubOne]
  simp only [AlgHom.coe_mk, Localization.awayLift, IsLocalization.Away.lift_eq,
    RingHom.comp_apply, map_sub, map_one, WittVector.map_teichmuller]

/-- Galois cyclotomic scaling law in `BDeRhamPlus R p`: if `g : R →+* R` induces
`preTiltMap p g ε = ε ^ c` (`c ∈ ℕ`), then `BDeRhamPlus(g)(t(ε)) = (c : ℚ) • t(ε)`. -/
theorem bDeRhamPlusMap_fontainePeriodT_cyclotomic (p : ℕ) [Fact p.Prime] {R : Type u}
    [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (g : R →+* R) (ε : PreTilt R p) (hε : ε.untilt = 1) (c : ℕ)
    (hcyc : preTiltMap p g ε = ε ^ c) :
    bDeRhamPlusMap p g (fontainePeriodT R p ε hε) =
      (c : ℚ) • fontainePeriodT R p ε hε := by
  rw [bDeRhamPlusMap_fontainePeriodT]
  have heq : fontainePeriodT R p (preTiltMap p g ε)
      (by rw [untilt_preTiltMap, hε, map_one]) =
      fontainePeriodT R p (ε ^ c) (by rw [map_pow, hε, one_pow]) := by
    congr 1
  rw [heq, fontainePeriodT_pow]

end FontainePeriodT

/-! ### 6. Classical `ℚ[[X]]` Witness and Sharpness Counterexamples -/

section WitnessAndSharpness

/-- In `ℚ[X]`, the indeterminate `X` belongs to `(X)` and does not belong to `(X) ^ 2`. -/
theorem polyX_notMem_span_sq :
    (Polynomial.X : ℚ[X]) ∉ (Ideal.span {(Polynomial.X : ℚ[X])}) ^ 2 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨q, hq⟩
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hq
  rw [show (Polynomial.X : ℚ[X]) ^ 2 * q = q * Polynomial.X ^ 2 by ring,
    Polynomial.coeff_mul_X_pow'] at hc
  simp at hc

/-- Concrete non-vacuity witness on `AdicCompletion (Ideal.span {X}) ℚ[X]` inhabiting all
uniformizer hypotheses simultaneously and establishing strict failure of linear congruence
modulo `(X) ^ 3`. -/
theorem ratPolyAdicLogWitness :
    let I : Ideal ℚ[X] := Ideal.span {(Polynomial.X : ℚ[X])}
    let tX : AdicCompletion I ℚ[X] :=
      adicLogOneAdd I Polynomial.X (Ideal.mem_span_singleton_self _)
    tX ≠ 0 ∧
      ¬IsUnit tX ∧
      Ideal.span {tX} = Ideal.span {AdicCompletion.of I ℚ[X] Polynomial.X} ∧
      AdicCompletion.evalₐ I 2 (tX - AdicCompletion.of I ℚ[X] Polynomial.X) = 0 ∧
      AdicCompletion.evalₐ I 3 (tX - AdicCompletion.of I ℚ[X] Polynomial.X) ≠ 0 ∧
      tX ≠ AdicCompletion.of I ℚ[X] Polynomial.X := by
  intro I tX
  have hx : (Polynomial.X : ℚ[X]) ∈ I := Ideal.mem_span_singleton_self _
  have h3_ne : AdicCompletion.evalₐ I 3 (tX - AdicCompletion.of I ℚ[X] Polynomial.X) ≠ 0 := by
    dsimp only [tX]
    rw [map_sub, adicLogOneAdd, evalₐ_adicEvalPowerSeriesₐ, AdicCompletion.evalₐ_of,
      ← map_sub, Ne, Ideal.Quotient.eq_zero_iff_mem]
    have hp3 : adicSeriesPartialSum (PowerSeries.log ℚ[X]) Polynomial.X 3 - Polynomial.X =
        Polynomial.C (-(2⁻¹ : ℚ)) * Polynomial.X ^ 2 := by
      rw [adicSeriesPartialSum_succ, adicSeriesPartialSum_succ, adicSeriesPartialSum_succ,
        adicSeriesPartialSum_zero, PowerSeries.coeff_log, PowerSeries.coeff_log,
        PowerSeries.coeff_log]
      simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, zero_add, zero_mul, pow_one,
        Nat.cast_ofNat, Polynomial.algebraMap_eq]
      rw [show ((-1 : ℚ) ^ (1 + 1) / (1 : ℕ)) = 1 by norm_num, map_one,
        show (-1 : ℚ) ^ (2 + 1) / 2 = -(2⁻¹ : ℚ) by norm_num]
      ring
    rw [hp3, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 2) hq
    have hlhs : (Polynomial.C (-(2⁻¹ : ℚ)) * Polynomial.X ^ 2).coeff 2 = -(2⁻¹ : ℚ) := by simp
    have hrhs : (Polynomial.X ^ 3 * q : ℚ[X]).coeff 2 = 0 := by
      rw [show (Polynomial.X : ℚ[X]) ^ 3 * q = q * Polynomial.X ^ 3 by ring]
      simp [Polynomial.coeff_mul_X_pow']
    rw [hlhs, hrhs] at hc
    norm_num at hc
  refine ⟨adicLogOneAdd_ne_zero_of_notMem_sq I hx polyX_notMem_span_sq,
    not_isUnit_adicLogOneAdd_of_notMem_sq I hx polyX_notMem_span_sq,
    span_adicLogOneAdd_eq_span_of I Polynomial.X hx,
    evalₐ_two_adicLogOneAdd_sub_of I Polynomial.X hx,
    h3_ne,
    fun heq ↦ h3_ne (by rw [heq, sub_self, map_zero])⟩

/-- Sharpness of `ℚ`-coefficients (part 1): no integral power series in `ℤ⟦X⟧` maps to
`PowerSeries.log ℚ` in `ℚ⟦X⟧`. -/
theorem not_exists_int_powerSeries_map_eq_log :
    ¬∃ g : ℤ⟦X⟧, PowerSeries.map (Int.castRingHom ℚ) g = PowerSeries.log ℚ := by
  rintro ⟨g, hg⟩
  have hc := congrArg (PowerSeries.coeff (R := ℚ) 2) hg
  rw [PowerSeries.coeff_map, PowerSeries.coeff_log] at hc
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Int.coe_castRingHom, Algebra.algebraMap_self,
    RingHom.id_apply, Nat.cast_ofNat] at hc
  have hmul : (((PowerSeries.coeff (R := ℤ) 2 g) * 2 : ℤ) : ℚ) = (-1 : ℚ) := by
    push_cast
    calc
      ((PowerSeries.coeff (R := ℤ) 2 g : ℤ) : ℚ) * 2 =
          ((-1 : ℚ) ^ (2 + 1) / (2 : ℚ)) * 2 := by rw [hc]
      _ = -1 := by norm_num
  have hint : PowerSeries.coeff (R := ℤ) 2 g * 2 = -1 := by exact_mod_cast hmul
  omega

/-- Sharpness of `(p)`-adic Witt completeness (part 2): for every prime `p`, inverting `p` alone
over `ℤ` does not suffice to define `log(1 + X)` in `(Localization.Away (p : ℤ))⟦X⟧`. -/
theorem not_exists_localizationAwayInt_powerSeries_map_eq_log (p : ℕ) [hp : Fact p.Prime] :
    ¬∃ g : (Localization.Away (p : ℤ))⟦X⟧,
      PowerSeries.map
        (Localization.awayLift (Int.castRingHom ℚ) (p : ℤ)
          (isUnit_iff_ne_zero.mpr (by simp [hp.out.ne_zero]))) g =
        PowerSeries.log ℚ := by
  let φ : Localization.Away (p : ℤ) →+* ℚ :=
    Localization.awayLift (Int.castRingHom ℚ) (p : ℤ)
      (isUnit_iff_ne_zero.mpr (by simp [hp.out.ne_zero]))
  rintro ⟨g, hg⟩
  have hc := congrArg (PowerSeries.coeff (R := ℚ) (p + 1)) hg
  rw [PowerSeries.coeff_map, PowerSeries.coeff_log,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero p)] at hc
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hc
  obtain ⟨m, z, hmz⟩ := IsLocalization.Away.surj (p : ℤ)
    (PowerSeries.coeff (R := Localization.Away (p : ℤ)) (p + 1) g)
  have hφz : φ (algebraMap ℤ (Localization.Away (p : ℤ)) z) = (z : ℚ) :=
    IsLocalization.Away.lift_eq (p : ℤ) _ z
  have hφp : φ (algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ)) = (p : ℚ) :=
    IsLocalization.Away.lift_eq (p : ℤ) _ (p : ℤ)
  have hrat := congrArg φ hmz
  rw [map_mul, map_pow, hφp, hφz, hc] at hrat
  have _ : ((p + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  have hclear : ((-1 : ℚ) ^ (p + 1 + 1) * (p : ℚ) ^ m) = (z : ℚ) * ((p + 1 : ℕ) : ℚ) := by
    calc
      (-1 : ℚ) ^ (p + 1 + 1) * (p : ℚ) ^ m =
          ((-1 : ℚ) ^ (p + 1 + 1) / ((p + 1 : ℕ) : ℚ) * (p : ℚ) ^ m) * ((p + 1 : ℕ) : ℚ) := by
        field_simp
      _ = (z : ℚ) * ((p + 1 : ℕ) : ℚ) := by
        rw [Nat.cast_add, Nat.cast_one] at hrat ⊢
        rw [hrat]
  have hint : (-1 : ℤ) ^ (p + 2) * (p : ℤ) ^ m = z * (p + 1 : ℕ) := by exact_mod_cast hclear
  have habs := congrArg Int.natAbs hint
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at habs
  have hdvd : p + 1 ∣ p ^ m := ⟨z.natAbs, by linarith⟩
  have hcop : Nat.Coprime (p + 1) p := by simp
  have heq1 : p + 1 = 1 := (hcop.pow_right m).eq_one_of_dvd hdvd
  have hp2 : 2 ≤ p := hp.out.two_le
  omega

/-- Sharpness of `x ∉ I ^ 2`: in `ℚ[X]` with `I = (X)`, the element `X ^ 2 ∈ I ^ 2` gives a
nonzero adic logarithm whose principal ideal strictly fails to equal `(of X)`. -/
theorem span_adicLogOneAdd_X_sq_ne_span_X :
    let I : Ideal ℚ[X] := Ideal.span {(Polynomial.X : ℚ[X])}
    let hx2 : (Polynomial.X : ℚ[X]) ^ 2 ∈ I :=
      pow_two (Polynomial.X : ℚ[X]) ▸
        Ideal.mul_mem_left I Polynomial.X (Ideal.mem_span_singleton_self _)
    adicLogOneAdd I (Polynomial.X ^ 2) hx2 ≠ 0 ∧
      Ideal.span {adicLogOneAdd I (Polynomial.X ^ 2) hx2} ≠
        Ideal.span {AdicCompletion.of I ℚ[X] Polynomial.X} := by
  intro I hx2
  have hne0 : adicLogOneAdd I (Polynomial.X ^ 2) hx2 ≠ 0 := by
    intro h0
    have hev := congrArg (AdicCompletion.evalₐ I 3) h0
    rw [map_zero, adicLogOneAdd, evalₐ_adicEvalPowerSeriesₐ, Ideal.Quotient.eq_zero_iff_mem] at hev
    have hp3 : adicSeriesPartialSum (PowerSeries.log ℚ[X]) (Polynomial.X ^ 2) 3 =
        Polynomial.X ^ 2 - Polynomial.C (2⁻¹ : ℚ) * Polynomial.X ^ 4 := by
      rw [adicSeriesPartialSum_succ, adicSeriesPartialSum_succ, adicSeriesPartialSum_succ,
        adicSeriesPartialSum_zero, PowerSeries.coeff_log, PowerSeries.coeff_log,
        PowerSeries.coeff_log]
      simp only [↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, zero_add, zero_mul, pow_one,
        Nat.cast_ofNat, Polynomial.algebraMap_eq]
      rw [show ((-1 : ℚ) ^ (1 + 1) / (1 : ℕ)) = 1 by norm_num, map_one,
        show (-1 : ℚ) ^ (2 + 1) / 2 = -(2⁻¹ : ℚ) by norm_num, map_neg]
      ring
    rw [hp3, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hev
    rcases hev with ⟨q, hq⟩
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 2) hq
    have hlhs : (Polynomial.X ^ 2 - Polynomial.C (2⁻¹ : ℚ) * Polynomial.X ^ 4 : ℚ[X]).coeff 2 =
        1 := by simp
    have hrhs : (Polynomial.X ^ 3 * q : ℚ[X]).coeff 2 = 0 := by
      rw [show (Polynomial.X : ℚ[X]) ^ 3 * q = q * Polynomial.X ^ 3 by ring]
      simp [Polynomial.coeff_mul_X_pow']
    rw [hlhs, hrhs] at hc
    norm_num at hc
  refine ⟨hne0, fun hspan ↦ ?_⟩
  have hmem : AdicCompletion.of I ℚ[X] Polynomial.X ∈
      Ideal.span {adicLogOneAdd I (Polynomial.X ^ 2) hx2} := by
    rw [hspan]
    exact Ideal.mem_span_singleton_self _
  rcases Ideal.mem_span_singleton.mp hmem with ⟨u, hu⟩
  have hev2 := congrArg (AdicCompletion.evalₐ I 2) hu
  rw [map_mul, evalₐ_two_adicLogOneAdd, AdicCompletion.evalₐ_of] at hev2
  have hx2_zero : Ideal.Quotient.mk (I ^ 2) ((Polynomial.X : ℚ[X]) ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) 2)
  rw [hx2_zero, zero_mul, Ideal.Quotient.eq_zero_iff_mem] at hev2
  exact polyX_notMem_span_sq hev2

end WitnessAndSharpness

end PaperLib.FontaineTheory.FontaineLog
