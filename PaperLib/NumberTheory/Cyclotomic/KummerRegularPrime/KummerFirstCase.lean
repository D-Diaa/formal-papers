/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import PaperLib.NumberTheory.Cyclotomic.KummerRegularPrime.BernoulliRegularCriterion

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kummer's Theorem on the First Case of Fermat's Last Theorem

Cyclotomic arithmetic of `𝓞 K` for a prime-order cyclotomic field `K = ℚ(ζ_p)` and Kummer's
1847 theorem proving the First Case of Fermat's Last Theorem for every prime `p ≥ 5` not dividing
the class number `h_p = |Cl(𝓞 K)|`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Cyclotomic arithmetic of `𝓞 K` and `λ = (1 - ζ_p)`**: norms and traces of `ζ_p` and
   `1 - ζ_p` (`N(ζ_p) = 1`, `N(1 - ζ_p) = p`, `Tr(ζ_p) = -1`, `Tr(1 - ζ_p) = p`), prime/maximal
   ideal `λ = (1 - ζ_p)` (`span_one_sub_toInteger_eq_span_sub_one`), total ramification
   `(p) = λ^{p-1}`, and residue field isomorphism `𝓞 K ⧸ (1 - ζ_p) ≃+* ZMod p`.
2. **Kummer's real-unit lemma (Washington Lemma 1.6)**: every unit `u ∈ (𝓞 K)ˣ` satisfies
   `u / conj(u) = ζ_p^r` and factors as `u = ζ_p^a * v` with `conj(v) = v`.
3. **Kummer's `p`-th power congruence & linear independence mod `p`**: every `p`-th power in
   `𝓞 K` is congruent to a rational integer modulo `(p)`, and `(p) ∣ ∑ c_i ζ_p^i` iff all `c_i`
   are congruent modulo `p`; for `p ≥ 5` this forces `x ≡ y (mod p)` from Kummer's congruence.
4. **Cyclotomic factorization & pairwise coprimality**: `∏ (x + ζ_p^i y) = x^p + y^p`, pairwise
   coprimality of `(x + ζ_p^i y)` when `gcd(x, y) = 1` and `p ∤ x + y`, and Dedekind ideal
   `p`-th power extraction.
5. **Class-group regularity & Kummer's First Case of FLT (1847)**: equivalence between `p ∤ h_p`
   and `I^p` principal `→ I` principal, and full proof that `p ≥ 5` with `p ∤ h_p` implies
   `x^p + y^p + z^p = 0 → p ∣ x y z`.
6. **Concrete certifications (`h_3 = h_5 = h_7 = 1`), FLT-I for `p = 5, 7`, and sharp
   counterexamples**: Minkowski-bound proof of `h_7 = 1`, unconditional FLT-I for `p = 5, 7`,
   elementary mod-25 proof for `p = 5`, combined Bernoulli/class-group regularity witnesses, and
   sharpness of `p ≥ 5` (`p = 3` boundary) and `p ∤ x y z` (coprimality failure when `p ∣ x + y`).

## References

* E. E. Kummer, *Beweis des Fermat'schen Satzes der Unmöglichkeit von `x^λ + y^λ = z^λ` für eine
  unendliche Anzahl Primzahlen `λ`*, Monatsber. Akad. Wiss. Berlin (1847), 132–139, 305–319.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer (1997),
  Chapters 1 and 6.
* Z. I. Borevich and I. R. Shafarevich, *Number Theory*, Academic Press (1966), Chapter 5, §1–§8.
* P. Ribenboim, *13 Lectures on Fermat's Last Theorem*, Springer (1979), Lectures IV and V.
-/

public section

open scoped BigOperators Nat NumberField
open Finset Ideal NumberField Polynomial

namespace PaperLib.NumberTheory.Cyclotomic.KummerRegularPrime

/-! ### 1. Cyclotomic Ring of Integers `𝓞 K` and Prime Ideal `λ = (1 - ζ_p)` -/

section CyclotomicArithmetic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [hK : IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

omit [NumberField K] hK in
/-- The geometric sum `∑_{i=0}^{p-1} ζ^i` vanishes in `𝓞 K`. -/
theorem sum_pow_toInteger_eq_zero : ∑ i ∈ range p, hζ.toInteger ^ i = 0 :=
  hζ.toInteger_isPrimitiveRoot.geom_sum_eq_zero hp.out.one_lt

omit [NumberField K] hK in
/-- Expression of `ζ^{p-1}` as `-(1 + ζ + ... + ζ^{p-2})` in `𝓞 K`. -/
theorem toInteger_pow_pred_eq_neg_sum :
    hζ.toInteger ^ (p - 1) = -∑ i ∈ range (p - 1), hζ.toInteger ^ i := by
  have h : ∑ i ∈ range (p - 1 + 1), hζ.toInteger ^ i = 0 := by
    rw [Nat.sub_add_cancel hp.out.pos]
    exact sum_pow_toInteger_eq_zero hζ
  rw [sum_range_succ] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The algebraic norm of `ζ_p` over `ℤ` is `1` for any odd prime `p`. -/
theorem norm_toInteger_eq_one (hp2 : p ≠ 2) : Algebra.norm ℤ hζ.toInteger = 1 := by
  have hq : Algebra.norm ℚ (algebraMap (𝓞 K) K hζ.toInteger) = 1 := by
    change Algebra.norm ℚ ζ = 1
    exact hζ.norm_eq_one hp2 (Polynomial.cyclotomic.irreducible_rat hp.out.pos)
  exact (Algebra.norm_eq_iff (R := ℤ) (Rₘ := ℚ) (S := 𝓞 K) (Sₘ := K)
    (M := nonZeroDivisors ℤ) le_rfl).mpr (by simpa using hq)

/-- The algebraic norm of `1 - ζ_p` over `ℤ` equals `p` for any odd prime `p`. -/
theorem norm_one_sub_toInteger_eq_prime (hp2 : p ≠ 2) :
    Algebra.norm ℤ (1 - hζ.toInteger) = (p : ℤ) := by
  have heven : Even (p - 1) := by
    obtain ⟨t, ht⟩ := hp.out.odd_of_ne_two hp2
    exact ⟨t, by omega⟩
  have hneg : 1 - hζ.toInteger = -(hζ.toInteger - 1) := by ring
  rw [hneg, show -(hζ.toInteger - 1) = algebraMap ℤ (𝓞 K) (-1) * (hζ.toInteger - 1) by simp,
    map_mul, Algebra.norm_algebraMap]
  have hrank : Module.finrank ℤ (𝓞 K) = p - 1 := by
    rw [Module.finrank_eq_card_basis hζ.integralPowerBasis.basis, Fintype.card_fin,
      hζ.integralPowerBasis_dim, Nat.totient_prime hp.out]
  rw [hrank, heven.neg_one_pow, one_mul, hζ.norm_toInteger_sub_one_of_prime_ne_two' hp2]

/-- The algebraic trace of `ζ_p` over `ℤ` equals `-1`. -/
theorem trace_toInteger_eq_neg_one : Algebra.trace ℤ (𝓞 K) hζ.toInteger = -1 := by
  have hloc := Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (S := 𝓞 K) (Sₘ := K)
    hζ.toInteger
  have htr : Algebra.trace ℚ K ζ = -1 := by
    let hpb := hζ.powerBasis ℚ
    have hgen : hpb.gen = ζ := hζ.powerBasis_gen ℚ
    have h1 := PowerBasis.trace_gen_eq_nextCoeff_minpoly hpb
    rw [hgen,
      ← hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
      Polynomial.cyclotomic_prime ℚ p] at h1
    have hdeg : (∑ i ∈ range p, (X : ℚ[X]) ^ i).natDegree = p - 1 := by
      rw [← Polynomial.cyclotomic_prime ℚ p, Polynomial.natDegree_cyclotomic,
        Nat.totient_prime hp.out]
    have hnext : (∑ i ∈ range p, (X : ℚ[X]) ^ i).nextCoeff = 1 := by
      rw [Polynomial.nextCoeff, hdeg, ite_eq_right_iff.mpr (by have := hp.out.two_le; omega)]
      change (Polynomial.lcoeff ℚ (p - 2)) (∑ i ∈ range p, (X : ℚ[X]) ^ i) = 1
      rw [map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      rw [Finset.sum_ite_eq (range p) (p - 2),
        ite_eq_left_iff.mpr fun h => (h (mem_range.mpr (by have := hp.out.two_le; omega))).elim]
    rw [hnext] at h1
    exact h1
  have hcast : ((Algebra.trace ℤ (𝓞 K) hζ.toInteger : ℤ) : ℚ) = (-1 : ℚ) := by
    change Algebra.trace ℚ K ζ = algebraMap ℤ ℚ (Algebra.trace ℤ (𝓞 K) hζ.toInteger) at hloc
    simpa [htr] using hloc.symm
  exact_mod_cast hcast

/-- The algebraic trace of `1 - ζ_p` over `ℤ` equals `p`. -/
theorem trace_one_sub_toInteger_eq_prime : Algebra.trace ℤ (𝓞 K) (1 - hζ.toInteger) = (p : ℤ) := by
  rw [map_sub, trace_toInteger_eq_neg_one hζ]
  have h1 : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = (p - 1 : ℤ) := by
    rw [show (1 : 𝓞 K) = algebraMap ℤ (𝓞 K) 1 by simp, Algebra.trace_algebraMap]
    have hrank : Module.finrank ℤ (𝓞 K) = p - 1 := by
      rw [Module.finrank_eq_card_basis hζ.integralPowerBasis.basis, Fintype.card_fin,
        hζ.integralPowerBasis_dim, Nat.totient_prime hp.out]
    rw [hrank, nsmul_eq_mul, mul_one, Nat.cast_sub hp.out.pos, Nat.cast_one]
  rw [h1]; ring

omit [NumberField K] hK in
/-- The ideals `(1 - ζ_p)` and `(ζ_p - 1)` coincide in `𝓞 K`. -/
theorem span_one_sub_toInteger_eq_span_sub_one :
    Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K)) = Ideal.span ({hζ.toInteger - 1} : Set (𝓞 K)) := by
  rw [show (1 - hζ.toInteger : 𝓞 K) = -(hζ.toInteger - 1) by ring, Ideal.span_singleton_neg]

/-- The ideal `(1 - ζ_p)` is prime in `𝓞 K`. -/
theorem isPrime_span_one_sub_toInteger :
    (Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))).IsPrime := by
  rw [span_one_sub_toInteger_eq_span_sub_one]
  exact IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' p hζ

/-- The ideal `(1 - ζ_p)` is maximal in `𝓞 K`. -/
theorem isMaximal_span_one_sub_toInteger :
    (Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))).IsMaximal := by
  have hprime := isPrime_span_one_sub_toInteger hζ
  have hne : Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K)) ≠ ⊥ := by
    rw [span_one_sub_toInteger_eq_span_sub_one, Ne, Ideal.span_singleton_eq_bot]
    exact hζ.zeta_sub_one_prime'.ne_zero
  exact hprime.isMaximal hne

omit [NumberField K] hK in
/-- Total ramification of `p` in `𝓞 K`: `(p) = (1 - ζ_p)^{p - 1}`. -/
theorem span_prime_eq_span_one_sub_pow :
    Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) =
      Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K)) ^ (p - 1) := by
  rw [span_one_sub_toInteger_eq_span_sub_one, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton]
  exact (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ).symm

/-- A rational integer `n` is divisible by `1 - ζ_p` in `𝓞 K` iff `p ∣ n` in `ℤ`. -/
theorem one_sub_toInteger_dvd_intCast_iff {n : ℤ} :
    1 - hζ.toInteger ∣ (n : 𝓞 K) ↔ (p : ℤ) ∣ n := by
  rw [show (1 - hζ.toInteger : 𝓞 K) = -(hζ.toInteger - 1) by ring, neg_dvd]
  exact IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p hζ

omit [NumberField K] hK in
/-- For `1 ≤ k < p`, `1 - ζ_p^k` is associated to `1 - ζ_p` in `𝓞 K`. -/
theorem one_sub_toInteger_pow_associated {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    Associated (1 - hζ.toInteger ^ k) (1 - hζ.toInteger) := by
  have hcop : k.Coprime p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hkp)).symm
  have hass := hζ.toInteger_isPrimitiveRoot.associated_sub_one_pow_sub_one_of_coprime hcop
  simpa [neg_sub] using hass.symm.neg_left.neg_right

/-- Characteristic `p` of the residue ring `𝓞 K ⧸ (1 - ζ_p)`. -/
theorem charP_quotient_one_sub :
    CharP (𝓞 K ⧸ Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))) p := by
  refine (charP_iff _ p).mpr fun n => ?_
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, show ((n : 𝓞 K)) = ((n : ℤ) : 𝓞 K) by simp,
    one_sub_toInteger_dvd_intCast_iff hζ, Int.ofNat_dvd]

/-- The residue field `𝓞 K ⧸ (1 - ζ_p)` is canonically isomorphic to `ZMod p`. -/
@[expose] noncomputable def quotientLambdaEquivZMod :
    (𝓞 K ⧸ Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))) ≃+* ZMod p := by
  let Q := 𝓞 K ⧸ Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))
  have : CharP Q p := charP_quotient_one_sub hζ
  let f : ZMod p →+* Q := ZMod.castHom dvd_rfl Q
  have hcard : Nat.card Q = p := by
    have hsp := span_one_sub_toInteger_eq_span_sub_one hζ
    have habs : Ideal.absNorm (Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))) = p := by
      rw [hsp]
      have hK' : IsCyclotomicExtension {p ^ (0 + 1)} ℚ K := by simpa using hK
      have hζ' : IsPrimitiveRoot ζ (p ^ (0 + 1)) := by simpa using hζ
      exact IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one p 0 hζ'
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact habs
  have hfin : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.out.ne_zero)
  have : Nontrivial Q :=
    Ideal.Quotient.nontrivial_iff.mpr (isPrime_span_one_sub_toInteger hζ).ne_top
  let _ : Fintype Q := Fintype.ofFinite Q
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        hcard, Nat.card_zmod]⟩
  exact (RingEquiv.ofBijective f hbij).symm

/-- `quotientLambdaEquivZMod` sends rational integers to their residue modulo `p`. -/
theorem quotientLambdaEquivZMod_intCast (n : ℤ) :
    quotientLambdaEquivZMod hζ (Ideal.Quotient.mk _ (n : 𝓞 K)) = (n : ZMod p) := by
  have := hK
  rw [← map_intCast (quotientLambdaEquivZMod hζ), map_intCast]

/-- `quotientLambdaEquivZMod` sends `ζ_p` to `1 : ZMod p`. -/
@[simp]
theorem quotientLambdaEquivZMod_toInteger :
    quotientLambdaEquivZMod hζ (Ideal.Quotient.mk _ hζ.toInteger) = 1 := by
  have hmem : hζ.toInteger - 1 ∈ Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K)) := by
    rw [span_one_sub_toInteger_eq_span_sub_one]; exact Ideal.subset_span rfl
  have hmk : Ideal.Quotient.mk (Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))) hζ.toInteger = 1 :=
    sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hmem)
  rw [hmk, map_one]

end CyclotomicArithmetic

/-! ### 2. Kummer's Real-Unit Lemma (Washington Lemma 1.6) -/

section RealUnitLemma

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [hK : IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

/-- The canonical unit in `(𝓞 K)ˣ` given by the primitive `p`-th root of unity `ζ_p`. -/
@[expose] noncomputable def toIntegerUnit : (𝓞 K)ˣ where
  val := hζ.toInteger
  inv := hζ.toInteger ^ (p - 1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
    exact hζ.toInteger_isPrimitiveRoot.pow_eq_one
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    exact hζ.toInteger_isPrimitiveRoot.pow_eq_one

omit [NumberField K] hK in
/-- The coercion of `toIntegerUnit hζ` to `𝓞 K` is `hζ.toInteger`. -/
@[simp]
theorem coe_toIntegerUnit : ((toIntegerUnit hζ : (𝓞 K)ˣ) : 𝓞 K) = hζ.toInteger := rfl

omit [NumberField K] hK in
/-- `toIntegerUnit hζ` has order dividing `p` (`ηu ^ p = 1`). -/
@[simp]
theorem toIntegerUnit_pow_prime : toIntegerUnit hζ ^ p = 1 := by
  apply Units.ext
  simpa [coe_toIntegerUnit] using hζ.toInteger_isPrimitiveRoot.pow_eq_one

omit [NumberField K] hK in
/-- `toIntegerUnit hζ` belongs to the torsion subgroup of `(𝓞 K)ˣ`. -/
theorem toIntegerUnit_mem_torsion : toIntegerUnit hζ ∈ NumberField.Units.torsion K := by
  rw [NumberField.Units.torsion, CommGroup.mem_torsion]
  exact ⟨p, hp.out.pos, by rw [isPeriodicPt_mul_iff_pow_eq_one]; exact toIntegerUnit_pow_prime hζ⟩

/-- For an odd prime `p`, `K = ℚ(ζ_p)` is a CM-field. -/
private lemma isCMField_of_odd_prime (hp2 : p ≠ 2) : NumberField.IsCMField K :=
  IsCyclotomicExtension.Rat.isCMField K (S := {p})
    ⟨p, Set.mem_singleton p, hp.out.two_le.lt_of_ne hp2.symm⟩

private lemma unitsComplexConj_coe [NumberField.IsCMField K] (u : (𝓞 K)ˣ) :
    ((IsCMField.unitsComplexConj K u : (𝓞 K)ˣ) : 𝓞 K) =
      IsCMField.ringOfIntegersComplexConj K (u : 𝓞 K) :=
  RingOfIntegers.ext rfl

omit hK in
/-- Complex conjugation maps `toIntegerUnit hζ` to its inverse `(toIntegerUnit hζ)⁻¹`. -/
theorem unitsComplexConj_toIntegerUnit [NumberField.IsCMField K] :
    IsCMField.unitsComplexConj K (toIntegerUnit hζ) = (toIntegerUnit hζ)⁻¹ := by
  simpa using IsCMField.unitsComplexConj_torsion K ⟨toIntegerUnit hζ, toIntegerUnit_mem_torsion hζ⟩

omit hK in
/-- Complex conjugation maps `hζ.toInteger` to `hζ.toInteger ^ (p - 1)` in `𝓞 K`. -/
theorem ringOfIntegersComplexConj_toInteger [NumberField.IsCMField K] :
    IsCMField.ringOfIntegersComplexConj K hζ.toInteger = hζ.toInteger ^ (p - 1) := by
  have h := congrArg (fun u : (𝓞 K)ˣ => (u : 𝓞 K)) (unitsComplexConj_toIntegerUnit hζ)
  rw [unitsComplexConj_coe] at h
  simpa [toIntegerUnit] using h

/-- Every algebraic integer `α ∈ 𝓞 K` satisfies `conj(α) ≡ α (mod 1 - ζ_p)`. -/
theorem ringOfIntegersComplexConj_sub_self_mem_lambda [NumberField.IsCMField K] (α : 𝓞 K) :
    IsCMField.ringOfIntegersComplexConj K α - α ∈ Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K)) := by
  let I : Ideal (𝓞 K) := Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))
  suffices h : Ideal.Quotient.mk I (IsCMField.ringOfIntegersComplexConj K α) =
      Ideal.Quotient.mk I α from (Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_sub, h, sub_self])
  have hmem : α ∈ Algebra.adjoin ℤ ({hζ.toInteger} : Set (𝓞 K)) := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, ringOfIntegersComplexConj_toInteger hζ]
    have hη : Ideal.Quotient.mk I hζ.toInteger = 1 :=
      sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr
        (by rw [show I = Ideal.span ({hζ.toInteger - 1} : Set (𝓞 K)) from
          span_one_sub_toInteger_eq_span_sub_one hζ]; exact Ideal.subset_span rfl))
    rw [map_pow, hη, one_pow]
  · intro r
    have hfix : IsCMField.ringOfIntegersComplexConj K (algebraMap ℤ (𝓞 K) r) =
        algebraMap ℤ (𝓞 K) r := by simp
    rw [hfix]
  · intro x y _ _ hx hy; rw [map_add, map_add, map_add, hx, hy]
  · intro x y _ _ hx hy; rw [map_mul, map_mul, map_mul, hx, hy]

/-- Every torsion unit in `𝓞 K` (for odd prime `p`) is of the form `± ζ_p^r` with `r < p`. -/
theorem torsion_eq_pow_or_neg_pow (hp2 : p ≠ 2) (t : NumberField.Units.torsion K) :
    ∃ r < p, ((t : (𝓞 K)ˣ) : 𝓞 K) = hζ.toInteger ^ r ∨
      ((t : (𝓞 K)ˣ) : 𝓞 K) = -(hζ.toInteger ^ r) := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hfin : IsOfFinOrder (((t : (𝓞 K)ˣ) : 𝓞 K) : K) := by
    obtain ⟨n, hn, hpow⟩ := (CommGroup.mem_torsion _).mp t.2
    rw [isPeriodicPt_mul_iff_pow_eq_one] at hpow
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    have hcast := congrArg (fun u : (𝓞 K)ˣ => ((u : 𝓞 K) : K)) hpow
    simpa using hcast
  obtain ⟨r, hr, hcase⟩ := hζ.exists_pow_or_neg_mul_pow_of_isOfFinOrder hodd hfin
  refine ⟨r, hr, hcase.imp (fun h => RingOfIntegers.ext ?_) (fun h => RingOfIntegers.ext ?_)⟩
  · exact h
  · exact h

/-- **Kummer's unit-ratio lemma (Washington Lemma 1.6, ratio form)**: for an odd prime `p`, every
unit `u ∈ (𝓞 K)ˣ` satisfies `u * (conj u)⁻¹ = ζ_p^r` for some `r < p` (never `-ζ_p^r`). -/
theorem kummer_unit_ratio_eq_pow (hp2 : p ≠ 2) [NumberField.IsCMField K] (u : (𝓞 K)ˣ) :
    ∃ r < p, u * (IsCMField.unitsComplexConj K u)⁻¹ = toIntegerUnit hζ ^ r := by
  let t : NumberField.Units.torsion K := IsCMField.unitsMulComplexConjInv K u
  obtain ⟨r, hr, hpos | hneg⟩ := torsion_eq_pow_or_neg_pow hζ hp2 t
  · refine ⟨r, hr, Units.ext ?_⟩
    simpa [t, IsCMField.unitsMulComplexConjInv_apply, coe_toIntegerUnit] using hpos
  · exfalso
    have hmul : (u : 𝓞 K) =
        -(hζ.toInteger ^ r) * (IsCMField.ringOfIntegersComplexConj K (u : 𝓞 K)) := by
      have h1 : (t : (𝓞 K)ˣ) * IsCMField.unitsComplexConj K u = u := by
        simp [t, IsCMField.unitsMulComplexConjInv_apply]
      have h2 := congrArg (fun x : (𝓞 K)ˣ => (x : 𝓞 K)) h1
      rw [Units.val_mul, unitsComplexConj_coe] at h2
      simpa [hneg] using h2.symm
    let I : Ideal (𝓞 K) := Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))
    have hη : Ideal.Quotient.mk I hζ.toInteger = 1 :=
      sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr
        (by rw [show I = Ideal.span ({hζ.toInteger - 1} : Set (𝓞 K)) from
          span_one_sub_toInteger_eq_span_sub_one hζ]; exact Ideal.subset_span rfl))
    have hconj : Ideal.Quotient.mk I (IsCMField.ringOfIntegersComplexConj K (u : 𝓞 K)) =
        Ideal.Quotient.mk I (u : 𝓞 K) :=
      sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr
        (ringOfIntegersComplexConj_sub_self_mem_lambda hζ (u : 𝓞 K)))
    have hq := congrArg (Ideal.Quotient.mk I) hmul
    rw [map_mul, map_neg, map_pow, hη, one_pow, hconj] at hq
    have h2u : (2 : 𝓞 K) * (u : 𝓞 K) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_ofNat]
      linear_combination hq
    have h2mem : (2 : 𝓞 K) ∈ I := by
      have h := I.mul_mem_right ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) h2u
      simpa [mul_assoc] using h
    rw [show I = Ideal.span ({hζ.toInteger - 1} : Set (𝓞 K)) from
      span_one_sub_toInteger_eq_span_sub_one hζ] at h2mem
    exact IsCyclotomicExtension.Rat.two_notMem_span_zeta_sub_one' p hζ
      (hp.out.two_le.lt_of_ne hp2.symm) h2mem

/-- **Kummer's real-unit lemma (Washington Lemma 1.6)**: for an odd prime `p`, every unit
`u ∈ (𝓞 K)ˣ` factors as `u = ζ_p^a * v` with `0 ≤ a < p` and `v` real (`conj(v) = v`). -/
theorem kummer_real_unit_lemma (hp2 : p ≠ 2) [NumberField.IsCMField K] (u : (𝓞 K)ˣ) :
    ∃ (a : ℕ) (v : (𝓞 K)ˣ), a < p ∧ IsCMField.unitsComplexConj K v = v ∧
      u = toIntegerUnit hζ ^ a * v := by
  obtain ⟨r, _, hrat⟩ := kummer_unit_ratio_eq_pow hζ hp2 u
  obtain ⟨t, ht⟩ := hp.out.odd_of_ne_two hp2
  let a : ℕ := ((t + 1) * r) % p
  have ha_lt : a < p := Nat.mod_lt _ hp.out.pos
  have h2a_mod : 2 * a ≡ r [MOD p] := by
    have h1 : 2 * ((t + 1) * r) = r + p * r := by rw [ht]; ring
    calc 2 * a = 2 * (((t + 1) * r) % p) := rfl
      _ ≡ 2 * ((t + 1) * r) [MOD p] := (Nat.mod_modEq _ p).mul_left 2
      _ = r + p * r := h1
      _ ≡ r [MOD p] := by rw [Nat.ModEq, Nat.add_mul_mod_self_left]
  have hpow : toIntegerUnit hζ ^ (2 * a) = toIntegerUnit hζ ^ r := by
    have hmod_pow : ∀ n : ℕ, toIntegerUnit hζ ^ n = toIntegerUnit hζ ^ (n % p) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n p]
      rw [pow_add, pow_mul, toIntegerUnit_pow_prime hζ, one_pow, one_mul]
    rw [hmod_pow (2 * a), hmod_pow r, h2a_mod]
  let v : (𝓞 K)ˣ := (toIntegerUnit hζ ^ a)⁻¹ * u
  refine ⟨a, v, ha_lt, ?_, by simp [v]⟩
  have hconj_v : IsCMField.unitsComplexConj K v = toIntegerUnit hζ ^ a *
      IsCMField.unitsComplexConj K u := by
    simp [v, map_mul, map_inv, map_pow, unitsComplexConj_toIntegerUnit hζ]
  have hstep : v * (IsCMField.unitsComplexConj K v)⁻¹ = 1 := by
    rw [hconj_v, mul_inv_rev, show v = (toIntegerUnit hζ ^ a)⁻¹ * u from rfl]
    calc (toIntegerUnit hζ ^ a)⁻¹ * u *
          ((IsCMField.unitsComplexConj K u)⁻¹ * (toIntegerUnit hζ ^ a)⁻¹)
        = (toIntegerUnit hζ ^ a)⁻¹ * (toIntegerUnit hζ ^ a)⁻¹ *
          (u * (IsCMField.unitsComplexConj K u)⁻¹) := by
            rw [mul_comm (IsCMField.unitsComplexConj K u)⁻¹, mul_mul_mul_comm]
      _ = (toIntegerUnit hζ ^ (2 * a))⁻¹ * toIntegerUnit hζ ^ r := by
          rw [hrat, ← mul_inv_rev, ← pow_add, two_mul]
      _ = 1 := by rw [hpow, inv_mul_cancel]
  exact (mul_inv_eq_one.mp hstep).symm

include hζ in
/-- **Hasse unit index theorem for prime-order cyclotomic fields (Washington Theorem 4.12)**:
for an odd prime `p`, every unit of `𝓞 K` is a product of a root of unity and a real unit, so
`IsCMField.indexRealUnits K = 1`. -/
theorem hasse_unit_index_eq_one (hp2 : p ≠ 2) [NumberField.IsCMField K] :
    IsCMField.indexRealUnits K = 1 := by
  rw [IsCMField.indexRealUnits, Subgroup.index_eq_one, eq_top_iff]
  intro u _
  obtain ⟨a, v, _, hv_real, hu⟩ := kummer_real_unit_lemma hζ hp2 u
  rw [hu, mul_comm]
  exact Subgroup.mul_mem _
    (Subgroup.mem_sup_left ((IsCMField.unitsComplexConj_eq_self_iff K v).mp hv_real))
    (Subgroup.mem_sup_right (Subgroup.pow_mem _ (toIntegerUnit_mem_torsion hζ) a))

end RealUnitLemma

/-! ### 3. Kummer's `p`-th Power Congruence & Linear Independence Modulo `p` -/

section PowerCongruenceAndLinIndep

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [hK : IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

include hζ in
/-- The quotient ring `𝓞 K ⧸ (p)` has characteristic `p`. -/
private lemma charP_quotient_prime :
    CharP (𝓞 K ⧸ Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))) p := by
  refine (charP_iff _ p).mpr fun n => ?_
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro hdvd
    have hlam : 1 - hζ.toInteger ∣ (p : 𝓞 K) := by
      have hsp := span_prime_eq_span_one_sub_pow hζ
      have hle : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) ≤
          Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K)) := by
        rw [hsp]
        exact Ideal.pow_le_self (by have := hp.out.two_le; omega)
      exact Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl))
    have hdiv_int : (p : ℤ) ∣ (n : ℤ) :=
      (one_sub_toInteger_dvd_intCast_iff hζ).mp (dvd_trans hlam (by simpa using hdvd))
    exact Int.ofNat_dvd.mp hdiv_int
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 K), by push_cast; rfl⟩

include hζ in
/-- **Kummer's `p`-th power congruence**: for every `β ∈ 𝓞 K`, there exists a rational integer
`c ∈ ℤ` such that `p ∣ β^p - c` in `𝓞 K`. -/
theorem exists_int_pow_prime_sub_dvd (β : 𝓞 K) :
    ∃ c : ℤ, (p : 𝓞 K) ∣ β ^ p - (c : 𝓞 K) := by
  let I : Ideal (𝓞 K) := Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))
  have : CharP (𝓞 K ⧸ I) p := charP_quotient_prime hζ
  suffices h : ∃ c : ℤ, Ideal.Quotient.mk I (β ^ p) = Ideal.Quotient.mk I (c : 𝓞 K) by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp
      (by rw [map_sub, hc, sub_self]))⟩
  have hmem : β ∈ Algebra.adjoin ℤ ({hζ.toInteger} : Set (𝓞 K)) := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, hζ.toInteger_isPrimitiveRoot.pow_eq_one]
    exact ⟨1, by simp⟩
  · intro r
    exact ⟨r ^ p, by simp⟩
  · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
    refine ⟨cx + cy, ?_⟩
    rw [map_pow, map_add, add_pow_char, ← map_pow, ← map_pow, hcx, hcy, ← map_add]
    simp
  · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
    refine ⟨cx * cy, ?_⟩
    rw [mul_pow, map_mul, hcx, hcy, ← map_mul]
    simp

include hζ in
/-- If `α ≡ β^p (mod p)` in `𝓞 K`, then `α ≡ c (mod p)` for some rational integer `c ∈ ℤ`. -/
theorem exists_int_sub_dvd_of_pow_prime_mod {α β : 𝓞 K} (h : (p : 𝓞 K) ∣ α - β ^ p) :
    ∃ c : ℤ, (p : 𝓞 K) ∣ α - (c : 𝓞 K) := by
  obtain ⟨c, hc⟩ := exists_int_pow_prime_sub_dvd hζ β
  refine ⟨c, ?_⟩
  have hadd := dvd_add h hc
  simpa [sub_add_sub_cancel] using hadd

/-- Linear independence of `1, ζ_p, ..., ζ_p^{p-2}` modulo `p` in `𝓞 K`. -/
theorem prime_dvd_basis_sum_iff (c : Fin (p - 1) → ℤ) :
    (p : 𝓞 K) ∣ (∑ i : Fin (p - 1), (c i : 𝓞 K) * hζ.toInteger ^ (i : ℕ)) ↔
      ∀ i : Fin (p - 1), (p : ℤ) ∣ c i := by
  let b := hζ.integralPowerBasis.basis
  have hdim : hζ.integralPowerBasis.dim = p - 1 := by
    rw [hζ.integralPowerBasis_dim, Nat.totient_prime hp.out]
  let e : Fin (p - 1) ≃ Fin hζ.integralPowerBasis.dim := finCongr hdim.symm
  have hsum_eq : ∀ f : Fin (p - 1) → ℤ,
      (∑ i : Fin (p - 1), (f i : 𝓞 K) * hζ.toInteger ^ (i : ℕ)) =
        ∑ j : Fin hζ.integralPowerBasis.dim, (f (e.symm j)) • b j := fun f => by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [Equiv.symm_apply_apply]
    simp only [e, b, PowerBasis.basis_eq_pow, hζ.integralPowerBasis_gen, zsmul_eq_mul,
      finCongr_apply, Fin.val_cast]
  constructor
  · rintro ⟨γ, hγ⟩ i
    have hγ_exp : γ = ∑ j : Fin hζ.integralPowerBasis.dim, (b.repr γ j) • b j :=
      (b.sum_repr γ).symm
    have hmul : (p : 𝓞 K) * γ =
        ∑ j : Fin hζ.integralPowerBasis.dim, ((p : ℤ) * b.repr γ j) • b j := by
      conv_lhs => rw [hγ_exp]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_zsmul, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
    have heq : ∑ j : Fin hζ.integralPowerBasis.dim, (c (e.symm j)) • b j =
        ∑ j : Fin hζ.integralPowerBasis.dim, ((p : ℤ) * b.repr γ j) • b j := by
      rw [← hsum_eq, hγ, hmul]
    have hzero : ∑ j : Fin hζ.integralPowerBasis.dim,
        (c (e.symm j) - (p : ℤ) * b.repr γ j) • b j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent _ hzero (e i)
    rw [Equiv.symm_apply_apply, sub_eq_zero] at hcoeff
    exact ⟨b.repr γ (e i), hcoeff⟩
  · intro hc
    refine Finset.dvd_sum fun i _ => ?_
    obtain ⟨k, hk⟩ := hc i
    exact ⟨(k : 𝓞 K) * hζ.toInteger ^ (i : ℕ), by rw [hk]; push_cast; ring⟩

/-- A `ℤ`-linear combination `∑_{i=0}^{p-1} c_i ζ_p^i` is divisible by `p` in `𝓞 K` iff all
coefficients `c_i` are congruent to a common residue `d` modulo `p`. -/
theorem prime_dvd_sum_pow_zeta_iff_const_mod_p (c : Fin p → ℤ) :
    (p : 𝓞 K) ∣ (∑ i : Fin p, (c i : 𝓞 K) * hζ.toInteger ^ (i : ℕ)) ↔
      ∃ d : ZMod p, ∀ i : Fin p, (c i : ZMod p) = d := by
  let last : Fin p := ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩
  have hsplit : (∑ i : Fin p, (c i : 𝓞 K) * hζ.toInteger ^ (i : ℕ)) =
      ∑ i : Fin (p - 1),
        (((c ⟨i.1, by omega⟩ - c last : ℤ) : 𝓞 K) * hζ.toInteger ^ (i : ℕ)) := by
    have hsum1 : (∑ i : Fin p, (c i : 𝓞 K) * hζ.toInteger ^ (i : ℕ)) =
        (∑ i : Fin (p - 1), (c ⟨i.1, by omega⟩ : 𝓞 K) * hζ.toInteger ^ (i : ℕ)) +
          (c last : 𝓞 K) * hζ.toInteger ^ (p - 1) := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.pos
      let f : Fin (p - 1 + 1) → 𝓞 K := fun i =>
        (c (i.cast hp1) : 𝓞 K) * hζ.toInteger ^ (i : ℕ)
      have heq : (∑ i : Fin p, (c i : 𝓞 K) * hζ.toInteger ^ (i : ℕ)) = ∑ i, f i := by
        refine (Fintype.sum_equiv (finCongr hp1) _ _ fun i => ?_).symm
        simp [f]
      rw [heq, Fin.sum_univ_castSucc]
      rfl
    rw [hsum1, toInteger_pow_pred_eq_neg_sum hζ, mul_neg, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (c last : 𝓞 K) * hζ.toInteger ^ i) (p - 1),
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [hsplit, prime_dvd_basis_sum_iff hζ]
  constructor
  · intro h
    refine ⟨(c last : ZMod p), fun i => ?_⟩
    by_cases hi : i.1 < p - 1
    · have hdvd := h ⟨i.1, hi⟩
      have hz : ((c ⟨i.1, by omega⟩ - c last : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      rw [Int.cast_sub, sub_eq_zero] at hz
      simpa using hz
    · have hlast : i = last := Fin.ext (by have := i.2; change i.1 = p - 1; omega)
      rw [hlast]
  · rintro ⟨d, hd⟩ i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub, hd ⟨i.1, by omega⟩, hd last, sub_self]

/-- **Kummer's key congruence step**: for a prime `p ≥ 5` and integers `x, y` not divisible by `p`,
if `x + ζ_p y ≡ ζ_p^{2a} x + ζ_p^{2a + p - 1} y (mod p)` in `𝓞 K`, then `x ≡ y (mod p)`. -/
theorem kummer_congruence_forces_eq_mod_p (hp5 : 5 ≤ p) {x y : ℤ} {a : ℕ}
    (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y)
    (hcong : (p : 𝓞 K) ∣ ((x : 𝓞 K) + hζ.toInteger * (y : 𝓞 K)) -
      (hζ.toInteger ^ (2 * a) * (x : 𝓞 K) + hζ.toInteger ^ (2 * a + p - 1) * (y : 𝓞 K))) :
    (p : ℤ) ∣ (x - y) := by
  let k₀ : Fin p := ⟨0, hp.out.pos⟩
  let k₁ : Fin p := ⟨1, hp.out.one_lt⟩
  let k₂ : Fin p := ⟨(2 * a) % p, Nat.mod_lt _ hp.out.pos⟩
  let k₃ : Fin p := ⟨(2 * a + p - 1) % p, Nat.mod_lt _ hp.out.pos⟩
  let c : Fin p → ℤ := fun i =>
    (if i = k₀ then x else 0) + (if i = k₁ then y else 0) -
      (if i = k₂ then x else 0) - (if i = k₃ then y else 0)
  have hmod_pow : ∀ n : ℕ, hζ.toInteger ^ n = hζ.toInteger ^ (n % p) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, hζ.toInteger_isPrimitiveRoot.pow_eq_one, one_pow, one_mul]
  have hsum : (∑ i : Fin p, (c i : 𝓞 K) * hζ.toInteger ^ (i : ℕ)) =
      ((x : 𝓞 K) + hζ.toInteger * (y : 𝓞 K)) -
        (hζ.toInteger ^ (2 * a) * (x : 𝓞 K) + hζ.toInteger ^ (2 * a + p - 1) * (y : 𝓞 K)) := by
    have hexp : ∀ i : Fin p, (c i : 𝓞 K) * hζ.toInteger ^ (i : ℕ) =
        (if i = k₀ then (x : 𝓞 K) * hζ.toInteger ^ (i : ℕ) else 0) +
        (if i = k₁ then (y : 𝓞 K) * hζ.toInteger ^ (i : ℕ) else 0) -
        (if i = k₂ then (x : 𝓞 K) * hζ.toInteger ^ (i : ℕ) else 0) -
        (if i = k₃ then (y : 𝓞 K) * hζ.toInteger ^ (i : ℕ) else 0) := fun i => by
      simp only [c, Int.cast_sub, Int.cast_add, apply_ite (Int.cast (R := 𝓞 K)), Int.cast_zero,
        sub_mul, add_mul, ite_mul, zero_mul]
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    simp only [k₀, k₁, k₂, k₃, pow_zero, mul_one, pow_one]
    rw [hmod_pow (2 * a), hmod_pow (2 * a + p - 1)]
    ring
  rw [← hsum, prime_dvd_sum_pow_zeta_iff_const_mod_p hζ] at hcong
  obtain ⟨d, hd⟩ := hcong
  have hcard : ({k₀, k₁, k₂, k₃} : Finset (Fin p)).card < (Finset.univ : Finset (Fin p)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h4 : ({k₀, k₁, k₂, k₃} : Finset (Fin p)).card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_insert, mem_singleton, not_or] at hj
  have hd0 : d = 0 := by
    have := hd j
    simp only [c, ite_eq_right_iff.mpr fun h => (hj.1 h).elim,
      ite_eq_right_iff.mpr fun h => (hj.2.1 h).elim,
      ite_eq_right_iff.mpr fun h => (hj.2.2.1 h).elim,
      ite_eq_right_iff.mpr fun h => (hj.2.2.2 h).elim,
      add_zero, sub_zero, Int.cast_zero] at this
    exact this.symm
  have hcz : ∀ i : Fin p, (c i : ZMod p) = 0 := fun i => (hd i).trans hd0
  have hx0 : (x : ZMod p) ≠ 0 := fun h0 => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h0)
  have hy0 : (y : ZMod p) ≠ 0 := fun h0 => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0)
  have hk01 : k₀ ≠ k₁ := fun h => by have := congrArg Fin.val h; simp [k₀, k₁] at this
  by_cases h02 : k₀ = k₂
  · have h3val : k₃.1 = p - 1 := by
      have h2val : (2 * a) % p = 0 := (congrArg Fin.val h02).symm
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h2val
      have : 2 * a + p - 1 = p * q + (p - 1) := by omega
      simp only [k₃, this, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos Nat.one_pos)]
    have h10 : k₁ ≠ k₀ := hk01.symm
    have h12 : k₁ ≠ k₂ := by rw [← h02]; exact hk01.symm
    have h13 : k₁ ≠ k₃ := fun h => by have := congrArg Fin.val h; simp [k₁, h3val] at this; omega
    have hck1 := hcz k₁
    simp only [c, ite_eq_right_iff.mpr fun h => (h10 h).elim, ↓reduceIte,
      ite_eq_right_iff.mpr fun h => (h12 h).elim, ite_eq_right_iff.mpr fun h => (h13 h).elim,
      zero_add, sub_zero] at hck1
    exact (hy0 hck1).elim
  · by_cases h03 : k₀ = k₃
    · have hck0 := hcz k₀
      simp only [c, ↓reduceIte, ite_eq_right_iff.mpr fun h => (hk01 h).elim,
        ite_eq_right_iff.mpr fun h => (h02 h).elim,
        ite_eq_left_iff.mpr fun h => (h h03).elim, add_zero, sub_zero, Int.cast_sub] at hck0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) p).mp (by simpa using hck0)
    · have hck0 := hcz k₀
      simp only [c, ↓reduceIte, ite_eq_right_iff.mpr fun h => (hk01 h).elim,
        ite_eq_right_iff.mpr fun h => (h02 h).elim, ite_eq_right_iff.mpr fun h => (h03 h).elim,
        add_zero, sub_zero] at hck0
      exact (hx0 hck0).elim

end PowerCongruenceAndLinIndep

/-! ### 4. Cyclotomic Factorization, Pairwise Coprimality & Ideal `p`-th Powers -/

section CyclotomicFactorization

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [hK : IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

omit [NumberField K] hK in
/-- Cyclotomic factorization in `𝓞 K`: for odd prime `p`,
`∏_{i=0}^{p-1} (x + ζ_p^i y) = x^p + y^p`. -/
theorem prod_add_zeta_pow_mul (hp2 : p ≠ 2) (x y : ℤ) :
    ∏ i ∈ range p, ((x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)) =
      (x : 𝓞 K) ^ p + (y : 𝓞 K) ^ p := by
  classical
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  apply RingOfIntegers.coe_injective
  simp only [map_prod, map_add, map_mul, map_pow, map_intCast]
  change ∏ i ∈ range p, ((x : K) + ζ ^ i * (y : K)) = (x : K) ^ p + (y : K) ^ p
  by_cases hy : (y : K) = 0
  · simp [hy, zero_pow hp.out.ne_zero]
  · have hpoly : (Polynomial.X : K[X]) ^ p - 1 =
        ∏ i ∈ range p, (Polynomial.X - Polynomial.C (ζ ^ i)) := by
      have hinj : Set.InjOn (fun i : ℕ => ζ ^ i) (range p) := fun a ha b hb hab => by
        exact hζ.pow_inj (mem_range.mp ha) (mem_range.mp hb) hab
      have hroots : ∀ i ∈ range p, Polynomial.IsRoot ((Polynomial.X : K[X]) ^ p - 1) (ζ ^ i) := by
        intro i _
        rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, ← pow_mul, mul_comm i p, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      have hmonic : ((Polynomial.X : K[X]) ^ p - 1).Monic :=
        Polynomial.monic_X_pow_sub_C 1 hp.out.ne_zero
      have hprod_dvd : (∏ i ∈ range p, (Polynomial.X - Polynomial.C (ζ ^ i))) ∣
          (Polynomial.X : K[X]) ^ p - 1 := by
        rw [← Finset.prod_image (f := fun r : K => Polynomial.X - Polynomial.C r) hinj]
        refine Finset.prod_dvd_of_coprime ?_ fun r hr => ?_
        · intro r₁ _ r₂ _ hne
          exact Polynomial.pairwise_coprime_X_sub_C (s := id) Function.injective_id hne
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
          exact Polynomial.dvd_iff_isRoot.mpr (hroots i hi)
      have hprod_monic : (∏ i ∈ range p, (Polynomial.X - Polynomial.C (ζ ^ i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
      have hdeg_eq : (∏ i ∈ range p, (Polynomial.X - Polynomial.C (ζ ^ i))).natDegree =
          ((Polynomial.X : K[X]) ^ p - 1).natDegree := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _,
          show (1 : K[X]) = Polynomial.C 1 from (map_one Polynomial.C).symm,
          Polynomial.natDegree_X_pow_sub_C]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one]
      obtain ⟨q, hq⟩ := hprod_dvd
      have hq_monic : q.Monic := hprod_monic.of_mul_monic_left (hq ▸ hmonic)
      have hq_deg : q.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul hprod_monic.ne_zero hq_monic.ne_zero, hdeg_eq] at this
        omega
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
      rw [hq, hq1, mul_one]
    have heval := congrArg (Polynomial.eval (-(x : K) / (y : K))) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at heval
    have hmul := congrArg (fun t : K => (-(y : K)) ^ p * t) heval
    rw [show (-(y : K)) ^ p = ∏ _i ∈ range p, (-(y : K)) by simp, ← Finset.prod_mul_distrib] at hmul
    have hlhs : ∏ i ∈ range p, (-(y : K)) * (-(x : K) / (y : K) - ζ ^ i) =
        ∏ i ∈ range p, ((x : K) + ζ ^ i * (y : K)) := by
      refine prod_congr rfl fun i _ => ?_
      field_simp [hy]; ring
    have hrhs : (∏ _i ∈ range p, (-(y : K))) * ((-(x : K) / (y : K)) ^ p - 1) =
        (x : K) ^ p + (y : K) ^ p := by
      rw [Finset.prod_const, card_range, hodd.neg_pow, div_pow, hodd.neg_pow]
      field_simp [hy]; ring
    rw [hlhs, hrhs] at hmul
    exact hmul.symm

omit [NumberField K] hK in
/-- Ideal-level cyclotomic factorization when `x^p + y^p + z^p = 0`:
`∏_{i=0}^{p-1} (x + ζ_p^i y) = (z)^p`. -/
theorem prod_span_add_zeta_pow_mul_of_sum_zero (hp2 : p ≠ 2) {x y z : ℤ}
    (hxyz : x ^ p + y ^ p + z ^ p = 0) :
    ∏ i ∈ range p, Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)} : Set (𝓞 K)) =
      Ideal.span ({(z : 𝓞 K)} : Set (𝓞 K)) ^ p := by
  rw [Ideal.prod_span_singleton, prod_add_zeta_pow_mul hζ hp2 x y, Ideal.span_singleton_pow]
  have hxy : (x : 𝓞 K) ^ p + (y : 𝓞 K) ^ p = -((z : 𝓞 K) ^ p) := by
    have hcast : ((x ^ p + y ^ p + z ^ p : ℤ) : 𝓞 K) = 0 := by rw [hxyz, Int.cast_zero]
    push_cast at hcast
    linear_combination hcast
  rw [hxy, Ideal.span_singleton_neg]

omit [NumberField K] hK in
/-- Ideal-level cyclotomic factorization when `x^p + y^p = z^p`. -/
theorem prod_span_add_zeta_pow_mul_of_eq (hp2 : p ≠ 2) {x y z : ℤ}
    (hxyz : x ^ p + y ^ p = z ^ p) :
    ∏ i ∈ range p, Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)} : Set (𝓞 K)) =
      Ideal.span ({(z : 𝓞 K)} : Set (𝓞 K)) ^ p := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h0 : x ^ p + y ^ p + (-z) ^ p = 0 := by rw [hodd.neg_pow]; linarith
  simpa [Ideal.span_singleton_neg] using prod_span_add_zeta_pow_mul_of_sum_zero hζ hp2 h0

/-- **Pairwise coprimality of cyclotomic factors**: when `gcd(x, y) = 1` and `p ∤ (x + y)`, the
ideals `(x + ζ_p^i y)` (`0 ≤ i < p`) are pairwise coprime in `𝓞 K`. -/
theorem pairwise_isCoprime_span_add_zeta_pow_mul {x y : ℤ} (hcop : IsCoprime x y)
    (hndvd : ¬ (p : ℤ) ∣ (x + y)) {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    IsCoprime (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)} : Set (𝓞 K)))
      (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ j * (y : 𝓞 K)} : Set (𝓞 K))) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hxi : (x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K) ∈ P :=
    hle (Ideal.mem_sup_left (Ideal.subset_span rfl))
  have hxj : (x : 𝓞 K) + hζ.toInteger ^ j * (y : 𝓞 K) ∈ P :=
    hle (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hsub_y : (hζ.toInteger ^ i - hζ.toInteger ^ j) * (y : 𝓞 K) ∈ P := by
    have := P.sub_mem hxi hxj
    simpa [sub_mul] using this
  have hsub_x : (hζ.toInteger ^ i - hζ.toInteger ^ j) * (x : 𝓞 K) ∈ P := by
    have h1 := P.mul_mem_left (hζ.toInteger ^ i) hxj
    have h2 := P.mul_mem_left (hζ.toInteger ^ j) hxi
    have h3 := P.sub_mem h1 h2
    convert h3 using 1; ring
  obtain ⟨a, b, hab⟩ := hcop
  have hdiff_mem : hζ.toInteger ^ i - hζ.toInteger ^ j ∈ P := by
    have hlin := P.add_mem (P.mul_mem_left (a : 𝓞 K) hsub_x) (P.mul_mem_left (b : 𝓞 K) hsub_y)
    have hab' : (a : 𝓞 K) * (x : 𝓞 K) + (b : 𝓞 K) * (y : 𝓞 K) = 1 := by exact_mod_cast hab
    convert hlin using 1
    calc hζ.toInteger ^ i - hζ.toInteger ^ j
        = (hζ.toInteger ^ i - hζ.toInteger ^ j) *
            ((a : 𝓞 K) * (x : 𝓞 K) + (b : 𝓞 K) * (y : 𝓞 K)) := by rw [hab', mul_one]
      _ = (a : 𝓞 K) * ((hζ.toInteger ^ i - hζ.toInteger ^ j) * (x : 𝓞 K)) +
            (b : 𝓞 K) * ((hζ.toInteger ^ i - hζ.toInteger ^ j) * (y : 𝓞 K)) := by ring
  have hlam_dvd : 1 - hζ.toInteger ∣ hζ.toInteger ^ i - hζ.toInteger ^ j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hfac : hζ.toInteger ^ i - hζ.toInteger ^ j =
          hζ.toInteger ^ i * (1 - hζ.toInteger ^ (j - i)) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      rw [hfac]
      exact dvd_mul_of_dvd_right (one_sub_toInteger_pow_associated hζ (by omega) (by omega)).dvd' _
    · have hfac : hζ.toInteger ^ i - hζ.toInteger ^ j =
          -(hζ.toInteger ^ j * (1 - hζ.toInteger ^ (i - j))) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), neg_sub]
      rw [hfac, dvd_neg]
      exact dvd_mul_of_dvd_right (one_sub_toInteger_pow_associated hζ (by omega) (by omega)).dvd' _
  have hlam_assoc : Associated (hζ.toInteger ^ i - hζ.toInteger ^ j) (1 - hζ.toInteger) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hfac : hζ.toInteger ^ i - hζ.toInteger ^ j =
          hζ.toInteger ^ i * (1 - hζ.toInteger ^ (j - i)) := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
      rw [hfac]
      have hu : IsUnit (hζ.toInteger ^ i) := (toIntegerUnit hζ ^ i).isUnit
      exact (associated_unit_mul_left _ _ hu).trans
        (one_sub_toInteger_pow_associated hζ (by omega) (by omega))
    · have hfac : hζ.toInteger ^ i - hζ.toInteger ^ j =
          (-(hζ.toInteger ^ j)) * (1 - hζ.toInteger ^ (i - j)) := by
        rw [neg_mul, mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), neg_sub]
      rw [hfac]
      have hu : IsUnit (-(hζ.toInteger ^ j)) := (-(toIntegerUnit hζ ^ j)).isUnit
      exact (associated_unit_mul_left _ _ hu).trans
        (one_sub_toInteger_pow_associated hζ (by omega) (by omega))
  have hlam_mem : 1 - hζ.toInteger ∈ P := by
    obtain ⟨u, hu⟩ := hlam_assoc
    have h := P.mul_mem_right (u : 𝓞 K) hdiff_mem
    rwa [hu] at h
  have hP_eq : P = Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K)) :=
    ((isMaximal_span_one_sub_toInteger hζ).eq_of_le hPmax.ne_top
      ((Ideal.span_singleton_le_iff_mem P).mpr hlam_mem)).symm
  rw [hP_eq] at hxi
  have hpow_sub : (hζ.toInteger ^ i - 1) * (y : 𝓞 K) ∈
      Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K)) := by
    rw [span_one_sub_toInteger_eq_span_sub_one, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left (sub_one_dvd_pow_sub_one hζ.toInteger i) _
  have hxy_mem : ((x + y : ℤ) : 𝓞 K) ∈ Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K)) := by
    have h := (Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))).sub_mem hxi hpow_sub
    convert h using 1; push_cast; ring
  exact hndvd ((one_sub_toInteger_dvd_intCast_iff hζ).mp (Ideal.mem_span_singleton.mp hxy_mem))

/-- Pairwise coprimality of `(x + ζ_p^i y)` under `x^p + y^p + z^p = 0`, `IsCoprime x y`, and
`p ∤ z`. -/
theorem pairwise_isCoprime_span_add_zeta_pow_of_sum_zero {x y z : ℤ}
    (hxyz : x ^ p + y ^ p + z ^ p = 0) (hcop : IsCoprime x y) (hz : ¬ (p : ℤ) ∣ z)
    {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    IsCoprime (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)} : Set (𝓞 K)))
      (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ j * (y : 𝓞 K)} : Set (𝓞 K))) := by
  refine pairwise_isCoprime_span_add_zeta_pow_mul hζ hcop ?_ hi hj hij
  intro hxy
  have hflt : ((x + y + z : ℤ) : ZMod p) = 0 := by
    have h0 : ((x ^ p + y ^ p + z ^ p : ℤ) : ZMod p) = 0 := by rw [hxyz, Int.cast_zero]
    simp only [Int.cast_add, Int.cast_pow, ZMod.pow_card] at h0
    simpa [Int.cast_add] using h0
  have hxy0 : ((x + y : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hxy
  have hz0 : (z : ZMod p) = 0 := by
    rw [Int.cast_add, hxy0, zero_add] at hflt; exact hflt
  exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz0)

/-- Pairwise coprimality of `(x + ζ_p^i y)` under `x^p + y^p = z^p`, `IsCoprime x y`, and
`p ∤ z`. -/
theorem pairwise_isCoprime_span_add_zeta_pow_of_eq (hp2 : p ≠ 2) {x y z : ℤ}
    (hxyz : x ^ p + y ^ p = z ^ p) (hcop : IsCoprime x y) (hz : ¬ (p : ℤ) ∣ z)
    {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    IsCoprime (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)} : Set (𝓞 K)))
      (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ j * (y : 𝓞 K)} : Set (𝓞 K))) := by
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  exact pairwise_isCoprime_span_add_zeta_pow_of_sum_zero hζ
    (show x ^ p + y ^ p + (-z) ^ p = 0 by rw [hodd.neg_pow]; linarith) hcop
    (by rwa [dvd_neg]) hi hj hij

/-- **Dedekind ideal `n`-th power extraction**: if pairwise coprime ideals `f i` (`i ∈ s`) in a
Dedekind domain satisfy `∏_{i ∈ s} f i = J ^ n` with `J ≠ ⊥`, then each `f i` is an `n`-th power
of an ideal. -/
theorem exists_ideal_pow_eq_of_prod_eq_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    {ι : Type*} {s : Finset ι} {f : ι → Ideal R} {J : Ideal R} {n : ℕ} (hJ : J ≠ ⊥)
    (hcop : (s : Set ι).Pairwise fun i j => IsCoprime (f i) (f j))
    (hprod : ∏ i ∈ s, f i = J ^ n) :
    ∀ i ∈ s, ∃ I : Ideal R, f i = I ^ n := by
  classical
  have hf_ne : ∀ i ∈ s, f i ≠ ⊥ := fun i hi hbot => by
    have h0 : ∏ j ∈ s, f j = ⊥ := by
      rw [← Finset.mul_prod_erase s f hi, hbot, bot_eq_zero, zero_mul]
    exact pow_ne_zero n hJ (hprod.symm.trans h0)
  have hnf_prod_gen : ∀ t : Finset ι, (∀ j ∈ t, f j ≠ ⊥) →
      UniqueFactorizationMonoid.normalizedFactors (∏ j ∈ t, f j) =
        ∑ j ∈ t, UniqueFactorizationMonoid.normalizedFactors (f j) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact UniqueFactorizationMonoid.normalizedFactors_of_isUnit isUnit_one
    | insert a t hat ih =>
      intro hne
      rw [Finset.prod_insert hat, Finset.sum_insert hat,
        UniqueFactorizationMonoid.normalizedFactors_mul (hne a (mem_insert_self a t))
          (Finset.prod_ne_zero_iff.mpr fun j hj => hne j (mem_insert_of_mem hj)),
        ih (fun j hj => hne j (mem_insert_of_mem hj))]
  have hnf_prod := hnf_prod_gen s hf_ne
  intro i hi
  let M_i := UniqueFactorizationMonoid.normalizedFactors (f i)
  let M_J := UniqueFactorizationMonoid.normalizedFactors J
  have hcount : ∀ P ∈ M_i, M_i.count P = n * M_J.count P := fun P hP => by
    have hP_prime : Prime P :=
      UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hP_not_mem : ∀ j ∈ s, j ≠ i → P ∉ UniqueFactorizationMonoid.normalizedFactors (f j) := by
      intro j hj hji hPj
      have hPi : P ∣ f i := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
      have hPj' : P ∣ f j := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPj
      have hle : f i ⊔ f j ≤ P := sup_le (Ideal.le_of_dvd hPi) (Ideal.le_of_dvd hPj')
      have htop : f i ⊔ f j = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (hcop hi hj hji.symm)
      exact hP_prime.not_isUnit (Ideal.isUnit_iff.mpr (top_le_iff.mp (htop ▸ hle)))
    have h1 : (∑ j ∈ s, UniqueFactorizationMonoid.normalizedFactors (f j)).count P =
        M_i.count P := by
      rw [Multiset.count_sum', Finset.sum_eq_single i]
      · intro j hj hji
        exact Multiset.count_eq_zero_of_notMem (hP_not_mem j hj hji)
      · intro hni; exact (hni hi).elim
    have h2 : (UniqueFactorizationMonoid.normalizedFactors (∏ j ∈ s, f j)).count P =
        n * M_J.count P := by
      rw [hprod, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
    rw [← h1, ← hnf_prod, h2]
  refine ⟨∏ P ∈ M_i.toFinset, P ^ (M_J.count P), ?_⟩
  rw [← Ideal.prod_normalizedFactors_eq_self (hf_ne i hi), ← Finset.prod_pow]
  change M_i.prod = _
  conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq M_i]
  rw [Multiset.prod_sum]
  refine prod_congr rfl fun P hP => ?_
  rw [Multiset.prod_nsmul, Multiset.prod_singleton, ← pow_mul, mul_comm,
    hcount P (Multiset.mem_toFinset.mp hP)]

end CyclotomicFactorization

/-! ### 5. Class-Group Regularity & Kummer's First Case of Fermat's Last Theorem (1847) -/

section KummerFirstCaseTheorem

/-- A prime `p` is **class-group regular** for a number field `K` if `p` is prime and does not
divide the class number `NumberField.classNumber K`. -/
@[expose] def IsClassGroupRegular (p : ℕ) (K : Type*) [Field K] [NumberField K] : Prop :=
  p.Prime ∧ ¬ p ∣ NumberField.classNumber K

/-- Canonical cyclotomic class-group regularity: `p` is prime and `p ∤ h_p = |Cl(𝓞(ℚ(ζ_p)))|`. -/
@[expose] def IsCyclotomicClassGroupRegular (p : ℕ) : Prop :=
  IsClassGroupRegular p (CyclotomicField p ℚ)

/-- **Characterization of class-group regularity**: for a prime `p`, `p ∤ h_K` if and only if
every ideal `I` of `𝓞 K` whose `p`-th power `I^p` is principal is itself principal. -/
theorem isClassGroupRegular_iff_pow_prime_isPrincipal {p : ℕ} (hp : p.Prime)
    (K : Type*) [Field K] [NumberField K] :
    IsClassGroupRegular p K ↔ ∀ I : Ideal (𝓞 K), (I ^ p).IsPrincipal → I.IsPrincipal := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨_, hndvd⟩ I hIp
    exact Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime
      (hp.coprime_iff_not_dvd.mpr hndvd) hIp
  · intro hall
    refine ⟨hp, fun hdvd => ?_⟩
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card p (G := ClassGroup (𝓞 K)) hdvd
    obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective c
    have hIp_one : ClassGroup.mk0 (⟨I, hI⟩ ^ p) = 1 := by
      rw [map_pow, ← hc, pow_orderOf_eq_one]
    have hIp_princ : (I ^ p).IsPrincipal :=
      (ClassGroup.mk0_eq_one_iff (pow_mem hI p)).mp (by simpa using hIp_one)
    have hI_one : ClassGroup.mk0 ⟨I, hI⟩ = 1 :=
      (ClassGroup.mk0_eq_one_iff hI).mpr (hall I hIp_princ)
    rw [hI_one, orderOf_one] at hc
    exact hp.ne_one hc.symm

/-- **Kummer's congruence theorem for First-Case solutions**: if `p ≥ 5` is a class-group regular
prime for `K = ℚ(ζ_p)` and `x, y, z ∈ ℤ` satisfy `x^p + y^p + z^p = 0` with `gcd(x, y) = 1` and
`p ∤ x y z`, then `x ≡ y (mod p)`. -/
theorem kummer_first_case_congruence {p : ℕ} (hp5 : 5 ≤ p) (K : Type*) [Field K] [NumberField K]
    [hK : IsCyclotomicExtension {p} ℚ K] (hreg : IsClassGroupRegular p K)
    {x y z : ℤ} (hxyz : x ^ p + y ^ p + z ^ p = 0) (hcop : IsCoprime x y)
    (hndvd : ¬ (p : ℤ) ∣ x * y * z) : (p : ℤ) ∣ (x - y) := by
  have hp : p.Prime := hreg.1
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have : NumberField.IsCMField K := isCMField_of_odd_prime (p := p) (K := K) hp2
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have hx : ¬ (p : ℤ) ∣ x := fun h => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h y) z)
  have hy : ¬ (p : ℤ) ∣ y := fun h => hndvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) z)
  have hz : ¬ (p : ℤ) ∣ z := fun h => hndvd (dvd_mul_of_dvd_right h (x * y))
  have hz0 : z ≠ 0 := fun h0 => hz (by rw [h0]; exact dvd_zero _)
  -- Step 1: Extract ideal `p`-th power `(x + ζ_p y) = I^p` via pairwise coprimality.
  have hprod := prod_span_add_zeta_pow_mul_of_sum_zero hζ hp2 hxyz
  have hpw : ((range p : Finset ℕ) : Set ℕ).Pairwise fun i j =>
      IsCoprime (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)} : Set (𝓞 K)))
        (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ j * (y : 𝓞 K)} : Set (𝓞 K))) :=
    fun i hi j hj hij =>
      pairwise_isCoprime_span_add_zeta_pow_of_sum_zero hζ hxyz hcop hz
        (mem_range.mp hi) (mem_range.mp hj) hij
  have hJne : Ideal.span ({(z : 𝓞 K)} : Set (𝓞 K)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Int.cast_ne_zero.mpr hz0
  obtain ⟨I, hI⟩ := exists_ideal_pow_eq_of_prod_eq_pow hJne hpw hprod 1 (mem_range.mpr hp.one_lt)
  -- Step 2: By class-group regularity, `I = (α)` is principal, so `x + ζ_p y = u * α^p`.
  have hIp_princ : (I ^ p).IsPrincipal := by
    rw [← hI]; exact ⟨⟨(x : 𝓞 K) + hζ.toInteger ^ 1 * (y : 𝓞 K), rfl⟩⟩
  have hI_princ : I.IsPrincipal :=
    (isClassGroupRegular_iff_pow_prime_isPrincipal hp K).mp hreg I hIp_princ
  obtain ⟨α, hα⟩ := hI_princ.principal
  have hspan_eq : Ideal.span ({(x : 𝓞 K) + hζ.toInteger * (y : 𝓞 K)} : Set (𝓞 K)) =
      Ideal.span ({α ^ p} : Set (𝓞 K)) := by
    have hI_eq : I = Ideal.span ({α} : Set (𝓞 K)) := hα
    simpa [hI_eq, Ideal.span_singleton_pow] using hI
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
  -- Step 3: Kummer's real-unit lemma + `p`-th power congruence modulo `p`.
  obtain ⟨a, v, _, hv_real, hu_eq⟩ := kummer_real_unit_lemma hζ hp2 u
  obtain ⟨c, hc⟩ := exists_int_pow_prime_sub_dvd hζ α
  have hxy_eq : (x : 𝓞 K) + hζ.toInteger * (y : 𝓞 K) =
      hζ.toInteger ^ a * (v : 𝓞 K) * α ^ p := by
    have : (u : 𝓞 K) = hζ.toInteger ^ a * (v : 𝓞 K) := by
      simpa [coe_toIntegerUnit] using congrArg (fun w : (𝓞 K)ˣ => (w : 𝓞 K)) hu_eq
    rw [← hu, this]; ring
  have hcong1 : (p : 𝓞 K) ∣
      ((x : 𝓞 K) + hζ.toInteger * (y : 𝓞 K)) - hζ.toInteger ^ a * (v : 𝓞 K) * (c : 𝓞 K) := by
    rw [hxy_eq, ← mul_sub]
    exact dvd_mul_of_dvd_right hc _
  -- Step 4: Apply complex conjugation to eliminate the real factor `v * c`.
  have hconj_v : IsCMField.ringOfIntegersComplexConj K (v : 𝓞 K) = (v : 𝓞 K) := by
    have := congrArg (fun w : (𝓞 K)ˣ => (w : 𝓞 K)) hv_real
    rwa [unitsComplexConj_coe] at this
  have hcong2 : (p : 𝓞 K) ∣
      ((x : 𝓞 K) + hζ.toInteger ^ (p - 1) * (y : 𝓞 K)) -
        (hζ.toInteger ^ (p - 1)) ^ a * (v : 𝓞 K) * (c : 𝓞 K) := by
    obtain ⟨γ, hγ⟩ := hcong1
    refine ⟨IsCMField.ringOfIntegersComplexConj K γ, ?_⟩
    have hmap := congrArg (IsCMField.ringOfIntegersComplexConj K) hγ
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_intCast,
      ringOfIntegersComplexConj_toInteger hζ, hconj_v] at hmap
    exact hmap
  have hpow_cancel : hζ.toInteger ^ (2 * a) * (hζ.toInteger ^ (p - 1)) ^ a =
      hζ.toInteger ^ a := by
    rw [← pow_mul, ← pow_add,
      show 2 * a + (p - 1) * a = a + p * a by
        have h1 : 1 + (p - 1) = p := Nat.add_sub_of_le hp.pos
        nlinarith,
      pow_add, pow_mul, hζ.toInteger_isPrimitiveRoot.pow_eq_one, one_pow, mul_one]
  have hcong3 : (p : 𝓞 K) ∣
      (hζ.toInteger ^ (2 * a) * (x : 𝓞 K) + hζ.toInteger ^ (2 * a + p - 1) * (y : 𝓞 K)) -
        hζ.toInteger ^ a * (v : 𝓞 K) * (c : 𝓞 K) := by
    have h := dvd_mul_of_dvd_right hcong2 (hζ.toInteger ^ (2 * a))
    convert h using 1
    have h2 : hζ.toInteger ^ (2 * a) * hζ.toInteger ^ (p - 1) =
        hζ.toInteger ^ (2 * a + p - 1) := by
      rw [← pow_add, show 2 * a + (p - 1) = 2 * a + p - 1 by omega]
    calc (hζ.toInteger ^ (2 * a) * (x : 𝓞 K) + hζ.toInteger ^ (2 * a + p - 1) * (y : 𝓞 K)) -
          hζ.toInteger ^ a * (v : 𝓞 K) * (c : 𝓞 K)
        = hζ.toInteger ^ (2 * a) * (x : 𝓞 K) +
          (hζ.toInteger ^ (2 * a) * hζ.toInteger ^ (p - 1)) * (y : 𝓞 K) -
          (hζ.toInteger ^ (2 * a) * (hζ.toInteger ^ (p - 1)) ^ a) * (v : 𝓞 K) * (c : 𝓞 K) := by
            rw [h2, hpow_cancel]
      _ = hζ.toInteger ^ (2 * a) *
          (((x : 𝓞 K) + hζ.toInteger ^ (p - 1) * (y : 𝓞 K)) -
            (hζ.toInteger ^ (p - 1)) ^ a * (v : 𝓞 K) * (c : 𝓞 K)) := by ring
  have hcong4 : (p : 𝓞 K) ∣
      ((x : 𝓞 K) + hζ.toInteger * (y : 𝓞 K)) -
        (hζ.toInteger ^ (2 * a) * (x : 𝓞 K) + hζ.toInteger ^ (2 * a + p - 1) * (y : 𝓞 K)) := by
    have h := dvd_sub hcong1 hcong3
    convert h using 1; ring
  -- Step 5: Linear independence of `1, ζ_p, ..., ζ_p^{p-2}` mod `p` forces `x ≡ y (mod p)`.
  exact kummer_congruence_forces_eq_mod_p hζ hp5 hx hy hcong4

/-- **Kummer's Theorem on the First Case of Fermat's Last Theorem (1847)** (general cyclotomic
extension form): if `p ≥ 5` is prime and `p ∤ h_K` for a `p`-th cyclotomic extension `K / ℚ`,
then every integer solution of `x^p + y^p + z^p = 0` satisfies `p ∣ x * y * z`. -/
theorem kummer_first_case_flt_of_isCyclotomicExtension {p : ℕ} (hp5 : 5 ≤ p) (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] (hreg : IsClassGroupRegular p K) :
    ∀ x y z : ℤ, x ^ p + y ^ p + z ^ p = 0 → (p : ℤ) ∣ x * y * z := by
  have hp : p.Prime := hreg.1
  have : Fact p.Prime := ⟨hp⟩
  intro x y z hxyz
  by_contra hndvd
  -- Reduce to pairwise coprime `(x', y', z')` by dividing out `d = gcd(x, gcd(y, z))`.
  let d : ℕ := Int.gcd x (Int.gcd y z)
  have hd_pos : 0 < d := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hx0 : x = 0 := Int.gcd_eq_zero_iff.mp h0 |>.1
    exact hndvd (by rw [hx0, zero_mul, zero_mul]; exact dvd_zero _)
  have hdx : (d : ℤ) ∣ x := Int.gcd_dvd_left x (Int.gcd y z)
  have hdyz : (d : ℤ) ∣ (Int.gcd y z : ℤ) := Int.gcd_dvd_right x (Int.gcd y z)
  have hdy : (d : ℤ) ∣ y := dvd_trans hdyz (Int.gcd_dvd_left y z)
  have hdz : (d : ℤ) ∣ z := dvd_trans hdyz (Int.gcd_dvd_right y z)
  obtain ⟨x', hx'⟩ := hdx
  obtain ⟨y', hy'⟩ := hdy
  obtain ⟨z', hz'⟩ := hdz
  have hdp_ne : ((d : ℤ) ^ p) ≠ 0 := pow_ne_zero p (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd_pos))
  have hxyz' : x' ^ p + y' ^ p + z' ^ p = 0 := by
    have hmul : (d : ℤ) ^ p * (x' ^ p + y' ^ p + z' ^ p) = 0 := by
      calc (d : ℤ) ^ p * (x' ^ p + y' ^ p + z' ^ p)
          = ((d : ℤ) * x') ^ p + ((d : ℤ) * y') ^ p + ((d : ℤ) * z') ^ p := by
            simp only [mul_pow]; ring
        _ = x ^ p + y ^ p + z ^ p := by rw [← hx', ← hy', ← hz']
        _ = 0 := hxyz
    exact (mul_eq_zero.mp hmul).resolve_left hdp_ne
  have hndvd' : ¬ (p : ℤ) ∣ x' * y' * z' := by
    intro h
    apply hndvd
    rw [hx', hy', hz']
    exact dvd_trans h ⟨(d : ℤ) ^ 3, by ring⟩
  have hgcd1 : Int.gcd x' (Int.gcd y' z') = 1 := by
    have h1 : d * Int.gcd x' (Int.gcd y' z') = d := by
      calc d * Int.gcd x' (Int.gcd y' z')
          = Int.gcd ((d : ℤ) * x') ((d : ℤ) * (Int.gcd y' z' : ℤ)) := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
        _ = Int.gcd x (Int.gcd ((d : ℤ) * y') ((d : ℤ) * z')) := by
            rw [← hx', Int.gcd_mul_left, Int.natAbs_natCast]
            simp [Int.gcd]
        _ = d := by rw [← hy', ← hz']
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using h1)
  have hcop_pair : ∀ a b c : ℤ, a ^ p + b ^ p + c ^ p = 0 →
      Int.gcd a (Int.gcd b c) = 1 → IsCoprime a b := by
    intro a b c habc hg1
    refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
    by_contra hne1
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hqa : (q : ℤ) ∣ a := dvd_trans (Int.ofNat_dvd.mpr hqdvd) (Int.gcd_dvd_left a b)
    have hqb : (q : ℤ) ∣ b := dvd_trans (Int.ofNat_dvd.mpr hqdvd) (Int.gcd_dvd_right a b)
    have hqc_pow : (q : ℤ) ∣ c ^ p := by
      have h : c ^ p = -(a ^ p + b ^ p) := by linarith
      rw [h, dvd_neg]
      exact dvd_add (dvd_pow hqa hp.ne_zero) (dvd_pow hqb hp.ne_zero)
    have hqc : (q : ℤ) ∣ c := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hqc_pow
    have hq_all : q ∣ Int.gcd a (Int.gcd b c) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hqa)
        (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hqb) (Int.ofNat_dvd_left.mp hqc))
    rw [hg1] at hq_all
    exact hq.not_dvd_one hq_all
  have hcop_xy : IsCoprime x' y' := hcop_pair x' y' z' hxyz' hgcd1
  have hcop_xz : IsCoprime x' z' :=
    hcop_pair x' z' y' (by linarith) (by rwa [Int.gcd_comm z' y'])
  -- Apply Kummer's congruence to `(x', y', z')` and `(x', z', y')`.
  have hxy_cong : (p : ℤ) ∣ (x' - y') :=
    kummer_first_case_congruence hp5 K hreg hxyz' hcop_xy hndvd'
  have hxz_cong : (p : ℤ) ∣ (x' - z') :=
    kummer_first_case_congruence hp5 K hreg (x := x') (y := z') (z := y') (by linarith) hcop_xz
      (fun h => hndvd' (by convert h using 1; ring))
  -- Step 6: `0 = x'^p + y'^p + z'^p ≡ x' + y' + z' ≡ 3 * x' (mod p)` contradicts `p ≥ 5`, `p ∤ x'`.
  have hxy_zmod : (y' : ZMod p) = (x' : ZMod p) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (x' - y') p).mpr hxy_cong
    rw [Int.cast_sub, sub_eq_zero] at h
    exact h.symm
  have hxz_zmod : (z' : ZMod p) = (x' : ZMod p) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (x' - z') p).mpr hxz_cong
    rw [Int.cast_sub, sub_eq_zero] at h
    exact h.symm
  have h3x : (3 : ZMod p) * (x' : ZMod p) = 0 := by
    have h0 : ((x' ^ p + y' ^ p + z' ^ p : ℤ) : ZMod p) = 0 := by rw [hxyz', Int.cast_zero]
    simp only [Int.cast_add, Int.cast_pow, ZMod.pow_card, hxy_zmod, hxz_zmod] at h0
    linear_combination h0
  have h3ne : (3 : ZMod p) ≠ 0 := fun h0 =>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega : 3 < p) ((ZMod.natCast_eq_zero_iff 3 p).mp h0)
  have hx0 : (x' : ZMod p) = 0 := (mul_eq_zero.mp h3x).resolve_left h3ne
  exact hndvd' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    ((ZMod.intCast_zmod_eq_zero_iff_dvd x' p).mp hx0) y') z')

/-- **Kummer's Theorem on the First Case of Fermat's Last Theorem (1847)**: if `p ≥ 5` is a
class-group regular prime (`p ∤ h_p`), then there are no integers `x, y, z` with
`x^p + y^p + z^p = 0` and `p ∤ x * y * z`. -/
theorem kummer_first_case_flt {p : ℕ} (hp5 : 5 ≤ p) (hreg : IsCyclotomicClassGroupRegular p) :
    ∀ x y z : ℤ, x ^ p + y ^ p + z ^ p = 0 → (p : ℤ) ∣ x * y * z := by
  have : NeZero p := ⟨hreg.1.ne_zero⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hreg.1.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact kummer_first_case_flt_of_isCyclotomicExtension hp5 (CyclotomicField p ℚ) hreg

/-- Equivalent `x^p + y^p = z^p` formulation of Kummer's First Case of Fermat's Last Theorem. -/
theorem kummer_first_case_flt_eq {p : ℕ} (hp5 : 5 ≤ p) (hreg : IsCyclotomicClassGroupRegular p) :
    ∀ x y z : ℤ, x ^ p + y ^ p = z ^ p → (p : ℤ) ∣ x * y * z := by
  intro x y z hxyz
  have hodd : Odd p := hreg.1.odd_of_ne_two (by omega)
  have h0 : x ^ p + y ^ p + (-z) ^ p = 0 := by rw [hodd.neg_pow]; linarith
  have h := kummer_first_case_flt hp5 hreg x y (-z) h0
  simpa [mul_neg, dvd_neg] using h

end KummerFirstCaseTheorem

/-! ### 6. Class-Number Certifications (`h_3 = h_5 = h_7 = 1`), FLT-I (`p = 5, 7`), and
Sharp Counterexamples -/

section ConcreteSpecializations

/-- The 3rd cyclotomic field has class number `1` and is class-group regular. -/
theorem classNumber_cyclotomic_three :
    NumberField.classNumber (CyclotomicField 3 ℚ) = 1 ∧ IsCyclotomicClassGroupRegular 3 := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  have hpid : IsPrincipalIdealRing (𝓞 (CyclotomicField 3 ℚ)) :=
    IsCyclotomicExtension.Rat.three_pid (CyclotomicField 3 ℚ)
  have h1 : NumberField.classNumber (CyclotomicField 3 ℚ) = 1 :=
    NumberField.classNumber_eq_one_iff.mpr hpid
  exact ⟨h1, Nat.prime_three, by rw [h1]; decide⟩

/-- The 5th cyclotomic field has class number `1` and is class-group regular. -/
theorem classNumber_cyclotomic_five :
    NumberField.classNumber (CyclotomicField 5 ℚ) = 1 ∧ IsCyclotomicClassGroupRegular 5 := by
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  have hpid : IsPrincipalIdealRing (𝓞 (CyclotomicField 5 ℚ)) :=
    IsCyclotomicExtension.Rat.five_pid (CyclotomicField 5 ℚ)
  have h1 : NumberField.classNumber (CyclotomicField 5 ℚ) = 1 :=
    NumberField.classNumber_eq_one_iff.mpr hpid
  exact ⟨h1, Nat.prime_five, by rw [h1]; decide⟩

private lemma orderOf_two_zmod_seven : orderOf (2 : ZMod 7) = 3 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun r hr hdvd => ?_
  have : r = 3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp hdvd
  subst this; decide

private lemma orderOf_three_zmod_seven : orderOf (3 : ZMod 7) = 6 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun r hr hdvd => ?_
  have hle : r ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases r
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · decide
  · decide
  · exact absurd hr (by decide)
  · exact absurd hdvd (by decide)
  · exact absurd hr (by decide)

/-- The ring of integers of any 7th cyclotomic extension of `ℚ` is a principal ideal domain,
proved via the Minkowski bound `M K < 5` and inertia degrees `f_2 = 3`, `f_3 = 6`. -/
theorem seven_pid (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {7} ℚ K
  have hM_lt : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K)! : ℝ) / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|) < 5 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 7 K,
      IsCyclotomicExtension.finrank (n := 7) K (Polynomial.cyclotomic.irreducible_rat (by simp)),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 7,
      Nat.totient_prime (by decide : Nat.Prime 7)]
    have hdiscr : |(NumberField.discr K : ℝ)| = 16807 := by
      rw [IsCyclotomicExtension.Rat.discr_prime 7 K]; norm_num
    rw [← IsCyclotomicExtension.Rat.discr_prime 7 K, hdiscr]
    have hsqrt : Real.sqrt (16807 : ℝ) < 130 := by
      rw [Real.sqrt_lt' (by positivity)]; norm_num
    have hpi : (4 : ℝ) / Real.pi < 4 / 3 := by
      gcongr; exact Real.pi_gt_three
    have hfac : ((7 - 1)! : ℝ) = 720 := by norm_num [Nat.factorial]
    have hpow3 : (4 / Real.pi) ^ ((7 - 1) / 2) < (4 / 3 : ℝ) ^ 3 := by
      have : (7 - 1) / 2 = 3 := by decide
      rw [this]; exact pow_lt_pow_left₀ hpi (by positivity) (by decide)
    have hprod : (4 / Real.pi) ^ ((7 - 1) / 2) *
        (((7 - 1)! : ℝ) / ((7 - 1 : ℕ) : ℝ) ^ (7 - 1) * Real.sqrt 16807) <
        (4 / 3 : ℝ) ^ 3 * (720 / 6 ^ 6 * 130) := by
      rw [hfac]
      have h6 : ((7 - 1 : ℕ) : ℝ) ^ (7 - 1) = (6 : ℝ) ^ 6 := by norm_num
      rw [h6]
      refine mul_lt_mul'' hpow3 ?_ (by positivity) (by positivity)
      exact mul_lt_mul_of_pos_left hsqrt (by positivity)
    linarith [hprod, show (4 / 3 : ℝ) ^ 3 * (720 / 6 ^ 6 * 130) < 5 by norm_num]
  have hfl : ⌊(4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K)! : ℝ) / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        Real.sqrt |(NumberField.discr K : ℝ)|)⌋₊ ≤ 4 :=
    Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr hM_lt)
  open NumberField.RingOfIntegers in
  refine isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    fun q hqmem hqprime => ?_
  have : Fact q.Prime := ⟨hqprime⟩
  obtain ⟨P, hP⟩ :=
    (Ideal.span ({(q : ℤ)} : Set ℤ)).nonempty_primesOver (S := 𝓞 K)
  refine ⟨P, hP, Or.inl ?_⟩
  have hP1 : P.IsPrime := hP.1
  have hP2 : P.LiesOver (Ideal.span ({(q : ℤ)} : Set ℤ)) := hP.2
  have hqle : q ≤ 4 := le_trans (mem_Icc.mp hqmem).2 hfl
  have hq23 : q = 2 ∨ q = 3 := by
    have := hqprime.two_le
    interval_cases q
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; exact (by decide : ¬ Nat.Prime 4) hqprime
  rcases hq23 with rfl | rfl
  · have hf : P.inertiaDeg ℤ = orderOf (2 : ZMod 7) :=
      IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 2 K P (by decide)
    rw [hf, orderOf_two_zmod_seven]; omega
  · have hf : P.inertiaDeg ℤ = orderOf (3 : ZMod 7) :=
      IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd 3 K P (by decide)
    rw [hf, orderOf_three_zmod_seven]; omega

/-- The 7th cyclotomic field has class number `1` and is class-group regular. -/
theorem classNumber_cyclotomic_seven :
    NumberField.classNumber (CyclotomicField 7 ℚ) = 1 ∧ IsCyclotomicClassGroupRegular 7 := by
  have : IsCyclotomicExtension {7} ℚ (CyclotomicField 7 ℚ) :=
    CyclotomicField.isCyclotomicExtension 7 ℚ
  have hpid : IsPrincipalIdealRing (𝓞 (CyclotomicField 7 ℚ)) :=
    seven_pid (CyclotomicField 7 ℚ)
  have h1 : NumberField.classNumber (CyclotomicField 7 ℚ) = 1 :=
    NumberField.classNumber_eq_one_iff.mpr hpid
  exact ⟨h1, by decide, by rw [h1]; decide⟩

/-- **Unconditional First Case of Fermat's Last Theorem for `p = 5`** (via Kummer's theorem and
`h_5 = 1`). -/
theorem flt_first_case_five (x y z : ℤ) (h : x ^ 5 + y ^ 5 + z ^ 5 = 0) :
    (5 : ℤ) ∣ x * y * z :=
  kummer_first_case_flt (by decide) classNumber_cyclotomic_five.2 x y z h

/-- **Unconditional First Case of Fermat's Last Theorem for `p = 7`** (via Kummer's theorem and
`h_7 = 1`). -/
theorem flt_first_case_seven (x y z : ℤ) (h : x ^ 7 + y ^ 7 + z ^ 7 = 0) :
    (7 : ℤ) ∣ x * y * z :=
  kummer_first_case_flt (by decide) classNumber_cyclotomic_seven.2 x y z h

private lemma flt_first_case_five_mod_25_aux :
    ∀ x y z : ZMod 25, x ^ 5 + y ^ 5 + z ^ 5 = 0 →
      x.val % 5 = 0 ∨ y.val % 5 = 0 ∨ z.val % 5 = 0 := by
  decide

/-- Independent elementary verification of First-Case FLT for `p = 5` modulo `25`: every
`x, y, z ∈ ZMod 25` with `x^5 + y^5 + z^5 = 0` has at least one variable divisible by `5`. -/
theorem flt_first_case_five_mod_25 :
    ∀ x y z : ZMod 25, x ^ 5 + y ^ 5 + z ^ 5 = 0 →
      (5 : ZMod 25) ∣ x ∨ (5 : ZMod 25) ∣ y ∨ (5 : ZMod 25) ∣ z := by
  have hdvd : ∀ a : ZMod 25, a.val % 5 = 0 → (5 : ZMod 25) ∣ a := fun a ha => by
    refine ⟨((a.val / 5 : ℕ) : ZMod 25), ?_⟩
    have h := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)
    have hcast := congrArg (Nat.cast (R := ZMod 25)) h
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hcast.symm
  intro x y z h
  rcases flt_first_case_five_mod_25_aux x y z h with hx | hy | hz
  · exact Or.inl (hdvd x hx)
  · exact Or.inr (Or.inl (hdvd y hy))
  · exact Or.inr (Or.inr (hdvd z hz))

/-- Combined Kummer regularity & First-Case FLT certificate for `p = 5` linking Bernoulli
regularity (`BernoulliRegularCriterion`) with class-group regularity. -/
theorem kummer_regular_prime_five :
    IsBernoulliRegular 5 ∧ IsCyclotomicClassGroupRegular 5 ∧
      ∀ x y z : ℤ, x ^ 5 + y ^ 5 + z ^ 5 = 0 → (5 : ℤ) ∣ x * y * z :=
  ⟨isBernoulliRegular_5.1, classNumber_cyclotomic_five.2, flt_first_case_five⟩

/-- Combined Kummer regularity & First-Case FLT certificate for `p = 7` linking Bernoulli
regularity (`BernoulliRegularCriterion`) with class-group regularity. -/
theorem kummer_regular_prime_seven :
    IsBernoulliRegular 7 ∧ IsCyclotomicClassGroupRegular 7 ∧
      ∀ x y z : ℤ, x ^ 7 + y ^ 7 + z ^ 7 = 0 → (7 : ℤ) ∣ x * y * z :=
  ⟨isBernoulliRegular_7.1, classNumber_cyclotomic_seven.2, flt_first_case_seven⟩

/-- **Sharpness of `p ≥ 5` (`p = 3` boundary)**: `p = 3` is both Bernoulli-regular and
class-group-regular (`h_3 = 1`), yet `x = y = z = 1` solves `x^3 + y^3 + z^3 = 0` in `(ZMod 3)ˣ`
because `3 * x ≡ 0 (mod 3)` does not contradict `3 ∤ x`. -/
theorem sharp_boundary_prime_three :
    IsBernoulliRegular 3 ∧ IsCyclotomicClassGroupRegular 3 ∧
      ∃ x y z : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 3 + y ^ 3 + z ^ 3 = 0 :=
  ⟨isBernoulliRegular_3.1, classNumber_cyclotomic_three.2, 1, 1, 1, by decide⟩

/-- **Sharpness of `p ∤ x y z` (coprimality failure when `p ∣ x + y`)**: whenever `p ∣ x + y`,
every pair of cyclotomic ideals `(x + ζ_p^i y)` and `(x + ζ_p^j y)` is contained in `(1 - ζ_p)`
and therefore fails to be coprime. -/
theorem not_isCoprime_span_add_zeta_pow_of_prime_dvd_add {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {x y : ℤ} (hdvd : (p : ℤ) ∣ x + y) (i j : ℕ) :
    ¬ IsCoprime (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)} : Set (𝓞 K)))
      (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ j * (y : 𝓞 K)} : Set (𝓞 K))) := by
  let lam : Ideal (𝓞 K) := Ideal.span ({1 - hζ.toInteger} : Set (𝓞 K))
  have hmem : ∀ k : ℕ, (x : 𝓞 K) + hζ.toInteger ^ k * (y : 𝓞 K) ∈ lam := fun k => by
    have hxy : ((x + y : ℤ) : 𝓞 K) ∈ lam :=
      Ideal.mem_span_singleton.mpr ((one_sub_toInteger_dvd_intCast_iff hζ).mpr hdvd)
    have hpow : (hζ.toInteger ^ k - 1) * (y : 𝓞 K) ∈ lam := by
      rw [show lam = Ideal.span ({hζ.toInteger - 1} : Set (𝓞 K)) from
        span_one_sub_toInteger_eq_span_sub_one hζ, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_left (sub_one_dvd_pow_sub_one hζ.toInteger k) _
    have hsum := lam.add_mem hxy hpow
    convert hsum using 1; push_cast; ring
  intro hcop
  have hle : Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ i * (y : 𝓞 K)} : Set (𝓞 K)) ⊔
      Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ j * (y : 𝓞 K)} : Set (𝓞 K)) ≤ lam :=
    sup_le ((Ideal.span_singleton_le_iff_mem lam).mpr (hmem i))
      ((Ideal.span_singleton_le_iff_mem lam).mpr (hmem j))
  rw [Ideal.isCoprime_iff_sup_eq.mp hcop] at hle
  exact (isPrime_span_one_sub_toInteger hζ).ne_top (top_le_iff.mp hle)

/-- Concrete witness showing `p ∤ x y z` cannot be omitted from pairwise coprimality: for any prime
`p`, `x = 1` and `y = p - 1` satisfy `IsCoprime x y` and `p ∣ x + y`, yet `(x + ζ_p y)` and
`(x + ζ_p^2 y)` are not coprime in `𝓞 K`. -/
theorem coprimality_counterexample_prime_dvd {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∃ x y : ℤ, IsCoprime x y ∧ (p : ℤ) ∣ x + y ∧
      ¬ IsCoprime (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ 1 * (y : 𝓞 K)} : Set (𝓞 K)))
        (Ideal.span ({(x : 𝓞 K) + hζ.toInteger ^ 2 * (y : 𝓞 K)} : Set (𝓞 K))) :=
  ⟨1, (p : ℤ) - 1, isCoprime_one_left, ⟨1, by ring⟩,
    not_isCoprime_span_add_zeta_pow_of_prime_dvd_add hζ ⟨1, by ring⟩ 1 2⟩

end ConcreteSpecializations

end PaperLib.NumberTheory.Cyclotomic.KummerRegularPrime
