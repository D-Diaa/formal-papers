/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Polynomial.IntValuedIrreducibility.IntValuedBasis
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.ValuationRing

import PaperLib.RingTheory.Pruefer.BezoutDistributive.PrueferChineseFlatness
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Prüfer Domain Structure, Skolem Property, and Two-Generator Ideals of `Int(ℤ)`

This module establishes the ideal-theoretic structure of the ring `Int(ℤ)` of integer-valued
rational polynomials (`PaperLib.NumberTheory.Polynomial.intValuedSubring` from
`PaperLib.NumberTheory.Polynomial.IntValuedIrreducibility.IntValuedBasis`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): inductive `p`-adic indicator polynomials,
Prüfer invertibility and its canonical equivalent consequences (integral closure, ideal lattice
distributivity, Chinese remainder theorem, valuation-ring localizations, and ideal flatness),
Schur's prime-divisor lemma, the Skolem property, and the Gilmer–Smith two-generator theorem.

## Main results

* `PaperLib.NumberTheory.Polynomial.exists_intValued_primePow_indicator`: inductive construction of
  `p`-adic indicator polynomials modulo `p^N` on `c + p^k ℤ`.
* `PaperLib.NumberTheory.Polynomial.intValuedSubring_prufer_fg_isUnit`: every nonzero finitely
  generated ideal of `intValuedSubring` is invertible as a fractional ideal in `RatFunc ℚ`.
* `PaperLib.NumberTheory.Polynomial.intValuedSubring_isIntegrallyClosed`: `intValuedSubring` is
  integrally closed in its field of fractions.
* `PaperLib.NumberTheory.Polynomial.intValuedSubring_ideal_inf_sup_distrib`: the ideal lattice of
  `intValuedSubring` is distributive (`I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K)`).
* `PaperLib.NumberTheory.Polynomial.intValuedSubring_chineseRemainder`: finite Chinese remainder
  theorem for pairwise-compatible ideals of `intValuedSubring`.
* `PaperLib.NumberTheory.Polynomial.intValuedSubring_localization_valuationRing`: every prime
  localization of `intValuedSubring` is a valuation ring.
* `PaperLib.NumberTheory.Polynomial.intValuedSubring_flat_ideal`: every ideal of `intValuedSubring`
  is a flat module.
* `PaperLib.NumberTheory.Polynomial.schur_exists_prime_gt_dvd_eval`: Schur's theorem on arbitrarily
  large prime divisors of values of nonconstant integer polynomials.
* `PaperLib.NumberTheory.Polynomial.intValuedSubring_skolem`: Skolem's theorem that finite families
  generating `ℤ` pointwise generate the unit ideal in `intValuedSubring`.
* `PaperLib.NumberTheory.Polynomial.intValuedSubring_two_generated`: the Gilmer–Smith theorem that
  every finitely generated ideal of `intValuedSubring` is `2`-generated.

## Implementation notes

Two-generator fractional-ideal invertibility is proved directly in `RatFunc ℚ` via `p`-adic
indicator patching and transported to `FractionRing intValuedSubring` via
`FractionalIdeal.canonicalEquiv` and `isFractionRing_intValuedSubring`. The remaining Prüfer
domain characterizations (integral closure, ideal lattice distributivity, Chinese remainder theorem,
valuation-ring prime localizations, and ideal flatness) then follow from the general Prüfer module
`PaperLib.RingTheory.Pruefer.BezoutDistributive.PrueferChineseFlatness`.

## References

* [J. Elliott, *Binomial rings, integer-valued polynomials, and λ-rings*][elliott2006binomial]
  (2006), Journal of Pure and Applied Algebra 207(1), 165--185, doi:10.1016/j.jpaa.2005.09.003.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Sections 7, 10--11, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Elements of
  Mathematics, Ch. V--VII, ISBN 3-540-19371-5.
* [K. Ireland and M. Rosen, *A classical introduction to modern number theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Ch. 3--4, doi:10.1007/978-1-4757-2103-4, ISBN
  0-387-97329-X.

## Tags

integer-valued polynomials, Prüfer domain, Skolem property, Schur's lemma, two-generated ideals
-/

public section

open Polynomial
open scoped BigOperators Nat

namespace PaperLib.NumberTheory.Polynomial

section IntValuedPrufer

/-! ### Section 1: Arithmetic helpers and local `p`-adic indicator polynomials -/

private lemma eval_modEq_of_modEq (p : ℤ[X]) {a b m : ℤ} (h : a ≡ b [ZMOD m]) :
    p.eval a ≡ p.eval b [ZMOD m] :=
  Int.modEq_iff_dvd.mpr ((Int.modEq_iff_dvd.mp h).trans (p.sub_dvd_eval_sub b a))

private lemma pow_padicValNat_dvd_self {p m : ℕ} : p ^ padicValNat p m ∣ m :=
  Nat.padicValNat_def ▸ pow_multiplicity_dvd p m

private lemma not_pow_succ_padicValNat_dvd {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    ¬ (p ^ (padicValNat p m + 1) ∣ m) :=
  fun h ↦ absurd
    ((Nat.pow_dvd_iff_le_multiplicity hp.ne_one hm).mp (Nat.padicValNat_def ▸ h))
    (Nat.not_succ_le_self _)

private lemma one_le_padicValNat_of_mem_primeFactors {m p : ℕ} (hm : 0 < m)
    (hp : p ∈ m.primeFactors) : 1 ≤ padicValNat p m := by
  rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity
    (Nat.prime_of_mem_primeFactors hp).ne_one hm.ne', pow_one]
  exact Nat.dvd_of_mem_primeFactors hp

private theorem residue_mod_props {p k : ℕ} (hp : p.Prime) (n : ℤ) :
    let c₀ := (n % (p : ℤ) ^ k).toNat
    (c₀ : ℤ) = n % (p : ℤ) ^ k ∧ c₀ < p ^ k ∧ (p : ℤ) ^ k ∣ n - (c₀ : ℤ) ∧
    ∀ c < p ^ k, c ≠ c₀ → ¬ ((p : ℤ) ^ k ∣ n - (c : ℤ)) := by
  intro c₀
  have hpos : (0 : ℤ) < (p : ℤ) ^ k := by
    have := hp.pos
    positivity
  have heq : (c₀ : ℤ) = n % (p : ℤ) ^ k :=
    Int.toNat_of_nonneg (Int.emod_nonneg n hpos.ne')
  have hlt : c₀ < p ^ k := by
    exact_mod_cast (heq ▸ Int.emod_lt_of_pos n hpos)
  have hdvd : (p : ℤ) ^ k ∣ n - (c₀ : ℤ) := by
    rw [heq]
    exact ⟨n / (p : ℤ) ^ k, by linarith [Int.mul_ediv_add_emod n ((p : ℤ) ^ k)]⟩
  refine ⟨heq, hlt, hdvd, fun c hclt hne hd ↦ hne ?_⟩
  have hm : (c : ℤ) % (p : ℤ) ^ k = (c₀ : ℤ) % (p : ℤ) ^ k :=
    Int.modEq_iff_dvd.mpr (by simpa using dvd_sub hd hdvd)
  rw [Int.emod_eq_of_lt (Nat.cast_nonneg c) (by exact_mod_cast hclt),
    Int.emod_eq_of_lt (Nat.cast_nonneg c₀) (by exact_mod_cast hlt)] at hm
  exact Int.ofNat.inj hm

private theorem dvd_pow_of_primeFactors_dvd {m k : ℕ} (hm : 0 < m) {a : ℤ}
    (h : ∀ p ∈ m.primeFactors, (p : ℤ) ^ (k * padicValNat p m) ∣ a) :
    (m : ℤ) ^ k ∣ a := by
  have hnat : m = ∏ p ∈ m.primeFactors, p ^ padicValNat p m := by
    have h0 := (Nat.prod_factorization_pow_eq_self hm.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at h0
    exact h0.trans (Finset.prod_congr rfl fun p hp ↦ by
      rw [Nat.factorization_def m (Nat.prime_of_mem_primeFactors hp), Nat.padicValNat_def])
  have hfac : (m : ℤ) ^ k = ∏ p ∈ m.primeFactors, (p : ℤ) ^ (k * padicValNat p m) := by
    have : (m : ℤ) ^ k = (∏ p ∈ m.primeFactors, (p : ℤ) ^ padicValNat p m) ^ k := by
      exact_mod_cast congr_arg (· ^ k) hnat
    rw [this, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm]
  rw [hfac]
  exact Finset.prod_dvd_of_coprime (fun p hp q hq hpq ↦ by
    have hcop : Nat.Coprime (p ^ (k * padicValNat p m)) (q ^ (k * padicValNat q m)) :=
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    simpa [Function.onFun] using (Nat.isCoprime_iff_coprime.mpr hcop)) h

private theorem crt_weight_props {m k : ℕ} (hm : 0 < m) (hk : k = 1 ∨ k = 2)
    {p : ℕ} (hp : p ∈ m.primeFactors) :
    let w := fun q ↦ (m / q ^ padicValNat q m) ^ (q ^ (k * padicValNat q m)).totient
    ((w p : ℤ) ≡ 1 [ZMOD (p : ℤ) ^ (k * padicValNat p m)]) ∧
    ∀ q ∈ m.primeFactors, q ≠ p → (p : ℤ) ^ (k * padicValNat p m) ∣ (w q : ℤ) := by
  intro w
  have hprime := Nat.prime_of_mem_primeFactors hp
  let e := padicValNat p m
  have hpe_dvd : p ^ e ∣ m := pow_padicValNat_dvd_self
  constructor
  · have hnd : ¬ (p ∣ m / p ^ e) := fun ⟨r, hr⟩ ↦ by
      have hm1 : m = p ^ (e + 1) * r := by
        rw [← Nat.mul_div_cancel' hpe_dvd, hr, pow_succ]
        ring
      exact not_pow_succ_padicValNat_dvd hprime hm.ne' ⟨r, hm1⟩
    exact_mod_cast
      Nat.ModEq.pow_totient (((hprime.coprime_iff_not_dvd.mpr hnd).symm).pow_right _)
  · intro q hq hqp
    have hprime' := Nat.prime_of_mem_primeFactors hq
    have hqe_pos := one_le_padicValNat_of_mem_primeFactors hm hq
    have hcop : Nat.Coprime (p ^ e) (q ^ padicValNat q m) :=
      ((Nat.coprime_primes hprime hprime').mpr (Ne.symm hqp)).pow _ _
    have hpe_div : p ^ e ∣ m / q ^ padicValNat q m := hcop.dvd_of_dvd_mul_right
      ((Nat.div_mul_cancel pow_padicValNat_dvd_self).symm ▸ hpe_dvd)
    have htot : k ≤ (q ^ (k * padicValNat q m)).totient := by
      rcases hk with rfl | rfl
      · exact Nat.totient_pos.mpr (pow_pos hprime'.pos _)
      · rw [Nat.totient_prime_pow hprime' (by omega)]
        have h1 := le_trans hprime'.two_le
          (Nat.le_self_pow (by omega : 2 * padicValNat q m - 1 ≠ 0) q)
        have h2 : 1 ≤ q - 1 := Nat.sub_pos_of_lt hprime'.one_lt
        nlinarith
    exact_mod_cast (show p ^ (k * e) ∣ w q from by
      rw [mul_comm k e, pow_mul]
      exact (pow_dvd_pow_of_dvd hpe_div k).trans (pow_dvd_pow _ htot))

/-- Inductive `p`-adic indicator lemma in `intValuedSubring`: for every prime `p`, `k : ℕ`,
`N ≥ 1`, and residue `c : ℤ`, there exists `δ ∈ intValuedSubring` congruent to `1` mod `p^N`
on `c + p^k ℤ` and congruent to `0` mod `p^N` outside `c + p^k ℤ`. -/
theorem exists_intValued_primePow_indicator {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∀ {N : ℕ}, 1 ≤ N → ∀ c : ℤ, ∃ δ : intValuedSubring, ∀ n : ℤ,
      ((p : ℤ) ^ k ∣ n - c → intValuedEval n δ ≡ 1 [ZMOD (p : ℤ) ^ N]) ∧
      (¬ ((p : ℤ) ^ k ∣ n - c) → intValuedEval n δ ≡ 0 [ZMOD (p : ℤ) ^ N]) := by
  induction k with
  | zero =>
    intro N _ c
    exact ⟨1, fun _ ↦ ⟨fun _ ↦ by simp [Int.ModEq.refl], fun h ↦ (h (by simp)).elim⟩⟩
  | succ k ih =>
    intro N hN c
    -- Step 1: Apply IH at precision `k + N` and form `g = δ_k * (X - c) / p^k` in `Int(ℤ)`.
    obtain ⟨δk, hδk⟩ := ih (show 1 ≤ k + N by omega) c
    have hpk_ne : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    let gPoly : ℚ[X] := C ((p : ℚ) ^ k)⁻¹ * ((δk : ℚ[X]) * (X - C (c : ℚ)))
    have hg_mem : gPoly ∈ intValuedSubring := mem_intValuedSubring_iff.mpr fun n ↦ by
      have hdiv : (p : ℤ) ^ k ∣ intValuedEval n δk * (n - c) := by
        by_cases hkn : (p : ℤ) ^ k ∣ n - c
        · exact dvd_mul_of_dvd_right hkn _
        · exact dvd_mul_of_dvd_left ((pow_dvd_pow (p : ℤ) (Nat.le_add_right k N)).trans
            (Int.modEq_zero_iff_dvd.mp ((hδk n).2 hkn))) _
      obtain ⟨q, hq⟩ := hdiv
      refine ⟨q, ?_⟩
      simp only [gPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, ← intCast_intValuedEval]
      rw [show (intValuedEval n δk : ℚ) * ((n : ℚ) - (c : ℚ)) = ((p : ℚ) ^ k) * (q : ℚ) by
        exact_mod_cast hq, inv_mul_cancel_left₀ hpk_ne]
    let g : intValuedSubring := ⟨gPoly, hg_mem⟩
    have hg_eval : ∀ n : ℤ, (p : ℤ) ^ k * intValuedEval n g = intValuedEval n δk * (n - c) :=
      fun n ↦ Int.cast_injective (α := ℚ) (by
        push_cast
        rw [intCast_intValuedEval]
        change ((p : ℚ) ^ k) * gPoly.eval (n : ℚ) = _
        simp only [gPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X, ← intCast_intValuedEval]
        rw [← mul_assoc, mul_inv_cancel₀ hpk_ne, one_mul])
    -- Step 2: Amplify modulo `p^N` via `h = 1 - g^(p - 1)` and `H = 1 - (1 - h^N)^N`.
    let h : intValuedSubring := 1 - g ^ (p - 1)
    let H : intValuedSubring := 1 - (1 - h ^ N) ^ N
    refine ⟨δk * H, fun n ↦ ?_⟩
    have hpow_le : (p : ℤ) ^ N ∣ (p : ℤ) ^ (k + N) := pow_dvd_pow (p : ℤ) (Nat.le_add_left N k)
    have hpk_z_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hH1 : intValuedEval n h ≡ 1 [ZMOD (p : ℤ)] →
        intValuedEval n H ≡ 1 [ZMOD (p : ℤ) ^ N] := fun hh1 ↦ by
      have h0 : (1 - intValuedEval n h ^ N) ^ N ≡ 0 [ZMOD (p : ℤ) ^ N] :=
        Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd
          (Int.modEq_iff_dvd.mp (by simpa using hh1.pow N)) N)
      simpa [H, map_sub, map_one, map_pow] using (Int.ModEq.refl (1 : ℤ)).sub h0
    have hH0 : intValuedEval n h ≡ 0 [ZMOD (p : ℤ)] →
        intValuedEval n H ≡ 0 [ZMOD (p : ℤ) ^ N] := fun hh0 ↦ by
      have h0 : intValuedEval n h ^ N ≡ 0 [ZMOD (p : ℤ) ^ N] :=
        Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (Int.modEq_zero_iff_dvd.mp hh0) N)
      have h1N : (1 - intValuedEval n h ^ N) ^ N ≡ 1 [ZMOD (p : ℤ) ^ N] := by
        simpa using ((Int.ModEq.refl (1 : ℤ)).sub h0).pow N
      simpa [H, map_sub, map_one, map_pow] using (Int.ModEq.refl (1 : ℤ)).sub h1N
    -- Step 3: Verify congruence modulo `p^N` across the three coset cases.
    constructor
    · intro ⟨q, hq⟩
      have hgn : intValuedEval n g = intValuedEval n δk * ((p : ℤ) * q) :=
        mul_left_cancel₀ hpk_z_ne (by rw [hg_eval n, hq, pow_succ]; ring)
      have hpgpow : (p : ℤ) ∣ intValuedEval n g ^ (p - 1) :=
        dvd_trans ⟨intValuedEval n δk * q, by rw [hgn]; ring⟩
          (dvd_pow_self _ (Nat.sub_pos_of_lt hp.one_lt).ne')
      have hh1 : intValuedEval n h ≡ 1 [ZMOD (p : ℤ)] := by
        simpa [h, map_sub, map_one, map_pow] using
          (Int.ModEq.refl (1 : ℤ)).sub (Int.modEq_zero_iff_dvd.mpr hpgpow)
      simpa [map_mul] using
        (((hδk n).1 ((pow_dvd_pow (p : ℤ) (Nat.le_succ k)).trans ⟨q, hq⟩)).of_dvd hpow_le).mul
          (hH1 hh1)
    · intro hnot
      by_cases hkn : (p : ℤ) ^ k ∣ n - c
      · obtain ⟨q, hq⟩ := hkn
        have hnpq : ¬ ((p : ℤ) ∣ q) := fun ⟨r, hr⟩ ↦ hnot ⟨r, by rw [hq, hr, pow_succ]; ring⟩
        have hgn : intValuedEval n g = intValuedEval n δk * q :=
          mul_left_cancel₀ hpk_z_ne (by rw [hg_eval n, hq]; ring)
        have hgnq : intValuedEval n g ≡ q [ZMOD (p : ℤ)] := by
          rw [hgn]
          simpa using (((hδk n).1 ⟨q, hq⟩).of_dvd
            (by simpa using pow_dvd_pow (p : ℤ) (show 1 ≤ k + N by omega))).mul_right q
        have hngp : ¬ ((p : ℤ) ∣ intValuedEval n g) := fun hpg ↦
          hnpq (Int.modEq_zero_iff_dvd.mp (hgnq.symm.trans (Int.modEq_zero_iff_dvd.mpr hpg)))
        have : Fact p.Prime := ⟨hp⟩
        have hfermat : intValuedEval n g ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          push_cast
          exact ZMod.pow_card_sub_one_eq_one fun hz ↦
            hngp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
        have hh0 : intValuedEval n h ≡ 0 [ZMOD (p : ℤ)] := by
          simpa [h, map_sub, map_one, map_pow] using (Int.ModEq.refl (1 : ℤ)).sub hfermat
        simpa [map_mul] using (Int.ModEq.refl (intValuedEval n δk)).mul (hH0 hh0)
      · simpa [map_mul] using (((hδk n).2 hkn).of_dvd hpow_le).mul (Int.ModEq.refl _)

private theorem exists_intValued_piecewise_mod {p k N : ℕ} (hp : p.Prime) (hN : 1 ≤ N)
    (F : ℕ → intValuedSubring) :
    ∃ G ∈ Ideal.span (Set.range F), ∀ n : ℤ,
      intValuedEval n G ≡ intValuedEval n (F (n % (p : ℤ) ^ k).toNat) [ZMOD (p : ℤ) ^ N] := by
  choose δ hδ using fun c : ℕ ↦ exists_intValued_primePow_indicator hp k hN (c : ℤ)
  refine ⟨∑ c ∈ Finset.range (p ^ k), δ c * F c,
    Ideal.sum_mem _ fun c _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, rfl⟩), fun n ↦ ?_⟩
  obtain ⟨_, hc₀_lt, hc₀_dvd, hc₀_ne⟩ := residue_mod_props (k := k) hp n
  let c₀ := (n % (p : ℤ) ^ k).toNat
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hc₀_lt)]
  have h0 : intValuedEval n (δ c₀ * F c₀) ≡ intValuedEval n (F c₀) [ZMOD (p : ℤ) ^ N] := by
    rw [map_mul]
    simpa using ((hδ c₀ n).1 hc₀_dvd).mul_right _
  have hrest : (p : ℤ) ^ N ∣
      ∑ c ∈ (Finset.range (p ^ k)).erase c₀, intValuedEval n (δ c * F c) :=
    Finset.dvd_sum fun c hc ↦ by
      rw [map_mul]
      exact dvd_mul_of_dvd_left (Int.modEq_zero_iff_dvd.mp ((hδ c n).2
        (hc₀_ne c (Finset.mem_range.mp (Finset.mem_of_mem_erase hc))
          (Finset.ne_of_mem_erase hc)))) _
  simpa using h0.add (Int.modEq_zero_iff_dvd.mpr hrest)

private theorem exists_intValued_crt {m k : ℕ} (hm : 0 < m) (hk : k = 1 ∨ k = 2)
    (G : (p : ℕ) → p ∈ m.primeFactors → intValuedSubring) :
    ∃ H ∈ Ideal.span (Set.range fun p : {q // q ∈ m.primeFactors} ↦ G p.1 p.2),
      ∀ (p : ℕ) (hp : p ∈ m.primeFactors) (n : ℤ),
        intValuedEval n H ≡ intValuedEval n (G p hp) [ZMOD (p : ℤ) ^ (k * padicValNat p m)] := by
  let w : ℕ → ℕ := fun q ↦ (m / q ^ padicValNat q m) ^ (q ^ (k * padicValNat q m)).totient
  refine ⟨∑ q ∈ m.primeFactors.attach, (w q.1 : intValuedSubring) * G q.1 q.2,
    Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨q, rfl⟩),
    fun p hp n ↦ ?_⟩
  obtain ⟨hw1, hw0⟩ := crt_weight_props hm hk hp
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨p, hp⟩)]
  have h0 : intValuedEval n ((w p : intValuedSubring) * G p hp) ≡
      intValuedEval n (G p hp) [ZMOD (p : ℤ) ^ (k * padicValNat p m)] := by
    rw [map_mul, map_natCast]
    simpa [w] using hw1.mul_right _
  have hrest : (p : ℤ) ^ (k * padicValNat p m) ∣
      ∑ q ∈ m.primeFactors.attach.erase ⟨p, hp⟩,
        intValuedEval n ((w q.1 : intValuedSubring) * G q.1 q.2) :=
    Finset.dvd_sum fun q hq ↦ by
      rw [map_mul, map_natCast]
      exact dvd_mul_of_dvd_left
        (hw0 q.1 q.2 (fun h ↦ Finset.ne_of_mem_erase hq (Subtype.ext h))) _
  simpa using h0.add (Int.modEq_zero_iff_dvd.mpr hrest)

/-! ### Section 2: Prüfer domain property and structural consequences -/

private theorem exists_int_bezout_factorization {s : Finset intValuedSubring}
    (hne : ∃ f ∈ s, f ≠ 0) :
    ∃ (h : ℚ[X]) (m : ℕ) (g A : intValuedSubring → ℤ[X]),
      h ≠ 0 ∧ 0 < m ∧ (∀ f ∈ s, (f : ℚ[X]) = h * (g f).map (Int.castRingHom ℚ)) ∧
      ∑ f ∈ s, A f * g f = C (m : ℤ) := by
  classical
  let sQ : Finset ℚ[X] := s.image Subtype.val
  let IQ : Ideal ℚ[X] := Ideal.span (sQ : Set ℚ[X])
  let h₀ : ℚ[X] := Submodule.IsPrincipal.generator IQ
  have hgen : IQ = Ideal.span {h₀} := (Submodule.IsPrincipal.span_singleton_generator IQ).symm
  obtain ⟨f₀, hf₀s, hf₀ne⟩ := hne
  have hh₀ne : h₀ ≠ 0 := fun h0 ↦ by
    have hmem : (f₀ : ℚ[X]) ∈ Ideal.span {h₀} := by
      rw [← hgen]
      exact Ideal.subset_span (Finset.mem_image_of_mem _ hf₀s)
    rw [h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    exact hf₀ne (Subtype.ext hmem)
  choose q hq using fun f (hf : f ∈ s) ↦
    Ideal.mem_span_singleton.mp (show (f : ℚ[X]) ∈ Ideal.span {h₀} by
      rw [← hgen]
      exact Ideal.subset_span (Finset.mem_image_of_mem _ hf))
  obtain ⟨D, hD, hclearD⟩ :=
    exists_pos_clear_denom_finset s (fun f ↦ if hf : f ∈ s then q f hf else 0)
  choose g hg using fun f (hf : f ∈ s) ↦ hclearD f hf
  let gFun : intValuedSubring → ℤ[X] := fun f ↦ if hf : f ∈ s then g f hf else 0
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  let h : ℚ[X] := C (D : ℚ)⁻¹ * h₀
  have hhne : h ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hDne)) hh₀ne
  have hfac : ∀ f ∈ s, (f : ℚ[X]) = h * (gFun f).map (Int.castRingHom ℚ) := fun f hf ↦ by
    have hgf := hg f hf
    simp only [hf, ↓reduceDIte] at hgf
    simp only [gFun, hf, ↓reduceDIte, h, ← hgf]
    rw [mul_comm (C (D : ℚ)⁻¹) h₀, mul_assoc, ← mul_assoc (C (D : ℚ)⁻¹),
      ← map_mul, inv_mul_cancel₀ hDne, map_one, one_mul, hq f hf]
  obtain ⟨c₀, _, hc₀⟩ := Submodule.mem_span_finset.mp (show h₀ ∈ Submodule.span ℚ[X] (sQ : Set ℚ[X])
    by change h₀ ∈ IQ; rw [hgen]; exact Ideal.subset_span rfl)
  have hsumQ : ∑ f ∈ s, c₀ (f : ℚ[X]) * (f : ℚ[X]) = h₀ := by
    simpa [sQ, Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab), smul_eq_mul] using hc₀
  have hsumD : ∑ f ∈ s, c₀ (f : ℚ[X]) * (gFun f).map (Int.castRingHom ℚ) = C (D : ℚ) := by
    apply mul_left_cancel₀ hhne
    rw [Finset.mul_sum]
    have h1 : ∑ f ∈ s, h * (c₀ (f : ℚ[X]) * (gFun f).map (Int.castRingHom ℚ)) = h₀ := by
      rw [← hsumQ]
      exact Finset.sum_congr rfl fun f hf ↦ by rw [hfac f hf]; ring
    rw [h1]
    simp only [h]
    rw [mul_comm (C (D : ℚ)⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ hDne, map_one, mul_one]
  obtain ⟨E, hE, hclearE⟩ := exists_pos_clear_denom_finset s (fun f ↦ c₀ (f : ℚ[X]))
  choose A hA using fun f (hf : f ∈ s) ↦ hclearE f hf
  let AFun : intValuedSubring → ℤ[X] := fun f ↦ if hf : f ∈ s then A f hf else 0
  refine ⟨h, E * D, gFun, AFun, hhne, Nat.mul_pos hE hD, hfac, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_sum, Polynomial.map_C]
  simp only [Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul, map_mul]
  rw [← hsumD, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f hf ↦ by
    simp only [AFun, hf, ↓reduceDIte, Polynomial.map_mul, ← hA f hf]
    ring

private abbrev pruferDiv (d m qz a b x y : ℤ) : Prop :=
  d ∣ (m * a + qz * y) * x ∧ d ∣ (m * a + qz * y) * y ∧
  d ∣ (m * b - qz * x) * x ∧ d ∣ (m * b - qz * x) * y

private theorem prufer_local_step {m p : ℕ} (hm : 0 < m) (hp : p ∈ m.primeFactors) (c : ℕ)
    {P Q F G : ℤ[X]} (hPQ : ∀ n, P.eval n * F.eval n + Q.eval n * G.eval n = (m : ℤ))
    (hFne : F.eval (c : ℤ) ≠ 0) (hjle : padicValInt p (F.eval (c : ℤ)) ≤ padicValNat p m)
    (hjG : (p : ℤ) ^ padicValInt p (F.eval (c : ℤ)) ∣ G.eval (c : ℤ)) :
    ∃ qz : ℤ, ∀ n : ℤ, (p : ℤ) ^ (2 * padicValNat p m) ∣ n - (c : ℤ) →
      pruferDiv ((p : ℤ) ^ (2 * padicValNat p m)) m qz
        (P.eval n) (Q.eval n) (F.eval n) (G.eval n) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hprime⟩
  let e := padicValNat p m
  let j := padicValInt p (F.eval (c : ℤ))
  have he1 : 1 ≤ e := one_le_padicValNat_of_mem_primeFactors hm hp
  have hpe_m : (p : ℤ) ^ e ∣ (m : ℤ) := by exact_mod_cast (pow_padicValNat_dvd_self : p ^ e ∣ m)
  have h2e_eq : (p : ℤ) ^ (2 * e) = (p : ℤ) ^ e * (p : ℤ) ^ e := by rw [← pow_add, two_mul]
  -- Step 1: Invert `F(c) / p^j` modulo `p^e` and build the local correction parameter `qz`.
  have hjF : (p : ℤ) ^ j ∣ F.eval (c : ℤ) := padicValInt_dvd _
  have hnd : ¬ ((p : ℤ) ∣ F.eval (c : ℤ) / (p : ℤ) ^ j) := fun ⟨r, hr⟩ ↦ by
    have hd : (p : ℤ) ^ (j + 1) ∣ F.eval (c : ℤ) :=
      ⟨r, by rw [← Int.mul_ediv_cancel' hjF, hr, pow_succ]; ring⟩
    rcases (padicValInt_dvd_iff (j + 1) (F.eval (c : ℤ))).mp hd with h0 | hle
    · exact hFne h0
    · omega
  obtain ⟨x, y, hxy⟩ := ((Nat.prime_iff_prime_int.mp hprime).coprime_iff_not_dvd.mpr hnd).pow_left
    (m := e)
  let t := Q.eval (c : ℤ) * y
  have ht : t * (F.eval (c : ℤ) / (p : ℤ) ^ j) ≡ Q.eval (c : ℤ) [ZMOD (p : ℤ) ^ e] :=
    Int.modEq_iff_dvd.mpr ⟨Q.eval (c : ℤ) * x, by linarith [congr_arg (Q.eval (c : ℤ) * ·) hxy]⟩
  have hm_split : ((m / p ^ j : ℕ) : ℤ) * (p : ℤ) ^ j = (m : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel
      ((pow_dvd_pow p hjle).trans pow_padicValNat_dvd_self)
  refine ⟨((m / p ^ j : ℕ) : ℤ) * t, fun n hnc_dvd ↦ ?_⟩
  -- Step 2: Lift `p^j`-divisibility and unit ratio `u = F(n) / p^j` across `n ≡ c (mod p^(2e))`.
  have hnc : n ≡ (c : ℤ) [ZMOD (p : ℤ) ^ (2 * e)] :=
    Int.modEq_iff_dvd.mpr (by simpa using hnc_dvd.neg_right)
  have hjF_n : (p : ℤ) ^ j ∣ F.eval n := Int.modEq_zero_iff_dvd.mp
    (((eval_modEq_of_modEq F hnc).of_dvd (pow_dvd_pow (p : ℤ) (by omega))).trans
      (Int.modEq_zero_iff_dvd.mpr hjF))
  have hjG_n : (p : ℤ) ^ j ∣ G.eval n := Int.modEq_zero_iff_dvd.mp
    (((eval_modEq_of_modEq G hnc).of_dvd (pow_dvd_pow (p : ℤ) (by omega))).trans
      (Int.modEq_zero_iff_dvd.mpr hjG))
  let u := F.eval n / (p : ℤ) ^ j
  have hF_eq : F.eval n = (p : ℤ) ^ j * u := (Int.mul_ediv_cancel' hjF_n).symm
  have hqmod : u ≡ F.eval (c : ℤ) / (p : ℤ) ^ j [ZMOD (p : ℤ) ^ e] := by
    obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp (eval_modEq_of_modEq F hnc)
    have hdiv : (p : ℤ) ^ j * (F.eval (c : ℤ) / (p : ℤ) ^ j - u) =
        (p : ℤ) ^ j * ((p : ℤ) ^ (2 * e - j) * r) := by
      rw [mul_sub, Int.mul_ediv_cancel' hjF, ← hF_eq, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le (by omega)]
      exact hr
    exact Int.modEq_iff_dvd.mpr ((pow_dvd_pow (p : ℤ) (by omega : e ≤ 2 * e - j)).trans
      ⟨r, mul_left_cancel₀ (pow_ne_zero _ (Int.natCast_ne_zero.mpr hprime.ne_zero)) hdiv⟩)
  -- Step 3: Deduce `p^(2e) ∣ m Q(n) - qz F(n)` and cancel via Bézout for `m P(n) + qz G(n)`.
  have hQterm : (p : ℤ) ^ (2 * e) ∣ (m : ℤ) * Q.eval n - ((m / p ^ j : ℕ) : ℤ) * t * F.eval n := by
    rw [show (m : ℤ) * Q.eval n - ((m / p ^ j : ℕ) : ℤ) * t * F.eval n =
      (m : ℤ) * (Q.eval n - t * u) by rw [hF_eq]; linear_combination -t * u * hm_split, h2e_eq]
    refine mul_dvd_mul hpe_m (Int.modEq_zero_iff_dvd.mp ?_)
    simpa using ((eval_modEq_of_modEq Q hnc).of_dvd (pow_dvd_pow (p : ℤ) (by omega))).sub
      (((Int.ModEq.refl t).mul hqmod).trans ht)
  have hPF : (p : ℤ) ^ (2 * e) ∣
      ((m : ℤ) * P.eval n + ((m / p ^ j : ℕ) : ℤ) * t * G.eval n) * F.eval n := by
    have hm2 : (p : ℤ) ^ (2 * e) ∣ (m : ℤ) ^ 2 := by
      rw [h2e_eq, sq]
      exact mul_dvd_mul hpe_m hpe_m
    have hid : ((m : ℤ) * P.eval n + ((m / p ^ j : ℕ) : ℤ) * t * G.eval n) * F.eval n +
        ((m : ℤ) * Q.eval n - ((m / p ^ j : ℕ) : ℤ) * t * F.eval n) * G.eval n = (m : ℤ) ^ 2 := by
      have := hPQ n
      nlinarith
    have := dvd_sub hm2 (dvd_mul_of_dvd_left hQterm (G.eval n))
    rw [← hid, add_sub_cancel_right] at this
    exact this
  -- Step 4: Transfer `p^(2e)` divisibility from `F(n)` to `G(n)` using `p ∤ u`.
  have hnpu : ¬ ((p : ℤ) ∣ u) := fun hpu ↦ hnd (Int.modEq_zero_iff_dvd.mp
    ((hqmod.symm.of_dvd (by simpa using pow_dvd_pow (p : ℤ) he1)).trans
      (Int.modEq_zero_iff_dvd.mpr hpu)))
  obtain ⟨wG, hwG⟩ := hjG_n
  have hPG : (p : ℤ) ^ (2 * e) ∣
      ((m : ℤ) * P.eval n + ((m / p ^ j : ℕ) : ℤ) * t * G.eval n) * G.eval n :=
    (((Nat.prime_iff_prime_int.mp hprime).coprime_iff_not_dvd.mpr
      hnpu).pow_left).dvd_of_dvd_mul_left (by
        rw [show u * (((m : ℤ) * P.eval n + ((m / p ^ j : ℕ) : ℤ) * t * G.eval n) * G.eval n) =
          wG * (((m : ℤ) * P.eval n + ((m / p ^ j : ℕ) : ℤ) * t * G.eval n) * F.eval n) by
          rw [hwG, hF_eq]; ring]
        exact dvd_mul_of_dvd_right hPF _)
  exact ⟨hPF, hPG, dvd_mul_of_dvd_left hQterm _, dvd_mul_of_dvd_left hQterm _⟩

private theorem prufer_local_pair_step {m : ℕ} (hm : 0 < m) {A B f₁ g₁ : ℤ[X]}
    (hbez_ev : ∀ n, A.eval n * f₁.eval n + B.eval n * g₁.eval n = (m : ℤ))
    {p : ℕ} (hp : p ∈ m.primeFactors) (c : ℕ) :
    ∃ qz : ℤ, ∀ n : ℤ, (p : ℤ) ^ (2 * padicValNat p m) ∣ n - (c : ℤ) →
      pruferDiv ((p : ℤ) ^ (2 * padicValNat p m)) m qz
        (A.eval n) (B.eval n) (f₁.eval n) (g₁.eval n) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  let e := padicValNat p m
  have hnb : ¬ ((p : ℤ) ^ (e + 1) ∣ f₁.eval (c : ℤ) ∧ (p : ℤ) ^ (e + 1) ∣ g₁.eval (c : ℤ)) :=
    fun ⟨h1, h2⟩ ↦ not_pow_succ_padicValNat_dvd hprime hm.ne' (Int.natCast_dvd_natCast.mp
      (hbez_ev c ▸ dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)))
  by_cases hfok : f₁.eval (c : ℤ) ≠ 0 ∧ padicValInt p (f₁.eval (c : ℤ)) ≤ e ∧
      (p : ℤ) ^ padicValInt p (f₁.eval (c : ℤ)) ∣ g₁.eval (c : ℤ)
  · exact prufer_local_step hm hp c hbez_ev hfok.1 hfok.2.1 hfok.2.2
  · have hgne : g₁.eval (c : ℤ) ≠ 0 :=
      fun hg0 ↦ hfok ⟨fun hf0 ↦ hnb ⟨by simp [hf0], by simp [hg0]⟩,
        by
          by_contra hgt
          push Not at hgt
          exact hnb ⟨(pow_dvd_pow (p : ℤ) hgt).trans (padicValInt_dvd _), by simp [hg0]⟩,
        by simp [hg0]⟩
    have hgle : padicValInt p (g₁.eval (c : ℤ)) ≤ e := by
      by_contra hgt
      push Not at hgt
      by_cases hf0 : f₁.eval (c : ℤ) = 0
      · exact hnb ⟨by simp [hf0], (pow_dvd_pow (p : ℤ) hgt).trans (padicValInt_dvd _)⟩
      · by_cases hfl : padicValInt p (f₁.eval (c : ℤ)) ≤ e
        · exact hfok ⟨hf0, hfl, (pow_dvd_pow (p : ℤ) (by omega)).trans (padicValInt_dvd _)⟩
        · exact hnb ⟨(pow_dvd_pow (p : ℤ) (by omega)).trans (padicValInt_dvd _),
            (pow_dvd_pow (p : ℤ) hgt).trans (padicValInt_dvd _)⟩
    have hgf : (p : ℤ) ^ padicValInt p (g₁.eval (c : ℤ)) ∣ f₁.eval (c : ℤ) := by
      by_cases hf0 : f₁.eval (c : ℤ) = 0
      · simp [hf0]
      · by_cases hle : padicValInt p (g₁.eval (c : ℤ)) ≤ padicValInt p (f₁.eval (c : ℤ))
        · exact (pow_dvd_pow (p : ℤ) hle).trans (padicValInt_dvd _)
        · exact (hfok ⟨hf0, by omega,
            (pow_dvd_pow (p : ℤ) (by omega)).trans (padicValInt_dvd _)⟩).elim
    obtain ⟨qz, hqz⟩ := prufer_local_step (P := B) (Q := A) hm hp c
      (fun n ↦ by linarith [hbez_ev n]) hgne hgle hgf
    refine ⟨-qz, fun n hnc ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hqz n hnc
    exact ⟨by simpa [sub_eq_add_neg] using h4, by simpa [sub_eq_add_neg] using h3,
      by simpa [sub_eq_add_neg] using h2, by simpa [sub_eq_add_neg] using h1⟩

private theorem prufer_pair_crt_lift {m : ℕ} (hm : 0 < m) {A B f₁ g₁ : ℤ[X]}
    (hbez_ev : ∀ n, A.eval n * f₁.eval n + B.eval n * g₁.eval n = (m : ℤ)) :
    ∃ Q : intValuedSubring, ∀ n : ℤ,
      pruferDiv ((m : ℤ) ^ 2) m (intValuedEval n Q)
        (A.eval n) (B.eval n) (f₁.eval n) (g₁.eval n) := by
  choose qz hqz using fun p (hp : p ∈ m.primeFactors) (c : ℕ) ↦
    prufer_local_pair_step hm hbez_ev hp c
  have hQp : ∀ (p : ℕ) (hp : p ∈ m.primeFactors), ∃ Qp : intValuedSubring, ∀ n : ℤ,
      intValuedEval n Qp ≡ qz p hp (n % (p : ℤ) ^ (2 * padicValNat p m)).toNat
        [ZMOD (p : ℤ) ^ (2 * padicValNat p m)] := fun p hp ↦ by
    have he1 := one_le_padicValNat_of_mem_primeFactors hm hp
    obtain ⟨Qp, _, hQp⟩ := exists_intValued_piecewise_mod (Nat.prime_of_mem_primeFactors hp)
      (k := 2 * padicValNat p m) (N := 2 * padicValNat p m) (by omega)
      (fun c ↦ (qz p hp c : intValuedSubring))
    exact ⟨Qp, fun n ↦ by simpa [map_intCast] using hQp n⟩
  choose Qp hQp using hQp
  obtain ⟨Q, _, hQ⟩ := exists_intValued_crt hm (Or.inr rfl) Qp
  refine ⟨Q, fun n ↦ ?_⟩
  have hstep : ∀ p ∈ m.primeFactors,
      pruferDiv ((p : ℤ) ^ (2 * padicValNat p m)) m (intValuedEval n Q)
        (A.eval n) (B.eval n) (f₁.eval n) (g₁.eval n) := fun p hp ↦ by
    let e := padicValNat p m
    let c₀ := (n % (p : ℤ) ^ (2 * e)).toNat
    obtain ⟨_, _, hc₀_dvd, _⟩ := residue_mod_props (k := 2 * e)
      (Nat.prime_of_mem_primeFactors hp) n
    have hQmod : intValuedEval n Q ≡ qz p hp c₀ [ZMOD (p : ℤ) ^ (2 * e)] :=
      (hQ p hp n).trans (hQp p hp n)
    obtain ⟨h1, h2, h3, h4⟩ := hqz p hp c₀ n hc₀_dvd
    exact ⟨Int.modEq_zero_iff_dvd.mp
        ((((Int.ModEq.refl _).add (hQmod.mul_right _)).mul_right _).trans
          (Int.modEq_zero_iff_dvd.mpr h1)),
      Int.modEq_zero_iff_dvd.mp
        ((((Int.ModEq.refl _).add (hQmod.mul_right _)).mul_right _).trans
          (Int.modEq_zero_iff_dvd.mpr h2)),
      Int.modEq_zero_iff_dvd.mp
        ((((Int.ModEq.refl _).sub (hQmod.mul_right _)).mul_right _).trans
          (Int.modEq_zero_iff_dvd.mpr h3)),
      Int.modEq_zero_iff_dvd.mp
        ((((Int.ModEq.refl _).sub (hQmod.mul_right _)).mul_right _).trans
          (Int.modEq_zero_iff_dvd.mpr h4))⟩
  exact ⟨dvd_pow_of_primeFactors_dvd hm fun p hp ↦ (hstep p hp).1,
    dvd_pow_of_primeFactors_dvd hm fun p hp ↦ (hstep p hp).2.1,
    dvd_pow_of_primeFactors_dvd hm fun p hp ↦ (hstep p hp).2.2.1,
    dvd_pow_of_primeFactors_dvd hm fun p hp ↦ (hstep p hp).2.2.2⟩

private theorem intValuedSubring_prufer_pair_isUnit (f g : intValuedSubring) (hne : f ≠ 0 ∨ g ≠ 0) :
    IsUnit (Ideal.span ({f, g} : Set intValuedSubring) :
      FractionalIdeal (nonZeroDivisors intValuedSubring) (RatFunc ℚ)) := by
  classical
  have := isFractionRing_intValuedSubring
  -- Step 1: Handle the degenerate case `f = g` (nonzero principal ideal).
  by_cases hfg_eq : f = g
  · subst hfg_eq
    have hne' : algebraMap intValuedSubring (RatFunc ℚ) f ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective intValuedSubring (RatFunc ℚ))).mpr
        (hne.elim id id)
    rw [Set.pair_eq_singleton, FractionalIdeal.coeIdeal_span_singleton]
    exact isUnit_iff_exists_inv.mpr ⟨FractionalIdeal.spanSingleton _ (algebraMap _ _ f)⁻¹, by
      rw [← map_mul, mul_inv_cancel₀ hne', map_one]⟩
  -- Step 2: Factor out a rational GCD `h` and patch local parameters via CRT into `Q ∈ Int(ℤ)`.
  obtain ⟨h, m, gf, Af, hhne, hm, hfac, hbez⟩ := exists_int_bezout_factorization (s := {f, g})
    (by rcases hne with h1 | h2 <;> [exact ⟨f, by simp, h1⟩; exact ⟨g, by simp, h2⟩])
  let f₁ := gf f
  let g₁ := gf g
  let A := Af f
  let B := Af g
  have hbez2 : A * f₁ + B * g₁ = C (m : ℤ) := by
    simpa [f₁, g₁, A, B, Finset.sum_pair hfg_eq] using hbez
  have hbez_ev : ∀ n, A.eval n * f₁.eval n + B.eval n * g₁.eval n = (m : ℤ) := fun n ↦ by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using
      congr_arg (Polynomial.eval n) hbez2
  have hffac : (f : ℚ[X]) = h * f₁.map (Int.castRingHom ℚ) := hfac f (by simp)
  have hgfac : (g : ℚ[X]) = h * g₁.map (Int.castRingHom ℚ) := hfac g (by simp)
  obtain ⟨Q, hdiv4⟩ := prufer_pair_crt_lift hm hbez_ev
  -- Step 3: Form `U, V ∈ ℚ[X]` and verify `(U f, U g, V f, V g) / (m h) ∈ Int(ℤ)`.
  let qPoly : ℚ[X] := C (m : ℚ)⁻¹ * (Q : ℚ[X])
  let U : ℚ[X] := A.map (Int.castRingHom ℚ) + qPoly * g₁.map (Int.castRingHom ℚ)
  let V : ℚ[X] := B.map (Int.castRingHom ℚ) - qPoly * f₁.map (Int.castRingHom ℚ)
  have hmne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hUV_sum : U * f₁.map (Int.castRingHom ℚ) + V * g₁.map (Int.castRingHom ℚ) = C (m : ℚ) := by
    have hm_map : (A * f₁ + B * g₁).map (Int.castRingHom ℚ) = C (m : ℚ) := by
      rw [hbez2, Polynomial.map_C]
      simp
    simp only [U, V]
    rw [← hm_map, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
    ring
  have hlift : ∀ (P Y Z : ℤ[X]) (s : ℤ),
      (∀ n, (m : ℤ) ^ 2 ∣ ((m : ℤ) * P.eval n + s * intValuedEval n Q * Y.eval n) * Z.eval n) →
      C (m : ℚ)⁻¹ *
        ((P.map (Int.castRingHom ℚ) + C (s : ℚ) * (qPoly * Y.map (Int.castRingHom ℚ))) *
          Z.map (Int.castRingHom ℚ)) ∈ intValuedSubring := fun P Y Z s hdiv ↦
    mem_intValuedSubring_iff.mpr fun n ↦ by
      obtain ⟨r, hr⟩ := hdiv n
      refine ⟨r, ?_⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, eval_map_intCast,
        qPoly, ← intCast_intValuedEval]
      exact mul_left_cancel₀ (mul_ne_zero hmne hmne) (by
        have hr' : ((m : ℚ) * ((P.eval n : ℤ) : ℚ) +
            (s : ℚ) * (intValuedEval n Q : ℚ) * ((Y.eval n : ℤ) : ℚ)) *
            ((Z.eval n : ℤ) : ℚ) = (m : ℚ) ^ 2 * (r : ℚ) := by exact_mod_cast hr
        calc ((m : ℚ) * (m : ℚ)) * ((m : ℚ)⁻¹ * ((((P.eval n : ℤ) : ℚ) +
              (s : ℚ) * ((m : ℚ)⁻¹ * (intValuedEval n Q : ℚ) * ((Y.eval n : ℤ) : ℚ))) *
              ((Z.eval n : ℤ) : ℚ)))
            = ((m : ℚ) * ((P.eval n : ℤ) : ℚ) +
                (s : ℚ) * (intValuedEval n Q : ℚ) * ((Y.eval n : ℤ) : ℚ)) *
                ((Z.eval n : ℤ) : ℚ) := by field_simp [hmne]
          _ = ((m : ℚ) * (m : ℚ)) * (r : ℚ) := by rw [hr']; ring)
  -- Step 4: Deduce `(f, g) · (u, v) = 1` in `FractionalIdeal _ (RatFunc ℚ)`.
  let ι : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  have hmh_ne : ι (C (m : ℚ) * h) ≠ 0 := (map_ne_zero_iff ι
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
    (mul_ne_zero (Polynomial.C_ne_zero.mpr hmne) hhne)
  let S := nonZeroDivisors intValuedSubring
  let u := ι U / ι (C (m : ℚ) * h)
  let v := ι V / ι (C (m : ℚ) * h)
  have hmul_one : ∀ (x : intValuedSubring) (X : ℤ[X]) (W : ℚ[X]),
      (x : ℚ[X]) = h * X.map (Int.castRingHom ℚ) →
      C (m : ℚ)⁻¹ * (W * X.map (Int.castRingHom ℚ)) ∈ intValuedSubring →
      FractionalIdeal.spanSingleton S (algebraMap _ (RatFunc ℚ) x) *
        FractionalIdeal.spanSingleton S (ι W / ι (C (m : ℚ) * h)) ≤ 1 := fun x X W hx hmem ↦ by
    rw [← map_mul, FractionalIdeal.spanSingleton_le_iff_mem]
    refine (FractionalIdeal.mem_one_iff _).mpr ⟨⟨_, hmem⟩, ?_⟩
    change ι (C (m : ℚ)⁻¹ * (W * X.map (Int.castRingHom ℚ))) =
      ι (x : ℚ[X]) * (ι W / ι (C (m : ℚ) * h))
    rw [hx, mul_div_assoc', eq_div_iff hmh_ne]
    simp only [map_mul]
    have hinv : ι (C (m : ℚ)⁻¹) * ι (C (m : ℚ)) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ hmne, map_one, map_one]
    calc ι (C (m : ℚ)⁻¹) * (ι W * ι (X.map (Int.castRingHom ℚ))) * (ι (C (m : ℚ)) * ι h)
        = (ι (C (m : ℚ)⁻¹) * ι (C (m : ℚ))) *
            (ι h * ι (X.map (Int.castRingHom ℚ)) * ι W) := by ring
      _ = _ := by rw [hinv, one_mul]
  have hpair_eq : (Ideal.span ({f, g} : Set intValuedSubring) : FractionalIdeal S (RatFunc ℚ)) =
      FractionalIdeal.spanSingleton S (algebraMap _ _ f) +
        FractionalIdeal.spanSingleton S (algebraMap _ _ g) := by
    rw [← Set.singleton_union, Ideal.span_union, FractionalIdeal.coeIdeal_sup,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton]
  refine isUnit_iff_exists_inv.mpr
    ⟨FractionalIdeal.spanSingleton S u + FractionalIdeal.spanSingleton S v, le_antisymm ?_ ?_⟩
  · rw [hpair_eq, add_mul, mul_add, mul_add]
    exact sup_le
      (sup_le
        (hmul_one f f₁ U hffac
          (by simpa [U] using hlift A g₁ f₁ 1 fun n ↦ by simpa using (hdiv4 n).1))
        (hmul_one f f₁ V hffac
          (by simpa [V, sub_eq_add_neg] using
            (hlift B f₁ f₁ (-1) fun n ↦ by simpa [sub_eq_add_neg] using (hdiv4 n).2.2.1))))
      (sup_le
        (hmul_one g g₁ U hgfac
          (by simpa [U] using hlift A g₁ g₁ 1 fun n ↦ by simpa using (hdiv4 n).2.1))
        (hmul_one g g₁ V hgfac
          (by simpa [V, sub_eq_add_neg] using
            (hlift B f₁ g₁ (-1) fun n ↦ by simpa [sub_eq_add_neg] using (hdiv4 n).2.2.2))))
  · rw [FractionalIdeal.one_le]
    have h1eq : algebraMap intValuedSubring (RatFunc ℚ) f * u +
        algebraMap intValuedSubring (RatFunc ℚ) g * v = 1 := by
      change ι (f : ℚ[X]) * (ι U / ι (C (m : ℚ) * h)) +
        ι (g : ℚ[X]) * (ι V / ι (C (m : ℚ) * h)) = 1
      rw [hffac, hgfac, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hmh_ne]
      have := congr_arg ι hUV_sum
      simp only [map_add, map_mul] at this ⊢
      linear_combination ι h * this
    rw [← h1eq, hpair_eq]
    exact Submodule.add_mem _
      (FractionalIdeal.mul_mem_mul
        (Submodule.mem_sup_left (FractionalIdeal.mem_spanSingleton_self _ _))
        (Submodule.mem_sup_left (FractionalIdeal.mem_spanSingleton_self _ _)))
      (FractionalIdeal.mul_mem_mul
        (Submodule.mem_sup_right (FractionalIdeal.mem_spanSingleton_self _ _))
        (Submodule.mem_sup_right (FractionalIdeal.mem_spanSingleton_self _ _)))

private theorem intValuedSubring_prufer_invertible :
    ∀ I : Ideal intValuedSubring, I.FG → I ≠ ⊥ →
      (I : FractionalIdeal (nonZeroDivisors intValuedSubring) (FractionRing intValuedSubring)) *
        (I : FractionalIdeal (nonZeroDivisors intValuedSubring)
          (FractionRing intValuedSubring))⁻¹ = 1 := by
  have := isFractionRing_intValuedSubring
  let e := FractionalIdeal.canonicalEquiv (nonZeroDivisors intValuedSubring)
    (FractionRing intValuedSubring) (RatFunc ℚ)
  refine ((RingTheory.KrullPrueferHomol.pruefer_tfae_invertible_distributive_chinese
    intValuedSubring).out 2 1).mp fun a b hab ↦ ?_
  rw [FractionalIdeal.mul_inv_cancel_iff_isUnit]
  have h : IsUnit (e (Ideal.span ({a, b} : Set intValuedSubring) :
      FractionalIdeal (nonZeroDivisors intValuedSubring) (FractionRing intValuedSubring))) := by
    simpa [e, FractionalIdeal.canonicalEquiv_coeIdeal] using
      intValuedSubring_prufer_pair_isUnit a b hab
  simpa [e] using h.map e.symm

/-- Prüfer invertibility property of `Int(ℤ)`: every nonzero finitely generated ideal of
`intValuedSubring` is invertible as a fractional ideal in `RatFunc ℚ`. -/
theorem intValuedSubring_prufer_fg_isUnit (I : Ideal intValuedSubring) (hfg : I.FG) (hne : I ≠ ⊥) :
    IsUnit (I : FractionalIdeal (nonZeroDivisors intValuedSubring) (RatFunc ℚ)) := by
  have := isFractionRing_intValuedSubring
  rw [← FractionalIdeal.mul_inv_cancel_iff_isUnit]
  exact (RingTheory.KrullPrueferHomol.pruefer_invertible_iff_fractionRing
    (RatFunc ℚ)).mp intValuedSubring_prufer_invertible I hfg hne

/-- `intValuedSubring` (`Int(ℤ)`) is integrally closed in its field of fractions. -/
theorem intValuedSubring_isIntegrallyClosed : IsIntegrallyClosed intValuedSubring :=
  RingTheory.KrullPrueferHomol.pruefer_isIntegrallyClosed_of_invertible
    intValuedSubring_prufer_invertible

/-- The ideal lattice of `intValuedSubring` is distributive. -/
theorem intValuedSubring_ideal_inf_sup_distrib (I J K : Ideal intValuedSubring) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) :=
  RingTheory.KrullPrueferHomol.pruefer_invertible_iff_ideal_inf_sup_distrib.mp
    intValuedSubring_prufer_invertible I J K

/-- Finite Chinese remainder theorem for pairwise-compatible ideals of `intValuedSubring`. -/
theorem intValuedSubring_chineseRemainder {ι : Type*} [Finite ι]
    (I : ι → Ideal intValuedSubring) (x : ι → intValuedSubring)
    (hcompat : ∀ i j, x i - x j ∈ I i ⊔ I j) :
    ∃ y : intValuedSubring, ∀ i, y - x i ∈ I i :=
  RingTheory.KrullPrueferHomol.pruefer_chineseRemainder
    intValuedSubring_prufer_invertible I x hcompat

/-- Every prime localization of `intValuedSubring` is a valuation ring. -/
theorem intValuedSubring_localization_valuationRing (P : Ideal intValuedSubring) [P.IsPrime] :
    ValuationRing (Localization.AtPrime P) :=
  RingTheory.KrullPrueferHomol.pruefer_invertible_iff_forall_isPrime_valuationRing.mp
    intValuedSubring_prufer_invertible P

/-- Every ideal of `intValuedSubring` is a flat `intValuedSubring`-module. -/
theorem intValuedSubring_flat_ideal (I : Ideal intValuedSubring) :
    Module.Flat intValuedSubring I :=
  RingTheory.KrullPrueferHomol.pruefer_flat_ideal intValuedSubring_prufer_invertible I

/-! ### Section 3: Schur's lemma, Skolem property, and Gilmer–Smith two-generator theorem -/

/-- Schur's lemma on prime divisors of integer polynomials: every nonconstant polynomial `h ∈ ℤ[X]`
has values divisible by arbitrarily large primes. -/
theorem schur_exists_prime_gt_dvd_eval {h : ℤ[X]} (hdeg : 1 ≤ h.natDegree) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ n : ℤ, (p : ℤ) ∣ h.eval n := by
  -- Step 1: Handle `h(0) = 0`; otherwise form `H(X) = 1 + ∑_{k=1}^{deg h} a_k c^{k-1} M^k X^k`.
  by_cases h0 : h.eval 0 = 0
  · obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
    exact ⟨p, hp, by omega, 0, by rw [h0]; exact dvd_zero _⟩
  · let c := h.eval 0
    let M : ℤ := (N ! : ℤ)
    have hMpos : 0 < M := Nat.cast_pos.mpr (Nat.factorial_pos N)
    let H : ℤ[X] := 1 + ∑ k ∈ Finset.Ico 1 (h.natDegree + 1),
      Polynomial.monomial k (h.coeff k * c ^ (k - 1) * M ^ k)
    have hH_sum_ev : ∀ x : ℤ, (∑ k ∈ Finset.Ico 1 (h.natDegree + 1),
        Polynomial.monomial k (h.coeff k * c ^ (k - 1) * M ^ k)).eval x =
        ∑ k ∈ Finset.Ico 1 (h.natDegree + 1), h.coeff k * c ^ (k - 1) * M ^ k * x ^ k := fun x ↦ by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.eval_monomial]
    have hH_eval : ∀ x : ℤ, c * H.eval x = h.eval (c * M * x) := fun x ↦ by
      rw [Polynomial.eval_eq_sum_range (p := h), Finset.sum_range_succ', pow_zero, mul_one,
        show h.coeff 0 = c by simp [c, Polynomial.coeff_zero_eq_eval_zero]]
      simp only [H, Polynomial.eval_add, Polynomial.eval_one, mul_add, mul_one, hH_sum_ev]
      rw [add_comm c _]
      congr 1
      rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Nat.add_sub_cancel_left]
        rw [show 1 + k = k + 1 by omega, mul_pow, mul_pow, pow_succ]
        ring
    -- Step 2: Show `H` is nonconstant, hence takes some integer value `H(x)` with `|H(x)| ≥ 2`.
    have hH_deg : H.coeff h.natDegree ≠ 0 := by
      have h1 : (1 : ℤ[X]).coeff h.natDegree = 0 := by
        rw [Polynomial.coeff_one]
        simp [show h.natDegree ≠ 0 by omega]
      have hsum_c : (∑ k ∈ Finset.Ico 1 (h.natDegree + 1),
          Polynomial.monomial k (h.coeff k * c ^ (k - 1) * M ^ k)).coeff h.natDegree =
          h.coeff h.natDegree * c ^ (h.natDegree - 1) * M ^ h.natDegree := by
        have hm := map_sum (Polynomial.lcoeff ℤ h.natDegree)
          (fun k ↦ Polynomial.monomial k (h.coeff k * c ^ (k - 1) * M ^ k))
          (Finset.Ico 1 (h.natDegree + 1))
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial] at hm
        rw [hm, Finset.sum_eq_single h.natDegree (fun k _ hkd ↦ by simp [hkd])
          (fun hni ↦ (hni (Finset.mem_Ico.mpr ⟨hdeg, Nat.lt_succ_self _⟩)).elim)]
        simp
      simp only [H, Polynomial.coeff_add, h1, zero_add, hsum_c]
      exact mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (fun hz ↦ by
        rw [hz, Polynomial.natDegree_zero] at hdeg; omega)) (pow_ne_zero _ h0))
        (pow_ne_zero _ hMpos.ne')
    have hH_nonconst : 1 ≤ H.natDegree := le_trans hdeg (Polynomial.le_natDegree_of_ne_zero hH_deg)
    have hexists_big : ∃ x : ℤ, 2 ≤ (H.eval x).natAbs := by
      by_contra hsmall
      push Not at hsmall
      let P := (H - 1) * (H + 1) * H
      have hPne : P ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · intro hz
          rw [sub_eq_zero.mp hz, Polynomial.natDegree_one] at hH_nonconst
          omega
        · intro hz
          rw [eq_neg_of_add_eq_zero_left hz, Polynomial.natDegree_neg,
            Polynomial.natDegree_one] at hH_nonconst
          omega
        · intro hz
          rw [hz, Polynomial.natDegree_zero] at hH_nonconst
          omega
      have hcard : P.natDegree + 1 ≤ P.roots.card := by
        let S : Finset ℤ := (Finset.range (P.natDegree + 1)).image Int.ofNat
        calc P.natDegree + 1 = S.card := by
              rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range]
          _ ≤ P.roots.toFinset.card := Finset.card_le_card fun z hz ↦ by
              obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
              refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr ?_)
              have hlt := hsmall (n : ℤ)
              rcases (show H.eval (n : ℤ) = 0 ∨ H.eval (n : ℤ) = 1 ∨ H.eval (n : ℤ) = -1 by omega)
                with h1 | h1 | h1 <;> simp [P, h1]
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
      exact absurd hcard (not_le.mpr (Nat.lt_succ_of_le (Polynomial.card_roots' P)))
    -- Step 3: Let `p` be the minimal prime factor of `|H(x)|`; since `H(x) ≡ 1 [ZMOD N!]`, `p > N`.
    obtain ⟨x, hx⟩ := hexists_big
    let p := (H.eval x).natAbs.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvdH : (p : ℤ) ∣ H.eval x :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _))
    have hMdvd : M ∣ H.eval x - 1 := by
      simp only [H, Polynomial.eval_add, Polynomial.eval_one, add_sub_cancel_left, hH_sum_ev]
      exact Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self M (by have := (Finset.mem_Ico.mp hk).1; omega)) _) _
    have hNltp : N < p := by
      by_contra hle
      push Not at hle
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by
        simpa using dvd_sub hpdvdH
          ((Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hle)).trans hMdvd)))
    exact ⟨p, hp, hNltp, c * M * x, by rw [← hH_eval x]; exact dvd_mul_of_dvd_right hpdvdH c⟩

private theorem exists_intValued_eval_eq_one {s : Finset intValuedSubring}
    (hval : ∀ n : ℤ, Ideal.span (s.image (intValuedEval n) : Set ℤ) = ⊤) (c : ℕ) :
    ∃ Fc ∈ Ideal.span (s : Set intValuedSubring), intValuedEval (c : ℤ) Fc = 1 ∧
      ∃ u : intValuedSubring → ℤ, Fc = ∑ f ∈ s, (u f : intValuedSubring) * f := by
  classical
  obtain ⟨w, _, hw⟩ := Submodule.mem_span_finset.mp (show (1 : ℤ) ∈
    Submodule.span ℤ (s.image (intValuedEval (c : ℤ)) : Set ℤ) by
      change (1 : ℤ) ∈ Ideal.span _
      rw [hval (c : ℤ)]
      trivial)
  choose pre hpre_m hpre_e using fun y (hy : y ∈ s.image (intValuedEval (c : ℤ))) ↦
    Finset.mem_image.mp hy
  let u : intValuedSubring → ℤ := fun f ↦
    ∑ y ∈ (s.image (intValuedEval (c : ℤ))).attach, if pre y.1 y.2 = f then w y.1 else 0
  refine ⟨∑ f ∈ s, (u f : intValuedSubring) * f,
    Ideal.sum_mem _ fun f hf ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span hf), ?_, u, rfl⟩
  rw [map_sum]
  calc ∑ f ∈ s, intValuedEval (c : ℤ) ((u f : intValuedSubring) * f)
      = ∑ y ∈ (s.image (intValuedEval (c : ℤ))).attach,
          ∑ f ∈ s, (if pre y.1 y.2 = f then w y.1 else 0) * intValuedEval (c : ℤ) f := by
          simp only [map_mul, map_intCast, Int.cast_id, u, Finset.sum_mul]
          rw [Finset.sum_comm]
    _ = ∑ y ∈ (s.image (intValuedEval (c : ℤ))).attach, w y.1 * y.1 :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [Finset.sum_eq_single (pre y.1 y.2) (fun f _ hfp ↦ by simp [Ne.symm hfp])
              (fun hni ↦ (hni (hpre_m y.1 y.2)).elim)]
            simp [hpre_e y.1 y.2]
    _ = 1 := by
          rw [Finset.sum_attach (s.image (intValuedEval (c : ℤ))) (fun y ↦ w y * y)]
          simpa [smul_eq_mul] using hw

/-- Skolem property of `Int(ℤ)`: if a finite family `s ⊆ intValuedSubring` has unit-generated
value ideal at every integer `n : ℤ`, then `s` generates the unit ideal of `intValuedSubring`. -/
theorem intValuedSubring_skolem (s : Finset intValuedSubring)
    (hval : ∀ n : ℤ, Ideal.span (s.image (intValuedEval n) : Set ℤ) = ⊤) :
    Ideal.span (s : Set intValuedSubring) = ⊤ := by
  classical
  -- Step 1: Extract a rational GCD `h` and Bézout identity for `s`.
  have hne : ∃ f ∈ s, f ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : Ideal.span (s.image (intValuedEval 0) : Set ℤ) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro z hz
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
      rw [hall f hf, map_zero]
    rw [hval 0] at hbot
    exact top_ne_bot hbot
  obtain ⟨h, m, g, A, hhne, hm, hfac, hbez⟩ := exists_int_bezout_factorization hne
  obtain ⟨Dh, hDh, hInt, hhInt⟩ := exists_pos_clear_denom h
  -- Step 2: By Schur's lemma, the common factor `h` must be constant (`natDegree = 0`).
  have hhdeg : h.natDegree = 0 := by
    by_contra hpos
    have hdeg1 : 1 ≤ hInt.natDegree := by
      have := congr_arg Polynomial.natDegree hhInt
      rw [Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hDh.ne'),
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at this
      omega
    obtain ⟨p, hp, hlt, n, hpn⟩ := schur_exists_prime_gt_dvd_eval hdeg1 Dh
    have hpdvd_all : ∀ f ∈ s, (p : ℤ) ∣ intValuedEval n f := fun f hf ↦ by
      have hmul : (Dh : ℤ) * intValuedEval n f = hInt.eval n * (g f).eval n :=
        Int.cast_injective (α := ℚ) (by
          push_cast
          rw [intCast_intValuedEval, hfac f hf, Polynomial.eval_mul, ← mul_assoc,
            eval_denom_eq hhInt n, eval_map_intCast])
      have hcop : IsCoprime (p : ℤ) (Dh : ℤ) :=
        (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr fun hd ↦
          Nat.not_lt_of_ge (Nat.le_of_dvd hDh (Int.natCast_dvd_natCast.mp hd)) hlt
      exact hcop.dvd_of_dvd_mul_left (by rw [hmul]; exact dvd_mul_of_dvd_left hpn _)
    have hle : Ideal.span (s.image (intValuedEval n) : Set ℤ) ≤ Ideal.span {(p : ℤ)} := by
      rw [Ideal.span_le]
      rintro z hz
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
      exact Ideal.mem_span_singleton.mpr (hpdvd_all f hf)
    rw [hval n] at hle
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp (hle trivial)))
  -- Step 3: Place a positive integer `m' = m * |c.num|` into `Ideal.span s`.
  have hcne : h.coeff 0 ≠ 0 := fun h0 ↦
    hhne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hhdeg, h0, map_zero])
  set c := h.coeff 0
  have hhc : h = C c := Polynomial.eq_C_of_natDegree_eq_zero hhdeg
  let m' : ℕ := m * c.num.natAbs
  have hm' : 0 < m' := Nat.mul_pos hm (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hcne))
  have hm'_mem : (m' : intValuedSubring) ∈ Ideal.span (s : Set intValuedSubring) := by
    let sgn : ℤ := if 0 ≤ c.num then 1 else -1
    have hsgn : sgn * c.num = (c.num.natAbs : ℤ) := by
      simp only [sgn]
      split_ifs with h0
      · rw [one_mul, Int.natAbs_of_nonneg h0]
      · rw [neg_one_mul]
        omega
    have hsum_m' :
        ∑ f ∈ s, ofIntPoly (C (sgn * (c.den : ℤ)) * A f) * f = (m' : intValuedSubring) := by
      apply Subtype.ext
      change intValuedSubring.val (∑ f ∈ s, ofIntPoly (C (sgn * (c.den : ℤ)) * A f) * f) =
        intValuedSubring.val (m' : intValuedSubring)
      rw [map_sum, map_natCast]
      have h1 : ∀ f ∈ s,
          ((ofIntPoly (C (sgn * (c.den : ℤ)) * A f) * f : intValuedSubring) : ℚ[X]) =
          C ((sgn : ℚ) * (c.den : ℚ) * c) * ((A f * g f).map (Int.castRingHom ℚ)) := fun f hf ↦ by
        simp only [Subalgebra.coe_mul, coe_ofIntPoly, Polynomial.map_mul, Polynomial.map_C,
          Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, hfac f hf, hhc]
        rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]
        ring
      simp only [Subalgebra.coe_val]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Polynomial.map_sum, hbez, Polynomial.map_C]
      simp only [Int.coe_castRingHom, Int.cast_natCast, ← map_mul]
      rw [← Polynomial.C_eq_natCast]
      congr 1
      have hcd : (c.den : ℚ) * c = (c.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
      calc (sgn : ℚ) * (c.den : ℚ) * c * (m : ℚ) = ((sgn * c.num : ℤ) : ℚ) * (m : ℚ) := by
              push_cast
              rw [mul_assoc (sgn : ℚ), hcd]
        _ = (m' : ℚ) := by
              dsimp only [m']
              rw [hsgn, Int.cast_natCast, Nat.cast_mul, mul_comm]
    rw [← hsum_m']
    exact Ideal.sum_mem _ fun f hf ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span hf)
  -- Step 4: Patch local `1`-values mod `p^(v_p(m'))` and lift by CRT to `G ≡ 1 [ZMOD m']`.
  obtain ⟨Ds, hDs, hclearDs⟩ := exists_pos_clear_denom_finset s (fun f ↦ (f : ℚ[X]))
  choose fInt hfInt using fun f (hf : f ∈ s) ↦ hclearDs f hf
  have hGp : ∀ p ∈ m'.primeFactors, ∃ Gp ∈ Ideal.span (s : Set intValuedSubring),
      ∀ n : ℤ, intValuedEval n Gp ≡ 1 [ZMOD (p : ℤ) ^ padicValNat p m'] := fun p hp ↦ by
    have hprime := Nat.prime_of_mem_primeFactors hp
    let e := padicValNat p m'
    have he1 := one_le_padicValNat_of_mem_primeFactors hm' hp
    let k := e + padicValNat p Ds
    choose F hF_mem hF_ev u hu using fun c ↦ exists_intValued_eval_eq_one hval c
    obtain ⟨Gp, hGp_span, hGp_mod⟩ := exists_intValued_piecewise_mod hprime (k := k) he1 F
    refine ⟨Gp, (Ideal.span_le.mpr (by rintro _ ⟨c, rfl⟩; exact hF_mem c)) hGp_span, fun n ↦ ?_⟩
    let c₀ := (n % (p : ℤ) ^ k).toNat
    obtain ⟨_, _, hc₀_dvd, _⟩ := residue_mod_props (k := k) hprime n
    have hFc_mod : intValuedEval n (F c₀) ≡ intValuedEval (c₀ : ℤ) (F c₀) [ZMOD (p : ℤ) ^ e] := by
      rw [hu c₀, map_sum, map_sum]
      exact Int.ModEq.sum fun f hf ↦ by
        rw [map_mul, map_mul, map_intCast, map_intCast]
        exact (Int.ModEq.refl _).mul (intValued_modEq_of_denom hDs (hfInt f hf) hprime hc₀_dvd)
    exact (hGp_mod n).trans (hF_ev c₀ ▸ hFc_mod)
  choose Gp hGp_mem hGp_mod using hGp
  obtain ⟨G, hG_span, hG_crt⟩ := exists_intValued_crt hm' (Or.inl rfl) Gp
  have hG_mem : G ∈ Ideal.span (s : Set intValuedSubring) :=
    (Ideal.span_le.mpr (by rintro _ ⟨q, rfl⟩; exact hGp_mem q.1 q.2)) hG_span
  -- Step 5: Form `Qel = (1 - G) / m' ∈ Int(ℤ)` to express `1 = G + Qel * m' ∈ Ideal.span s`.
  have hQ_mem : C (m' : ℚ)⁻¹ * ((1 - G : intValuedSubring) : ℚ[X]) ∈ intValuedSubring :=
    mem_intValuedSubring_iff.mpr fun n ↦ by
      have hdvd : (m' : ℤ) ^ 1 ∣ 1 - intValuedEval n G := dvd_pow_of_primeFactors_dvd (k := 1) hm'
        fun p hp ↦ by
          have hG := hG_crt p hp n
          rw [one_mul] at hG ⊢
          exact Int.modEq_iff_dvd.mp (hG.trans (hGp_mod p hp n))
      obtain ⟨r, hr⟩ := hdvd
      refine ⟨r, ?_⟩
      have hm'ne : (m' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm'.ne'
      have h1G : ((1 - G : intValuedSubring) : ℚ[X]).eval (n : ℚ) =
          (1 : ℚ) - (intValuedEval n G : ℚ) := by
        rw [Subalgebra.coe_sub, Subalgebra.coe_one, Polynomial.eval_sub, Polynomial.eval_one,
          intCast_intValuedEval]
      rw [Polynomial.eval_mul, Polynomial.eval_C, h1G,
        show (1 : ℚ) - (intValuedEval n G : ℚ) = (m' : ℚ) * (r : ℚ) by
          have hr' : 1 - intValuedEval n G = (m' : ℤ) * r := by simpa using hr
          exact_mod_cast hr', inv_mul_cancel_left₀ hm'ne]
  let Qel : intValuedSubring := ⟨C (m' : ℚ)⁻¹ * ((1 - G : intValuedSubring) : ℚ[X]), hQ_mem⟩
  have h1eq : (1 : intValuedSubring) = G + Qel * (m' : intValuedSubring) := by
    apply Subtype.ext
    have hm'ne : (m' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm'.ne'
    change intValuedSubring.val (1 : intValuedSubring) =
      intValuedSubring.val (G + Qel * (m' : intValuedSubring))
    rw [map_one, map_add, map_mul, map_natCast, Subalgebra.val_apply, Subalgebra.val_apply]
    dsimp only [Qel]
    rw [← Polynomial.C_eq_natCast, Subalgebra.coe_sub, Subalgebra.coe_one,
      mul_right_comm (C (m' : ℚ)⁻¹) _ (C (m' : ℚ)), ← map_mul, inv_mul_cancel₀ hm'ne, map_one,
      one_mul]
    ring
  rw [Ideal.eq_top_iff_one, h1eq]
  exact Ideal.add_mem _ hG_mem (Ideal.mul_mem_left _ _ hm'_mem)

private theorem two_gen_prime_avoidance {I : Ideal intValuedSubring} {t0 : Type*}
    [Fintype t0] {fi : t0 → intValuedSubring} (hfiI : ∀ z : t0, fi z ∈ I)
    {ui : t0 → RatFunc ℚ} {fiu : t0 → t0 → intValuedSubring}
    (hfiu : ∀ j i : t0, algebraMap intValuedSubring (RatFunc ℚ) (fiu j i) =
      algebraMap intValuedSubring (RatFunc ℚ) (fi j) * ui i)
    (hfiu_sum : ∑ z : t0, fiu z z = 1) {Ds : ℕ} (hDs : 0 < Ds)
    {uInt : t0 × t0 → ℤ[X]}
    (huInt : ∀ p : t0 × t0, C (Ds : ℚ) * (fiu p.1 p.2 : ℚ[X]) = (uInt p).map (Int.castRingHom ℚ))
    {p : ℕ} (hp : p.Prime) :
    ∃ bp ∈ I, ∀ n : ℤ, ∃ i : t0, ∃ bpu : intValuedSubring,
      algebraMap intValuedSubring (RatFunc ℚ) bpu =
        algebraMap intValuedSubring (RatFunc ℚ) bp * ui i ∧
      ¬ ((p : ℤ) ∣ intValuedEval n bpu) := by
  have hpick : ∀ c : ℕ, ∃ i : t0, ¬ ((p : ℤ) ∣ intValuedEval (c : ℤ) (fiu i i)) := fun c ↦ by
    by_contra hall
    push Not at hall
    have hd : (p : ℤ) ∣ ∑ i : t0, intValuedEval (c : ℤ) (fiu i i) :=
      Finset.dvd_sum fun i _ ↦ hall i
    rw [← map_sum, hfiu_sum, map_one] at hd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
  choose ic hic using hpick
  let e := 1 + padicValNat p Ds
  choose δ hδ using fun c : ℕ ↦ exists_intValued_primePow_indicator hp e le_rfl (c : ℤ)
  let bp : intValuedSubring := ∑ c ∈ Finset.range (p ^ e), δ c * fi (ic c)
  refine ⟨bp, Ideal.sum_mem _ fun c _ ↦ Ideal.mul_mem_left _ _ (hfiI (ic c)), fun n ↦ ?_⟩
  obtain ⟨_, hc₀_lt, hc₀_dvd, hc₀_ne⟩ := residue_mod_props (k := e) hp n
  let c₀ := (n % (p : ℤ) ^ e).toNat
  let i₀ := ic c₀
  let bpu : intValuedSubring := ∑ c ∈ Finset.range (p ^ e), δ c * fiu (ic c) i₀
  refine ⟨i₀, bpu, (by
    simp only [bpu, bp, map_sum, map_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hfiu (ic c) i₀, mul_assoc]), fun hdvd ↦ ?_⟩
  have hmod : intValuedEval n bpu ≡ intValuedEval (c₀ : ℤ) (fiu i₀ i₀) [ZMOD (p : ℤ)] := by
    rw [show bpu = _ from rfl, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hc₀_lt)]
    have hδ1 : intValuedEval n (δ c₀) ≡ 1 [ZMOD (p : ℤ)] := by simpa using (hδ c₀ n).1 hc₀_dvd
    have hfmod : intValuedEval n (fiu i₀ i₀) ≡
        intValuedEval (c₀ : ℤ) (fiu i₀ i₀) [ZMOD (p : ℤ)] := by
      have := intValued_modEq_of_denom hDs (huInt (i₀, i₀)) hp (e := 1) hc₀_dvd
      rwa [pow_one] at this
    have h0 : intValuedEval n (δ c₀ * fiu i₀ i₀) ≡
        intValuedEval (c₀ : ℤ) (fiu i₀ i₀) [ZMOD (p : ℤ)] := by
      rw [map_mul]
      simpa using hδ1.mul hfmod
    have hrest : (p : ℤ) ∣ ∑ c ∈ (Finset.range (p ^ e)).erase c₀,
        intValuedEval n (δ c * fiu (ic c) i₀) := Finset.dvd_sum fun c hc ↦ by
      rw [map_mul]
      exact dvd_mul_of_dvd_left (Int.modEq_zero_iff_dvd.mp (by
        simpa using (hδ c n).2 (hc₀_ne c (Finset.mem_range.mp (Finset.mem_of_mem_erase hc))
          (Finset.ne_of_mem_erase hc)))) _
    simpa using h0.add (Int.modEq_zero_iff_dvd.mpr hrest)
  exact hic c₀ (Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd)))

private theorem two_gen_span_top {I : Ideal intValuedSubring} {t0 : Type*} [Fintype t0]
    {a b : intValuedSubring} {m : ℕ} (hm : 0 < m)
    {fi : t0 → intValuedSubring} (hfiI : ∀ z : t0, fi z ∈ I)
    (hm_I_le : ∀ x ∈ I, (m : intValuedSubring) * x ∈ Ideal.span {a})
    {ui : t0 → RatFunc ℚ}
    (hsum1 : ∑ z : t0, algebraMap intValuedSubring (RatFunc ℚ) (fi z) * ui z = 1)
    {au bu : t0 → intValuedSubring}
    (hau : ∀ i : t0, algebraMap intValuedSubring (RatFunc ℚ) (au i) =
      algebraMap intValuedSubring (RatFunc ℚ) a * ui i)
    (hbu : ∀ i : t0, algebraMap intValuedSubring (RatFunc ℚ) (bu i) =
      algebraMap intValuedSubring (RatFunc ℚ) b * ui i)
    {bp : (p : ℕ) → p ∈ m.primeFactors → intValuedSubring}
    (hb_eq : b = ∑ q ∈ m.primeFactors.attach,
      ((m / q.1 ^ padicValNat q.1 m) ^ (q.1 ^ padicValNat q.1 m).totient : intValuedSubring) *
        bp q.1 q.2)
    (hbp_ndvd : ∀ (p : ℕ) (hp : p ∈ m.primeFactors) (n : ℤ), ∃ i : t0,
      ∃ bpu : intValuedSubring, algebraMap intValuedSubring (RatFunc ℚ) bpu =
        algebraMap intValuedSubring (RatFunc ℚ) (bp p hp) * ui i ∧
      ¬ ((p : ℤ) ∣ intValuedEval n bpu))
    (hprod_mem : ∀ x ∈ I, ∀ z : t0, ∃ xu : intValuedSubring,
      algebraMap intValuedSubring (RatFunc ℚ) xu =
        algebraMap intValuedSubring (RatFunc ℚ) x * ui z)
    (hbpI : ∀ (p : ℕ) (hp : p ∈ m.primeFactors), bp p hp ∈ I)
    {t : Finset intValuedSubring} (hau_mem : ∀ i : t0, au i ∈ t)
    (hbu_mem : ∀ i : t0, bu i ∈ t) :
    Ideal.span (t : Set intValuedSubring) = ⊤ := by
  classical
  have := isFractionRing_intValuedSubring
  let ι : intValuedSubring →+* RatFunc ℚ := algebraMap intValuedSubring (RatFunc ℚ)
  let w' : ℕ → ℕ := fun q ↦ (m / q ^ padicValNat q m) ^ (q ^ padicValNat q m).totient
  apply intValuedSubring_skolem t
  intro n
  by_contra hntop
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hntop
  let q := Submodule.IsPrincipal.generator M
  have hq_gen : Ideal.span {q} = M := Submodule.IsPrincipal.span_singleton_generator M
  choose ci hci using fun i : t0 ↦ Ideal.mem_span_singleton.mp (hm_I_le (fi i) (hfiI i))
  have hm_eq : (m : intValuedSubring) = ∑ i : t0, ci i * au i :=
    IsFractionRing.injective intValuedSubring (RatFunc ℚ) (by
      change ι (m : intValuedSubring) = ι (∑ i : t0, ci i * au i)
      rw [map_sum, ← mul_one (ι (m : intValuedSubring)), ← hsum1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul ι (ci i), hau i, ← mul_assoc, ← map_mul, hci i, map_mul]
      ring)
  have hmM : (m : ℤ) ∈ M := by
    have hm_in : (m : intValuedSubring) ∈ Ideal.span (t : Set intValuedSubring) := by
      rw [hm_eq]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hau_mem i))
    have hmap := Ideal.mem_map_of_mem (intValuedEval n) hm_in
    rw [Ideal.map_span, ← Finset.coe_image] at hmap
    simpa using hle hmap
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    rw [h0, Ideal.span_singleton_zero] at hq_gen
    rw [← hq_gen, Ideal.mem_bot] at hmM
    exact hm.ne' (Int.ofNat.inj hmM)
  let p := q.natAbs
  have hp : p.Prime := Int.prime_iff_natAbs_prime.mp
    ((Ideal.span_singleton_prime hq_ne).mp (hq_gen ▸ hMmax.isPrime))
  have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, Int.natCast_dvd_natCast.mp ((Int.natAbs_dvd.mpr dvd_rfl).trans
      (Ideal.mem_span_singleton.mp (hq_gen ▸ hmM))), hm.ne'⟩
  obtain ⟨i₀, bpu, hbpu, hndvd⟩ := hbp_ndvd p hpm n
  have hp_dvd_pe : (p : ℤ) ∣ (p : ℤ) ^ padicValNat p m := by
    simpa using pow_dvd_pow (p : ℤ) (one_le_padicValNat_of_mem_primeFactors hm hpm)
  obtain ⟨hw1, hw0⟩ := crt_weight_props hm (Or.inl rfl) hpm
  simp only [one_mul] at hw1 hw0
  choose bpui hbpui using fun (r : {q // q ∈ m.primeFactors}) ↦
    hprod_mem (bp r.1 r.2) (hbpI r.1 r.2) i₀
  have hbu_eq : bu i₀ = ∑ r ∈ m.primeFactors.attach, (w' r.1 : intValuedSubring) * bpui r :=
    IsFractionRing.injective intValuedSubring (RatFunc ℚ) (by
      change ι (bu i₀) = ι (∑ r ∈ m.primeFactors.attach, (w' r.1 : intValuedSubring) * bpui r)
      rw [hbu i₀, hb_eq, map_sum, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, map_mul, hbpui r, mul_assoc])
  have hbu_mod : intValuedEval n (bu i₀) ≡ intValuedEval n bpu [ZMOD (p : ℤ)] := by
    rw [hbu_eq, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨p, hpm⟩)]
    have heq_p : bpui ⟨p, hpm⟩ = bpu := IsFractionRing.injective intValuedSubring (RatFunc ℚ)
      ((hbpui ⟨p, hpm⟩).trans hbpu.symm)
    have h0 : intValuedEval n ((w' p : intValuedSubring) * bpui ⟨p, hpm⟩) ≡
        intValuedEval n bpu [ZMOD (p : ℤ)] := by
      rw [heq_p, map_mul, map_natCast]
      simpa [w'] using (hw1.of_dvd hp_dvd_pe).mul_right _
    have hrest : (p : ℤ) ∣ ∑ r ∈ m.primeFactors.attach.erase ⟨p, hpm⟩,
        intValuedEval n ((w' r.1 : intValuedSubring) * bpui r) := Finset.dvd_sum fun r hr ↦ by
      rw [map_mul, map_natCast]
      exact dvd_mul_of_dvd_left (hp_dvd_pe.trans (hw0 r.1 r.2
        (fun h ↦ Finset.ne_of_mem_erase hr (Subtype.ext h)))) _
    simpa using h0.add (Int.modEq_zero_iff_dvd.mpr hrest)
  have hdvd_bu : (p : ℤ) ∣ intValuedEval n (bu i₀) :=
    (Int.natAbs_dvd.mpr dvd_rfl).trans (Ideal.mem_span_singleton.mp (hq_gen ▸ hle
      (Ideal.subset_span (Finset.mem_image_of_mem _ (hbu_mem i₀)))))
  exact hndvd (Int.modEq_zero_iff_dvd.mp
    (hbu_mod.symm.trans (Int.modEq_zero_iff_dvd.mpr hdvd_bu)))

/-- Two-generator property of `Int(ℤ)` (Gilmer–Smith): every finitely generated ideal of
`intValuedSubring` can be generated by two elements. -/
theorem intValuedSubring_two_generated (I : Ideal intValuedSubring) (hfg : I.FG) :
    ∃ a b : intValuedSubring, I = Ideal.span {a, b} := by
  classical
  have := isFractionRing_intValuedSubring
  -- Step 1: Handle `I = ⊥`; otherwise choose the first generator `a ∈ I` with `m I ⊆ (a)`.
  by_cases hbot : I = ⊥
  · exact ⟨0, 0, by rw [hbot]; simp⟩
  obtain ⟨s, hs⟩ := hfg
  have hne : ∃ f ∈ s, f ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hbot (by rw [← hs, Ideal.span_eq_bot]; exact h0)
  obtain ⟨h, m, g, A, _, hm, hfac, hbez⟩ := exists_int_bezout_factorization hne
  let a : intValuedSubring := ∑ f ∈ s, ofIntPoly (A f) * f
  have ha_mem : a ∈ I := by
    rw [← hs]
    exact Ideal.sum_mem _ fun f hf ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span hf)
  have ha_coe : (a : ℚ[X]) = h * C (m : ℚ) := by
    change intValuedSubring.val (∑ f ∈ s, ofIntPoly (A f) * f) = _
    rw [map_sum]
    calc ∑ f ∈ s, intValuedSubring.val (ofIntPoly (A f) * f)
        = ∑ f ∈ s, h * ((A f * g f).map (Int.castRingHom ℚ)) := Finset.sum_congr rfl fun f hf ↦ by
            rw [Subalgebra.val_apply, Subalgebra.coe_mul, coe_ofIntPoly, hfac f hf,
              Polynomial.map_mul]
            ring
      _ = h * (∑ f ∈ s, A f * g f).map (Int.castRingHom ℚ) := by
        rw [← Finset.mul_sum, Polynomial.map_sum]
      _ = h * C (m : ℚ) := by
        simp only [hbez, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast]
  have hm_I_le : ∀ x ∈ I, (m : intValuedSubring) * x ∈ Ideal.span {a} := by
    intro x hx
    rw [← hs] at hx
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by
      rw [mul_add]; exact Ideal.add_mem _ h1 h2) (fun r _ _ h1 ↦ by
      rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h1) hx
    intro f hf
    exact Ideal.mem_span_singleton.mpr ⟨ofIntPoly (g f), Subtype.ext (by
      change intValuedSubring.val ((m : intValuedSubring) * f) =
        intValuedSubring.val (a * ofIntPoly (g f))
      rw [map_mul, map_mul, map_natCast, Subalgebra.val_apply, Subalgebra.val_apply,
        Subalgebra.val_apply, coe_ofIntPoly, hfac f hf, ha_coe, ← Polynomial.C_eq_natCast]
      ring)⟩
  -- Step 2: Expand `1 ∈ I · J` via Prüfer invertibility into `∑ fi * ui = 1`.
  obtain ⟨J, hIJ⟩ := isUnit_iff_exists_inv.mp (intValuedSubring_prufer_fg_isUnit I ⟨s, hs⟩ hbot)
  let S := nonZeroDivisors intValuedSubring
  let ι : intValuedSubring →+* RatFunc ℚ := algebraMap intValuedSubring (RatFunc ℚ)
  let Mset : Set (RatFunc ℚ) := {z | ∃ x ∈ (I : FractionalIdeal S (RatFunc ℚ)), ∃ y ∈ J, x * y = z}
  have h1_IJ : (1 : RatFunc ℚ) ∈ Submodule.span intValuedSubring Mset := by
    have hle : ((I : FractionalIdeal S (RatFunc ℚ)) : Submodule intValuedSubring (RatFunc ℚ)) *
        (J : Submodule intValuedSubring (RatFunc ℚ)) ≤ Submodule.span intValuedSubring Mset := by
      rw [Submodule.mul_le]
      exact fun x hx y hy ↦ Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    have h1 : (1 : RatFunc ℚ) ∈ ((I : FractionalIdeal S (RatFunc ℚ)) * J :
        FractionalIdeal S (RatFunc ℚ)) := hIJ ▸ FractionalIdeal.one_mem_one _
    exact hle (by rwa [← FractionalIdeal.coeToSubmodule_mul])
  obtain ⟨w, hw_supp, hw_sum⟩ := Submodule.mem_span_set.mp h1_IJ
  let t0 := w.support
  have hpair : ∀ z : t0, ∃ f ∈ I, ∃ u ∈ J, ι f * u = z.1 := fun z ↦ by
    obtain ⟨x, hx, u, hu, hxu⟩ := hw_supp z.2
    obtain ⟨f, hf, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    exact ⟨f, hf, u, hu, hxu⟩
  choose pf hpf ui huiJ hpfu using hpair
  let fi : t0 → intValuedSubring := fun z ↦ w z.1 * pf z
  have hfiI : ∀ z : t0, fi z ∈ I := fun z ↦ Ideal.mul_mem_left I _ (hpf z)
  have hsum1 : ∑ z : t0, ι (fi z) * ui z = 1 := by
    rw [← hw_sum, Finsupp.sum, ← Finset.sum_attach t0 (fun z ↦ w z • z), ← Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun z _ ↦ by
      simp only [fi, map_mul, mul_assoc, hpfu z, Algebra.smul_def]
      rfl
  have hprod_mem : ∀ x ∈ I, ∀ z : t0, ∃ xu : intValuedSubring, ι xu = ι x * ui z := fun x hx z ↦ by
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp (hIJ ▸ FractionalIdeal.mul_mem_mul
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨x, hx, rfl⟩) (huiJ z))
    exact ⟨r, hr⟩
  choose au hau using fun z ↦ hprod_mem a ha_mem z
  choose fiu hfiu using fun j i ↦ hprod_mem (fi j) (hfiI j) i
  have hfiu_sum : ∑ z : t0, fiu z z = 1 := IsFractionRing.injective intValuedSubring (RatFunc ℚ)
    (by rw [map_sum, map_one]; exact (Finset.sum_congr rfl fun z _ ↦ hfiu z z).trans hsum1)
  -- Step 3: Patch local prime avoiders `b_p ∈ I` by CRT to construct the second generator `b ∈ I`.
  obtain ⟨Ds, hDs, hclearDs⟩ := exists_pos_clear_denom_finset (Finset.univ : Finset (t0 × t0))
    (fun p ↦ (fiu p.1 p.2 : ℚ[X]))
  choose uInt huInt using fun p ↦ hclearDs p (Finset.mem_univ p)
  choose bp hbpI hbp_ndvd using fun (p : ℕ) (hp : p ∈ m.primeFactors) ↦
    two_gen_prime_avoidance hfiI hfiu hfiu_sum hDs huInt (Nat.prime_of_mem_primeFactors hp)
  let w' : ℕ → ℕ := fun q ↦ (m / q ^ padicValNat q m) ^ (q ^ padicValNat q m).totient
  let b : intValuedSubring :=
    ∑ q ∈ m.primeFactors.attach, (w' q.1 : intValuedSubring) * bp q.1 q.2
  have hb_mem : b ∈ I := Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_left _ _ (hbpI q.1 q.2)
  choose bu hbu using fun i ↦ hprod_mem b hb_mem i
  -- Step 4: Apply Skolem's theorem to `t = {a u_i} ∪ {b u_i}` to get `1 ∈ (a, b) J`.
  let t : Finset intValuedSubring := Finset.univ.image au ∪ Finset.univ.image bu
  have ht_top : Ideal.span (t : Set intValuedSubring) = ⊤ :=
    two_gen_span_top hm hfiI hm_I_le hsum1 hau hbu rfl hbp_ndvd hprod_mem hbpI
      (fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      (fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine ⟨a, b, le_antisymm ?_ (Ideal.span_le.mpr (by rintro x (rfl | rfl) <;> assumption))⟩
  have h1_abJ : (1 : RatFunc ℚ) ∈
      (Ideal.span ({a, b} : Set intValuedSubring) : FractionalIdeal S (RatFunc ℚ)) * J := by
    have hsub : (Ideal.span (t : Set intValuedSubring) : FractionalIdeal S (RatFunc ℚ)) ≤
        (Ideal.span ({a, b} : Set intValuedSubring) : FractionalIdeal S (RatFunc ℚ)) * J := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hw
      change ι z ∈
        (((Ideal.span ({a, b} : Set intValuedSubring) : FractionalIdeal S (RatFunc ℚ)) * J :
          FractionalIdeal S (RatFunc ℚ)) : Submodule intValuedSubring (RatFunc ℚ))
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun r _ _ h1 ↦ by
          rw [smul_eq_mul, map_mul, ← Algebra.smul_def]; exact Submodule.smul_mem _ r h1) hz
      intro y hy
      rcases Finset.mem_union.mp hy with h1 | h2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        rw [hau i]
        exact FractionalIdeal.mul_mem_mul
          ((FractionalIdeal.mem_coeIdeal _).mpr ⟨a, Ideal.subset_span (by simp), rfl⟩) (huiJ i)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
        rw [hbu i]
        exact FractionalIdeal.mul_mem_mul
          ((FractionalIdeal.mem_coeIdeal _).mpr ⟨b, Ideal.subset_span (by simp), rfl⟩) (huiJ i)
    rw [ht_top, FractionalIdeal.coeIdeal_top] at hsub
    exact hsub (FractionalIdeal.one_mem_one _)
  exact (FractionalIdeal.coeIdeal_le_coeIdeal (RatFunc ℚ)).mp (by
    calc (I : FractionalIdeal S (RatFunc ℚ)) = (I : FractionalIdeal S (RatFunc ℚ)) * 1 :=
          (mul_one _).symm
      _ ≤ (I : FractionalIdeal S (RatFunc ℚ)) *
            ((Ideal.span ({a, b} : Set intValuedSubring) : FractionalIdeal S (RatFunc ℚ)) * J) :=
            mul_le_mul_right (FractionalIdeal.one_le.mpr h1_abJ) _
      _ = (Ideal.span ({a, b} : Set intValuedSubring) : FractionalIdeal S (RatFunc ℚ)) *
            ((I : FractionalIdeal S (RatFunc ℚ)) * J) := by ring
      _ = (Ideal.span ({a, b} : Set intValuedSubring) : FractionalIdeal S (RatFunc ℚ)) := by
            rw [hIJ, mul_one])

end IntValuedPrufer

end PaperLib.NumberTheory.Polynomial
