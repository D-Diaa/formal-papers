/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import TauCeti.Data.Sym.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Orbit Multiplicity Functions, Generating Polynomials, and Base-`p` Digit Decompositions

This module develops foundational structures and identities for symmetric-group orbits on
`Fin n → F` over a finite field `F` of prime-power cardinality `q = p ^ (e + 1)`:

* Prime-power parameters `PaperLib.FiniteField.cardPrime` (`p`),
  `PaperLib.FiniteField.cardExponent` (`e + 1`), and `PaperLib.FiniteField.cardExponentPred` (`e`),
  with `PaperLib.FiniteField.natCard_eq_cardPrime_pow_succ`.
* Orbit multiplicity functions `PaperLib.FiniteField.OrbitWeight F n` sending nonzero elements
  `a : Fˣ` to multiplicities `O.count a : ℕ` with `∑ a : Fˣ, O.count a ≤ n`, the canonical
  equivalence `PaperLib.FiniteField.orbitWeightEquivOrbit` with `S_n`-orbits on `Fin n → F`, orbit
  elementary symmetric values `PaperLib.FiniteField.orbitEsymm` (`s_k(O)`), and generating
  polynomials `PaperLib.FiniteField.genPolyFn` and `PaperLib.FiniteField.genPoly`
  (`G_O(x) = ∏_{a ∈ Fˣ} (1 + a x)^{O(a)} = ∑_{j=0}^n s_j(O) x^j`).
* Base-`p` digit truncation `PaperLib.FiniteField.truncDigits` (`O_{\{k\}}`), high-part remainder
  `PaperLib.FiniteField.remDigits` (`O^{[k]}`), and shifted remainder
  `PaperLib.FiniteField.shiftRemDigits` (`O^{[k]/p^{k+1}}`), establishing the generating polynomial
  factorization `PaperLib.FiniteField.genPoly_eq_mul_remDigits` and Frobenius power identity
  `PaperLib.FiniteField.genPoly_remDigits_eq_pow`, together with digit-by-digit recovery
  `PaperLib.FiniteField.truncDigits_succ_eq_iff` and `PaperLib.FiniteField.truncDigits_log_eq_self`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FiniteField.cardPrime`, `PaperLib.FiniteField.cardExponent`,
  `PaperLib.FiniteField.cardExponentPred`: characteristic prime `p`, prime-power exponent `e + 1`,
  and predecessor `e` of a finite field `F`.
* `PaperLib.FiniteField.OrbitWeight`: multiplicity functions `O : Fˣ → ℕ` with
  `∑ a : Fˣ, O.count a ≤ n`, together with `PaperLib.FiniteField.orbitWeightOfVec`,
  `PaperLib.FiniteField.orbitMultiset`, `PaperLib.FiniteField.orbitWeightRep`, and
  `PaperLib.FiniteField.orbitWeightEquivOrbit`.
* `PaperLib.FiniteField.orbitEsymm`, `PaperLib.FiniteField.genPolyFn`,
  `PaperLib.FiniteField.genPoly`: orbit elementary symmetric values and generating polynomials.
* `PaperLib.FiniteField.truncDigits`, `PaperLib.FiniteField.remDigits`,
  `PaperLib.FiniteField.shiftRemDigits`: base-`p` digit truncation, high-part remainder, and
  shifted remainder of an `OrbitWeight`.

## Main results

* `PaperLib.FiniteField.charP_cardPrime`, `PaperLib.FiniteField.prime_cardPrime`,
  `PaperLib.FiniteField.one_lt_cardPrime`, `PaperLib.FiniteField.pos_cardExponent`,
  `PaperLib.FiniteField.natCard_eq_cardPrime_pow_succ`,
  `PaperLib.FiniteField.cardPrime_dvd_natCard`, `PaperLib.FiniteField.one_lt_natCard`:
  prime-power cardinality bounds and identities for finite fields.
* `PaperLib.FiniteField.orbitWeightOfVec_eq_iff`,
  `PaperLib.FiniteField.orbitWeightEquivOrbit_apply`,
  `PaperLib.FiniteField.orbitWeightEquivOrbit_symm_mk`: bijection between `OrbitWeight F n` and
  `S_n`-orbits on `Fin n → F`.
* `PaperLib.FiniteField.genPoly_eq_sum`, `PaperLib.FiniteField.coeff_genPoly`,
  `PaperLib.FiniteField.genPoly_coeff_zero`, `PaperLib.FiniteField.natDegree_genPoly_le`,
  `PaperLib.FiniteField.genPolyFn_splits`, `PaperLib.FiniteField.genPolyFn_add`: coefficient
  expansion, splitting, and multiplicativity of generating polynomials.
* `PaperLib.FiniteField.genPoly_eq_mul_remDigits`,
  `PaperLib.FiniteField.genPoly_remDigits_eq_pow`,
  `PaperLib.FiniteField.truncDigits_log_eq_self`, `PaperLib.FiniteField.truncDigits_succ_eq_iff`:
  base-`p` generating polynomial factorization, Frobenius power law, stabilization, and digit
  recovery.

## References

* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Ch. 7, doi:10.1007/978-1-4757-2103-4, ISBN
  0-387-97329-X.
* [M. Aigner, *Combinatorial Theory*][aigner1997] (1997), Springer-Verlag, Berlin, Ch. I, Ch. III,
  doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6, MR1434477.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. IV, Section 6; Ch. V,
  Section 5, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

finite field, orbit weight, symmetric group, elementary symmetric polynomial, generating polynomial
-/

public section

open Polynomial
open scoped Polynomial

namespace PaperLib.FiniteField

section PrimePower

/-- Characteristic prime `p` of a field `F` (so `Nat.card F = p ^ (e + 1)` when `F` is finite). -/
noncomputable def cardPrime (F : Type*) [Field F] : ℕ :=
  ringChar F

/-- Definitional unfolding of `cardPrime`. -/
theorem cardPrime_def (F : Type*) [Field F] :
    cardPrime F = ringChar F := by rfl

/-- Prime-power exponent `k` of a finite field `F` (`Nat.card F = cardPrime F ^ k` with `0 < k`),
defined via `Nat.log`. -/
noncomputable def cardExponent (F : Type*) [Field F] : ℕ :=
  Nat.log (cardPrime F) (Nat.card F)

/-- Definitional unfolding of `cardExponent`. -/
theorem cardExponent_def (F : Type*) [Field F] :
    cardExponent F = Nat.log (cardPrime F) (Nat.card F) := by rfl

/-- Exponent predecessor `e` of a finite field `F` so that `Nat.card F = p ^ (e + 1)`. -/
noncomputable def cardExponentPred (F : Type*) [Field F] : ℕ :=
  cardExponent F - 1

/-- Definitional unfolding of `cardExponentPred`. -/
theorem cardExponentPred_def (F : Type*) [Field F] :
    cardExponentPred F = Nat.log (cardPrime F) (Nat.card F) - 1 := by rfl

/-- `F` has characteristic `cardPrime F`. -/
theorem charP_cardPrime (F : Type*) [Field F] : CharP F (cardPrime F) :=
  ringChar.charP F

/-- `cardPrime F` is prime for any finite field `F`. -/
theorem prime_cardPrime (F : Type*) [Field F] [Finite F] : (cardPrime F).Prime := by
  have := Fintype.ofFinite F
  have := charP_cardPrime F
  exact (_root_.FiniteField.card (K := F) (cardPrime F)).choose_spec.1

/-- `1 < cardPrime F` for any finite field `F`. -/
theorem one_lt_cardPrime (F : Type*) [Field F] [Finite F] : 1 < cardPrime F :=
  (prime_cardPrime F).one_lt

private lemma cardExponent_eq_pos_of_finite (F : Type*) [Field F] [Finite F] :
    ∃ k : ℕ+, cardExponent F = (k : ℕ) ∧ Nat.card F = cardPrime F ^ (k : ℕ) := by
  have := Fintype.ofFinite F
  have := charP_cardPrime F
  obtain ⟨k, _, hk⟩ := _root_.FiniteField.card (K := F) (cardPrime F)
  refine ⟨k, ?_, by rw [Nat.card_eq_fintype_card, hk]⟩
  rw [cardExponent, Nat.card_eq_fintype_card, hk, Nat.log_pow (one_lt_cardPrime F)]

/-- `0 < cardExponent F` for any finite field `F`. -/
theorem pos_cardExponent (F : Type*) [Field F] [Finite F] : 0 < cardExponent F := by
  obtain ⟨k, hk, _⟩ := cardExponent_eq_pos_of_finite F
  exact hk ▸ k.pos

/-- Cardinality formula `Nat.card F = cardPrime F ^ (cardExponentPred F + 1)`. -/
theorem natCard_eq_cardPrime_pow_succ (F : Type*) [Field F] [Finite F] :
    Nat.card F = cardPrime F ^ (cardExponentPred F + 1) := by
  obtain ⟨k, hk, hcard⟩ := cardExponent_eq_pos_of_finite F
  rw [cardExponentPred, hk, Nat.sub_add_cancel k.pos, hcard]

/-- `cardPrime F` divides `Nat.card F`. -/
theorem cardPrime_dvd_natCard (F : Type*) [Field F] [Finite F] :
    cardPrime F ∣ Nat.card F := by
  rw [natCard_eq_cardPrime_pow_succ, pow_succ']
  exact dvd_mul_right _ _

/-- `1 < Nat.card F` for any finite field `F`. -/
theorem one_lt_natCard (F : Type*) [Field F] [Finite F] : 1 < Nat.card F := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

end PrimePower

section OrbitWeight

/-- Multiplicity functions `O : Fˣ → ℕ` satisfying `∑ a : Fˣ, O a ≤ n`, parameterizing
`S_n`-orbits on `Fin n → F` over a finite field `F`. -/
@[ext]
structure OrbitWeight (F : Type*) [Field F] [Finite F] (n : ℕ) where
  /-- Multiplicity of each nonzero element `a : Fˣ`. -/
  count : Fˣ → ℕ
  /-- Total nonzero multiplicity is at most `n`. -/
  sum_le : (let _ := Fintype.ofFinite Fˣ; ∑ a : Fˣ, count a) ≤ n

/-- Upper bound `∑ a : Fˣ, O.count a ≤ n` stated with an arbitrary `[Fintype Fˣ]` instance. -/
theorem OrbitWeight.sum_le' {F : Type*} [Field F] [Finite F] {n : ℕ} [Fintype Fˣ]
    (O : OrbitWeight F n) : ∑ a : Fˣ, O.count a ≤ n := by
  convert O.sum_le

/-- Generating polynomial `G_O(x) = ∏_{a ∈ Fˣ} (1 + a * x) ^ O(a)` attached to any multiplicity
function `O : Fˣ → ℕ`. -/
noncomputable def genPolyFn {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ) : F[X] :=
  let _ := Fintype.ofFinite Fˣ
  ∏ a : Fˣ, (1 + C (a : F) * X) ^ O a

/-- Definitional unfolding of `genPolyFn`. -/
theorem genPolyFn_def {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ) :
    genPolyFn O =
      let _ := Fintype.ofFinite Fˣ
      ∏ a : Fˣ, (1 + C (a : F) * X) ^ O a := by rfl

/-- Unfolding of `genPolyFn` with an explicit `[Fintype Fˣ]` instance. -/
theorem genPolyFn_fintype {F : Type*} [Field F] [Finite F] [Fintype Fˣ] (O : Fˣ → ℕ) :
    genPolyFn O = ∏ a : Fˣ, (1 + C (a : F) * X) ^ O a := by
  rw [genPolyFn_def]
  congr!

/-- The constant term of `genPolyFn O` equals `1`. -/
theorem genPolyFn_coeff_zero {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ) :
    (genPolyFn O).coeff 0 = 1 := by
  let _ := Fintype.ofFinite Fˣ
  rw [coeff_zero_eq_eval_zero, genPolyFn_fintype, eval_prod]
  simp [eval_pow, eval_add, eval_mul, eval_C, eval_X]

/-- `genPolyFn O` is nonzero. -/
theorem genPolyFn_ne_zero {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ) :
    genPolyFn O ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : F[X] ↦ p.coeff 0) h0
  rw [genPolyFn_coeff_zero, coeff_zero] at hc
  exact one_ne_zero hc

/-- `genPolyFn O` splits into linear factors over `F`. -/
theorem genPolyFn_splits {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ) :
    (genPolyFn O).Splits := by
  let _ := Fintype.ofFinite Fˣ
  rw [genPolyFn_fintype]
  refine Splits.prod fun a _ ↦ Splits.pow ?_ (O a)
  have hlin : 1 + C (a : F) * X = C (a : F) * (X - C (-(a : F)⁻¹)) := by
    rw [map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_inv_cancel₀ a.ne_zero, map_one, add_comm]
  rw [hlin]
  exact (Splits.X_sub_C _).C_mul _

/-- Pointwise addition of multiplicity functions corresponds to polynomial multiplication under
`genPolyFn`. -/
theorem genPolyFn_add {F : Type*} [Field F] [Finite F] (O P : Fˣ → ℕ) :
    genPolyFn (fun a ↦ O a + P a) = genPolyFn O * genPolyFn P := by
  let _ := Fintype.ofFinite Fˣ
  rw [genPolyFn_fintype, genPolyFn_fintype, genPolyFn_fintype, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ pow_add _ _ _

/-- The multiplicity function in `OrbitWeight F n` associated with a vector `v : Fin n → F`. -/
noncomputable def orbitWeightOfVec {F : Type*} [Field F] [Finite F] {n : ℕ} (v : Fin n → F) :
    OrbitWeight F n :=
  let _ := Fintype.ofFinite Fˣ
  let _ := Classical.decEq F
  { count := fun a ↦ ((Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F))).card
    sum_le := by
      have hdisj : ((Finset.univ : Finset Fˣ) : Set Fˣ).PairwiseDisjoint
          (fun a : Fˣ ↦ (Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F))) := by
        intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hia hib
        rw [Finset.mem_filter] at hia hib
        exact hab (Units.ext (hia.2.symm.trans hib.2))
      have hcard :
          (∑ a : Fˣ, ((Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F))).card) =
            ((Finset.univ : Finset Fˣ).biUnion
              fun a : Fˣ ↦ (Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F))).card :=
        (Finset.card_biUnion hdisj).symm
      rw [hcard]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n) }

/-- The `a`-th count of `orbitWeightOfVec v` equals the multiplicity of `(a : F)` in the coordinate
multiset of `v`. -/
@[simp]
theorem orbitWeightOfVec_count {F : Type*} [Field F] [Finite F] {n : ℕ} (v : Fin n → F)
    (a : Fˣ) :
    (orbitWeightOfVec v).count a =
      let _ := Classical.decEq F
      Multiset.count (a : F) (Finset.univ.val.map v) := by
  classical
  change ((Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F))).card = _
  rw [Multiset.count_map]
  have hflt : (Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = (a : F)) =
      (Finset.univ : Finset (Fin n)).filter (fun i ↦ (a : F) = v i) := by
    ext i
    simp [eq_comm]
  rw [hflt]
  rfl

/-- Representative multiset over `F` associated with `O : OrbitWeight F n`, consisting of
`O.count a` copies of each `a : Fˣ` and `n - ∑ a, O.count a` copies of `0`. -/
noncomputable def orbitMultiset {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    Multiset F :=
  let _ := Fintype.ofFinite Fˣ
  Multiset.replicate (n - ∑ a : Fˣ, O.count a) (0 : F) +
    ∑ a : Fˣ, Multiset.replicate (O.count a) (a : F)

/-- Definitional unfolding of `orbitMultiset`. -/
theorem orbitMultiset_def {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    orbitMultiset O =
      let _ := Fintype.ofFinite Fˣ
      Multiset.replicate (n - ∑ a : Fˣ, O.count a) (0 : F) +
        ∑ a : Fˣ, Multiset.replicate (O.count a) (a : F) := by rfl

/-- The cardinality of `orbitMultiset O` equals `n`. -/
theorem orbitMultiset_card {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    (orbitMultiset O).card = n := by
  let _ := Fintype.ofFinite Fˣ
  rw [orbitMultiset_def, Multiset.card_add, Multiset.card_replicate, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  exact Nat.sub_add_cancel O.sum_le

/-- The multiplicity of `(a : F)` in `orbitMultiset O` is `O.count a`. -/
theorem count_orbitMultiset_unit {F : Type*} [Field F] [Finite F] [DecidableEq F] {n : ℕ}
    (O : OrbitWeight F n) (a : Fˣ) :
    (orbitMultiset O).count (a : F) = O.count a := by
  classical
  let _ := Fintype.ofFinite Fˣ
  rw [orbitMultiset_def, Multiset.count_add, Multiset.count_replicate,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (a.ne_zero h.symm)), zero_add, Multiset.count_sum']
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    rw [Multiset.count_replicate,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hba (Units.ext h)))]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

private lemma multiset_card_eq_count_zero_add_sum_units {F : Type*} [Field F] [DecidableEq F]
    [Fintype Fˣ] (s : Multiset F) :
    s.card = s.count 0 + ∑ a : Fˣ, s.count (a : F) := by
  have heq : s = Multiset.replicate (s.count 0) 0 +
      ∑ a : Fˣ, Multiset.replicate (s.count (a : F)) (a : F) := by
    ext y
    rw [Multiset.count_add, Multiset.count_sum']
    by_cases hy : y = 0
    · subst hy
      rw [Multiset.count_replicate, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        Finset.sum_eq_zero, add_zero]
      intro a _
      rw [Multiset.count_replicate, ite_eq_right_iff.mpr (fun h ↦ False.elim (a.ne_zero h))]
    · rw [Multiset.count_replicate, ite_eq_right_iff.mpr (fun h ↦ False.elim (hy h.symm)),
        zero_add]
      let u : Fˣ := Units.mk0 y hy
      rw [Finset.sum_eq_single u]
      · simp [u]
      · intro b _ hbu
        rw [Multiset.count_replicate,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hbu (Units.ext (by simp [u, h]))))]
      · intro hu
        exact False.elim (hu (Finset.mem_univ u))
  have hcard := congrArg Multiset.card heq
  simpa [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate] using hcard

/-- `orbitMultiset (orbitWeightOfVec v)` recovers the coordinate multiset of `v`. -/
theorem orbitMultiset_orbitWeightOfVec {F : Type*} [Field F] [Finite F] {n : ℕ} (v : Fin n → F) :
    orbitMultiset (orbitWeightOfVec v) = Finset.univ.val.map v := by
  classical
  let _ := Fintype.ofFinite Fˣ
  ext x
  by_cases hx : x = 0
  · subst hx
    have h1 := multiset_card_eq_count_zero_add_sum_units (orbitMultiset (orbitWeightOfVec v))
    have h2 := multiset_card_eq_count_zero_add_sum_units (Finset.univ.val.map v)
    rw [orbitMultiset_card] at h1
    simp only [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin] at h2
    simp only [count_orbitMultiset_unit, orbitWeightOfVec_count] at h1
    omega
  · let u : Fˣ := Units.mk0 x hx
    have hu : (u : F) = x := rfl
    rw [← hu, count_orbitMultiset_unit, orbitWeightOfVec_count]

/-- A vector `v : Fin n → F` representing `O : OrbitWeight F n`. -/
noncomputable def orbitWeightRep {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    Fin n → F :=
  let s : Sym F n := ⟨orbitMultiset O, orbitMultiset_card O⟩
  Classical.choose (Sym.ofFn_surjective s)

private lemma map_univ_val_eq_coe_ofFn {α : Type*} {n : ℕ} (v : Fin n → α) :
    Finset.univ.val.map v = (Sym.ofFn v : Multiset α) := by
  rw [Sym.coe_ofFn, Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]

/-- The coordinate multiset of `orbitWeightRep O` is `orbitMultiset O`. -/
theorem orbitMultiset_eq_map_orbitWeightRep {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) :
    Finset.univ.val.map (orbitWeightRep O) = orbitMultiset O := by
  have hspec := Classical.choose_spec
    (Sym.ofFn_surjective (⟨orbitMultiset O, orbitMultiset_card O⟩ : Sym F n))
  rw [map_univ_val_eq_coe_ofFn]
  exact congrArg (fun s : Sym F n ↦ (s : Multiset F)) hspec

/-- `orbitWeightRep O` is a right inverse to `orbitWeightOfVec`. -/
theorem orbitWeightOfVec_orbitWeightRep {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) :
    orbitWeightOfVec (orbitWeightRep O) = O := by
  classical
  ext a
  rw [orbitWeightOfVec_count, orbitMultiset_eq_map_orbitWeightRep, count_orbitMultiset_unit]

/-- Two vectors lie in the same `S_n`-orbit iff their `OrbitWeight` functions agree. -/
theorem orbitWeightOfVec_eq_iff {F : Type*} [Field F] [Finite F] {n : ℕ} (v w : Fin n → F) :
    orbitWeightOfVec v = orbitWeightOfVec w ↔ ∃ π : Equiv.Perm (Fin n), v ∘ ⇑π = w := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hm : Finset.univ.val.map v = Finset.univ.val.map w := by
      rw [← orbitMultiset_orbitWeightOfVec v, ← orbitMultiset_orbitWeightOfVec w, h]
    rw [map_univ_val_eq_coe_ofFn, map_univ_val_eq_coe_ofFn] at hm
    exact Sym.ofFn_eq_ofFn_iff.mp (Sym.coe_injective hm)
  · rintro ⟨π, rfl⟩
    ext a
    rw [orbitWeightOfVec_count, orbitWeightOfVec_count, map_univ_val_eq_coe_ofFn,
      map_univ_val_eq_coe_ofFn, Sym.ofFn_comp_perm]

/-- Canonical bijection between `OrbitWeight F n` and the `S_n`-orbit quotient
`Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → F))`. -/
noncomputable def orbitWeightEquivOrbit (F : Type*) [Field F] [Finite F] (n : ℕ) :
    OrbitWeight F n ≃ Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))ᵈᵐᵃ (Fin n → F)) where
  toFun O := Quotient.mk _ (orbitWeightRep O)
  invFun := Quotient.lift orbitWeightOfVec fun v w h ↦ by
    obtain ⟨g, hg⟩ := (MulAction.orbitRel_apply (G := (Equiv.Perm (Fin n))ᵈᵐᵃ)).mp h
    refine (orbitWeightOfVec_eq_iff v w).mpr ⟨(DomMulAct.mk.symm g)⁻¹, funext fun i ↦ ?_⟩
    have hgi := congrFun hg ((DomMulAct.mk.symm g)⁻¹ i)
    simpa [DomMulAct.smul_apply] using hgi.symm
  left_inv O := orbitWeightOfVec_orbitWeightRep O
  right_inv q := Quotient.inductionOn q fun v ↦ by
    dsimp only
    obtain ⟨π, hπ⟩ := (orbitWeightOfVec_eq_iff (orbitWeightRep (orbitWeightOfVec v)) v).mp
      (orbitWeightOfVec_orbitWeightRep (orbitWeightOfVec v))
    refine Quotient.sound ((MulAction.orbitRel_apply (G := (Equiv.Perm (Fin n))ᵈᵐᵃ)).mpr
      ⟨DomMulAct.mk π⁻¹, funext fun i ↦ ?_⟩)
    simpa [DomMulAct.smul_apply] using (congrFun hπ (π⁻¹ i)).symm

/-- Forward application of `orbitWeightEquivOrbit`. -/
@[simp]
theorem orbitWeightEquivOrbit_apply (F : Type*) [Field F] [Finite F] (n : ℕ)
    (O : OrbitWeight F n) :
    orbitWeightEquivOrbit F n O = Quotient.mk _ (orbitWeightRep O) := by rfl

/-- Inverse application of `orbitWeightEquivOrbit` on a quotient class. -/
@[simp]
theorem orbitWeightEquivOrbit_symm_mk (F : Type*) [Field F] [Finite F] (n : ℕ) (v : Fin n → F) :
    (orbitWeightEquivOrbit F n).symm (Quotient.mk _ v) = orbitWeightOfVec v := by rfl

/-- Value `s_k(O)` of the `k`-th elementary symmetric polynomial on the `S_n`-orbit
`O : OrbitWeight F n`. Equals `1` for `k = 0` and `0` for `k > n`. -/
noncomputable def orbitEsymm {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) : F :=
  (orbitMultiset O).esymm k

/-- Definitional unfolding of `orbitEsymm`. -/
theorem orbitEsymm_def {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) :
    orbitEsymm O k = (orbitMultiset O).esymm k := by rfl

/-- `orbitEsymm O 0 = 1`. -/
@[simp]
theorem orbitEsymm_zero {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    orbitEsymm O 0 = 1 := by
  rw [orbitEsymm_def, Multiset.esymm_zero]

/-- `orbitEsymm O k = 0` whenever `n < k`. -/
theorem orbitEsymm_eq_zero_of_lt {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (O : OrbitWeight F n) (hk : n < k) : orbitEsymm O k = 0 := by
  rw [orbitEsymm_def]
  exact Multiset.esymm_of_card_lt ((orbitMultiset_card O).symm ▸ hk)

/-- Evaluating `MvPolynomial.esymm (Fin n) F k` at `v` equals
`orbitEsymm (orbitWeightOfVec v) k`. -/
@[simp]
theorem orbitEsymm_orbitWeightOfVec {F : Type*} [Field F] [Finite F] {n : ℕ}
    (v : Fin n → F) (k : ℕ) :
    orbitEsymm (orbitWeightOfVec v) k = MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) F k) := by
  rw [orbitEsymm_def, orbitMultiset_orbitWeightOfVec, MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- Evaluating `MvPolynomial.esymm (Fin n) F k` at `orbitWeightRep O` yields `orbitEsymm O k`. -/
theorem aeval_esymm_orbitWeightRep {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) :
    MvPolynomial.aeval (orbitWeightRep O) (MvPolynomial.esymm (Fin n) F k) = orbitEsymm O k := by
  rw [← orbitEsymm_orbitWeightOfVec, orbitWeightOfVec_orbitWeightRep]

/-- Generating polynomial `G_O(x) = ∑_{j=0}^n s_j(O) x^j = ∏_{a ∈ Fˣ} (1 + a x)^{O(a)}` for
`O : OrbitWeight F n`. -/
noncomputable def genPoly {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) : F[X] :=
  genPolyFn O.count

/-- Definitional unfolding of `genPoly`. -/
theorem genPoly_def {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    genPoly O = genPolyFn O.count := by rfl

private lemma prod_one_add_C_mul_X_eq_sum_esymm {R : Type*} [CommSemiring R] (s : Multiset R) :
    (s.map fun x : R ↦ 1 + C x * X).prod =
      ∑ j ∈ Finset.range (s.card + 1), C (s.esymm j) * X ^ j := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, add_mul, one_mul,
      Finset.mul_sum]
    have hmul :
        (∑ j ∈ Finset.range (s.card + 1), C a * X * (C (s.esymm j) * X ^ j)) =
          ∑ j ∈ Finset.range (s.card + 1), C (a * s.esymm j) * X ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul]
        simp only [mul_assoc, mul_left_comm X (C (s.esymm j)), ← pow_succ']
    rw [hmul, Finset.sum_range_succ', Finset.sum_range_succ _ (s.card),
      Finset.sum_range_succ' (fun j ↦ C ((a ::ₘ s).esymm j) * X ^ j) (s.card + 1),
      Finset.sum_range_succ (fun j ↦ C ((a ::ₘ s).esymm (j + 1)) * X ^ (j + 1)) s.card,
      Multiset.esymm_zero, Multiset.esymm_zero, Multiset.esymm_cons,
      Multiset.esymm_of_card_lt (Nat.lt_succ_self s.card), zero_add]
    have hmid :
        (∑ j ∈ Finset.range s.card, C (s.esymm (j + 1)) * X ^ (j + 1)) +
          ∑ j ∈ Finset.range s.card, C (a * s.esymm j) * X ^ (j + 1) =
          ∑ j ∈ Finset.range s.card, C ((a ::ₘ s).esymm (j + 1)) * X ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_mul, ← map_add, Multiset.esymm_cons]
    rw [← hmid]
    abel

/-- Expansion of `genPoly O` in terms of `orbitEsymm O j`:
`genPoly O = ∑ j ∈ Finset.range (n + 1), C (orbitEsymm O j) * X ^ j`. -/
theorem genPoly_eq_sum {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    genPoly O = ∑ j ∈ Finset.range (n + 1), C (orbitEsymm O j) * X ^ j := by
  classical
  let _ := Fintype.ofFinite Fˣ
  have hprod : genPoly O = ((orbitMultiset O).map fun x : F ↦ 1 + C x * X).prod := by
    rw [genPoly_def, genPolyFn_fintype, orbitMultiset_def, Multiset.map_add, Multiset.prod_add,
      Multiset.map_replicate, Multiset.prod_replicate, map_zero, zero_mul, add_zero, one_pow,
      one_mul]
    have hprod_sum :
        ((∑ a : Fˣ, Multiset.replicate (O.count a) (a : F)).map
            (fun x : F ↦ 1 + C x * X)).prod =
          ∏ a : Fˣ, (1 + C (a : F) * X) ^ O.count a := by
      have hmap :
          (∑ a : Fˣ, Multiset.replicate (O.count a) (a : F)).map (fun x : F ↦ 1 + C x * X) =
            ∑ a : Fˣ, (Multiset.replicate (O.count a) (a : F)).map (fun x : F ↦ 1 + C x * X) :=
        map_sum (Multiset.mapAddMonoidHom fun x : F ↦ 1 + C x * X) _ _
      rw [hmap, Multiset.prod_sum]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [Multiset.map_replicate, Multiset.prod_replicate]
    exact hprod_sum.symm
  rw [hprod, prod_one_add_C_mul_X_eq_sum_esymm, orbitMultiset_card]
  rfl

/-- The `j`-th coefficient of `genPoly O` is `orbitEsymm O j`. -/
@[simp]
theorem coeff_genPoly {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) (j : ℕ) :
    (genPoly O).coeff j = orbitEsymm O j := by
  rw [genPoly_eq_sum]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hj : j ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hbj h.symm)
    · intro hnot
      exact False.elim (hnot hj)
  · rw [Finset.sum_eq_zero]
    · exact (orbitEsymm_eq_zero_of_lt O (Nat.lt_of_not_ge fun h ↦
        hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))).symm
    · intro b hb
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hj (h ▸ hb))

/-- The constant term of `genPoly O` is `1`. -/
theorem genPoly_coeff_zero {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    (genPoly O).coeff 0 = 1 := by
  simp

/-- The degree of `genPoly O` is at most `n`. -/
theorem natDegree_genPoly_le {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n) :
    (genPoly O).natDegree ≤ n := by
  rw [genPoly_eq_sum]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun j hj ↦ ?_⟩
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

end OrbitWeight

section BasePDigits

/-- Base-`p` digit truncation `O_{\{k\}}(a) = O(a) % p ^ (k + 1)` of `O : OrbitWeight F n`. -/
noncomputable def truncDigits {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) : OrbitWeight F n :=
  let _ := Fintype.ofFinite Fˣ
  { count := fun a ↦ O.count a % cardPrime F ^ (k + 1)
    sum_le := (Finset.sum_le_sum fun a _ ↦ Nat.mod_le (O.count a) _).trans O.sum_le }

/-- Definitional unfolding of `truncDigits`. -/
theorem truncDigits_def {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) :
    truncDigits O k =
      let _ := Fintype.ofFinite Fˣ
      { count := fun a ↦ O.count a % cardPrime F ^ (k + 1)
        sum_le := (Finset.sum_le_sum fun a _ ↦ Nat.mod_le (O.count a) _).trans O.sum_le } := by
  rfl

/-- Pointwise multiplicity of `truncDigits O k`. -/
@[simp]
theorem truncDigits_count {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) (a : Fˣ) :
    (truncDigits O k).count a = O.count a % cardPrime F ^ (k + 1) := by rfl

/-- High-part remainder `O^{[k]}(a) = O(a) - O_{\{k\}}(a)` of `O : OrbitWeight F n`. -/
noncomputable def remDigits {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) : OrbitWeight F n :=
  let _ := Fintype.ofFinite Fˣ
  { count := fun a ↦ O.count a - (truncDigits O k).count a
    sum_le := (Finset.sum_le_sum fun a _ ↦ Nat.sub_le (O.count a) _).trans O.sum_le }

/-- Definitional unfolding of `remDigits`. -/
theorem remDigits_def {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) :
    remDigits O k =
      let _ := Fintype.ofFinite Fˣ
      { count := fun a ↦ O.count a - (truncDigits O k).count a
        sum_le := (Finset.sum_le_sum fun a _ ↦ Nat.sub_le (O.count a) _).trans O.sum_le } := by
  rfl

/-- Pointwise multiplicity of `remDigits O k`. -/
@[simp]
theorem remDigits_count {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) (a : Fˣ) :
    (remDigits O k).count a = O.count a - O.count a % cardPrime F ^ (k + 1) := by rfl

/-- Shifted remainder `O^{[k]/p^{k+1}}(a) = O^{[k]}(a) / p ^ (k + 1) = O(a) / p ^ (k + 1)`. -/
noncomputable def shiftRemDigits {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) : OrbitWeight F n :=
  let _ := Fintype.ofFinite Fˣ
  { count := fun a ↦ O.count a / cardPrime F ^ (k + 1)
    sum_le := (Finset.sum_le_sum fun a _ ↦ Nat.div_le_self (O.count a) _).trans O.sum_le }

/-- Definitional unfolding of `shiftRemDigits`. -/
theorem shiftRemDigits_def {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) :
    shiftRemDigits O k =
      let _ := Fintype.ofFinite Fˣ
      { count := fun a ↦ O.count a / cardPrime F ^ (k + 1)
        sum_le := (Finset.sum_le_sum fun a _ ↦ Nat.div_le_self (O.count a) _).trans O.sum_le } := by
  rfl

/-- Pointwise multiplicity of `shiftRemDigits O k`. -/
@[simp]
theorem shiftRemDigits_count {F : Type*} [Field F] [Finite F] {n : ℕ} (O : OrbitWeight F n)
    (k : ℕ) (a : Fˣ) :
    (shiftRemDigits O k).count a = O.count a / cardPrime F ^ (k + 1) := by rfl

/-- Decomposition `O(a) = O_{\{k\}}(a) + O^{[k]}(a)`. -/
theorem count_eq_truncDigits_add_remDigits {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) (a : Fˣ) :
    O.count a = (truncDigits O k).count a + (remDigits O k).count a := by
  simp only [truncDigits_count, remDigits_count]
  exact (Nat.add_sub_of_le (Nat.mod_le (O.count a) _)).symm

/-- Scaling identity `O^{[k]}(a) = p^{k+1} * O^{[k]/p^{k+1}}(a)`. -/
theorem remDigits_count_eq_mul_shiftRemDigits {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) (a : Fˣ) :
    (remDigits O k).count a = cardPrime F ^ (k + 1) * (shiftRemDigits O k).count a := by
  simp only [remDigits_count, shiftRemDigits_count]
  have h := Nat.div_add_mod (O.count a) (cardPrime F ^ (k + 1))
  omega

/-- Multiplicative factorization `G_O(x) = G_{O_{\{k\}}}(x) * G_{O^{[k]}}(x)`. -/
theorem genPoly_eq_mul_remDigits {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) :
    genPoly O = genPoly (truncDigits O k) * genPoly (remDigits O k) := by
  let _ := Fintype.ofFinite Fˣ
  rw [genPoly_def, genPoly_def, genPoly_def, genPolyFn_fintype, genPolyFn_fintype,
    genPolyFn_fintype, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← pow_add, ← count_eq_truncDigits_add_remDigits]

/-- Frobenius power identity `G_{O^{[k]}}(x) = G_{O^{[k]/p^{k+1}}}(x) ^ (p ^ (k + 1))`. -/
theorem genPoly_remDigits_eq_pow {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) (k : ℕ) :
    genPoly (remDigits O k) = genPoly (shiftRemDigits O k) ^ (cardPrime F ^ (k + 1)) := by
  let _ := Fintype.ofFinite Fˣ
  rw [genPoly_def, genPoly_def, genPolyFn_fintype, genPolyFn_fintype, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [remDigits_count_eq_mul_shiftRemDigits, pow_mul, pow_right_comm]

/-- Truncation `O_{\{k\}}` at `k = Nat.log p n` recovers `O`. -/
theorem truncDigits_log_eq_self {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O : OrbitWeight F n) :
    truncDigits O (Nat.log (cardPrime F) n) = O := by
  let _ := Fintype.ofFinite Fˣ
  ext a
  rw [truncDigits_count, Nat.mod_eq_of_lt]
  have hle : O.count a ≤ n :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans O.sum_le
  exact hle.trans_lt (Nat.lt_pow_succ_log_self (one_lt_cardPrime F) n)

private lemma mod_pow_succ_eq_iff {p : ℕ} (hp : 0 < p) (m m' k : ℕ) :
    m % p ^ (k + 1 + 1) = m' % p ^ (k + 1 + 1) ↔
      m % p ^ (k + 1) = m' % p ^ (k + 1) ∧ (m / p ^ (k + 1)) % p = (m' / p ^ (k + 1)) % p := by
  have hpow_pos : 0 < p ^ (k + 1) := pow_pos hp (k + 1)
  have hsplit (x : ℕ) : x % p ^ (k + 1 + 1) =
      x % p ^ (k + 1) + p ^ (k + 1) * ((x / p ^ (k + 1)) % p) := by
    rw [pow_succ, Nat.mod_mul, add_comm]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ by rw [hsplit m, hsplit m', hlo, hhi]⟩
  · have hdvd : p ^ (k + 1) ∣ p ^ (k + 1 + 1) := ⟨p, pow_succ p (k + 1)⟩
    calc
      m % p ^ (k + 1) = (m % p ^ (k + 1 + 1)) % p ^ (k + 1) :=
        (Nat.mod_mod_of_dvd m hdvd).symm
      _ = (m' % p ^ (k + 1 + 1)) % p ^ (k + 1) := by rw [h]
      _ = m' % p ^ (k + 1) := Nat.mod_mod_of_dvd m' hdvd
  · have hdiv (x : ℕ) : (x / p ^ (k + 1)) % p = (x % p ^ (k + 1 + 1)) / p ^ (k + 1) := by
      rw [hsplit x, mul_comm, Nat.add_mul_div_right _ _ hpow_pos,
        Nat.div_eq_of_lt (Nat.mod_lt x hpow_pos), zero_add]
    rw [hdiv m, hdiv m', h]

/-- Digit-by-digit equivalence for base-`p` truncations: `O_{\{k+1\}} = P_{\{k+1\}}` iff
`O_{\{k\}} = P_{\{k\}}` and the `(k + 1)`-st base-`p` digits of `O(a)` and `P(a)` agree for all
`a : Fˣ`. -/
theorem truncDigits_succ_eq_iff {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O P : OrbitWeight F n) (k : ℕ) :
    truncDigits O (k + 1) = truncDigits P (k + 1) ↔
      truncDigits O k = truncDigits P k ∧
        ∀ a : Fˣ, (O.count a / cardPrime F ^ (k + 1)) % cardPrime F =
          (P.count a / cardPrime F ^ (k + 1)) % cardPrime F := by
  rw [OrbitWeight.ext_iff, OrbitWeight.ext_iff, funext_iff, funext_iff]
  simp only [truncDigits_count]
  simp_rw [mod_pow_succ_eq_iff (prime_cardPrime F).pos]
  exact forall_and

end BasePDigits

section NonVacuity

-- Concrete check over `ZMod 3` (`n = 4`): `v = (1, 1, 1, 1)` gives `O(1) = 4`,
-- `O_{\{0\}}(1) = 1`, `O^{[0]/3}(1) = 1`, and `G_O = G_{O_{\{0\}}} * G_{O^{[0]/3}} ^ 3`.
example :
    ∃ O : OrbitWeight (ZMod 3) 4,
      O.count 1 = 4 ∧
      (truncDigits O 0).count 1 = 1 ∧
      (shiftRemDigits O 0).count 1 = 1 ∧
      genPoly O = genPoly (truncDigits O 0) * genPoly (shiftRemDigits O 0) ^ 3 := by
  let v : Fin 4 → ZMod 3 := fun _ ↦ (1 : ZMod 3)
  let O : OrbitWeight (ZMod 3) 4 := orbitWeightOfVec v
  have hcp : cardPrime (ZMod 3) = 3 := by
    rw [cardPrime_def, ZMod.ringChar_zmod_n]
  have h1 : O.count 1 = 4 := by
    dsimp only [O]
    rw [orbitWeightOfVec_count]
    simp [v]
  refine ⟨O, h1, ?_, ?_, ?_⟩
  · simp [truncDigits_count, h1, hcp]
  · simp [shiftRemDigits_count, h1, hcp]
  · rw [genPoly_eq_mul_remDigits O 0, genPoly_remDigits_eq_pow O 0, hcp, pow_one]

end NonVacuity

end PaperLib.FiniteField
