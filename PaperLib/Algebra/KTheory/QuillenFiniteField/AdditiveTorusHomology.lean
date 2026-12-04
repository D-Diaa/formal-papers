/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveGroupAlgebra

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Equiv
import Mathlib.RepresentationTheory.Homological.Resolution
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Homological.GroupHomology.ChangeOfGroups
import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor

/-!
# Torus Action on Mod-`p` Group Homology of Finite-Field Vector Groups

This module proves Quillen's Lemma 11 (Annals of Mathematics 96 (1972), Section 11): for a finite
field `K` of prime characteristic `p = ringChar K` and cardinality `p ^ m`, the multiplicative
group `Kˣ` acts by scalar multiplication on the additive vector group `K^s`, and there exists a
generator `t ∈ Kˣ` such that `t_* - id` is an automorphism of `H_b(K^s; K)` in every degree
`1 ≤ b < (p - 1) * m`.

## Proof strategy

Building on the `Kˣ`-eigenbasis `koszulMonomBasis` of `K[K^s]` from
`PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveGroupAlgebra`, we construct the tensor
product of the `2`-periodic free resolutions of `K[y_i]/(y_i^p)` as a `Kˣ`-equivariant free
`K[K^s]`-resolution `koszulResolution` of the trivial representation `K`. Its coinvariant
differentials vanish identically, so a generator `t ∈ Kˣ` acts diagonally on `H_b(K^s; K)` with
eigenvalues `t^{w(d)} ≠ 1` whenever `1 ≤ b < (p - 1) * m`.

## Main results

* `isIso_mulAddHom_sub_id_groupHomology`

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) 96 (1972), 552–586, Section 11 (Lemma 11).
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, GSM 145, AMS, 2013, Ch. IV.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped MonoidAlgebra
open PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveGroupAlgebra

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveTorusHomology

/-! ## 1. Equivariant Koszul-Periodic Resolution of `K` over `K[K^s]` -/

section KoszulResolution

private abbrev KoszulDeg (N n : ℕ) : Type :=
  { d : Fin N → ℕ // ∑ i : Fin N, d i = n }

private def koszulSign {K : Type} [Field K] {N : ℕ} (d : Fin N → ℕ) (i : Fin N) : K :=
  (-1 : K) ^ (∑ j ∈ Finset.univ.filter (· < i), d j)

private def koszulCoeffExp (p k : ℕ) : ℕ :=
  if k % 2 = 1 then 1 else p - 1

private def koszulCoeff {K : Type} [Field K] [Fintype K] (s m : ℕ) (i : Fin (s * m)) (k : ℕ) :
    MonoidAlgebra K (Multiplicative (Fin s → K)) :=
  koszulElem (K := K) s m i ^ koszulCoeffExp (ringChar K) k

private lemma augHom_koszulCoeff {K : Type} [Field K] [Fintype K] (s m : ℕ) (i : Fin (s * m))
    (k : ℕ) : augHom (K := K) s (koszulCoeff (K := K) s m i k) = 0 := by
  have hp2 : 2 ≤ ringChar K := (ringChar_prime_of_finiteField K).two_le
  rw [koszulCoeff, map_pow, augHom_koszulElem, zero_pow]
  unfold koszulCoeffExp
  split_ifs <;> omega

private def decDeg {N n : ℕ} (d : KoszulDeg N (n + 1)) (i : Fin N) (hi : 0 < d.1 i) :
    KoszulDeg N n :=
  ⟨Function.update d.1 i (d.1 i - 1), by
    have hsum := d.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum ⊢
    rw [Function.update_self, Finset.sum_congr rfl fun j hj ↦
      Function.update_of_ne (Finset.mem_erase.1 hj).1 _ _]
    omega⟩

private def incDeg {N n : ℕ} (d : KoszulDeg N n) (i : Fin N) : KoszulDeg N (n + 1) :=
  ⟨Function.update d.1 i (d.1 i + 1), by
    have hsum := d.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum ⊢
    rw [Function.update_self, Finset.sum_congr rfl fun j hj ↦
      Function.update_of_ne (Finset.mem_erase.1 hj).1 _ _]
    omega⟩

private lemma decDeg_incDeg {N n : ℕ} (d : KoszulDeg N n) (i : Fin N)
    (hi : 0 < (incDeg d i).1 i) : decDeg (incDeg d i) i hi = d := by
  apply Subtype.ext
  funext l
  by_cases h : l = i
  · subst h
    simp [decDeg, incDeg]
  · simp [decDeg, incDeg]

private lemma incDeg_decDeg {N n : ℕ} (d : KoszulDeg N (n + 1)) (i : Fin N) (hi : 0 < d.1 i) :
    incDeg (decDeg d i hi) i = d := by
  apply Subtype.ext
  funext l
  by_cases h : l = i
  · subst h
    simp only [incDeg, decDeg, Function.update_self]
    omega
  · simp [incDeg, decDeg, h]

private lemma koszulSign_dec_of_lt {K : Type} [Field K] {N : ℕ} {d : Fin N → ℕ} {i j : Fin N}
    (hij : i < j) (hi : 0 < d i) :
    koszulSign (K := K) (Function.update d i (d i - 1)) j = -koszulSign (K := K) d j := by
  unfold koszulSign
  have himem : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.2 ⟨Finset.mem_univ i, hij⟩
  have h1 : ∑ l ∈ Finset.univ.filter (· < j), Function.update d i (d i - 1) l + 1 =
      ∑ l ∈ Finset.univ.filter (· < j), d l := by
    rw [← Finset.add_sum_erase _ _ himem, ← Finset.add_sum_erase _ d himem, Function.update_self,
      Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.mem_erase.1 hl).1 _ _]
    omega
  rw [← h1, pow_succ]
  ring

private lemma koszulSign_dec_of_gt {K : Type} [Field K] {N : ℕ} {d : Fin N → ℕ} {i j : Fin N}
    (hji : j < i) :
    koszulSign (K := K) (Function.update d i (d i - 1)) j = koszulSign (K := K) d j := by
  unfold koszulSign
  congr 1
  exact Finset.sum_congr rfl fun l hl ↦
    Function.update_of_ne (ne_of_lt (lt_trans (Finset.mem_filter.1 hl).2 hji)) _ _

private lemma koszulSign_inc_of_lt {K : Type} [Field K] {N : ℕ} {d : Fin N → ℕ} {i j : Fin N}
    (hij : i < j) :
    koszulSign (K := K) (Function.update d i (d i + 1)) j = -koszulSign (K := K) d j := by
  unfold koszulSign
  have himem : i ∈ Finset.univ.filter (· < j) := Finset.mem_filter.2 ⟨Finset.mem_univ i, hij⟩
  have h1 : ∑ l ∈ Finset.univ.filter (· < j), Function.update d i (d i + 1) l =
      ∑ l ∈ Finset.univ.filter (· < j), d l + 1 := by
    rw [← Finset.add_sum_erase _ _ himem, ← Finset.add_sum_erase _ d himem, Function.update_self,
      Finset.sum_congr rfl fun l hl ↦ Function.update_of_ne (Finset.mem_erase.1 hl).1 _ _]
    omega
  rw [h1, pow_succ]
  ring

private lemma freeLift_single_mul {K : Type} [Field K] {G : Type} [CommGroup G] {α β : Type}
    (φ : α → (β →₀ MonoidAlgebra K G)) (d : α) (a : MonoidAlgebra K G) :
    (Rep.freeLift K G (Rep.free K G β) φ).hom (Finsupp.single d a) =
      Finsupp.mapRange (a * ·) (mul_zero a) (φ d) := by
  induction a using monoidAlgebra_induction with
  | h0 =>
    rw [Finsupp.single_zero, map_zero]
    ext d'
    simp
  | hadd x y hx hy =>
    rw [Finsupp.single_add, map_add, hx, hy]
    ext d'
    simp [add_mul]
  | hsingle g r =>
    change Representation.freeLift (Representation.free K G β) φ
      (Finsupp.single d (MonoidAlgebra.single g r)) = _
    rw [Representation.freeLift_single_single]
    refine Finsupp.induction (φ d) (by simp) fun d' b x hx hb ih ↦ ?_
    rw [map_add, smul_add, Finsupp.mapRange_add (fun _ _ ↦ mul_add _ _ _), ih]
    congr 1
    rw [Finsupp.mapRange_single]
    clear hx hb ih x
    induction b using monoidAlgebra_induction with
    | h0 => simp
    | hadd y₁ y₂ h₁ h₂ =>
      rw [Finsupp.single_add, map_add, smul_add, h₁, h₂, mul_add, Finsupp.single_add]
    | hsingle h s =>
      rw [Representation.free_single_single, Finsupp.smul_single, MonoidAlgebra.smul_single,
        MonoidAlgebra.single_mul_single]
      simp [smul_eq_mul]

private def koszulDiffFun {K : Type} [Field K] [Fintype K] (s m n : ℕ)
    (d : KoszulDeg (s * m) (n + 1)) :
    KoszulDeg (s * m) n →₀ MonoidAlgebra K (Multiplicative (Fin s → K)) :=
  ∑ i : Fin (s * m),
    if hi : 0 < d.1 i then
      Finsupp.single (decDeg d i hi)
        (koszulSign (K := K) d.1 i • koszulCoeff (K := K) s m i (d.1 i))
    else 0

private def koszulDiff {K : Type} [Field K] [Fintype K] (s m n : ℕ) :
    Rep.free K (Multiplicative (Fin s → K)) (KoszulDeg (s * m) (n + 1)) ⟶
      Rep.free K (Multiplicative (Fin s → K)) (KoszulDeg (s * m) n) :=
  Rep.freeLift K (Multiplicative (Fin s → K)) _ (koszulDiffFun (K := K) s m n)

private lemma koszulDiff_single_mul {K : Type} [Field K] [Fintype K] (s m n : ℕ)
    (d : KoszulDeg (s * m) (n + 1)) (a : MonoidAlgebra K (Multiplicative (Fin s → K))) :
    (koszulDiff (K := K) s m n).hom (Finsupp.single d a) =
      ∑ i : Fin (s * m),
        if hi : 0 < d.1 i then
          Finsupp.single (decDeg d i hi)
            (koszulSign (K := K) d.1 i • (a * koszulCoeff (K := K) s m i (d.1 i)))
        else 0 := by
  classical
  rw [koszulDiff, freeLift_single_mul, koszulDiffFun]
  change (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft a)) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · change Finsupp.mapRange (a * ·) (mul_zero a) _ = _
    rw [Finsupp.mapRange_single, mul_smul_comm]
  · simp

private lemma sum_eq_zero_of_antisymm {N : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Fin N → Fin N → M) (hdiag : ∀ i, F i i = 0)
    (hanti : ∀ i j, i < j → F i j + F j i = 0) :
    ∑ i : Fin N, ∑ j : Fin N, F i j = 0 := by
  rw [← Fintype.sum_prod_type (fun p : Fin N × Fin N ↦ F p.1 p.2)]
  have hpart : (Finset.univ : Finset (Fin N × Fin N)) =
      Finset.univ.filter (fun p ↦ p.1 < p.2) ∪
        (Finset.univ.filter (fun p ↦ p.2 < p.1) ∪ Finset.univ.filter (fun p ↦ p.1 = p.2)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hd1 : Disjoint (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2))
      (Finset.univ.filter (fun p ↦ p.2 < p.1) ∪ Finset.univ.filter (fun p ↦ p.1 = p.2)) :=
    Finset.disjoint_left.2 fun p hp1 hp2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp2 with h | h <;> omega
  have hd2 : Disjoint (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1))
      (Finset.univ.filter (fun p ↦ p.1 = p.2)) :=
    Finset.disjoint_left.2 fun p hp1 hp2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
  have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), F p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), F p.2 p.1 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa using hp)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩) (fun _ _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib, Finset.sum_eq_zero fun p hp ↦
    hanti p.1 p.2 (Finset.mem_filter.1 hp).2, zero_add]
  exact Finset.sum_eq_zero fun p hp ↦ by
    have hpe : p.1 = p.2 := (Finset.mem_filter.1 hp).2
    rw [hpe, hdiag]

private lemma koszulDiff_comp_koszulDiff {K : Type} [Field K] [Fintype K] (s m n : ℕ) :
    koszulDiff (K := K) s m (n + 1) ≫ koszulDiff (K := K) s m n = 0 := by
  classical
  have hp2 : 2 ≤ ringChar K := (ringChar_prime_of_finiteField K).two_le
  refine Rep.free_ext K (Multiplicative (Fin s → K)) _ _ _ fun d ↦ ?_
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom]
  change (koszulDiff (K := K) s m n).hom ((koszulDiff (K := K) s m (n + 1)).hom
    (Finsupp.single d 1)) = 0
  rw [koszulDiff_single_mul, map_sum]
  let F : Fin (s * m) → Fin (s * m) →
      (KoszulDeg (s * m) n →₀ MonoidAlgebra K (Multiplicative (Fin s → K))) := fun i j ↦
    if h : 0 < d.1 i ∧ 0 < (Function.update d.1 i (d.1 i - 1)) j then
      Finsupp.single (decDeg (decDeg d i h.1) j h.2)
        ((koszulSign (K := K) d.1 i *
            koszulSign (K := K) (Function.update d.1 i (d.1 i - 1)) j) •
          (koszulCoeff (K := K) s m i (d.1 i) *
            koszulCoeff (K := K) s m j ((Function.update d.1 i (d.1 i - 1)) j)))
    else 0
  have heq : ∑ i : Fin (s * m), (koszulDiff (K := K) s m n).hom
      (if hi : 0 < d.1 i then
        Finsupp.single (decDeg d i hi)
          (koszulSign (K := K) d.1 i • (1 * koszulCoeff (K := K) s m i (d.1 i)))
      else 0) = ∑ i : Fin (s * m), ∑ j : Fin (s * m), F i j :=
    Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with hi
      · rw [one_mul, koszulDiff_single_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : 0 < (Function.update d.1 i (d.1 i - 1)) j
        · simp only [F, hi, hj, and_self, ↓reduceDIte, decDeg]
          congr 1
          rw [smul_mul_assoc, smul_smul, mul_comm (koszulSign (K := K) _ j)]
        · simp [F, hi, hj, decDeg]
      · simp [F, hi]
  rw [heq]
  refine sum_eq_zero_of_antisymm F (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · dsimp only [F]
    split_ifs with h
    · have hge2 : 2 ≤ d.1 i := by
        have h' := h.2
        rw [Function.update_self] at h'
        omega
      have hexp : koszulCoeffExp (ringChar K) (d.1 i) +
          koszulCoeffExp (ringChar K) (d.1 i - 1) = ringChar K := by
        unfold koszulCoeffExp
        by_cases hodd : d.1 i % 2 = 1
        · rw [ite_eq_left hodd, ite_eq_right (by omega)]
          omega
        · rw [ite_eq_right hodd, ite_eq_left (by omega)]
          omega
      refine Finsupp.single_eq_zero.2 ?_
      rw [Function.update_self, koszulCoeff, koszulCoeff, ← pow_add, hexp, koszulElem_pow_char,
        smul_zero]
    · rfl
  · have hne : i ≠ j := ne_of_lt hij
    have hne' : j ≠ i := ne_of_gt hij
    dsimp only [F]
    by_cases h : 0 < d.1 i ∧ 0 < d.1 j
    · have h1 : 0 < d.1 i ∧ 0 < (Function.update d.1 i (d.1 i - 1)) j := by
        rw [Function.update_of_ne hne']
        exact h
      have h2 : 0 < d.1 j ∧ 0 < (Function.update d.1 j (d.1 j - 1)) i := by
        rw [Function.update_of_ne hne]
        exact ⟨h.2, h.1⟩
      rw [dite_eq_left h1, dite_eq_left h2]
      have hdeg : decDeg (decDeg d i h1.1) j h1.2 = decDeg (decDeg d j h2.1) i h2.2 := by
        apply Subtype.ext
        dsimp only [decDeg]
        rw [Function.update_of_ne hne', Function.update_of_ne hne, Function.update_comm hne]
      rw [hdeg, ← Finsupp.single_add]
      refine Finsupp.single_eq_zero.2 ?_
      rw [Function.update_of_ne hne', Function.update_of_ne hne,
        koszulSign_dec_of_lt hij h.1, koszulSign_dec_of_gt hij,
        mul_comm (koszulCoeff (K := K) s m j (d.1 j)), ← add_smul,
        show koszulSign (K := K) d.1 i * -koszulSign (K := K) d.1 j +
            koszulSign (K := K) d.1 j * koszulSign (K := K) d.1 i = 0 by ring,
        zero_smul]
    · rw [dite_eq_right (by
          rw [Function.update_of_ne hne']
          exact h),
        dite_eq_right (by
          rw [Function.update_of_ne hne]
          tauto),
        add_zero]

private def koszulComplex {K : Type} [Field K] [Fintype K] (s m : ℕ) :
    ChainComplex (Rep K (Multiplicative (Fin s → K))) ℕ :=
  ChainComplex.of
    (fun n ↦ Rep.free K (Multiplicative (Fin s → K)) (KoszulDeg (s * m) n))
    (fun n ↦ koszulDiff (K := K) s m n)
    (fun n ↦ koszulDiff_comp_koszulDiff (K := K) s m n)

private def koszulDegZero (N : ℕ) : KoszulDeg N 0 :=
  ⟨fun _ ↦ 0, by simp⟩

private lemma koszulDegZero_unique (N : ℕ) (d : KoszulDeg N 0) : d = koszulDegZero N :=
  Subtype.ext <| funext fun i ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (f := d.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans d.2.le)

private def koszulAug {K : Type} [Field K] [Fintype K] (s m : ℕ) :
    (koszulComplex (K := K) s m).X 0 ⟶ Rep.trivial K (Multiplicative (Fin s → K)) K :=
  Rep.freeLift K (Multiplicative (Fin s → K)) (Rep.trivial K (Multiplicative (Fin s → K)) K)
    fun _ ↦ (1 : K)

private lemma koszulAug_single {K : Type} [Field K] [Fintype K] (s m : ℕ)
    (d : KoszulDeg (s * m) 0) (a : MonoidAlgebra K (Multiplicative (Fin s → K))) :
    (koszulAug (K := K) s m).hom (Finsupp.single d a) = augHom (K := K) s a := by
  induction a using monoidAlgebra_induction with
  | h0 =>
    change (koszulAug (K := K) s m).hom.toLinearMap (Finsupp.single d 0) = augHom (K := K) s 0
    rw [Finsupp.single_zero]
    exact ((koszulAug (K := K) s m).hom.toLinearMap.map_zero).trans (map_zero _).symm
  | hadd _ _ hx hy =>
    change (koszulAug (K := K) s m).hom.toLinearMap (Finsupp.single d _) = augHom (K := K) s _
    rw [Finsupp.single_add]
    exact ((koszulAug (K := K) s m).hom.toLinearMap.map_add _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  | hsingle g r =>
    change Representation.freeLift _ _ (Finsupp.single d (MonoidAlgebra.single g r)) = _
    rw [Representation.freeLift_single_single, augHom_single]
    simp

private lemma koszulDiff_comp_koszulAug {K : Type} [Field K] [Fintype K] (s m : ℕ) :
    (koszulComplex (K := K) s m).d 1 0 ≫ koszulAug (K := K) s m = 0 := by
  refine Rep.free_ext K (Multiplicative (Fin s → K)) _ _ _ fun d ↦ ?_
  change (koszulAug (K := K) s m).hom ((koszulDiff (K := K) s m 0).hom (Finsupp.single d 1)) = 0
  rw [koszulDiff_single_mul]
  refine (map_sum (koszulAug (K := K) s m).hom.toLinearMap _ _).trans ?_
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hi
  · change (koszulAug (K := K) s m).hom _ = 0
    rw [koszulAug_single, map_smul, map_mul, augHom_koszulCoeff, mul_zero, smul_zero]
  · exact map_zero _

private def koszulPi {K : Type} [Field K] [Fintype K] (s m : ℕ) :
    koszulComplex (K := K) s m ⟶
      (ChainComplex.single₀ _).obj (Rep.trivial K (Multiplicative (Fin s → K)) K) :=
  ((koszulComplex (K := K) s m).toSingle₀Equiv _).symm
    ⟨koszulAug (K := K) s m, koszulDiff_comp_koszulAug (K := K) s m⟩

private def koszulHotStep (p : ℕ) (hp : 0 < p) (k : ℕ) (r : Fin p) : Option (Fin p) :=
  if k % 2 = 0 then
    if h : 0 < r.1 then some ⟨r.1 - 1, by omega⟩ else none
  else
    if r.1 = p - 1 then some ⟨0, hp⟩ else none

private def koszulHotBasis {K : Type} [Field K] [Fintype K] {s m : ℕ} (n : ℕ)
    (f : Fin (s * m) → Fin (ringChar K)) (d : KoszulDeg (s * m) n) :
    KoszulDeg (s * m) (n + 1) →₀ MonoidAlgebra K (Multiplicative (Fin s → K)) :=
  have hp : (ringChar K).Prime := ringChar_prime_of_finiteField K
  let S : Finset (Fin (s * m)) := Finset.univ.filter fun i ↦ (f i).1 ≠ 0 ∨ d.1 i ≠ 0
  if hne : S.Nonempty then
    let i₀ := S.min' hne
    match koszulHotStep (ringChar K) hp.pos (d.1 i₀) (f i₀) with
    | some r' => Finsupp.single (incDeg d i₀) (koszulMonom (K := K) s m (Function.update f i₀ r'))
    | none => 0
  else 0

private def koszulHot {K : Type} [Field K] [Fintype K] {s m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) (n : ℕ) :
    (KoszulDeg (s * m) n →₀ MonoidAlgebra K (Multiplicative (Fin s → K))) →ₗ[K]
      (KoszulDeg (s * m) (n + 1) →₀ MonoidAlgebra K (Multiplicative (Fin s → K))) :=
  Finsupp.lsum K fun d ↦
    (koszulMonomBasis (K := K) hm).constr K fun f ↦ koszulHotBasis (K := K) n f d

private lemma koszulHot_single_monom {K : Type} [Field K] [Fintype K] {s m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) (n : ℕ)
    (d : KoszulDeg (s * m) n) (f : Fin (s * m) → Fin (ringChar K)) :
    koszulHot (K := K) hm n (Finsupp.single d (koszulMonom (K := K) s m f)) =
      koszulHotBasis (K := K) n f d := by
  unfold koszulHot
  rw [Finsupp.lsum_single, ← koszulMonomBasis_apply (K := K) hm f]
  exact Module.Basis.constr_basis (koszulMonomBasis (K := K) hm) K
    (fun f' ↦ koszulHotBasis (K := K) n f' d) f

private lemma koszul_contracting_nonzero {K : Type} [Field K] [Fintype K] {s m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) (n : ℕ)
    (d : KoszulDeg (s * m) n) (f : Fin (s * m) → Fin (ringChar K))
    (hne : (Finset.univ.filter fun i : Fin (s * m) ↦ (f i).1 ≠ 0 ∨ d.1 i ≠ 0).Nonempty) :
    (koszulDiff (K := K) s m n).hom (koszulHot (K := K) hm n
        (Finsupp.single d (koszulMonom (K := K) s m f))) +
      (match n, d with
        | 0, _ => 0
        | k + 1, d' => koszulHot (K := K) hm k
            ((koszulDiff (K := K) s m k).hom (Finsupp.single d' (koszulMonom (K := K) s m f)))) =
      Finsupp.single d (koszulMonom (K := K) s m f) := by
  classical
  have hp : (ringChar K).Prime := ringChar_prime_of_finiteField K
  have hp2 : 2 ≤ ringChar K := hp.two_le
  set S : Finset (Fin (s * m)) := Finset.univ.filter fun i ↦ (f i).1 ≠ 0 ∨ d.1 i ≠ 0
  set i₀ := S.min' hne
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hne
  have hi₀_min : ∀ j < i₀, (f j).1 = 0 ∧ d.1 j = 0 := fun j hj ↦ by
    simpa [S] using (fun hmem ↦ not_lt.2 (Finset.min'_le S j hmem) hj : j ∉ S)
  have hsign_i₀ : koszulSign (K := K) d.1 i₀ = 1 := by
    unfold koszulSign
    rw [Finset.sum_eq_zero fun j hj ↦ (hi₀_min j (Finset.mem_filter.1 hj).2).2, pow_zero]
  have hsign_inc_i₀ : koszulSign (K := K) (incDeg d i₀).1 i₀ = 1 := by
    unfold koszulSign incDeg
    rw [Finset.sum_eq_zero fun j hj ↦ by
      dsimp only
      rw [Function.update_of_ne (ne_of_lt (Finset.mem_filter.1 hj).2)]
      exact (hi₀_min j (Finset.mem_filter.1 hj).2).2, pow_zero]
  have hmin_eq : ∀ (f' : Fin (s * m) → Fin (ringChar K)) (d' : Fin (s * m) → ℕ),
      (∀ j < i₀, (f' j).1 = 0 ∧ d' j = 0) → ((f' i₀).1 ≠ 0 ∨ d' i₀ ≠ 0) →
      ∃ hne' : (Finset.univ.filter fun i : Fin (s * m) ↦ (f' i).1 ≠ 0 ∨ d' i ≠ 0).Nonempty,
        (Finset.univ.filter fun i : Fin (s * m) ↦ (f' i).1 ≠ 0 ∨ d' i ≠ 0).min' hne' = i₀ :=
    fun f' d' hlt hcur ↦ by
      have hmem : i₀ ∈ Finset.univ.filter fun i : Fin (s * m) ↦ (f' i).1 ≠ 0 ∨ d' i ≠ 0 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hcur⟩
      refine ⟨⟨i₀, hmem⟩, le_antisymm (Finset.min'_le _ i₀ hmem)
        (Finset.le_min' _ _ _ fun j hj ↦ by_contra fun hltj ↦ ?_)⟩
      have h0 := hlt j (not_le.1 hltj)
      simp [h0.1, h0.2] at hj
  have hsplit_univ : ∀ {M : Type} [AddCommMonoid M] (g : Fin (s * m) → M),
      (∀ j < i₀, g j = 0) →
      ∑ j : Fin (s * m), g j = g i₀ + ∑ j ∈ Finset.univ.filter (i₀ < ·), g j := fun g hg ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    congr 1
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.2
      ⟨ne_of_gt (Finset.mem_filter.1 hj).2, Finset.mem_univ j⟩) fun j hje hjf ↦ ?_).symm
    exact hg j (lt_of_le_of_ne (not_lt.1 fun h ↦ hjf (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩))
      (Finset.mem_erase.1 hje).1)
  have hhot_upd_gt : ∀ (k : ℕ) (d' : KoszulDeg (s * m) (k + 1)) (j : Fin (s * m)),
      i₀ < j → ∀ (hj0 : 0 < d'.1 j) (hlt : (f j).1 + koszulCoeffExp (ringChar K) (d'.1 j) <
        ringChar K),
      (∀ l < i₀, d'.1 l = 0) → d'.1 i₀ = d.1 i₀ →
      koszulHot (K := K) hm k (Finsupp.single (decDeg d' j hj0)
        (koszulMonom (K := K) s m
          (Function.update f j ⟨(f j).1 + koszulCoeffExp (ringChar K) (d'.1 j), hlt⟩))) =
        match koszulHotStep (ringChar K) hp.pos (d.1 i₀) (f i₀) with
        | some r' => Finsupp.single (incDeg (decDeg d' j hj0) i₀)
            (koszulMonom (K := K) s m (Function.update
              (Function.update f j ⟨(f j).1 + koszulCoeffExp (ringChar K) (d'.1 j), hlt⟩) i₀ r'))
        | none => 0 := fun k d' j hij hj0 hlt hd'lt hd'i₀ ↦ by
    have hji : j ≠ i₀ := ne_of_gt hij
    rw [koszulHot_single_monom]
    obtain ⟨hne', hmin'⟩ := hmin_eq
      (Function.update f j ⟨(f j).1 + koszulCoeffExp (ringChar K) (d'.1 j), hlt⟩)
      (decDeg d' j hj0).1
      (fun l hl ↦ ⟨by
          rw [Function.update_of_ne (ne_of_lt (lt_trans hl hij))]
          exact (hi₀_min l hl).1,
        by
          dsimp only [decDeg]
          rw [Function.update_of_ne (ne_of_lt (lt_trans hl hij))]
          exact hd'lt l hl⟩)
      (by
        dsimp only [decDeg]
        rw [Function.update_of_ne hji.symm, Function.update_of_ne hji.symm, hd'i₀]
        exact (Finset.mem_filter.1 hi₀_mem).2)
    unfold koszulHotBasis
    rw [dite_eq_left hne', hmin']
    dsimp only [decDeg]
    rw [Function.update_of_ne hji.symm, Function.update_of_ne hji.symm, hd'i₀]
  rw [koszulHot_single_monom]
  unfold koszulHotBasis
  rw [dite_eq_left hne]
  dsimp only
  cases hstep : koszulHotStep (ringChar K) hp.pos (d.1 i₀) (f i₀) with
  | some r' =>
    have hstep_prop : r'.1 + koszulCoeffExp (ringChar K) (d.1 i₀ + 1) = (f i₀).1 ∧
        (0 < d.1 i₀ → ringChar K ≤ (f i₀).1 + koszulCoeffExp (ringChar K) (d.1 i₀)) := by
      unfold koszulHotStep at hstep
      unfold koszulCoeffExp
      by_cases hev : d.1 i₀ % 2 = 0
      · rw [ite_eq_left hev] at hstep
        by_cases hf_pos : 0 < (f i₀).1
        · rw [dite_eq_left hf_pos] at hstep
          cases hstep
          simp only [hev, show (d.1 i₀ + 1) % 2 = 1 by omega, zero_ne_one, ↓reduceIte]
          exact ⟨by omega, fun _ ↦ by omega⟩
        · rw [dite_eq_right hf_pos] at hstep
          cases hstep
      · rw [ite_eq_right hev] at hstep
        by_cases hf_top : (f i₀).1 = ringChar K - 1
        · rw [ite_eq_left hf_top] at hstep
          cases hstep
          simp only [show (d.1 i₀ + 1) % 2 = 0 by omega, show d.1 i₀ % 2 = 1 by omega,
            zero_ne_one, ↓reduceIte]
          exact ⟨by omega, fun _ ↦ by omega⟩
        · rw [ite_eq_right hf_top] at hstep
          cases hstep
    let f1 := Function.update f i₀ r'
    change (koszulDiff (K := K) s m n).hom
        (Finsupp.single (incDeg d i₀) (koszulMonom (K := K) s m f1)) + _ = _
    rw [koszulDiff_single_mul, hsplit_univ _ fun j hj ↦ dite_eq_right (by
      dsimp only [incDeg]
      rw [Function.update_of_ne (ne_of_lt hj), (hi₀_min j hj).2]
      omega)]
    have hmain : (if hi : 0 < (incDeg d i₀).1 i₀ then
        Finsupp.single (decDeg (incDeg d i₀) i₀ hi)
          (koszulSign (K := K) (incDeg d i₀).1 i₀ •
            (koszulMonom (K := K) s m f1 * koszulCoeff (K := K) s m i₀ ((incDeg d i₀).1 i₀)))
      else 0) = Finsupp.single d (koszulMonom (K := K) s m f) := by
      have hi : 0 < (incDeg d i₀).1 i₀ := by simp [incDeg]
      rw [dite_eq_left hi, hsign_inc_i₀, one_smul, decDeg_incDeg, koszulCoeff, koszulMonom_mul_pow]
      have hlt : (f1 i₀).1 + koszulCoeffExp (ringChar K) ((incDeg d i₀).1 i₀) < ringChar K := by
        simp only [f1, incDeg, Function.update_self, hstep_prop.1]
        exact (f i₀).2
      rw [dite_eq_left hlt]
      congr 2
      funext l
      by_cases hli : l = i₀
      · subst hli
        exact Fin.ext (by simp [f1, incDeg, hstep_prop.1])
      · simp [f1, hli]
    rw [hmain]
    cases n with
    | zero =>
      have hd0 : ∀ j, d.1 j = 0 := fun j ↦ by
        rw [koszulDegZero_unique (s * m) d]
        rfl
      rw [Finset.sum_eq_zero fun j hjf ↦ dite_eq_right (by
          dsimp only [incDeg]
          rw [Function.update_of_ne (ne_of_gt (Finset.mem_filter.1 hjf).2), hd0]
          omega),
        add_zero, add_zero]
    | succ k =>
      dsimp only
      rw [koszulDiff_single_mul, map_sum, hsplit_univ _ fun j hj ↦ by simp [(hi₀_min j hj).2]]
      have hi0_term : koszulHot (K := K) hm k
          (if hi : 0 < d.1 i₀ then
            Finsupp.single (decDeg d i₀ hi)
              (koszulSign (K := K) d.1 i₀ •
                (koszulMonom (K := K) s m f * koszulCoeff (K := K) s m i₀ (d.1 i₀)))
          else 0) = 0 := by
        split_ifs with hi
        · rw [koszulCoeff, koszulMonom_mul_pow,
            dite_eq_right (not_lt.2 (hstep_prop.2 hi)), smul_zero, Finsupp.single_zero, map_zero]
        · exact map_zero _
      rw [hi0_term, zero_add, add_assoc, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
      intro j hjf
      have hij : i₀ < j := (Finset.mem_filter.1 hjf).2
      have hji : j ≠ i₀ := ne_of_gt hij
      have hdj : (incDeg d i₀).1 j = d.1 j := Function.update_of_ne hji _ _
      by_cases hj0 : 0 < d.1 j
      · have hj0' : 0 < (incDeg d i₀).1 j := hdj.symm ▸ hj0
        have hsign_inc : koszulSign (K := K) (incDeg d i₀).1 j = -koszulSign (K := K) d.1 j :=
          koszulSign_inc_of_lt hij
        rw [dite_eq_left hj0', dite_eq_left hj0, hdj, hsign_inc, koszulCoeff,
          koszulMonom_mul_pow, koszulMonom_mul_pow]
        simp only [f1, Function.update_of_ne hji]
        split_ifs with hlt
        · simp_rw [← Finsupp.smul_single]
          rw [map_smul, hhot_upd_gt k d j hij hj0 hlt (fun l hl ↦ (hi₀_min l hl).2) rfl, hstep]
          dsimp only
          have hdeg_eq : incDeg (decDeg d j hj0) i₀ = decDeg (incDeg d i₀) j hj0' := by
            apply Subtype.ext
            dsimp only [incDeg, decDeg]
            rw [Function.update_of_ne hji, Function.update_of_ne hji.symm,
              Function.update_comm hji]
          have hf_eq : Function.update (Function.update f j
                ⟨(f j).1 + koszulCoeffExp (ringChar K) (d.1 j), hlt⟩) i₀ r' =
              Function.update f1 j ⟨(f j).1 + koszulCoeffExp (ringChar K) (d.1 j), hlt⟩ :=
            Function.update_comm hji _ _ _
          rw [hdeg_eq, hf_eq, neg_smul, neg_add_cancel]
        · simp
      · rw [dite_eq_right (hdj.symm ▸ hj0), dite_eq_right hj0, map_zero, add_zero]
  | none =>
    have hnone_prop : 0 < d.1 i₀ ∧
        (f i₀).1 + koszulCoeffExp (ringChar K) (d.1 i₀) < ringChar K ∧
        (∀ hlt : (f i₀).1 + koszulCoeffExp (ringChar K) (d.1 i₀) < ringChar K,
          koszulHotStep (ringChar K) hp.pos (d.1 i₀ - 1)
            ⟨(f i₀).1 + koszulCoeffExp (ringChar K) (d.1 i₀), hlt⟩ = some (f i₀)) ∧
        (0 < (f i₀).1 + koszulCoeffExp (ringChar K) (d.1 i₀)) := by
      unfold koszulHotStep at hstep
      unfold koszulCoeffExp
      by_cases hev : d.1 i₀ % 2 = 0
      · rw [ite_eq_left hev] at hstep
        by_cases hf_pos : 0 < (f i₀).1
        · rw [dite_eq_left hf_pos] at hstep
          cases hstep
        · have hf0 : (f i₀).1 = 0 := by omega
          have hi0 := (Finset.mem_filter.1 hi₀_mem).2
          simp only [hev, zero_ne_one, ↓reduceIte, hf0, zero_add]
          refine ⟨by omega, by omega, fun _ ↦ ?_, by omega⟩
          unfold koszulHotStep
          rw [ite_eq_right (by omega), ite_eq_left rfl]
          exact congrArg some (Fin.ext hf0.symm)
      · rw [ite_eq_right hev] at hstep
        by_cases hf_top : (f i₀).1 = ringChar K - 1
        · rw [ite_eq_left hf_top] at hstep
          cases hstep
        · have hlt_top : (f i₀).1 < ringChar K - 1 := by
            have := (f i₀).2
            omega
          simp only [show d.1 i₀ % 2 = 1 by omega, ↓reduceIte]
          refine ⟨by omega, by omega, fun _ ↦ ?_, by omega⟩
          unfold koszulHotStep
          rw [ite_eq_left (by omega), dite_eq_left (by dsimp only; omega)]
          exact congrArg some (Fin.ext (by simp))
    rw [map_zero, zero_add]
    cases n with
    | zero =>
      exfalso
      have h0 : d.1 i₀ = 0 := by
        rw [koszulDegZero_unique (s * m) d]
        rfl
      exact hnone_prop.1.ne' h0
    | succ k =>
      dsimp only
      rw [koszulDiff_single_mul, map_sum, hsplit_univ _ fun j hj ↦ by simp [(hi₀_min j hj).2]]
      have hgt0 : ∑ j ∈ Finset.univ.filter (i₀ < ·), koszulHot (K := K) hm k
          (if hj : 0 < d.1 j then
            Finsupp.single (decDeg d j hj)
              (koszulSign (K := K) d.1 j •
                (koszulMonom (K := K) s m f * koszulCoeff (K := K) s m j (d.1 j)))
          else 0) = 0 := Finset.sum_eq_zero fun j hjf ↦ by
        have hij : i₀ < j := (Finset.mem_filter.1 hjf).2
        split_ifs with hj0
        · rw [koszulCoeff, koszulMonom_mul_pow]
          split_ifs with hlt
          · rw [← Finsupp.smul_single, map_smul,
              hhot_upd_gt k d j hij hj0 hlt (fun l hl ↦ (hi₀_min l hl).2) rfl, hstep, smul_zero]
          · simp
        · simp
      rw [hgt0, add_zero, dite_eq_left hnone_prop.1, hsign_i₀, one_smul, koszulCoeff,
        koszulMonom_mul_pow, dite_eq_left hnone_prop.2.1, koszulHot_single_monom]
      let f' := Function.update f i₀
        ⟨(f i₀).1 + koszulCoeffExp (ringChar K) (d.1 i₀), hnone_prop.2.1⟩
      obtain ⟨hne', hmin'⟩ := hmin_eq f' (decDeg d i₀ hnone_prop.1).1
        (fun j hj ↦ ⟨by
            dsimp only [f']
            rw [Function.update_of_ne (ne_of_lt hj)]
            exact (hi₀_min j hj).1,
          by
            dsimp only [decDeg]
            rw [Function.update_of_ne (ne_of_lt hj)]
            exact (hi₀_min j hj).2⟩)
        (Or.inl (by
          simp only [f', Function.update_self]
          exact hnone_prop.2.2.2.ne'))
      unfold koszulHotBasis
      rw [dite_eq_left hne', hmin']
      have hdeg0 : (decDeg d i₀ hnone_prop.1).1 i₀ = d.1 i₀ - 1 := by
        dsimp only [decDeg]
        exact Function.update_self i₀ (d.1 i₀ - 1) d.1
      dsimp only
      rw [hdeg0, Function.update_self, hnone_prop.2.2.1 hnone_prop.2.1, incDeg_decDeg]
      dsimp only
      congr 2
      funext l
      by_cases hli : l = i₀
      · subst hli
        simp
      · simp [hli]

private def koszulResolution {K : Type} [Field K] [Fintype K] {s m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) :
    ProjectiveResolution (Rep.trivial K (Multiplicative (Fin s → K)) K) where
  complex := koszulComplex (K := K) s m
  projective n := inferInstanceAs (Projective (Rep.free K _ (KoszulDeg (s * m) n)))
  π := koszulPi (K := K) s m
  quasiIso := by
    classical
    rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (forget₂ (Rep K (Multiplicative (Fin s → K))) (ModuleCat.{0} K))]
    let F := (forget₂ (Rep K (Multiplicative (Fin s → K))) (ModuleCat.{0} K)).mapHomologicalComplex
      (ComplexShape.down ℕ)
    let C := F.obj (koszulComplex (K := K) s m)
    let D := (ChainComplex.single₀ (ModuleCat.{0} K)).obj (ModuleCat.of K K)
    let εC : C ⟶ D := F.map (koszulPi (K := K) s m) ≫
      (HomologicalComplex.singleMapHomologicalComplex _ _ _).hom.app _
    let ηC : D ⟶ C :=
      (ChainComplex.fromSingle₀Equiv (C := C) (X := ModuleCat.of K K)).symm
        (ModuleCat.ofHom (LinearMap.toSpanSingleton K _
          (Finsupp.single (koszulDegZero (s * m))
            (1 : MonoidAlgebra K (Multiplicative (Fin s → K))))))
    have hεη : ηC ≫ εC = 𝟙 D := by
      refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
      cases i with
      | zero =>
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun (r : K) ↦ ?_
        have hη0 : (ηC.f 0).hom r = r • Finsupp.single (koszulDegZero (s * m))
            (1 : MonoidAlgebra K (Multiplicative (Fin s → K))) :=
          congrArg (fun φ : D.X 0 ⟶ C.X 0 ↦ φ.hom r)
            (ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _)
        have hε0 : ∀ y : C.X 0, (εC.f 0).hom y = (koszulAug (K := K) s m).hom y := fun y ↦ by
          change (((HomologicalComplex.singleMapHomologicalComplex
              (forget₂ (Rep K (Multiplicative (Fin s → K))) (ModuleCat.{0} K))
              (ComplexShape.down ℕ) 0).hom.app _).f 0).hom
            (((F.map (koszulPi (K := K) s m)).f 0).hom y) = (koszulAug (K := K) s m).hom y
          have h2 : ((F.map (koszulPi (K := K) s m)).f 0).hom y =
              (koszulAug (K := K) s m).hom y := by
            have hpi : (koszulPi (K := K) s m).f 0 = koszulAug (K := K) s m :=
              ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
            exact congrArg (fun φ : (koszulComplex (K := K) s m).X 0 ⟶ _ ↦ φ.hom y) hpi
          rw [h2]
          have heqToHom : ∀ {X : ModuleCat.{0} K} (h : X = X) (z : X), (eqToHom h).hom z = z :=
            fun _ z ↦ by simp
          simp only [HomologicalComplex.singleMapHomologicalComplex, NatIso.ofComponents_hom_app,
            dite_eq_left trivial]
          exact heqToHom _ _
        change (εC.f 0).hom ((ηC.f 0).hom r) = r
        rw [hε0, hη0]
        exact ((koszulAug (K := K) s m).hom.toLinearMap.map_smul r
          (Finsupp.single (koszulDegZero (s * m)) 1)).trans <|
          (congrArg (r • ·) (koszulAug_single (K := K) s m (koszulDegZero (s * m)) 1)).trans (by
            rw [map_one, smul_eq_mul, mul_one])
      | succ i =>
        exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _
    let sHom : ∀ i j : ℕ, C.X i ⟶ C.X j := fun i j ↦
      if h : i + 1 = j then
        ModuleCat.ofHom (-koszulHot (K := K) hm i) ≫ eqToHom (congrArg C.X h)
      else 0
    have hsHom : ∀ (j : ℕ)
        (y : KoszulDeg (s * m) j →₀ MonoidAlgebra K (Multiplicative (Fin s → K))),
        (sHom j (j + 1)).hom y = -koszulHot (K := K) hm j y := fun j y ↦ by
      simp only [sHom, dite_eq_left (rfl : j + 1 = j + 1)]
      exact congrArg (fun f : C.X j ⟶ C.X (j + 1) ↦ f.hom y) (Category.comp_id _)
    have hηε : Homotopy (εC ≫ ηC) (𝟙 C) :=
      { hom := sHom
        zero := fun i j h ↦ dite_eq_right (by simpa [ComplexShape.down] using h)
        comm := fun i ↦ by
          apply ModuleCat.hom_ext
          refine Finsupp.lhom_ext' fun d ↦ (koszulMonomBasis (K := K) hm).ext fun f ↦ ?_
          rw [koszulMonomBasis_apply]
          set x : KoszulDeg (s * m) i →₀ MonoidAlgebra K (Multiplicative (Fin s → K)) :=
            Finsupp.single d (koszulMonom (K := K) s m f)
          change ((εC ≫ ηC).f i).hom x = _
          cases i with
          | zero =>
            rw [dNext_eq_zero _ _ (by simp [ComplexShape.down]), zero_add,
              prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp)]
            change (koszulAug (K := K) s m).hom x • Finsupp.single (koszulDegZero (s * m)) 1 =
              (koszulDiff (K := K) s m 0).hom ((sHom 0 1).hom x) + x
            rw [hsHom 0, koszulAug_single]
            by_cases hne :
                (Finset.univ.filter fun j : Fin (s * m) ↦ (f j).1 ≠ 0 ∨ d.1 j ≠ 0).Nonempty
            · have hcon := koszul_contracting_nonzero (K := K) hm 0 d f hne
              rw [add_zero] at hcon
              obtain ⟨j, hj⟩ := hne
              have hd0 : d.1 j = 0 := by
                rw [koszulDegZero_unique (s * m) d]
                rfl
              have hfj : (f j).1 ≠ 0 := (Finset.mem_filter.1 hj).2.resolve_right (by omega)
              have haug0 : augHom (K := K) s (koszulMonom (K := K) s m f) = 0 :=
                augHom_koszulMonom_eq_zero s m f hfj
              rw [haug0, zero_smul, map_neg, hcon, neg_add_cancel]
            · have hzero : ∀ j, (f j).1 = 0 ∧ d.1 j = 0 := fun j ↦ by
                simpa using (fun hm' ↦ hne ⟨j, hm'⟩ : j ∉ Finset.univ.filter _)
              have hmon1 : koszulMonom (K := K) s m f = 1 :=
                koszulMonom_eq_one_of_forall_zero s m f fun j ↦ (hzero j).1
              have hhot0 : koszulHot (K := K) hm 0 x = 0 := by
                rw [koszulHot_single_monom, koszulHotBasis, dite_eq_right hne]
              rw [hhot0, neg_zero, map_zero, zero_add, hmon1, map_one, one_smul,
                show x = Finsupp.single (koszulDegZero (s * m)) 1 by
                  simp [x, hmon1, koszulDegZero_unique (s * m) d]]
          | succ k =>
            rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (k + 1) k by simp),
              prevD_eq _ (show (ComplexShape.down ℕ).Rel (k + 2) (k + 1) by simp)]
            have hne :
                (Finset.univ.filter fun j : Fin (s * m) ↦ (f j).1 ≠ 0 ∨ d.1 j ≠ 0).Nonempty := by
              obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
                rw [d.2]
                omega)
              exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, Or.inr hj⟩⟩
            have hcon := koszul_contracting_nonzero (K := K) hm (k + 1) d f hne
            have hLHS0 : ((εC ≫ ηC).f (k + 1)) = 0 := by
              rw [HomologicalComplex.comp_f]
              have h0 : εC.f (k + 1) = 0 :=
                (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_tgt _ _
              rw [h0, Limits.zero_comp]
            have hd : ∀ j : ℕ, C.d (j + 1) j =
                (forget₂ (Rep K (Multiplicative (Fin s → K))) (ModuleCat.{0} K)).map
                  (koszulDiff (K := K) s m j) := fun j ↦ by
              simp [C, F, koszulComplex]
            let t1 : KoszulDeg (s * m) (k + 1) →₀ MonoidAlgebra K (Multiplicative (Fin s → K)) :=
              (sHom k (k + 1)).hom ((C.d (k + 1) k).hom x)
            let t2 : KoszulDeg (s * m) (k + 1) →₀ MonoidAlgebra K (Multiplicative (Fin s → K)) :=
              (C.d (k + 2) (k + 1)).hom ((sHom (k + 1) (k + 2)).hom x)
            have hterm1 : t1 = -koszulHot (K := K) hm k ((koszulDiff (K := K) s m k).hom x) := by
              have hdx : ((C.d (k + 1) k).hom x :
                  KoszulDeg (s * m) k →₀ MonoidAlgebra K (Multiplicative (Fin s → K))) =
                  (koszulDiff (K := K) s m k).hom x :=
                congrArg (fun φ : C.X (k + 1) ⟶ C.X k ↦ φ.hom x) (hd k)
              exact (congrArg (sHom k (k + 1)).hom hdx).trans (hsHom k _)
            have hterm2 : t2 =
                (koszulDiff (K := K) s m (k + 1)).hom (-koszulHot (K := K) hm (k + 1) x) := by
              have hcd : ∀ y : KoszulDeg (s * m) (k + 2) →₀
                    MonoidAlgebra K (Multiplicative (Fin s → K)),
                  ((C.d (k + 2) (k + 1)).hom y :
                    KoszulDeg (s * m) (k + 1) →₀ MonoidAlgebra K (Multiplicative (Fin s → K))) =
                    (koszulDiff (K := K) s m (k + 1)).hom y := fun y ↦
                congrArg (fun φ : C.X (k + 2) ⟶ C.X (k + 1) ↦ φ.hom y) (hd (k + 1))
              exact (hcd _).trans (congrArg (koszulDiff (K := K) s m (k + 1)).hom (hsHom (k + 1) x))
            rw [hLHS0]
            change (0 : KoszulDeg (s * m) (k + 1) →₀ MonoidAlgebra K (Multiplicative (Fin s → K))) =
              t1 + t2 + x
            rw [hterm1, hterm2, map_neg]
            have hcon' : (koszulDiff (K := K) s m (k + 1)).hom (koszulHot (K := K) hm (k + 1) x) +
                koszulHot (K := K) hm k ((koszulDiff (K := K) s m k).hom x) = x := hcon
            rw [show -koszulHot (K := K) hm k ((koszulDiff (K := K) s m k).hom x) +
                -(koszulDiff (K := K) s m (k + 1)).hom (koszulHot (K := K) hm (k + 1) x) = -x by
                rw [← neg_add, add_comm (koszulHot (K := K) hm k _), hcon'],
              neg_add_cancel] }
    let hE : HomotopyEquiv C D :=
      { hom := εC
        inv := ηC
        homotopyHomInvId := hηε
        homotopyInvHomId := Homotopy.ofEq hεη }
    have : QuasiIso εC := hE.quasiIso_hom
    exact quasiIso_of_comp_right (φ := F.map (koszulPi (K := K) s m))
      (φ' := (HomologicalComplex.singleMapHomologicalComplex _ _ _).hom.app _)

end KoszulResolution

/-! ## 2. Torus Action on the Koszul Resolution and Quillen's Lemma 11 -/

section TorusAction

private def koszulWeight {K : Type} [Field K] (s m : ℕ) {n : ℕ} (d : KoszulDeg (s * m) n) : ℕ :=
  ∑ i : Fin (s * m),
    ((d.1 i / 2) * ringChar K ^ ((koszulIdx s m i).2.1 + 1) +
      (d.1 i % 2) * ringChar K ^ (koszulIdx s m i).2.1)

private lemma koszulWeight_dec {K : Type} [Field K] [Finite K] {s m n : ℕ}
    (d : KoszulDeg (s * m) (n + 1)) (i : Fin (s * m)) (hi : 0 < d.1 i) :
    koszulWeight (K := K) s m (decDeg d i hi) +
        koszulCoeffExp (ringChar K) (d.1 i) * ringChar K ^ (koszulIdx s m i).2.1 =
      koszulWeight (K := K) s m d := by
  have hp1 : 1 ≤ ringChar K := (ringChar_prime_of_finiteField K).pos
  unfold koszulWeight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i,
        ((decDeg d i hi).1 j / 2 * ringChar K ^ ((koszulIdx s m j).2.1 + 1) +
          (decDeg d i hi).1 j % 2 * ringChar K ^ (koszulIdx s m j).2.1) =
      ∑ j ∈ Finset.univ.erase i,
        (d.1 j / 2 * ringChar K ^ ((koszulIdx s m j).2.1 + 1) +
          d.1 j % 2 * ringChar K ^ (koszulIdx s m j).2.1) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [decDeg, Function.update_of_ne (Finset.mem_erase.1 hj).1]
  rw [hrest, add_right_comm]
  congr 1
  simp only [decDeg, Function.update_self]
  rw [pow_succ']
  set q := ringChar K ^ (koszulIdx s m i).2.1
  unfold koszulCoeffExp
  by_cases hodd : d.1 i % 2 = 1
  · rw [ite_eq_left hodd, hodd, show (d.1 i - 1) / 2 = d.1 i / 2 by omega,
      show (d.1 i - 1) % 2 = 0 by omega]
    ring
  · rw [ite_eq_right hodd, show d.1 i % 2 = 0 by omega, show (d.1 i - 1) % 2 = 1 by omega]
    set a := d.1 i / 2 - 1
    have ha : d.1 i / 2 = a + 1 := by omega
    have hdiv : (d.1 i - 1) / 2 = a := by omega
    have hle : q ≤ ringChar K * q := Nat.le_mul_of_pos_left q hp1
    have h1 : (ringChar K - 1) * q + q = ringChar K * q := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hle]
    rw [hdiv, ha, add_mul, one_mul, one_mul, zero_mul, add_zero, add_assoc, add_comm q, h1]

private lemma koszulWeight_not_dvd {K : Type} [Field K] [Fintype K] {s m n : ℕ}
    (hm : Fintype.card K = ringChar K ^ m)
    (hn1 : 1 ≤ n) (hnb : n < (ringChar K - 1) * m) (d : KoszulDeg (s * m) n) :
    ¬ (ringChar K ^ m - 1 ∣ koszulWeight (K := K) s m d) := by
  have hp : (ringChar K).Prime := ringChar_prime_of_finiteField K
  have hm1 : 1 ≤ m := by
    by_contra hm0
    exact (Fintype.one_lt_card (α := K)).ne' (by simpa [show m = 0 by omega] using hm)
  let nextIdx (i : Fin (s * m)) : Fin m :=
    ⟨((koszulIdx s m i).2.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let c : Fin m → ℕ := fun r ↦
    ∑ i : Fin (s * m),
      ((if (koszulIdx s m i).2 = r then d.1 i % 2 else 0) +
       (if nextIdx i = r then d.1 i / 2 else 0))
  have hsum_c : ∑ r : Fin m, c r = ∑ i : Fin (s * m), (d.1 i % 2 + d.1 i / 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  have hc_pos : 0 < ∑ r : Fin m, c r := by
    rw [hsum_c]
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by
      rw [d.2]
      omega)
    exact lt_of_lt_of_le (by omega)
      (Finset.single_le_sum (f := fun j : Fin (s * m) ↦ d.1 j % 2 + d.1 j / 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have hc_le : ∑ r : Fin m, c r ≤ n := by
    rw [hsum_c]
    exact (Finset.sum_le_sum fun i _ ↦ by omega).trans d.2.le
  have hmod_eq : koszulWeight (K := K) s m d ≡ ∑ r : Fin m, c r * ringChar K ^ r.1
      [MOD ringChar K ^ m - 1] := by
    have h2pm : 2 ≤ ringChar K ^ m :=
      le_trans (by simpa using hp.two_le) (Nat.pow_le_pow_right hp.pos hm1)
    have hpow_mod : ∀ i : Fin (s * m),
        ringChar K ^ ((koszulIdx s m i).2.1 + 1) ≡
          ringChar K ^ (nextIdx i).1 [MOD ringChar K ^ m - 1] := fun i ↦ by
      by_cases hlt : (koszulIdx s m i).2.1 + 1 < m
      · exact congrArg (ringChar K ^ ·) (Nat.mod_eq_of_lt hlt).symm ▸ Nat.ModEq.rfl
      · have heq : (koszulIdx s m i).2.1 + 1 = m := by
          have := (koszulIdx s m i).2.2
          omega
        change ringChar K ^ ((koszulIdx s m i).2.1 + 1) ≡
          ringChar K ^ (((koszulIdx s m i).2.1 + 1) % m) [MOD ringChar K ^ m - 1]
        set N := ringChar K ^ m - 1
        have hpm : ringChar K ^ m = N + 1 := by omega
        rw [heq, Nat.mod_self, pow_zero, Nat.ModEq, hpm, Nat.add_mod_left]
    have hrhs : ∑ r : Fin m, c r * ringChar K ^ r.1 =
        ∑ i : Fin (s * m),
          ((d.1 i / 2) * ringChar K ^ (nextIdx i).1 +
            (d.1 i % 2) * ringChar K ^ (koszulIdx s m i).2.1) := by
      simp_rw [c, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [add_mul, ite_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, add_comm]
      simp
    rw [hrhs]
    unfold koszulWeight
    have hsum_mod : ∀ S : Finset (Fin (s * m)),
        ∑ i ∈ S, (d.1 i / 2 * ringChar K ^ ((koszulIdx s m i).2.1 + 1) +
            d.1 i % 2 * ringChar K ^ (koszulIdx s m i).2.1) ≡
          ∑ i ∈ S, (d.1 i / 2 * ringChar K ^ (nextIdx i).1 +
            d.1 i % 2 * ringChar K ^ (koszulIdx s m i).2.1) [MOD ringChar K ^ m - 1] := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => rfl
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ (hpow_mod a))).add ih
    exact hsum_mod Finset.univ
  intro hdvd
  have hge := baseP_digitSum_ge_of_dvd hp.two_le hm1 c hc_pos
    ((Nat.ModEq.dvd_iff hmod_eq (dvd_refl _)).1 hdvd)
  omega

private def koszulMulHom {K : Type} [Field K] (s m : ℕ) (t : Kˣ) (n : ℕ) :
    Rep.free K (Multiplicative (Fin s → K)) (KoszulDeg (s * m) n) ⟶
      Rep.res (mulAddHom s t) (Rep.free K (Multiplicative (Fin s → K)) (KoszulDeg (s * m) n)) :=
  Rep.freeLift K (Multiplicative (Fin s → K))
    (Rep.res (mulAddHom s t) (Rep.free K (Multiplicative (Fin s → K)) (KoszulDeg (s * m) n)))
    fun d ↦ ((t : K) ^ koszulWeight (K := K) s m d) •
      Finsupp.single d (1 : MonoidAlgebra K (Multiplicative (Fin s → K)))

private lemma koszulMulHom_single {K : Type} [Field K] (s m : ℕ) (t : Kˣ) (k : ℕ)
    (d' : KoszulDeg (s * m) k) (a : MonoidAlgebra K (Multiplicative (Fin s → K))) :
    (koszulMulHom (K := K) s m t k).hom (Finsupp.single d' a) =
      Finsupp.single d' (((t : K) ^ koszulWeight (K := K) s m d') • mulAlgHom (K := K) s t a) := by
  induction a using monoidAlgebra_induction with
  | h0 =>
    change (koszulMulHom (K := K) s m t k).hom.toLinearMap (Finsupp.single d' 0) = _
    rw [Finsupp.single_zero, LinearMap.map_zero, map_zero, smul_zero, Finsupp.single_zero]
  | hadd _ _ hx hy =>
    change (koszulMulHom (K := K) s m t k).hom.toLinearMap (Finsupp.single d' _) = _
    rw [Finsupp.single_add, LinearMap.map_add, map_add, smul_add, Finsupp.single_add]
    exact congrArg₂ (· + ·) hx hy
  | hsingle g r =>
    change Representation.freeLift
        (Rep.res (mulAddHom s t)
          (Rep.free K (Multiplicative (Fin s → K)) (KoszulDeg (s * m) k))).ρ
        (fun d'' ↦ ((t : K) ^ koszulWeight (K := K) s m d'') •
          Finsupp.single d'' (1 : MonoidAlgebra K (Multiplicative (Fin s → K))))
        (Finsupp.single d' (MonoidAlgebra.single g r)) = _
    rw [Representation.freeLift_single_single, Rep.coe_res_obj_ρ', map_smul]
    change r • ((t : K) ^ koszulWeight (K := K) s m d' •
      Representation.free K (Multiplicative (Fin s → K)) (KoszulDeg (s * m) k)
        (mulAddHom s t g) (Finsupp.single d' (MonoidAlgebra.single 1 1))) = _
    rw [Representation.free_single_single, mul_one, Finsupp.smul_single, Finsupp.smul_single,
      MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, mulAlgHom_single,
      MonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm r]

private def koszulMulChainMap {K : Type} [Field K] [Fintype K] (s m : ℕ) (t : Kˣ) :
    koszulComplex (K := K) s m ⟶
      ((Rep.resFunctor (mulAddHom s t)).mapHomologicalComplex _).obj
        (koszulComplex (K := K) s m) where
  f n := koszulMulHom (K := K) s m t n
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine Rep.free_ext K (Multiplicative (Fin s → K)) _ _ _ fun d ↦ ?_
    simp only [Rep.hom_comp, Functor.mapHomologicalComplex_obj_d, koszulComplex, ChainComplex.of_d]
    change (koszulDiff (K := K) s m j).hom ((koszulMulHom (K := K) s m t (j + 1)).hom
        (Finsupp.single d (MonoidAlgebra.single 1 1))) =
      (koszulMulHom (K := K) s m t j).hom
        ((koszulDiff (K := K) s m j).hom (Finsupp.single d (MonoidAlgebra.single 1 1)))
    rw [← MonoidAlgebra.one_def, koszulDiff_single_mul, koszulMulHom_single, map_one,
      koszulDiff_single_mul]
    symm
    refine (map_sum (koszulMulHom (K := K) s m t j).hom.toLinearMap _ _).trans ?_
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · change (koszulMulHom (K := K) s m t j).hom _ = _
      rw [one_mul, ← Finsupp.smul_single, map_smul, koszulMulHom_single, koszulCoeff, map_pow,
        mulAlgHom_koszulElem, smul_pow, ← pow_mul, smul_smul, ← pow_add,
        mul_comm (ringChar K ^ (koszulIdx s m l).2.1), koszulWeight_dec d l hl,
        Finsupp.smul_single, smul_mul_assoc, one_mul, smul_smul,
        mul_comm (koszulSign (K := K) d.1 l), ← smul_smul]
    · exact map_zero _

private lemma koszulCoinvariantsFree_mk {K : Type} [Field K] (s m n : ℕ) (r : K)
    (d : KoszulDeg (s * m) n) (a : MonoidAlgebra K (Multiplicative (Fin s → K))) :
    (Rep.coinvariantsTensorFreeLEquiv (Rep.trivial K (Multiplicative (Fin s → K)) K)
      (KoszulDeg (s * m) n)) (Rep.coinvariantsTensorMk
        (Rep.trivial K (Multiplicative (Fin s → K)) K)
        (Rep.free K (Multiplicative (Fin s → K)) (KoszulDeg (s * m) n)) r
        (Finsupp.single d a)) =
      Finsupp.single d (augHom (K := K) s a * r) := by
  induction a using monoidAlgebra_induction with
  | h0 =>
    rw [Finsupp.single_zero, map_zero, map_zero, map_zero, zero_mul, Finsupp.single_zero]
  | hadd _ _ hx hy =>
    rw [Finsupp.single_add, map_add, map_add, hx, hy, map_add, add_mul, Finsupp.single_add]
  | hsingle g c =>
    have h1 := Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single
      (A := Rep.trivial K (Multiplicative (Fin s → K)) K) r d g c
    have htriv : (Rep.trivial K (Multiplicative (Fin s → K)) K).ρ g⁻¹ r = r := rfl
    rw [htriv] at h1
    simpa [Rep.coinvariantsTensorMk_apply, augHom_single, smul_eq_mul] using h1

private lemma koszulCoinvariants_d_eq_zero {K : Type} [Field K] [Fintype K] (s m n : ℕ) :
    ((koszulComplex (K := K) s m).coinvariantsTensorObj
      (Rep.trivial K (Multiplicative (Fin s → K)) K)).d (n + 1) n = 0 := by
  let G := Multiplicative (Fin s → K)
  let A := Rep.trivial K G K
  let eX : (((Rep.coinvariantsTensor K G).obj A).obj (Rep.free K G (KoszulDeg (s * m) n))) ≅
      ModuleCat.of K (KoszulDeg (s * m) n →₀ K) :=
    (Rep.coinvariantsTensorFreeLEquiv A (KoszulDeg (s * m) n)).toModuleIso
  suffices h0 : ((Rep.coinvariantsTensor K G).obj A).map (koszulDiff (K := K) s m n) = 0 by
    exact (Functor.mapHomologicalComplex_obj_d _ _ _ (n + 1) n).trans <|
      (congrArg (((Rep.coinvariantsTensor K G).obj A).map)
        (ChainComplex.of_d _ _ n)).trans h0
  rw [← cancel_mono eX.hom, Limits.zero_comp]
  refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun r x ↦ ?_)
  change (Rep.coinvariantsTensorFreeLEquiv A (KoszulDeg (s * m) n))
    (((Rep.coinvariantsTensor K G).obj A).map (koszulDiff (K := K) s m n)
      (Rep.coinvariantsTensorMk A _ r x)) = 0
  induction x using Finsupp.induction with
  | zero => simp
  | single_add d a x _ _ ih =>
    rw [map_add, map_add, map_add, ih, add_zero,
      Rep.coinvariantsTensor_obj_map_coinvariantsTensorMk, koszulDiff_single_mul, map_sum,
      map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi
    · rw [koszulCoinvariantsFree_mk, map_smul, map_mul, augHom_koszulCoeff, mul_zero, smul_zero,
        zero_mul, Finsupp.single_zero]
    · simp

/-- **Torus coinvariant vanishing on `H_b(K^s; K)`** (Quillen 1972, Lemma 11): for any finite field
`K` of size `p ^ m` (`p = ringChar K`) and any `s : ℕ`, there exists `t ∈ Kˣ` such that for every
`1 ≤ b < (p - 1) * m`, `t_* - id` is an automorphism of `H_b(K^s; K)`. -/
theorem isIso_mulAddHom_sub_id_groupHomology {K : Type} [Field K] [Fintype K] {m : ℕ}
    (hm : Fintype.card K = ringChar K ^ m) (s : ℕ) :
    ∃ t : Kˣ, ∀ b : ℕ, 1 ≤ b → b < (ringChar K - 1) * m →
      IsIso (groupHomology.map (mulAddHom s t)
          (A := Rep.trivial K (Multiplicative (Fin s → K)) K)
          (B := Rep.trivial K (Multiplicative (Fin s → K)) K)
          (𝟙 (Rep.trivial K (Multiplicative (Fin s → K)) K)) b -
        𝟙 (groupHomology (Rep.trivial K (Multiplicative (Fin s → K)) K) b)) := by
  classical
  obtain ⟨t, ht⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨t, fun b hb1 hbm ↦ ?_⟩
  let G := Multiplicative (Fin s → K)
  let A := Rep.trivial K G K
  let P := koszulResolution (K := K) (s := s) hm
  let α := koszulMulChainMap (K := K) s m t
  let φId : A ⟶ Rep.res (mulAddHom s t) A := 𝟙 (Rep.trivial K G K)
  have hα0 : α.f 0 ≫ (Rep.resFunctor (mulAddHom s t)).map (P.π.f 0) = P.π.f 0 := by
    refine Rep.free_ext K G _ _ _ fun d ↦ ?_
    obtain rfl : d = koszulDegZero (s * m) := koszulDegZero_unique (s * m) d
    have hw0 : koszulWeight (K := K) s m (koszulDegZero (s * m)) = 0 := by
      simp [koszulWeight, koszulDegZero]
    change (koszulAug (K := K) s m).hom ((koszulMulHom (K := K) s m t 0).hom
      (Finsupp.single (koszulDegZero (s * m)) (MonoidAlgebra.single 1 1))) =
      (koszulAug (K := K) s m).hom
        (Finsupp.single (koszulDegZero (s * m)) (MonoidAlgebra.single 1 1))
    rw [← MonoidAlgebra.one_def, koszulMulHom_single, hw0, pow_zero, one_smul, map_one]
  have hnat := (mulAddHom s t).groupHomologyIso_hom_naturality φId P P α hα0 b
  let C := P.complex.coinvariantsTensorObj A
  let φ : C ⟶ C := (mulAddHom s t).coinvariantsTensorChainMap φId α
  have heq_sub : (groupHomology.map (mulAddHom s t) φId b - 𝟙 _) ≫
      (groupHomologyIso A b P).hom =
      (groupHomologyIso A b P).hom ≫ (HomologicalComplex.homologyMap φ b - 𝟙 _) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, hnat]
  suffices hIso : IsIso (HomologicalComplex.homologyMap φ b - 𝟙 (C.homology b)) by
    have hcomp : IsIso ((groupHomology.map (mulAddHom s t) φId b - 𝟙 _) ≫
        (groupHomologyIso A b P).hom) := by
      rw [heq_sub]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (groupHomologyIso A b P).hom
  let eX (n : ℕ) : C.X n ≅ ModuleCat.of K (KoszulDeg (s * m) n →₀ K) :=
    (Rep.coinvariantsTensorFreeLEquiv A (KoszulDeg (s * m) n)).toModuleIso
  have hd_all : ∀ i j : ℕ, C.d i j = 0 := fun i j ↦ by
    by_cases h : (ComplexShape.down ℕ).Rel i j
    · obtain rfl : j + 1 = i := h
      exact koszulCoinvariants_d_eq_zero s m j
    · exact C.shape i j h
  let hData : (C.sc b).LeftHomologyData :=
    ShortComplex.LeftHomologyData.ofZeros _ (hd_all _ _) (hd_all _ _)
  let hIsoC : C.homology b ≅ C.X b := hData.homologyIso
  have hcomm_H : HomologicalComplex.homologyMap φ b ≫ hIsoC.hom = hIsoC.hom ≫ φ.f b :=
    (ShortComplex.LeftHomologyMapData.ofZeros
      ((HomologicalComplex.shortComplexFunctor _ _ b).map φ)
      (hd_all _ _) (hd_all _ _) (hd_all _ _) (hd_all _ _)).homologyMap_comm
  have hcomm_sub : (HomologicalComplex.homologyMap φ b - 𝟙 _) ≫ hIsoC.hom ≫ (eX b).hom =
      hIsoC.hom ≫ (eX b).hom ≫
        ((eX b).inv ≫ φ.f b ≫ (eX b).hom - 𝟙 (ModuleCat.of K (KoszulDeg (s * m) b →₀ K))) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, ← Category.assoc, hcomm_H, Category.assoc, Iso.hom_inv_id_assoc]
  suffices hdiagIso : IsIso ((eX b).inv ≫ φ.f b ≫ (eX b).hom -
      𝟙 (ModuleCat.of K (KoszulDeg (s * m) b →₀ K))) by
    have hcomp : IsIso ((HomologicalComplex.homologyMap φ b - 𝟙 _) ≫ hIsoC.hom ≫ (eX b).hom) := by
      rw [hcomm_sub]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (hIsoC.hom ≫ (eX b).hom)
  have hφ_diag : ∀ (d : KoszulDeg (s * m) b) (r : K),
      ((eX b).inv ≫ φ.f b ≫ (eX b).hom).hom (Finsupp.single d r) =
        Finsupp.single d (((t : K) ^ koszulWeight (K := K) s m d) * r) := fun d r ↦ by
    change (Rep.coinvariantsTensorFreeLEquiv A (KoszulDeg (s * m) b))
      ((φ.f b).hom (Rep.finsuppToCoinvariantsTensorFree A _ (Finsupp.single d r))) = _
    rw [Rep.finsuppToCoinvariantsTensorFree_single]
    have hmk := (mulAddHom s t).coinvariantsTensorChainMap_f_mk φId α b r
      (Finsupp.single d (MonoidAlgebra.single (1 : G) (1 : K)))
    change (Rep.coinvariantsTensorFreeLEquiv A (KoszulDeg (s * m) b))
      ((((mulAddHom s t).coinvariantsTensorChainMap φId α).f b).hom
        (Rep.coinvariantsTensorMk A ((koszulComplex (K := K) s m).X b) r
          (Finsupp.single d (MonoidAlgebra.single 1 1)))) = _
    rw [hmk]
    change (Rep.coinvariantsTensorFreeLEquiv A (KoszulDeg (s * m) b))
      (Rep.coinvariantsTensorMk A (Rep.free K G (KoszulDeg (s * m) b)) r
        ((koszulMulHom (K := K) s m t b).hom (Finsupp.single d (MonoidAlgebra.single 1 1)))) = _
    rw [← MonoidAlgebra.one_def, koszulMulHom_single, map_one, koszulCoinvariantsFree_mk,
      map_smul, map_one, smul_eq_mul, mul_one]
  have hne1 : ∀ d : KoszulDeg (s * m) b, (t : K) ^ koszulWeight (K := K) s m d - 1 ≠ 0 :=
    fun d h0 ↦ by
      have hdvd : orderOf t ∣ koszulWeight (K := K) s m d :=
        orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [sub_eq_zero] using h0))
      rw [orderOf_eq_card_of_forall_mem_zpowers ht, Nat.card_eq_fintype_card,
        Fintype.card_units, hm] at hdvd
      exact koszulWeight_not_dvd hm hb1 hbm d hdvd
  let invMap : ModuleCat.of K (KoszulDeg (s * m) b →₀ K) ⟶
      ModuleCat.of K (KoszulDeg (s * m) b →₀ K) :=
    ModuleCat.ofHom <| Finsupp.lsum K fun d ↦
      (((t : K) ^ koszulWeight (K := K) s m d - 1)⁻¹ • LinearMap.id) ∘ₗ
        Finsupp.lsingle (R := K) d
  refine ⟨⟨invMap, ModuleCat.hom_ext <| Finsupp.lhom_ext fun d r ↦ ?_,
    ModuleCat.hom_ext <| Finsupp.lhom_ext fun d r ↦ ?_⟩⟩
  · change invMap.hom
      (((eX b).inv ≫ φ.f b ≫ (eX b).hom).hom (Finsupp.single d r) - Finsupp.single d r) =
      Finsupp.single d r
    rw [hφ_diag, ← Finsupp.single_sub]
    simp only [invMap, ModuleCat.hom_ofHom, Finsupp.lsum_single, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, Finsupp.lsingle_apply, Finsupp.smul_single,
      smul_eq_mul]
    rw [← sub_one_mul, ← mul_assoc, inv_mul_cancel₀ (hne1 d), one_mul]
  · change ((eX b).inv ≫ φ.f b ≫ (eX b).hom).hom (invMap.hom (Finsupp.single d r)) -
      invMap.hom (Finsupp.single d r) = Finsupp.single d r
    simp only [invMap, ModuleCat.hom_ofHom, Finsupp.lsum_single, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, Finsupp.lsingle_apply, Finsupp.smul_single,
      smul_eq_mul]
    rw [hφ_diag, ← Finsupp.single_sub, ← sub_one_mul, ← mul_assoc, mul_inv_cancel₀ (hne1 d),
      one_mul]

end TorusAction

end PaperLib.Algebra.KTheory.QuillenFiniteField.AdditiveTorusHomology
