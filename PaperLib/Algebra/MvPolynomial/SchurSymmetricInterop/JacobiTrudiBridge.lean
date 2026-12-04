/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.RingTheory.MvPolynomial.MonomialOrder
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.NewtonPolynomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Init
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Dominance
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Kostka
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Stability
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Basic

/-!
# Jacobi--Trudi, Newton--Girard, and Lexicographic Leading-Monomial Bridges for Schur Polynomials

This module establishes an interoperability layer connecting Schur polynomials, complete
homogeneous symmetric polynomials, elementary symmetric polynomials, power sums, and the graded
ring `TauCeti.SymmetricFunction R` of stable symmetric functions, together with lexicographic
leading-monomial and monic-normalization properties with respect to `MonomialOrder.lex`.

## Main results

* **One-row and one-column specializations**: `schurPoly_oneRow_eq_completeHomogeneous`,
  `schurPoly_oneCol_eq_elementarySymmetric`, their Young-diagram and stable counterparts, and the
  corresponding Jacobi--Trudi and dual Jacobi--Trudi determinantal formulas (including the
  explicit Toeplitz expressions for `h_n` in terms of `e_k` and `e_n` in terms of `h_k`).
* **Generating-function cancellation**: `stableEsymm_hsymm_generatingCancellation`,
  `esymm_hsymm_generatingCancellation`, `esymm_hsymm_generatingCancellation_of_ne_zero`, and the
  formal power-series identity `powerSeries_hsymm_mul_altEsymm`.
* **Newton--Girard recurrences**: `newtonGirard_psum_esymm_recurrence`, its complete homogeneous
  counterpart `newtonGirard_psum_hsymm_recurrence`, and both stable liftings in
  `TauCeti.SymmetricFunction R`.
* **Pieri and Jacobi--Trudi interoperability**: `esymm_one_mul_schurPoly`,
  `hsymm_one_mul_schurPoly`, `esymm_one_mul_schurPoly_eq_hsymm_one_mul`,
  `jacobiTrudi_eq_dualJacobiTrudi_schurPoly`, and `aeval_esymm_newtonMvPolynomial_eq_psum`.
* **Dominance and lexicographic monicity**: `schurPoly_leadingMonomial_dominance`,
  `lex_degree_diagramSchurPoly`, `lex_degree_schurPoly_fin`, `lex_monic_schurPoly_fin`, and
  `lex_monicNormalize_schurPoly_fin`.
* **Concrete and sharpness witnesses**: explicit verifications on `Fin 3` over `ℚ` and `ZMod 2`
  for `[2, 1]` and the hook `[3, 1]`, plus a sharpness witness when `N < μ.parts.card`.
-/

public section

namespace Algebra.SchurBezoutianInterop

open scoped BigOperators MonomialOrder
open MvPolynomial

/-! ### Private combinatorial and algebraic helpers -/

private lemma colLen_zero_ofPartition_eq_card_parts {n : ℕ} (μ : n.Partition) :
    (YoungDiagram.ofPartition μ).colLen 0 = μ.parts.card := by
  rw [YoungDiagram.colLen_ofPartition, Nat.Partition.filter_pos_parts]

private lemma card_parts_indiscrete_le_one (n : ℕ) :
    (Nat.Partition.indiscrete n).parts.card ≤ 1 := by
  rw [← colLen_zero_ofPartition_eq_card_parts]
  exact YoungDiagram.colLen_ofPartition_indiscrete_le_one n

private lemma rowLen_zero_ofPartition_indiscrete (n : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 = n := by
  have hcol : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen 0 ≤ 1 :=
    YoungDiagram.colLen_ofPartition_indiscrete_le_one n
  have hcard := YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol
  rw [YoungDiagram.card_ofPartition] at hcard
  exact hcard.symm

private lemma colLen_ofPartition_indiscrete_of_lt {n i : ℕ} (hi : i < n) :
    (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen i = 1 := by
  rw [YoungDiagram.colLen_ofPartition, Nat.Partition.indiscrete_parts (Nat.ne_zero_of_lt hi)]
  have hfilt : Multiset.filter (i < ·) ({n} : Multiset ℕ) = {n} := by
    rw [Multiset.filter_singleton, ite_eq_left_iff.mpr (fun h => (h hi).elim)]
  rw [hfilt, Multiset.card_singleton]

private lemma rowLen_ofPartition_ones_of_lt {n i : ℕ} (hi : i < n) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).rowLen i = 1 := by
  have hle := YoungDiagram.rowLen_ofPartition_ones_le_one n i
  have hmem : (i, 0) ∈ YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n) := by
    rw [YoungDiagram.mem_iff_lt_colLen, colLen_zero_ofPartition_eq_card_parts,
      TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
    exact hi
  have hpos : 0 < (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).rowLen i :=
    (YoungDiagram.mem_iff_lt_rowLen).mp hmem
  omega

private lemma sum_range_neg_one_pow_mul_esymm_mul_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1),
      (-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - r) =
        if m = 0 then 1 else 0 := by
  have h := TauCeti.sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := σ) R m
  rw [← Finset.sum_range_reflect] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : m + 1 - 1 - r = m - r := by omega
  have hsub2 : m - (m - r) = r := Nat.sub_sub_self hrm
  rw [hsub, hsub2]
  ring

private lemma newton_esymm_range_form {σ R : Type*} [Fintype σ] [CommRing R] (k : ℕ) :
    ∑ r ∈ Finset.range k, (-1 : MvPolynomial σ R) ^ r * esymm σ R r * psum σ R (k - r) =
      (-1 : MvPolynomial σ R) ^ (k + 1) * (k : MvPolynomial σ R) * esymm σ R k := by
  have h := MvPolynomial.mul_esymm_eq_sum (σ := σ) (R := R) k
  have hmul :
      (-1 : MvPolynomial σ R) ^ (k + 1) * ((k : MvPolynomial σ R) * esymm σ R k) =
        ∑ a ∈ Finset.antidiagonal k with a.1 < k,
          (-1 : MvPolynomial σ R) ^ a.1 * esymm σ R a.1 * psum σ R a.2 := by
    rw [h, ← mul_assoc, ← pow_add]
    have heven : Even (k + 1 + (k + 1)) := ⟨k + 1, by omega⟩
    rw [heven.neg_one_pow, one_mul]
  rw [← mul_assoc] at hmul
  rw [hmul]
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => if i < k then (-1 : MvPolynomial σ R) ^ i * esymm σ R i * psum σ R j else 0)]
  rw [Finset.sum_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrk : r < k := Finset.mem_range.mp hr
  simp [hrk]

private lemma sum_range_sub_mul_neg_one_pow_esymm_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.range (m + 1),
      ((m - r : ℕ) : MvPolynomial σ R) * ((-1 : MvPolynomial σ R) ^ r * esymm σ R r *
        hsymm σ R (m - r)) = psum σ R m := by
  have hmne : m ≠ 0 := by omega
  have hzero :
      ∑ r ∈ Finset.range (m + 1),
        (-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - r) = 0 := by
    rw [sum_range_neg_one_pow_mul_esymm_mul_hsymm, ite_eq_right_iff.mpr (fun h => (hmne h).elim)]
  have hadd :
      (∑ r ∈ Finset.range (m + 1),
        (r : MvPolynomial σ R) * ((-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - r))) +
      (∑ r ∈ Finset.range (m + 1),
        ((m - r : ℕ) : MvPolynomial σ R) *
          ((-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - r))) = 0 := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ r ∈ Finset.range (m + 1),
          ((r : MvPolynomial σ R) * ((-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m -
            r)) +
            ((m - r : ℕ) : MvPolynomial σ R) *
              ((-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - r)))
        = ∑ r ∈ Finset.range (m + 1),
            (m : MvPolynomial σ R) *
              ((-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - r)) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hnat : (r : MvPolynomial σ R) + ((m - r : ℕ) : MvPolynomial σ R) =
                (m : MvPolynomial σ R) := by
              rw [← Nat.cast_add, Nat.add_sub_of_le hrm]
            rw [← add_mul, hnat]
      _ = (m : MvPolynomial σ R) *
            ∑ r ∈ Finset.range (m + 1),
              (-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - r) := by
            rw [Finset.mul_sum]
      _ = 0 := by rw [hzero, mul_zero]
  have hneg :
      ∑ r ∈ Finset.range (m + 1),
        ((m - r : ℕ) : MvPolynomial σ R) *
          ((-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - r)) =
        - ∑ r ∈ Finset.range (m + 1),
            (r : MvPolynomial σ R) *
              ((-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - r)) :=
    eq_neg_of_add_eq_zero_right hadd
  rw [hneg]
  have hreflect :
      - ∑ r ∈ Finset.range (m + 1),
          (r : MvPolynomial σ R) *
            ((-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - r)) =
        ∑ b ∈ Finset.range m,
          hsymm σ R b *
            (∑ r ∈ Finset.range (m - b),
              (-1 : MvPolynomial σ R) ^ r * esymm σ R r * psum σ R (m - b - r)) := by
    rw [← Finset.sum_range_reflect]
    rw [Finset.sum_range_succ]
    have hlast : m + 1 - 1 - m = 0 := by omega
    rw [hlast, Nat.cast_zero, zero_mul, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbm : b < m := Finset.mem_range.mp hb
    have hsub1 : m + 1 - 1 - b = m - b := by omega
    have hsub2 : m - (m - b) = b := Nat.sub_sub_self (Nat.le_of_lt hbm)
    rw [hsub1, hsub2, newton_esymm_range_form (σ := σ) (R := R) (m - b)]
    rw [pow_succ]
    ring
  rw [hreflect]
  have hswap :
      ∑ b ∈ Finset.range m,
        hsymm σ R b *
          (∑ r ∈ Finset.range (m - b),
            (-1 : MvPolynomial σ R) ^ r * esymm σ R r * psum σ R (m - b - r)) =
      ∑ c ∈ Finset.Icc 1 m,
        psum σ R c *
          (∑ r ∈ Finset.range (m - c + 1),
            (-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - c - r)) := by
    trans ∑ p ∈ (Finset.range m).sigma (fun b => Finset.range (m - b)),
        hsymm σ R p.1 * ((-1 : MvPolynomial σ R) ^ p.2 * esymm σ R p.2 * psum σ R (m - p.1 - p.2))
    · simp_rw [Finset.mul_sum]
      exact (Finset.sum_sigma (Finset.range m) (fun b => Finset.range (m - b))
        (fun p => hsymm σ R p.1 *
          ((-1 : MvPolynomial σ R) ^ p.2 * esymm σ R p.2 * psum σ R (m - p.1 - p.2)))).symm
    trans ∑ q ∈ (Finset.Icc 1 m).sigma (fun c => Finset.range (m - c + 1)),
        psum σ R q.1 * ((-1 : MvPolynomial σ R) ^ q.2 * esymm σ R q.2 * hsymm σ R (m - q.1 - q.2))
    · refine Finset.sum_bij
        (fun p _ => ⟨m - p.1 - p.2, p.2⟩)
        (fun p hp => ?_)
        (fun p₁ hp₁ p₂ hp₂ h => ?_)
        (fun q hq => ?_)
        (fun p hp => ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega
      · cases p₁ with | mk b₁ r₁ =>
        cases p₂ with | mk b₂ r₂ =>
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h ⊢
        exact ⟨by omega, h.2⟩
      · cases q with | mk c r =>
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
        refine ⟨⟨m - c - r, r⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]
          omega
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
          omega
      · simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have hidx : m - (m - p.1 - p.2) - p.2 = p.1 := by omega
        rw [hidx]
        ring
    · simp_rw [Finset.mul_sum]
      exact Finset.sum_sigma (Finset.Icc 1 m) (fun c => Finset.range (m - c + 1))
        (fun q => psum σ R q.1 *
          ((-1 : MvPolynomial σ R) ^ q.2 * esymm σ R q.2 * hsymm σ R (m - q.1 - q.2)))
  rw [hswap]
  have hsingle :
      ∑ c ∈ Finset.Icc 1 m,
        psum σ R c *
          (∑ r ∈ Finset.range (m - c + 1),
            (-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - c - r)) =
      ∑ c ∈ Finset.Icc 1 m, if c = m then psum σ R m else 0 := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [sum_range_neg_one_pow_mul_esymm_mul_hsymm (m - c)]
    have hcm : c ≤ m := (Finset.mem_Icc.mp hc).2
    by_cases hEq : c = m
    · subst hEq
      simp
    · have hne : m - c ≠ 0 := by omega
      simp [hne, hEq]
  rw [hsingle, Finset.sum_ite_eq']
  simp [Finset.mem_Icc, hm]

private lemma sum_range_neg_one_pow_esymm_mul_sum_hsymm_psum {σ R : Type*} [Fintype σ]
    [DecidableEq σ] [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.range (m + 1),
      (-1 : MvPolynomial σ R) ^ r * esymm σ R r *
        (∑ k ∈ Finset.Icc 1 (m - r), hsymm σ R (m - r - k) * psum σ R k) = psum σ R m := by
  have hswap :
      ∑ r ∈ Finset.range (m + 1),
        (-1 : MvPolynomial σ R) ^ r * esymm σ R r *
          (∑ k ∈ Finset.Icc 1 (m - r), hsymm σ R (m - r - k) * psum σ R k) =
      ∑ k ∈ Finset.Icc 1 m,
        psum σ R k *
          (∑ r ∈ Finset.range (m - k + 1),
            (-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - k - r)) := by
    trans ∑ p ∈ (Finset.range (m + 1)).sigma (fun r => Finset.Icc 1 (m - r)),
        (-1 : MvPolynomial σ R) ^ p.1 * esymm σ R p.1 *
          (hsymm σ R (m - p.1 - p.2) * psum σ R p.2)
    · simp_rw [Finset.mul_sum]
      exact (Finset.sum_sigma (Finset.range (m + 1)) (fun r => Finset.Icc 1 (m - r))
        (fun p => (-1 : MvPolynomial σ R) ^ p.1 * esymm σ R p.1 *
          (hsymm σ R (m - p.1 - p.2) * psum σ R p.2))).symm
    trans ∑ q ∈ (Finset.Icc 1 m).sigma (fun k => Finset.range (m - k + 1)),
        psum σ R q.1 *
          ((-1 : MvPolynomial σ R) ^ q.2 * esymm σ R q.2 * hsymm σ R (m - q.1 - q.2))
    · refine Finset.sum_bij
        (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => ?_)
        (fun p₁ _ p₂ _ h => ?_)
        (fun q hq => ?_)
        (fun p _ => ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega
      · cases p₁ with | mk r₁ k₁ =>
        cases p₂ with | mk r₂ k₂ =>
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h ⊢
        exact ⟨h.2, h.1⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
        omega
      · have hidx : m - p.1 - p.2 = m - p.2 - p.1 := Nat.sub_right_comm m p.1 p.2
        rw [hidx]
        ring
    · simp_rw [Finset.mul_sum]
      exact Finset.sum_sigma (Finset.Icc 1 m) (fun k => Finset.range (m - k + 1))
        (fun q => psum σ R q.1 *
          ((-1 : MvPolynomial σ R) ^ q.2 * esymm σ R q.2 * hsymm σ R (m - q.1 - q.2)))
  rw [hswap]
  have hsingle :
      ∑ k ∈ Finset.Icc 1 m,
        psum σ R k *
          (∑ r ∈ Finset.range (m - k + 1),
            (-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (m - k - r)) =
      ∑ k ∈ Finset.Icc 1 m, if k = m then psum σ R m else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [sum_range_neg_one_pow_mul_esymm_mul_hsymm (m - k)]
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    by_cases hEq : k = m
    · subst hEq
      simp
    · have hne : m - k ≠ 0 := by omega
      simp [hne, hEq]
  rw [hsingle, Finset.sum_ite_eq']
  simp [Finset.mem_Icc, hm]

private lemma sum_range_mapDomain_finVal {N : ℕ} (d : Fin N →₀ ℕ) (k : ℕ) (hk : k ≤ N) :
    ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val d i =
      ∑ i : Fin k, d ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt : (i : ℕ) < N := Nat.lt_of_lt_of_le i.2 hk
  exact Finsupp.mapDomain_apply' Set.univ d (Set.subset_univ _) Fin.val_injective.injOn
    (Set.mem_univ ⟨i.1, hlt⟩)

private lemma sum_take_rowLens_eq_sum_fin {N : ℕ} (μ : YoungDiagram) (k : ℕ) (hk : k ≤ N) :
    (μ.rowLens.take k).sum =
      ∑ i : Fin k, TauCeti.rowLenWeight N μ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by
  rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TauCeti.rowLenWeight_apply]

/-! ### Section 1: One-row and one-column Schur specializations and Toeplitz determinants -/

/-- The Young-diagram Schur polynomial of any one-row diagram (`μ.colLen 0 ≤ 1`) equals the
complete homogeneous symmetric polynomial `h_{|μ|}`. -/
theorem diagramSchurPoly_oneRow_eq_completeHomogeneous {R : Type*} [CommSemiring R]
    (N : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ 1) :
    TauCeti.diagramSchurPoly N R μ = hsymm (Fin N) R μ.card :=
  TauCeti.diagramSchurPoly_eq_hsymm_of_colLen_le_one hμ

/-- The Schur polynomial indexed by the one-row partition `(n)` equals the `n`-th complete
homogeneous symmetric polynomial `h_n`. -/
theorem schurPoly_oneRow_eq_completeHomogeneous {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (n : ℕ) :
    TauCeti.schurPoly σ R (Nat.Partition.indiscrete n) = hsymm σ R n :=
  TauCeti.schurPoly_indiscrete n

/-- In the graded ring of stable symmetric functions, the one-row stable Schur function equals
the complete homogeneous generator `h_n`. -/
theorem stableSchur_indiscrete_eq_stableHsymm (R : Type*) [CommRing R] (n : ℕ) :
    TauCeti.stableSchur R (Nat.Partition.indiscrete n) = TauCeti.stableHsymm R n := by
  refine TauCeti.stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  rw [TauCeti.coe_stableSymmetricProj_stableSchur, TauCeti.coe_stableSymmetricProj_stableHsymm]
  exact schurPoly_oneRow_eq_completeHomogeneous (R := R) n

/-- The Young-diagram Schur polynomial of any one-column diagram (`μ.rowLen 0 ≤ 1`) equals the
elementary symmetric polynomial `e_{|μ|}`. -/
theorem diagramSchurPoly_oneCol_eq_elementarySymmetric {R : Type*} [CommSemiring R]
    (N : ℕ) (μ : YoungDiagram) (hμ : μ.rowLen 0 ≤ 1) :
    TauCeti.diagramSchurPoly N R μ = esymm (Fin N) R μ.card :=
  TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one hμ

/-- The Schur polynomial indexed by the one-column partition `(1^n)` equals the `n`-th elementary
symmetric polynomial `e_n`. -/
theorem schurPoly_oneCol_eq_elementarySymmetric {σ R : Type*} [Fintype σ] [CommSemiring R]
    (n : ℕ) :
    TauCeti.schurPoly σ R (TauCeti.Nat.Partition.ones n) = esymm σ R n :=
  TauCeti.schurPoly_ones n

/-- In the graded ring of stable symmetric functions, the one-column stable Schur function equals
the elementary generator `e_n`. -/
theorem stableSchur_ones_eq_stableEsymm (R : Type*) [CommRing R] (n : ℕ) :
    TauCeti.stableSchur R (TauCeti.Nat.Partition.ones n) = TauCeti.stableEsymm R n := by
  refine TauCeti.stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  rw [TauCeti.coe_stableSymmetricProj_stableSchur, TauCeti.coe_stableSymmetricProj_stableEsymm]
  exact schurPoly_oneCol_eq_elementarySymmetric (R := R) n

/-- The Jacobi--Trudi determinant of size `r ≥ 1` for the one-row partition `(n)` evaluates to
`h_n`. -/
theorem jacobiTrudi_oneRow_det_eq_completeHomogeneous {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (Matrix.of fun i j : Fin r =>
      TauCeti.hsymmInt σ R
        (((YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen i : ℤ) -
          (i : ℕ) + (j : ℕ))).det = hsymm σ R n := by
  have hcard : (Nat.Partition.indiscrete n).parts.card ≤ r :=
    (card_parts_indiscrete_le_one n).trans hr
  rw [← TauCeti.schurPoly_eq_det_hsymmInt (Nat.Partition.indiscrete n) hcard,
    schurPoly_oneRow_eq_completeHomogeneous]

/-- The dual Jacobi--Trudi determinant of size `r ≥ n` for the one-row partition `(n)` evaluates
to `h_n`. -/
theorem dualJacobiTrudi_oneRow_det_eq_completeHomogeneous {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (n : ℕ) {r : ℕ} (hr : n ≤ r) :
    (Matrix.of fun i j : Fin r =>
      TauCeti.esymmInt σ R
        (((YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen i : ℤ) -
          (i : ℕ) + (j : ℕ))).det = hsymm σ R n := by
  have hrow : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).rowLen 0 ≤ r := by
    rw [rowLen_zero_ofPartition_indiscrete]
    exact hr
  rw [← Nat.Partition.schurPoly_eq_det_esymmInt (Nat.Partition.indiscrete n) hrow,
    schurPoly_oneRow_eq_completeHomogeneous]

/-- Explicit `n × n` Toeplitz determinant expressing `h_n` in terms of elementary symmetric
polynomials: `h_n = det (e_{1 - i + j})_{0 ≤ i, j < n}`. -/
theorem hsymm_eq_det_esymmInt {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (n : ℕ) :
    hsymm σ R n =
      (Matrix.of fun i j : Fin n =>
        TauCeti.esymmInt σ R (1 - (i : ℕ) + (j : ℕ))).det := by
  rw [← dualJacobiTrudi_oneRow_det_eq_completeHomogeneous (σ := σ) (R := R) n le_rfl]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [colLen_ofPartition_indiscrete_of_lt i.2]
  norm_num

/-- The `(0..n-1, 1..n)` Toeplitz minor of `TauCeti.esymmToeplitz σ R (n + 1)` equals
`(-1)^n · h_n`. -/
theorem det_submatrix_esymmToeplitz_eq_neg_one_pow_mul_hsymm {σ R : Type*} [Fintype σ]
    [DecidableEq σ] [CommRing R] (n : ℕ) :
    ((TauCeti.esymmToeplitz σ R (n + 1)).submatrix Fin.castSucc Fin.succ).det =
      (-1 : MvPolynomial σ R) ^ n * hsymm σ R n := by
  rw [TauCeti.det_submatrix_esymmToeplitz]
  have hprod :
      (∏ i : Fin n, (-1 : MvPolynomial σ R) ^ (Fin.castSucc i : ℕ)) *
        (∏ j : Fin n, (-1 : MvPolynomial σ R) ^ (Fin.succ j : ℕ)) =
          (-1 : MvPolynomial σ R) ^ n := by
    rw [← Finset.prod_mul_distrib]
    trans ∏ _i : Fin n, (-1 : MvPolynomial σ R)
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Fin.val_castSucc, Fin.val_succ, ← pow_add]
      have hodd : Odd ((i : ℕ) + ((i : ℕ) + 1)) := ⟨i, by omega⟩
      exact hodd.neg_one_pow
    · simp
  have hmat :
      (Matrix.of fun i j : Fin n =>
        TauCeti.esymmInt σ R (((Fin.succ j : Fin (n + 1)) : ℤ) -
          ((Fin.castSucc i : Fin (n + 1)) : ℤ))).det = hsymm σ R n := by
    rw [hsymm_eq_det_esymmInt]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
    congr 1
    push_cast
    ring_nf
  rw [hmat, mul_right_comm, hprod]

/-- The Jacobi--Trudi determinant of size `r ≥ n` for the one-column partition `(1^n)` evaluates
to `e_n`. -/
theorem jacobiTrudi_oneCol_det_eq_elementarySymmetric {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (n : ℕ) {r : ℕ} (hr : n ≤ r) :
    (Matrix.of fun i j : Fin r =>
      TauCeti.hsymmInt σ R
        (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).rowLen i : ℤ) -
          (i : ℕ) + (j : ℕ))).det = esymm σ R n := by
  have hcard : (TauCeti.Nat.Partition.ones n).parts.card ≤ r := by
    rw [TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
    exact hr
  rw [← TauCeti.schurPoly_eq_det_hsymmInt (TauCeti.Nat.Partition.ones n) hcard,
    schurPoly_oneCol_eq_elementarySymmetric]

/-- Explicit `n × n` Toeplitz determinant expressing `e_n` in terms of complete homogeneous
symmetric polynomials: `e_n = det (h_{1 - i + j})_{0 ≤ i, j < n}`. -/
theorem esymm_eq_det_hsymmInt {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] (n : ℕ) :
    esymm σ R n =
      (Matrix.of fun i j : Fin n =>
        TauCeti.hsymmInt σ R (1 - (i : ℕ) + (j : ℕ))).det := by
  rw [← jacobiTrudi_oneCol_det_eq_elementarySymmetric (σ := σ) (R := R) n le_rfl]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [rowLen_ofPartition_ones_of_lt i.2]
  norm_num

/-- The dual Jacobi--Trudi determinant of size `r ≥ 1` for the one-column partition `(1^n)`
evaluates to `e_n`. -/
theorem dualJacobiTrudi_oneCol_det_eq_elementarySymmetric {σ R : Type*} [Fintype σ]
    [CommRing R] (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (Matrix.of fun i j : Fin r =>
      TauCeti.esymmInt σ R
        (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).colLen i : ℤ) -
          (i : ℕ) + (j : ℕ))).det = esymm σ R n := by
  have hrow : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones n)).rowLen 0 ≤ r :=
    (YoungDiagram.rowLen_ofPartition_ones_le_one n 0).trans hr
  rw [← Nat.Partition.schurPoly_eq_det_esymmInt (TauCeti.Nat.Partition.ones n) hrow,
    schurPoly_oneCol_eq_elementarySymmetric]

/-! ### Section 2: Generating-function cancellation between `e_r` and `h_r` -/

/-- Alternating convolution identity between elementary and complete homogeneous symmetric
polynomials: `∑_{r=0}^m (-1)^r e_r h_{m-r} = δ_{m, 0}`. -/
theorem esymm_hsymm_generatingCancellation {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1),
      (-1 : R) ^ r • (esymm σ R r * hsymm σ R (m - r)) = if m = 0 then 1 else 0 := by
  have h := sum_range_neg_one_pow_mul_esymm_mul_hsymm (σ := σ) (R := R) m
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Algebra.smul_def, map_pow, map_neg, map_one, mul_assoc]

/-- For every `m ≠ 0`, the alternating convolution `∑_{r=0}^m (-1)^r e_r h_{m-r}` vanishes. -/
theorem esymm_hsymm_generatingCancellation_of_ne_zero {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    ∑ r ∈ Finset.range (m + 1),
      (-1 : R) ^ r • (esymm σ R r * hsymm σ R (m - r)) = 0 := by
  rw [esymm_hsymm_generatingCancellation, ite_eq_right_iff.mpr (fun h => (hm h).elim)]

/-- Formal power-series generating-function product identity `H(t) · E(-t) = 1`. -/
theorem powerSeries_hsymm_mul_altEsymm {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] :
    PowerSeries.mk (fun n => hsymm σ R n) *
      PowerSeries.mk (fun n => (-1 : MvPolynomial σ R) ^ n * esymm σ R n) = 1 :=
  TauCeti.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one R

/-- The complete homogeneous generating series `H(t)` is a unit in `(MvPolynomial σ R)⟦t⟧`. -/
theorem isUnit_powerSeries_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] :
    IsUnit (PowerSeries.mk fun n => hsymm σ R n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_mk, hsymm_zero]
  exact isUnit_one

/-- The alternating elementary generating series `E(-t)` is a unit in `(MvPolynomial σ R)⟦t⟧`. -/
theorem isUnit_powerSeries_altEsymm {σ R : Type*} [Fintype σ] [CommRing R] :
    IsUnit (PowerSeries.mk fun n => (-1 : MvPolynomial σ R) ^ n * esymm σ R n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_mk, pow_zero, one_mul,
    esymm_zero]
  exact isUnit_one

/-- Generating-function cancellation in the graded ring `TauCeti.SymmetricFunction R` of stable
symmetric functions: `∑_{r=0}^m (-1)^r e_r h_{m-r} = δ_{m, 0}`. -/
theorem stableEsymm_hsymm_generatingCancellation (R : Type*) [CommRing R] (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1),
      (-1 : R) ^ r •
        (DirectSum.of _ r (TauCeti.stableEsymm R r) *
          DirectSum.of _ (m - r) (TauCeti.stableHsymm R (m - r))) =
      if m = 0 then (1 : TauCeti.SymmetricFunction R) else 0 := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d => ?_
  rw [map_sum]
  have hlhs :
      ∑ r ∈ Finset.range (m + 1),
        TauCeti.SymmetricFunction.specialization R d
          ((-1 : R) ^ r •
            (DirectSum.of _ r (TauCeti.stableEsymm R r) *
              DirectSum.of _ (m - r) (TauCeti.stableHsymm R (m - r)))) =
      ∑ r ∈ Finset.range (m + 1),
        (-1 : R) ^ r • (esymm (Fin d) R r * hsymm (Fin d) R (m - r)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, map_mul, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableEsymm,
      TauCeti.coe_stableSymmetricProj_stableHsymm]
  rw [hlhs, esymm_hsymm_generatingCancellation]
  split_ifs <;> simp

/-- For every `m ≠ 0`, the alternating convolution of stable elementary and complete homogeneous
symmetric functions vanishes in `TauCeti.SymmetricFunction R`. -/
theorem stableEsymm_hsymm_generatingCancellation_of_ne_zero (R : Type*) [CommRing R]
    {m : ℕ} (hm : m ≠ 0) :
    ∑ r ∈ Finset.range (m + 1),
      (-1 : R) ^ r •
        (DirectSum.of _ r (TauCeti.stableEsymm R r) *
          DirectSum.of _ (m - r) (TauCeti.stableHsymm R (m - r))) =
      (0 : TauCeti.SymmetricFunction R) := by
  rw [stableEsymm_hsymm_generatingCancellation, ite_eq_right_iff.mpr (fun h => (hm h).elim)]

/-! ### Section 3: Newton--Girard recurrences for `e_m`, `h_m`, and `p_k` -/

/-- Newton--Girard recurrence relating elementary symmetric polynomials and power sums over any
commutative ring: `m · e_m = ∑_{k=1}^m (-1)^{k-1} e_{m-k} p_k`. -/
theorem newtonGirard_psum_esymm_recurrence {σ R : Type*} [Fintype σ] [CommRing R] (m : ℕ) :
    (m : R) • esymm σ R m =
      ∑ k ∈ Finset.Icc 1 m,
        (-1 : R) ^ (k - 1) • (esymm σ R (m - k) * psum σ R k) := by
  have h := newton_esymm_range_form (σ := σ) (R := R) m
  have hmul :
      (m : MvPolynomial σ R) * esymm σ R m =
        ∑ r ∈ Finset.range m,
          (-1 : MvPolynomial σ R) ^ (m - 1 - r) * esymm σ R r * psum σ R (m - r) := by
    have h1 := congrArg (fun x => (-1 : MvPolynomial σ R) ^ (m + 1) * x) h
    rw [← mul_assoc, ← mul_assoc, ← pow_add] at h1
    have heven : Even (m + 1 + (m + 1)) := ⟨m + 1, by omega⟩
    rw [heven.neg_one_pow, one_mul] at h1
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r < m := Finset.mem_range.mp hr
    have hpow :
        (-1 : MvPolynomial σ R) ^ (m + 1) * (-1 : MvPolynomial σ R) ^ r =
          (-1 : MvPolynomial σ R) ^ (m - 1 - r) := by
      rw [← pow_add]
      have hpar : m + 1 + r = (m - 1 - r) + 2 * (r + 1) := by omega
      rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    calc
      (-1 : MvPolynomial σ R) ^ (m + 1) *
          ((-1 : MvPolynomial σ R) ^ r * esymm σ R r * psum σ R (m - r))
        = ((-1 : MvPolynomial σ R) ^ (m + 1) * (-1 : MvPolynomial σ R) ^ r) *
            esymm σ R r * psum σ R (m - r) := by ring
      _ = (-1 : MvPolynomial σ R) ^ (m - 1 - r) * esymm σ R r * psum σ R (m - r) := by
            rw [hpow]
  rw [Algebra.smul_def, map_natCast, hmul]
  refine Finset.sum_bij
    (fun r _ => m - r)
    (fun r hr => ?_)
    (fun r₁ hr₁ r₂ hr₂ hEq => ?_)
    (fun k hk => ?_)
    (fun r hr => ?_)
  · have hrm : r < m := Finset.mem_range.mp hr
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m r⟩
  · have h₁ : r₁ < m := Finset.mem_range.mp hr₁
    have h₂ : r₂ < m := Finset.mem_range.mp hr₂
    omega
  · have hk' := Finset.mem_Icc.mp hk
    refine ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
  · have hrm : r < m := Finset.mem_range.mp hr
    have hsub1 : m - (m - r) = r := Nat.sub_sub_self (Nat.le_of_lt hrm)
    have hsub2 : m - r - 1 = m - 1 - r := by omega
    rw [hsub1, hsub2, Algebra.smul_def, map_pow, map_neg, map_one, mul_assoc]

/-- Stable Newton--Girard recurrence for elementary symmetric functions in
`TauCeti.SymmetricFunction R`: `m · e_m = ∑_{j=0}^{m-1} (-1)^j e_{m-(j+1)} p_{j+1}`. -/
theorem stableNewtonGirard_psum_esymm_recurrence (R : Type*) [CommRing R] (m : ℕ) :
    (m : R) • DirectSum.of (fun k => TauCeti.stableSymmetricSubmodule R k) m
        (TauCeti.stableEsymm R m) =
      ∑ j ∈ Finset.range m,
        (-1 : R) ^ j •
          (DirectSum.of (fun k => TauCeti.stableSymmetricSubmodule R k) (m - (j + 1))
              (TauCeti.stableEsymm R (m - (j + 1))) *
            DirectSum.of (fun k => TauCeti.stableSymmetricSubmodule R k) (j + 1)
              (TauCeti.stablePsum R (Nat.add_one_ne_zero j))) := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d => ?_
  rw [map_smul, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableEsymm, map_sum,
    newtonGirard_psum_esymm_recurrence (σ := Fin d) (R := R) m]
  refine Finset.sum_bij
    (fun k _ => k - 1)
    (fun k hk => ?_)
    (fun k₁ hk₁ k₂ hk₂ hEq => ?_)
    (fun j hj => ?_)
    (fun k hk => ?_)
  · have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · have h₁ := Finset.mem_Icc.mp hk₁
    have h₂ := Finset.mem_Icc.mp hk₂
    omega
  · have hjm : j < m := Finset.mem_range.mp hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · have hk' := Finset.mem_Icc.mp hk
    have hsucc : k - 1 + 1 = k := by omega
    rw [map_smul, map_mul, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableEsymm,
      TauCeti.coe_stableSymmetricProj_stablePsum, hsucc]

/-- Mixed `e`--`h` expression for the `m`-th power sum (`m ≥ 1`):
`p_m = ∑_{r=0}^m (m - r) (-1)^r e_r h_{m-r}`. -/
theorem psum_eq_sum_alt_esymm_mul_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    {m : ℕ} (hm : 1 ≤ m) :
    psum σ R m =
      ∑ r ∈ Finset.range (m + 1),
        ((m - r : ℕ) : R) • ((-1 : R) ^ r • (esymm σ R r * hsymm σ R (m - r))) := by
  rw [← sum_range_sub_mul_neg_one_pow_esymm_hsymm (σ := σ) (R := R) hm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_natCast, map_pow, map_neg, map_one, mul_assoc]

/-- Newton--Girard recurrence relating complete homogeneous symmetric polynomials and power sums
over any commutative ring: `m · h_m = ∑_{k=1}^m h_{m-k} p_k`. -/
theorem newtonGirard_psum_hsymm_recurrence {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (m : ℕ) :
    (m : R) • hsymm σ R m =
      ∑ k ∈ Finset.Icc 1 m, hsymm σ R (m - k) * psum σ R k := by
  let q : ℕ → MvPolynomial σ R := fun n =>
    (n : MvPolynomial σ R) * hsymm σ R n - ∑ k ∈ Finset.Icc 1 n, hsymm σ R (n - k) * psum σ R k
  have hq : ∀ n : ℕ, q n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp [q]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have hconv :
            ∑ r ∈ Finset.range (n + 1),
              (-1 : MvPolynomial σ R) ^ r * esymm σ R r * q (n - r) = 0 := by
          have hsplit :
              ∑ r ∈ Finset.range (n + 1),
                (-1 : MvPolynomial σ R) ^ r * esymm σ R r * q (n - r) =
              (∑ r ∈ Finset.range (n + 1),
                ((n - r : ℕ) : MvPolynomial σ R) *
                  ((-1 : MvPolynomial σ R) ^ r * esymm σ R r * hsymm σ R (n - r))) -
              (∑ r ∈ Finset.range (n + 1),
                (-1 : MvPolynomial σ R) ^ r * esymm σ R r *
                  (∑ k ∈ Finset.Icc 1 (n - r), hsymm σ R (n - r - k) * psum σ R k)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [q]
            ring
          rw [hsplit, sum_range_sub_mul_neg_one_pow_esymm_hsymm hn1,
            sum_range_neg_one_pow_esymm_mul_sum_hsymm_psum hn1, sub_self]
        rw [Finset.sum_range_succ'] at hconv
        have htail :
            ∑ r ∈ Finset.range n,
              (-1 : MvPolynomial σ R) ^ (r + 1) * esymm σ R (r + 1) * q (n - (r + 1)) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [ih (n - (r + 1)) (by omega), mul_zero]
        rw [htail, zero_add] at hconv
        simpa [pow_zero, esymm_zero, Nat.sub_zero] using hconv
  have hqm := sub_eq_zero.mp (hq m)
  rw [Algebra.smul_def, map_natCast]
  exact hqm

/-- Stable Newton--Girard recurrence for complete homogeneous symmetric functions in
`TauCeti.SymmetricFunction R`: `m · h_m = ∑_{j=0}^{m-1} h_{m-(j+1)} p_{j+1}`. -/
theorem stableNewtonGirard_psum_hsymm_recurrence (R : Type*) [CommRing R] (m : ℕ) :
    (m : R) • DirectSum.of (fun k => TauCeti.stableSymmetricSubmodule R k) m
        (TauCeti.stableHsymm R m) =
      ∑ j ∈ Finset.range m,
        DirectSum.of (fun k => TauCeti.stableSymmetricSubmodule R k) (m - (j + 1))
            (TauCeti.stableHsymm R (m - (j + 1))) *
          DirectSum.of (fun k => TauCeti.stableSymmetricSubmodule R k) (j + 1)
            (TauCeti.stablePsum R (Nat.add_one_ne_zero j)) := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d => ?_
  rw [map_smul, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableHsymm, map_sum,
    newtonGirard_psum_hsymm_recurrence (σ := Fin d) (R := R) m]
  refine Finset.sum_bij
    (fun k _ => k - 1)
    (fun k hk => ?_)
    (fun k₁ hk₁ k₂ hk₂ hEq => ?_)
    (fun j hj => ?_)
    (fun k hk => ?_)
  · have hk' := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  · have h₁ := Finset.mem_Icc.mp hk₁
    have h₂ := Finset.mem_Icc.mp hk₂
    omega
  · have hjm : j < m := Finset.mem_range.mp hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · have hk' := Finset.mem_Icc.mp hk
    have hsucc : k - 1 + 1 = k := by omega
    rw [map_mul, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableHsymm,
      TauCeti.coe_stableSymmetricProj_stablePsum, hsucc]

/-- Evaluating the `k`-th Newton polynomial at the elementary symmetric polynomials in `n`
variables recovers the `k`-th power sum `p_k`. -/
theorem aeval_esymm_newtonMvPolynomial_eq_psum (R : Type*) [CommRing R] (n k : ℕ) :
    aeval (fun j : Fin n => esymm (Fin n) R (j + 1)) (TauCeti.newtonMvPolynomial R n k) =
      psum (Fin n) R k :=
  TauCeti.aeval_esymm_newtonMvPolynomial R n k

/-! ### Section 4: Pieri multiplication by `e_1 = h_1` and Jacobi--Trudi interoperability -/

/-- Pieri multiplication of a Schur polynomial by `e_1` sums over partitions adding a vertical
strip of size `1`. -/
theorem esymm_one_mul_schurPoly {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ}
    (ν : n.Partition)
    [DecidablePred fun μ : (n + 1).Partition =>
      (YoungDiagram.ofPartition μ).IsVerticalStrip (YoungDiagram.ofPartition ν)] :
    esymm σ R 1 * TauCeti.schurPoly σ R ν =
      ∑ μ : (n + 1).Partition with
        (YoungDiagram.ofPartition μ).IsVerticalStrip (YoungDiagram.ofPartition ν),
          TauCeti.schurPoly σ R μ := by
  classical
  convert TauCeti.esymm_mul_schurPoly (σ := σ) (R := R) ν 1

/-- Pieri multiplication of a Schur polynomial by `h_1` sums over partitions adding a horizontal
strip (interlacing row lengths) of size `1`. -/
theorem hsymm_one_mul_schurPoly {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] {n : ℕ}
    (ν : n.Partition)
    [DecidablePred fun μ : (n + 1).Partition =>
      (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)] :
    hsymm σ R 1 * TauCeti.schurPoly σ R ν =
      ∑ μ : (n + 1).Partition with
        (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν),
          TauCeti.schurPoly σ R μ := by
  classical
  have h := TauCeti.hsymm_mul_schurPoly (σ := σ) (R := R) ν 1
  rw [hsymm_one] at h ⊢
  convert h

/-- Since `e_1 = h_1 = ∑_i X_i`, multiplying any Schur polynomial by `e_1` agrees with multiplying
it by `h_1`. -/
theorem esymm_one_mul_schurPoly_eq_hsymm_one_mul {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] {n : ℕ} (ν : n.Partition) :
    esymm σ R 1 * TauCeti.schurPoly σ R ν = hsymm σ R 1 * TauCeti.schurPoly σ R ν := by
  rw [esymm_one, hsymm_one]

/-- Consequently, the vertical-strip and horizontal-strip Pieri sums of size `1` produce the exact
same linear combination of Schur polynomials. -/
theorem sum_isVerticalStrip_one_schurPoly_eq_sum_interlacedBy {σ R : Type*} [Fintype σ]
    [CommRing R] {n : ℕ} (ν : n.Partition)
    [DecidablePred fun μ : (n + 1).Partition =>
      (YoungDiagram.ofPartition μ).IsVerticalStrip (YoungDiagram.ofPartition ν)]
    [DecidablePred fun μ : (n + 1).Partition =>
      (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν)] :
    (∑ μ : (n + 1).Partition with
      (YoungDiagram.ofPartition μ).IsVerticalStrip (YoungDiagram.ofPartition ν),
        TauCeti.schurPoly σ R μ) =
    ∑ μ : (n + 1).Partition with
      (YoungDiagram.ofPartition μ).InterlacedBy (YoungDiagram.ofPartition ν),
        TauCeti.schurPoly σ R μ := by
  classical
  rw [← esymm_one_mul_schurPoly, ← hsymm_one_mul_schurPoly,
    esymm_one_mul_schurPoly_eq_hsymm_one_mul]

/-- Interoperability between the Jacobi--Trudi determinant (in complete homogeneous symmetric
polynomials) and the dual Jacobi--Trudi determinant (in elementary symmetric polynomials) for an
arbitrary partition `μ`. -/
theorem jacobiTrudi_eq_dualJacobiTrudi_schurPoly {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] {n : ℕ} (μ : n.Partition) {r₁ r₂ : ℕ}
    (hr₁ : μ.parts.card ≤ r₁) (hr₂ : (YoungDiagram.ofPartition μ).rowLen 0 ≤ r₂) :
    (Matrix.of fun i j : Fin r₁ =>
      TauCeti.hsymmInt σ R (((YoungDiagram.ofPartition μ).rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).det =
    (Matrix.of fun i j : Fin r₂ =>
      TauCeti.esymmInt σ R (((YoungDiagram.ofPartition μ).colLen i : ℤ) - (i : ℕ) +
        (j : ℕ))).det := by
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ r₁ := by
    rw [colLen_zero_ofPartition_eq_card_parts]
    exact hr₁
  exact YoungDiagram.det_hsymmInt_eq_det_esymmInt (YoungDiagram.ofPartition μ) hcol hr₂

/-- Specializing the stable Schur function `s_μ ∈ Λ_R` to `d` variables yields the finite-alphabet
Schur polynomial `s_μ(X_0, ..., X_{d-1})`. -/
theorem specialization_stableSchur (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) (d : ℕ) :
    TauCeti.SymmetricFunction.specialization R d (DirectSum.of _ n (TauCeti.stableSchur R μ)) =
      TauCeti.schurPoly (Fin d) R μ := by
  rw [TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur]

/-- Setting the last variable of a `(d + 1)`-variable Schur polynomial to `0` yields the
`d`-variable Schur polynomial of the same partition. -/
theorem aeval_snoc_zero_schurPoly_eq (R : Type*) [CommSemiring R] {n : ℕ} (d : ℕ)
    (μ : n.Partition) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (TauCeti.schurPoly (Fin (d + 1)) R μ) =
      TauCeti.schurPoly (Fin d) R μ :=
  TauCeti.aeval_snoc_zero_schurPoly d μ

/-- Every Schur polynomial `s_μ` of a partition of `n` is both symmetric and homogeneous of degree
`n`. -/
theorem schurPoly_isSymmetric_and_isHomogeneous {σ R : Type*} [Fintype σ] [CommSemiring R]
    {n : ℕ} (μ : n.Partition) :
    (TauCeti.schurPoly σ R μ).IsSymmetric ∧ (TauCeti.schurPoly σ R μ).IsHomogeneous n :=
  ⟨TauCeti.schurPoly_isSymmetric μ, TauCeti.isHomogeneous_schurPoly μ⟩

/-- Every Schur polynomial in `σ` variables lies in the image of the elementary symmetric
polynomial homomorphism `esymmAlgHom`. -/
theorem schurPoly_exists_eq_aeval_esymm {σ R : Type*} [Fintype σ] [CommRing R]
    {n : ℕ} (μ : n.Partition) :
    ∃ p : MvPolynomial (Fin (Fintype.card σ)) R,
      aeval (fun i : Fin (Fintype.card σ) => esymm σ R (i + 1)) p = TauCeti.schurPoly σ R μ := by
  obtain ⟨p, hp⟩ :=
    MvPolynomial.esymmAlgHom_surjective (σ := σ) (R := R) (le_refl (Fintype.card σ))
      ⟨TauCeti.schurPoly σ R μ, TauCeti.schurPoly_mem_symmetricSubalgebra μ⟩
  refine ⟨p, ?_⟩
  have hval := congrArg Subtype.val hp
  simpa [MvPolynomial.esymmAlgHom_apply] using hval

/-! ### Section 5: Dominance support, lexicographic leading monomials, and `monicNormalize` -/

/-- Dominance triangularity and unit leading coefficient for Schur polynomials: whenever
`μ.parts.card ≤ Fintype.card σ`, the coefficient of `x^{partWeight σ μ}` in `s_μ` is `1`, while
the coefficient of `x^{partWeight σ ν}` vanishes whenever `μ` does not dominate `ν`. -/
theorem schurPoly_leadingMonomial_dominance {σ R : Type*} [Fintype σ] [CommSemiring R]
    {n : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ Fintype.card σ) :
    (TauCeti.schurPoly σ R μ).coeff (TauCeti.partWeight σ μ) = 1 ∧
      ∀ ν : n.Partition, ¬ μ.Dominates ν →
        (TauCeti.schurPoly σ R μ).coeff (TauCeti.partWeight σ ν) = 0 := by
  refine ⟨?_, fun ν hnot =>
    TauCeti.coeff_schurPoly_partWeight_eq_zero_of_not_dominates μ ν hnot⟩
  have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ Fintype.card σ := by
    rw [colLen_zero_ofPartition_eq_card_parts]
    exact hμ
  rw [TauCeti.coeff_schurPoly_partWeight μ μ hcol, TauCeti.kostkaNumber_self, Nat.cast_one]

/-- On `Fin N`, the partition-indexed Schur polynomial coincides with `diagramSchurPoly`. -/
theorem schurPoly_fin_eq_diagramSchurPoly {R : Type*} [CommSemiring R]
    (N : ℕ) {n : ℕ} (μ : n.Partition) :
    TauCeti.schurPoly (Fin N) R μ = TauCeti.diagramSchurPoly N R (YoungDiagram.ofPartition μ) := by
  rw [TauCeti.schurPoly_eq_rename]
  exact TauCeti.rename_diagramSchurPoly (YoungDiagram.ofPartition μ) (Fintype.equivFin (Fin N)).symm

/-- Every exponent vector in the support of `diagramSchurPoly N R μ` is lexicographically at most
`TauCeti.rowLenWeight N μ`. -/
theorem lex_le_rowLenWeight_of_mem_support_diagramSchurPoly {R : Type*} [CommSemiring R]
    (N : ℕ) (μ : YoungDiagram) {d : Fin N →₀ ℕ}
    (hd : d ∈ (TauCeti.diagramSchurPoly N R μ).support) :
    d ≼[MonomialOrder.lex (σ := Fin N)] TauCeti.rowLenWeight N μ := by
  rw [MonomialOrder.lex_le_iff]
  by_contra hnot
  have hlt : toLex (TauCeti.rowLenWeight N μ) < toLex d := lt_of_not_ge hnot
  rw [Finsupp.Lex.lt_iff] at hlt
  obtain ⟨i, hprefix, hstrict⟩ := hlt
  have hkN : (i : ℕ) + 1 ≤ N := i.2
  have hsum_lt :
      (μ.rowLens.take ((i : ℕ) + 1)).sum <
        ∑ m ∈ Finset.range ((i : ℕ) + 1), Finsupp.mapDomain Fin.val d m := by
    rw [sum_take_rowLens_eq_sum_fin μ ((i : ℕ) + 1) hkN,
      sum_range_mapDomain_finVal d ((i : ℕ) + 1) hkN]
    refine Finset.sum_lt_sum (fun j _ => ?_)
      ⟨⟨i.1, Nat.lt_succ_self i.1⟩, Finset.mem_univ _, hstrict⟩
    by_cases hj : (j : ℕ) < (i : ℕ)
    · have hfin : (⟨j.1, Nat.lt_of_lt_of_le j.2 hkN⟩ : Fin N) < i := hj
      exact le_of_eq (hprefix _ hfin)
    · have hjeq : (j : ℕ) = (i : ℕ) := by omega
      have hfineq : (⟨j.1, Nat.lt_of_lt_of_le j.2 hkN⟩ : Fin N) = i := Fin.ext hjeq
      rw [hfineq]
      exact le_of_lt hstrict
  have hzero := TauCeti.coeff_diagramSchurPoly_eq_zero_of_sum_lt (R := R) hsum_lt
  exact (MvPolynomial.mem_support_iff.mp hd) hzero

/-- Exact lexicographic degree of `diagramSchurPoly N R μ` when `μ.colLen 0 ≤ N` over any
nontrivial commutative semiring. -/
theorem lex_degree_diagramSchurPoly {R : Type*} [CommSemiring R] [Nontrivial R]
    (N : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    (MonomialOrder.lex (σ := Fin N)).degree (TauCeti.diagramSchurPoly N R μ) =
      TauCeti.rowLenWeight N μ := by
  have hmem : TauCeti.rowLenWeight N μ ∈ (TauCeti.diagramSchurPoly N R μ).support := by
    rw [MvPolynomial.mem_support_iff, TauCeti.coeff_diagramSchurPoly_rowLenWeight hμ]
    exact one_ne_zero
  have hle₁ :
      TauCeti.rowLenWeight N μ ≼[MonomialOrder.lex (σ := Fin N)]
        (MonomialOrder.lex (σ := Fin N)).degree (TauCeti.diagramSchurPoly N R μ) :=
    MonomialOrder.le_degree_of_mem_support hmem
  have hne : TauCeti.diagramSchurPoly N R μ ≠ 0 :=
    TauCeti.diagramSchurPoly_ne_zero hμ
  have hdeg_mem :
      (MonomialOrder.lex (σ := Fin N)).degree (TauCeti.diagramSchurPoly N R μ) ∈
        (TauCeti.diagramSchurPoly N R μ).support :=
    MonomialOrder.degree_mem_support hne
  have hle₂ :
      (MonomialOrder.lex (σ := Fin N)).degree (TauCeti.diagramSchurPoly N R μ) ≼[
        MonomialOrder.lex (σ := Fin N)] TauCeti.rowLenWeight N μ :=
    lex_le_rowLenWeight_of_mem_support_diagramSchurPoly N μ hdeg_mem
  exact (MonomialOrder.lex (σ := Fin N)).toSyn.injective (le_antisymm hle₂ hle₁)

/-- Over any commutative semiring, `diagramSchurPoly N R μ` has lexicographic leading coefficient
`1` whenever `μ.colLen 0 ≤ N`. -/
theorem lex_leadingCoeff_diagramSchurPoly {R : Type*} [CommSemiring R]
    (N : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    (MonomialOrder.lex (σ := Fin N)).leadingCoeff (TauCeti.diagramSchurPoly N R μ) = 1 := by
  nontriviality R
  rw [MonomialOrder.leadingCoeff, lex_degree_diagramSchurPoly N μ hμ]
  exact TauCeti.coeff_diagramSchurPoly_rowLenWeight hμ

/-- Over any commutative semiring, `diagramSchurPoly N R μ` is lexicographically monic whenever
`μ.colLen 0 ≤ N`. -/
theorem lex_monic_diagramSchurPoly {R : Type*} [CommSemiring R]
    (N : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    (MonomialOrder.lex (σ := Fin N)).Monic (TauCeti.diagramSchurPoly N R μ) :=
  lex_leadingCoeff_diagramSchurPoly N μ hμ

/-- Exact lexicographic degree of `TauCeti.schurPoly (Fin N) R μ` when `μ.parts.card ≤ N`. -/
theorem lex_degree_schurPoly_fin {R : Type*} [CommSemiring R] [Nontrivial R]
    (N : ℕ) {n : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ N) :
    (MonomialOrder.lex (σ := Fin N)).degree (TauCeti.schurPoly (Fin N) R μ) =
      TauCeti.rowLenWeight N (YoungDiagram.ofPartition μ) := by
  rw [schurPoly_fin_eq_diagramSchurPoly]
  refine lex_degree_diagramSchurPoly N (YoungDiagram.ofPartition μ) ?_
  rw [colLen_zero_ofPartition_eq_card_parts]
  exact hμ

/-- Lexicographic leading coefficient of `TauCeti.schurPoly (Fin N) R μ` when
`μ.parts.card ≤ N`. -/
theorem lex_leadingCoeff_schurPoly_fin {R : Type*} [CommSemiring R]
    (N : ℕ) {n : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ N) :
    (MonomialOrder.lex (σ := Fin N)).leadingCoeff (TauCeti.schurPoly (Fin N) R μ) = 1 := by
  rw [schurPoly_fin_eq_diagramSchurPoly]
  refine lex_leadingCoeff_diagramSchurPoly N (YoungDiagram.ofPartition μ) ?_
  rw [colLen_zero_ofPartition_eq_card_parts]
  exact hμ

/-- Every Schur polynomial `TauCeti.schurPoly (Fin N) R μ` with `μ.parts.card ≤ N` is monic with
respect to `MonomialOrder.lex`. -/
theorem lex_monic_schurPoly_fin {R : Type*} [CommSemiring R]
    (N : ℕ) {n : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ N) :
    (MonomialOrder.lex (σ := Fin N)).Monic (TauCeti.schurPoly (Fin N) R μ) :=
  lex_leadingCoeff_schurPoly_fin N μ hμ

/-- Over any field `k`, `diagramSchurPoly N k μ` is fixed by lexicographic `monicNormalize`
whenever `μ.colLen 0 ≤ N`. -/
theorem lex_monicNormalize_diagramSchurPoly {k : Type*} [Field k]
    (N : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) :
    (MonomialOrder.lex (σ := Fin N)).monicNormalize (TauCeti.diagramSchurPoly N k μ) =
      TauCeti.diagramSchurPoly N k μ :=
  (lex_monic_diagramSchurPoly N μ hμ).monicNormalize_eq

/-- Over any field `k`, `TauCeti.schurPoly (Fin N) k μ` is fixed by lexicographic
`monicNormalize` whenever `μ.parts.card ≤ N`. -/
theorem lex_monicNormalize_schurPoly_fin {k : Type*} [Field k]
    (N : ℕ) {n : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ N) :
    (MonomialOrder.lex (σ := Fin N)).monicNormalize (TauCeti.schurPoly (Fin N) k μ) =
      TauCeti.schurPoly (Fin N) k μ :=
  (lex_monic_schurPoly_fin N μ hμ).monicNormalize_eq

/-! ### Section 6: Concrete witnesses on `Fin 3`, `ℚ`, `ZMod 2`, and sharpness -/

/-- Concrete verification on `Fin 3` over `ℚ` for the partition `[2, 1]`
(`TauCeti.Nat.Partition.singletonSecondRow 1`): unit leading coefficient at `[2, 1]`, vanishing
at the strictly dominating partition `[3]`, exact `lex` degree, and `monicNormalize` invariance. -/
theorem witness_partition_twoOne_rat :
    let μ := TauCeti.Nat.Partition.singletonSecondRow 1
    (TauCeti.schurPoly (Fin 3) ℚ μ).coeff (TauCeti.partWeight (Fin 3) μ) = 1 ∧
      (TauCeti.schurPoly (Fin 3) ℚ μ).coeff
        (TauCeti.partWeight (Fin 3) (Nat.Partition.indiscrete 3)) = 0 ∧
      (MonomialOrder.lex (σ := Fin 3)).degree (TauCeti.schurPoly (Fin 3) ℚ μ) =
        TauCeti.rowLenWeight 3 (YoungDiagram.ofPartition μ) ∧
      (MonomialOrder.lex (σ := Fin 3)).monicNormalize (TauCeti.schurPoly (Fin 3) ℚ μ) =
        TauCeti.schurPoly (Fin 3) ℚ μ := by
  intro μ
  have hcard : μ.parts.card ≤ 3 := by
    have hp : μ.parts = {2, 1} := TauCeti.Nat.Partition.singletonSecondRow_parts 1
    rw [hp]
    norm_num
  have hnotdom : ¬ μ.Dominates (Nat.Partition.indiscrete 3) := by
    rw [Nat.Partition.dominates_indiscrete_iff]
    intro heq
    have hparts := congrArg Nat.Partition.parts heq
    rw [TauCeti.Nat.Partition.singletonSecondRow_parts 1,
      Nat.Partition.indiscrete_parts (by decide)] at hparts
    have hcard_eq := congrArg Multiset.card hparts
    norm_num at hcard_eq
  have hdom := schurPoly_leadingMonomial_dominance (σ := Fin 3) (R := ℚ) μ hcard
  exact ⟨hdom.1, hdom.2 (Nat.Partition.indiscrete 3) hnotdom,
    lex_degree_schurPoly_fin 3 μ hcard, lex_monicNormalize_schurPoly_fin 3 μ hcard⟩

/-- Non-vacuity witness on `Fin 3` over `ℚ` for the hook partition `[3, 1]`
(`TauCeti.Nat.Partition.singletonSecondRow 2`): exact `lex` degree, `lex`-monicity, and
`monicNormalize` invariance. -/
theorem witness_hook_threeOne_rat :
    let μ := TauCeti.Nat.Partition.singletonSecondRow 2
    (MonomialOrder.lex (σ := Fin 3)).degree (TauCeti.schurPoly (Fin 3) ℚ μ) =
        TauCeti.rowLenWeight 3 (YoungDiagram.ofPartition μ) ∧
      (MonomialOrder.lex (σ := Fin 3)).Monic (TauCeti.schurPoly (Fin 3) ℚ μ) ∧
      (MonomialOrder.lex (σ := Fin 3)).monicNormalize (TauCeti.schurPoly (Fin 3) ℚ μ) =
        TauCeti.schurPoly (Fin 3) ℚ μ := by
  intro μ
  have hcard : μ.parts.card ≤ 3 := by
    have hp : μ.parts = {3, 1} := TauCeti.Nat.Partition.singletonSecondRow_parts 2
    rw [hp]
    norm_num
  exact ⟨lex_degree_schurPoly_fin 3 μ hcard, lex_monic_schurPoly_fin 3 μ hcard,
    lex_monicNormalize_schurPoly_fin 3 μ hcard⟩

/-- Positive-characteristic witness on `Fin 3` over `ZMod 2`: `[2, 1]` remains fixed by
`monicNormalize`, while the generating-function cancellation and Newton--Girard recurrences hold
in characteristic `2`. -/
theorem witness_partition_twoOne_zmod2 :
    let μ := TauCeti.Nat.Partition.singletonSecondRow 1
    (MonomialOrder.lex (σ := Fin 3)).monicNormalize (TauCeti.schurPoly (Fin 3) (ZMod 2) μ) =
        TauCeti.schurPoly (Fin 3) (ZMod 2) μ ∧
      (∑ r ∈ Finset.range 4,
        (-1 : ZMod 2) ^ r • (esymm (Fin 3) (ZMod 2) r * hsymm (Fin 3) (ZMod 2) (3 - r))) = 0 ∧
      (3 : ZMod 2) • hsymm (Fin 3) (ZMod 2) 3 =
        ∑ k ∈ Finset.Icc 1 3, hsymm (Fin 3) (ZMod 2) (3 - k) * psum (Fin 3) (ZMod 2) k := by
  intro μ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : μ.parts.card ≤ 3 := by
    have hp : μ.parts = {2, 1} := TauCeti.Nat.Partition.singletonSecondRow_parts 1
    rw [hp]
    norm_num
  exact ⟨lex_monicNormalize_schurPoly_fin 3 μ hcard,
    esymm_hsymm_generatingCancellation_of_ne_zero (σ := Fin 3) (R := ZMod 2) (by decide),
    newtonGirard_psum_hsymm_recurrence (σ := Fin 3) (R := ZMod 2) 3⟩

/-- Sharpness witness for the alphabet-size hypothesis `μ.parts.card ≤ N`: for `N = 2` and
`μ = (1, 1, 1)` (`μ.parts.card = 3 > 2`), the Schur polynomial vanishes identically and is
therefore not `MonomialOrder.lex`-monic over `ℚ`. -/
theorem sharpness_schurPoly_eq_zero_and_not_monic_of_card_lt :
    TauCeti.schurPoly (Fin 2) ℚ (TauCeti.Nat.Partition.ones 3) = 0 ∧
      ¬ (MonomialOrder.lex (σ := Fin 2)).Monic
        (TauCeti.schurPoly (Fin 2) ℚ (TauCeti.Nat.Partition.ones 3)) := by
  have hlt : Fintype.card (Fin 2) < (TauCeti.Nat.Partition.ones 3).parts.card := by
    rw [Fintype.card_fin, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
    norm_num
  have hzero : TauCeti.schurPoly (Fin 2) ℚ (TauCeti.Nat.Partition.ones 3) = 0 :=
    TauCeti.schurPoly_eq_zero_of_card_lt (TauCeti.Nat.Partition.ones 3) hlt
  refine ⟨hzero, ?_⟩
  rw [hzero]
  intro hmonic
  have hne : (0 : MvPolynomial (Fin 2) ℚ) ≠ 0 := hmonic.ne_zero
  exact hne rfl

end Algebra.SchurBezoutianInterop
