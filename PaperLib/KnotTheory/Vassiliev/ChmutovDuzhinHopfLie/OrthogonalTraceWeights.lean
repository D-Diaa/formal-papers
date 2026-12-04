/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.FourTermBasics
public import Mathlib.Algebra.Lie.Classical

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Orthogonal Lie Algebra `so_N` Trace Weight Systems

This module constructs the trace weight system
`PaperLib.KnotTheory.Vassiliev.soNWeightSystem N R k : WeightSystem k R` associated with the
defining representation of `LieAlgebra.Orthogonal.so (Fin N) R` over any commutative ring `R`.
Cyclic invariance follows from `Matrix.trace_mul_comm`, `(4T)` invariance follows from the Casimir
`ad`-invariance identity for skew-symmetric matrices, and closed-form evaluations on low-degree
chord diagrams yield separation and non-degeneracy results under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Vassiliev.SoPair`: ordered index pairs `(fst, snd)` with `fst < snd`
  indexing the standard basis of `so(N)`.
* `PaperLib.KnotTheory.Vassiliev.soBasisMat`: elementary skew-symmetric generator
  `E_{ij} - E_{ji}` in `LieAlgebra.Orthogonal.so (Fin N) R`.
* `PaperLib.KnotTheory.Vassiliev.SoColoring`: `so(N)` basis-pair colorings of a perfect matching.
* `PaperLib.KnotTheory.Vassiliev.soNMatchingWeight`,
  `PaperLib.KnotTheory.Vassiliev.soNTraceWeight`, `PaperLib.KnotTheory.Vassiliev.soNWeightSystem`:
  trace weight on perfect matchings, its descent to `ChordDiagram k`, and the bundled `(4T)`
  weight system `WeightSystem k R`.

## Main results

* `PaperLib.KnotTheory.Vassiliev.casimir_ad_invariance`: Casimir `ad`-invariance identity for
  `LieAlgebra.Orthogonal.so (Fin N) R`.
* `PaperLib.KnotTheory.Vassiliev.soNMatchingWeight_cyclicShift`,
  `PaperLib.KnotTheory.Vassiliev.soNMatchingWeight_eq_of_cyclicEquiv`: cyclic invariance.
* `PaperLib.KnotTheory.Vassiliev.soNTraceWeight_satisfiesFourTerm`: four-term invariance `(4T)`.
* `PaperLib.KnotTheory.Vassiliev.soNTraceWeight_emptyChord`,
  `PaperLib.KnotTheory.Vassiliev.soNTraceWeight_singleChord`,
  `PaperLib.KnotTheory.Vassiliev.soNTraceWeight_nonIntersectingTwo`,
  `PaperLib.KnotTheory.Vassiliev.soNTraceWeight_intersectingTwo`: closed-form evaluations at
  degrees `0`, `1`, and `2`.
* `PaperLib.KnotTheory.Vassiliev.soNTraceWeight_singleChord_ne_zero`,
  `PaperLib.KnotTheory.Vassiliev.soNTraceWeight_two_eq`,
  `PaperLib.KnotTheory.Vassiliev.soNTraceWeight_nonIntersectingTwo_ne_intersectingTwo`,
  `PaperLib.KnotTheory.Vassiliev.soThreeWeightSystem_separates_two`: non-degeneracy and separation
  in characteristic zero.

## References

* [C. Kassel, *Quantum groups*][Kassel1995], Graduate Texts in Mathematics, vol. 155,
  Springer-Verlag, New York, 1995, Ch. XX, ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2,
  MR1321145.
* [J. E. Humphreys, *Introduction to Lie algebras and representation theory*][humphreys1972],
  Graduate Texts in Mathematics, vol. 9, Springer-Verlag, New York-Berlin, 1972, Ch. I,
  Sections 1–2 and Section 22, MR323842.

## Tags

Vassiliev invariant, chord diagram, weight system, orthogonal Lie algebra, Casimir
-/

public section

open scoped BigOperators Matrix
open Combinatorics KnotTheory.Vassiliev TauCeti

namespace PaperLib.KnotTheory.Vassiliev

/-! ### 1. Basis Matrices of `so(N)` and Casimir Identities -/

section SoBasis

variable (N : ℕ) (R : Type*) [CommRing R]

/-- Standard elementary skew-symmetric generator `E_{ij} - E_{ji}` in
`LieAlgebra.Orthogonal.so (Fin N) R`. -/
def soBasisMat (i j : Fin N) : LieAlgebra.Orthogonal.so (Fin N) R :=
  ⟨Matrix.single i j (1 : R) - Matrix.single j i (1 : R), by
    rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_sub, Matrix.transpose_single,
      Matrix.transpose_single, neg_sub]⟩

/-- Definitional unfolding of `soBasisMat` as a matrix. -/
theorem soBasisMat_coe (i j : Fin N) :
    (soBasisMat N R i j : Matrix (Fin N) (Fin N) R) =
      Matrix.single i j (1 : R) - Matrix.single j i (1 : R) :=
  (rfl)

/-- Swapping indices negates `soBasisMat`. -/
theorem soBasisMat_swap (i j : Fin N) : soBasisMat N R j i = -soBasisMat N R i j := by
  ext a b
  simp [soBasisMat_coe]

/-- Diagonal generators `soBasisMat i i` vanish. -/
@[simp]
theorem soBasisMat_self (i : Fin N) : soBasisMat N R i i = 0 := by
  ext a b
  simp [soBasisMat_coe]

/-- Ordered index pairs `(fst, snd)` with `fst < snd` indexing the standard basis of `so(N)`. -/
@[ext]
structure SoPair (N : ℕ) : Type where
  /-- Smaller coordinate index. -/
  fst : Fin N
  /-- Larger coordinate index, strictly greater than `fst`. -/
  snd : Fin N
  /-- Ordering constraint selecting one orientation per unordered pair `{fst, snd}`. -/
  lt : fst < snd
  deriving DecidableEq

/-- Finite type instance on `SoPair N`. -/
instance instFintypeSoPair (N : ℕ) : Fintype (SoPair N) :=
  Fintype.ofEquiv (Σ i : Fin N, {j : Fin N // i < j})
    { toFun := fun ⟨i, j, hij⟩ ↦ ⟨i, j, hij⟩
      invFun := fun α ↦ ⟨α.fst, α.snd, α.lt⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

end SoBasis

section CasimirIdentities

variable {N : ℕ} {R : Type*} [CommRing R]

private theorem soBasisMat_apply (i j a b : Fin N) :
    (soBasisMat N R i j : Matrix (Fin N) (Fin N) R) a b =
      (if i = a ∧ j = b then (1 : R) else 0) - (if j = a ∧ i = b then (1 : R) else 0) := by
  simp [soBasisMat_coe, Matrix.single_apply]

private theorem soBasisMat_trace (i j : Fin N) :
    Matrix.trace (soBasisMat N R i j : Matrix (Fin N) (Fin N) R) = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [soBasisMat_apply]
  by_cases h : i = x ∧ j = x
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have h' : ¬ (j = x ∧ i = x) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    simp [h, h']

private theorem soBasisMat_sq_apply (i j p q : Fin N) (hij : i < j) :
    ((soBasisMat N R i j : Matrix (Fin N) (Fin N) R) *
        (soBasisMat N R i j : Matrix (Fin N) (Fin N) R)) p q =
      if p = q ∧ (p = i ∨ p = j) then (-1 : R) else 0 := by
  have hne : i ≠ j := Fin.ne_of_lt hij
  rw [Matrix.mul_apply]
  simp_rw [soBasisMat_apply]
  by_cases hpi : p = i
  · rcases hpi.symm with rfl
    rw [Finset.sum_eq_single j]
    · by_cases hqp : i = q
      · rcases hqp with rfl; simp [hne, hne.symm]
      · simp [hne, hne.symm, hqp]
    · intro b _ hbj
      by_cases hbi : b = i <;> simp [hbj.symm, hbi, hne.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · by_cases hpj : p = j
    · rcases hpj.symm with rfl
      rw [Finset.sum_eq_single i]
      · by_cases hqp : j = q
        · rcases hqp with rfl; simp [hne, hne.symm]
        · simp [hne, hne.symm]
      · intro b _ hbi
        by_cases hbj : b = j <;> simp [hbi.symm, hbj, hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    · have h0 : ∀ b : Fin N,
          ((if i = p ∧ j = b then (1 : R) else 0) -
            (if j = p ∧ i = b then (1 : R) else 0)) *
          ((if i = b ∧ j = q then (1 : R) else 0) -
            (if j = b ∧ i = q then (1 : R) else 0)) = 0 := fun b ↦ by
        simp [Ne.symm hpi, Ne.symm hpj]
      rw [Finset.sum_eq_zero fun b _ ↦ h0 b]
      simp [hpi, hpj]

private theorem card_soPair_mem_eq (N : ℕ) (p : Fin N) :
    (Finset.univ.filter fun α : SoPair N ↦ p = α.fst ∨ p = α.snd).card = N - 1 := by
  let S : Finset (Fin N) := Finset.univ.erase p
  let F : Finset (SoPair N) := Finset.univ.filter fun α : SoPair N ↦ p = α.fst ∨ p = α.snd
  let e : F ≃ S :=
    { toFun := fun ⟨⟨i, j, hij⟩, hmem⟩ ↦
        have hor : p = i ∨ p = j := (Finset.mem_filter.mp hmem).2
        if hpi : p = i then ⟨j, Finset.mem_erase.mpr ⟨(hpi ▸ hij).ne', Finset.mem_univ _⟩⟩
        else ⟨i, Finset.mem_erase.mpr ⟨fun h ↦ hpi h.symm, Finset.mem_univ _⟩⟩
      invFun := fun ⟨k, hk⟩ ↦
        have hkp : k ≠ p := (Finset.mem_erase.mp hk).1
        if hpk : p < k then
          ⟨⟨p, k, hpk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
        else
          ⟨⟨k, p, lt_of_le_of_ne (not_lt.mp hpk) hkp⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
      left_inv := fun ⟨⟨i, j, hij⟩, hmem⟩ ↦ by
        have hor : p = i ∨ p = j := (Finset.mem_filter.mp hmem).2
        dsimp only
        rcases hor with hpi | hpj
        · have hlt : p < j := hpi ▸ hij
          rw [dite_eq_left hpi, dite_eq_left hlt]
          simp [hpi]
        · have hne : p ≠ i := hpj ▸ hij.ne'
          have hnlt : ¬ p < i := not_lt.mpr (hpj ▸ hij.le)
          rw [dite_eq_right hne, dite_eq_right hnlt]
          simp [hpj]
      right_inv := fun ⟨k, hk⟩ ↦ by
        have hkp : k ≠ p := (Finset.mem_erase.mp hk).1
        dsimp only
        by_cases hpk : p < k
        · simp [hpk]
        · simp [hpk, hkp.symm] }
  change F.card = N - 1
  rw [← Fintype.card_coe F, Fintype.card_congr e, Fintype.card_coe S,
    Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]

private theorem sum_soBasisMat_sq :
    (∑ α : SoPair N, (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) *
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)) =
      -((N - 1 : ℕ) : R) • (1 : Matrix (Fin N) (Fin N) R) := by
  ext p q
  simp only [Matrix.sum_apply]
  have hterm (α : SoPair N) :
      ((soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)) p q =
        if p = q ∧ (p = α.fst ∨ p = α.snd) then (-1 : R) else 0 :=
    soBasisMat_sq_apply α.fst α.snd p q α.lt
  simp_rw [hterm]
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    simp only [true_and, ↓reduceIte, mul_one]
    have hsum : (∑ α : SoPair N, if p = α.fst ∨ p = α.snd then (-1 : R) else 0) =
        ((Finset.univ.filter fun α : SoPair N ↦ p = α.fst ∨ p = α.snd).card : R) *
          (-1 : R) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, card_soPair_mem_eq]
    ring
  · simp only [hpq, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]

private theorem sum_soBasisMat_mul_apply_of_lt {p q : Fin N} (hpq : p < q) (r s : Fin N) :
    (∑ α : SoPair N,
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) p q *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) r s) =
      (if p = r ∧ q = s then (1 : R) else 0) - (if p = s ∧ q = r then (1 : R) else 0) := by
  classical
  simp_rw [soBasisMat_apply]
  let α₀ : SoPair N := ⟨p, q, hpq⟩
  have hterm (α : SoPair N) :
      ((if α.fst = p ∧ α.snd = q then (1 : R) else 0) -
        (if α.snd = p ∧ α.fst = q then (1 : R) else 0)) *
      ((if α.fst = r ∧ α.snd = s then (1 : R) else 0) -
        (if α.snd = r ∧ α.fst = s then (1 : R) else 0)) =
      if α = α₀ then
        ((if p = r ∧ q = s then (1 : R) else 0) - (if q = r ∧ p = s then (1 : R) else 0))
      else 0 := by
    have hno : ¬ (α.snd = p ∧ α.fst = q) := fun ⟨h1, h2⟩ ↦
      absurd (h2.symm ▸ h1 ▸ α.lt) (not_lt.mpr hpq.le)
    rw [ite_eq_right hno, sub_zero]
    by_cases hα : α = α₀
    · subst hα; simp [α₀]
    · have hno1 : ¬ (α.fst = p ∧ α.snd = q) := fun ⟨h1, h2⟩ ↦ hα (SoPair.ext h1 h2)
      simp [hno1, hα]
  simp_rw [hterm]
  rw [Finset.sum_eq_single α₀ (fun α _ hne ↦ ite_eq_right hne)
      (fun h ↦ absurd (Finset.mem_univ α₀) h), ite_eq_left rfl]
  by_cases h1 : p = r ∧ q = s <;> by_cases h2 : p = s ∧ q = r
  · obtain ⟨rfl, rfl⟩ := h1; exact absurd h2.1 hpq.ne
  · simp [h1, and_comm]
  · simp [h2, and_comm]
  · simp [h1, h2, and_comm]

private theorem sum_soBasisMat_mul_apply (p q r s : Fin N) :
    (∑ α : SoPair N,
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) p q *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) r s) =
      (if p = r ∧ q = s then (1 : R) else 0) - (if p = s ∧ q = r then (1 : R) else 0) := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact sum_soBasisMat_mul_apply_of_lt hpq r s
  · have hterm (α : SoPair N) :
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) p p *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) r s = 0 := by
      have h1 : ¬ (α.fst = p ∧ α.snd = p) := fun ⟨ha, hb⟩ ↦ α.lt.ne (ha.trans hb.symm)
      have h2 : ¬ (α.snd = p ∧ α.fst = p) := fun ⟨ha, hb⟩ ↦ α.lt.ne (hb.trans ha.symm)
      simp [soBasisMat_apply, h1, h2]
    rw [Finset.sum_eq_zero fun α _ ↦ hterm α]
    by_cases h : p = r ∧ p = s
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : ¬ (p = s ∧ p = r) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
      simp [h, h']
  · have hsymm :
        (∑ α : SoPair N,
            (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) p q *
              (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) r s) =
          ∑ α : SoPair N,
            (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) q p *
              (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) s r := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hso : (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)ᵀ =
          -(soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) :=
        (LieAlgebra.Orthogonal.mem_so (Fin N) R _).mp (soBasisMat N R α.fst α.snd).2
      have hpq_eq : (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) p q =
          -(soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) q p := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hso q) p
      have hrs_eq : (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) r s =
          -(soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) s r := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hso s) r
      rw [hpq_eq, hrs_eq, neg_mul_neg]
    rw [hsymm, sum_soBasisMat_mul_apply_of_lt hqp s r]
    simp [and_comm]

private theorem sum_soBasisMat_sandwich (Z : Matrix (Fin N) (Fin N) R) (hZ : Zᵀ = -Z)
    (hZtr : Z.trace = 0) :
    (∑ α : SoPair N, (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) * Z *
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)) = -Z := by
  ext x w
  simp only [Matrix.sum_apply]
  simp_rw [Matrix.mul_apply]
  have hswap : (∑ α : SoPair N, ∑ b : Fin N, (∑ a : Fin N,
      (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) x a * Z a b) *
      (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) b w) =
      ∑ b : Fin N, ∑ a : Fin N, Z a b * ∑ α : SoPair N,
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) x a *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) b w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hswap]
  simp_rw [sum_soBasisMat_mul_apply]
  have h1 : (∑ b : Fin N, ∑ a : Fin N, Z a b *
      ((if x = b ∧ a = w then (1 : R) else 0) - (if x = w ∧ a = b then (1 : R) else 0))) =
      Z w x - (if x = w then Z.trace else 0) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single w]
        · simp
        · intro a _ haw; simp [haw]
        · intro h; exact absurd (Finset.mem_univ w) h
      · intro b _ hbx; refine Finset.sum_eq_zero fun a _ ↦ ?_; simp [hbx.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    · by_cases hxw : x = w
      · subst hxw
        simp only [true_and, Matrix.trace, Matrix.diag_apply]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro a _ hab; simp [hab]
        · intro h; exact absurd (Finset.mem_univ b) h
      · simp [hxw]
  rw [h1, hZtr]
  simp only [ite_self, sub_zero, Matrix.neg_apply]
  have hwx : Z w x = (-Z) x w := by
    rw [← hZ, Matrix.transpose_apply]
  simpa using hwx

private theorem sum_soBasisMat_triple (Z Y : Matrix (Fin N) (Fin N) R) :
    (∑ α : SoPair N, Z * (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) * Y *
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)) =
      Z * Yᵀ - Matrix.trace Y • Z := by
  ext x w
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hexpand : (∑ α : SoPair N, (Z * (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) *
      Y * (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)) x w) =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, Z x a * Y b c * ∑ α : SoPair N,
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) a b *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) c w := by
    have hterm (α : SoPair N) :
        (Z * (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) * Y *
            (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)) x w =
          ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, Z x a * Y b c *
            ((soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) a b *
              (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) c w) := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      have hcomm : (∑ c : Fin N, ∑ b : Fin N, ∑ a : Fin N,
            Z x a * (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) a b * Y b c *
              (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) c w) =
          ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            Z x a * (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) a b * Y b c *
              (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) c w := by
        calc
          _ = ∑ c : Fin N, ∑ a : Fin N, ∑ b : Fin N,
                Z x a * (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) a b * Y b c *
                  (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) c w :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ a : Fin N, ∑ c : Fin N, ∑ b : Fin N,
                Z x a * (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) a b * Y b c *
                  (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) c w :=
            Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexpand]
  simp_rw [sum_soBasisMat_mul_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro b _ hbw; refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [hbw]
    · intro h; exact absurd (Finset.mem_univ w) h
  · simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_eq_single w]
    · simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, ← Finset.mul_sum]
      rw [mul_comm (Z x w)]
    · intro a _ haw
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      simp [haw]
    · intro h; exact absurd (Finset.mem_univ w) h

private theorem sum_soBasisMat_conj_eq (Y : Matrix (Fin N) (Fin N) R) :
    (∑ α : SoPair N, (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) * Y *
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)) =
      Yᵀ - Matrix.trace Y • (1 : Matrix (Fin N) (Fin N) R) := by
  simpa only [Matrix.one_mul] using
    sum_soBasisMat_triple (N := N) (R := R) (1 : Matrix (Fin N) (Fin N) R) Y

/-- **Casimir `ad`-invariance identity** for `LieAlgebra.Orthogonal.so (Fin N) R`: for every
skew-symmetric matrix `X ∈ so(N)` and every `N × N` matrix `Y`,
`∑ α, ([X, M_α] * Y * M_α + M_α * Y * [X, M_α]) = 0`. -/
theorem casimir_ad_invariance (X : LieAlgebra.Orthogonal.so (Fin N) R)
    (Y : Matrix (Fin N) (Fin N) R) :
    (∑ α : SoPair N,
        (((X : Matrix (Fin N) (Fin N) R) *
            (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) -
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) *
            (X : Matrix (Fin N) (Fin N) R)) * Y *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) +
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) * Y *
          ((X : Matrix (Fin N) (Fin N) R) *
            (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) -
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) *
            (X : Matrix (Fin N) (Fin N) R)))) = 0 := by
  -- Step 1: Expand the commutators `[X, M_α]` to isolate four `M_α * W * M_α` contractions.
  let Xm : Matrix (Fin N) (Fin N) R := (X : Matrix (Fin N) (Fin N) R)
  have hX : Xmᵀ = -Xm := (LieAlgebra.Orthogonal.mem_so (Fin N) R Xm).mp X.2
  have hsum : (∑ α : SoPair N,
      (((X : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) -
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) *
          (X : Matrix (Fin N) (Fin N) R)) * Y *
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) +
      (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) * Y *
        ((X : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) -
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) *
          (X : Matrix (Fin N) (Fin N) R)))) =
      ∑ α : SoPair N,
        (Xm * ((soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) * Y *
            (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)) -
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) * (Xm * Y) *
            (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) +
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) * (Y * Xm) *
            (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) -
          ((soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) * Y *
            (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)) * Xm) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Xm, sub_mul, mul_sub, Matrix.mul_assoc]
    abel
  -- Step 2: Contract each sum via `sum_soBasisMat_conj_eq` and cancel via `Xᵀ = -X`.
  rw [hsum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_soBasisMat_conj_eq]
  simp only [Matrix.transpose_mul, hX, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_mul_comm Y Xm]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]
  abel

private theorem casimir_fourTerm_matrix (X : LieAlgebra.Orthogonal.so (Fin N) R)
    (A B C : Matrix (Fin N) (Fin N) R) :
    (∑ β : SoPair N,
        ((X : Matrix (Fin N) (Fin N) R) * A * (X : Matrix (Fin N) (Fin N) R) *
            (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * B *
            (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * C -
          (X : Matrix (Fin N) (Fin N) R) * A *
            (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) *
            (X : Matrix (Fin N) (Fin N) R) * B *
            (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * C +
          (X : Matrix (Fin N) (Fin N) R) * A *
            (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * B *
            (X : Matrix (Fin N) (Fin N) R) *
            (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * C -
          (X : Matrix (Fin N) (Fin N) R) * A *
            (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * B *
            (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) *
            (X : Matrix (Fin N) (Fin N) R) * C)) = 0 := by
  let Xm : Matrix (Fin N) (Fin N) R := (X : Matrix (Fin N) (Fin N) R)
  have hsum : (∑ β : SoPair N,
      (Xm * A * Xm * (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * B *
          (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * C -
        Xm * A * (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * Xm * B *
          (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * C +
        Xm * A * (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * B * Xm *
          (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * C -
        Xm * A * (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * B *
          (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * Xm * C)) =
      (Xm * A) * (∑ β : SoPair N,
        ((Xm * (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) -
            (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * Xm) * B *
            (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) +
          (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * B *
            (Xm * (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) -
              (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * Xm))) * C := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [sub_mul, mul_sub, mul_add, add_mul, Matrix.mul_assoc]
    abel
  change (∑ β : SoPair N, _) = 0
  rw [hsum, casimir_ad_invariance (N := N) (R := R) X B, Matrix.mul_zero, Matrix.zero_mul]

end CasimirIdentities

/-! ### 2. The `so_N` Trace Weight System on Chord Diagrams -/

section WeightDefinition

variable (N : ℕ) (R : Type*) [CommRing R]

/-- Type of `so(N)` basis-pair colorings of the chords of a perfect matching
`p : PerfectMatching (Fin (2 * k))`. -/
abbrev SoColoring {k : ℕ} (p : PerfectMatching (Fin (2 * k))) : Type :=
  {χ : Fin (2 * k) → SoPair N // ∀ i : Fin (2 * k), χ (p.val i) = χ i}

/-- Matrix trace weight on a concrete perfect matching `p : PerfectMatching (Fin (2 * k))`
associated with the defining representation of `LieAlgebra.Orthogonal.so (Fin N) R`. -/
def soNMatchingWeight {k : ℕ} (p : PerfectMatching (Fin (2 * k))) : R :=
  ∑ χ : SoColoring N p,
    Matrix.trace (List.ofFn fun i : Fin (2 * k) ↦
      (soBasisMat N R (χ.1 i).fst (χ.1 i).snd : Matrix (Fin N) (Fin N) R)).prod

/-- Defining equation for `soNMatchingWeight`. -/
theorem soNMatchingWeight_def {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    soNMatchingWeight N R p =
      ∑ χ : SoColoring N p,
        Matrix.trace (List.ofFn fun i : Fin (2 * k) ↦
          (soBasisMat N R (χ.1 i).fst (χ.1 i).snd : Matrix (Fin N) (Fin N) R)).prod :=
  (rfl)

private theorem trace_list_ofFn_finRotate_symm {n : ℕ}
    (g : Fin n → Matrix (Fin N) (Fin N) R) :
    Matrix.trace (List.ofFn fun i : Fin n ↦ g ((finRotate n).symm i)).prod =
      Matrix.trace (List.ofFn g).prod := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hsplitL : (List.ofFn fun i : Fin (m + 1) ↦ g ((finRotate (m + 1)).symm i)) =
        [g (Fin.last m)] ++ List.ofFn fun i : Fin m ↦ g i.castSucc := by
      refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
      simp only [List.length_ofFn] at hj1
      rcases j with _ | j
      · simp only [List.getElem_ofFn, List.cons_append, List.nil_append, List.getElem_cons_zero]
        congr 1
      · simp only [List.getElem_ofFn, List.cons_append, List.nil_append, List.getElem_cons_succ]
        congr 1
        have hjlt : j < m := Nat.lt_of_succ_lt_succ hj1
        have hrot : (finRotate (m + 1)) ⟨j, Nat.lt_succ_of_lt hjlt⟩ = ⟨j + 1, hj1⟩ := by
          rw [finRotate_apply]
          ext
          simp [Fin.val_add, Nat.mod_eq_of_lt hj1]
        have hsymm := congrArg (finRotate (m + 1)).symm hrot
        rw [Equiv.symm_apply_apply] at hsymm
        exact hsymm.symm
    have hsplitR : List.ofFn g =
        (List.ofFn fun i : Fin m ↦ g i.castSucc) ++ [g (Fin.last m)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [hsplitL, hsplitR, List.prod_append, List.prod_append, Matrix.trace_mul_comm]

/-- `soNMatchingWeight` is invariant under cyclic rotation of the boundary points, by
`Matrix.trace_mul_comm`. -/
theorem soNMatchingWeight_cyclicShift {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    soNMatchingWeight N R p.cyclicShift = soNMatchingWeight N R p := by
  classical
  let e : SoColoring N p.cyclicShift ≃ SoColoring N p :=
    { toFun := fun χ ↦
        ⟨fun i ↦ χ.1 ((finRotate (2 * k)).symm i), fun i ↦ by
          have h := χ.2 ((finRotate (2 * k)).symm (p.val i))
          have hcs : p.cyclicShift.val ((finRotate (2 * k)).symm (p.val i)) =
              (finRotate (2 * k)).symm i := by
            rw [PerfectMatching.cyclicShift_val_apply, Equiv.apply_symm_apply, p.apply_apply]
          rw [hcs] at h
          exact h.symm⟩
      invFun := fun χ ↦
        ⟨fun i ↦ χ.1 (finRotate (2 * k) i), fun i ↦ by
          dsimp only
          rw [PerfectMatching.cyclicShift_val_apply, Equiv.apply_symm_apply, χ.2]⟩
      left_inv := fun χ ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only
        rw [Equiv.symm_apply_apply]
      right_inv := fun χ ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only
        rw [Equiv.apply_symm_apply] }
  simp only [soNMatchingWeight_def]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  exact (trace_list_ofFn_finRotate_symm N R
    (fun i : Fin (2 * k) ↦
      (soBasisMat N R (χ.1 i).fst (χ.1 i).snd : Matrix (Fin N) (Fin N) R))).symm

/-- `soNMatchingWeight` is invariant under cyclic equivalence of perfect matchings. -/
theorem soNMatchingWeight_eq_of_cyclicEquiv {k : ℕ}
    {p q : PerfectMatching (Fin (2 * k))} (h : p.CyclicEquiv k q) :
    soNMatchingWeight N R p = soNMatchingWeight N R q := by
  have hq : ∃ i : ℕ, (PerfectMatching.cyclicShift^[i]) p = q :=
    (PerfectMatching.cyclicEquiv_iff k p q).mp h
  obtain ⟨i, rfl⟩ := hq
  clear h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', soNMatchingWeight_cyclicShift, ih]

/-- The `so(N)` trace weight of an unoriented chord diagram `c : ChordDiagram k` over `R`. -/
def soNTraceWeight (k : ℕ) : ChordDiagram k → R :=
  Quotient.lift (soNMatchingWeight N R) fun _ _ h ↦ soNMatchingWeight_eq_of_cyclicEquiv N R h

/-- Evaluation of `soNTraceWeight` on `ChordDiagram.mk p`. -/
@[simp]
theorem soNTraceWeight_mk {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    soNTraceWeight N R k (ChordDiagram.mk p) = soNMatchingWeight N R p := by
  rw [soNTraceWeight, ChordDiagram.mk_def, Quotient.lift_mk]

/-- Unapplied defining equation for `soNTraceWeight`. -/
theorem soNTraceWeight_def (k : ℕ) :
    soNTraceWeight N R k =
      Quotient.lift (soNMatchingWeight N R) fun _ _ h ↦
        soNMatchingWeight_eq_of_cyclicEquiv N R h :=
  (rfl)

end WeightDefinition

/-! ### 3. `(4T)` Invariance via Casimir `ad`-Invariance and Bundled Weight System -/

section FourTermInvariance

variable (N : ℕ) (R : Type*) [CommRing R]

private def modelColoring {n : ℕ} (cfg : FourTermConfig n)
    (α β : SoPair N) (ψ : SoColoring N cfg.matching) : FourTermConfig.ModelDart n → SoPair N
  | none => α
  | some (Sum.inl ⟨0, _⟩) => α
  | some (Sum.inl ⟨1, _⟩) => β
  | some (Sum.inl ⟨2, _⟩) => β
  | some (Sum.inl ⟨_ + 3, h⟩) => False.elim (by omega)
  | some (Sum.inr u) => ψ.1 u

private noncomputable def modelColoringEquiv {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    SoColoring N (cfg.diagram idx) ≃
      SoPair N × SoPair N × SoColoring N cfg.matching :=
  { toFun := fun χ ↦
      (χ.1 ((cfg.dartEquiv idx).symm none),
       χ.1 ((cfg.dartEquiv idx).symm (some (Sum.inl 1))),
       ⟨fun u ↦ χ.1 ((cfg.dartEquiv idx).symm (some (Sum.inr u))), fun u ↦ by
         have h := χ.2 ((cfg.dartEquiv idx).symm (some (Sum.inr u)))
         have hval : (cfg.diagram idx).val ((cfg.dartEquiv idx).symm (some (Sum.inr u))) =
             (cfg.dartEquiv idx).symm (some (Sum.inr (cfg.matching.val u))) := by
           rw [FourTermConfig.diagram_val_eq_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
             FourTermConfig.modelMatching_inr]
         rw [hval] at h
         exact h⟩)
    invFun := fun ⟨α, β, ψ⟩ ↦
      ⟨fun i ↦ modelColoring N cfg α β ψ (cfg.dartEquiv idx i), fun i ↦ by
        have hdiag : (cfg.diagram idx).val i =
            (cfg.dartEquiv idx).symm
              ((FourTermConfig.modelMatching cfg.matching).val (cfg.dartEquiv idx i)) := by
          rw [FourTermConfig.diagram_val_eq_iff, Equiv.apply_symm_apply]
        rw [hdiag]
        dsimp only
        rw [Equiv.apply_symm_apply]
        rcases cfg.dartEquiv idx i with _ | ⟨j, hj⟩ | u
        · rw [FourTermConfig.modelMatching_none]; rfl
        · rcases j with _ | _ | _ | k
          · exact show modelColoring N cfg α β ψ
                ((FourTermConfig.modelMatching cfg.matching).val (some (Sum.inl 0))) =
              modelColoring N cfg α β ψ (some (Sum.inl 0)) by
              rw [FourTermConfig.modelMatching_inl_zero]; rfl
          · exact show modelColoring N cfg α β ψ
                ((FourTermConfig.modelMatching cfg.matching).val (some (Sum.inl 1))) =
              modelColoring N cfg α β ψ (some (Sum.inl 1)) by
              rw [FourTermConfig.modelMatching_inl_one]; rfl
          · exact show modelColoring N cfg α β ψ
                ((FourTermConfig.modelMatching cfg.matching).val (some (Sum.inl 2))) =
              modelColoring N cfg α β ψ (some (Sum.inl 2)) by
              rw [FourTermConfig.modelMatching_inl_two]; rfl
          · omega
        · simp only [FourTermConfig.modelMatching_inr, modelColoring]
          exact ψ.2 u⟩
    left_inv := fun χ ↦ Subtype.ext <| funext fun i ↦ by
      dsimp only
      rcases h : cfg.dartEquiv idx i with _ | ⟨j, hj⟩ | u
      · dsimp only [modelColoring]
        rw [(Equiv.symm_apply_eq _).mpr h.symm]
      · rcases j with _ | _ | _ | k
        · have h0 : (cfg.diagram idx).val i = (cfg.dartEquiv idx).symm none := by
            rw [FourTermConfig.diagram_val_eq_iff, h, Equiv.apply_symm_apply]
            exact FourTermConfig.modelMatching_inl_zero cfg.matching
          dsimp only [modelColoring]
          rw [← h0]
          exact χ.2 i
        · dsimp only [modelColoring]
          rw [(Equiv.symm_apply_eq _).mpr (show some (Sum.inl 1) = cfg.dartEquiv idx i from h.symm)]
        · have h2 : (cfg.diagram idx).val i = (cfg.dartEquiv idx).symm (some (Sum.inl 1)) := by
            rw [FourTermConfig.diagram_val_eq_iff, h, Equiv.apply_symm_apply]
            exact FourTermConfig.modelMatching_inl_two cfg.matching
          dsimp only [modelColoring]
          rw [← h2]
          exact χ.2 i
        · omega
      · dsimp only [modelColoring]
        rw [(Equiv.symm_apply_eq _).mpr h.symm]
    right_inv := fun ⟨α, β, ψ⟩ ↦ by
      refine Prod.ext (by simp [modelColoring]) (Prod.ext (by simp [modelColoring]) ?_)
      refine Subtype.ext (funext fun u ↦ ?_)
      simp [modelColoring] }

omit [CommRing R] in
private theorem list_ofFn_diagram_eq_map {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4)
    (g : FourTermConfig.ModelDart n → Matrix (Fin N) (Fin N) R) :
    List.ofFn (fun i : Fin (2 * (n + 2)) ↦ g (cfg.dartEquiv idx i)) =
      (cfg.dartList idx).map g := by
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, cfg.length_dartList])
    fun j hj1 hj2 ↦ ?_
  simp only [List.length_ofFn] at hj1
  rw [List.getElem_ofFn, List.getElem_map, FourTermConfig.dartEquiv_apply]

private theorem ws_dartList_def {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    cfg.dartList idx =
      let segA : List (FourTermConfig.ModelDart n) :=
        (List.finRange cfg.a).map fun i ↦
          some (Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩)
      let segB : List (FourTermConfig.ModelDart n) :=
        (List.finRange cfg.b).map fun i ↦
          some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)
      let segC : List (FourTermConfig.ModelDart n) :=
        (List.finRange cfg.c).map fun i ↦
          some (Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩)
      let mid : List (FourTermConfig.ModelDart n) := match idx with
        | ⟨0, _⟩ => [none, some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2)]
        | ⟨1, _⟩ => [some (Sum.inl 1), none] ++ segB ++ [some (Sum.inl 2)]
        | ⟨2, _⟩ => [some (Sum.inl 1)] ++ segB ++ [none, some (Sum.inl 2)]
        | ⟨3, _⟩ => [some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2), none]
      [some (Sum.inl 0)] ++ segA ++ mid ++ segC :=
  rfl

private theorem soNTraceWeight_fourTerm_config {n : ℕ} (cfg : FourTermConfig n) :
    soNMatchingWeight N R (cfg.diagram 0) - soNMatchingWeight N R (cfg.diagram 1) +
      soNMatchingWeight N R (cfg.diagram 2) - soNMatchingWeight N R (cfg.diagram 3) = 0 := by
  classical
  -- Step 1: Reindex each term's colorings along `modelColoringEquiv` and bring `∑ β` innermost.
  let termFn (idx : Fin 4) (α β : SoPair N) (ψ : SoColoring N cfg.matching) : R :=
    Matrix.trace ((cfg.dartList idx).map fun d ↦
      (soBasisMat N R (modelColoring N cfg α β ψ d).fst
        (modelColoring N cfg α β ψ d).snd : Matrix (Fin N) (Fin N) R)).prod
  have hrew : ∀ idx : Fin 4, soNMatchingWeight N R (cfg.diagram idx) =
      ∑ ψ : SoColoring N cfg.matching, ∑ α : SoPair N, ∑ β : SoPair N, termFn idx α β ψ := by
    intro idx
    rw [soNMatchingWeight_def, ← Equiv.sum_comp (modelColoringEquiv N cfg idx).symm]
    have hswap : (∑ p : SoPair N × SoPair N × SoColoring N cfg.matching,
        Matrix.trace (List.ofFn fun i : Fin (2 * (n + 2)) ↦
          (soBasisMat N R (((modelColoringEquiv N cfg idx).symm p).1 i).fst
            (((modelColoringEquiv N cfg idx).symm p).1 i).snd : Matrix (Fin N) (Fin N) R)).prod) =
        ∑ p : SoPair N × SoPair N × SoColoring N cfg.matching, termFn idx p.1 p.2.1 p.2.2 := by
      refine Finset.sum_congr rfl fun ⟨α, β, ψ⟩ _ ↦ ?_
      let g : FourTermConfig.ModelDart n → Matrix (Fin N) (Fin N) R := fun d ↦
        (soBasisMat N R (modelColoring N cfg α β ψ d).fst
          (modelColoring N cfg α β ψ d).snd : Matrix (Fin N) (Fin N) R)
      have hfn : (fun i : Fin (2 * (n + 2)) ↦
            (soBasisMat N R (((modelColoringEquiv N cfg idx).symm (α, β, ψ)).1 i).fst
              (((modelColoringEquiv N cfg idx).symm (α, β, ψ)).1 i).snd :
                Matrix (Fin N) (Fin N) R)) =
          fun i : Fin (2 * (n + 2)) ↦ g (cfg.dartEquiv idx i) := rfl
      rw [hfn, list_ofFn_diagram_eq_map N R cfg idx g]
    rw [hswap, Fintype.sum_prod_type]
    dsimp only
    simp_rw [Fintype.sum_prod_type]
    have hcomm1 : (∑ α : SoPair N, ∑ β : SoPair N, ∑ ψ : SoColoring N cfg.matching,
          termFn idx α β ψ) =
        ∑ α : SoPair N, ∑ ψ : SoColoring N cfg.matching, ∑ β : SoPair N, termFn idx α β ψ :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm1, Finset.sum_comm]
  rw [hrew 0, hrew 1, hrew 2, hrew 3]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  -- Step 2: Fix `(ψ, α)` and split `cfg.dartList idx` into arc products independent of `β`.
  refine Finset.sum_eq_zero fun ψ _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
  let segA : List (FourTermConfig.ModelDart n) :=
    (List.finRange cfg.a).map fun i ↦ some (Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩)
  let segB : List (FourTermConfig.ModelDart n) :=
    (List.finRange cfg.b).map fun i ↦ some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)
  let segC : List (FourTermConfig.ModelDart n) :=
    (List.finRange cfg.c).map fun i ↦
      some (Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩)
  let matOf (d : FourTermConfig.ModelDart n) (β : SoPair N) : Matrix (Fin N) (Fin N) R :=
    (soBasisMat N R (modelColoring N cfg α β ψ d).fst
      (modelColoring N cfg α β ψ d).snd : Matrix (Fin N) (Fin N) R)
  let A : Matrix (Fin N) (Fin N) R := (segA.map fun d ↦ matOf d α).prod
  let B : Matrix (Fin N) (Fin N) R := (segB.map fun d ↦ matOf d α).prod
  let C : Matrix (Fin N) (Fin N) R := (segC.map fun d ↦ matOf d α).prod
  have hsegA : ∀ β : SoPair N, (segA.map fun d ↦ matOf d β) =
      segA.map fun d ↦ matOf d α := fun β ↦ List.map_congr_left fun d hd ↦ by
    simp only [segA, List.mem_map, List.mem_finRange, true_and] at hd
    obtain ⟨i, rfl⟩ := hd; rfl
  have hsegB : ∀ β : SoPair N, (segB.map fun d ↦ matOf d β) =
      segB.map fun d ↦ matOf d α := fun β ↦ List.map_congr_left fun d hd ↦ by
    simp only [segB, List.mem_map, List.mem_finRange, true_and] at hd
    obtain ⟨i, rfl⟩ := hd; rfl
  have hsegC : ∀ β : SoPair N, (segC.map fun d ↦ matOf d β) =
      segC.map fun d ↦ matOf d α := fun β ↦ List.map_congr_left fun d hd ↦ by
    simp only [segC, List.mem_map, List.mem_finRange, true_and] at hd
    obtain ⟨i, rfl⟩ := hd; rfl
  let X := soBasisMat N R α.fst α.snd
  have hterm_eq (idx : Fin 4) (mid : List (FourTermConfig.ModelDart n))
      (hmid : cfg.dartList idx = [some (Sum.inl 0)] ++ segA ++ mid ++ segC) (β : SoPair N) :
      termFn idx α β ψ =
        Matrix.trace ((X : Matrix (Fin N) (Fin N) R) * A * (mid.map (fun d ↦ matOf d β)).prod *
          C) := by
    dsimp only [termFn, A, C, X]
    rw [hmid]
    change Matrix.trace (([some (Sum.inl 0)] ++ segA ++ mid ++ segC).map (fun d ↦
      matOf d β)).prod = _
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, hsegA β, hsegC β, Matrix.mul_assoc]
    rfl
  -- Step 3: Evaluate the four middle products and vanish via `casimir_fourTerm_matrix`.
  have h0 : ∀ β : SoPair N, termFn 0 α β ψ =
      Matrix.trace ((X : Matrix (Fin N) (Fin N) R) * A * (X : Matrix (Fin N) (Fin N) R) *
        (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * B *
        (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * C) := fun β ↦ by
    rw [hterm_eq 0 ([none, some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2)])
      (ws_dartList_def cfg 0) β]
    simp only [B, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, hsegB β, Matrix.mul_assoc]
    rfl
  have h1 : ∀ β : SoPair N, termFn 1 α β ψ =
      Matrix.trace ((X : Matrix (Fin N) (Fin N) R) * A *
        (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) *
        (X : Matrix (Fin N) (Fin N) R) * B *
        (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * C) := fun β ↦ by
    rw [hterm_eq 1 ([some (Sum.inl 1), none] ++ segB ++ [some (Sum.inl 2)])
      (ws_dartList_def cfg 1) β]
    simp only [B, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, hsegB β, Matrix.mul_assoc]
    rfl
  have h2 : ∀ β : SoPair N, termFn 2 α β ψ =
      Matrix.trace ((X : Matrix (Fin N) (Fin N) R) * A *
        (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * B *
        (X : Matrix (Fin N) (Fin N) R) *
        (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * C) := fun β ↦ by
    rw [hterm_eq 2 ([some (Sum.inl 1)] ++ segB ++ [none, some (Sum.inl 2)])
      (ws_dartList_def cfg 2) β]
    simp only [B, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, hsegB β, Matrix.mul_assoc]
    rfl
  have h3 : ∀ β : SoPair N, termFn 3 α β ψ =
      Matrix.trace ((X : Matrix (Fin N) (Fin N) R) * A *
        (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) * B *
        (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) *
        (X : Matrix (Fin N) (Fin N) R) * C) := fun β ↦ by
    rw [hterm_eq 3 ([some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2), none])
      (ws_dartList_def cfg 3) β]
    simp only [B, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, hsegB β, Matrix.mul_assoc]
    rfl
  simp only [h0, h1, h2, h3, ← Matrix.trace_sub, ← Matrix.trace_add, ← Matrix.trace_sum]
  rw [casimir_fourTerm_matrix (N := N) (R := R) X A B C, Matrix.trace_zero]

/-- The `so(N)` trace weight satisfies the four-term relation `(4T)` at every degree `k`. -/
theorem soNTraceWeight_satisfiesFourTerm (k : ℕ) :
    SatisfiesFourTerm (soNTraceWeight N R k) := by
  rintro c₁ c₂ c₃ c₄ ⟨n, hk, cfg, rfl, rfl, rfl, rfl⟩
  subst hk
  simp only [FourTermConfig.chordDiagram_def, soNTraceWeight_mk]
  exact soNTraceWeight_fourTerm_config N R cfg

/-- The `so(N)` trace weight system of order `k` over `R`, bundled as a
`Combinatorics.WeightSystem k R`. -/
def soNWeightSystem (k : ℕ) : WeightSystem k R :=
  ⟨soNTraceWeight N R k, soNTraceWeight_satisfiesFourTerm N R k⟩

/-- Unapplied defining equation for `soNWeightSystem`. -/
theorem soNWeightSystem_def (k : ℕ) :
    soNWeightSystem N R k = ⟨soNTraceWeight N R k, soNTraceWeight_satisfiesFourTerm N R k⟩ :=
  (rfl)

/-- Evaluation of `soNWeightSystem N R k` on a chord diagram `c`. -/
@[simp]
theorem soNWeightSystem_apply (k : ℕ) (c : ChordDiagram k) :
    (soNWeightSystem N R k).1 c = soNTraceWeight N R k c := by
  rw [soNWeightSystem]

end FourTermInvariance

/-! ### 4. Low-Degree Closed-Form Evaluations and Separation Witnesses -/

section LowDegreeEvaluations

variable (N : ℕ) (R : Type*) [CommRing R]

private def singleChordColoringEquiv :
    SoColoring N (k := 1) singleChordMatching ≃ SoPair N where
  toFun χ := χ.1 0
  invFun α := ⟨fun _ ↦ α, fun _ ↦ rfl⟩
  left_inv χ := Subtype.ext <| funext fun i ↦ by
    rcases i with ⟨i, hi⟩
    rcases i with _ | _ | i
    · rfl
    · have h := χ.2 0
      have h01 : singleChordMatching.val 0 = 1 := by simp [singleChordMatching_val]
      rw [h01] at h
      exact show χ.1 0 = χ.1 ⟨1, hi⟩ from h.symm
    · omega
  right_inv _ := rfl

private def nonIntersectingColoringEquiv :
    SoColoring N (k := 2) nonIntersectingTwoMatching ≃ SoPair N × SoPair N where
  toFun χ := (χ.1 0, χ.1 2)
  invFun p :=
    ⟨fun i ↦ match i.1 with | 0 => p.1 | 1 => p.1 | 2 => p.2 | _ => p.2, fun i ↦ by
      have h0 : nonIntersectingTwoMatching.val 0 = 1 := by
        simp only [nonIntersectingTwoMatching_val]; decide
      have h1 : nonIntersectingTwoMatching.val 1 = 0 := by
        simp only [nonIntersectingTwoMatching_val]; decide
      have h2 : nonIntersectingTwoMatching.val 2 = 3 := by
        simp only [nonIntersectingTwoMatching_val]; decide
      have h3 : nonIntersectingTwoMatching.val 3 = 2 := by
        simp only [nonIntersectingTwoMatching_val]; decide
      rcases i with ⟨i, hi⟩
      rcases i with _ | _ | _ | _ | i
      · exact show _ = p.1 by rw [show (⟨0, hi⟩ : Fin 4) = 0 from rfl, h0]; rfl
      · exact show _ = p.1 by rw [show (⟨1, hi⟩ : Fin 4) = 1 from rfl, h1]; rfl
      · exact show _ = p.2 by rw [show (⟨2, hi⟩ : Fin 4) = 2 from rfl, h2]; rfl
      · exact show _ = p.2 by rw [show (⟨3, hi⟩ : Fin 4) = 3 from rfl, h3]; rfl
      · omega⟩
  left_inv χ := Subtype.ext <| funext fun i ↦ by
    have h01 : nonIntersectingTwoMatching.val 0 = 1 := by
      simp only [nonIntersectingTwoMatching_val]; decide
    have h23 : nonIntersectingTwoMatching.val 2 = 3 := by
      simp only [nonIntersectingTwoMatching_val]; decide
    rcases i with ⟨i, hi⟩
    rcases i with _ | _ | _ | _ | i
    · rfl
    · have h := χ.2 0; rw [h01] at h; exact show χ.1 0 = χ.1 ⟨1, hi⟩ from h.symm
    · rfl
    · have h := χ.2 2; rw [h23] at h; exact show χ.1 2 = χ.1 ⟨3, hi⟩ from h.symm
    · omega
  right_inv _ := rfl

private def intersectingColoringEquiv :
    SoColoring N (k := 2) intersectingTwoMatching ≃ SoPair N × SoPair N where
  toFun χ := (χ.1 0, χ.1 1)
  invFun p :=
    ⟨fun i ↦ match i.1 with | 0 => p.1 | 1 => p.2 | 2 => p.1 | _ => p.2, fun i ↦ by
      have h0 : intersectingTwoMatching.val 0 = 2 := by
        simp only [intersectingTwoMatching_val]; decide
      have h1 : intersectingTwoMatching.val 1 = 3 := by
        simp only [intersectingTwoMatching_val]; decide
      have h2 : intersectingTwoMatching.val 2 = 0 := by
        simp only [intersectingTwoMatching_val]; decide
      have h3 : intersectingTwoMatching.val 3 = 1 := by
        simp only [intersectingTwoMatching_val]; decide
      rcases i with ⟨i, hi⟩
      rcases i with _ | _ | _ | _ | i
      · exact show _ = p.1 by rw [show (⟨0, hi⟩ : Fin 4) = 0 from rfl, h0]; rfl
      · exact show _ = p.2 by rw [show (⟨1, hi⟩ : Fin 4) = 1 from rfl, h1]; rfl
      · exact show _ = p.1 by rw [show (⟨2, hi⟩ : Fin 4) = 2 from rfl, h2]; rfl
      · exact show _ = p.2 by rw [show (⟨3, hi⟩ : Fin 4) = 3 from rfl, h3]; rfl
      · omega⟩
  left_inv χ := Subtype.ext <| funext fun i ↦ by
    have h02 : intersectingTwoMatching.val 0 = 2 := by
      simp only [intersectingTwoMatching_val]; decide
    have h13 : intersectingTwoMatching.val 1 = 3 := by
      simp only [intersectingTwoMatching_val]; decide
    rcases i with ⟨i, hi⟩
    rcases i with _ | _ | _ | _ | i
    · rfl
    · rfl
    · have h := χ.2 0; rw [h02] at h; exact show χ.1 0 = χ.1 ⟨2, hi⟩ from h.symm
    · have h := χ.2 1; rw [h13] at h; exact show χ.1 1 = χ.1 ⟨3, hi⟩ from h.symm
    · omega
  right_inv _ := rfl

/-- Evaluation on `emptyChord`: `W_{so_N}(emptyChord) = N`. -/
@[simp]
theorem soNTraceWeight_emptyChord : soNTraceWeight N R 0 emptyChord = (N : R) := by
  rw [emptyChord_def, soNTraceWeight_mk, soNMatchingWeight_def N R (k := 0)]
  let instUnique : Unique (SoColoring N (k := 0) emptyChordMatching) :=
    { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
      uniq := fun χ ↦ Subtype.ext <| funext fun i ↦ Fin.elim0 i }
  rw [Fintype.sum_unique]
  change Matrix.trace (List.ofFn fun i : Fin 0 ↦ _).prod = (N : R)
  rw [List.ofFn_zero, List.prod_nil, Matrix.trace_one, Fintype.card_fin]

/-- Evaluation on `singleChord`: `W_{so_N}(singleChord) = -(N * (N - 1))`. -/
@[simp]
theorem soNTraceWeight_singleChord :
    soNTraceWeight N R 1 singleChord = -((N * (N - 1) : ℕ) : R) := by
  rw [singleChord_def, soNTraceWeight_mk, soNMatchingWeight_def N R (k := 1)]
  rw [← Equiv.sum_comp (singleChordColoringEquiv N).symm]
  have hprod : ∀ α : SoPair N,
      (List.ofFn fun i : Fin (2 * 1) ↦
        (soBasisMat N R (((singleChordColoringEquiv N).symm α).1 i).fst
          (((singleChordColoringEquiv N).symm α).1 i).snd :
          Matrix (Fin N) (Fin N) R)).prod =
        (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) := by
    intro α
    have hfun : (fun i : Fin 2 ↦
        (soBasisMat N R (((singleChordColoringEquiv N).symm α).1 i).fst
          (((singleChordColoringEquiv N).symm α).1 i).snd :
          Matrix (Fin N) (Fin N) R)) =
        fun _ : Fin 2 ↦ (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) := rfl
    change (List.ofFn fun i : Fin 2 ↦ _).prod = _
    rw [hfun, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]
  simp_rw [hprod, ← Matrix.trace_sum, sum_soBasisMat_sq, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
  ring

/-- Evaluation on `nonIntersectingTwo`: `W_{so_N}(nonIntersectingTwo) = N * (N - 1)^2`. -/
@[simp]
theorem soNTraceWeight_nonIntersectingTwo :
    soNTraceWeight N R 2 nonIntersectingTwo = ((N * (N - 1) ^ 2 : ℕ) : R) := by
  rw [nonIntersectingTwo_def, soNTraceWeight_mk, soNMatchingWeight_def N R (k := 2)]
  rw [← Equiv.sum_comp (nonIntersectingColoringEquiv N).symm]
  have hprod : ∀ p : SoPair N × SoPair N,
      (List.ofFn fun i : Fin (2 * 2) ↦
        (soBasisMat N R (((nonIntersectingColoringEquiv N).symm p).1 i).fst
          (((nonIntersectingColoringEquiv N).symm p).1 i).snd :
          Matrix (Fin N) (Fin N) R)).prod =
        ((soBasisMat N R p.1.fst p.1.snd : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R p.1.fst p.1.snd : Matrix (Fin N) (Fin N) R)) *
        ((soBasisMat N R p.2.fst p.2.snd : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R p.2.fst p.2.snd : Matrix (Fin N) (Fin N) R)) := by
    intro ⟨α, β⟩
    change (List.ofFn fun i : Fin 4 ↦
      (soBasisMat N R (((nonIntersectingColoringEquiv N).symm (α, β)).1 i).fst
        (((nonIntersectingColoringEquiv N).symm (α, β)).1 i).snd :
          Matrix (Fin N) (Fin N) R)).prod = _
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]
    rfl
  simp only [hprod, Fintype.sum_prod_type, ← Matrix.trace_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_soBasisMat_sq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

/-- Evaluation on `intersectingTwo`: `W_{so_N}(intersectingTwo) = N * (N - 1)`. -/
@[simp]
theorem soNTraceWeight_intersectingTwo :
    soNTraceWeight N R 2 intersectingTwo = ((N * (N - 1) : ℕ) : R) := by
  rw [intersectingTwo_def, soNTraceWeight_mk, soNMatchingWeight_def N R (k := 2)]
  rw [← Equiv.sum_comp (intersectingColoringEquiv N).symm]
  have hprod : ∀ p : SoPair N × SoPair N,
      (List.ofFn fun i : Fin (2 * 2) ↦
        (soBasisMat N R (((intersectingColoringEquiv N).symm p).1 i).fst
          (((intersectingColoringEquiv N).symm p).1 i).snd :
          Matrix (Fin N) (Fin N) R)).prod =
        ((soBasisMat N R p.1.fst p.1.snd : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R p.2.fst p.2.snd : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R p.1.fst p.1.snd : Matrix (Fin N) (Fin N) R)) *
          (soBasisMat N R p.2.fst p.2.snd : Matrix (Fin N) (Fin N) R) := by
    intro ⟨α, β⟩
    change (List.ofFn fun i : Fin 4 ↦
      (soBasisMat N R (((intersectingColoringEquiv N).symm (α, β)).1 i).fst
        (((intersectingColoringEquiv N).symm (α, β)).1 i).snd :
          Matrix (Fin N) (Fin N) R)).prod = _
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]
    rfl
  simp_rw [hprod, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hinner : ∀ β : SoPair N,
      (∑ α : SoPair N,
        ((soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R α.fst α.snd : Matrix (Fin N) (Fin N) R)) *
          (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R)) =
      -((soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R) *
          (soBasisMat N R β.fst β.snd : Matrix (Fin N) (Fin N) R)) := by
    intro β
    rw [← Finset.sum_mul, sum_soBasisMat_sandwich _
      ((LieAlgebra.Orthogonal.mem_so (Fin N) R _).mp (soBasisMat N R β.fst β.snd).2)
      (soBasisMat_trace _ _), Matrix.neg_mul]
  simp only [← Matrix.trace_sum, hinner, Finset.sum_neg_distrib, sum_soBasisMat_sq, neg_smul,
    neg_neg, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
  ring

end LowDegreeEvaluations

section SeparationWitnesses

/-- For `N ≥ 2` and a characteristic-zero ring `R`, `soNTraceWeight N R 1 singleChord ≠ 0`. -/
theorem soNTraceWeight_singleChord_ne_zero {N : ℕ} (hN : 2 ≤ N)
    (R : Type*) [CommRing R] [CharZero R] :
    soNTraceWeight N R 1 singleChord ≠ 0 := by
  rw [soNTraceWeight_singleChord, neg_ne_zero, Nat.cast_ne_zero]
  have hpos : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- For `N = 2` (`so(2)` is abelian), `nonIntersectingTwo` and `intersectingTwo` have the same
`so(2)` trace weight `2`. -/
theorem soNTraceWeight_two_eq (R : Type*) [CommRing R] :
    soNTraceWeight 2 R 2 nonIntersectingTwo = soNTraceWeight 2 R 2 intersectingTwo := by
  simp

/-- Separation witness at `N ≥ 3` (hence `N ≥ 2`) over any characteristic-zero commutative ring:
`soNTraceWeight N R 2` separates `nonIntersectingTwo` and `intersectingTwo`. -/
theorem soNTraceWeight_nonIntersectingTwo_ne_intersectingTwo {N : ℕ} (hN : 3 ≤ N)
    (R : Type*) [CommRing R] [CharZero R] :
    soNTraceWeight N R 2 nonIntersectingTwo ≠ soNTraceWeight N R 2 intersectingTwo := by
  rw [soNTraceWeight_nonIntersectingTwo, soNTraceWeight_intersectingTwo, ne_eq, Nat.cast_inj]
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega]
  intro h
  have hlt : (m + 3) * (m + 2) < (m + 3) * (m + 2) ^ 2 := by nlinarith
  omega

/-- Concrete `N = 3` (`N ≥ 2`) integer separation witness for `soNWeightSystem`. -/
theorem soThreeWeightSystem_separates_two :
    (soNWeightSystem 3 ℤ 2).1 nonIntersectingTwo ≠ (soNWeightSystem 3 ℤ 2).1 intersectingTwo := by
  simp

end SeparationWitnesses

end PaperLib.KnotTheory.Vassiliev
