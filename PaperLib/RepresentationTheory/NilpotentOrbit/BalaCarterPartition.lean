/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import PaperLib.RepresentationTheory.NilpotentOrbit.BalaCarter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.RepresentationTheory.NilpotentOrbit.Partition
import TauCeti.Algebra.Lie.GeneralLinear.Finrank

/-!
# Partition-Indexed `sl₂`-Triples in Special Linear Lie Algebras

This module constructs the canonical Jacobson--Morozov `sl₂`-triple `(H_μ, E_μ, F_μ)` in
`𝔰𝔩_n(R)` associated to a partition `μ` of `n` from single Jordan-block `sl₂`-representations, and
evaluates the Bala--Carter invariants (Dynkin grading dimensions, evenness, triple centralizer,
and orbit dimension) explicitly on the regular partition `[3]` and subregular partition `[2, 1]`
in `𝔰𝔩₃(ℚ)`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.RepresentationTheory.NilpotentOrbit.slBlockH`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.slBlockE`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.slBlockF`:
  the `p × p` irreducible `sl₂`-representation matrices `(H_p, E_p, F_p)`.
- `PaperLib.RepresentationTheory.NilpotentOrbit.blockEquiv`:
  the canonical equivalence reindexing `Fin n` by the sorted Jordan blocks of a partition `μ`.
- `PaperLib.RepresentationTheory.NilpotentOrbit.slTripleH`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.slTripleE`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.slTripleF`:
  the block-diagonal elements `(H_μ, E_μ, F_μ)` in `𝔰𝔩_n(R)` associated to a partition `μ`.
- `PaperLib.RepresentationTheory.NilpotentOrbit.regularThree`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.subregularThree`:
  the regular partition `[3]` and subregular partition `[2, 1]` of `3`.

## Main results

- `PaperLib.RepresentationTheory.NilpotentOrbit.trace_slBlockH`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.trace_slBlockE`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.trace_slBlockF`:
  trace-zero identities for the single-block `sl₂` matrices.
- `PaperLib.RepresentationTheory.NilpotentOrbit.slBlockH_mul_slBlockE_sub`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.slBlockH_mul_slBlockF_sub`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.slBlockE_mul_slBlockF_sub`:
  the `sl₂` commutation relations for a single Jordan block.
- `PaperLib.RepresentationTheory.NilpotentOrbit.slTriple`:
  every partition `μ` of `n` having a part `p ≥ 2` yields an `sl₂`-triple `(H_μ, E_μ, F_μ)` in
  `𝔰𝔩_n(R)` over any characteristic-zero commutative ring `R`.
- `PaperLib.RepresentationTheory.NilpotentOrbit.isEven_regularThree`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.tripleCentralizer_regularThree`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.finrank_range_ad_regularThree`:
  the regular `[3]` orbit in `𝔰𝔩₃(ℚ)` is even and distinguished with orbit dimension `6`.
- `PaperLib.RepresentationTheory.NilpotentOrbit.not_isEven_subregularThree`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.tripleCentralizer_ne_bot_subregularThree`,
  `PaperLib.RepresentationTheory.NilpotentOrbit.finrank_range_ad_subregularThree`:
  the subregular `[2, 1]` orbit in `𝔰𝔩₃(ℚ)` is non-even and non-distinguished with orbit
  dimension `4`.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*,
  CRC Press (2017), doi:10.1201/9780203745809.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*,
  Graduate Texts in Mathematics 9, Springer-Verlag (1972), doi:10.1007/978-1-4612-6398-2.
* W. Fulton and J. Harris, *Representation Theory: A First Course*,
  Graduate Texts in Mathematics 129, Springer (2004), doi:10.1007/978-1-4612-0979-9,
  ISBN 0-387-97495-4.

## Tags

nilpotent orbit, Bala--Carter theory, Jacobson--Morozov theorem, sl2-triple, partition,
special linear Lie algebra
-/

public section

namespace PaperLib.RepresentationTheory.NilpotentOrbit

open LieAlgebra Module Matrix

/-! ### 1. Single-Block `sl₂` Matrices -/

section SlBlocks

/-- Diagonal Cartan element `diag(p - 1, p - 3, ..., -(p - 1))` of a `p × p` `sl₂`-block. -/
def slBlockH (p : ℕ) (R : Type*) [CommRing R] : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j ↦ if i = j then (((p : ℤ) - 1 - 2 * (i : ℤ)) : R) else 0

/-- Raising nilpotent Jordan block with `1`s on the superdiagonal `(i, i + 1)`. -/
def slBlockE (p : ℕ) (R : Type*) [CommRing R] : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- Lowering nilpotent block with `i(p - i)` on the subdiagonal `(j + 1, j)`. -/
def slBlockF (p : ℕ) (R : Type*) [CommRing R] : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j ↦
    if (j : ℕ) + 1 = (i : ℕ) then (((i : ℕ) * (p - (i : ℕ)) : ℕ) : R) else 0

/-- Entry formula for the single-block Cartan matrix `slBlockH p R`. -/
@[simp, grind =] theorem slBlockH_apply (p : ℕ) (R : Type*) [CommRing R] (i j : Fin p) :
    slBlockH p R i j = if i = j then (((p : ℤ) - 1 - 2 * (i : ℤ)) : R) else 0 := by
  rw [slBlockH]; rfl

/-- Entry formula for the single-block raising matrix `slBlockE p R`. -/
@[simp, grind =] theorem slBlockE_apply (p : ℕ) (R : Type*) [CommRing R] (i j : Fin p) :
    slBlockE p R i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by
  rw [slBlockE]; rfl

/-- Entry formula for the single-block lowering matrix `slBlockF p R`. -/
@[simp, grind =] theorem slBlockF_apply (p : ℕ) (R : Type*) [CommRing R] (i j : Fin p) :
    slBlockF p R i j =
      if (j : ℕ) + 1 = (i : ℕ) then (((i : ℕ) * (p - (i : ℕ)) : ℕ) : R) else 0 := by
  rw [slBlockF]; rfl

private lemma sum_slBlockH_diag_int (p : ℕ) :
    (∑ i : Fin p, ((p : ℤ) - 1 - 2 * (i : ℤ))) = 0 := by
  have hrev :
      (∑ i : Fin p, ((p : ℤ) - 1 - 2 * (i : ℤ))) =
        ∑ i : Fin p, ((p : ℤ) - 1 - 2 * ((Fin.rev i : Fin p) : ℤ)) :=
    (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin p))
      (fun i : Fin p ↦ (p : ℤ) - 1 - 2 * (i : ℤ))).symm
  have h2 :
      2 * (∑ i : Fin p, ((p : ℤ) - 1 - 2 * (i : ℤ))) =
        ∑ i : Fin p,
          (((p : ℤ) - 1 - 2 * (i : ℤ)) + ((p : ℤ) - 1 - 2 * ((Fin.rev i : Fin p) : ℤ))) := by
    rw [Finset.sum_add_distrib, ← hrev, two_mul]
  have hzero :
      (∑ i : Fin p,
        (((p : ℤ) - 1 - 2 * (i : ℤ)) + ((p : ℤ) - 1 - 2 * ((Fin.rev i : Fin p) : ℤ)))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : ((Fin.rev i : Fin p) : ℤ) = (p : ℤ) - 1 - (i : ℤ) := by
        rw [Fin.val_rev]; have := i.isLt; omega
      rw [hi]; ring
  rw [hzero] at h2; omega

/-- The single-block Cartan matrix `slBlockH p R` has trace zero. -/
theorem trace_slBlockH (p : ℕ) (R : Type*) [CommRing R] : (slBlockH p R).trace = 0 := by
  rw [Matrix.trace]
  have h : (∑ i : Fin p, (slBlockH p R).diag i) =
      ∑ i : Fin p, Int.cast (R := R) ((p : ℤ) - 1 - 2 * (i : ℤ)) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag_apply]
  rw [h, ← Int.cast_sum, sum_slBlockH_diag_int, Int.cast_zero]

/-- The single-block raising matrix `slBlockE p R` has trace zero. -/
theorem trace_slBlockE (p : ℕ) (R : Type*) [CommRing R] : (slBlockE p R).trace = 0 := by
  rw [Matrix.trace]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

/-- The single-block lowering matrix `slBlockF p R` has trace zero. -/
theorem trace_slBlockF (p : ℕ) (R : Type*) [CommRing R] : (slBlockF p R).trace = 0 := by
  rw [Matrix.trace]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

private lemma diag_commutator_apply {n : ℕ} {R : Type*} [CommRing R]
    {H : Matrix (Fin n) (Fin n) R} {d : Fin n → R}
    (hH : ∀ i j, H i j = if i = j then d i else 0)
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (H * X - X * H) i j = (d i - d j) * X i j := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hH, hki.symm]) (by simp)]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hH, hkj]) (by simp)]
  simp only [hH, ↓reduceIte]
  ring

/-- Commutation relation `[H_p, E_p] = 2 E_p` for a single `p × p` `sl₂`-block. -/
theorem slBlockH_mul_slBlockE_sub (p : ℕ) (R : Type*) [CommRing R] :
    slBlockH p R * slBlockE p R - slBlockE p R * slBlockH p R = (2 : R) • slBlockE p R := by
  ext i j
  rw [diag_commutator_apply (slBlockH_apply p R), Matrix.smul_apply, smul_eq_mul, slBlockE_apply]
  split_ifs with hij
  · rw [← hij]; push_cast; ring
  · simp

/-- Commutation relation `[H_p, F_p] = -2 F_p` for a single `p × p` `sl₂`-block. -/
theorem slBlockH_mul_slBlockF_sub (p : ℕ) (R : Type*) [CommRing R] :
    slBlockH p R * slBlockF p R - slBlockF p R * slBlockH p R = -((2 : R) • slBlockF p R) := by
  ext i j
  rw [diag_commutator_apply (slBlockH_apply p R), Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    slBlockF_apply]
  split_ifs with hij
  · rw [← hij]; push_cast; ring
  · simp

private lemma slBlockE_mul_slBlockF_apply (p : ℕ) (R : Type*) [CommRing R] (i j : Fin p) :
    (slBlockE p R * slBlockF p R) i j =
      if (i : ℕ) + 1 < p then
        if (i : ℕ) = (j : ℕ) then (((((i : ℕ) + 1) * (p - ((i : ℕ) + 1))) : ℕ) : R) else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hp : (i : ℕ) + 1 < p
  · simp only [hp, ↓reduceIte]
    let next : Fin p := ⟨(i : ℕ) + 1, hp⟩
    rw [Finset.sum_eq_single next
      (fun k _ hkn ↦ by
        have hne : (i : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ hkn (Fin.ext h.symm)
        simp [hne])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ next)))]
    simp only [slBlockE_apply, slBlockF_apply, next, ↓reduceIte, one_mul]
    split_ifs with h1 h2
    · rfl
    · exact False.elim (h2 (by omega))
    · exact False.elim (h1 (by omega))
    · rfl
  · simp only [hp, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hk : (k : ℕ) < p := k.isLt
      have hne : (i : ℕ) + 1 ≠ (k : ℕ) := by omega
      simp [hne]

private lemma slBlockF_mul_slBlockE_apply (p : ℕ) (R : Type*) [CommRing R] (i j : Fin p) :
    (slBlockF p R * slBlockE p R) i j =
      if 0 < (i : ℕ) then
        if (i : ℕ) = (j : ℕ) then ((((i : ℕ) * (p - (i : ℕ))) : ℕ) : R) else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases h0 : 0 < (i : ℕ)
  · simp only [h0, ↓reduceIte]
    let prev : Fin p := ⟨(i : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single prev
      (fun k _ hkp ↦ by
        have hne : (k : ℕ) + 1 ≠ (i : ℕ) := fun h ↦ hkp (Fin.ext (by dsimp [prev]; omega))
        simp [hne])
      (fun hmem ↦ False.elim (hmem (Finset.mem_univ prev)))]
    simp only [slBlockF_apply, slBlockE_apply, prev]
    have hp1 : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
    simp only [hp1, ↓reduceIte]
    split_ifs <;> simp
  · simp only [h0, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hne : (k : ℕ) + 1 ≠ (i : ℕ) := by omega
      simp [hne]

/-- Commutation relation `[E_p, F_p] = H_p` for a single `p × p` `sl₂`-block. -/
theorem slBlockE_mul_slBlockF_sub (p : ℕ) (R : Type*) [CommRing R] :
    slBlockE p R * slBlockF p R - slBlockF p R * slBlockE p R = slBlockH p R := by
  ext i j
  rw [Matrix.sub_apply, slBlockE_mul_slBlockF_apply, slBlockF_mul_slBlockE_apply, slBlockH_apply]
  by_cases hij : i = j
  · subst hij
    have hi_lt : (i : ℕ) < p := i.isLt
    by_cases hp : (i : ℕ) + 1 < p <;> by_cases h0 : 0 < (i : ℕ) <;>
      simp only [hp, h0, ↓reduceIte]
    · have heq :
          (((((i : ℕ) + 1) * (p - ((i : ℕ) + 1)) : ℕ) : ℤ)) -
            (((i : ℕ) * (p - (i : ℕ)) : ℕ) : ℤ) = (p : ℤ) - 1 - 2 * (i : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      simpa using congrArg (Int.cast (R := R)) heq
    · rw [sub_zero]
      have hi0 : (i : ℕ) = 0 := by omega
      have heq :
          (((((i : ℕ) + 1) * (p - ((i : ℕ) + 1)) : ℕ) : ℤ)) =
            (p : ℤ) - 1 - 2 * (i : ℤ) := by
        rw [hi0, zero_add, one_mul, Nat.cast_sub (by omega)]
        push_cast; ring
      simpa using congrArg (Int.cast (R := R)) heq
    · rw [zero_sub]
      have hip : p - (i : ℕ) = 1 := by omega
      have heq : -(((i : ℕ) * (p - (i : ℕ)) : ℕ) : ℤ) = (p : ℤ) - 1 - 2 * (i : ℤ) := by
        rw [hip, mul_one]; omega
      simpa using congrArg (Int.cast (R := R)) heq
    · have hi0 : (i : ℕ) = 0 := by omega
      have hp1 : p = 1 := by omega
      simp [hi0, hp1]
  · have hij' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp only [hij, ↓reduceIte, hij']
    split_ifs <;> simp

end SlBlocks

/-! ### 2. Partition-Indexed `sl₂`-Triples in `𝔰𝔩_n(R)` -/

section SlTriple

private lemma sum_getElem_sort_parts {n : ℕ} (μ : n.Partition) :
    ∑ k : Fin (μ.parts.sort (· ≥ ·)).length, (μ.parts.sort (· ≥ ·))[k] = n := by
  change (∑ k : Fin (μ.parts.sort (· ≥ ·)).length, (μ.parts.sort (· ≥ ·))[k.1]) = n
  rw [Fin.sum_univ_getElem (μ.parts.sort (· ≥ ·)), ← Multiset.sum_coe, Multiset.sort_eq,
    μ.parts_sum]

/-- Equivalence decomposing `Fin n` into the Jordan blocks indexed by sorted parts of `μ`. -/
def blockEquiv {n : ℕ} (μ : n.Partition) :
    (k : Fin (μ.parts.sort (· ≥ ·)).length) × Fin (μ.parts.sort (· ≥ ·))[k] ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr (sum_getElem_sort_parts μ))

private lemma trace_reindex_blockDiagonal' {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R]
    (B : ∀ p : ℕ, Matrix (Fin p) (Fin p) R) (hB : ∀ p, (B p).trace = 0) :
    (Matrix.reindex (blockEquiv μ) (blockEquiv μ)
      (Matrix.blockDiagonal' fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦
        B (μ.parts.sort (· ≥ ·))[k])).trace = 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [(blockEquiv μ).symm.sum_comp (fun x ↦
    Matrix.blockDiagonal' (fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦
      B (μ.parts.sort (· ≥ ·))[k]) x x)]
  change (Matrix.blockDiagonal' (fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦
    B (μ.parts.sort (· ≥ ·))[k])).trace = 0
  rw [Matrix.trace_blockDiagonal']
  exact Finset.sum_eq_zero fun k _ ↦ hB _

private def mkSlBlock {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R]
    (B : ∀ p : ℕ, Matrix (Fin p) (Fin p) R) (hB : ∀ p, (B p).trace = 0) :
    SpecialLinear.sl (Fin n) R :=
  ⟨Matrix.reindex (blockEquiv μ) (blockEquiv μ)
    (Matrix.blockDiagonal' fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦
      B (μ.parts.sort (· ≥ ·))[k]),
    SpecialLinear.mem_sl_iff.mpr (trace_reindex_blockDiagonal' μ R B hB)⟩

/-- Cartan element `H_μ ∈ 𝔰𝔩_n(R)` of the `sl₂`-triple attached to a partition `μ`. -/
def slTripleH {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R] :
    SpecialLinear.sl (Fin n) R :=
  mkSlBlock μ R (fun p ↦ slBlockH p R) (fun p ↦ trace_slBlockH p R)

/-- Nilpotent raising element `E_μ ∈ 𝔰𝔩_n(R)` of the `sl₂`-triple attached to `μ`. -/
def slTripleE {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R] :
    SpecialLinear.sl (Fin n) R :=
  mkSlBlock μ R (fun p ↦ slBlockE p R) (fun p ↦ trace_slBlockE p R)

/-- Nilpotent lowering element `F_μ ∈ 𝔰𝔩_n(R)` of the `sl₂`-triple attached to `μ`. -/
def slTripleF {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R] :
    SpecialLinear.sl (Fin n) R :=
  mkSlBlock μ R (fun p ↦ slBlockF p R) (fun p ↦ trace_slBlockF p R)

/-- Underlying matrix of `slTripleH μ R` as a reindexed block-diagonal matrix. -/
theorem slTripleH_val {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R] :
    (slTripleH μ R).val = Matrix.reindex (blockEquiv μ) (blockEquiv μ)
      (Matrix.blockDiagonal' fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦
        slBlockH (μ.parts.sort (· ≥ ·))[k] R) := by
  rw [slTripleH, mkSlBlock]

/-- Underlying matrix of `slTripleE μ R` as a reindexed block-diagonal matrix. -/
theorem slTripleE_val {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R] :
    (slTripleE μ R).val = Matrix.reindex (blockEquiv μ) (blockEquiv μ)
      (Matrix.blockDiagonal' fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦
        slBlockE (μ.parts.sort (· ≥ ·))[k] R) := by
  rw [slTripleE, mkSlBlock]

/-- Underlying matrix of `slTripleF μ R` as a reindexed block-diagonal matrix. -/
theorem slTripleF_val {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R] :
    (slTripleF μ R).val = Matrix.reindex (blockEquiv μ) (blockEquiv μ)
      (Matrix.blockDiagonal' fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦
        slBlockF (μ.parts.sort (· ≥ ·))[k] R) := by
  rw [slTripleF, mkSlBlock]

/-- Matrix-entry evaluation of `slTripleH μ R` via `blockEquiv μ`. -/
@[simp, grind =] theorem slTripleH_val_apply {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R]
    (i j : Fin n) :
    (slTripleH μ R).val i j = Matrix.blockDiagonal'
      (fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦ slBlockH (μ.parts.sort (· ≥ ·))[k] R)
      ((blockEquiv μ).symm i) ((blockEquiv μ).symm j) := by
  rw [slTripleH_val, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Matrix-entry evaluation of `slTripleE μ R` via `blockEquiv μ`. -/
@[simp, grind =] theorem slTripleE_val_apply {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R]
    (i j : Fin n) :
    (slTripleE μ R).val i j = Matrix.blockDiagonal'
      (fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦ slBlockE (μ.parts.sort (· ≥ ·))[k] R)
      ((blockEquiv μ).symm i) ((blockEquiv μ).symm j) := by
  rw [slTripleE_val, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Matrix-entry evaluation of `slTripleF μ R` via `blockEquiv μ`. -/
@[simp, grind =] theorem slTripleF_val_apply {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R]
    (i j : Fin n) :
    (slTripleF μ R).val i j = Matrix.blockDiagonal'
      (fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦ slBlockF (μ.parts.sort (· ≥ ·))[k] R)
      ((blockEquiv μ).symm i) ((blockEquiv μ).symm j) := by
  rw [slTripleF_val, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma bracket_mkSlBlock {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R]
    (A B : ∀ p : ℕ, Matrix (Fin p) (Fin p) R) (hA : ∀ p, (A p).trace = 0)
    (hB : ∀ p, (B p).trace = 0) :
    ⁅mkSlBlock μ R A hA, mkSlBlock μ R B hB⁆.val =
      Matrix.reindex (blockEquiv μ) (blockEquiv μ)
        (Matrix.blockDiagonal' fun k : Fin (μ.parts.sort (· ≥ ·)).length ↦
          A (μ.parts.sort (· ≥ ·))[k] * B (μ.parts.sort (· ≥ ·))[k] -
            B (μ.parts.sort (· ≥ ·))[k] * A (μ.parts.sort (· ≥ ·))[k]) := by
  rw [SpecialLinear.sl_bracket]
  change (Matrix.reindexAlgEquiv R R (blockEquiv μ)) _ *
      (Matrix.reindexAlgEquiv R R (blockEquiv μ)) _ -
      (Matrix.reindexAlgEquiv R R (blockEquiv μ)) _ *
      (Matrix.reindexAlgEquiv R R (blockEquiv μ)) _ = _
  rw [← map_mul, ← map_mul, ← map_sub]
  change Matrix.reindex (blockEquiv μ) (blockEquiv μ) _ = _
  congr 1
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub]
  rfl

/-- Every partition `μ` of `n` with a part `p ≥ 2` produces an `sl₂`-triple `(H_μ, E_μ, F_μ)`
in `𝔰𝔩_n(R)` over any characteristic-zero commutative ring `R`. -/
theorem slTriple {n : ℕ} (μ : n.Partition) (R : Type*) [CommRing R] [CharZero R]
    (hpart : ∃ p ∈ μ.parts, 2 ≤ p) :
    IsSl2Triple (slTripleH μ R) (slTripleE μ R) (slTripleF μ R) where
  h_ne_zero h0 := by
    obtain ⟨p, hp_mem, hp2⟩ := hpart
    have hp_sort : p ∈ μ.parts.sort (· ≥ ·) := (Multiset.mem_sort (· ≥ ·)).mpr hp_mem
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hp_sort
    have hpos : 0 < (μ.parts.sort (· ≥ ·))[k] := by omega
    let idx := blockEquiv μ ⟨⟨k, hk_lt⟩, ⟨0, hpos⟩⟩
    have hval := congrFun (congrFun (congrArg Subtype.val h0) idx) idx
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply, slTripleH_val_apply, idx,
      Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq, slBlockH_apply, ↓reduceIte] at hval
    have hval' : ((p : ℤ) - 1 : R) = 0 := by
      have hk' : (μ.parts.sort (· ≥ ·))[(⟨k, hk_lt⟩ : Fin _)] = p := hk_eq
      rw [hk'] at hval
      simpa using hval
    have hne : ((p : ℤ) - 1 : R) ≠ 0 := by
      have : (p : ℤ) - 1 ≠ 0 := by omega
      exact_mod_cast this
    exact hne hval'
  lie_e_f := by
    refine Subtype.ext ?_
    rw [slTripleE, slTripleF, bracket_mkSlBlock, slTripleH_val]
    congr 2; ext k i j
    rw [slBlockE_mul_slBlockF_sub]
  lie_h_e_nsmul := by
    refine Subtype.ext ?_
    conv_lhs => rw [slTripleH, slTripleE, bracket_mkSlBlock]
    rw [two_smul ℕ, AddMemClass.coe_add, slTripleE_val, ← two_smul R (Matrix.reindex _ _ _)]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      slBlockH_mul_slBlockE_sub, Matrix.blockDiagonal'_apply]
    split_ifs <;> simp
  lie_h_f_nsmul := by
    refine Subtype.ext ?_
    conv_lhs => rw [slTripleH, slTripleF, bracket_mkSlBlock]
    rw [NegMemClass.coe_neg, two_smul ℕ, AddMemClass.coe_add, slTripleF_val,
      ← two_smul R (Matrix.reindex _ _ _)]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, slBlockH_mul_slBlockF_sub, Matrix.blockDiagonal'_apply]
    split_ifs <;> simp

end SlTriple

/-! ### 3. Regular and Subregular Orbits in `𝔰𝔩₃(ℚ)` -/

section Sl3Examples

private lemma sl_bracket_diag_apply {n : ℕ} {R : Type*} [CommRing R]
    {H : SpecialLinear.sl (Fin n) R} {d : Fin n → R}
    (hH : ∀ i j, H.val i j = if i = j then d i else 0)
    (X : SpecialLinear.sl (Fin n) R) (i j : Fin n) :
    ⁅H, X⁆.val i j = (d i - d j) * X.val i j := by
  rw [SpecialLinear.sl_bracket]
  exact diag_commutator_apply hH X.val i j

private lemma finrank_dynkinPiece_zero_of_diag_injective
    {H E F : SpecialLinear.sl (Fin 3) ℚ} (t : IsSl2Triple H E F)
    {d : Fin 3 → ℚ} (hH : ∀ i j, H.val i j = if i = j then d i else 0)
    (hd : Function.Injective d) :
    finrank ℚ (t.dynkinPiece ℚ 0) = 2 := by
  let e₀ : (ℚ × ℚ) ≃ₗ[ℚ] t.dynkinPiece ℚ 0 :=
    { toFun := fun p ↦
        ⟨SpecialLinear.singleSubSingle 0 2 p.1 + SpecialLinear.singleSubSingle 1 2 p.2,
          t.mem_dynkinPiece_iff.mpr <| Subtype.ext <| Matrix.ext fun i j ↦ by
            rw [sl_bracket_diag_apply hH]
            simp only [AddMemClass.coe_add, SpecialLinear.val_singleSubSingle, Matrix.add_apply,
              Int.cast_zero, zero_smul, ZeroMemClass.coe_zero, Matrix.zero_apply]
            fin_cases i <;> fin_cases j <;> simp⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp; ring
      map_smul' := fun _ _ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp
      invFun := fun X ↦ (X.1.val 0 0, X.1.val 1 1)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
      right_inv := fun ⟨X, hX⟩ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
        have hmem := t.mem_dynkinPiece_iff.mp hX
        have htr := SpecialLinear.mem_sl_iff.mp X.2
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at htr
        have hoff (a b : Fin 3) (hab : a ≠ b) : X.val a b = 0 := by
          have h := congrFun (congrFun (congrArg Subtype.val hmem) a) b
          rw [sl_bracket_diag_apply hH] at h
          simp only [Int.cast_zero, zero_smul, ZeroMemClass.coe_zero, Matrix.zero_apply] at h
          have hne : d a - d b ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hab (hd heq))
          exact (mul_eq_zero.mp h).resolve_left hne
        fin_cases i <;> fin_cases j
        · simp
        · simp [hoff 0 1 (by decide)]
        · simp [hoff 0 2 (by decide)]
        · simp [hoff 1 0 (by decide)]
        · simp
        · simp [hoff 1 2 (by decide)]
        · simp [hoff 2 0 (by decide)]
        · simp [hoff 2 1 (by decide)]
        · simp; linarith }
  rw [← LinearEquiv.finrank_eq e₀, Module.finrank_prod, Module.finrank_self]

private lemma finrank_dynkinPiece_of_diag_two_roots
    {H E F : SpecialLinear.sl (Fin 3) ℚ} (t : IsSl2Triple H E F)
    {d : Fin 3 → ℚ} (hH : ∀ i j, H.val i j = if i = j then d i else 0)
    (k : ℤ) (a₁ b₁ a₂ b₂ : Fin 3) (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (hpair : (a₁, b₁) ≠ (a₂, b₂))
    (hroots : ∀ i j : Fin 3, d i - d j = (k : ℚ) ↔ (i = a₁ ∧ j = b₁) ∨ (i = a₂ ∧ j = b₂)) :
    finrank ℚ (t.dynkinPiece ℚ k) = 2 := by
  have hk₁ : d a₁ - d b₁ = (k : ℚ) := (hroots a₁ b₁).mpr (Or.inl ⟨rfl, rfl⟩)
  have hk₂ : d a₂ - d b₂ = (k : ℚ) := (hroots a₂ b₂).mpr (Or.inr ⟨rfl, rfl⟩)
  let e : (ℚ × ℚ) ≃ₗ[ℚ] t.dynkinPiece ℚ k :=
    { toFun := fun p ↦
        ⟨SpecialLinear.single a₁ b₁ hab₁ p.1 + SpecialLinear.single a₂ b₂ hab₂ p.2,
          t.mem_dynkinPiece_iff.mpr <| Subtype.ext <| Matrix.ext fun i j ↦ by
            rw [sl_bracket_diag_apply hH]
            simp only [AddMemClass.coe_add, SpecialLinear.val_single, Matrix.add_apply,
              Matrix.single_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
            by_cases h1 : a₁ = i ∧ b₁ = j
            · rcases h1 with ⟨rfl, rfl⟩
              have h2 : ¬ (a₂ = a₁ ∧ b₂ = b₁) := fun ⟨ha, hb⟩ ↦ hpair (by rw [ha, hb])
              simp [h2, hk₁]
            · by_cases h2 : a₂ = i ∧ b₂ = j
              · rcases h2 with ⟨rfl, rfl⟩
                simp [h1, hk₂]
              · simp [h1, h2]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
        simp [Matrix.single_apply]; ring
      map_smul' := fun _ _ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
        simp [Matrix.single_apply]
      invFun := fun X ↦ (X.1.val a₁ b₁, X.1.val a₂ b₂)
      left_inv := fun ⟨p, q⟩ ↦ by
        have h12 : ¬ (a₂ = a₁ ∧ b₂ = b₁) := fun ⟨ha, hb⟩ ↦ hpair (by rw [ha, hb])
        have h21 : ¬ (a₁ = a₂ ∧ b₁ = b₂) := fun ⟨ha, hb⟩ ↦ hpair (by rw [ha, hb])
        ext <;> simp [h12, h21]
      right_inv := fun ⟨X, hX⟩ ↦ Subtype.ext <| Subtype.ext <| Matrix.ext fun i j ↦ by
        have hmem := t.mem_dynkinPiece_iff.mp hX
        have h := congrFun (congrFun (congrArg Subtype.val hmem) i) j
        rw [sl_bracket_diag_apply hH] at h
        simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at h
        simp only [AddMemClass.coe_add, SpecialLinear.val_single, Matrix.add_apply,
          Matrix.single_apply]
        by_cases h1 : a₁ = i ∧ b₁ = j
        · rcases h1 with ⟨rfl, rfl⟩
          have h2 : ¬ (a₂ = a₁ ∧ b₂ = b₁) := fun ⟨ha, hb⟩ ↦ hpair (by rw [ha, hb])
          simp [h2]
        · by_cases h2 : a₂ = i ∧ b₂ = j
          · rcases h2 with ⟨rfl, rfl⟩
            simp [h1]
          · simp only [h1, h2, ↓reduceIte, add_zero]
            have hne : d i - d j ≠ (k : ℚ) := by
              intro heq
              rcases (hroots i j).mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h1 ⟨rfl, rfl⟩
              · exact h2 ⟨rfl, rfl⟩
            have hmul : (d i - d j - (k : ℚ)) * X.val i j = 0 := by linarith
            exact ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)).symm }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_prod, Module.finrank_self]

/-- The regular partition `[3]` of `3`. -/
def regularThree : Nat.Partition 3 := Nat.Partition.ofList [3] (by decide)

/-- The subregular partition `[2, 1]` of `3`. -/
def subregularThree : Nat.Partition 3 := Nat.Partition.ofList [2, 1] (by decide)

private lemma sort_regularThree : regularThree.parts.sort (· ≥ ·) = [3] :=
  Nat.Partition.sort_ofList_of_sortedGE_pos [3] (by simp) (by decide) (by simp)

private lemma sort_subregularThree : subregularThree.parts.sort (· ≥ ·) = [2, 1] :=
  Nat.Partition.sort_ofList_of_sortedGE_pos [2, 1] (by simp) (by decide) (by simp)

private lemma blockEquiv_symm_regularThree (i : Fin 3) :
    (blockEquiv regularThree).symm i =
      ⟨⟨0, by simp [sort_regularThree]⟩, ⟨i.1, by simp [sort_regularThree]⟩⟩ := by
  rw [Equiv.symm_apply_eq, Fin.ext_iff]
  simp [blockEquiv, sort_regularThree]

private lemma slTripleH_regularThree_val (i j : Fin 3) :
    (slTripleH regularThree ℚ).val i j =
      if i = j then (2 - 2 * (i : ℤ) : ℚ) else 0 := by
  rw [slTripleH_val_apply, blockEquiv_symm_regularThree, blockEquiv_symm_regularThree,
    Matrix.blockDiagonal'_apply_eq, slBlockH_apply]
  have hlen : (regularThree.parts.sort (· ≥ ·))[0]'(by simp [sort_regularThree]) = 3 := by
    simp [sort_regularThree]
  by_cases hij : i = j
  · subst hij; simp [hlen]; ring
  · have hne : (⟨(i : ℕ), by simp [sort_regularThree]⟩ :
        Fin ((regularThree.parts.sort (· ≥ ·))[0]'(by simp [sort_regularThree]))) ≠
        ⟨(j : ℕ), by simp [sort_regularThree]⟩ := fun h ↦ hij (Fin.ext (Fin.mk.inj h))
    simp only [hij, ↓reduceIte, hne]

private lemma blockEquiv_symm_subregularThree (i : Fin 3) :
    (blockEquiv subregularThree).symm i =
      if (i : ℕ) = 0 then
        ⟨⟨0, by simp [sort_subregularThree]⟩, ⟨0, by simp [sort_subregularThree]⟩⟩
      else if (i : ℕ) = 1 then
        ⟨⟨0, by simp [sort_subregularThree]⟩, ⟨1, by simp [sort_subregularThree]⟩⟩
      else
        ⟨⟨1, by simp [sort_subregularThree]⟩, ⟨0, by simp [sort_subregularThree]⟩⟩ := by
  fin_cases i <;>
    simp [Equiv.symm_apply_eq, Fin.ext_iff, blockEquiv, sort_subregularThree]

/-- The regular partition `[3]` yields an `sl₂`-triple in `𝔰𝔩₃(ℚ)`. -/
theorem isSl2Triple_regularThree :
    IsSl2Triple (slTripleH regularThree ℚ)
      (slTripleE regularThree ℚ) (slTripleF regularThree ℚ) :=
  slTriple regularThree ℚ ⟨3, by simp [regularThree, Nat.Partition.ofList_parts], by decide⟩

/-- The regular `sl₂`-triple in `𝔰𝔩₃(ℚ)` is even (has trivial `1`-eigenspace). -/
theorem isEven_regularThree : isSl2Triple_regularThree.IsEven := by
  rw [isSl2Triple_regularThree.isEven_iff]
  intro x hx
  refine Subtype.ext <| Matrix.ext fun i j ↦ ?_
  have hij := congrFun (congrFun (congrArg Subtype.val hx) i) j
  rw [sl_bracket_diag_apply slTripleH_regularThree_val] at hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- The `0`-eigenspace of `ad H_{[3]}` in `𝔰𝔩₃(ℚ)` has dimension `2`. -/
theorem finrank_dynkinPiece_zero_regularThree :
    finrank ℚ (isSl2Triple_regularThree.dynkinPiece ℚ 0) = 2 :=
  finrank_dynkinPiece_zero_of_diag_injective isSl2Triple_regularThree slTripleH_regularThree_val
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij

/-- The `2`-eigenspace of `ad H_{[3]}` in `𝔰𝔩₃(ℚ)` has dimension `2`. -/
theorem finrank_dynkinPiece_two_regularThree :
    finrank ℚ (isSl2Triple_regularThree.dynkinPiece ℚ 2) = 2 :=
  finrank_dynkinPiece_of_diag_two_roots isSl2Triple_regularThree slTripleH_regularThree_val
    2 0 1 1 2 (by decide) (by decide) (by decide) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num

/-- The regular `sl₂`-triple in `𝔰𝔩₃(ℚ)` has trivial centralizer (is distinguished). -/
theorem tripleCentralizer_regularThree :
    isSl2Triple_regularThree.tripleCentralizer ℚ = ⊥ :=
  (isSl2Triple_regularThree.finrank_dynkinPiece_zero_eq_two_iff ℚ).mp
    (finrank_dynkinPiece_zero_regularThree.trans finrank_dynkinPiece_two_regularThree.symm)

/-- The regular nilpotent orbit in `𝔰𝔩₃(ℚ)` has dimension `6`. -/
theorem finrank_range_ad_regularThree :
    finrank ℚ (LinearMap.range (ad ℚ (SpecialLinear.sl (Fin 3) ℚ)
      (slTripleE regularThree ℚ))) = 6 := by
  have h1 := isSl2Triple_regularThree.finrank_eq_finrank_dynkinPiece_zero_add_two_mul_nilradical ℚ
  have h2 := isSl2Triple_regularThree.finrank_range_ad_e_eq_two_mul_nilradical_of_isEven
    (K := ℚ) isEven_regularThree
  have hsl : finrank ℚ (SpecialLinear.sl (Fin 3) ℚ) = 8 := by simp [TauCeti.finrank_sl]
  rw [hsl, finrank_dynkinPiece_zero_regularThree] at h1
  rw [h2]; omega

/-- The subregular partition `[2, 1]` yields an `sl₂`-triple in `𝔰𝔩₃(ℚ)`. -/
theorem isSl2Triple_subregularThree :
    IsSl2Triple (slTripleH subregularThree ℚ) (slTripleE subregularThree ℚ)
      (slTripleF subregularThree ℚ) :=
  slTriple subregularThree ℚ ⟨2, by simp [subregularThree, Nat.Partition.ofList_parts], by decide⟩

private lemma slTripleH_subregularThree_diag (i j : Fin 3) :
    (slTripleH subregularThree ℚ).val i j =
      if i = j then (if i = 0 then (1 : ℚ) else if i = 1 then -1 else 0) else 0 := by
  have hs0 : (subregularThree.parts.sort (· ≥ ·))[0]'(by simp [sort_subregularThree]) = 2 := by
    simp [sort_subregularThree]
  have hs1 : (subregularThree.parts.sort (· ≥ ·))[1]'(by simp [sort_subregularThree]) = 1 := by
    simp [sort_subregularThree]
  rw [slTripleH_val_apply, blockEquiv_symm_subregularThree i, blockEquiv_symm_subregularThree j]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_ne, slBlockH_apply,
      hs0, hs1, Fin.ext_iff]; norm_num

/-- The `0`-eigenspace of `ad H_{[2, 1]}` in `𝔰𝔩₃(ℚ)` has dimension `2`. -/
theorem finrank_dynkinPiece_zero_subregularThree :
    finrank ℚ (isSl2Triple_subregularThree.dynkinPiece ℚ 0) = 2 :=
  finrank_dynkinPiece_zero_of_diag_injective isSl2Triple_subregularThree
    slTripleH_subregularThree_diag fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij

/-- The `1`-eigenspace of `ad H_{[2, 1]}` in `𝔰𝔩₃(ℚ)` has dimension `2`. -/
theorem finrank_dynkinPiece_one_subregularThree :
    finrank ℚ (isSl2Triple_subregularThree.dynkinPiece ℚ 1) = 2 :=
  finrank_dynkinPiece_of_diag_two_roots isSl2Triple_subregularThree slTripleH_subregularThree_diag
    1 0 2 2 1 (by decide) (by decide) (by decide) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num

/-- The subregular `sl₂`-triple in `𝔰𝔩₃(ℚ)` is not even. -/
theorem not_isEven_subregularThree : ¬ isSl2Triple_subregularThree.IsEven := by
  rw [isSl2Triple_subregularThree.isEven_iff_dynkinPiece_one_eq_bot ℚ]
  intro hbot
  have h := finrank_dynkinPiece_one_subregularThree
  rw [hbot, finrank_bot] at h
  omega

/-- The subregular `sl₂`-triple in `𝔰𝔩₃(ℚ)` has nontrivial centralizer (is not distinguished). -/
theorem tripleCentralizer_ne_bot_subregularThree :
    isSl2Triple_subregularThree.tripleCentralizer ℚ ≠ ⊥ := by
  let z : SpecialLinear.sl (Fin 3) ℚ :=
    SpecialLinear.singleSubSingle 0 2 1 + SpecialLinear.singleSubSingle 1 2 1
  have hz_mem : z ∈ isSl2Triple_subregularThree.tripleCentralizer ℚ := by
    rw [isSl2Triple_subregularThree.mem_tripleCentralizer_iff]
    have hs0 : (subregularThree.parts.sort (· ≥ ·))[0]'(by simp [sort_subregularThree]) = 2 := by
      simp [sort_subregularThree]
    have hE (i j : Fin 3) :
        (slTripleE subregularThree ℚ).val i j = if i = 0 ∧ j = 1 then 1 else 0 := by
      rw [slTripleE_val_apply, blockEquiv_symm_subregularThree i,
        blockEquiv_symm_subregularThree j]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_ne, slBlockE_apply,
          Fin.ext_iff]
    have hF (i j : Fin 3) :
        (slTripleF subregularThree ℚ).val i j = if i = 1 ∧ j = 0 then 1 else 0 := by
      rw [slTripleF_val_apply, blockEquiv_symm_subregularThree i,
        blockEquiv_symm_subregularThree j]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_ne, slBlockF_apply,
          hs0, Fin.ext_iff]
    refine ⟨Subtype.ext <| Matrix.ext fun i j ↦ ?_, Subtype.ext <| Matrix.ext fun i j ↦ ?_,
      Subtype.ext <| Matrix.ext fun i j ↦ ?_⟩ <;>
    · rw [SpecialLinear.sl_bracket]
      simp only [Matrix.sub_apply, Matrix.mul_apply, AddMemClass.coe_add,
        SpecialLinear.val_singleSubSingle, Matrix.add_apply, Matrix.single_apply,
        slTripleH_subregularThree_diag, hE, hF, Fin.sum_univ_three, ZeroMemClass.coe_zero,
        Matrix.zero_apply, z]
      fin_cases i <;> fin_cases j <;> simp
  intro hbot
  rw [hbot, LieSubalgebra.mem_bot] at hz_mem
  have h00 := congrFun (congrFun (congrArg Subtype.val hz_mem) 0) 0
  simp [z] at h00

/-- The subregular nilpotent orbit in `𝔰𝔩₃(ℚ)` has dimension `4`. -/
theorem finrank_range_ad_subregularThree :
    finrank ℚ (LinearMap.range (ad ℚ (SpecialLinear.sl (Fin 3) ℚ)
      (slTripleE subregularThree ℚ))) = 4 := by
  have h1 :=
    isSl2Triple_subregularThree.finrank_eq_finrank_dynkinPiece_zero_add_two_mul_nilradical ℚ
  have h2 := isSl2Triple_subregularThree.finrank_range_ad_e_eq ℚ
  have hsl : finrank ℚ (SpecialLinear.sl (Fin 3) ℚ) = 8 := by simp [TauCeti.finrank_sl]
  rw [hsl, finrank_dynkinPiece_zero_subregularThree] at h1
  rw [finrank_dynkinPiece_one_subregularThree] at h2
  omega

end Sl3Examples

end PaperLib.RepresentationTheory.NilpotentOrbit
