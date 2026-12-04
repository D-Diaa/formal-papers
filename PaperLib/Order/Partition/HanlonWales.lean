/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Partition.SingletonSplitting
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.Partitions

import PaperLib.Order.Partition.PairCosetFactorization
import PaperLib.RepresentationTheory.Symmetric.CentralIdempotent
import PaperLib.RepresentationTheory.Symmetric.UnitarySpecht
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Addable
import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
import TauCeti.RepresentationTheory.Symmetric.Specht.Module
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Hanlon–Wales Orthogonal Content Gram Determinant on Pair Partitions

This module proves the Hanlon–Wales determinant formula for the join-Gram matrix on pair
partitions `Finpartition.pairingFinset (2 * l)` under standard Lean axioms, via the
hyperoctahedral Gelfand pair $(S_{2l}, B_l)$, the Zinn-Justin–Matsumoto Jucys–Murphy
factorization from `PaperLib.Order.Partition.PairCosetFactorization`, and the
Jucys–Murphy odd-to-even content shift on the Gelfand–Tsetlin eigenbasis of complex Specht modules.

## Main declarations

* `PaperLib.Finpartition.doubleRowPartition`: doubles every part of a partition `μ : l.Partition`
  to obtain a partition `2μ : (2 * l).Partition`.
* `PaperLib.Finpartition.cells_ofPartition_doubleRowPartition`: identifies the cells of
  `YoungDiagram.ofPartition (doubleRowPartition μ)` with the horizontal cell-doubling of
  `YoungDiagram.ofPartition μ`.
* `PaperLib.Finpartition.det_gramMatrixSubfamily_pairingFinset_even_int`: proves that
  `(gramMatrixSubfamily ℤ N (pairingFinset (2 * l))).det` equals
  `∏ μ : l.Partition, (∏ c ∈ (YoungDiagram.ofPartition μ).cells, (N + 2 * c.2 - c.1)) ^ f^{2μ}`.
-/

public section

open Finset Finpartition TauCeti
open scoped BigOperators InnerProductSpace Matrix MonoidAlgebra

namespace PaperLib.Finpartition

/-! ### 0. Row-doubled partitions -/

/-- Row-doubled partition `2μ : (2 * l).Partition` obtained by doubling every part of
`μ : l.Partition`. -/
def doubleRowPartition {l : ℕ} (μ : l.Partition) : (2 * l).Partition where
  parts := μ.parts.map (2 * ·)
  parts_pos := by
    intro p hp; rcases Multiset.mem_map.mp hp with ⟨q, hq, rfl⟩
    have := μ.parts_pos hq; omega
  parts_sum := by rw [Multiset.sum_map_mul_left, Multiset.map_id', μ.parts_sum]

/-- Definitional formula for `Finpartition.doubleRowPartition`. -/
theorem doubleRowPartition_def {l : ℕ} (μ : l.Partition) :
    (doubleRowPartition μ).parts = μ.parts.map (2 * ·) := by rfl

/-- Column lengths of `YoungDiagram.ofPartition (doubleRowPartition μ)` satisfy
`colLen j = colLen (j / 2)`. -/
theorem colLen_ofPartition_doubleRowPartition {l : ℕ} (μ : l.Partition) (j : ℕ) :
    (YoungDiagram.ofPartition (doubleRowPartition μ)).colLen j =
      (YoungDiagram.ofPartition μ).colLen (j / 2) := by
  rw [YoungDiagram.colLen_ofPartition, YoungDiagram.colLen_ofPartition, doubleRowPartition_def,
    Multiset.filter_map, Multiset.card_map]
  congr 1; refine Multiset.filter_congr fun p _ ↦ ?_; simp only [Function.comp_apply]; omega

/-- Cell membership in `YoungDiagram.ofPartition (doubleRowPartition μ)`. -/
@[simp]
theorem mem_ofPartition_doubleRowPartition_iff {l : ℕ} (μ : l.Partition) (x : ℕ × ℕ) :
    x ∈ YoungDiagram.ofPartition (doubleRowPartition μ) ↔
      (x.1, x.2 / 2) ∈ YoungDiagram.ofPartition μ := by
  rw [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen,
    colLen_ofPartition_doubleRowPartition]

/-- Row lengths of `YoungDiagram.ofPartition (doubleRowPartition μ)` are twice those of
`YoungDiagram.ofPartition μ`. -/
theorem rowLen_ofPartition_doubleRowPartition {l : ℕ} (μ : l.Partition) (i : ℕ) :
    (YoungDiagram.ofPartition (doubleRowPartition μ)).rowLen i =
      2 * (YoungDiagram.ofPartition μ).rowLen i := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hmem := (mem_ofPartition_doubleRowPartition_iff μ _).mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr hgt)
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem; dsimp only at hlt; omega
  · by_cases h0 : (YoungDiagram.ofPartition μ).rowLen i = 0
    · simp [h0]
    · have hmem2 : (i, 2 * (YoungDiagram.ofPartition μ).rowLen i - 1) ∈
          YoungDiagram.ofPartition (doubleRowPartition μ) := by
        rw [mem_ofPartition_doubleRowPartition_iff,
          show (2 * (YoungDiagram.ofPartition μ).rowLen i - 1) / 2 =
            (YoungDiagram.ofPartition μ).rowLen i - 1 by omega]
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp only; omega)
      have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem2; omega

/-- Cells of `YoungDiagram.ofPartition (doubleRowPartition μ)` are obtained by replacing each cell
`(r, c)` of `YoungDiagram.ofPartition μ` by `(r, 2c)` and `(r, 2c + 1)`. -/
theorem cells_ofPartition_doubleRowPartition {l : ℕ} (μ : l.Partition) :
    (YoungDiagram.ofPartition (doubleRowPartition μ)).cells =
      (YoungDiagram.ofPartition μ).cells.biUnion fun c ↦
        {(c.1, 2 * c.2), (c.1, 2 * c.2 + 1)} := by
  ext ⟨r, j⟩
  simp only [YoungDiagram.mem_cells, mem_ofPartition_doubleRowPartition_iff, mem_biUnion,
    mem_insert, mem_singleton]
  refine ⟨fun h ↦ ⟨(r, j / 2), h, ?_⟩, ?_⟩
  · rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · left; exact Prod.ext rfl (by omega)
    · right; exact Prod.ext rfl (by omega)
  · rintro ⟨⟨r', c'⟩, hc', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simpa [Nat.mul_div_right c' (by decide : 0 < 2)] using hc'
    · simpa [show (2 * c' + 1) / 2 = c' by omega] using hc'

/-- `Finpartition.doubleRowPartition` is injective. -/
theorem doubleRowPartition_injective {l : ℕ} :
    Function.Injective (doubleRowPartition (l := l)) := fun _ _ h ↦ by
  apply YoungDiagram.ofPartition_injective; ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells]
  have hmem := congrArg (fun ν ↦ (r, 2 * c) ∈ YoungDiagram.ofPartition ν) h
  simp only [mem_ofPartition_doubleRowPartition_iff,
    Nat.mul_div_right c (by decide : 0 < 2)] at hmem
  exact hmem.to_iff

/-! ### 1. Pairing coset bijection and join block count -/

section PairingBijection

private def invPairSetoid {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) : Setoid (Fin (2 * d)) where
  r x y := y = x ∨ y = (σ * basePairPerm d * σ⁻¹) x
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · right; simp [Equiv.Perm.mul_apply]
      trans := fun hxy hyz ↦ by
        rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · left; simp [Equiv.Perm.mul_apply] }

private noncomputable def pairingOfPerm {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    Finpartition (univ : Finset (Fin (2 * d))) :=
  let _ := Classical.decRel (invPairSetoid σ).r
  Finpartition.ofSetoid (invPairSetoid σ)

private lemma part_pairingOfPerm {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) (x : Fin (2 * d)) :
    (pairingOfPerm σ).part x = {x, (σ * basePairPerm d * σ⁻¹) x} := by
  let _ := Classical.decRel (invPairSetoid σ).r
  ext y; rw [pairingOfPerm, Finpartition.mem_part_ofSetoid_iff_rel]
  change (y = x ∨ y = (σ * basePairPerm d * σ⁻¹) x) ↔ _; simp

private lemma pairingOfPerm_mem_pairingFinset {d : ℕ} (σ : Equiv.Perm (Fin (2 * d))) :
    pairingOfPerm σ ∈ pairingFinset (2 * d) := by
  rw [mem_pairingFinset_iff, Finpartition.isPairing_iff_part]
  intro a _; rw [part_pairingOfPerm, Finset.card_pair]
  exact fun h ↦ basePairPerm_ne_self d (σ⁻¹ a)
    (σ.injective (by simpa [Equiv.Perm.mul_apply] using h.symm))

private lemma pairingOfPerm_eq_iff {d : ℕ} (σ τ : Equiv.Perm (Fin (2 * d))) :
    pairingOfPerm σ = pairingOfPerm τ ↔ σ⁻¹ * τ ∈ pairSubgroup d := by
  have hne (g : Equiv.Perm (Fin (2 * d))) (x : Fin (2 * d)) :
      (g * basePairPerm d * g⁻¹) x ≠ x := fun h ↦
    basePairPerm_ne_self d (g⁻¹ x) (g.injective (by simpa [Equiv.Perm.mul_apply] using h))
  constructor
  · intro h; rw [mem_pairSubgroup_iff]
    have hconj : σ * basePairPerm d * σ⁻¹ = τ * basePairPerm d * τ⁻¹ := by
      ext x
      have hp := congrArg (fun P : Finpartition (univ : Finset (Fin (2 * d))) ↦ P.part x) h
      rw [part_pairingOfPerm, part_pairingOfPerm] at hp
      have hmem : (σ * basePairPerm d * σ⁻¹) x ∈ ({x, (τ * basePairPerm d * τ⁻¹) x} : Finset _) :=
        hp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact absurd h1 (hne σ x)
      · exact congrArg Fin.val (Finset.mem_singleton.mp h2)
    simpa [mul_assoc] using congrArg (fun g ↦ σ⁻¹ * g * τ) hconj
  · intro h
    have hconj : σ * basePairPerm d * σ⁻¹ = τ * basePairPerm d * τ⁻¹ := by
      simpa [mul_assoc] using congrArg (fun g ↦ σ * g * τ⁻¹) (mem_pairSubgroup_iff.mp h)
    apply le_antisymm <;> rw [Finpartition.le_iff_forall_part_subset] <;> intro x <;>
      rw [part_pairingOfPerm, part_pairingOfPerm, hconj]

private lemma two_pow_mul_factorial_mul_doubleFactorial (d : ℕ) :
    2 ^ d * d.factorial * Nat.doubleFactorial (2 * d - 1) = (2 * d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases d with _ | d
    · decide
    · have hdf : Nat.doubleFactorial (2 * (d + 1 + 1) - 1) =
          (2 * (d + 1) + 1) * Nat.doubleFactorial (2 * (d + 1) - 1) := by
        rw [show 2 * (d + 1 + 1) - 1 = (2 * (d + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * (d + 1) - 1 + 2 = 2 * (d + 1) + 1 by omega]
      rw [hdf, show 2 * (d + 1 + 1) = (2 * (d + 1) + 1) + 1 by omega,
        Nat.factorial_succ (2 * (d + 1) + 1), Nat.factorial_succ (2 * (d + 1)),
        Nat.pow_succ, Nat.factorial_succ (d + 1), ← ih]; ring

private noncomputable def quotientPairEquiv (d : ℕ) :
    (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) ≃ pairingFinset (2 * d) := by
  classical
  let f : (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) → pairingFinset (2 * d) :=
    Quotient.lift (fun σ ↦ ⟨pairingOfPerm σ, pairingOfPerm_mem_pairingFinset σ⟩) fun σ τ h ↦
      Subtype.ext ((pairingOfPerm_eq_iff σ τ).mpr (QuotientGroup.leftRel_apply.mp h))
  have hinj : Function.Injective f := fun q₁ q₂ h ↦ by
    induction q₁ using Quotient.inductionOn with
    | _ σ => induction q₂ using Quotient.inductionOn with
      | _ τ => exact Quotient.sound (QuotientGroup.leftRel_apply.mpr
          ((pairingOfPerm_eq_iff σ τ).mp (congrArg Subtype.val h)))
  have hcard : Fintype.card (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) =
      Fintype.card (pairingFinset (2 * d)) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (pairSubgroup d)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin, card_pairSubgroup] at hlag
    have hpair : Fintype.card (pairingFinset (2 * d)) = Nat.doubleFactorial (2 * d - 1) := by
      rw [Fintype.card_coe, show pairingFinset (2 * d) =
        Finset.univ.filter fun P : Finpartition (univ : Finset (Fin (2 * d))) ↦ P.IsPairing by
        ext P; simp [mem_pairingFinset_iff], card_filter_isPairing_fin,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨d, by omega⟩ h]
    rw [hpair]
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) d.factorial_pos)
      (by
      rw [← hlag, mul_comm (Nat.doubleFactorial (2 * d - 1)),
        two_pow_mul_factorial_mul_doubleFactorial])
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private lemma card_parts_ofSetoid {α : Type*} [Fintype α] [DecidableEq α] (s : Setoid α)
    [DecidableRel s.r] : #(Finpartition.ofSetoid s).parts = Nat.card (Quotient s) := by
  classical
  let e : Quotient s ≃ (Finpartition.ofSetoid s).parts :=
    { toFun := Quotient.lift (fun x ↦ ⟨(Finpartition.ofSetoid s).part x,
          (Finpartition.ofSetoid s).part_mem.mpr (Finset.mem_univ x)⟩) fun x y hxy ↦ by
        apply Subtype.ext; ext z
        rw [Finpartition.mem_part_ofSetoid_iff_rel, Finpartition.mem_part_ofSetoid_iff_rel]
        exact ⟨fun h ↦ s.trans (s.symm hxy) h, fun h ↦ s.trans hxy h⟩
      invFun := fun B ↦
        Quotient.mk s (Classical.choose ((Finpartition.ofSetoid s).nonempty_of_mem_parts B.2))
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        have hmem := Classical.choose_spec ((Finpartition.ofSetoid s).nonempty_of_mem_parts
          ((Finpartition.ofSetoid s).part_mem.mpr (Finset.mem_univ x)))
        rw [Finpartition.mem_part_ofSetoid_iff_rel] at hmem; exact Quotient.sound (s.symm hmem)
      right_inv := fun B ↦ Subtype.ext ((Finpartition.ofSetoid s).part_eq_of_mem B.2
        (Classical.choose_spec ((Finpartition.ofSetoid s).nonempty_of_mem_parts B.2))) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_congr e]

private lemma card_parts_sup_quotientPairEquiv {d : ℕ} (σ τ : Equiv.Perm (Fin (2 * d))) :
    #((quotientPairEquiv d (QuotientGroup.mk σ)).1 ⊔
        (quotientPairEquiv d (QuotientGroup.mk τ)).1).parts =
      pairCosetCompCount (σ⁻¹ * τ) := by
  classical
  change #(pairingOfPerm σ ⊔ pairingOfPerm τ).parts = _
  set π := σ⁻¹ * τ
  set S : Setoid (Fin (2 * d)) := Setoid.comap (fun x ↦ σ⁻¹ x) (pairCosetCompSetoid π)
  set uσ := σ * basePairPerm d * σ⁻¹
  set uτ := τ * basePairPerm d * τ⁻¹
  have hsup : pairingOfPerm σ ⊔ pairingOfPerm τ = Finpartition.ofSetoid S := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [Finpartition.le_iff_forall_part_subset]; intro x y hy
      rw [part_pairingOfPerm] at hy; rw [Finpartition.mem_part_ofSetoid_iff_rel]
      change (pairCosetCompSetoid π).r (σ⁻¹ x) (σ⁻¹ y); rw [pairCosetCompSetoid_iff]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
      · rw [Finset.mem_singleton.mp hy, show σ⁻¹ ((σ * basePairPerm d * σ⁻¹) x) =
          basePairPerm d (σ⁻¹ x) by simp [Equiv.Perm.mul_apply], basePairPerm_apply_apply]
        exact Or.inr (Equiv.Perm.SameCycle.refl _ _)
    · rw [Finpartition.le_iff_forall_part_subset]; intro x y hy
      rw [part_pairingOfPerm] at hy; rw [Finpartition.mem_part_ofSetoid_iff_rel]
      change (pairCosetCompSetoid π).r (σ⁻¹ x) (σ⁻¹ y); rw [pairCosetCompSetoid_iff]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
      · rw [Finset.mem_singleton.mp hy, show σ⁻¹ ((τ * basePairPerm d * τ⁻¹) x) =
          (π * basePairPerm d * π⁻¹) (σ⁻¹ x) by simp [π, Equiv.Perm.mul_apply]]
        refine Or.inr ⟨-1, ?_⟩
        have h3 := congrArg (basePairPerm d) (show ((pairCosetLoop π) ^ (1 : ℤ))
          (basePairPerm d (σ⁻¹ x)) = (π * basePairPerm d * π⁻¹) (σ⁻¹ x) by
          simp [pairCosetLoop_def, Equiv.Perm.mul_apply])
        rwa [basePairPerm_zpow_pairCosetLoop, basePairPerm_apply_apply] at h3
    · rw [Finpartition.le_iff_forall_part_subset]; intro x y hy
      rw [Finpartition.mem_part_ofSetoid_iff_rel] at hy
      change (pairCosetCompSetoid π).r (σ⁻¹ x) (σ⁻¹ y) at hy; rw [pairCosetCompSetoid_iff] at hy
      set R := pairingOfPerm σ ⊔ pairingOfPerm τ
      have hpart_σ (z : Fin (2 * d)) : R.part (uσ z) = R.part z :=
        R.part_eq_of_mem (R.part_mem.mpr (Finset.mem_univ z))
          (Finpartition.le_iff_forall_part_subset.mp le_sup_left z
            (by rw [part_pairingOfPerm]; simp [uσ]))
      have hpart_τ (z : Fin (2 * d)) : R.part (uτ z) = R.part z :=
        R.part_eq_of_mem (R.part_mem.mpr (Finset.mem_univ z))
          (Finpartition.le_iff_forall_part_subset.mp le_sup_right z
            (by rw [part_pairingOfPerm]; simp [uτ]))
      have hpart_b (z : Fin (2 * d)) : R.part (σ (basePairPerm d z)) = R.part (σ z) := by
        simpa [uσ, Equiv.Perm.mul_apply] using hpart_σ (σ z)
      have hpart_w (z : Fin (2 * d)) : R.part (σ (pairCosetLoop π z)) = R.part (σ z) := by
        rw [show σ (pairCosetLoop π z) = uτ (σ (basePairPerm d z)) by
          simp [pairCosetLoop_def, uτ, π, Equiv.Perm.mul_apply], hpart_τ, hpart_b]
      have hpart_zpow (n : ℤ) (z : Fin (2 * d)) :
          R.part (σ (((pairCosetLoop π) ^ n) z)) = R.part (σ z) := by
        induction n using Int.induction_on with
        | zero => simp
        | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hpart_w, ih]
        | pred k ih =>
          have hwinv (a : Fin (2 * d)) : R.part (σ ((pairCosetLoop π)⁻¹ a)) = R.part (σ a) := by
            simpa using (hpart_w ((pairCosetLoop π)⁻¹ a)).symm
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hwinv, ih]
      have hRy : R.part y = R.part x := by
        have hy' : σ (σ⁻¹ y) = y := by simp
        have hx' : σ (σ⁻¹ x) = x := by simp
        rcases hy with ⟨n, hn⟩ | ⟨n, hn⟩
        · have h1 := congrArg σ hn; rw [hy'] at h1; rw [← h1, hpart_zpow, hx']
        · rw [← hy', ← hpart_b (σ⁻¹ y), ← congrArg σ hn, hpart_zpow, hx']
      rw [← hRy]; exact R.mem_part_self.mpr (Finset.mem_univ y)
  rw [hsup, card_parts_ofSetoid, pairCosetCompCount_eq_card_quotient]
  exact Nat.card_congr
    { toFun := Quotient.lift (s := S) (fun x ↦ Quotient.mk _ (σ⁻¹ x)) fun _ _ h ↦
        Quotient.sound (s := pairCosetCompSetoid π) h
      invFun := Quotient.lift (s := pairCosetCompSetoid π) (fun x ↦ Quotient.mk S (σ x))
        fun _ _ h ↦ Quotient.sound (s := S) (by
          change (pairCosetCompSetoid π).r (σ⁻¹ (σ _)) (σ⁻¹ (σ _)); simpa using h)
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp
      right_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp }

end PairingBijection

/-! ### 2. Gelfand-pair multiplicity upper bound -/

section GelfandPairBound

private lemma equiv_map_asAlgebraHom {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : Representation.Equiv ρ σ) (a : MonoidAlgebra ℂ G) (v : V) :
    e (Representation.asAlgebraHom ρ a v) = Representation.asAlgebraHom σ a (e v) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
    exact congrArg (fun f : V →ₗ[ℂ] W ↦ f v) (e.toIntertwiningMap.isIntertwining' g)
  | add _ _ ih1 ih2 => simp [map_add, ih1, ih2]
  | smul _ _ ih => simp [map_smul, ih]

private lemma nonempty_equiv_spechtModule_spechtUnitaryRep {n : ℕ} (lam : n.Partition) :
    Nonempty (Representation.Equiv (spechtModule (R := ℂ) lam).ρ lam.spechtUnitaryRep) := by
  have _ : NeZero (n.factorial : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'⟩
  obtain ⟨ν, ⟨eν⟩, _⟩ :=
    existsUnique_nonempty_equiv_spechtModule_of_neZero_factorial lam.spechtUnitaryRep
  have hν : ν = lam := by
    obtain ⟨eℂ⟩ := Nat.Partition.nonempty_equiv_spechtUnitaryRep lam
    have hidem_unit : Representation.asAlgebraHom lam.spechtUnitaryRep (spechtBlockIdempotent ℂ ν) =
        LinearMap.id := LinearMap.ext fun v ↦ eν.injective (by
      change eν (lam.spechtUnitaryRep.asAlgebraHom (spechtBlockIdempotent ℂ ν) v) = eν v
      rw [equiv_map_asAlgebraHom eν, asAlgebraHom_spechtBlockIdempotent_spechtModule_self]; rfl)
    have hidem_base :
        Representation.asAlgebraHom (spechtModuleℂ lam).ρ (spechtBlockIdempotent ℂ ν) =
        LinearMap.id := LinearMap.ext fun v ↦ eℂ.symm.injective (by
      change eℂ.symm (Representation.asAlgebraHom (spechtModuleℂ lam).ρ
        (spechtBlockIdempotent ℂ ν) v) = eℂ.symm v
      rw [equiv_map_asAlgebraHom eℂ.symm, hidem_unit]; rfl)
    by_contra hne
    have hzero : Representation.asAlgebraHom (spechtModuleℂ lam).ρ (spechtBlockIdempotent ℂ ν) =
        0 := by
      rw [spechtBlockIdempotent_eq_spechtCentralIdempotent ℂ ν,
        ← map_spechtCentralIdempotent (Algebra.ofId ℚ ℂ) ν, spechtModuleℂ_def]
      let ρQ := (spechtModule (R := ℚ) lam).ρ
      have hstep (a : MonoidAlgebra ℚ (Equiv.Perm (Fin n))) (c : ℂ)
          (x : spechtModule (R := ℚ) lam) :
          Representation.asAlgebraHom (Representation.baseChange ℂ ρQ)
            (MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ ℂ) a) (c ⊗ₜ[ℚ] x) =
            c ⊗ₜ[ℚ] (Representation.asAlgebraHom ρQ a x) := by
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapAlgHom_single, map_one,
            Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one,
            Representation.baseChange_apply]
          exact LinearMap.baseChange_tmul (ρQ g) c x
        | add _ _ ih1 ih2 =>
          rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ih1, ih2,
            TensorProduct.tmul_add]
        | smul q a ih =>
          rw [map_smul (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ ℂ)),
            show q • MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ ℂ) a =
              (q : ℂ) • MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId ℚ ℂ) a from
              (Rat.cast_smul_eq_qsmul ℂ q _).symm,
            map_smul, LinearMap.smul_apply, ih, map_smul, LinearMap.smul_apply,
            TensorProduct.tmul_smul, Rat.cast_smul_eq_qsmul]
      refine LinearMap.ext fun v ↦ ?_
      change Representation.asAlgebraHom (Representation.baseChange ℂ ρQ)
        (MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ ℂ) (spechtCentralIdempotent ℚ ν)) v = 0
      induction v using TensorProduct.inductionOn with
      | tmul c x =>
        rw [hstep, asAlgebraHom_spechtCentralIdempotent_spechtModule ν lam,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne]; simp
      | add _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
    rw [hzero] at hidem_base
    have _ : Nontrivial (spechtModuleℂ lam) := Module.nontrivial_of_finrank_pos (by
      rw [finrank_spechtModuleℂ]; exact finrank_spechtModule_pos (R := ℚ) lam)
    obtain ⟨v, hv⟩ := exists_ne (0 : (spechtModuleℂ lam))
    exact hv (by simpa using (congrArg (fun f : Module.End ℂ _ ↦ f v) hidem_base).symm)
  subst hν; exact ⟨eν.symm⟩

private lemma finrank_eq_sum_of_isInternal {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {M : ι → Submodule ℂ V}
    (hInt : DirectSum.IsInternal M) : Module.finrank ℂ V = ∑ i : ι, Module.finrank ℂ (M i) := by
  let e : (∀ i : ι, M i) ≃ₗ[ℂ] V :=
    (DirectSum.linearEquivFunOnFintype ℂ ι (fun i ↦ M i)).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hInt)
  rw [← e.finrank_eq, Module.finrank_pi_fintype]

private lemma asAlgebraHom_spechtModule_surjective {n : ℕ} (lam : n.Partition) :
    Function.Surjective (Representation.asAlgebraHom (spechtModule (R := ℂ) lam).ρ) := by
  have _ : NeZero (n.factorial : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'⟩
  let Φ : MonoidAlgebra ℂ (Equiv.Perm (Fin n)) →ₗ[ℂ]
      ∀ μ : n.Partition, Module.End ℂ (spechtModule (R := ℂ) μ) :=
    LinearMap.pi fun μ ↦ (Representation.asAlgebraHom (spechtModule (R := ℂ) μ).ρ).toLinearMap
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro a ha
    have haμ : ∀ μ, Representation.asAlgebraHom (spechtModule (R := ℂ) μ).ρ a = 0 := congrFun ha
    have hreg : Representation.asAlgebraHom
        (Representation.leftRegular ℂ (Equiv.Perm (Fin n))) a = 0 := by
      have hInt := isInternal_spechtIsotypicComponent
        (Representation.leftRegular ℂ (Equiv.Perm (Fin n)))
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨y, rfl⟩ := hInt.2 x
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, map_dfinsuppSum]
      refine DFinsupp.sum_eq_zero fun μ ↦ ?_
      obtain ⟨S, hS_int, hS_eq⟩ := exists_isInternal_spechtIsotypicComponent_copies
        (Representation.leftRegular ℂ (Equiv.Perm (Fin n))) μ
      obtain ⟨z, hz⟩ := hS_int.2 (y μ)
      rw [← hz, DirectSum.coeAddMonoidHom_eq_dfinsuppSum,
        show (DFinsupp.sum z fun i x ↦ (x : (spechtIsotypicComponent
          (Representation.leftRegular ℂ (Equiv.Perm (Fin n))) μ).toSubmodule)).1 =
          DFinsupp.sum z fun i x ↦ x.1.1 from map_dfinsuppSum (Submodule.subtype _) z _,
        map_dfinsuppSum]
      refine DFinsupp.sum_eq_zero fun i ↦ ?_
      obtain ⟨_, ⟨e⟩⟩ := hS_eq i
      have hu_eq : ∀ b : MonoidAlgebra ℂ (Equiv.Perm (Fin n)),
          (Representation.asAlgebraHom (S i).toRepresentation b (z i)).1.1 =
          Representation.asAlgebraHom (Representation.leftRegular ℂ (Equiv.Perm (Fin n))) b
            (z i).1.1 := fun b ↦ by
        induction b using MonoidAlgebra.induction_on with
        | of g => simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]; rfl
        | add _ _ ih1 ih2 => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ih1, ih2]
        | smul _ _ ih => simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower, ih]
      rw [← hu_eq a]
      have hmap := equiv_map_asAlgebraHom e a (z i)
      rw [haμ μ, LinearMap.zero_apply] at hmap
      have h0 := e.toLinearEquiv.injective (hmap.trans (map_zero e.toLinearEquiv).symm)
      simp [h0]
    simpa [Representation.leftRegular] using congrArg (fun f : Module.End ℂ _ ↦ f 1) hreg
  have hdim : Module.finrank ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) =
      Module.finrank ℂ (∀ μ : n.Partition, Module.End ℂ (spechtModule (R := ℂ) μ)) := by
    rw [Module.finrank_pi_fintype, finrank_eq_sum_of_isInternal (isInternal_spechtIsotypicComponent
      (Representation.leftRegular ℂ (Equiv.Perm (Fin n))))]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [finrank_spechtIsotypicComponent_leftRegular, Module.finrank_linearMap, sq]
  intro f; classical
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    (fun μ ↦ if h : μ = lam then h ▸ f else 0)
  exact ⟨a, by simpa [Φ] using congrFun ha lam⟩

private lemma finrank_invariants_spechtModule_le_one {d : ℕ} (lam : (2 * d).Partition) :
    Module.finrank ℂ
      (Representation.invariants ((spechtModule (R := ℂ) lam).ρ.comp (pairSubgroup d).subtype)) ≤
      1 := by
  let ρ : Representation ℂ (Equiv.Perm (Fin (2 * d))) (spechtModule (R := ℂ) lam) :=
    (spechtModule (R := ℂ) lam).ρ
  let I := Representation.invariants (ρ.comp (pairSubgroup d).subtype)
  let P : Module.End ℂ (spechtModule (R := ℂ) lam) := Representation.asAlgebraHom ρ (pairIdem d)
  have hP_mem (x : spechtModule (R := ℂ) lam) : P x ∈ I := fun ζ ↦ by
    change ρ ζ.1 (Representation.asAlgebraHom ρ (pairIdem d) x) = _
    rw [← Representation.asAlgebraHom_single_one, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
      ← map_mul, single_mul_pairIdem ζ.2]
  have hP_fix {x : spechtModule (R := ℂ) lam} (hx : x ∈ I) : P x = x := by
    dsimp only [P]; rw [pairIdem_def, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm (ζ : pairSubgroup d) :
        Representation.asAlgebraHom ρ (MonoidAlgebra.single ζ.1 1) x = x := by
      rw [Representation.asAlgebraHom_single_one]; exact hx ζ
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, card_pairSubgroup, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.pow_pos (by decide))
        d.factorial_pos).ne'), one_smul]
  have hcomm (f g : Module.End ℂ I) : f ∘ₗ g = g ∘ₗ f := by
    let proj : (spechtModule (R := ℂ) lam) →ₗ[ℂ] I := P.codRestrict I hP_mem
    have hPXP (h : Module.End ℂ I) : P ∘ₗ (I.subtype ∘ₗ h ∘ₗ proj) ∘ₗ P = I.subtype ∘ₗ h ∘ₗ proj :=
      LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, proj]
        rw [show P.codRestrict I hP_mem (P x) = P.codRestrict I hP_mem x from
          Subtype.ext (hP_fix (hP_mem x)), hP_fix (h (P.codRestrict I hP_mem x)).2]
    obtain ⟨a, ha⟩ := asAlgebraHom_spechtModule_surjective lam (I.subtype ∘ₗ f ∘ₗ proj)
    obtain ⟨b, hb⟩ := asAlgebraHom_spechtModule_surjective lam (I.subtype ∘ₗ g ∘ₗ proj)
    have hFG : (I.subtype ∘ₗ f ∘ₗ proj) ∘ₗ (I.subtype ∘ₗ g ∘ₗ proj) =
        (I.subtype ∘ₗ g ∘ₗ proj) ∘ₗ (I.subtype ∘ₗ f ∘ₗ proj) := by
      have ha' : Representation.asAlgebraHom ρ (pairIdem d * a * pairIdem d) =
          I.subtype ∘ₗ f ∘ₗ proj := by rw [map_mul, map_mul, ha]; exact hPXP f
      have hb' : Representation.asAlgebraHom ρ (pairIdem d * b * pairIdem d) =
          I.subtype ∘ₗ g ∘ₗ proj := by rw [map_mul, map_mul, hb]; exact hPXP g
      rw [← ha', ← hb', ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
        pairIdem_hecke_comm]
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    have hv : proj v.1 = v := Subtype.ext (hP_fix v.2)
    have h1 := congrArg (fun T : Module.End ℂ _ ↦ T v.1) hFG
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, hv] at h1
    rwa [show proj (g v).1 = g v from Subtype.ext (hP_fix (g v).2),
      show proj (f v).1 = f v from Subtype.ext (hP_fix (f v).2)] at h1
  by_contra hgt; push Not at hgt
  let b := Module.finBasis ℂ I
  have hgt' : 1 < Module.finrank ℂ I := hgt
  let i0 : Fin (Module.finrank ℂ I) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank ℂ I) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let f : Module.End ℂ I := b.constr ℂ fun i ↦ if i = i1 then b i0 else 0
  let g : Module.End ℂ I := b.constr ℂ fun i ↦ if i = i0 then b i1 else 0
  have hfg := congrArg (fun T : Module.End ℂ I ↦ T (b i0)) (hcomm f g)
  simp only [LinearMap.comp_apply, f, g, Module.Basis.constr_basis, ↓reduceIte,
    ite_eq_right_iff.mpr fun h ↦ absurd h h01, map_zero] at hfg
  exact b.ne_zero i0 hfg

end GelfandPairBound

/-! ### 3. Polytabloid lower bound on row-doubled shapes -/

section PolytabloidLowerBound

private lemma one_le_finrank_invariants_doubleRowPartition {d : ℕ} (μ : d.Partition) :
    1 ≤ Module.finrank ℂ (Representation.invariants
        ((spechtModule (R := ℂ) (doubleRowPartition μ)).ρ.comp (pairSubgroup d).subtype)) := by
  classical
  have _ : NeZero ((2 * d).factorial : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos (2 * d)).ne'⟩
  rw [finrank_invariants_spechtModule_eq_rat ℂ (doubleRowPartition μ) (pairSubgroup d)]
  let D := YoungDiagram.ofPartition μ
  let D2 := YoungDiagram.ofPartition (doubleRowPartition μ)
  have hcardD2 : D2.card = 2 * d := YoungDiagram.card_ofPartition (doubleRowPartition μ)
  let eD : D.cells ≃ Fin d := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]; exact YoungDiagram.card_ofPartition μ)
  let ePair : Fin d × Bool ≃ Fin (2 * d) :=
    { toFun := fun p ↦ if p.2 then ⟨2 * p.1.1 + 1, by omega⟩ else ⟨2 * p.1.1, by omega⟩
      invFun := fun x ↦ (⟨x.1 / 2, by omega⟩, decide (x.1 % 2 = 1))
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> ext <;> simp; omega
      right_inv := fun x ↦ by ext; have := x.2; dsimp only; split_ifs <;> simp_all <;> omega }
  let eD2 : D2.cells ≃ D.cells × Bool :=
    { toFun := fun ⟨⟨r, j⟩, hj⟩ ↦
        (⟨(r, j / 2), (mem_ofPartition_doubleRowPartition_iff μ (r, j)).mp hj⟩,
          decide (j % 2 = 1))
      invFun := fun ⟨⟨⟨r, c⟩, hc⟩, b⟩ ↦
        if b then ⟨(r, 2 * c + 1), (mem_ofPartition_doubleRowPartition_iff μ _).mpr (by
          simpa [show (2 * c + 1) / 2 = c by omega] using hc)⟩
        else ⟨(r, 2 * c), (mem_ofPartition_doubleRowPartition_iff μ _).mpr (by
          simpa [Nat.mul_div_right c (by decide : 0 < 2)] using hc)⟩
      left_inv := fun ⟨⟨r, j⟩, _⟩ ↦ by
        apply Subtype.ext; dsimp only; split_ifs with h <;> ext <;> simp_all <;> omega
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, b⟩ ↦ by cases b <;> (ext <;> simp); omega }
  let T : YoungTableau D2 :=
    (eD2.trans (eD.prodCongr (Equiv.refl Bool))).trans (ePair.trans (finCongr hcardD2.symm))
  let φ : Equiv.Perm (Fin (2 * d)) ≃* Equiv.Perm (Fin D2.card) :=
    (finCongr hcardD2.symm).permCongrHom
  let b : Equiv.Perm (Fin D2.card) := φ (basePairPerm d)
  have hb_inv : b * b = 1 := by rw [← map_mul, basePairPerm_mul_self, map_one]
  have hT_symm_b (x : Fin D2.card) :
      eD2 (T.symm (b x)) = ((eD2 (T.symm x)).1, !(eD2 (T.symm x)).2) := by
    rcases hp : eD2 (T.symm x) with ⟨cell, s⟩
    have hx_eq : x = T (eD2.symm (cell, s)) := by
      rw [← show T.symm x = eD2.symm (cell, s) by rw [← hp, eD2.symm_apply_apply],
        T.apply_symm_apply]
    have hbx : b x = T (eD2.symm (cell, !s)) := by
      rw [hx_eq]
      have hT_eval (t : Bool) : T (eD2.symm (cell, t)) =
          finCongr hcardD2.symm (ePair (eD cell, t)) := by simp [T]
      rw [hT_eval s, hT_eval !s]
      change (finCongr hcardD2.symm).permCongr (basePairPerm d)
        (finCongr hcardD2.symm (ePair (eD cell, s))) = finCongr hcardD2.symm (ePair (eD cell, !s))
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]; congr 1; cases s <;> simp [ePair]
    rw [hbx, T.symm_apply_apply, eD2.apply_symm_apply]
  have hb_row (x : Fin D2.card) : YoungTableau.rowIndex T (b x) = YoungTableau.rowIndex T x := by
    rw [YoungTableau.rowIndex_def, YoungTableau.rowIndex_def]
    have h1 := congrArg (fun p : D.cells × Bool ↦ p.1.1.1) (hT_symm_b x)
    rcases htx : T.symm x with ⟨⟨_, _⟩, _⟩; rcases htbx : T.symm (b x) with ⟨⟨_, _⟩, _⟩
    rw [htx, htbx] at h1; exact h1
  have hb_col (x : Fin D2.card) :
      YoungTableau.colIndex T (b x) =
        if YoungTableau.colIndex T x % 2 = 0 then YoungTableau.colIndex T x + 1
        else YoungTableau.colIndex T x - 1 := by
    rw [YoungTableau.colIndex_def, YoungTableau.colIndex_def]
    have h1 := hT_symm_b x
    rcases htx : T.symm x with ⟨⟨_, j⟩, _⟩; rcases htbx : T.symm (b x) with ⟨⟨_, _⟩, _⟩
    rw [htx, htbx] at h1
    have hdiv := congrArg (fun p : D.cells × Bool ↦ p.1.1.2) h1
    have hmod := congrArg Prod.snd h1
    dsimp [eD2] at hdiv hmod ⊢
    by_cases hpar : j % 2 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar h]; simp [hpar] at hmod; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpar]
      simp [show j % 2 = 1 by omega] at hmod; omega
  have hsign_eq_one {ζ : pairSubgroup d} {q : YoungTableau.colSubgroup T}
      (hr : φ ζ.1 * q.1 ∈ YoungTableau.rowSubgroup T) : Equiv.Perm.sign q.1 = 1 := by
    have hζb : b * φ ζ.1 = φ ζ.1 * b := by
      rw [← map_mul, ← map_mul, mem_pairSubgroup_iff.mp ζ.2]
    have hqb (x : Fin D2.card) : q.1 (b x) = b (q.1 x) := by
      have hrow_eq : YoungTableau.rowIndex T (q.1⁻¹ (b (q.1 x))) =
        YoungTableau.rowIndex T (b x) := by
        have h1 := (YoungTableau.mem_rowSubgroup.mp hr) (q.1⁻¹ (b (q.1 x)))
        have h2 := (YoungTableau.mem_rowSubgroup.mp hr) x
        rw [show (φ ζ.1 * q.1) (q.1⁻¹ (b (q.1 x))) = (φ ζ.1) (b (q.1 x)) by
          rw [Equiv.Perm.mul_apply]; congr 1; exact q.1.apply_symm_apply _] at h1
        have h3 : (φ ζ.1) (b (q.1 x)) = b ((φ ζ.1) (q.1 x)) :=
          (congrArg (fun g : Equiv.Perm (Fin D2.card) ↦ g (q.1 x)) hζb).symm
        rw [← h1, h3, hb_row, ← Equiv.Perm.mul_apply (φ ζ.1) q.1, h2, hb_row]
      have hcol_eq : YoungTableau.colIndex T (q.1⁻¹ (b (q.1 x))) =
        YoungTableau.colIndex T (b x) := by
        rw [YoungTableau.mem_colSubgroup.mp (inv_mem q.2), hb_col, hb_col,
          YoungTableau.mem_colSubgroup.mp q.2]
      simpa using congrArg q.1 (YoungTableau.rowIndex_colIndex_injective T
        (Prod.ext hrow_eq hcol_eq)).symm
    let qEven : Equiv.Perm (Fin D2.card) :=
      { toFun := fun x ↦ if YoungTableau.colIndex T x % 2 = 0 then q.1 x else x
        invFun := fun x ↦ if YoungTableau.colIndex T x % 2 = 0 then q.1⁻¹ x else x
        left_inv := fun x ↦ by
          dsimp only; by_cases h : YoungTableau.colIndex T x % 2 = 0
          · simp [h, YoungTableau.mem_colSubgroup.mp q.2]
          · simp [h]
        right_inv := fun x ↦ by
          dsimp only; by_cases h : YoungTableau.colIndex T x % 2 = 0
          · have hq : YoungTableau.colIndex T (q.1⁻¹ x) % 2 = 0 := by
              rwa [YoungTableau.mem_colSubgroup.mp (inv_mem q.2)]
            rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h',
              ite_eq_left_iff.mpr fun h' ↦ absurd hq h']
            exact q.1.apply_symm_apply x
          · simp [h] }
    have hq_decomp : q.1 = qEven * (b * qEven * b⁻¹) := by
      rw [inv_eq_of_mul_eq_one_right hb_inv]; ext x
      simp only [Equiv.Perm.mul_apply, qEven, Equiv.coe_fn_mk]
      have hbb (y : Fin D2.card) : b (b y) = y := congrArg (fun g : Equiv.Perm _ ↦ g y) hb_inv
      by_cases hpar : YoungTableau.colIndex T x % 2 = 0
      · have hpar_b : YoungTableau.colIndex T (b x) % 2 ≠ 0 := by
          rw [hb_col, ite_eq_left_iff.mpr fun h ↦ absurd hpar h]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpar_b, hbb,
          ite_eq_left_iff.mpr fun h ↦ absurd hpar h]
      · have hpar_b : YoungTableau.colIndex T (b x) % 2 = 0 := by
          rw [hb_col, ite_eq_right_iff.mpr fun h ↦ absurd h hpar]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar_b h, hqb, hbb,
          ite_eq_right_iff.mpr fun h ↦ absurd (by rwa [YoungTableau.mem_colSubgroup.mp q.2] at h)
            hpar]
    rw [hq_decomp, map_mul, map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign b), mul_assoc,
      mul_inv_cancel, mul_one, Int.units_mul_self]
  let v₀ : spechtModule (R := ℚ) (doubleRowPartition μ) :=
    ⟨YoungTableau.polytabloid (R := ℚ) T, polytabloid_mem_spechtSubrepresentation T⟩
  let w : spechtModule (R := ℚ) (doubleRowPartition μ) :=
    ∑ ζ : pairSubgroup d, (spechtModule (R := ℚ) (doubleRowPartition μ)).ρ ζ.1 v₀
  have hw_inv : w ∈ Representation.invariants
      ((spechtModule (R := ℚ) (doubleRowPartition μ)).ρ.comp (pairSubgroup d).subtype) := fun η ↦ by
    change (spechtModule (R := ℚ) (doubleRowPartition μ)).ρ η.1 w = w
    dsimp only [w]; rw [map_sum]
    refine Finset.sum_equiv (Equiv.mulLeft η) (fun _ ↦ by simp) fun ζ _ ↦ ?_
    change _ = (spechtModule (R := ℚ) (doubleRowPartition μ)).ρ (η.1 * ζ.1) v₀
    rw [map_mul, mul_apply_eq_comp]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hcoeff : w.1.coeff (YoungTableau.tabloid T) = 0 := by
      rw [congrArg Subtype.val hw0]; simp
    have hsum_eq : w.1.coeff (YoungTableau.tabloid T) =
        ∑ ζ : pairSubgroup d, ∑ q : YoungTableau.colSubgroup T,
          if (φ ζ.1 * q.1) • YoungTableau.tabloid T = YoungTableau.tabloid T then
            ((Equiv.Perm.sign q.1 : ℤ) : ℚ) else 0 := by
      have hw1 : w.1 = ∑ ζ : pairSubgroup d,
          (permutationModule (R := ℚ) (shapePartition D2)).ρ (φ ζ.1)
            (YoungTableau.polytabloid (R := ℚ) T) := by
        dsimp only [w, v₀]; rw [Submodule.coe_sum]; rfl
      rw [hw1, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      rw [YoungTableau.polytabloid_eq_sum, map_sum, MonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        Representation.ofMulAction_single, mul_smul, MonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      split_ifs <;> simp
    have hnn (ζ : pairSubgroup d) (q : YoungTableau.colSubgroup T) :
        (0 : ℚ) ≤ if (φ ζ.1 * q.1) • YoungTableau.tabloid T = YoungTableau.tabloid T then
          ((Equiv.Perm.sign q.1 : ℤ) : ℚ) else 0 := by
      split_ifs with h
      · rw [hsign_eq_one (YoungTableau.smul_tabloid_eq_self_iff.mp h)]; norm_num
      · exact le_rfl
    have hpos : (1 : ℚ) ≤ w.1.coeff (YoungTableau.tabloid T) := by
      rw [hsum_eq]
      exact (show (1 : ℚ) ≤ ∑ q : YoungTableau.colSubgroup T,
        if (φ (1 : pairSubgroup d).1 * q.1) • YoungTableau.tabloid T = YoungTableau.tabloid T then
          ((Equiv.Perm.sign q.1 : ℤ) : ℚ) else 0 from by
        rw [show (1 : ℚ) = (if (φ (1 : pairSubgroup d).1 * (1 : YoungTableau.colSubgroup T).1) •
            YoungTableau.tabloid T = YoungTableau.tabloid T then
          ((Equiv.Perm.sign (1 : YoungTableau.colSubgroup T).1 : ℤ) : ℚ) else 0) by simp]
        exact Finset.single_le_sum (fun q _ ↦ hnn 1 q) (Finset.mem_univ 1)).trans
          (Finset.single_le_sum (fun ζ _ ↦ Finset.sum_nonneg fun q _ ↦ hnn ζ q)
            (Finset.mem_univ 1))
    linarith
  exact Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr
    ⟨⟨⟨w, hw_inv⟩, 0, fun h ↦ hw_ne (congrArg Subtype.val h)⟩⟩)

end PolytabloidLowerBound

/-! ### Section 4: Even-Row Shape and Jucys–Murphy Eigenvalue on $B_d$-Invariants -/

section EvenRowEigenvalue

private lemma eq_right_of_isAddable_addCell_cellContent_eq {D₀ : YoungDiagram} {c₂ c₁ : ℕ × ℕ}
    (hc₂ : D₀.IsAddable c₂) (hc₁ : (D₀.addCell c₂).IsAddable c₁)
    (hdiff : YoungDiagram.cellContent c₁ = YoungDiagram.cellContent c₂ + 1) :
    c₁ = (c₂.1, c₂.2 + 1) := by
  have hne : c₁ ≠ c₂ := fun h ↦ by rw [h] at hdiff; omega
  have hc₁_notMem : c₁ ∉ D₀ := fun h ↦ hc₁.notMem (YoungDiagram.le_addCell D₀ c₂ h)
  have hnot_add : ¬ D₀.IsAddable c₁ := fun hadd ↦ by
    have hmem := Finset.mem_Icc.mp (hadd.natAbs_cellContent_sub_mem hc₂ hne)
    rw [show YoungDiagram.cellContent c₁ - YoungDiagram.cellContent c₂ = 1 by omega] at hmem
    norm_num at hmem
  have hex : ∃ d < c₁, d ∉ D₀ := by
    by_contra hall; push Not at hall
    exact hnot_add ((YoungDiagram.isAddable_def D₀ c₁).mpr ⟨hc₁_notMem, hall⟩)
  obtain ⟨d, hdc₁, hdnot⟩ := hex
  have hc₂_lt : c₂ < c₁ := by
    rcases hc₂.mem_addCell_iff.mp (hc₁.mem_of_lt hdc₁) with h | rfl
    · exact absurd h hdnot
    · exact hdc₁
  have hle := Prod.le_def.mp hc₂_lt.le
  have hfst : c₂.1 = c₁.1 := by
    by_contra hne1
    rcases eq_or_lt_of_le (Prod.le_def.mpr ⟨lt_of_le_of_ne hle.1 hne1, hle.2⟩ :
        (c₂.1 + 1, c₂.2) ≤ c₁) with heq | hlt
    · rw [← heq, YoungDiagram.cellContent_mk, YoungDiagram.cellContent_def] at hdiff; omega
    · rcases hc₂.mem_addCell_iff.mp (hc₁.mem_of_lt hlt) with hD₀ | heq2
      · exact hc₂.notMem (D₀.up_left_mem (Nat.le_succ c₂.1) le_rfl hD₀)
      · exact absurd (congrArg Prod.fst heq2) (by omega)
  rw [YoungDiagram.cellContent_def, YoungDiagram.cellContent_def, ← hfst] at hdiff
  exact Prod.ext hfst.symm (by omega)

private lemma standardYoungTableau_lt_of_lt {D : YoungDiagram} (T : StandardYoungTableau D)
    {a b : ℕ × ℕ} (hb : b ∈ D) (hab : a < b) :
    T ⟨a, D.up_left_mem (Prod.le_def.mp hab.le).1 (Prod.le_def.mp hab.le).2 hb⟩ < T ⟨b, hb⟩ := by
  have hle := Prod.le_def.mp hab.le
  by_cases h1 : a.1 < b.1
  · have hmid : (a.1, b.2) ∈ D := D.up_left_mem hle.1 le_rfl hb
    have hcol : T ⟨(a.1, b.2), hmid⟩ < T ⟨b, hb⟩ := T.col_strict h1 hb
    rcases eq_or_lt_of_le hle.2 with h2 | h2
    · convert hcol using 2; exact Subtype.ext (Prod.ext rfl h2)
    · exact lt_trans (T.row_strict h2 hmid) hcol
  · have h1eq : a.1 = b.1 := le_antisymm hle.1 (not_lt.mp h1)
    have h2 : a.2 < b.2 := lt_of_le_of_ne hle.2 fun h2eq ↦ hab.ne (Prod.ext h1eq h2eq)
    convert T.row_strict (i := b.1) h2 hb using 2; exact Subtype.ext (Prod.ext h1eq rfl)

private def prefixDiagram {D : YoungDiagram} (T : StandardYoungTableau D) (m : ℕ) : YoungDiagram :=
  { cells := D.cells.filter fun c ↦ ∃ hc : c ∈ D, (T ⟨c, hc⟩).val < m
    isLowerSet := fun a b hab ha ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢; obtain ⟨haD, _, ham⟩ := ha
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact ⟨haD, haD, ham⟩
      · have hbD : b ∈ D := D.up_left_mem (Prod.le_def.mp hab).1 (Prod.le_def.mp hab).2 haD
        exact ⟨hbD, hbD, lt_trans (standardYoungTableau_lt_of_lt T haD hlt) ham⟩ }

private lemma mem_prefixDiagram_iff {D : YoungDiagram} (T : StandardYoungTableau D) (m : ℕ)
    (c : ℕ × ℕ) : c ∈ prefixDiagram T m ↔ ∃ hc : c ∈ D, (T ⟨c, hc⟩).val < m := by
  change c ∈ (prefixDiagram T m).cells ↔ _; simp [prefixDiagram]

private lemma isAddable_prefixDiagram_symm {D : YoungDiagram} (T : StandardYoungTableau D)
    {m : ℕ} (hm : m < D.card) : (prefixDiagram T m).IsAddable (T.toTableau.symm ⟨m, hm⟩).1 := by
  rw [YoungDiagram.isAddable_def]
  have hval : (T (T.toTableau.symm ⟨m, hm⟩)).val = m := by
    rw [← StandardYoungTableau.toTableau_apply, T.toTableau.apply_symm_apply]
  refine ⟨?_, fun d hd ↦ ?_⟩
  · rw [mem_prefixDiagram_iff]; rintro ⟨hc, hlt⟩
    rw [show (⟨(T.toTableau.symm ⟨m, hm⟩).1, hc⟩ : _) = T.toTableau.symm ⟨m, hm⟩ from rfl] at hlt
    omega
  · rw [mem_prefixDiagram_iff]
    have hmem := (T.toTableau.symm ⟨m, hm⟩).2
    exact ⟨D.up_left_mem (Prod.le_def.mp hd.le).1 (Prod.le_def.mp hd.le).2 hmem,
      lt_of_lt_of_eq (standardYoungTableau_lt_of_lt T hmem hd) hval⟩

private lemma addCell_prefixDiagram_symm {D : YoungDiagram} (T : StandardYoungTableau D)
    {m : ℕ} (hm : m < D.card) :
    (prefixDiagram T m).addCell (T.toTableau.symm ⟨m, hm⟩).1 = prefixDiagram T (m + 1) := by
  refine YoungDiagram.ext_iff.mpr (Finset.ext fun c ↦ ?_)
  change c ∈ (prefixDiagram T m).addCell (T.toTableau.symm ⟨m, hm⟩).1 ↔ c ∈ prefixDiagram T (m + 1)
  rw [(isAddable_prefixDiagram_symm T hm).mem_addCell_iff, mem_prefixDiagram_iff,
    mem_prefixDiagram_iff]
  constructor
  · rintro (⟨hc, hlt⟩ | rfl)
    · exact ⟨hc, Nat.lt_succ_of_lt hlt⟩
    · refine ⟨(T.toTableau.symm ⟨m, hm⟩).2, ?_⟩
      have hval : (T (T.toTableau.symm ⟨m, hm⟩)).val = m := by
        rw [← StandardYoungTableau.toTableau_apply, T.toTableau.apply_symm_apply]
      change (T (T.toTableau.symm ⟨m, hm⟩)).val < m + 1; omega
  · rintro ⟨hc, hlt⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | h
    · exact Or.inl ⟨hc, h⟩
    · refine Or.inr ?_
      have heq : T.toTableau ⟨c, hc⟩ = ⟨m, hm⟩ := by
        ext; simpa [StandardYoungTableau.toTableau_apply] using h
      exact congrArg Subtype.val ((T.toTableau.symm_apply_eq).mpr heq.symm).symm

private lemma even_rowLen_and_pairs_of_cellContent_step {d : ℕ} {lam : (2 * d).Partition}
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam))
    (hstep : ∀ r : Fin d,
      YoungDiagram.cellContent (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm
        ⟨2 * r.1 + 1, by omega⟩)).1 =
      YoungDiagram.cellContent (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm
        ⟨2 * r.1, by omega⟩)).1 + 1) :
    (∀ i : ℕ, 2 ∣ (YoungDiagram.ofPartition lam).rowLen i) ∧
    (∀ r : Fin d, 2 ∣ (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm
        ⟨2 * r.1, by omega⟩)).1.2) := by
  have hcard : (YoungDiagram.ofPartition lam).card = 2 * d := YoungDiagram.card_ofPartition lam
  have hind : ∀ k ≤ d, (∀ i, 2 ∣ (prefixDiagram T (2 * k)).rowLen i) ∧
      (∀ r : Fin d, r.1 < k → 2 ∣ (T.toTableau.symm ⟨2 * r.1, by omega⟩).1.2) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨fun i ↦ ?_, fun r hr ↦ by omega⟩
      have hbot : prefixDiagram T 0 = ⊥ := YoungDiagram.ext_iff.mpr (Finset.ext fun c ↦ by
        change c ∈ prefixDiagram T 0 ↔ c ∈ (⊥ : YoungDiagram); simp [mem_prefixDiagram_iff])
      rw [hbot]; simp
    | succ k ih =>
      intro hk; obtain ⟨heven_k, hpairs_k⟩ := ih (Nat.le_of_succ_le hk)
      let c₂ := (T.toTableau.symm ⟨2 * k, by omega⟩).1
      let c₁ := (T.toTableau.symm ⟨2 * k + 1, by omega⟩).1
      have hc₂ := isAddable_prefixDiagram_symm T (m := 2 * k) (by omega)
      have hD1 := addCell_prefixDiagram_symm T (m := 2 * k) (by omega)
      have hc₁ : ((prefixDiagram T (2 * k)).addCell c₂).IsAddable c₁ := by
        rw [hD1]; exact isAddable_prefixDiagram_symm T (by omega)
      have hdiff : YoungDiagram.cellContent c₁ = YoungDiagram.cellContent c₂ + 1 := by
        simpa [c₁, c₂, show Fin.cast hcard.symm ⟨2 * k + 1, by omega⟩ =
            (⟨2 * k + 1, by omega⟩ : Fin _) by ext; rfl,
          show Fin.cast hcard.symm ⟨2 * k, by omega⟩ = (⟨2 * k, by omega⟩ : Fin _) by ext; rfl]
          using hstep ⟨k, hk⟩
      have hc₁_eq := eq_right_of_isAddable_addCell_cellContent_eq hc₂ hc₁ hdiff
      have hc₂_even : 2 ∣ c₂.2 := by rw [hc₂.snd_eq_rowLen]; exact heven_k c₂.1
      have hD2 : prefixDiagram T (2 * (k + 1)) =
        ((prefixDiagram T (2 * k)).addCell c₂).addCell c₁ :=
        by rw [hD1, show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
           exact (addCell_prefixDiagram_symm T (by omega)).symm
      refine ⟨fun i ↦ ?_, fun r hr ↦ ?_⟩
      · rw [hD2, hc₁.rowLen_addCell, hc₂.rowLen_addCell, hc₁_eq]; dsimp only
        split_ifs
        · obtain ⟨m, hm⟩ := heven_k i; exact ⟨m + 1, by omega⟩
        · exact heven_k i
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact hpairs_k r hlt
        · simpa [c₂, heq] using hc₂_even
  obtain ⟨heven_d, hpairs_d⟩ := hind d le_rfl
  have hfull : prefixDiagram T (2 * d) = YoungDiagram.ofPartition lam :=
    YoungDiagram.ext_iff.mpr (Finset.ext fun c ↦ by
      change c ∈ prefixDiagram T (2 * d) ↔ c ∈ YoungDiagram.ofPartition lam
      rw [mem_prefixDiagram_iff]; exact ⟨fun ⟨hc, _⟩ ↦ hc, fun hc ↦ ⟨hc, by omega⟩⟩)
  rw [hfull] at heven_d
  refine ⟨heven_d, fun r ↦ ?_⟩
  rw [show Fin.cast hcard.symm ⟨2 * r.1, by omega⟩ = (⟨2 * r.1, by omega⟩ : Fin _) by ext; rfl]
  exact hpairs_d r r.2

private lemma asAlgebraHom_pairIdem_of_mem_invariants {d : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin (2 * d))) V) {v : V}
    (hv : v ∈ Representation.invariants (ρ.comp (pairSubgroup d).subtype)) :
    ρ.asAlgebraHom (pairIdem d) v = v := by
  rw [pairIdem_def, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  have hterm (ζ : pairSubgroup d) : ρ.asAlgebraHom (MonoidAlgebra.single ζ.1 (1 : ℂ)) v = v := by
    rw [Representation.asAlgebraHom_single_one]; exact hv ζ
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_pairSubgroup]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (mul_pos (pow_pos (by norm_num) d) (Nat.factorial_pos d)).ne'

private lemma spechtUnitaryRep_asAlgebraHom_jucysMurphy_ofLp {n : ℕ} (lam : n.Partition)
    (k : Fin n) (v : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)))
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (lam.spechtUnitaryRep.asAlgebraHom (Equiv.Perm.jucysMurphy ℂ k) v).ofLp T =
      (YoungDiagram.cellContent (T.toTableau.symm
        (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℂ) * v.ofLp T := by
  have heval (x : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))) :
      x.ofLp T = ⟪EuclideanSpace.single T (1 : ℂ), x⟫_ℂ := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [heval, ← lam.inner_spechtUnitaryRep_asAlgebraHom_jucysMurphy_left k,
    lam.spechtUnitaryRep_asAlgebraHom_jucysMurphy_single T k, inner_smul_left, ← heval]; simp

private lemma spechtUnitaryRep_asAlgebraHom_evenPairJMProd_ofLp {d : ℕ} (lam : (2 * d).Partition)
    (z : ℂ) (v : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam)))
    (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (lam.spechtUnitaryRep.asAlgebraHom (evenPairJMProd d z) v).ofLp T =
      (∏ r : Fin d, (z + (YoungDiagram.cellContent (T.toTableau.symm
        (Fin.cast (YoungDiagram.card_ofPartition lam).symm ⟨2 * r.1, by omega⟩)).1 : ℂ))) *
        v.ofLp T := by
  have hlist : ∀ (L : List (Fin (2 * d)))
      (w : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))),
      (lam.spechtUnitaryRep.asAlgebraHom ((L.map fun k ↦
        z • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) +
          Equiv.Perm.jucysMurphy ℂ k).prod) w).ofLp T =
      (L.map fun k ↦ z + (YoungDiagram.cellContent (T.toTableau.symm
        (Fin.cast (YoungDiagram.card_ofPartition lam).symm k)).1 : ℂ)).prod * w.ofLp T := by
    intro L; induction L with
    | nil => intro w; simp
    | cons k rest ih =>
      intro w
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, map_add, map_smul, map_one,
        LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, WithLp.ofLp_add,
        WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        spechtUnitaryRep_asAlgebraHom_jucysMurphy_ofLp, ih, List.map_cons, List.prod_cons]; ring
  rw [show evenPairJMProd d z = (((List.finRange d).map fun r : Fin d ↦
      (⟨2 * r.1, by omega⟩ : Fin (2 * d))).map fun k ↦
      z • (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) + Equiv.Perm.jucysMurphy ℂ k).prod by
    rw [evenPairJMProd_def, List.map_map]; rfl, hlist, List.map_map]; congr 1

private lemma exists_doubleRowPartition_and_evenPairJMProd_of_invariant {d : ℕ}
    (lam : (2 * d).Partition)
    {v : EuclideanSpace ℂ (StandardYoungTableau (YoungDiagram.ofPartition lam))}
    (hv : v ∈ Representation.invariants (lam.spechtUnitaryRep.comp (pairSubgroup d).subtype))
    (hne : v ≠ 0) :
    ∃ μ : d.Partition, lam = doubleRowPartition μ ∧
      ∀ z : ℂ, lam.spechtUnitaryRep.asAlgebraHom (evenPairJMProd d z) v =
        (∏ c ∈ (YoungDiagram.ofPartition μ).cells, (z + 2 * (c.2 : ℂ) - (c.1 : ℂ))) • v := by
  have hT_step (T : StandardYoungTableau (YoungDiagram.ofPartition lam)) (hTv : v.ofLp T ≠ 0)
      (r : Fin d) :
      YoungDiagram.cellContent (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm
        ⟨2 * r.1 + 1, by omega⟩)).1 =
      YoungDiagram.cellContent (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm
        ⟨2 * r.1, by omega⟩)).1 + 1 := by
    have hjm := congrArg (fun a ↦ lam.spechtUnitaryRep.asAlgebraHom a v)
      (jucysMurphy_odd_mul_pairIdem d r)
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      asAlgebraHom_pairIdem_of_mem_invariants lam.spechtUnitaryRep hv, map_add, map_one,
      LinearMap.add_apply, one_apply_eq_self] at hjm
    have hcoord := congrArg (fun x ↦ x.ofLp T) hjm
    rw [spechtUnitaryRep_asAlgebraHom_jucysMurphy_ofLp, WithLp.ofLp_add, Pi.add_apply,
      spechtUnitaryRep_asAlgebraHom_jucysMurphy_ofLp] at hcoord
    exact Int.cast_injective (by push_cast; apply mul_right_cancel₀ hTv; linear_combination hcoord)
  obtain ⟨T₀, hT₀⟩ : ∃ T, v.ofLp T ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (PiLp.ext hall)
  have heven_row := (even_rowLen_and_pairs_of_cellContent_step T₀ (hT_step T₀ hT₀)).1
  have heven_parts (p : ℕ) (hp : p ∈ lam.parts) : 2 ∣ p := by
    obtain ⟨i, hi, hp_eq⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hp)
    rw [← hp_eq, ← List.getD_eq_getElem _ 0 hi,
      ← YoungDiagram.rowLen_ofPartition]; exact heven_row i
  let μ : d.Partition :=
    { parts := lam.parts.map (· / 2)
      parts_pos := fun {q} hq ↦ by
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
        obtain ⟨k, rfl⟩ := heven_parts p hp; have := lam.parts_pos hp; omega
      parts_sum := by
        have h2 : (lam.parts.map (· / 2)).sum * 2 = 2 * d := by
          rw [← Multiset.sum_map_mul_right, show Multiset.map (fun i ↦ i / 2 * 2) lam.parts =
            lam.parts by conv_rhs => rw [← Multiset.map_id lam.parts]
                         refine Multiset.map_congr rfl fun p hp ↦ ?_
                         obtain ⟨k, rfl⟩ := heven_parts p hp; change (2 * k) / 2 * 2 = 2 * k; omega,
            lam.parts_sum]
        omega }
  have hlam_eq : lam = doubleRowPartition μ := by
    apply Nat.Partition.ext; simp only [doubleRowPartition_def, μ, Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id lam.parts]
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    obtain ⟨k, rfl⟩ := heven_parts p hp; change 2 * k = 2 * ((2 * k) / 2); omega
  refine ⟨μ, hlam_eq, fun z ↦ PiLp.ext fun T ↦ ?_⟩
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    spechtUnitaryRep_asAlgebraHom_evenPairJMProd_ofLp]
  by_cases hTv : v.ofLp T = 0
  · simp [hTv]
  · congr 1
    have hpairs := (even_rowLen_and_pairs_of_cellContent_step T (hT_step T hTv)).2
    let f : Fin d → (YoungDiagram.ofPartition μ).cells := fun r ↦
      let c := (T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm
        ⟨2 * r.1, by omega⟩)).1
      ⟨(c.1, c.2 / 2), (mem_ofPartition_doubleRowPartition_iff μ c).mp
        (hlam_eq ▸ (T.toTableau.symm _).2)⟩
    have hf_inj : Function.Injective f := fun r₁ r₂ hEq ↦ by
      have h1 := congrArg (fun x : (YoungDiagram.ofPartition μ).cells ↦ x.1.1) hEq
      have h2 := congrArg (fun x : (YoungDiagram.ofPartition μ).cells ↦ x.1.2) hEq
      dsimp only [f] at h1 h2; obtain ⟨k₁, hk₁⟩ := hpairs r₁; obtain ⟨k₂, hk₂⟩ := hpairs r₂
      have hc_eq : T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm
          ⟨2 * r₁.1, by omega⟩) =
        T.toTableau.symm (Fin.cast (YoungDiagram.card_ofPartition lam).symm ⟨2 * r₂.1, by omega⟩) :=
        Subtype.ext (Prod.ext h1 (by omega))
      have hval := congrArg Fin.val (T.toTableau.symm.injective hc_eq)
      simp only [Fin.val_cast] at hval; exact Fin.ext (by omega)
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_fin,
        Fintype.card_coe]; exact (YoungDiagram.card_ofPartition μ).symm⟩
    rw [← Finset.prod_coe_sort (YoungDiagram.ofPartition μ).cells]
    refine Fintype.prod_bijective f hf_bij _ _ fun r ↦ ?_
    obtain ⟨k, hk⟩ := hpairs r
    simp only [f, YoungDiagram.cellContent_def, hk, show 2 * k / 2 = k by omega]; push_cast; ring

end EvenRowEigenvalue

/-! ### 5. Gram operator, diagonalization, and Hanlon–Wales determinant -/

section MainTheorem

private noncomputable def pairCosetDist {d : ℕ}
    (q₁ q₂ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) : ℕ :=
  pairCosetCompCount (q₁.out⁻¹ * q₂.out)

private lemma pairCosetDist_mk {d : ℕ} (σ τ : Equiv.Perm (Fin (2 * d))) :
    pairCosetDist (⟦σ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) ⟦τ⟧ =
      pairCosetCompCount (σ⁻¹ * τ) := by
  have h1 : (⟦σ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d).out⁻¹ * σ ∈ pairSubgroup d :=
    QuotientGroup.eq.mp (Quotient.out_eq _)
  have h2 : τ⁻¹ * (⟦τ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d).out ∈ pairSubgroup d :=
    QuotientGroup.eq.mp (Quotient.out_eq _).symm
  dsimp only [pairCosetDist]
  rw [show (⟦σ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d).out⁻¹ *
      (⟦τ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d).out =
      ((⟦σ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d).out⁻¹ * σ) * (σ⁻¹ * τ) *
        (τ⁻¹ * (⟦τ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d).out) by group,
    pairCosetCompCount_mul_mem h1 h2]

private noncomputable def pairGramOp (d : ℕ) (z : ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) →ₗ[ℂ]
      MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) :=
  (MonoidAlgebra.basis (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) ℂ).constr ℂ fun q ↦
    ∑ q' : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d,
      z ^ pairCosetDist q q' • MonoidAlgebra.single q' (1 : ℂ)

private lemma pairGramOp_single (d : ℕ) (z : ℂ)
    (q : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) :
    pairGramOp d z (MonoidAlgebra.single q (1 : ℂ)) =
      ∑ q' : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d,
        z ^ pairCosetDist q q' • MonoidAlgebra.single q' (1 : ℂ) :=
  (MonoidAlgebra.basis (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) ℂ).constr_basis ℂ _ q

private lemma pairGramOp_comm_ofMulAction (d : ℕ) (z : ℂ) (g : Equiv.Perm (Fin (2 * d))) :
    Representation.ofMulAction ℂ (Equiv.Perm (Fin (2 * d)))
        (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) g ∘ₗ pairGramOp d z =
      pairGramOp d z ∘ₗ Representation.ofMulAction ℂ (Equiv.Perm (Fin (2 * d)))
        (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) g := by
  refine (MonoidAlgebra.basis (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) ℂ).ext fun q ↦ ?_
  change (Representation.ofMulAction ℂ _ _ g) (pairGramOp d z (MonoidAlgebra.single q 1)) =
    pairGramOp d z ((Representation.ofMulAction ℂ _ _ g) (MonoidAlgebra.single q 1))
  induction q using Quotient.inductionOn with
  | h σ =>
    have hact : Representation.ofMulAction ℂ (Equiv.Perm (Fin (2 * d)))
        (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) g
        (MonoidAlgebra.single (⟦σ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) (1 : ℂ)) =
        MonoidAlgebra.single (⟦g * σ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) (1 : ℂ) := by
      rw [Representation.ofMulAction_single]; rfl
    rw [hact, pairGramOp_single, pairGramOp_single, map_sum]
    refine Finset.sum_equiv (MulAction.toPerm g) (fun _ ↦ by simp) fun q' _ ↦ ?_
    induction q' using Quotient.inductionOn with
    | h τ =>
      rw [map_smul, Representation.ofMulAction_single, show pairCosetDist
        (⟦σ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) ⟦τ⟧ =
        pairCosetDist (⟦g * σ⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) ⟦g * τ⟧ by
          rw [pairCosetDist_mk, pairCosetDist_mk]; congr 1; group]; rfl

private lemma pairGramOp_comm_asAlgebraHom (d : ℕ) (z : ℂ)
    (a : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) :
    (Representation.ofMulAction ℂ (Equiv.Perm (Fin (2 * d)))
        (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d)).asAlgebraHom a ∘ₗ pairGramOp d z =
      pairGramOp d z ∘ₗ (Representation.ofMulAction ℂ (Equiv.Perm (Fin (2 * d)))
        (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d)).asAlgebraHom a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
    exact pairGramOp_comm_ofMulAction d z g
  | add _ _ ih1 ih2 => rw [map_add, LinearMap.add_comp, LinearMap.comp_add, ih1, ih2]
  | smul _ _ ih => rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, ih]

private lemma intertwining_pairGramOp_single_one {d : ℕ} (z : ℂ) (lam : (2 * d).Partition)
    (v : Representation.invariants (lam.spechtUnitaryRep.comp (pairSubgroup d).subtype)) :
    let ψ := (intertwiningMapOfMulActionQuotientEquivInvariants (pairSubgroup d)
      lam.spechtUnitaryRep).symm v
    ψ (pairGramOp d z
      (MonoidAlgebra.single (⟦1⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) 1)) =
      lam.spechtUnitaryRep.asAlgebraHom (pairOrthoSum d z) v.1 := by
  intro ψ; rw [pairGramOp_single, map_sum]
  have hlhs (q' : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) :
      ψ (z ^ pairCosetDist (⟦1⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) q' •
        MonoidAlgebra.single q' (1 : ℂ)) =
      z ^ pairCosetCompCount q'.out • lam.spechtUnitaryRep q'.out v.1 := by
    rw [map_smul]
    conv_lhs => rw [(Quotient.out_eq q').symm]
    rw [pairCosetDist_mk, inv_one, one_mul]; congr 1
    exact intertwiningMapOfMulActionQuotientEquivInvariants_symm_single (pairSubgroup d)
      lam.spechtUnitaryRep v q'.out
  simp_rw [hlhs]; rw [pairOrthoSum_def, map_smul, LinearMap.smul_apply, map_sum,
    LinearMap.sum_apply]
  let e : (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) × pairSubgroup d ≃
      Equiv.Perm (Fin (2 * d)) :=
    { toFun := fun p ↦ p.1.out * p.2.1
      invFun := fun π ↦ (⟦π⟧, ⟨(⟦π⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d).out⁻¹ * π,
        QuotientGroup.eq.mp (Quotient.out_eq (⟦π⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d))⟩)
      left_inv := fun ⟨q, ζ⟩ ↦ by
        have hmk : (⟦q.out * ζ.1⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) = q :=
          (QuotientGroup.eq.mpr (by simp [inv_mem ζ.2])).trans (Quotient.out_eq q)
        ext
        · exact hmk
        · simp [hmk]
      right_inv := fun π ↦ by simp }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hinner (q' : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) :
      ∑ ζ : pairSubgroup d, lam.spechtUnitaryRep.asAlgebraHom
          (z ^ pairCosetCompCount (q'.out * ζ.1) • MonoidAlgebra.single (q'.out * ζ.1) (1 : ℂ))
          v.1 =
      ((2 ^ d * d.factorial : ℕ) : ℂ) •
        (z ^ pairCosetCompCount q'.out • lam.spechtUnitaryRep q'.out v.1) := by
    have hterm (ζ : pairSubgroup d) :
        lam.spechtUnitaryRep.asAlgebraHom
          (z ^ pairCosetCompCount (q'.out * ζ.1) • MonoidAlgebra.single (q'.out * ζ.1) (1 : ℂ))
          v.1 = z ^ pairCosetCompCount q'.out • lam.spechtUnitaryRep q'.out v.1 := by
      have hvζ : lam.spechtUnitaryRep ζ.1 v.1 = v.1 := v.2 ζ
      rw [map_smul, LinearMap.smul_apply, Representation.asAlgebraHom_single_one,
        show pairCosetCompCount (q'.out * ζ.1) = pairCosetCompCount q'.out by
          simpa using pairCosetCompCount_mul_mem (one_mem (pairSubgroup d)) ζ.2 q'.out,
        map_mul, mul_apply_eq_comp, hvζ]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_pairSubgroup]
    exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  dsimp only [e, Equiv.coe_fn_mk]
  rw [Finset.sum_congr rfl fun q' _ ↦ hinner q', ← Finset.smul_sum, smul_smul, inv_mul_cancel₀,
    one_smul]
  exact Nat.cast_ne_zero.mpr (mul_pos (pow_pos (by norm_num) d) (Nat.factorial_pos d)).ne'

private def invariantsEquivOfEquiv {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (H : Subgroup G) (e : Representation.Equiv ρ σ) :
    Representation.invariants (ρ.comp H.subtype) ≃ₗ[ℂ]
      Representation.invariants (σ.comp H.subtype) where
  toFun x := ⟨e x.1, fun ζ ↦ (LinearMap.congr_fun (e.isIntertwining' ζ.1) x.1).symm.trans
    (congrArg e (x.2 ζ))⟩
  invFun y := ⟨e.symm y.1, fun ζ ↦ (LinearMap.congr_fun (e.symm.isIntertwining' ζ.1) y.1).symm.trans
    (congrArg e.symm (y.2 ζ))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (e.map_smul c x.1)

private lemma spechtMult_ofMulAction_pairSubgroup {d : ℕ} (lam : (2 * d).Partition) :
    spechtMult (Representation.ofMulAction ℂ (Equiv.Perm (Fin (2 * d)))
        (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d)) lam =
      if ∃ μ : d.Partition, lam = doubleRowPartition μ then 1 else 0 := by
  have _ : NeZero ((2 * d).factorial : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos (2 * d)).ne'⟩
  rw [← finrank_invariants_spechtModule_eq_spechtMult_ofMulAction ℂ lam (pairSubgroup d)]
  have hle := finrank_invariants_spechtModule_le_one lam
  split_ifs with h
  · obtain ⟨μ, rfl⟩ := h; have hge := one_le_finrank_invariants_doubleRowPartition μ; omega
  · by_contra hne0
    obtain ⟨e⟩ := nonempty_equiv_spechtModule_spechtUnitaryRep lam
    have hposU : 0 < Module.finrank ℂ (Representation.invariants
        (lam.spechtUnitaryRep.comp (pairSubgroup d).subtype)) := by
      rw [← (invariantsEquivOfEquiv (pairSubgroup d) e).finrank_eq]; exact Nat.pos_of_ne_zero hne0
    have _ : Nontrivial (Representation.invariants
        (lam.spechtUnitaryRep.comp (pairSubgroup d).subtype)) :=
      Module.nontrivial_of_finrank_pos hposU
    obtain ⟨v, hv⟩ := exists_ne (0 : Representation.invariants
      (lam.spechtUnitaryRep.comp (pairSubgroup d).subtype))
    obtain ⟨μ, hμ, _⟩ := exists_doubleRowPartition_and_evenPairJMProd_of_invariant lam v.2
      (fun h0 ↦ hv (Subtype.ext h0))
    exact h ⟨μ, hμ⟩

private lemma pairGramOp_on_isotypic_doubleRowPartition (d : ℕ) (z : ℂ) (μ : d.Partition) :
    ∀ x ∈ (spechtIsotypicComponent
      (Representation.ofMulAction ℂ (Equiv.Perm (Fin (2 * d)))
        (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d)) (doubleRowPartition μ)).toSubmodule,
      pairGramOp d z x =
        (∏ c ∈ (YoungDiagram.ofPartition μ).cells, (z + 2 * (c.2 : ℂ) - (c.1 : ℂ))) • x := by
  let ρ := Representation.ofMulAction ℂ (Equiv.Perm (Fin (2 * d)))
    (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d)
  let lam := doubleRowPartition μ
  have _ : NeZero ((2 * d).factorial : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos (2 * d)).ne'⟩
  have hmult : spechtMult ρ lam = 1 := by rw [spechtMult_ofMulAction_pairSubgroup]; simp [lam]
  obtain ⟨S, hS_int, hS_eq⟩ := exists_isInternal_spechtIsotypicComponent_copies ρ lam
  have hS0_top : (S ⟨0, by omega⟩).toSubmodule = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, rfl⟩ := hS_int.2 x
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum,
      Finset.sum_subset (f := fun i : Fin (spechtMult ρ lam) ↦ ((y i : (S i).toSubmodule) :
        (spechtIsotypicComponent ρ lam).toSubmodule)) (Finset.subset_univ y.support)
        (fun i _ hi ↦ by rw [DFinsupp.notMem_support_iff.mp hi, Submodule.coe_zero]),
      Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi ↦ absurd (Fin.ext (by omega)) hi)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact (y ⟨0, by omega⟩).2
  obtain ⟨_, ⟨e0⟩⟩ := hS_eq ⟨0, by omega⟩
  let eTop : (spechtIsotypicComponent ρ lam).toRepresentation.Equiv
      (spechtModule (R := ℂ) lam).ρ :=
    { toLinearEquiv :=
        (LinearEquiv.ofTop (S ⟨0, by omega⟩).toSubmodule hS0_top).symm.trans e0.toLinearEquiv
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦
        LinearMap.congr_fun (e0.isIntertwining' g) ((LinearEquiv.ofTop _ hS0_top).symm x) }
  have hinv_T : ∀ x ∈ (spechtIsotypicComponent ρ lam).toSubmodule,
      pairGramOp d z x ∈ (spechtIsotypicComponent ρ lam).toSubmodule := fun x hx ↦ by
    rw [Subrepresentation.mem_toSubmodule, mem_spechtIsotypicComponent_iff] at hx ⊢
    have hcomm := congrArg (fun f : Module.End ℂ _ ↦ f x)
      (pairGramOp_comm_asAlgebraHom d z (spechtBlockIdempotent ℂ lam))
    dsimp only [LinearMap.comp_apply] at hcomm; rw [hcomm, hx]
  let Tiso : Representation.IntertwiningMap (spechtIsotypicComponent ρ lam).toRepresentation
      (spechtIsotypicComponent ρ lam).toRepresentation :=
    { toLinearMap := (pairGramOp d z).restrict hinv_T
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ Subtype.ext
        (congrArg (fun f : Module.End ℂ _ ↦ f x.1) (pairGramOp_comm_ofMulAction d z g)).symm }
  let Tspecht : Representation.IntertwiningMap (spechtModule (R := ℂ) lam).ρ
      (spechtModule (R := ℂ) lam).ρ :=
    { toLinearMap := eTop.toLinearEquiv.toLinearMap ∘ₗ Tiso.toLinearMap ∘ₗ
        eTop.symm.toLinearEquiv.toLinearMap
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
        have h1 : eTop.symm ((spechtModule (R := ℂ) lam).ρ g x) =
            (spechtIsotypicComponent ρ lam).toRepresentation g (eTop.symm x) :=
          LinearMap.congr_fun (eTop.symm.isIntertwining' g) x
        have h2 : Tiso ((spechtIsotypicComponent ρ lam).toRepresentation g (eTop.symm x)) =
            (spechtIsotypicComponent ρ lam).toRepresentation g (Tiso (eTop.symm x)) :=
          LinearMap.congr_fun (Tiso.isIntertwining' g) (eTop.symm x)
        have h3 : eTop ((spechtIsotypicComponent ρ lam).toRepresentation g (Tiso (eTop.symm x))) =
            (spechtModule (R := ℂ) lam).ρ g (eTop (Tiso (eTop.symm x))) :=
          LinearMap.congr_fun (eTop.isIntertwining' g) (Tiso (eTop.symm x))
        change eTop (Tiso (eTop.symm ((spechtModule (R := ℂ) lam).ρ g x))) =
          (spechtModule (R := ℂ) lam).ρ g (eTop (Tiso (eTop.symm x)))
        rw [h1, h2, h3] }
  obtain ⟨c, hc⟩ := (algebraMap_intertwiningMap_spechtModule_bijective_of_neZero_factorial ℂ lam).2
    Tspecht
  have hT_scalar : ∀ x ∈ (spechtIsotypicComponent ρ lam).toSubmodule, pairGramOp d z x = c • x :=
    fun x hx ↦ by
      have h1 := congrArg (fun f : Representation.IntertwiningMap _ _ ↦ f (eTop ⟨x, hx⟩)) hc
      have hL : Tspecht (eTop ⟨x, hx⟩) = eTop (Tiso ⟨x, hx⟩) := by
        change eTop (Tiso (eTop.symm (eTop ⟨x, hx⟩))) = _; rw [eTop.symm_apply_apply]
      have hR : (algebraMap ℂ (Representation.IntertwiningMap (spechtModule (R := ℂ) lam).ρ
          (spechtModule (R := ℂ) lam).ρ) c) (eTop ⟨x, hx⟩) = c • eTop ⟨x, hx⟩ := by
        rw [Algebra.algebraMap_eq_smul_one]; rfl
      exact congrArg Subtype.val (eTop.toLinearEquiv.injective
        ((hL.symm.trans (h1.symm.trans hR)).trans (map_smul eTop.toLinearEquiv c _).symm))
  have hc_eq : c = ∏ cell ∈ (YoungDiagram.ofPartition μ).cells,
      (z + 2 * (cell.2 : ℂ) - (cell.1 : ℂ)) := by
    obtain ⟨eU⟩ := nonempty_equiv_spechtModule_spechtUnitaryRep lam
    have hposU : 0 < Module.finrank ℂ (Representation.invariants
        (lam.spechtUnitaryRep.comp (pairSubgroup d).subtype)) := by
      rw [← (invariantsEquivOfEquiv (pairSubgroup d) eU).finrank_eq]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_finrank_invariants_doubleRowPartition μ)
    have _ : Nontrivial (Representation.invariants
        (lam.spechtUnitaryRep.comp (pairSubgroup d).subtype)) :=
      Module.nontrivial_of_finrank_pos hposU
    obtain ⟨v, hv⟩ := exists_ne (0 : Representation.invariants
      (lam.spechtUnitaryRep.comp (pairSubgroup d).subtype))
    have hvne : v.1 ≠ 0 := fun h0 ↦ hv (Subtype.ext h0)
    obtain ⟨μ', hμ', heig⟩ := exists_doubleRowPartition_and_evenPairJMProd_of_invariant lam v.2 hvne
    obtain rfl : μ = μ' := doubleRowPartition_injective hμ'
    let ψ := (intertwiningMapOfMulActionQuotientEquivInvariants (pairSubgroup d)
      lam.spechtUnitaryRep).symm v
    have hψ_alg (a : MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)))) (y) :
        ψ (ρ.asAlgebraHom a y) = lam.spechtUnitaryRep.asAlgebraHom a (ψ y) := by
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one,
          Representation.asAlgebraHom_single_one]
        exact LinearMap.congr_fun (ψ.isIntertwining' g) y
      | add _ _ ih1 ih2 => simp only [map_add, LinearMap.add_apply, ih1, ih2]
      | smul _ _ ih => simp only [map_smul, LinearMap.smul_apply, ih]
    have hidemU : lam.spechtUnitaryRep.asAlgebraHom (spechtBlockIdempotent ℂ lam) = LinearMap.id :=
      LinearMap.ext fun y ↦ eU.symm.toLinearEquiv.injective (by
        change eU.symm (lam.spechtUnitaryRep.asAlgebraHom (spechtBlockIdempotent ℂ lam) y) =
          eU.symm y
        rw [equiv_map_asAlgebraHom eU.symm, asAlgebraHom_spechtBlockIdempotent_spechtModule_self]
        rfl)
    let e1 := MonoidAlgebra.single (⟦1⟧ : Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) (1 : ℂ)
    have hψ_e1 : ψ e1 = v.1 := by
      have h := intertwiningMapOfMulActionQuotientEquivInvariants_symm_single
        (pairSubgroup d) lam.spechtUnitaryRep v 1
      rwa [map_one, one_apply_eq_self] at h
    have h1 : ψ (pairGramOp d z e1) = c • v.1 := by
      have hcomm := congrArg (fun f : Module.End ℂ _ ↦ f e1)
        (pairGramOp_comm_asAlgebraHom d z (spechtBlockIdempotent ℂ lam))
      dsimp only [LinearMap.comp_apply] at hcomm
      have hstep1 : ψ (pairGramOp d z e1) =
          lam.spechtUnitaryRep.asAlgebraHom (spechtBlockIdempotent ℂ lam)
            (ψ (pairGramOp d z e1)) := by rw [hidemU]; rfl
      rw [hstep1, ← hψ_alg, hcomm,
        hT_scalar _ (by rw [spechtIsotypicComponent_toSubmodule]; exact ⟨e1, rfl⟩),
        map_smul, hψ_alg, hidemU, LinearMap.id_apply, hψ_e1]
    have h2 : ψ (pairGramOp d z e1) = (∏ cell ∈ (YoungDiagram.ofPartition μ).cells,
          (z + 2 * (cell.2 : ℂ) - (cell.1 : ℂ))) • v.1 := by
      rw [intertwining_pairGramOp_single_one z lam v, pairOrthoSum_eq_evenPairJMProd_mul_pairIdem,
        map_mul, mul_apply_eq_comp,
        asAlgebraHom_pairIdem_of_mem_invariants lam.spechtUnitaryRep v.2, heig z]
    exact smul_left_injective ℂ hvne (h1.symm.trans h2)
  rw [← hc_eq]; exact hT_scalar

private lemma det_pairGramOp (d : ℕ) (z : ℂ) :
    LinearMap.det (pairGramOp d z) =
      ∏ μ : d.Partition,
        (∏ c ∈ (YoungDiagram.ofPartition μ).cells, (z + 2 * (c.2 : ℂ) - (c.1 : ℂ))) ^
          (TauCeti.standardCount (YoungDiagram.ofPartition (doubleRowPartition μ))) := by
  let ρ := Representation.ofMulAction ℂ (Equiv.Perm (Fin (2 * d)))
    (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d)
  let M : (2 * d).Partition → Submodule ℂ
      (MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d)) :=
    fun lam ↦ (spechtIsotypicComponent ρ lam).toSubmodule
  have _ : NeZero ((2 * d).factorial : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos (2 * d)).ne'⟩
  let e : (∀ lam : (2 * d).Partition, M lam) ≃ₗ[ℂ]
      MonoidAlgebra ℂ (Equiv.Perm (Fin (2 * d)) ⧸ pairSubgroup d) :=
    (DirectSum.linearEquivFunOnFintype ℂ (2 * d).Partition (fun lam ↦ M lam)).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap M) (isInternal_spechtIsotypicComponent ρ))
  let bM : ∀ lam : (2 * d).Partition, Module.Basis (Fin (Module.finrank ℂ (M lam))) ℂ (M lam) :=
    fun lam ↦ Module.finBasis ℂ (M lam)
  let B := (Pi.basis bM).map e
  classical
  let sc : (2 * d).Partition → ℂ := fun lam ↦
    if h : ∃ μ : d.Partition, lam = doubleRowPartition μ then
      ∏ c ∈ (YoungDiagram.ofPartition h.choose).cells, (z + 2 * (c.2 : ℂ) - (c.1 : ℂ)) else 1
  have hsc_double (μ : d.Partition) : sc (doubleRowPartition μ) =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (z + 2 * (c.2 : ℂ) - (c.1 : ℂ)) := by
    dsimp only [sc]; split_ifs with h
    · rw [(doubleRowPartition_injective h.choose_spec).symm]
    · exact absurd ⟨μ, rfl⟩ h
  have hB_eig (i : Σ lam : (2 * d).Partition, Fin (Module.finrank ℂ (M lam))) :
      pairGramOp d z (B i) = sc i.1 • B i := by
    rcases i with ⟨lam, k⟩
    have hpos : 0 < Module.finrank ℂ (M lam) :=
      Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ k)
    have hex : ∃ μ : d.Partition, lam = doubleRowPartition μ := by
      by_contra hno
      have hdim := finrank_spechtIsotypicComponent ρ lam
      rw [spechtMult_ofMulAction_pairSubgroup, ite_eq_right_iff.mpr fun h ↦ absurd h hno,
        zero_mul] at hdim
      exact hpos.ne' hdim
    obtain ⟨μ, rfl⟩ := hex
    have hB_eq : B ⟨doubleRowPartition μ, k⟩ = ((bM (doubleRowPartition μ) k : M _) : _) := by
      simp only [B, Module.Basis.map_apply, Pi.basis_apply, e, LinearEquiv.trans_apply,
        DirectSum.linearEquivFunOnFintype_symm_single]
      exact DirectSum.coeLinearMap_of M (doubleRowPartition μ) (bM _ k)
    rw [hB_eq, hsc_double]
    exact pairGramOp_on_isotypic_doubleRowPartition d z μ _ (bM (doubleRowPartition μ) k).2
  have hmat : LinearMap.toMatrix B B (pairGramOp d z) = Matrix.diagonal (fun i ↦ sc i.1) := by
    ext j i
    rw [LinearMap.toMatrix_apply, hB_eig i, map_smul, B.repr_self, Matrix.diagonal_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← LinearMap.det_toMatrix B, hmat, Matrix.det_diagonal, Fintype.prod_sigma]
  simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdim_other (lam : (2 * d).Partition) (hnot : lam ∉ Finset.univ.image doubleRowPartition) :
      Module.finrank ℂ (M lam) = 0 := by
    change Module.finrank ℂ (spechtIsotypicComponent ρ lam).toSubmodule = 0
    rw [finrank_spechtIsotypicComponent, spechtMult_ofMulAction_pairSubgroup,
      ite_eq_right_iff.mpr fun h ↦ absurd h fun ⟨μ, hμ⟩ ↦
        hnot (Finset.mem_image.mpr ⟨μ, Finset.mem_univ μ, hμ.symm⟩), zero_mul]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image doubleRowPartition))
    (fun lam _ hnot ↦ by rw [hdim_other lam hnot, pow_zero]),
    Finset.prod_image (fun _ _ _ _ h ↦ doubleRowPartition_injective h)]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [hsc_double]; congr 1
  change Module.finrank ℂ (spechtIsotypicComponent ρ (doubleRowPartition μ)).toSubmodule = _
  rw [finrank_spechtIsotypicComponent, spechtMult_ofMulAction_pairSubgroup,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨μ, rfl⟩ h, one_mul,
    finrank_spechtModule_eq_rat ℂ (doubleRowPartition μ), TauCeti.finrank_spechtModule]

/-- **Hanlon–Wales orthogonal content Gram determinant on pair partitions**:
for every $l, N \in \mathbb{N}$, the determinant of the join-Gram matrix
$(N^{|P \vee Q|})_{P, Q \in \mathcal{P}_2(2l)}$ over $\mathbb{Z}$ equals
$$\prod_{\mu \vdash l} \left(\prod_{(i,j) \in \mu} (N + 2j - i)\right)^{f^{2\mu}},$$
where $2\mu$ doubles every part of $\mu$ and $f^{2\mu}$ is the number of standard Young tableaux
of shape $2\mu$. -/
theorem det_gramMatrixSubfamily_pairingFinset_even_int (l N : ℕ) :
    (gramMatrixSubfamily ℤ N (pairingFinset (2 * l))).det =
      ∏ μ : l.Partition,
        (∏ c ∈ (YoungDiagram.ofPartition μ).cells,
          ((N : ℤ) + 2 * (c.2 : ℤ) - (c.1 : ℤ))) ^
          (TauCeti.standardCount (YoungDiagram.ofPartition (doubleRowPartition μ))) := by
  apply Int.cast_injective (α := ℂ)
  change (Int.castRingHom ℂ) (gramMatrixSubfamily ℤ N (pairingFinset (2 * l))).det = _
  rw [RingHom.map_det (Int.castRingHom ℂ), show ((∏ μ : l.Partition,
        (∏ c ∈ (YoungDiagram.ofPartition μ).cells, ((N : ℤ) + 2 * (c.2 : ℤ) - (c.1 : ℤ))) ^
          (TauCeti.standardCount (YoungDiagram.ofPartition (doubleRowPartition μ))) : ℤ) : ℂ) =
      ∏ μ : l.Partition, (∏ c ∈ (YoungDiagram.ofPartition μ).cells,
        ((N : ℂ) + 2 * (c.2 : ℂ) - (c.1 : ℂ))) ^
        (TauCeti.standardCount (YoungDiagram.ofPartition (doubleRowPartition μ))) by
    push_cast; rfl, ← det_pairGramOp l (N : ℂ)]
  let bQ := MonoidAlgebra.basis (Equiv.Perm (Fin (2 * l)) ⧸ pairSubgroup l) ℂ
  rw [← LinearMap.det_toMatrix bQ, ← Matrix.det_transpose,
    ← Matrix.det_reindex_self (quotientPairEquiv l)]
  congr 1; ext p₁ p₂
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
    gramMatrixSubfamily_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    LinearMap.toMatrix_apply]
  rw [show bQ ((quotientPairEquiv l).symm p₂) =
      MonoidAlgebra.single ((quotientPairEquiv l).symm p₂) (1 : ℂ) from rfl,
    pairGramOp_single, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single ((quotientPairEquiv l).symm p₁)]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    change _ = (N : ℂ) ^ _ * (bQ.repr (bQ ((quotientPairEquiv l).symm p₁)))
      ((quotientPairEquiv l).symm p₁)
    rw [bQ.repr_self, Finsupp.single_eq_same, mul_one]
    have hsup := card_parts_sup_quotientPairEquiv
      ((quotientPairEquiv l).symm p₂).out ((quotientPairEquiv l).symm p₁).out
    have hq1 : ((((quotientPairEquiv l).symm p₁).out :
        Equiv.Perm (Fin (2 * l)) ⧸ pairSubgroup l)) = (quotientPairEquiv l).symm p₁ :=
      Quotient.out_eq _
    have hq2 : ((((quotientPairEquiv l).symm p₂).out :
        Equiv.Perm (Fin (2 * l)) ⧸ pairSubgroup l)) = (quotientPairEquiv l).symm p₂ :=
      Quotient.out_eq _
    rw [hq1, hq2, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hsup
    rw [show pairCosetDist ((quotientPairEquiv l).symm p₂) ((quotientPairEquiv l).symm p₁) =
      (p₂.1 ⊔ p₁.1).parts.card from hsup.symm]; push_cast; rfl
  · intro q' _ hne
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    change (N : ℂ) ^ _ * (bQ.repr (bQ q')) ((quotientPairEquiv l).symm p₁) = 0
    rw [bQ.repr_self, Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end MainTheorem

end PaperLib.Finpartition
