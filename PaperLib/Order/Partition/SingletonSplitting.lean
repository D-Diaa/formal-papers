/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.Interval
public import PaperLib.Order.Partition.Pairing
public import PaperLib.Order.Partition.RotaCumulant
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

import PaperLib.Order.Partition.Mobius
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Easy Partition Subfamilies and Householder Singleton-Splitting Gram Factorizations

Canonical finite partition subfamilies (`P_2(k)`, `P_12(k)`, `NC(k)`, `NC_2(k)`, `NC_12(k)`, and
`NC_even(k)`), signed block-excess sums `blockExcessSum`, and the Householder unitriangular
singleton-splitting Gram determinant reductions `P_12(k) → P_2(2l)` and `NC_12(k) → NC_2(2l)`:

1. **Easy partition subfamilies and block-excess sums**: `Finpartition.pairingFinset`,
   `Finpartition.pairOrSingletonFinset`, `Finpartition.ncFinset`, `Finpartition.ncPairingFinset`,
   `Finpartition.ncPairOrSingletonFinset`, `Finpartition.ncEvenFinset`, and
   `Finpartition.blockExcessSum`.
2. **Householder singleton-splitting Gram determinant reduction**: rotating the Kronecker indicator
   vectors of any downward-closed pair-or-singleton family by a symmetric Householder reflection
   isolating the diagonal all-ones vector establishes
   `det G_{P_12(k), m + 1} = (m + 1) ^ a_k * ∏ l ∈ Icc 1 (k / 2), (det G_{P_2(2l), m}) ^ C(k, 2l)`
   and the identical reduction `NC_12(k) → NC_2(2l)` over any commutative ring `R`.

## Main declarations

* `Finpartition.pairingFinset`, `Finpartition.pairOrSingletonFinset`, `Finpartition.ncFinset`,
  `Finpartition.ncPairingFinset`, `Finpartition.ncPairOrSingletonFinset`,
  `Finpartition.ncEvenFinset`, `Finpartition.blockExcessSum`,
  `Finpartition.le_two_mul_card_parts_of_mem_pairOrSingletonFinset`: easy partition subfamilies and
  block-excess bounds.
* `Finpartition.det_gramMatrixSubfamily_pairOrSingleton_succ`,
  `Finpartition.det_gramMatrixSubfamily_ncPairOrSingleton_succ`: Householder singleton-splitting
  Gram determinant reductions `P_12(k) → P_2(2l)` and `NC_12(k) → NC_2(2l)`.
-/

public section

open Finset

namespace Finpartition

section Subfamilies

/-- Finset `P_2(k)` of pair partitions of `univ : Finset (Fin k)`. -/
def pairingFinset (k : ℕ) : Finset (Finpartition (univ : Finset (Fin k))) :=
  univ.filter fun P ↦ P.IsPairing

@[simp, grind =]
theorem mem_pairingFinset_iff {k : ℕ} {P : Finpartition (univ : Finset (Fin k))} :
    P ∈ pairingFinset k ↔ P.IsPairing := by
  simp [pairingFinset]

/-- Finset `P_12(k)` of partitions of `univ : Finset (Fin k)` into blocks of size `1` or `2`. -/
def pairOrSingletonFinset (k : ℕ) : Finset (Finpartition (univ : Finset (Fin k))) :=
  univ.filter fun P ↦ ∀ B ∈ P.parts, #B ≤ 2

@[simp, grind =]
theorem mem_pairOrSingletonFinset_iff {k : ℕ} {P : Finpartition (univ : Finset (Fin k))} :
    P ∈ pairOrSingletonFinset k ↔ ∀ B ∈ P.parts, #B ≤ 2 := by
  simp [pairOrSingletonFinset]

/-- Finset `NC(k)` of noncrossing partitions of `univ : Finset (Fin k)`. -/
def ncFinset (k : ℕ) : Finset (Finpartition (univ : Finset (Fin k))) :=
  univ.filter fun P ↦ P.IsNoncrossing

@[simp, grind =]
theorem mem_ncFinset_iff {k : ℕ} {P : Finpartition (univ : Finset (Fin k))} :
    P ∈ ncFinset k ↔ P.IsNoncrossing := by
  simp [ncFinset]

/-- Finset `NC_2(k)` of noncrossing pair partitions of `univ : Finset (Fin k)`. -/
def ncPairingFinset (k : ℕ) : Finset (Finpartition (univ : Finset (Fin k))) :=
  univ.filter fun P ↦ P.IsNoncrossing ∧ P.IsPairing

@[simp, grind =]
theorem mem_ncPairingFinset_iff {k : ℕ} {P : Finpartition (univ : Finset (Fin k))} :
    P ∈ ncPairingFinset k ↔ P.IsNoncrossing ∧ P.IsPairing := by
  simp [ncPairingFinset]

/-- Finset `NC_12(k)` of noncrossing pair-or-singleton partitions of `univ : Finset (Fin k)`. -/
def ncPairOrSingletonFinset (k : ℕ) : Finset (Finpartition (univ : Finset (Fin k))) :=
  univ.filter fun P ↦ P.IsNoncrossing ∧ ∀ B ∈ P.parts, #B ≤ 2

@[simp, grind =]
theorem mem_ncPairOrSingletonFinset_iff {k : ℕ} {P : Finpartition (univ : Finset (Fin k))} :
    P ∈ ncPairOrSingletonFinset k ↔ P.IsNoncrossing ∧ ∀ B ∈ P.parts, #B ≤ 2 := by
  simp [ncPairOrSingletonFinset]

/-- Finset `NC_even(k)` of noncrossing even-block partitions of `univ : Finset (Fin k)`. -/
def ncEvenFinset (k : ℕ) : Finset (Finpartition (univ : Finset (Fin k))) :=
  univ.filter fun P ↦ P.IsNoncrossing ∧ ∀ B ∈ P.parts, Even #B

@[simp, grind =]
theorem mem_ncEvenFinset_iff {k : ℕ} {P : Finpartition (univ : Finset (Fin k))} :
    P ∈ ncEvenFinset k ↔ P.IsNoncrossing ∧ ∀ B ∈ P.parts, Even #B := by
  simp [ncEvenFinset]

/-- Signed block-excess sum `a_k(D) = ∑ P ∈ D, (2 * #P.parts - k) ∈ ℤ`. -/
def blockExcessSum (k : ℕ) (D : Finset (Finpartition (univ : Finset (Fin k)))) : ℤ :=
  ∑ P ∈ D, (2 * (#P.parts : ℤ) - (k : ℤ))

/-- Definitional formula for `Finpartition.blockExcessSum`. -/
@[grind =]
theorem blockExcessSum_def (k : ℕ) (D : Finset (Finpartition (univ : Finset (Fin k)))) :
    blockExcessSum k D = ∑ P ∈ D, (2 * (#P.parts : ℤ) - (k : ℤ)) := by
  rfl


end Subfamilies

section SingletonSplitting

open PaperLib.Finpartition

private lemma ite_true_of {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private lemma ite_false_of {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private noncomputable def householderMat : ∀ m : ℕ, Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  | 0 => 1
  | m + 1 =>
    let s : ℝ := Real.sqrt (m + 2 : ℝ)
    let u : Fin (m + 2) → ℝ := fun a ↦ if a = 0 then 1 - s else 1
    Matrix.of fun a b ↦ (if a = b then (1 : ℝ) else 0) - (u a * u b) / (s * (s - 1))

private lemma householderMat_props (m : ℕ) :
    (householderMat m).transpose = householderMat m ∧
    (householderMat m).transpose * householderMat m = 1 ∧
    ∀ a : Fin (m + 1), householderMat m a 0 = 1 / Real.sqrt (m + 1 : ℝ) := by
  cases m with
  | zero =>
    dsimp [householderMat]
    refine ⟨Matrix.transpose_one, by simp, fun a ↦ ?_⟩
    fin_cases a
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
    rfl
  | succ m =>
    set s : ℝ := Real.sqrt (m + 2 : ℝ)
    have hs_sq : s ^ 2 = (m + 2 : ℝ) := Real.sq_sqrt (by positivity)
    have hs_gt1 : 1 < s := by
      have h2 : (1 : ℝ) ^ 2 < s ^ 2 := by rw [hs_sq]; linarith
      nlinarith [Real.sqrt_nonneg (m + 2 : ℝ)]
    have hden_ne : s * (s - 1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    let u : Fin (m + 2) → ℝ := fun a ↦ if a = 0 then 1 - s else 1
    have hsum_u : ∑ a : Fin (m + 2), u a * u a = 2 * s * (s - 1) := by
      rw [← add_sum_erase _ _ (mem_univ (0 : Fin (m + 2)))]
      have herase : ∑ a ∈ (univ : Finset (Fin (m + 2))).erase 0, u a * u a = (m + 1 : ℝ) := by
        have hcongr : ∑ a ∈ (univ : Finset (Fin (m + 2))).erase 0, u a * u a =
            ∑ _a ∈ (univ : Finset (Fin (m + 2))).erase 0, (1 : ℝ) :=
          sum_congr rfl fun a ha ↦ by simp [u, (mem_erase.mp ha).1]
        rw [hcongr, sum_const, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
        simp
      rw [herase]
      simp only [u, ↓reduceIte]
      nlinarith [hs_sq]
    have hsymm : (householderMat (m + 1)).transpose = householderMat (m + 1) := by
      ext a b
      dsimp only [householderMat]
      rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab; rfl
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte]
        ring
    refine ⟨hsymm, ?_, ?_⟩
    · ext b c
      rw [hsymm]
      simp only [Matrix.mul_apply, Matrix.one_apply]
      change (∑ a : Fin (m + 2),
          ((if b = a then (1 : ℝ) else 0) - u b * u a / (s * (s - 1))) *
            ((if a = c then 1 else 0) - u a * u c / (s * (s - 1)))) =
        if b = c then 1 else 0
      have hterm : ∀ a : Fin (m + 2),
          ((if b = a then (1 : ℝ) else 0) - u b * u a / (s * (s - 1))) *
            ((if a = c then 1 else 0) - u a * u c / (s * (s - 1))) =
          (if b = a ∧ a = c then 1 else 0) -
            (if b = a then u b * u c / (s * (s - 1)) else 0) -
            (if a = c then u b * u c / (s * (s - 1)) else 0) +
            (u b * u c / ((s * (s - 1)) ^ 2)) * (u a * u a) := fun a ↦ by
        by_cases hba : b = a <;> by_cases hac : a = c
        · subst hba; subst hac
          simp only [↓reduceIte, and_self]
          field_simp [hden_ne]; ring
        · subst hba
          simp only [hac, ↓reduceIte, true_and]
          field_simp [hden_ne]; ring
        · subst hac
          simp only [hba, ↓reduceIte, and_true]
          field_simp [hden_ne]; ring
        · simp only [hba, hac, ↓reduceIte, false_and]
          field_simp [hden_ne]; ring
      simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
      rw [hsum_u]
      have hs1 : (∑ a : Fin (m + 2), if b = a ∧ a = c then (1 : ℝ) else 0) =
          if b = c then 1 else 0 := by
        by_cases hbc : b = c
        · subst hbc; rw [Fintype.sum_eq_single b (fun a ha ↦ by simp [ha.symm])]; simp
        · rw [ite_false_of hbc]
          refine sum_eq_zero fun a _ ↦ ?_
          by_cases hba : b = a
          · subst hba; simp [hbc]
          · simp [hba]
      have hs2 : (∑ a : Fin (m + 2), if b = a then u b * u c / (s * (s - 1)) else 0) =
          u b * u c / (s * (s - 1)) := by
        rw [Fintype.sum_eq_single b (fun a ha ↦ by simp [ha.symm])]; simp
      have hs3 : (∑ a : Fin (m + 2), if a = c then u b * u c / (s * (s - 1)) else 0) =
          u b * u c / (s * (s - 1)) := by
        rw [Fintype.sum_eq_single c (fun a ha ↦ by simp [ha])]; simp
      rw [hs1, hs2, hs3]
      field_simp [hden_ne]
      ring
    · intro a
      simp only [householderMat, Matrix.of_apply]
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m + 2 : ℝ) := by push_cast; ring
      rw [hcast]
      change (if a = 0 then (1 : ℝ) else 0) - u a * u 0 / (s * (s - 1)) = 1 / s
      by_cases ha0 : a = 0
      · subst ha0
        simp only [u, ↓reduceIte]
        field_simp [hden_ne, show s ≠ 0 by linarith]
        ring
      · simp only [u, ha0, ↓reduceIte]
        field_simp [hden_ne, show s ≠ 0 by linarith]
        ring

private def singletonVertices {k : ℕ} (P : Finpartition (univ : Finset (Fin k))) :
    Finset (Fin k) :=
  univ.filter fun i ↦ #(P.part i) = 1

private lemma mem_singletonVertices_iff {k : ℕ} {P : Finpartition (univ : Finset (Fin k))}
    {i : Fin k} : i ∈ singletonVertices P ↔ {i} ∈ P.parts := by
  simp only [singletonVertices, mem_filter, mem_univ, true_and]
  refine ⟨fun h1 ↦ ?_, fun hi ↦ ?_⟩
  · obtain ⟨x, hx⟩ := card_eq_one.mp h1
    have hix : i = x := mem_singleton.mp (hx ▸ P.mem_part (mem_univ i))
    subst hix
    exact hx ▸ P.part_mem.mpr (mem_univ i)
  · rw [P.part_eq_of_mem hi (mem_singleton_self i), card_singleton]

private lemma card_singletonVertices_eq_two_mul_sub {k : ℕ}
    {P : Finpartition (univ : Finset (Fin k))} (hP : P ∈ pairOrSingletonFinset k) :
    #(singletonVertices P) = 2 * #P.parts - k ∧ k ≤ 2 * #P.parts := by
  have hle : ∀ B ∈ P.parts, #B ≤ 2 := mem_pairOrSingletonFinset_iff.mp hP
  have hsum_k : ∑ B ∈ P.parts, #B = k := by
    simpa using P.sum_card_parts
  have h12 : ∀ B ∈ P.parts, 2 - #B = if #B = 1 then 1 else 0 := fun B hB ↦ by
    have hpos := (P.nonempty_of_mem_parts hB).card_pos
    have hB2 := hle B hB
    obtain h1 | h2 : #B = 1 ∨ #B = 2 := by omega
    · rw [h1]; rfl
    · rw [h2]; rfl
  have hbij : #(singletonVertices P) = #(P.parts.filter fun B ↦ #B = 1) := by
    refine card_bij (fun i _ ↦ {i})
      (fun i hi ↦ mem_filter.mpr ⟨mem_singletonVertices_iff.mp hi, card_singleton i⟩)
      (fun _ _ _ _ h ↦ singleton_injective h)
      (fun B hB ↦ ?_)
    obtain ⟨hBp, hB1⟩ := mem_filter.mp hB
    obtain ⟨x, rfl⟩ := card_eq_one.mp hB1
    exact ⟨x, mem_singletonVertices_iff.mpr hBp, rfl⟩
  have hfilt : #(P.parts.filter fun B ↦ #B = 1) = ∑ B ∈ P.parts, (2 - #B) := by
    rw [card_filter]
    exact sum_congr rfl fun B hB ↦ (h12 B hB).symm
  have hsum2 : (∑ B ∈ P.parts, (2 - #B)) + ∑ B ∈ P.parts, #B = 2 * #P.parts := by
    rw [← sum_add_distrib]
    have hc : ∑ B ∈ P.parts, (2 - #B + #B) = ∑ _B ∈ P.parts, 2 :=
      sum_congr rfl fun B hB ↦ Nat.sub_add_cancel (hle B hB)
    rw [hc, sum_const, smul_eq_mul, mul_comm]
  rw [hsum_k, ← hfilt, ← hbij] at hsum2
  exact ⟨by omega, by omega⟩


/-- Every partition `P ∈ pairOrSingletonFinset k` satisfies `k ≤ 2 * #P.parts`. -/
theorem le_two_mul_card_parts_of_mem_pairOrSingletonFinset {k : ℕ}
    {P : Finpartition (univ : Finset (Fin k))} (hP : P ∈ pairOrSingletonFinset k) :
    k ≤ 2 * #P.parts :=
  (card_singletonVertices_eq_two_mul_sub hP).2

private lemma restrict_isPairing_compl_singletonVertices {k : ℕ}
    {P : Finpartition (univ : Finset (Fin k))} (hP : P ∈ pairOrSingletonFinset k) :
    (P.restrict (sdiff_subset : univ \ singletonVertices P ⊆ univ)).IsPairing ∧
      disjUnionCompl (subset_univ (singletonVertices P))
        (⊥ : Finpartition (singletonVertices P))
        (P.restrict sdiff_subset) = P := by
  set S := singletonVertices P
  have hdisj : ∀ x : Fin k, x ∉ S → Disjoint (P.part x) S := fun x hxS ↦
    disjoint_left.mpr fun y hyP hyS ↦ hxS <| by
      have hy_part : {y} ∈ P.parts := mem_singletonVertices_iff.mp hyS
      have heq := P.eq_of_mem_parts (P.part_mem.mpr (mem_univ x)) hy_part hyP (mem_singleton_self y)
      have hxy : x = y := mem_singleton.mp (heq ▸ P.mem_part (mem_univ x))
      exact hxy ▸ hyS
  have hpart_compl : ∀ x ∈ univ \ S,
      (P.restrict (sdiff_subset : univ \ S ⊆ univ)).part x = P.part x := fun x hx ↦ by
    rw [part_restrict _ _ hx]
    refine inter_eq_left.mpr fun y hy ↦ mem_sdiff.mpr ⟨mem_univ y, ?_⟩
    exact disjoint_left.mp (hdisj x (mem_sdiff.mp hx).2) hy
  refine ⟨isPairing_iff_part.mpr fun x hx ↦ ?_, ext_of_part fun x hx ↦ ?_⟩
  · rw [hpart_compl x hx]
    have hne1 : #(P.part x) ≠ 1 := by
      simpa [S, singletonVertices] using (mem_sdiff.mp hx).2
    have hle2 := mem_pairOrSingletonFinset_iff.mp hP (P.part x) (P.part_mem.mpr (mem_univ x))
    have hpos := (P.nonempty_of_mem_parts (P.part_mem.mpr (mem_univ x))).card_pos
    omega
  · by_cases hxS : x ∈ S
    · rw [part_disjUnionCompl_of_mem (subset_univ S) _ _ hxS, part_bot hxS]
      exact (P.part_eq_of_mem (mem_singletonVertices_iff.mp hxS) (mem_singleton_self x)).symm
    · have hxs : x ∈ univ \ S := mem_sdiff.mpr ⟨hx, hxS⟩
      rw [part_disjUnionCompl_of_notMem (subset_univ S) _ _ hx hxS, hpart_compl x hxs]

private def complFinOrderIso {k : ℕ} (S : Finset (Fin k)) :
    ↥((univ : Finset (Fin k)) \ S) ≃o
      ↥(univ : Finset (Fin #((univ : Finset (Fin k)) \ S))) :=
  (((univ : Finset (Fin k)) \ S).orderIsoOfFin rfl).symm.trans
    { toFun := fun i ↦ ⟨i, mem_univ i⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

private noncomputable def blockWeight {k : ℕ} (m : ℕ) (C : Finset (Fin k))
    (y : Fin k → Fin (m + 1)) : ℝ :=
  if #C = 1 then
    if ∀ i ∈ C, y i = 0 then Real.sqrt (m + 1 : ℝ) else 0
  else
    if ∀ i ∈ C, y i ≠ 0 ∧ ∀ j ∈ C, y i = y j then 1 else 0

private noncomputable def etaVec {k : ℕ} (m : ℕ) (σ : Finpartition (univ : Finset (Fin k)))
    (y : Fin k → Fin (m + 1)) : ℝ :=
  ∏ C ∈ σ.parts, blockWeight m C y

private lemma restrict_isPairing_compl_of_eq_singletonVertices {k : ℕ}
    {P : Finpartition (univ : Finset (Fin k))} (hP : P ∈ pairOrSingletonFinset k)
    {S : Finset (Fin k)} (hS : singletonVertices P = S) :
    (P.restrict (sdiff_subset : univ \ S ⊆ univ)).IsPairing ∧
      disjUnionCompl (subset_univ S) (⊥ : Finpartition S)
        (P.restrict sdiff_subset) = P := by
  subst hS
  exact restrict_isPairing_compl_singletonVertices hP

private lemma isPairing_mapOrderIso_of_isPairing {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {t : Finset β} (e : ↥s ≃o ↥t) {P : Finpartition s} (hP : P.IsPairing) :
    (mapOrderIso e P).IsPairing := by
  rw [isPairing_iff]
  intro C hC
  obtain ⟨B, hB, _, hcard⟩ := card_of_mem_parts_mapOrderIso hC
  rw [hcard, isPairing_iff.mp hP B hB]

private lemma isPairing_mapOrderIso_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {t : Finset β} (e : ↥s ≃o ↥t) (Q : Finpartition s) :
    (mapOrderIso e Q).IsPairing ↔ Q.IsPairing := by
  refine ⟨fun h ↦ ?_, isPairing_mapOrderIso_of_isPairing e⟩
  have hsym := isPairing_mapOrderIso_of_isPairing e.symm h
  rwa [← symm_mapOrderIso, OrderIso.symm_apply_apply] at hsym

private lemma sum_etaVec_mul_etaVec_of_eq {k : ℕ} (m : ℕ)
    {σ τ : Finpartition (univ : Finset (Fin k))}
    (hσ : σ ∈ pairOrSingletonFinset k) (hτ : τ ∈ pairOrSingletonFinset k)
    {S : Finset (Fin k)} (hσS : singletonVertices σ = S) (hτS : singletonVertices τ = S) :
    ∑ y : Fin k → Fin (m + 1), etaVec m σ y * etaVec m τ y =
      ((m + 1 : ℝ) ^ #S) *
        gramEntry ℝ (m : ℝ)
          (mapOrderIso (complFinOrderIso S) (σ.restrict sdiff_subset))
          (mapOrderIso (complFinOrderIso S) (τ.restrict sdiff_subset)) := by
  have heta_eq : ∀ {π : Finpartition (univ : Finset (Fin k))}
      (_hπ : π ∈ pairOrSingletonFinset k) (_hπS : singletonVertices π = S)
      (y : Fin k → Fin (m + 1)),
      etaVec m π y =
        (if ∀ i ∈ S, y i = 0 then (Real.sqrt (m + 1 : ℝ)) ^ #S else 0) *
          if ∀ i ∈ (univ : Finset (Fin k)) \ S, y i ≠ 0 then
            (if ∀ B ∈ (π.restrict (sdiff_subset : (univ : Finset (Fin k)) \ S ⊆ univ)).parts,
                ∀ i ∈ B, ∀ j ∈ B, y i = y j then (1 : ℝ) else 0)
          else 0 := by
    intro π hπ hπS y
    subst hπS
    obtain ⟨hQ_pair, h_eq⟩ := restrict_isPairing_compl_singletonVertices hπ
    unfold etaVec
    conv_lhs => rw [← h_eq]
    rw [parts_disjUnionCompl, prod_union (disjoint_parts_compl _ _)]
    congr 1
    · have hbot_parts : (⊥ : Finpartition (singletonVertices π)).parts =
          (singletonVertices π).image singleton := by
        ext B; simp
      rw [hbot_parts, prod_image (fun _ _ _ _ h ↦ singleton_injective h)]
      by_cases hall0 : ∀ i ∈ singletonVertices π, y i = 0
      · rw [ite_true_of hall0]
        have hc : (∏ x ∈ singletonVertices π, blockWeight m {x} y) =
            ∏ _x ∈ singletonVertices π, Real.sqrt (m + 1 : ℝ) :=
          prod_congr rfl fun x hx ↦ by
            simp only [blockWeight, card_singleton, mem_singleton, forall_eq, hall0 x hx,
              ↓reduceIte]
        rw [hc, prod_const]
      · rw [ite_false_of hall0]
        push Not at hall0
        obtain ⟨x₀, hx₀, hyx₀⟩ := hall0
        exact prod_eq_zero hx₀
          (by simp only [blockWeight, card_singleton, mem_singleton, forall_eq, hyx₀, ↓reduceIte])
    · set Q := π.restrict (sdiff_subset : (univ : Finset (Fin k)) \ singletonVertices π ⊆ univ)
      by_cases hnz : ∀ i ∈ (univ : Finset (Fin k)) \ singletonVertices π, y i ≠ 0
      · rw [ite_true_of hnz]
        by_cases hle : ∀ B ∈ Q.parts, ∀ i ∈ B, ∀ j ∈ B, y i = y j
        · rw [ite_true_of hle]
          refine prod_eq_one fun B hB ↦ ?_
          have hBne1 : #B ≠ 1 := by rw [isPairing_iff.mp hQ_pair B hB]; decide
          simp only [blockWeight, hBne1, ↓reduceIte, ite_eq_left_iff, not_forall]
          rintro ⟨i, hiB, hnot⟩
          exact False.elim (hnot ⟨hnz i (Q.le hB hiB), fun j hjB ↦ hle B hB i hiB j hjB⟩)
        · rw [ite_false_of hle]
          push Not at hle
          obtain ⟨B, hB, i, hiB, j, hjB, hij⟩ := hle
          have hBne1 : #B ≠ 1 := by rw [isPairing_iff.mp hQ_pair B hB]; decide
          refine prod_eq_zero hB ?_
          simp only [blockWeight, hBne1, ↓reduceIte, ite_eq_right_iff]
          intro hallB
          exact False.elim (hij ((hallB i hiB).2 j hjB))
      · rw [ite_false_of hnz]
        push Not at hnz
        obtain ⟨i, hi, hy0⟩ := hnz
        obtain ⟨B, hB, hiB⟩ := Q.exists_mem hi
        have hBne1 : #B ≠ 1 := by rw [isPairing_iff.mp hQ_pair B hB]; decide
        refine prod_eq_zero hB ?_
        simp only [blockWeight, hBne1, ↓reduceIte, ite_eq_right_iff]
        intro hallB
        exact False.elim ((hallB i hiB).1 hy0)
  let eIso := complFinOrderIso S
  let nCompl : ℕ := #((univ : Finset (Fin k)) \ S)
  let liftY (z : Fin nCompl → Fin m) (i : Fin k) : Fin (m + 1) :=
    if hi : i ∈ (univ : Finset (Fin k)) \ S then (z (eIso ⟨i, hi⟩).1).succ else 0
  let Qσ : Finpartition ((univ : Finset (Fin k)) \ S) := σ.restrict sdiff_subset
  let Qτ : Finpartition ((univ : Finset (Fin k)) \ S) := τ.restrict sdiff_subset
  have hlift_zero : ∀ (z : Fin nCompl → Fin m) {i : Fin k}, i ∈ S → liftY z i = 0 := by
    intro z i hiS
    have hnot : i ∉ (univ : Finset (Fin k)) \ S := fun h ↦ (mem_sdiff.mp h).2 hiS
    simp only [liftY, hnot, ↓reduceDIte]
  have hlift_succ : ∀ (z : Fin nCompl → Fin m) {i : Fin k} (hi : i ∈ (univ : Finset (Fin k)) \ S),
      liftY z i = (z (eIso ⟨i, hi⟩).1).succ := fun z _ hi ↦ by
    simp only [liftY, hi, ↓reduceDIte]
  have hsum_lift : ∑ y : Fin k → Fin (m + 1), etaVec m σ y * etaVec m τ y =
      ∑ z : Fin nCompl → Fin m,
        ((m + 1 : ℝ) ^ #S) *
          (kroneckerInd ℝ (mapOrderIso eIso Qσ) z *
            kroneckerInd ℝ (mapOrderIso eIso Qτ) z) := by
    have hsq_pow : (Real.sqrt (m + 1 : ℝ)) ^ #S * (Real.sqrt (m + 1 : ℝ)) ^ #S =
        (m + 1 : ℝ) ^ #S := by
      rw [← mul_pow, Real.mul_self_sqrt (by positivity)]
    let validSet : Finset (Fin k → Fin (m + 1)) :=
      univ.filter fun y ↦ (∀ i ∈ S, y i = 0) ∧ (∀ i ∈ (univ : Finset (Fin k)) \ S, y i ≠ 0)
    have hrestrict : ∑ y : Fin k → Fin (m + 1), etaVec m σ y * etaVec m τ y =
        ∑ y ∈ validSet, etaVec m σ y * etaVec m τ y := by
      symm
      refine sum_subset (subset_univ _) fun y _ hnot ↦ ?_
      by_cases h1 : ∀ i ∈ S, y i = 0
      · have h2 : ¬ ∀ i ∈ (univ : Finset (Fin k)) \ S, y i ≠ 0 := fun h2 ↦
          hnot (mem_filter.mpr ⟨mem_univ y, h1, h2⟩)
        rw [heta_eq hσ hσS y, heta_eq hτ hτS y, ite_false_of h2]; ring
      · rw [heta_eq hσ hσS y, heta_eq hτ hτS y, ite_false_of h1]; ring
    rw [hrestrict]
    symm
    refine sum_bij (fun z _ ↦ liftY z)
      (fun z _ ↦ mem_filter.mpr ⟨mem_univ _,
        fun _ hiS ↦ hlift_zero z hiS,
        fun _ hi ↦ by rw [hlift_succ z hi]; exact Fin.succ_ne_zero _⟩)
      (fun z₁ _ z₂ _ heq ↦ funext fun r ↦ ?_)
      (fun y hy ↦ ?_)
      (fun z _ ↦ ?_)
    · let x := eIso.symm ⟨r, mem_univ r⟩
      have hx := congrFun heq x.1
      rw [hlift_succ z₁ x.2, hlift_succ z₂ x.2] at hx
      have hxr : (eIso ⟨x.1, x.2⟩).1 = r :=
        congrArg Subtype.val (eIso.apply_symm_apply ⟨r, mem_univ r⟩)
      rw [hxr] at hx
      exact Fin.succ_injective _ hx
    · obtain ⟨_, hy0, hynz⟩ := mem_filter.mp hy
      let z : Fin nCompl → Fin m := fun r ↦
        let x := eIso.symm ⟨r, mem_univ r⟩
        (y x.1).pred (hynz x.1 x.2)
      refine ⟨z, mem_univ _, funext fun i ↦ ?_⟩
      by_cases hi : i ∈ (univ : Finset (Fin k)) \ S
      · rw [hlift_succ z hi]
        dsimp only [z]
        have hsym : eIso.symm ⟨(eIso ⟨i, hi⟩).1, mem_univ _⟩ = ⟨i, hi⟩ :=
          eIso.symm_apply_apply ⟨i, hi⟩
        have hpred : ∀ (u : ↥((univ : Finset (Fin k)) \ S)),
            ((y u.1).pred (hynz u.1 u.2)).succ = y u.1 := fun u ↦ Fin.succ_pred _ _
        rw [hpred, congrArg Subtype.val hsym]
      · have hiS : i ∈ S := by
          by_contra hnot; exact hi (mem_sdiff.mpr ⟨mem_univ i, hnot⟩)
        rw [hlift_zero z hiS, hy0 i hiS]
    · have hl0 : ∀ i ∈ S, liftY z i = 0 := fun _ hiS ↦ hlift_zero z hiS
      have hlnz : ∀ i ∈ (univ : Finset (Fin k)) \ S, liftY z i ≠ 0 := fun _ hi ↦ by
        rw [hlift_succ z hi]; exact Fin.succ_ne_zero _
      rw [heta_eq hσ hσS (liftY z), heta_eq hτ hτS (liftY z),
        ite_true_of hl0, ite_true_of hlnz, ite_true_of hlnz]
      have hker_iff : ∀ Q : Finpartition ((univ : Finset (Fin k)) \ S),
          (∀ B ∈ Q.parts, ∀ i ∈ B, ∀ j ∈ B, liftY z i = liftY z j) ↔
            (mapOrderIso eIso Q ≤ ker z) := fun Q ↦ by
        rw [le_ker_iff]
        refine ⟨fun h C hC r₁ hr₁ r₂ hr₂ ↦ ?_, fun h B hB x₁ hx₁ x₂ hx₂ ↦ ?_⟩
        · obtain ⟨B, hB, rfl, _⟩ := card_of_mem_parts_mapOrderIso hC
          obtain ⟨x₁, hx₁f, hr₁_eq⟩ := mem_image.mp hr₁
          obtain ⟨x₂, hx₂f, hr₂_eq⟩ := mem_image.mp hr₂
          have heq_y := h B hB x₁.1 (mem_filter.mp hx₁f).2 x₂.1 (mem_filter.mp hx₂f).2
          rw [hlift_succ z x₁.2, hlift_succ z x₂.2] at heq_y
          have hx₁e : ⟨x₁.1, x₁.2⟩ = x₁ := rfl
          have hx₂e : ⟨x₂.1, x₂.2⟩ = x₂ := rfl
          rw [hx₁e, hx₂e, hr₁_eq, hr₂_eq] at heq_y
          exact Fin.succ_injective _ heq_y
        · have hx₁_s : x₁ ∈ (univ : Finset (Fin k)) \ S := Q.le hB hx₁
          have hx₂_s : x₂ ∈ (univ : Finset (Fin k)) \ S := Q.le hB hx₂
          have hx₂_p : x₂ ∈ Q.part x₁ := Q.part_eq_of_mem hB hx₁ ▸ hx₂
          have hr₂_p : (eIso ⟨x₂, hx₂_s⟩).1 ∈ (mapOrderIso eIso Q).part (eIso ⟨x₁, hx₁_s⟩).1 :=
            (apply_mem_part_mapOrderIso_iff eIso Q ⟨x₁, hx₁_s⟩ ⟨x₂, hx₂_s⟩).mpr hx₂_p
          have hpart_mem : (mapOrderIso eIso Q).part (eIso ⟨x₁, hx₁_s⟩).1 ∈
              (mapOrderIso eIso Q).parts :=
            (mapOrderIso eIso Q).part_mem.mpr (mem_univ _)
          have hr₁_p : (eIso ⟨x₁, hx₁_s⟩).1 ∈ (mapOrderIso eIso Q).part (eIso ⟨x₁, hx₁_s⟩).1 :=
            (mapOrderIso eIso Q).mem_part (mem_univ _)
          have hz_eq := h _ hpart_mem _ hr₁_p _ hr₂_p
          rw [hlift_succ z hx₁_s, hlift_succ z hx₂_s, hz_eq]
      have h1 := hker_iff Qσ
      have h2 := hker_iff Qτ
      simp only [kroneckerInd_def]
      by_cases hc1 : mapOrderIso eIso Qσ ≤ ker z <;>
        by_cases hc2 : mapOrderIso eIso Qτ ≤ ker z
      · rw [ite_true_of (h1.mpr hc1), ite_true_of (h2.mpr hc2), ite_true_of hc1, ite_true_of hc2]
        nlinarith [hsq_pow]
      · rw [ite_true_of (h1.mpr hc1), ite_false_of (mt h2.mp hc2),
          ite_true_of hc1, ite_false_of hc2]; ring
      · rw [ite_false_of (mt h1.mp hc1), ite_true_of (h2.mpr hc2),
          ite_false_of hc1, ite_true_of hc2]; ring
      · rw [ite_false_of (mt h1.mp hc1), ite_false_of (mt h2.mp hc2),
          ite_false_of hc1, ite_false_of hc2]; ring
  rw [hsum_lift, ← mul_sum, sum_kroneckerInd_mul_eq_gramEntry]

private lemma sum_etaVec_mul_etaVec_of_ne {k : ℕ} (m : ℕ)
    {σ τ : Finpartition (univ : Finset (Fin k))}
    (hσ : σ ∈ pairOrSingletonFinset k) (hτ : τ ∈ pairOrSingletonFinset k)
    (hne : singletonVertices σ ≠ singletonVertices τ) :
    ∑ y : Fin k → Fin (m + 1), etaVec m σ y * etaVec m τ y = 0 := by
  refine sum_eq_zero fun y _ ↦ ?_
  have hdiff : ∃ i : Fin k,
      (i ∈ singletonVertices σ ∧ i ∉ singletonVertices τ) ∨
      (i ∈ singletonVertices τ ∧ i ∉ singletonVertices σ) := by
    by_contra hall
    apply hne; ext i
    refine ⟨fun hiσ ↦ by by_contra hiτ; exact hall ⟨i, Or.inl ⟨hiσ, hiτ⟩⟩,
      fun hiτ ↦ by by_contra hiσ; exact hall ⟨i, Or.inr ⟨hiτ, hiσ⟩⟩⟩
  have hkill : ∀ {π ρ : Finpartition (univ : Finset (Fin k))}
      (_hπ : π ∈ pairOrSingletonFinset k) (_hρ : ρ ∈ pairOrSingletonFinset k) (i : Fin k),
      i ∈ singletonVertices π → i ∉ singletonVertices ρ →
      etaVec m π y * etaVec m ρ y = 0 := by
    intro π ρ _ _ i hiπ hiρ
    by_cases hy0 : y i = 0
    · obtain ⟨B, hB, hiB⟩ := ρ.exists_mem (mem_univ i)
      have hBne1 : #B ≠ 1 := fun h1 ↦ by
        obtain ⟨x, rfl⟩ := card_eq_one.mp h1
        have hix : i = x := mem_singleton.mp hiB
        subst hix
        exact hiρ (mem_singletonVertices_iff.mpr hB)
      have hzero : etaVec m ρ y = 0 := prod_eq_zero hB <| by
        simp only [blockWeight, hBne1, ↓reduceIte, ite_eq_right_iff]
        intro hall; exact False.elim ((hall i hiB).1 hy0)
      rw [hzero, mul_zero]
    · have hi_part : {i} ∈ π.parts := mem_singletonVertices_iff.mp hiπ
      have hzero : etaVec m π y = 0 := prod_eq_zero hi_part <| by
        simp only [blockWeight, card_singleton, mem_singleton, forall_eq, hy0, ↓reduceIte]
      rw [hzero, zero_mul]
  obtain ⟨i, ⟨hiσ, hiτ⟩ | ⟨hiτ, hiσ⟩⟩ := hdiff
  · exact hkill hσ hτ i hiσ hiτ
  · rw [mul_comm]; exact hkill hτ hσ i hiτ hiσ

private lemma householder_transform_kroneckerInd {k : ℕ} (m : ℕ)
    {P : Finpartition (univ : Finset (Fin k))} (hP : P ∈ pairOrSingletonFinset k)
    (y : Fin k → Fin (m + 1)) :
    (∑ x : Fin k → Fin (m + 1),
        (∏ i : Fin k, householderMat m (x i) (y i)) * kroneckerInd ℝ P x) =
      ∑ σ ∈ Iic P, (((m + 1 : ℝ)⁻¹) ^ (#σ.parts - #P.parts)) * etaVec m σ y := by
  obtain ⟨hsymm, horth, hcol0⟩ := householderMat_props m
  let hMat (a b : Fin (m + 1)) : ℝ := householderMat m a b
  change (∑ x : Fin k → Fin (m + 1), (∏ i : Fin k, hMat (x i) (y i)) * kroneckerInd ℝ P x) = _
  -- Step 1: Factor LHS over `B ∈ P.parts`
  have hlhs : (∑ x : Fin k → Fin (m + 1),
        (∏ i : Fin k, hMat (x i) (y i)) * kroneckerInd ℝ P x) =
      ∏ B ∈ P.parts, ∑ a : Fin (m + 1), ∏ i ∈ B, hMat a (y i) := by
    let g (C : Finset (Fin k)) (a : Fin (m + 1)) : ℝ := ∏ i ∈ C, hMat a (y i)
    have hrew : (∑ x : Fin k → Fin (m + 1),
          (∏ i : Fin k, hMat (x i) (y i)) * kroneckerInd ℝ P x) =
        ∑ x ∈ (Fintype.piFinset fun _ : Fin k ↦ (univ : Finset (Fin (m + 1)))).filter
            (fun x ↦ P ≤ ker x),
          ∏ B ∈ P.parts.attach, g B.1 (x (P.partRep B.2)) := by
      have hpi : (Fintype.piFinset fun _ : Fin k ↦ (univ : Finset (Fin (m + 1)))) = univ := by
        ext; simp
      rw [hpi, sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [kroneckerInd_def]
      by_cases hle : P ≤ ker x
      · simp only [hle, ↓reduceIte, mul_one]
        conv_lhs => rw [← P.sup_parts, sup_eq_biUnion]
        rw [prod_biUnion P.disjoint, ← prod_attach]
        refine prod_congr rfl fun B _ ↦ prod_congr rfl fun i hi ↦ ?_
        rw [apply_eq_apply_partRep_of_le_ker hle B.2 hi]
      · simp [hle]
    rw [hrew, sum_prod_of_le_ker_eq_prod_sum (g := g),
      prod_attach P.parts (fun B ↦ ∑ a, g B a)]
  rw [hlhs]
  -- Step 2: Evaluate each block `B ∈ P.parts` (`#B = 1` or `#B = 2`) as a sum over `Finpartition B`
  have hblock : ∀ B ∈ P.parts,
      (∑ a : Fin (m + 1), ∏ i ∈ B, hMat a (y i)) =
        ∑ ν : Finpartition B,
          (((m + 1 : ℝ)⁻¹) ^ (#ν.parts - 1)) * ∏ C ∈ ν.parts, blockWeight m C y := by
    intro B hB
    have hpos := (P.nonempty_of_mem_parts hB).card_pos
    have hle2 := mem_pairOrSingletonFinset_iff.mp hP B hB
    have h12 : #B = 1 ∨ #B = 2 := by omega
    rcases h12 with h1 | h2
    · obtain ⟨i₀, rfl⟩ := card_eq_one.mp h1
      have hunivB : (univ : Finset (Finpartition ({i₀} : Finset (Fin k)))) = {⊤} := by
        ext ν
        simp only [mem_univ, mem_singleton, true_iff]
        have hpos_c : 0 < #ν.parts := (ν.parts_nonempty (singleton_nonempty i₀).ne_empty).card_pos
        have hle_c : #ν.parts ≤ 1 := (card_parts_le_card ν).trans_eq (card_singleton i₀)
        exact (card_parts_eq_one_iff (singleton_nonempty i₀).ne_empty).mp (by omega)
      rw [hunivB, sum_singleton, parts_top (singleton_nonempty i₀).ne_empty, card_singleton,
        Nat.sub_self, pow_zero, one_mul, prod_singleton]
      simp only [prod_singleton, blockWeight, card_singleton, ↓reduceIte, mem_singleton, forall_eq]
      set s : ℝ := Real.sqrt (m + 1 : ℝ)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hterm : ∀ a : Fin (m + 1),
          hMat a (y i₀) = s * (hMat a 0 * hMat a (y i₀)) := fun a ↦ by
        have hc : hMat a 0 = 1 / s := hcol0 a
        rw [hc]; field_simp [hs_ne]
      have hsum_s : (∑ a : Fin (m + 1), hMat a (y i₀)) =
          s * ∑ a : Fin (m + 1), hMat a 0 * hMat a (y i₀) := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ ↦ hterm a
      rw [hsum_s]
      have hentry := congrArg (fun M : Matrix _ _ ℝ ↦ M 0 (y i₀)) horth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
      change (∑ a : Fin (m + 1), hMat a 0 * hMat a (y i₀)) = if 0 = y i₀ then 1 else 0 at hentry
      rw [hentry]
      by_cases hy0 : y i₀ = 0
      · rw [ite_true_of hy0.symm, ite_true_of hy0, mul_one]
      · rw [ite_false_of (Ne.symm hy0), ite_false_of hy0, mul_zero]
    · obtain ⟨i₁, i₂, hij, rfl⟩ := card_eq_two.mp h2
      have hbot_ne_top : (⊥ : Finpartition ({i₁, i₂} : Finset (Fin k))) ≠ ⊤ := by
        intro heq
        have hc := congrArg (fun ν : Finpartition ({i₁, i₂} : Finset (Fin k)) ↦ #ν.parts) heq
        rw [card_bot, parts_top (insert_nonempty _ _).ne_empty, card_singleton,
          card_pair hij] at hc
        omega
      have huniv2 : (univ : Finset (Finpartition ({i₁, i₂} : Finset (Fin k)))) = {⊥, ⊤} := by
        ext ν
        simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        by_cases hν1 : #ν.parts = 1
        · exact Or.inr ((card_parts_eq_one_iff (insert_nonempty _ _).ne_empty).mp hν1)
        · left
          refine le_bot_iff.mp ?_
          have hle_c : #ν.parts ≤ 2 :=
            (card_parts_le_card ν).trans_eq (card_pair hij)
          have hpos_c : 0 < #ν.parts := (ν.parts_nonempty (insert_nonempty _ _).ne_empty).card_pos
          have hc2 : #ν.parts = 2 := by omega
          exact (eq_of_le_of_card_parts_le bot_le (by rw [card_bot, card_pair hij, hc2])).ge
      rw [huniv2, sum_pair hbot_ne_top]
      simp_rw [prod_pair hij]
      have hentry := congrArg (fun M : Matrix _ _ ℝ ↦ M (y i₁) (y i₂)) horth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
      change (∑ a : Fin (m + 1), hMat a (y i₁) * hMat a (y i₂)) =
        if y i₁ = y i₂ then 1 else 0 at hentry
      rw [hentry]
      have hparts_bot : (⊥ : Finpartition ({i₁, i₂} : Finset (Fin k))).parts = {{i₁}, {i₂}} := by
        ext C
        simp only [mem_bot_iff, mem_insert, mem_singleton]
        exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩ <;> simp,
          by rintro (rfl | rfl)
             · exact ⟨i₁, Or.inl rfl, rfl⟩
             · exact ⟨i₂, Or.inr rfl, rfl⟩⟩
      rw [hparts_bot, card_pair (fun h ↦ hij (singleton_injective h)), prod_pair
          (fun h ↦ hij (singleton_injective h)),
        parts_top (insert_nonempty _ _).ne_empty, card_singleton, prod_singleton]
      simp only [Nat.reduceSub, pow_one, pow_zero, one_mul]
      have hbw1 : blockWeight m {i₁} y = if y i₁ = 0 then Real.sqrt (m + 1 : ℝ) else 0 := by
        simp [blockWeight]
      have hbw2 : blockWeight m {i₂} y = if y i₂ = 0 then Real.sqrt (m + 1 : ℝ) else 0 := by
        simp [blockWeight]
      have hbw12 : blockWeight m {i₁, i₂} y =
          if ∀ i ∈ ({i₁, i₂} : Finset (Fin k)),
              y i ≠ 0 ∧ ∀ j ∈ ({i₁, i₂} : Finset (Fin k)), y i = y j
          then 1 else 0 := by
        have hne1 : #({i₁, i₂} : Finset (Fin k)) ≠ 1 := by rw [card_pair hij]; decide
        simp only [blockWeight, hne1, ↓reduceIte]
      rw [hbw1, hbw2, hbw12]
      have hsq : Real.sqrt (m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ) = (m + 1 : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
      by_cases hy1 : y i₁ = 0 <;> by_cases hy2 : y i₂ = 0
      · have heq12 : y i₁ = y i₂ := hy1.trans hy2.symm
        have hf : ¬ (∀ i ∈ ({i₁, i₂} : Finset (Fin k)),
            y i ≠ 0 ∧ ∀ j ∈ ({i₁, i₂} : Finset (Fin k)), y i = y j) := fun h ↦
          (h i₁ (mem_insert_self _ _)).1 hy1
        rw [ite_true_of heq12, ite_true_of hy1, ite_true_of hy2, ite_false_of hf,
          add_zero, hsq, inv_mul_cancel₀ hm1_ne]
      · have hne12 : y i₁ ≠ y i₂ := fun h ↦ hy2 (h ▸ hy1)
        have hf : ¬ (∀ i ∈ ({i₁, i₂} : Finset (Fin k)),
            y i ≠ 0 ∧ ∀ j ∈ ({i₁, i₂} : Finset (Fin k)), y i = y j) := fun h ↦
          (h i₁ (mem_insert_self _ _)).1 hy1
        rw [ite_false_of hne12, ite_true_of hy1, ite_false_of hy2, ite_false_of hf]; ring
      · have hne12 : y i₁ ≠ y i₂ := fun h ↦ hy1 (h.trans hy2)
        have hf : ¬ (∀ i ∈ ({i₁, i₂} : Finset (Fin k)),
            y i ≠ 0 ∧ ∀ j ∈ ({i₁, i₂} : Finset (Fin k)), y i = y j) := fun h ↦
          (h i₂ (mem_insert_of_mem (mem_singleton_self _))).1 hy2
        rw [ite_false_of hne12, ite_false_of hy1, ite_true_of hy2, ite_false_of hf]; ring
      · by_cases heq12 : y i₁ = y i₂
        · have hall : ∀ i ∈ ({i₁, i₂} : Finset (Fin k)),
              y i ≠ 0 ∧ ∀ j ∈ ({i₁, i₂} : Finset (Fin k)), y i = y j := by
            intro i hi
            rcases mem_insert.mp hi with rfl | hi'
            · refine ⟨hy1, fun j hj ↦ ?_⟩
              rcases mem_insert.mp hj with rfl | hj'
              · rfl
              · rw [mem_singleton.mp hj']; exact heq12
            · rw [mem_singleton.mp hi']
              refine ⟨hy2, fun j hj ↦ ?_⟩
              rcases mem_insert.mp hj with rfl | hj'
              · exact heq12.symm
              · rw [mem_singleton.mp hj']
          rw [ite_true_of heq12, ite_false_of hy1, ite_false_of hy2, ite_true_of hall]; ring
        · have hf : ¬ (∀ i ∈ ({i₁, i₂} : Finset (Fin k)),
              y i ≠ 0 ∧ ∀ j ∈ ({i₁, i₂} : Finset (Fin k)), y i = y j) := fun h ↦
            heq12 ((h i₁ (mem_insert_self _ _)).2 i₂ (mem_insert_of_mem (mem_singleton_self _)))
          rw [ite_false_of heq12, ite_false_of hy1, ite_false_of hy2, ite_false_of hf]; ring
  -- Step 3: Multiply over `B ∈ P.parts` and reindex via `P.IicOrderIso`
  rw [prod_congr rfl hblock, ← prod_coe_sort P.parts, Fintype.prod_sum]
  symm
  refine sum_bij (fun σ hσ ↦ P.IicOrderIso ⟨σ, Set.mem_Iic.mpr (mem_Iic.mp hσ)⟩)
    (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (P.IicOrderIso.injective h))
    (fun f _ ↦ ⟨(P.IicOrderIso.symm f).1, mem_Iic.mpr (Set.mem_Iic.mp (P.IicOrderIso.symm f).2),
      P.IicOrderIso.apply_symm_apply f⟩)
    (fun σ hσ ↦ ?_)
  have hle : σ ≤ P := mem_Iic.mp hσ
  let σ_sub : Set.Iic P := ⟨σ, Set.mem_Iic.mpr hle⟩
  rw [prod_mul_distrib]
  congr 1
  · have hpow_sum : ∀ (s : Finset P.parts) (g : P.parts → ℕ),
        (∏ B ∈ s, ((m + 1 : ℝ)⁻¹) ^ g B) = ((m + 1 : ℝ)⁻¹) ^ (∑ B ∈ s, g B) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [prod_insert ha, sum_insert ha, pow_add, ih]
    rw [hpow_sum univ (fun B ↦ #(P.IicOrderIso σ_sub B).parts - 1),
      ← sum_subpartCount_sub_one_eq hle, ← sum_coe_sort P.parts]
    congr 1
    refine sum_congr rfl fun B _ ↦ ?_
    rw [IicOrderIso_apply, ← restrictPart_eq_restrict σ hle B.2, card_parts_restrictPart]
  · unfold etaVec
    rw [← biUnion_subparts_eq_parts hle, prod_biUnion (pairwiseDisjoint_subparts σ P),
      ← prod_coe_sort P.parts]
    refine prod_congr rfl fun B _ ↦ ?_
    rw [IicOrderIso_apply, ← restrictPart_eq_restrict σ hle B.2, parts_restrictPart]

private lemma gramMatrixSubfamily_det_intCast {A : Type*} [CommRing A] {n a : ℕ}
    (U : Finset (Finpartition (univ : Finset (Fin n)))) :
    (Int.castRingHom A) (gramMatrixSubfamily ℤ a U).det =
      (gramMatrixSubfamily A a U).det := by
  have hm : (Int.castRingHom A).mapMatrix (gramMatrixSubfamily ℤ a U) =
      gramMatrixSubfamily A a U := Matrix.ext fun P Q ↦ by simp
  rw [← hm, RingHom.map_det]

private theorem det_gramMatrixSubfamily_of_pairOrSingleton_lowerSet
    {R : Type*} [CommRing R] {k : ℕ} (m : ℕ)
    {D : Finset (Finpartition (univ : Finset (Fin k)))}
    {D₂ : ∀ n : ℕ, Finset (Finpartition (univ : Finset (Fin n)))}
    (hD_sub : D ⊆ pairOrSingletonFinset k)
    (hD_lower : IsLowerSet (D : Set (Finpartition (univ : Finset (Fin k)))))
    (hD₂_sub : ∀ n : ℕ, D₂ n ⊆ pairingFinset n)
    (hD_fiber : ∀ (S : Finset (Fin k))
      (Q : Finpartition ((univ : Finset (Fin k)) \ S)), Q.IsPairing →
      (disjUnionCompl (subset_univ S) (⊥ : Finpartition S) Q ∈ D ↔
        mapOrderIso (complFinOrderIso S) Q ∈
          D₂ #((univ : Finset (Fin k)) \ S))) :
    (gramMatrixSubfamily R (m + 1) D).det =
      ((m + 1 : R) ^ (∑ P ∈ D, (2 * #P.parts - k))) *
        ∏ l ∈ Icc 1 (k / 2),
          ((gramMatrixSubfamily R m (D₂ (2 * l))).det) ^ (k.choose (2 * l)) := by
  have hreal : (gramMatrixSubfamily ℝ (m + 1) D).det =
      ((m + 1 : ℝ) ^ (∑ P ∈ D, (2 * #P.parts - k))) *
        ∏ l ∈ Icc 1 (k / 2),
          ((gramMatrixSubfamily ℝ m (D₂ (2 * l))).det) ^ (k.choose (2 * l)) := by
    obtain ⟨hsymm, horth, _⟩ := householderMat_props m
    let hMat (a b : Fin (m + 1)) : ℝ := householderMat m a b
    -- 1. Define `L, H : Matrix D D ℝ` and prove `gramMatrixSubfamily ℝ (m + 1) D = L * H * Lᵀ`
    let L : Matrix D D ℝ := Matrix.of fun P σ ↦
      if σ.1 ≤ P.1 then (((m + 1 : ℝ)⁻¹) ^ (#σ.1.parts - #P.1.parts)) else 0
    let H : Matrix D D ℝ := Matrix.of fun σ τ ↦
      ∑ y : Fin k → Fin (m + 1), etaVec m σ.1 y * etaVec m τ.1 y
    have hG_eq : gramMatrixSubfamily ℝ (m + 1) D = L * H * L.transpose := by
      ext P Q
      simp only [gramMatrixSubfamily_apply, Matrix.mul_apply, Matrix.transpose_apply, L, H,
        Matrix.of_apply]
      rw [← gramEntry_def, ← sum_kroneckerInd_mul_eq_gramEntry]
      have horth_sum :
          (∑ x : Fin k → Fin (m + 1), kroneckerInd ℝ P.1 x * kroneckerInd ℝ Q.1 x) =
            ∑ y : Fin k → Fin (m + 1),
              (∑ x, (∏ i, householderMat m (x i) (y i)) * kroneckerInd ℝ P.1 x) *
                (∑ x, (∏ i, householderMat m (x i) (y i)) * kroneckerInd ℝ Q.1 x) := by
        change (∑ x : Fin k → Fin (m + 1), kroneckerInd ℝ P.1 x * kroneckerInd ℝ Q.1 x) =
          ∑ y : Fin k → Fin (m + 1),
            (∑ x, (∏ i, hMat (x i) (y i)) * kroneckerInd ℝ P.1 x) *
              (∑ x, (∏ i, hMat (x i) (y i)) * kroneckerInd ℝ Q.1 x)
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x₁ _ ↦ ?_
        rw [sum_comm]
        have hinner : ∀ x₂ : Fin k → Fin (m + 1),
            (∑ y : Fin k → Fin (m + 1),
              ((∏ i, hMat (x₁ i) (y i)) * kroneckerInd ℝ P.1 x₁) *
                ((∏ i, hMat (x₂ i) (y i)) * kroneckerInd ℝ Q.1 x₂)) =
              if x₁ = x₂ then kroneckerInd ℝ P.1 x₁ * kroneckerInd ℝ Q.1 x₂ else 0 := by
          intro x₂
          have hrew : ∀ y : Fin k → Fin (m + 1),
              ((∏ i, hMat (x₁ i) (y i)) * kroneckerInd ℝ P.1 x₁) *
                ((∏ i, hMat (x₂ i) (y i)) * kroneckerInd ℝ Q.1 x₂) =
              (kroneckerInd ℝ P.1 x₁ * kroneckerInd ℝ Q.1 x₂) *
                ∏ i, (hMat (x₁ i) (y i) * hMat (x₂ i) (y i)) := fun y ↦ by
            calc ((∏ i, hMat (x₁ i) (y i)) * kroneckerInd ℝ P.1 x₁) *
                  ((∏ i, hMat (x₂ i) (y i)) * kroneckerInd ℝ Q.1 x₂)
                = (kroneckerInd ℝ P.1 x₁ * kroneckerInd ℝ Q.1 x₂) *
                    ((∏ i, hMat (x₁ i) (y i)) * (∏ i, hMat (x₂ i) (y i))) := by ring
              _ = (kroneckerInd ℝ P.1 x₁ * kroneckerInd ℝ Q.1 x₂) *
                    ∏ i, (hMat (x₁ i) (y i) * hMat (x₂ i) (y i)) := by rw [← prod_mul_distrib]
          simp_rw [hrew, ← mul_sum]
          rw [← (Fintype.prod_sum fun i b ↦ hMat (x₁ i) b * hMat (x₂ i) b)]
          have hprod_orth : (∏ i : Fin k, ∑ b : Fin (m + 1),
              hMat (x₁ i) b * hMat (x₂ i) b) =
              if x₁ = x₂ then 1 else 0 := by
            have hSS : householderMat m * (householderMat m).transpose = 1 := by
              rw [hsymm]; rwa [hsymm] at horth
            have hi : ∀ i : Fin k,
                (∑ b : Fin (m + 1), hMat (x₁ i) b * hMat (x₂ i) b) =
                  if x₁ i = x₂ i then 1 else 0 := fun i ↦ by
              have h := congrArg (fun M : Matrix _ _ ℝ ↦ M (x₁ i) (x₂ i)) hSS
              simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hMat] using h
            simp_rw [hi]
            by_cases hx12 : x₁ = x₂
            · subst hx12; simp
            · simp only [hx12, ↓reduceIte]
              obtain ⟨i₀, hi₀⟩ : ∃ i₀, x₁ i₀ ≠ x₂ i₀ := Function.ne_iff.mp hx12
              exact prod_eq_zero (mem_univ i₀) (by simp [hi₀])
          rw [hprod_orth]
          split_ifs <;> ring
        simp_rw [hinner]
        rw [Fintype.sum_eq_single x₁ (fun x₂ hx₂ ↦ by simp [hx₂.symm])]
        simp
      rw [horth_sum]
      have hIic_sub : ∀ R_p : D,
          ∀ y : Fin k → Fin (m + 1),
            (∑ σ ∈ Iic R_p.1, (((m + 1 : ℝ)⁻¹) ^ (#σ.parts - #R_p.1.parts)) * etaVec m σ y) =
              ∑ σ : D,
                (if σ.1 ≤ R_p.1 then (((m + 1 : ℝ)⁻¹) ^ (#σ.1.parts - #R_p.1.parts)) else 0) *
                  etaVec m σ.1 y := by
        intro R_p y
        rw [sum_coe_sort D (fun σ ↦
          (if σ ≤ R_p.1 then (((m + 1 : ℝ)⁻¹) ^ (#σ.parts - #R_p.1.parts)) else 0) * etaVec m σ y)]
        refine (sum_congr rfl fun σ hσ ↦ ?_).trans
          (sum_subset (fun σ hσ ↦ hD_lower (mem_Iic.mp hσ) R_p.2) fun σ _ hnot ↦ ?_)
        · have hle_σ : σ ≤ R_p.1 := mem_Iic.mp hσ
          simp only [hle_σ, ↓reduceIte]
        · have hnle_σ : ¬ σ ≤ R_p.1 := mem_Iic.not.mp hnot
          simp only [hnle_σ, ↓reduceIte, zero_mul]
      simp_rw [householder_transform_kroneckerInd m (hD_sub P.2),
        householder_transform_kroneckerInd m (hD_sub Q.2), hIic_sub P, hIic_sub Q]
      have hfub : ∀ (a b : D → ℝ) (u : D → (Fin k → Fin (m + 1)) → ℝ),
          (∑ y, (∑ σ : D, a σ * u σ y) * (∑ τ : D, b τ * u τ y)) =
            ∑ τ : D, (∑ σ : D, a σ * ∑ y, u σ y * u τ y) * b τ := by
        intro a b u
        have h1 : ∀ y, (∑ σ : D, a σ * u σ y) * (∑ τ : D, b τ * u τ y) =
            ∑ τ : D, ∑ σ : D, (a σ * (u σ y * u τ y)) * b τ := fun y ↦ by
          rw [mul_sum]
          refine sum_congr rfl fun τ _ ↦ ?_
          rw [sum_mul]
          exact sum_congr rfl fun σ _ ↦ by ring
        simp_rw [h1]
        rw [sum_comm]
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [sum_comm, sum_mul]
        refine sum_congr rfl fun σ _ ↦ ?_
        rw [← sum_mul, ← mul_sum]
      exact hfub
        (fun σ ↦ if σ.1 ≤ P.1 then ((m + 1 : ℝ)⁻¹) ^ (#σ.1.parts - #P.1.parts) else 0)
        (fun τ ↦ if τ.1 ≤ Q.1 then ((m + 1 : ℝ)⁻¹) ^ (#τ.1.parts - #Q.1.parts) else 0)
        (fun σ y ↦ etaVec m σ.1 y)
    -- 2. Prove `L.det = 1` via Leibniz permutation expansion
    have hdetL : L.det = 1 := by
      rw [Matrix.det_apply]
      have h1_mem : (1 : Equiv.Perm D) ∈ (univ : Finset (Equiv.Perm D)) := mem_univ 1
      rw [← add_sum_erase _ _ h1_mem]
      have h1_val : Equiv.Perm.sign (1 : Equiv.Perm D) •
          ∏ x : D, L ((1 : Equiv.Perm D) x) x = 1 := by
        simp [L]
      have herase0 : ∑ π ∈ (univ : Finset (Equiv.Perm D)).erase 1,
          Equiv.Perm.sign π • ∏ x : D, L (π x) x = 0 := by
        refine sum_eq_zero fun π hπ ↦ ?_
        have hne1 : π ≠ 1 := (mem_erase.mp hπ).1
        have hprod0 : (∏ x : D, L (π x) x) = 0 := by
          by_contra hnz
          have hall_le : ∀ x : D, x.1 ≤ (π x).1 := fun x ↦ by
            have hx_nz : L (π x) x ≠ 0 := fun h0 ↦ hnz (prod_eq_zero (mem_univ x) h0)
            by_contra hnot
            exact hx_nz (by simp only [L, Matrix.of_apply, hnot, ↓reduceIte])
          have hcard_ge : ∀ x : D, #(π x).1.parts ≤ #x.1.parts :=
            fun x ↦ card_parts_le_of_le (hall_le x)
          have hsum_perm : (∑ x : D, #(π x).1.parts) = ∑ x : D, #x.1.parts :=
            Equiv.sum_comp π fun x : D ↦ #x.1.parts
          have hall_eq : ∀ x : D, #x.1.parts = #(π x).1.parts := fun x ↦ by
            have h0 : ∑ y : D, (#y.1.parts - #(π y).1.parts) = 0 := by
              have hadd : (∑ y : D, (#y.1.parts - #(π y).1.parts)) +
                  ∑ y : D, #(π y).1.parts = ∑ y : D, #y.1.parts := by
                rw [← sum_add_distrib]
                exact sum_congr rfl fun y _ ↦ Nat.sub_add_cancel (hcard_ge y)
              omega
            have hx0 := (sum_eq_zero_iff.mp h0) x (mem_univ x)
            have hle := hcard_ge x
            omega
          refine hne1 (Equiv.ext fun x ↦ Subtype.ext ?_)
          exact (eq_of_le_of_card_parts_le (hall_le x) (hall_eq x).le).symm
        rw [hprod0, smul_zero]
      rw [h1_val, herase0, add_zero]
    -- 3. Compute `H.det` via `Matrix.det_blockDiagonal'` over fibers of `singletonVertices`
    let fSing : D → Finset (Fin k) := fun σ ↦ singletonVertices σ.1
    let eFib := Equiv.sigmaFiberEquiv fSing
    let blockMat (S : Finset (Fin k)) :
        Matrix {σ : D // fSing σ = S} {σ : D // fSing σ = S} ℝ :=
      Matrix.of fun σ τ ↦
        ((m + 1 : ℝ) ^ #S) *
          gramEntry ℝ (m : ℝ)
            (mapOrderIso (complFinOrderIso S) (σ.1.1.restrict sdiff_subset))
            (mapOrderIso (complFinOrderIso S) (τ.1.1.restrict sdiff_subset))
    have hH_block : H.submatrix eFib eFib = Matrix.blockDiagonal' blockMat := by
      ext ⟨S₁, σ⟩ ⟨S₂, τ⟩
      simp only [Matrix.submatrix_apply, eFib, Equiv.sigmaFiberEquiv_apply, H, Matrix.of_apply]
      by_cases hS12 : S₁ = S₂
      · subst hS12
        rw [sum_etaVec_mul_etaVec_of_eq m (hD_sub σ.1.2) (hD_sub τ.1.2) σ.2 τ.2,
          Matrix.blockDiagonal'_apply_eq]
        rfl
      · have hne : fSing σ.1 ≠ fSing τ.1 := fun h ↦ hS12 (σ.2.symm.trans (h.trans τ.2))
        rw [sum_etaVec_mul_etaVec_of_ne m (hD_sub σ.1.2) (hD_sub τ.1.2) hne,
          Matrix.blockDiagonal'_apply_ne _ _ _ hS12]
    have hdetH_fibers : H.det = ∏ S : Finset (Fin k), (blockMat S).det := by
      rw [← Matrix.det_reindex_self eFib.symm H]
      change (H.submatrix eFib eFib).det = _
      rw [hH_block, Matrix.det_blockDiagonal']
    -- 4. Evaluate `(blockMat S).det` via bijection with `D₂ #(univ \ S)`
    have hblock_det : ∀ S : Finset (Fin k),
        (blockMat S).det =
          (((m + 1 : ℝ) ^ #S) ^ Fintype.card {σ : D // fSing σ = S}) *
            (gramMatrixSubfamily ℝ m (D₂ #((univ : Finset (Fin k)) \ S))).det := by
      intro S
      let eIso := complFinOrderIso S
      let heq_fib : {σ : D // fSing σ = S} ≃ D₂ #(univ \ S) :=
        { toFun := fun σ ↦
            ⟨mapOrderIso eIso (σ.1.1.restrict sdiff_subset), by
              obtain ⟨hpair, hdj⟩ :=
                restrict_isPairing_compl_of_eq_singletonVertices (hD_sub σ.1.2) σ.2
              exact (hD_fiber S _ hpair).mp (hdj.symm ▸ σ.1.2)⟩
          invFun := fun Q' ↦
            let Q : Finpartition (univ \ S) := (mapOrderIso eIso).symm Q'.1
            have hQ_pair : Q.IsPairing := by
              have hQ'_pair : Q'.1.IsPairing := mem_pairingFinset_iff.mp (hD₂_sub _ Q'.2)
              have hsym : mapOrderIso eIso Q = Q'.1 := (mapOrderIso eIso).apply_symm_apply Q'.1
              exact (isPairing_mapOrderIso_iff eIso Q).mp (hsym ▸ hQ'_pair)
            have hmemD : disjUnionCompl (subset_univ S) (⊥ : Finpartition S) Q ∈ D := by
              refine (hD_fiber S Q hQ_pair).mpr ?_
              rw [(mapOrderIso eIso).apply_symm_apply]
              exact Q'.2
            ⟨⟨disjUnionCompl (subset_univ S) (⊥ : Finpartition S) Q, hmemD⟩, by
              ext x
              dsimp only [fSing]
              rw [mem_singletonVertices_iff, parts_disjUnionCompl, mem_union, mem_bot_iff]
              refine ⟨?_, fun hxS ↦ Or.inl ⟨x, hxS, rfl⟩⟩
              rintro (⟨y, hyS, heq⟩ | hQ)
              · exact (singleton_injective heq) ▸ hyS
              · exfalso
                have h2 := isPairing_iff.mp hQ_pair {x} hQ
                simp at h2⟩
          left_inv := fun σ ↦ by
            apply Subtype.ext; apply Subtype.ext
            simp only [OrderIso.symm_apply_apply]
            exact (restrict_isPairing_compl_of_eq_singletonVertices (hD_sub σ.1.2) σ.2).2
          right_inv := fun Q' ↦ by
            apply Subtype.ext
            set Q : Finpartition (univ \ S) := (mapOrderIso eIso).symm Q'.1
            have hrest : (disjUnionCompl (subset_univ S) (⊥ : Finpartition S) Q).restrict
                sdiff_subset = Q := by
              refine ext_of_part fun x hx ↦ ?_
              rw [part_restrict _ sdiff_subset hx,
                part_disjUnionCompl_of_notMem (subset_univ S) _ _
                  (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2,
                inter_eq_left.mpr (Q.part_subset x)]
            change mapOrderIso eIso ((disjUnionCompl (subset_univ S) (⊥ : Finpartition S)
              Q).restrict sdiff_subset) = Q'.1
            rw [hrest, (mapOrderIso eIso).apply_symm_apply] }
      have hsmul : blockMat S =
          ((m + 1 : ℝ) ^ #S) •
            (gramMatrixSubfamily ℝ m (D₂ #((univ : Finset (Fin k)) \ S))).submatrix
              heq_fib heq_fib := by
        ext σ τ
        simp [blockMat, gramEntry_def, heq_fib, eIso]
      have hdet_sub : ((gramMatrixSubfamily ℝ m (D₂ #((univ : Finset (Fin k)) \ S))).submatrix
          heq_fib heq_fib).det =
          (gramMatrixSubfamily ℝ m (D₂ #((univ : Finset (Fin k)) \ S))).det :=
        Matrix.det_reindex_self heq_fib.symm _
      rw [hsmul, Matrix.det_smul, hdet_sub]
    -- 5. Combine scalar powers and group `S : Finset (Fin k)` by `r = #(univ \ S)`
    rw [hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetL, one_mul, mul_one,
      hdetH_fibers]
    simp_rw [hblock_det]
    rw [prod_mul_distrib]
    congr 1
    · have hpow : ∀ S : Finset (Fin k),
          (((m + 1 : ℝ) ^ #S) ^ Fintype.card {σ : D // fSing σ = S}) =
            (m + 1 : ℝ) ^ (#S * Fintype.card {σ : D // fSing σ = S}) :=
        fun S ↦ (pow_mul _ _ _).symm
      simp_rw [hpow]
      have hprod_pow : ∀ (s : Finset (Finset (Fin k))) (g : Finset (Fin k) → ℕ),
          (∏ S ∈ s, (m + 1 : ℝ) ^ g S) = (m + 1 : ℝ) ^ (∑ S ∈ s, g S) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [prod_insert ha, sum_insert ha, pow_add, ih]
      rw [hprod_pow univ]
      congr 1
      have hsigma : (∑ S : Finset (Fin k), #S * Fintype.card {σ : D // fSing σ = S}) =
          ∑ p : Σ S : Finset (Fin k), {σ : D // fSing σ = S}, #p.1 := by
        rw [Fintype.sum_sigma]
        refine sum_congr rfl fun S _ ↦ ?_
        dsimp only
        rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      rw [hsigma, ← Equiv.sum_comp eFib.symm (fun p ↦ #p.1)]
      have heFib_fst : ∀ σ : D, (eFib.symm σ).1 = singletonVertices σ.1 := fun _ ↦ rfl
      simp_rw [heFib_fst]
      rw [sum_coe_sort D (fun P ↦ #(singletonVertices P))]
      exact sum_congr rfl fun P hP ↦ (card_singletonVertices_eq_two_mul_sub (hD_sub hP)).1
    · let complEquiv : Finset (Fin k) ≃ Finset (Fin k) :=
        { toFun := fun S ↦ univ \ S
          invFun := fun T ↦ univ \ T
          left_inv := fun S ↦ by ext x; simp
          right_inv := fun T ↦ by ext x; simp }
      change (∏ S : Finset (Fin k), (gramMatrixSubfamily ℝ m (D₂ #(complEquiv S))).det) = _
      rw [Equiv.prod_comp complEquiv (fun T ↦ (gramMatrixSubfamily ℝ m (D₂ #T)).det)]
      rw [← prod_fiberwise_of_maps_to (g := Finset.card) (t := range (k + 1))
        (fun T _ ↦ mem_range.mpr
          (Nat.lt_succ_of_le ((card_le_univ T).trans_eq (Fintype.card_fin k))))]
      have hterm_r : ∀ r ∈ range (k + 1),
          (∏ T ∈ univ.filter (fun T : Finset (Fin k) ↦ #T = r),
            (gramMatrixSubfamily ℝ m (D₂ #T)).det) =
            if Even r ∧ r ≠ 0 then
              ((gramMatrixSubfamily ℝ m (D₂ r)).det) ^ (k.choose r)
            else 1 := by
        intro r _
        have hfilt : (univ.filter fun T : Finset (Fin k) ↦ #T = r) =
            powersetCard r (univ : Finset (Fin k)) := by ext; simp [mem_powersetCard]
        rw [hfilt]
        have hcongr : (∏ T ∈ powersetCard r (univ : Finset (Fin k)),
              (gramMatrixSubfamily ℝ m (D₂ #T)).det) =
            ∏ _T ∈ powersetCard r (univ : Finset (Fin k)),
              (gramMatrixSubfamily ℝ m (D₂ r)).det :=
          prod_congr rfl fun T hT ↦ by rw [(mem_powersetCard.mp hT).2]
        rw [hcongr, prod_const, card_powersetCard, card_univ, Fintype.card_fin]
        by_cases hev : Even r ∧ r ≠ 0
        · simp [hev]
        · simp only [hev, ↓reduceIte]
          rw [not_and_or, not_not] at hev
          rcases hev with hodd | rfl
          · have hemp : D₂ r = ∅ := eq_empty_of_forall_notMem fun P hP ↦
              not_isPairing_of_not_even (by simpa using hodd)
                (mem_pairingFinset_iff.mp (hD₂_sub r hP))
            have hdet1 : (gramMatrixSubfamily ℝ m (D₂ r)).det = 1 := by
              rw [hemp]; exact Matrix.det_isEmpty
            rw [hdet1, one_pow]
          · have hdet0 : (gramMatrixSubfamily ℝ m (D₂ 0)).det = 1 := by
              by_cases h0ne : (D₂ 0).Nonempty
              · have hsub0 : Subsingleton (D₂ 0) := ⟨fun P Q ↦ Subtype.ext <| by
                  ext B; refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
                  · obtain ⟨x, _⟩ := P.1.nonempty_of_mem_parts hB; exact Fin.elim0 x
                  · obtain ⟨x, _⟩ := Q.1.nonempty_of_mem_parts hB; exact Fin.elim0 x⟩
                obtain ⟨P₀, hP₀⟩ := h0ne
                let _ : Unique (D₂ 0) := ⟨⟨⟨P₀, hP₀⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
                rw [Matrix.det_unique]
                have hemp_def : ((default : D₂ 0).1 ⊔ (default : D₂ 0).1).parts = ∅ :=
                  eq_empty_of_forall_notMem fun B hB ↦
                    let ⟨x, _⟩ := ((default : D₂ 0).1 ⊔ (default : D₂ 0).1).nonempty_of_mem_parts
                      hB
                    Fin.elim0 x
                rw [gramMatrixSubfamily_apply, hemp_def, card_empty, pow_zero]
              · rw [not_nonempty_iff_eq_empty.mp h0ne]
                exact Matrix.det_isEmpty
            rw [hdet0, one_pow]
      rw [prod_congr rfl hterm_r, ← prod_filter]
      symm
      refine prod_bij (fun l _ ↦ 2 * l)
        (fun l hl ↦ by
          obtain ⟨hl1, hlk⟩ := mem_Icc.mp hl
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨⟨l, by ring⟩, by omega⟩⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun r hr ↦ by
          obtain ⟨hr_rng, ⟨l, rfl⟩, hr0⟩ := mem_filter.mp hr
          have hlt := mem_range.mp hr_rng
          exact ⟨l, mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩)
        (fun _ _ ↦ rfl)
  -- 6. Pull back `ℝ` to `ℤ` via `Int.cast_injective`, then push forward to arbitrary `CommRing R`
  have hint : (gramMatrixSubfamily ℤ (m + 1) D).det =
      ((m + 1 : ℤ) ^ (∑ P ∈ D, (2 * #P.parts - k))) *
        ∏ l ∈ Icc 1 (k / 2),
          ((gramMatrixSubfamily ℤ m (D₂ (2 * l))).det) ^ (k.choose (2 * l)) := by
    apply Int.cast_injective (α := ℝ)
    change (Int.castRingHom ℝ) _ = (Int.castRingHom ℝ) _
    rw [gramMatrixSubfamily_det_intCast D, hreal,
      map_mul, map_pow, map_add, map_natCast, map_one, map_prod]
    congr 1
    refine prod_congr rfl fun l _ ↦ ?_
    rw [map_pow, gramMatrixSubfamily_det_intCast (D₂ (2 * l))]
  rw [← gramMatrixSubfamily_det_intCast (A := R) D, hint,
    map_mul, map_pow, map_add, map_natCast, map_one, map_prod]
  congr 1
  refine prod_congr rfl fun l _ ↦ ?_
  rw [map_pow, gramMatrixSubfamily_det_intCast (A := R) (D₂ (2 * l))]

private lemma isLowerSet_pairOrSingletonFinset (k : ℕ) :
    IsLowerSet (pairOrSingletonFinset k : Set (Finpartition (univ : Finset (Fin k)))) := by
  intro P σ hσP hP
  rw [mem_coe, mem_pairOrSingletonFinset_iff] at hP ⊢
  intro C hC
  obtain ⟨B, hB, hCB⟩ := hσP hC
  exact (card_le_card hCB).trans (hP B hB)

private lemma isLowerSet_ncPairOrSingletonFinset (k : ℕ) :
    IsLowerSet (ncPairOrSingletonFinset k : Set (Finpartition (univ : Finset (Fin k)))) := by
  intro P σ hσP hP
  rw [mem_coe, mem_ncPairOrSingletonFinset_iff] at hP ⊢
  refine ⟨isNoncrossing_iff.mpr fun B hB C hC a ha b hb c hc d hd hab hbc hcd ↦ ?_,
    fun C hC ↦ ?_⟩
  · obtain ⟨B', hB', hBB'⟩ := hσP hB
    obtain ⟨C', hC', hCC'⟩ := hσP hC
    have hB2 : 2 ≤ #B := (card_pair (hab.trans hbc).ne).symm.trans_le
      (card_le_card (insert_subset ha (singleton_subset_iff.mpr hc)))
    have hC2 : 2 ≤ #C := (card_pair (hbc.trans hcd).ne).symm.trans_le
      (card_le_card (insert_subset hb (singleton_subset_iff.mpr hd)))
    have hBeq : B = B' := eq_of_subset_of_card_le hBB' ((hP.2 B' hB').trans hB2)
    have hCeq : C = C' := eq_of_subset_of_card_le hCC' ((hP.2 C' hC').trans hC2)
    rw [hBeq, hCeq]
    exact isNoncrossing_iff.mp hP.1 B' hB' C' hC' a (hBeq ▸ ha) b (hCeq ▸ hb) c (hBeq ▸ hc)
      d (hCeq ▸ hd) hab hbc hcd
  · obtain ⟨B, hB, hCB⟩ := hσP hC
    exact (card_le_card hCB).trans (hP.2 B hB)

private lemma isNoncrossing_disjUnionCompl_bot_iff {k : ℕ} (S : Finset (Fin k))
    (Q : Finpartition (univ \ S)) :
    (disjUnionCompl (subset_univ S) (⊥ : Finpartition S) Q).IsNoncrossing ↔ Q.IsNoncrossing := by
  rw [isNoncrossing_iff, isNoncrossing_iff]
  refine ⟨fun h B hB C hC a ha b hb c hc d hd hab hbc hcd ↦
    h B (mem_union_right _ hB) C (mem_union_right _ hC) a ha b hb c hc d hd hab hbc hcd,
    fun h B hB C hC a ha b hb c hc d hd hab hbc hcd ↦ ?_⟩
  have hBQ : B ∈ Q.parts := by
    rcases mem_union.mp hB with hbot | hQ
    · obtain ⟨x, _, rfl⟩ := mem_bot_iff.mp hbot
      exact False.elim ((hab.trans hbc).ne ((mem_singleton.mp ha).trans (mem_singleton.mp hc).symm))
    · exact hQ
  have hCQ : C ∈ Q.parts := by
    rcases mem_union.mp hC with hbot | hQ
    · obtain ⟨x, _, rfl⟩ := mem_bot_iff.mp hbot
      exact False.elim ((hbc.trans hcd).ne ((mem_singleton.mp hb).trans (mem_singleton.mp hd).symm))
    · exact hQ
  exact h B hBQ C hCQ a ha b hb c hc d hd hab hbc hcd

/-- **Singleton-splitting Gram determinant reduction on `P_12(k)`**: for every commutative ring
`R`, `k : ℕ`, and `m : ℕ` (`N = m + 1 ≥ 1`),
`det G_{P_12(k), m + 1} = (m + 1) ^ a_k * ∏ l ∈ Icc 1 (k / 2), (det G_{P_2(2l), m}) ^ C(k, 2l)`. -/
theorem det_gramMatrixSubfamily_pairOrSingleton_succ {R : Type*} [CommRing R] (k m : ℕ) :
    (gramMatrixSubfamily R (m + 1) (pairOrSingletonFinset k)).det =
      ((m + 1 : R) ^ (∑ P ∈ pairOrSingletonFinset k, (2 * #P.parts - k))) *
        ∏ l ∈ Icc 1 (k / 2),
          ((gramMatrixSubfamily R m (pairingFinset (2 * l))).det) ^ (k.choose (2 * l)) := by
  refine det_gramMatrixSubfamily_of_pairOrSingleton_lowerSet m Subset.rfl
    (isLowerSet_pairOrSingletonFinset k) (fun _ ↦ Subset.rfl) (fun S Q hQ ↦ ?_)
  rw [mem_pairOrSingletonFinset_iff, mem_pairingFinset_iff, isPairing_mapOrderIso_iff]
  have hlhs : ∀ B ∈ (disjUnionCompl (subset_univ S) (⊥ : Finpartition S) Q).parts, #B ≤ 2 := by
    intro B hB
    rcases mem_union.mp hB with hbot | hQp
    · obtain ⟨x, _, rfl⟩ := mem_bot_iff.mp hbot; simp
    · rw [isPairing_iff.mp hQ B hQp]
  exact ⟨fun _ ↦ hQ, fun _ ↦ hlhs⟩

/-- **Singleton-splitting Gram determinant reduction on `NC_12(k)`**: for every commutative ring
`R`, `k : ℕ`, and `m : ℕ` (`N = m + 1 ≥ 1`), `det G_{NC_12(k), m + 1}` equals
`(m + 1) ^ a_k * ∏ l ∈ Icc 1 (k / 2), (det G_{NC_2(2l), m}) ^ C(k, 2l)`. -/
theorem det_gramMatrixSubfamily_ncPairOrSingleton_succ {R : Type*} [CommRing R] (k m : ℕ) :
    (gramMatrixSubfamily R (m + 1) (ncPairOrSingletonFinset k)).det =
      ((m + 1 : R) ^ (∑ P ∈ ncPairOrSingletonFinset k, (2 * #P.parts - k))) *
        ∏ l ∈ Icc 1 (k / 2),
          ((gramMatrixSubfamily R m (ncPairingFinset (2 * l))).det) ^ (k.choose (2 * l)) := by
  have hsub1 : ncPairOrSingletonFinset k ⊆ pairOrSingletonFinset k := fun P hP ↦
    mem_pairOrSingletonFinset_iff.mpr (mem_ncPairOrSingletonFinset_iff.mp hP).2
  have hsub2 : ∀ n, ncPairingFinset n ⊆ pairingFinset n := fun n P hP ↦
    mem_pairingFinset_iff.mpr (mem_ncPairingFinset_iff.mp hP).2
  refine det_gramMatrixSubfamily_of_pairOrSingleton_lowerSet m hsub1
    (isLowerSet_ncPairOrSingletonFinset k) hsub2 (fun S Q hQ ↦ ?_)
  rw [mem_ncPairOrSingletonFinset_iff, mem_ncPairingFinset_iff,
    isNoncrossing_disjUnionCompl_bot_iff, isNoncrossing_mapOrderIso_iff, isPairing_mapOrderIso_iff]
  have hlhs2 : ∀ B ∈ (disjUnionCompl (subset_univ S) (⊥ : Finpartition S) Q).parts, #B ≤ 2 := by
    intro B hB
    rcases mem_union.mp hB with hbot | hQp
    · obtain ⟨x, _, rfl⟩ := mem_bot_iff.mp hbot; simp
    · rw [isPairing_iff.mp hQ B hQp]
  exact ⟨fun ⟨hnc, _⟩ ↦ ⟨hnc, hQ⟩, fun ⟨hnc, _⟩ ↦ ⟨hnc, hlhs2⟩⟩

end SingletonSplitting

end Finpartition
