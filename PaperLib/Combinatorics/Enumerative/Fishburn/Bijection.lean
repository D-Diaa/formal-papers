/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.Fishburn.IsoClass
public import PaperLib.Combinatorics.Enumerative.Fishburn.Matrix

import Mathlib.Tactic.FinCases

/-!
# Fishburn's Bijection and Jelínek's Self-Dual Restriction

Constructive proof of Fishburn's bijection between isomorphism classes of finite interval orders
($(2+2)$-free posets) of size `n` and Fishburn matrices of total size `n`, together with duality
equivariance `M(Pᵒᵈ) = M(P).antitranspose` and Jelínek's restriction to a bijection between
self-dual interval orders of reduced size `n` and self-dual Fishburn matrices of reduced size `n`.

## Main definitions

- `PaperLib.Combinatorics.posetCellFinset`, `PaperLib.Combinatorics.posetToMatrix`,
  `PaperLib.Combinatorics.posetToFishburn`: canonical Fishburn matrix associated to a finite
  $(2+2)$-free poset.
- `PaperLib.Combinatorics.MatrixPosetElem`, `PaperLib.Combinatorics.matrixPosetSigmaEquiv`:
  canonical interval order reconstructed from a Fishburn matrix `M`.
- `PaperLib.Combinatorics.posetOrderIsoMatrixPosetElem`: explicit order isomorphism
  `α ≃o MatrixPosetElem (posetToFishburn hα)`.
- `PaperLib.Combinatorics.fishburnEquiv`: bundled equivalence
  `PaperLib.Order.IntervalOrderClass n ≃ PaperLib.Combinatorics.FixedFishburnMatrix n`.
- `PaperLib.Combinatorics.jelinekSelfDualEquiv`: bundled equivalence
  `PaperLib.Order.SelfDualIntervalOrder n ≃`
  `PaperLib.Combinatorics.FixedSelfDualFishburnMatrix n`.

## Main results

- `PaperLib.Combinatorics.posetToMatrix_isFishburn`,
  `PaperLib.Combinatorics.posetToMatrix_totalSum`,
  `PaperLib.Combinatorics.posetToMatrix_reducedSize`,
  `PaperLib.Combinatorics.posetToFishburn_eq_of_orderIso`,
  `PaperLib.Combinatorics.posetToFishburn_dual`: properties, size preservation, isomorphism
  invariance, and duality equivariance of the forward map.
- `PaperLib.Combinatorics.MatrixPosetElem.isIntervalOrder`,
  `PaperLib.Combinatorics.MatrixPosetElem.magnitude_eq`,
  `PaperLib.Combinatorics.MatrixPosetElem.level_val`,
  `PaperLib.Combinatorics.MatrixPosetElem.uplevel_val`,
  `PaperLib.Combinatorics.MatrixPosetElem.posetToFishburn_eq`,
  `PaperLib.Combinatorics.MatrixPosetElem.isSelfDual_of_antiSelfDual`: inverse poset
  reconstruction and round-trip identities.
- `PaperLib.Combinatorics.fishburnEquiv_dual`,
  `PaperLib.Combinatorics.fishburnEquiv_isSelfDual_iff`,
  `PaperLib.Combinatorics.fishburnEquiv_reducedSize`,
  `PaperLib.Combinatorics.card_intervalOrderClass_eq_card_fixedFishburnMatrix`,
  `PaperLib.Combinatorics.card_selfDualIntervalOrder_eq_card_fixedSelfDualFishburnMatrix`:
  Fishburn's and Jelínek's bijective enumerations.

## References

- P. C. Fishburn, *Intransitive indifference with unequal indifference intervals*,
  J. Math. Psych. **7** (1970), 144–149, doi:10.1016/0022-2496(70)90062-3.
- M. Bousquet-Mélou, A. Claesson, M. Dukes, and S. Kitaev, *$(2+2)$-free posets, ascent
  sequences and pattern avoiding permutations*, J. Combin. Theory Ser. A **117** (2010),
  884–909, doi:10.1016/j.jcta.2009.12.007.
- V. Jelínek, *Counting general and self-dual interval orders*, J. Combin. Theory Ser. A **119**
  (2012), 599–614, doi:10.1016/j.jcta.2011.11.010.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511805967.
- W. T. Trotter, *Combinatorics and Partially Ordered Sets*, Johns Hopkins University Press,
  Baltimore, MD, 2001, doi:10.56021/9780801844256.
-/

public section

open Finset OrderDual

namespace PaperLib.Combinatorics

section ForwardMap

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α] [DecidableLT α]

/-- The finset of elements of `α` having level `i` and up-level `j`. -/
@[expose]
noncomputable def posetCellFinset (hα : PaperLib.Order.IsTwoPlusTwoFree α)
    (i j : Fin (PaperLib.Order.magnitude α)) : Finset α :=
  Finset.univ.filter fun x : α ↦
    PaperLib.Order.level α x = i ∧ PaperLib.Order.uplevel hα x = j

@[simp]
theorem mem_posetCellFinset (hα : PaperLib.Order.IsTwoPlusTwoFree α)
    {i j : Fin (PaperLib.Order.magnitude α)} {x : α} :
    x ∈ posetCellFinset hα i j ↔
      PaperLib.Order.level α x = i ∧ PaperLib.Order.uplevel hα x = j := by
  simp [posetCellFinset]

/-- The matrix counting elements of a finite $(2+2)$-free poset by `(level, uplevel)`. -/
@[expose]
noncomputable def posetToMatrix (hα : PaperLib.Order.IsTwoPlusTwoFree α) :
    _root_.Matrix (Fin (PaperLib.Order.magnitude α)) (Fin (PaperLib.Order.magnitude α)) ℕ :=
  _root_.Matrix.of fun i j ↦ (posetCellFinset hα i j).card

theorem posetToMatrix_def (hα : PaperLib.Order.IsTwoPlusTwoFree α) :
    posetToMatrix hα = _root_.Matrix.of fun i j ↦ (posetCellFinset hα i j).card := by
  rfl

@[simp]
theorem posetToMatrix_apply (hα : PaperLib.Order.IsTwoPlusTwoFree α)
    (i j : Fin (PaperLib.Order.magnitude α)) :
    posetToMatrix hα i j = (posetCellFinset hα i j).card := by
  rfl

/-- `posetToMatrix hα` is a Fishburn matrix. -/
theorem posetToMatrix_isFishburn (hα : PaperLib.Order.IsTwoPlusTwoFree α) :
    PaperLib.Matrix.IsFishburn (posetToMatrix hα) := by
  rw [PaperLib.Matrix.isFishburn_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [posetToMatrix_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_posetCellFinset] at hx
    have hle := PaperLib.Order.level_le_uplevel hα x
    rw [hx.1, hx.2] at hle
    exact (not_le_of_gt hij) hle
  · obtain ⟨x, hx⟩ := PaperLib.Order.exists_level_eq hα i
    refine ⟨PaperLib.Order.uplevel hα x, ?_⟩
    rw [posetToMatrix_apply]
    exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨x, (mem_posetCellFinset hα).mpr ⟨hx, rfl⟩⟩)
  · obtain ⟨x, hx⟩ := PaperLib.Order.exists_uplevel_eq hα j
    refine ⟨PaperLib.Order.level α x, ?_⟩
    rw [posetToMatrix_apply]
    exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨x, (mem_posetCellFinset hα).mpr ⟨rfl, hx⟩⟩)

/-- Bundled Fishburn matrix of a finite $(2+2)$-free poset. -/
@[expose]
noncomputable def posetToFishburn (hα : PaperLib.Order.IsTwoPlusTwoFree α) :
    FishburnMatrix (PaperLib.Order.magnitude α) :=
  ⟨posetToMatrix hα, posetToMatrix_isFishburn hα⟩

@[simp]
theorem posetToFishburn_toMatrix (hα : PaperLib.Order.IsTwoPlusTwoFree α) :
    (posetToFishburn hα).toMatrix = posetToMatrix hα := by
  rfl

private lemma sum_posetCellFinset_card (hα : PaperLib.Order.IsTwoPlusTwoFree α)
    (P : Fin (PaperLib.Order.magnitude α) → Fin (PaperLib.Order.magnitude α) → Prop)
    [DecidableRel P] :
    ∑ i : Fin (PaperLib.Order.magnitude α), ∑ j : Fin (PaperLib.Order.magnitude α),
        (if P i j then (posetCellFinset hα i j).card else 0) =
      (Finset.univ.filter fun x : α ↦
        P (PaperLib.Order.level α x) (PaperLib.Order.uplevel hα x)).card := by
  classical
  have h1 : ∀ i j : Fin (PaperLib.Order.magnitude α),
      (if P i j then (posetCellFinset hα i j).card else 0) =
        ∑ x : α, if P i j ∧ PaperLib.Order.level α x = i ∧
          PaperLib.Order.uplevel hα x = j then 1 else 0 := by
    intro i j
    by_cases hp : P i j
    · simp only [hp, ite_true, true_and, posetCellFinset, Finset.card_filter]
    · simp only [hp, ite_false, false_and, Finset.sum_const_zero]
  simp_rw [h1]
  have hswap : ∀ x : α,
      (∑ i : Fin (PaperLib.Order.magnitude α), ∑ j : Fin (PaperLib.Order.magnitude α),
        if P i j ∧ PaperLib.Order.level α x = i ∧
          PaperLib.Order.uplevel hα x = j then (1 : ℕ) else 0) =
      if P (PaperLib.Order.level α x) (PaperLib.Order.uplevel hα x) then 1 else 0 := by
    intro x
    have hinner : ∀ i : Fin (PaperLib.Order.magnitude α),
        (∑ j : Fin (PaperLib.Order.magnitude α),
          if P i j ∧ PaperLib.Order.level α x = i ∧
            PaperLib.Order.uplevel hα x = j then (1 : ℕ) else 0) =
        if PaperLib.Order.level α x = i ∧ P i (PaperLib.Order.uplevel hα x) then 1 else 0 := by
      intro i
      rw [Finset.sum_eq_single (PaperLib.Order.uplevel hα x)]
      · by_cases hi : PaperLib.Order.level α x = i <;>
          by_cases hp : P i (PaperLib.Order.uplevel hα x) <;>
          simp [hi, hp]
      · intro j _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    rw [Finset.sum_eq_single (PaperLib.Order.level α x)]
    · by_cases hp : P (PaperLib.Order.level α x) (PaperLib.Order.uplevel hα x) <;> simp [hp]
    · intro i _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  calc ∑ i : Fin (PaperLib.Order.magnitude α), ∑ j : Fin (PaperLib.Order.magnitude α),
          ∑ x : α, (if P i j ∧ PaperLib.Order.level α x = i ∧
            PaperLib.Order.uplevel hα x = j then 1 else 0)
      = ∑ i : Fin (PaperLib.Order.magnitude α), ∑ x : α,
          ∑ j : Fin (PaperLib.Order.magnitude α),
          (if P i j ∧ PaperLib.Order.level α x = i ∧
            PaperLib.Order.uplevel hα x = j then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : α, ∑ i : Fin (PaperLib.Order.magnitude α),
          ∑ j : Fin (PaperLib.Order.magnitude α),
          (if P i j ∧ PaperLib.Order.level α x = i ∧
            PaperLib.Order.uplevel hα x = j then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ x : α, if P (PaperLib.Order.level α x) (PaperLib.Order.uplevel hα x) then 1 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ hswap x
    _ = (Finset.univ.filter fun x : α ↦
          P (PaperLib.Order.level α x) (PaperLib.Order.uplevel hα x)).card := by
        rw [Finset.card_filter]

/-- Total sum of `posetToMatrix hα` equals `Fintype.card α`. -/
theorem posetToMatrix_totalSum (hα : PaperLib.Order.IsTwoPlusTwoFree α) :
    PaperLib.Matrix.totalSum (posetToMatrix hα) = Fintype.card α := by
  rw [PaperLib.Matrix.totalSum_def]
  have h := sum_posetCellFinset_card hα (fun _ _ ↦ True)
  simpa using h

/-- Reduced size of `posetToMatrix hα` equals `PaperLib.Order.reducedSize hα`. -/
theorem posetToMatrix_reducedSize (hα : PaperLib.Order.IsTwoPlusTwoFree α) :
    PaperLib.Matrix.reducedSize (posetToMatrix hα) = PaperLib.Order.reducedSize hα := by
  rw [PaperLib.Matrix.reducedSize_def, PaperLib.Order.reducedSize_def]
  exact sum_posetCellFinset_card hα
    (fun i j ↦ i.val + j.val + 1 ≤ PaperLib.Order.magnitude α)

private lemma sigma_fishburn_ext {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (A : FishburnMatrix n₁) (B : FishburnMatrix n₂)
    (hab : ∀ (i : Fin n₁) (j : Fin n₁), A i j = B (i.cast h) (j.cast h)) :
    (⟨n₁, A⟩ : Σ m : ℕ, FishburnMatrix m) = ⟨n₂, B⟩ := by
  subst h
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext i j
  exact hab i j

/-- Order-isomorphism invariance of `posetToFishburn` as a sigma pair `(magnitude, matrix)`. -/
theorem posetToFishburn_eq_of_orderIso {β : Type*} [Fintype β] [DecidableEq β] [PartialOrder β]
    [DecidableLT β] (e : α ≃o β) (hα : PaperLib.Order.IsTwoPlusTwoFree α) :
    (⟨PaperLib.Order.magnitude β,
        posetToFishburn ((PaperLib.Order.isTwoPlusTwoFree_iff_of_orderIso e).mp hα)⟩ :
        Σ m : ℕ, FishburnMatrix m) =
      ⟨PaperLib.Order.magnitude α, posetToFishburn hα⟩ := by
  have hm : PaperLib.Order.magnitude β = PaperLib.Order.magnitude α :=
    (PaperLib.Order.magnitude_eq_of_orderIso e).symm
  refine sigma_fishburn_ext hm _ _ fun i j ↦ ?_
  simp only [posetToFishburn_toMatrix, posetToMatrix_apply]
  refine Finset.card_bij (fun y _ ↦ e.symm y) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro y hy
    rw [mem_posetCellFinset] at hy ⊢
    have hl : (PaperLib.Order.level α (e.symm y)).val = (PaperLib.Order.level β y).val := by
      simpa using (PaperLib.Order.level_orderIso e (e.symm y)).symm
    have hu : (PaperLib.Order.uplevel hα (e.symm y)).val =
        (PaperLib.Order.uplevel
          ((PaperLib.Order.isTwoPlusTwoFree_iff_of_orderIso e).mp hα) y).val := by
      simpa using (PaperLib.Order.uplevel_orderIso e hα (e.symm y)).symm
    exact ⟨Fin.ext (hl.trans (congrArg Fin.val hy.1)),
      Fin.ext (hu.trans (congrArg Fin.val hy.2))⟩
  · intro x hx
    rw [mem_posetCellFinset] at hx
    refine ⟨e x, (mem_posetCellFinset _).mpr ?_, e.symm_apply_apply x⟩
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · rw [PaperLib.Order.level_orderIso e x, hx.1]; rfl
    · rw [PaperLib.Order.uplevel_orderIso e hα x, hx.2]; rfl

/-- Order-duality flips `posetToFishburn` by antitranspose. -/
theorem posetToFishburn_dual (hα : PaperLib.Order.IsTwoPlusTwoFree α) :
    (⟨PaperLib.Order.magnitude αᵒᵈ,
        posetToFishburn ((PaperLib.Order.isTwoPlusTwoFree_dual_iff α).mpr hα)⟩ :
        Σ m : ℕ, FishburnMatrix m) =
      ⟨PaperLib.Order.magnitude α, (posetToFishburn hα).dual⟩ := by
  have hm : PaperLib.Order.magnitude αᵒᵈ = PaperLib.Order.magnitude α :=
    PaperLib.Order.magnitude_dual hα
  refine sigma_fishburn_ext hm _ _ fun i j ↦ ?_
  simp only [posetToFishburn_toMatrix, posetToMatrix_apply, FishburnMatrix.dual_toMatrix,
    _root_.Matrix.antitranspose_apply]
  refine Finset.card_bij (fun y _ ↦ ofDual y) ?_ ?_ ?_
  · intro y hy
    rw [mem_posetCellFinset] at hy ⊢
    have hl : (PaperLib.Order.level αᵒᵈ y).val =
        (PaperLib.Order.uplevel hα (ofDual y)).rev.val :=
      PaperLib.Order.level_toDual hα (ofDual y)
    have hu :
        (PaperLib.Order.uplevel ((PaperLib.Order.isTwoPlusTwoFree_dual_iff α).mpr hα) y).val =
        (PaperLib.Order.level α (ofDual y)).rev.val :=
      PaperLib.Order.uplevel_toDual hα (ofDual y)
    have hli : (PaperLib.Order.uplevel hα (ofDual y)).rev.val = (i.cast hm).val :=
      hl.symm.trans (congrArg Fin.val hy.1)
    have huj : (PaperLib.Order.level α (ofDual y)).rev.val = (j.cast hm).val :=
      hu.symm.trans (congrArg Fin.val hy.2)
    have hl' : PaperLib.Order.level α (ofDual y) = (j.cast hm).rev := by
      have := congrArg Fin.rev (Fin.ext huj)
      simpa using this
    have hu' : PaperLib.Order.uplevel hα (ofDual y) = (i.cast hm).rev := by
      have := congrArg Fin.rev (Fin.ext hli)
      simpa using this
    exact ⟨hl', hu'⟩
  · intro y₁ _ y₂ _ h
    exact OrderDual.ofDual.injective h
  · intro x hx
    rw [mem_posetCellFinset] at hx
    refine ⟨toDual x, (mem_posetCellFinset _).mpr ?_, rfl⟩
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · rw [PaperLib.Order.level_toDual hα x, hx.2]
      simp
    · rw [PaperLib.Order.uplevel_toDual hα x, hx.1]
      simp

end ForwardMap

section InverseConstruction

variable {m : ℕ}

/-- Canonical elements of the interval order reconstructed from a Fishburn matrix `M`. -/
@[ext]
structure MatrixPosetElem (M : FishburnMatrix m) where
  /-- Level coordinate (`0 ≤ row < m`). -/
  row : Fin m
  /-- Up-level coordinate (`0 ≤ col < m`). -/
  col : Fin m
  /-- Index within cell `(row, col)` (`0 ≤ idx < M row col`). -/
  idx : Fin (M row col)
  deriving DecidableEq

/-- Equivalence between `MatrixPosetElem M` and its dependent sigma representation. -/
@[expose]
def matrixPosetSigmaEquiv (M : FishburnMatrix m) :
    MatrixPosetElem M ≃ Σ ij : Fin m × Fin m, Fin (M ij.1 ij.2) where
  toFun a := ⟨(a.row, a.col), a.idx⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

instance (M : FishburnMatrix m) : Fintype (MatrixPosetElem M) :=
  Fintype.ofEquiv _ (matrixPosetSigmaEquiv M).symm

/-- Total cardinality of `MatrixPosetElem M` equals `PaperLib.Matrix.totalSum M.toMatrix`. -/
theorem MatrixPosetElem.card_eq_totalSum (M : FishburnMatrix m) :
    Fintype.card (MatrixPosetElem M) = PaperLib.Matrix.totalSum M.toMatrix := by
  rw [Fintype.card_congr (matrixPosetSigmaEquiv M), Fintype.card_sigma,
    Fintype.sum_prod_type, PaperLib.Matrix.totalSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_fin, fishburnMatrix_apply]

/-- Every element of `MatrixPosetElem M` satisfies `a.row ≤ a.col` by upper triangularity. -/
theorem MatrixPosetElem.row_le_col {M : FishburnMatrix m} (a : MatrixPosetElem M) :
    a.row ≤ a.col := by
  by_contra hlt
  have hzero : M a.row a.col = 0 :=
    ((PaperLib.Matrix.isFishburn_iff M.toMatrix).mp M.isFishburn).1 (not_le.mp hlt)
  have hlt0 : a.idx.val < M a.row a.col := a.idx.isLt
  omega

instance (M : FishburnMatrix m) : PartialOrder (MatrixPosetElem M) where
  le a b := a = b ∨ a.col < b.row
  lt a b := a.col < b.row
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (hab.trans_le (b.row_le_col.trans_lt hbc).le)
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inr hab, ?_⟩
      rintro (heq | hba)
      · subst heq
        exact (not_lt_of_ge b.row_le_col) hab
      · exact (not_lt_of_ge a.row_le_col) (hab.trans (b.row_le_col.trans_lt hba))
    · rintro ⟨rfl | hab, hnot⟩
      · exact False.elim (hnot (Or.inl rfl))
      · exact hab
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    · rcases hba with rfl | hba
      · rfl
      · exact False.elim ((not_lt_of_ge a.row_le_col) (hab.trans (b.row_le_col.trans_lt hba)))

instance (M : FishburnMatrix m) : DecidableRel (α := MatrixPosetElem M) (· ≤ ·) :=
  fun a b ↦ inferInstanceAs (Decidable (a = b ∨ a.col < b.row))

instance (M : FishburnMatrix m) : DecidableRel (α := MatrixPosetElem M) (· < ·) :=
  fun a b ↦ inferInstanceAs (Decidable (a.col < b.row))

@[simp, grind =]
theorem MatrixPosetElem.le_iff {M : FishburnMatrix m} (a b : MatrixPosetElem M) :
    a ≤ b ↔ a = b ∨ a.col < b.row := by
  rfl

@[simp, grind =]
theorem MatrixPosetElem.lt_iff {M : FishburnMatrix m} (a b : MatrixPosetElem M) :
    a < b ↔ a.col < b.row := by
  rfl

/-- `MatrixPosetElem M` is an interval order (represented by `[a.row, a.col]` in `ℕ`). -/
theorem MatrixPosetElem.isIntervalOrder (M : FishburnMatrix m) :
    PaperLib.Order.IsIntervalOrder (MatrixPosetElem M) := by
  rw [PaperLib.Order.isIntervalOrder_def]
  exact ⟨ℕ, inferInstance, fun a ↦ a.row.val, fun a ↦ a.col.val,
    fun a ↦ a.row_le_col, fun _ _ ↦ Iff.rfl⟩

/-- `MatrixPosetElem M` is $(2+2)$-free. -/
theorem MatrixPosetElem.isTwoPlusTwoFree (M : FishburnMatrix m) :
    PaperLib.Order.IsTwoPlusTwoFree (MatrixPosetElem M) :=
  (MatrixPosetElem.isIntervalOrder M).isTwoPlusTwoFree

private def matDownSet (M : FishburnMatrix m) (i : Fin m) : Finset (MatrixPosetElem M) :=
  Finset.univ.filter fun b ↦ b.col < i

private def matUpSet (M : FishburnMatrix m) (j : Fin m) : Finset (MatrixPosetElem M) :=
  Finset.univ.filter fun b ↦ j < b.row

private lemma finStrictDownSet_matrixPosetElem {M : FishburnMatrix m} (a : MatrixPosetElem M) :
    PaperLib.Order.finStrictDownSet a = matDownSet M a.row := by
  ext b
  simp [matDownSet]

private lemma finStrictUpSet_matrixPosetElem {M : FishburnMatrix m} (a : MatrixPosetElem M) :
    PaperLib.Order.finStrictUpSet a = matUpSet M a.col := by
  ext b
  simp [matUpSet]

private lemma matDownSet_strictMono (M : FishburnMatrix m) : StrictMono (matDownSet M) := by
  intro i₁ i₂ hlt
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb ↦ ?_, fun heq ↦ ?_⟩
  · simp only [matDownSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hb.trans hlt
  · obtain ⟨r, hr⟩ := ((PaperLib.Matrix.isFishburn_iff M.toMatrix).mp M.isFishburn).2.2 i₁
    let b : MatrixPosetElem M := ⟨r, i₁, ⟨0, Nat.pos_of_ne_zero hr⟩⟩
    have hb2 : b ∈ matDownSet M i₂ := by
      simp [matDownSet, b, hlt]
    rw [← heq] at hb2
    simp [matDownSet, b] at hb2

private lemma matUpSet_strictAnti (M : FishburnMatrix m) : StrictAnti (matUpSet M) := by
  intro j₁ j₂ hlt
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb ↦ ?_, fun heq ↦ ?_⟩
  · simp only [matUpSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact hlt.trans hb
  · obtain ⟨c, hc⟩ := ((PaperLib.Matrix.isFishburn_iff M.toMatrix).mp M.isFishburn).2.1 j₂
    let b : MatrixPosetElem M := ⟨j₂, c, ⟨0, Nat.pos_of_ne_zero hc⟩⟩
    have hb1 : b ∈ matUpSet M j₁ := by
      simp [matUpSet, b, hlt]
    rw [← heq] at hb1
    simp [matUpSet, b] at hb1

private lemma strictDownSetsFinset_matrixPosetElem (M : FishburnMatrix m) :
    PaperLib.Order.strictDownSetsFinset (MatrixPosetElem M) =
      Finset.univ.image (matDownSet M) := by
  ext s
  simp only [PaperLib.Order.mem_strictDownSetsFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.row, (finStrictDownSet_matrixPosetElem a).symm⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := ((PaperLib.Matrix.isFishburn_iff M.toMatrix).mp M.isFishburn).2.1 i
    exact ⟨⟨i, c, ⟨0, Nat.pos_of_ne_zero hc⟩⟩, finStrictDownSet_matrixPosetElem _⟩

private lemma strictUpSetsFinset_matrixPosetElem (M : FishburnMatrix m) :
    PaperLib.Order.strictUpSetsFinset (MatrixPosetElem M) = Finset.univ.image (matUpSet M) := by
  ext s
  simp only [PaperLib.Order.mem_strictUpSetsFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.col, (finStrictUpSet_matrixPosetElem a).symm⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨r, hr⟩ := ((PaperLib.Matrix.isFishburn_iff M.toMatrix).mp M.isFishburn).2.2 j
    exact ⟨⟨r, j, ⟨0, Nat.pos_of_ne_zero hr⟩⟩, finStrictUpSet_matrixPosetElem _⟩

/-- Magnitude of `MatrixPosetElem M` equals `m`. -/
@[simp]
theorem MatrixPosetElem.magnitude_eq (M : FishburnMatrix m) :
    PaperLib.Order.magnitude (MatrixPosetElem M) = m := by
  rw [PaperLib.Order.magnitude_def, strictDownSetsFinset_matrixPosetElem,
    Finset.card_image_of_injective _ (matDownSet_strictMono M).injective, Finset.card_fin]

/-- Level of `a : MatrixPosetElem M` equals `a.row`. -/
@[simp]
theorem MatrixPosetElem.level_val (M : FishburnMatrix m) (a : MatrixPosetElem M) :
    (PaperLib.Order.level (MatrixPosetElem M) a).val = a.row.val := by
  rw [PaperLib.Order.level_val_eq, strictDownSetsFinset_matrixPosetElem,
    finStrictDownSet_matrixPosetElem]
  have himg : (Finset.univ.image (matDownSet M)).filter (· ⊂ matDownSet M a.row) =
      (Finset.univ.filter (· < a.row)).image (matDownSet M) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hss⟩
      exact ⟨i, (matDownSet_strictMono M).lt_iff_lt.mp hss, rfl⟩
    · rintro ⟨i, hlt, rfl⟩
      exact ⟨⟨i, rfl⟩, (matDownSet_strictMono M).lt_iff_lt.mpr hlt⟩
  rw [himg, Finset.card_image_of_injective _ (matDownSet_strictMono M).injective]
  have hrange : (Finset.univ.filter (· < a.row)).image Fin.val = Finset.range a.row.val := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hi, hik⟩ ↦ hik ▸ hi, fun hk ↦ ⟨⟨k, hk.trans a.row.isLt⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hrange, Finset.card_range]

/-- Up-level of `a : MatrixPosetElem M` equals `a.col`. -/
theorem MatrixPosetElem.uplevel_val (M : FishburnMatrix m) (a : MatrixPosetElem M) :
    (PaperLib.Order.uplevel (MatrixPosetElem.isTwoPlusTwoFree M) a).val = a.col.val := by
  rw [PaperLib.Order.uplevel_val, PaperLib.Order.upLevelRaw_val_eq,
    strictUpSetsFinset_matrixPosetElem, finStrictUpSet_matrixPosetElem]
  have himg : (Finset.univ.image (matUpSet M)).filter (matUpSet M a.col ⊂ ·) =
      (Finset.univ.filter (· < a.col)).image (matUpSet M) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hss⟩
      exact ⟨j, (matUpSet_strictAnti M).lt_iff_gt.mp hss, rfl⟩
    · rintro ⟨j, hlt, rfl⟩
      exact ⟨⟨j, rfl⟩, (matUpSet_strictAnti M).lt_iff_gt.mpr hlt⟩
  rw [himg, Finset.card_image_of_injective _ (matUpSet_strictAnti M).injective]
  have hrange : (Finset.univ.filter (· < a.col)).image Fin.val = Finset.range a.col.val := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨_, hj, hjk⟩ ↦ hjk ▸ hj, fun hk ↦ ⟨⟨k, hk.trans a.col.isLt⟩, hk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hrange, Finset.card_range]

/-- Applying `posetToFishburn` to `MatrixPosetElem M` recovers `⟨m, M⟩`. -/
theorem MatrixPosetElem.posetToFishburn_eq (M : FishburnMatrix m) :
    (⟨PaperLib.Order.magnitude (MatrixPosetElem M),
        posetToFishburn (MatrixPosetElem.isTwoPlusTwoFree M)⟩ :
        Σ d : ℕ, FishburnMatrix d) = ⟨m, M⟩ := by
  have hm : PaperLib.Order.magnitude (MatrixPosetElem M) = m :=
    MatrixPosetElem.magnitude_eq M
  refine sigma_fishburn_ext hm _ _ fun i j ↦ ?_
  simp only [posetToFishburn_toMatrix, posetToMatrix_apply]
  have heq : posetCellFinset (MatrixPosetElem.isTwoPlusTwoFree M) i j =
      (Finset.univ : Finset (Fin (M (i.cast hm) (j.cast hm)))).image
        (fun k ↦ ⟨i.cast hm, j.cast hm, k⟩) := by
    ext a
    simp only [mem_posetCellFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hl, hu⟩
      have hr : a.row = i.cast hm :=
        Fin.ext ((MatrixPosetElem.level_val M a).symm.trans (congrArg Fin.val hl))
      have hc : a.col = j.cast hm :=
        Fin.ext ((MatrixPosetElem.uplevel_val M a).symm.trans (congrArg Fin.val hu))
      rcases a with ⟨r, c, idx⟩
      dsimp at hr hc
      subst hr hc
      exact ⟨idx, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨Fin.ext (MatrixPosetElem.level_val M _),
        Fin.ext (MatrixPosetElem.uplevel_val M _)⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ hk
    cases hk
    rfl

/-- If `M` is a self-dual Fishburn matrix, then `MatrixPosetElem M.toFishburnMatrix` is a
self-dual poset. -/
theorem MatrixPosetElem.isSelfDual_of_antiSelfDual (M : SelfDualFishburnMatrix m) :
    PaperLib.Order.IsSelfDualPoset (MatrixPosetElem M.toFishburnMatrix) := by
  have hsd : ∀ i j : Fin m, M.toFishburnMatrix j.rev i.rev = M.toFishburnMatrix i j :=
    fun i j ↦ (PaperLib.Matrix.isAntiSelfDual_iff_forall M.toMatrix).mp M.isAntiSelfDual i j
  have hsd' : ∀ i j : Fin m, M.toFishburnMatrix i j = M.toFishburnMatrix j.rev i.rev :=
    fun i j ↦ (hsd i j).symm
  let φ : MatrixPosetElem M.toFishburnMatrix → MatrixPosetElem M.toFishburnMatrix :=
    fun a ↦ ⟨a.col.rev, a.row.rev, a.idx.cast (hsd' a.row a.col)⟩
  have hφ_inv : ∀ a, φ (φ a) = a := by
    rintro ⟨r, c, k⟩
    refine MatrixPosetElem.ext (by simp [φ]) (by simp [φ]) ?_
    exact (Fin.heq_ext_iff (by simp [φ])).mpr rfl
  rw [PaperLib.Order.isSelfDualPoset_iff]
  refine ⟨⟨⟨fun a ↦ toDual (φ a), fun a ↦ φ (ofDual a), hφ_inv, fun a ↦ by
    change toDual (φ (φ (ofDual a))) = a
    rw [hφ_inv]; rfl⟩, ?_⟩⟩
  intro a b
  change φ b ≤ φ a ↔ a ≤ b
  rw [MatrixPosetElem.le_iff, MatrixPosetElem.le_iff]
  have hrow_col : (φ b).col < (φ a).row ↔ a.col < b.row := by
    simp [φ, Fin.rev_lt_rev]
  have heq_iff : φ b = φ a ↔ a = b := by
    constructor
    · intro h
      have := congrArg φ h
      rw [hφ_inv, hφ_inv] at this
      exact this.symm
    · intro h
      rw [h]
  rw [hrow_col, heq_iff]

end InverseConstruction

section Bijections

/-- Canonical order isomorphism from any finite $(2+2)$-free poset `α` to
`MatrixPosetElem (posetToFishburn hα)`. -/
noncomputable def posetOrderIsoMatrixPosetElem {α : Type*} [Fintype α] [DecidableEq α]
    [PartialOrder α] [DecidableLT α] (hα : PaperLib.Order.IsTwoPlusTwoFree α) :
    α ≃o MatrixPosetElem (posetToFishburn hα) :=
  let M := posetToFishburn hα
  let eCell : ∀ i j : Fin (PaperLib.Order.magnitude α),
      { x : α // x ∈ posetCellFinset hα i j } ≃ Fin (M i j) := fun i j ↦
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, fishburnMatrix_apply, posetToFishburn_toMatrix,
        posetToMatrix_apply]))
  let f : α → MatrixPosetElem M := fun x ↦
    ⟨PaperLib.Order.level α x, PaperLib.Order.uplevel hα x,
      eCell _ _ ⟨x, (mem_posetCellFinset hα).mpr ⟨rfl, rfl⟩⟩⟩
  let g : MatrixPosetElem M → α := fun a ↦ ((eCell a.row a.col).symm a.idx).1
  have hleft : ∀ x, g (f x) = x := fun x ↦ by
    change ((eCell _ _).symm (eCell _ _ ⟨x, _⟩)).1 = x
    rw [(eCell _ _).symm_apply_apply]
  have hcell_val : ∀ {i₁ i₂ j₁ j₂ : Fin (PaperLib.Order.magnitude α)},
      i₁ = i₂ → j₁ = j₂ →
      ∀ (x : α) (hx1 : x ∈ posetCellFinset hα i₁ j₁) (hx2 : x ∈ posetCellFinset hα i₂ j₂),
      (eCell i₁ j₁ ⟨x, hx1⟩).val = (eCell i₂ j₂ ⟨x, hx2⟩).val := by
    intro i₁ i₂ j₁ j₂ hi hj x hx1 hx2
    subst hi hj
    rfl
  have hright : ∀ a, f (g a) = a := fun a ↦ by
    have hmem := ((eCell a.row a.col).symm a.idx).2
    rw [mem_posetCellFinset] at hmem
    rcases hmem with ⟨hl, hu⟩
    have hm_eq : M (PaperLib.Order.level α (g a)) (PaperLib.Order.uplevel hα (g a)) =
        M a.row a.col := by
      rw [hl, hu]
    refine MatrixPosetElem.ext hl hu ((Fin.heq_ext_iff hm_eq).mpr ?_)
    have hval := hcell_val hl hu (g a)
      ((mem_posetCellFinset hα).mpr ⟨rfl, rfl⟩)
      ((eCell a.row a.col).symm a.idx).2
    have hsub : (⟨g a, ((eCell a.row a.col).symm a.idx).2⟩ :
        { x : α // x ∈ posetCellFinset hα a.row a.col }) = (eCell a.row a.col).symm a.idx :=
      Subtype.ext rfl
    change (eCell (PaperLib.Order.level α (g a)) (PaperLib.Order.uplevel hα (g a))
      ⟨g a, (mem_posetCellFinset hα).mpr ⟨rfl, rfl⟩⟩).val = a.idx.val
    rw [hval, hsub, (eCell a.row a.col).apply_symm_apply]
  have hinj : Function.Injective f := fun x₁ x₂ h ↦ by
    have := congrArg g h
    rwa [hleft, hleft] at this
  { toFun := f
    invFun := g
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := by
      intro x y
      change f x ≤ f y ↔ x ≤ y
      rw [MatrixPosetElem.le_iff, hinj.eq_iff, le_iff_eq_or_lt]
      refine or_congr_right ?_
      change (PaperLib.Order.uplevel hα x).val < (PaperLib.Order.level α y).val ↔ x < y
      exact (PaperLib.Order.lt_iff_uplevel_lt_level hα x y).symm }

/-- **Fishburn's bijection**: for every `n`, isomorphism classes of interval orders of size `n`
biject with Fishburn matrices of total size `n`. -/
noncomputable def fishburnEquiv (n : ℕ) :
    PaperLib.Order.IntervalOrderClass n ≃ FixedFishburnMatrix n where
  toFun C := Quotient.liftOn C
    (fun P ↦
      ⟨PaperLib.Order.magnitude P.1.Elem, posetToFishburn P.2.isTwoPlusTwoFree, by
        rw [posetToFishburn_toMatrix, posetToMatrix_totalSum, PaperLib.Order.FinPoset.card_elem]⟩)
    fun P Q ⟨e⟩ ↦ by
      refine FixedFishburnMatrix.ext_of_sigma ?_
      exact (posetToFishburn_eq_of_orderIso e P.2.isTwoPlusTwoFree).symm
  invFun A :=
    let M := A.matrix
    let σ : MatrixPosetElem M ≃ Fin n :=
      Fintype.equivFinOfCardEq (by rw [MatrixPosetElem.card_eq_totalSum, A.totalSum_eq])
    let P : PaperLib.Order.FinPoset n := PaperLib.Order.FinPoset.ofOrder inferInstance σ
    have hP : PaperLib.Order.IsIntervalOrder P.Elem := by
      rw [PaperLib.Order.isIntervalOrder_iff_isTwoPlusTwoFree,
        PaperLib.Order.isTwoPlusTwoFree_iff_of_orderIso
          (PaperLib.Order.FinPoset.ofOrderIso inferInstance σ)]
      exact MatrixPosetElem.isTwoPlusTwoFree M
    PaperLib.Order.IntervalOrderClass.mk ⟨P, hP⟩
  left_inv C := by
    induction C using Quotient.ind with
    | _ P =>
      change PaperLib.Order.IntervalOrderClass.mk _ = PaperLib.Order.IntervalOrderClass.mk P
      rw [PaperLib.Order.IntervalOrderClass.mk_eq_mk_iff]
      let hP2 := P.2.isTwoPlusTwoFree
      let M := posetToFishburn hP2
      let σ : MatrixPosetElem M ≃ Fin n :=
        Fintype.equivFinOfCardEq (by
          rw [MatrixPosetElem.card_eq_totalSum, posetToFishburn_toMatrix,
            posetToMatrix_totalSum, PaperLib.Order.FinPoset.card_elem])
      have e1 := PaperLib.Order.FinPoset.ofOrderIso
        (inferInstance : PartialOrder (MatrixPosetElem M)) σ
      have e2 := (posetOrderIsoMatrixPosetElem hP2).symm
      exact ⟨e1.trans e2⟩
  right_inv A := by
    rcases A with ⟨m, M, hsum⟩
    refine FixedFishburnMatrix.ext_of_sigma ?_
    let σ : MatrixPosetElem M ≃ Fin n :=
      Fintype.equivFinOfCardEq (by rw [MatrixPosetElem.card_eq_totalSum, hsum])
    have e1 := PaperLib.Order.FinPoset.ofOrderIso
      (inferInstance : PartialOrder (MatrixPosetElem M)) σ
    have h1 := posetToFishburn_eq_of_orderIso e1.symm (MatrixPosetElem.isTwoPlusTwoFree M)
    have h2 := MatrixPosetElem.posetToFishburn_eq M
    exact h1.trans h2

@[simp]
theorem fishburnEquiv_mk {n : ℕ} (P : PaperLib.Order.FinIntervalOrder n) :
    (fishburnEquiv n (PaperLib.Order.IntervalOrderClass.mk P)).toSigma =
      ⟨PaperLib.Order.magnitude P.1.Elem, posetToFishburn P.2.isTwoPlusTwoFree⟩ := by
  rfl

/-- `fishburnEquiv` intertwines poset duality with matrix antitranspose. -/
@[simp]
theorem fishburnEquiv_dual {n : ℕ} (C : PaperLib.Order.IntervalOrderClass n) :
    (fishburnEquiv n C.dual).toSigma =
      ⟨(fishburnEquiv n C).dim, (fishburnEquiv n C).matrix.dual⟩ := by
  induction C using Quotient.ind with
  | _ P =>
    change (fishburnEquiv n (PaperLib.Order.IntervalOrderClass.mk P).dual).toSigma =
      ⟨(fishburnEquiv n (PaperLib.Order.IntervalOrderClass.mk P)).dim,
        (fishburnEquiv n (PaperLib.Order.IntervalOrderClass.mk P)).matrix.dual⟩
    rw [PaperLib.Order.IntervalOrderClass.dual_mk, fishburnEquiv_mk]
    have h1 := posetToFishburn_eq_of_orderIso P.1.elemDualOrderIso.symm
      ((PaperLib.Order.isTwoPlusTwoFree_dual_iff P.1.Elem).mpr P.2.isTwoPlusTwoFree)
    have h2 := posetToFishburn_dual P.2.isTwoPlusTwoFree
    exact h1.trans h2

/-- An interval order isomorphism class is self-dual if and only if its Fishburn matrix is
self-dual under antitranspose. -/
theorem fishburnEquiv_isSelfDual_iff {n : ℕ} (C : PaperLib.Order.IntervalOrderClass n) :
    C.IsSelfDual ↔ PaperLib.Matrix.IsAntiSelfDual (fishburnEquiv n C).matrix.toMatrix := by
  rw [PaperLib.Order.IntervalOrderClass.isSelfDual_iff_dual_eq,
    ← (fishburnEquiv n).apply_eq_iff_eq]
  constructor
  · intro h
    have h1 : (fishburnEquiv n C.dual).toSigma = (fishburnEquiv n C).toSigma :=
      congrArg FixedFishburnMatrix.toSigma h
    rw [fishburnEquiv_dual] at h1
    exact (FishburnMatrix.dual_eq_self_iff _).mp (eq_of_heq (Sigma.ext_iff.mp h1).2)
  · intro h
    refine FixedFishburnMatrix.ext_of_sigma ?_
    rw [fishburnEquiv_dual]
    exact Sigma.ext rfl (heq_of_eq ((FishburnMatrix.dual_eq_self_iff _).mpr h))

/-- Reduced size of `fishburnEquiv n C` equals `C.reducedSize`. -/
theorem fishburnEquiv_reducedSize {n : ℕ} (C : PaperLib.Order.IntervalOrderClass n) :
    PaperLib.Matrix.reducedSize (fishburnEquiv n C).matrix.toMatrix = C.reducedSize := by
  induction C using Quotient.ind with
  | _ P =>
    change PaperLib.Matrix.reducedSize
        (fishburnEquiv n (PaperLib.Order.IntervalOrderClass.mk P)).matrix.toMatrix =
      (PaperLib.Order.IntervalOrderClass.mk P).reducedSize
    rw [PaperLib.Order.IntervalOrderClass.reducedSize_mk]
    exact posetToMatrix_reducedSize P.2.isTwoPlusTwoFree

/-- Number of interval order isomorphism classes of size `n` equals the number of Fishburn
matrices of total size `n`. -/
theorem card_intervalOrderClass_eq_card_fixedFishburnMatrix (n : ℕ) :
    Fintype.card (PaperLib.Order.IntervalOrderClass n) = Fintype.card (FixedFishburnMatrix n) :=
  Fintype.card_congr (fishburnEquiv n)

private lemma selfDualFishburn_sigma_ext_of_eq {n₁ n₂ : ℕ}
    {A : SelfDualFishburnMatrix n₁} {B : SelfDualFishburnMatrix n₂}
    (h : (⟨n₁, A.toFishburnMatrix⟩ : Σ d : ℕ, FishburnMatrix d) = ⟨n₂, B.toFishburnMatrix⟩) :
    (⟨n₁, A⟩ : Σ d : ℕ, SelfDualFishburnMatrix d) = ⟨n₂, B⟩ := by
  obtain ⟨hn, hA⟩ := Sigma.ext_iff.mp h
  have h' : n₁ = n₂ := hn
  subst h'
  have hA' : A.toFishburnMatrix = B.toFishburnMatrix := eq_of_heq hA
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext i j
  exact congrFun (congrFun (congrArg FishburnMatrix.toMatrix hA') i) j

private noncomputable def jelinekToFun (n : ℕ)
    (C : PaperLib.Order.SelfDualIntervalOrder n) : FixedSelfDualFishburnMatrix n :=
  let A := fishburnEquiv C.size.1 C.isoClass
  have hsd : PaperLib.Matrix.IsAntiSelfDual A.matrix.toMatrix :=
    (fishburnEquiv_isSelfDual_iff C.isoClass).mp C.isSelfDual
  have hred : PaperLib.Matrix.reducedSize A.matrix.toMatrix = n := by
    dsimp [A]
    rw [fishburnEquiv_reducedSize, C.reducedSize_eq]
  ⟨A.dim, ⟨A.matrix.toMatrix, A.matrix.isFishburn, hsd⟩, hred⟩

private noncomputable def jelinekInvFun (n : ℕ)
    (B : FixedSelfDualFishburnMatrix n) : PaperLib.Order.SelfDualIntervalOrder n :=
  let M := B.matrix
  let k := PaperLib.Matrix.totalSum M.toMatrix
  let σ : MatrixPosetElem M.toFishburnMatrix ≃ Fin k :=
    Fintype.equivFinOfCardEq (MatrixPosetElem.card_eq_totalSum M.toFishburnMatrix)
  let P : PaperLib.Order.FinPoset k := PaperLib.Order.FinPoset.ofOrder inferInstance σ
  have e1 : P.Elem ≃o MatrixPosetElem M.toFishburnMatrix :=
    PaperLib.Order.FinPoset.ofOrderIso inferInstance σ
  have hP : PaperLib.Order.IsIntervalOrder P.Elem := by
    rw [PaperLib.Order.isIntervalOrder_iff_isTwoPlusTwoFree,
      PaperLib.Order.isTwoPlusTwoFree_iff_of_orderIso e1]
    exact MatrixPosetElem.isTwoPlusTwoFree M.toFishburnMatrix
  have hsd : PaperLib.Order.IsSelfDualPoset P.Elem :=
    (PaperLib.Order.isSelfDualPoset_iff_of_orderIso e1).mpr
      (MatrixPosetElem.isSelfDual_of_antiSelfDual M)
  have hred : PaperLib.Order.reducedSize hP.isTwoPlusTwoFree = n := by
    have h1 := posetToFishburn_eq_of_orderIso e1.symm
      (MatrixPosetElem.isTwoPlusTwoFree M.toFishburnMatrix)
    have h2 := MatrixPosetElem.posetToFishburn_eq M.toFishburnMatrix
    have h12 := h1.trans h2
    have hmat : ∀ {d₁ d₂ : ℕ} {A₁ : FishburnMatrix d₁} {A₂ : FishburnMatrix d₂},
        (⟨d₁, A₁⟩ : Σ d, FishburnMatrix d) = ⟨d₂, A₂⟩ →
          PaperLib.Matrix.reducedSize A₁.toMatrix =
            PaperLib.Matrix.reducedSize A₂.toMatrix := by
      intro d₁ d₂ A₁ A₂ h
      obtain ⟨hd, hA⟩ := Sigma.ext_iff.mp h
      have hd' : d₁ = d₂ := hd
      subst hd'
      cases eq_of_heq hA
      rfl
    rw [← posetToMatrix_reducedSize hP.isTwoPlusTwoFree, ← posetToFishburn_toMatrix,
      hmat h12]
    exact B.reducedSize_eq
  PaperLib.Order.SelfDualIntervalOrder.ofFinIntervalOrder ⟨P, hP⟩ hsd hred

private lemma jelinek_left_inv (n : ℕ) (C : PaperLib.Order.SelfDualIntervalOrder n) :
    jelinekInvFun n (jelinekToFun n C) = C := by
  rcases C with ⟨⟨k, hk⟩, C, hsdC, hredC⟩
  induction C using Quotient.ind with
  | _ P =>
    have hsdP : PaperLib.Order.IsSelfDualPoset P.1.Elem := hsdC
    have hredP : PaperLib.Order.reducedSize P.2.isTwoPlusTwoFree = n := hredC
    dsimp only [jelinekInvFun, jelinekToFun]
    refine ((PaperLib.Order.SelfDualIntervalOrder.ofFinIntervalOrder_eq_iff
        _ _ _ P hsdP hredP).mpr ?_).trans
      (PaperLib.Order.SelfDualIntervalOrder.ext rfl HEq.rfl)
    let A := fishburnEquiv k (PaperLib.Order.IntervalOrderClass.mk P)
    let M : SelfDualFishburnMatrix A.dim := ⟨A.matrix.toMatrix, A.matrix.isFishburn,
      (fishburnEquiv_isSelfDual_iff (PaperLib.Order.IntervalOrderClass.mk P)).mp hsdC⟩
    let σ : MatrixPosetElem M.toFishburnMatrix ≃ Fin (PaperLib.Matrix.totalSum M.toMatrix) :=
      Fintype.equivFinOfCardEq (MatrixPosetElem.card_eq_totalSum M.toFishburnMatrix)
    have e1 := PaperLib.Order.FinPoset.ofOrderIso
      (inferInstance : PartialOrder (MatrixPosetElem M.toFishburnMatrix)) σ
    have e2 : MatrixPosetElem M.toFishburnMatrix ≃o MatrixPosetElem A.matrix :=
      ⟨⟨fun a ↦ ⟨a.row, a.col, a.idx⟩, fun a ↦ ⟨a.row, a.col, a.idx⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    have e3 := (posetOrderIsoMatrixPosetElem P.2.isTwoPlusTwoFree).symm
    exact ⟨(e1.trans e2).trans e3⟩

private lemma jelinek_right_inv (n : ℕ) (B : FixedSelfDualFishburnMatrix n) :
    jelinekToFun n (jelinekInvFun n B) = B := by
  rcases B with ⟨m, M, hred⟩
  refine FixedSelfDualFishburnMatrix.ext_of_sigma ?_
  dsimp only [jelinekToFun, jelinekInvFun]
  let k := PaperLib.Matrix.totalSum M.toMatrix
  let σ : MatrixPosetElem M.toFishburnMatrix ≃ Fin k :=
    Fintype.equivFinOfCardEq (MatrixPosetElem.card_eq_totalSum M.toFishburnMatrix)
  let P : PaperLib.Order.FinPoset k := PaperLib.Order.FinPoset.ofOrder inferInstance σ
  have e1 : P.Elem ≃o MatrixPosetElem M.toFishburnMatrix :=
    PaperLib.Order.FinPoset.ofOrderIso inferInstance σ
  have h1 := posetToFishburn_eq_of_orderIso e1.symm
    (MatrixPosetElem.isTwoPlusTwoFree M.toFishburnMatrix)
  have h2 := MatrixPosetElem.posetToFishburn_eq M.toFishburnMatrix
  exact selfDualFishburn_sigma_ext_of_eq (h1.trans h2)

/-- **Jelínek's self-dual bijection**: for every `n`, isomorphism classes of self-dual interval
orders of reduced size `n` biject with self-dual Fishburn matrices of reduced size `n`. -/
noncomputable def jelinekSelfDualEquiv (n : ℕ) :
    PaperLib.Order.SelfDualIntervalOrder n ≃ FixedSelfDualFishburnMatrix n where
  toFun := jelinekToFun n
  invFun := jelinekInvFun n
  left_inv := jelinek_left_inv n
  right_inv := jelinek_right_inv n

/-- **Main enumeration correspondence (`|\mathcal{I}(n)| = |\mathcal{M}(n)|`)**: the number of
self-dual interval orders of reduced size `n` equals the number of self-dual Fishburn matrices of
reduced size `n`. -/
theorem card_selfDualIntervalOrder_eq_card_fixedSelfDualFishburnMatrix (n : ℕ) :
    Fintype.card (PaperLib.Order.SelfDualIntervalOrder n) =
      Fintype.card (FixedSelfDualFishburnMatrix n) :=
  Fintype.card_congr (jelinekSelfDualEquiv n)

end Bijections

section Witnesses

/-- `vPoset3` (`1 + 2` V-poset) maps under Fishburn's bijection to a non-self-dual Fishburn
matrix. -/
theorem fishburnEquiv_vPoset3_not_isAntiSelfDual :
    ¬ PaperLib.Matrix.IsAntiSelfDual
      (fishburnEquiv 3 (PaperLib.Order.IntervalOrderClass.mk
        ⟨PaperLib.Order.vPoset3, PaperLib.Order.vPoset3_isIntervalOrder⟩)).matrix.toMatrix := by
  rw [← fishburnEquiv_isSelfDual_iff, PaperLib.Order.IntervalOrderClass.isSelfDual_mk]
  exact PaperLib.Order.vPoset3_not_isSelfDual

/-- `finChainPoset 3` maps under Fishburn's bijection to a self-dual Fishburn matrix. -/
theorem fishburnEquiv_finChain3_isAntiSelfDual :
    PaperLib.Matrix.IsAntiSelfDual
      (fishburnEquiv 3 (PaperLib.Order.IntervalOrderClass.mk
        ⟨PaperLib.Order.finChainPoset 3,
          PaperLib.Order.finChainPoset_isIntervalOrder 3⟩)).matrix.toMatrix := by
  rw [← fishburnEquiv_isSelfDual_iff, PaperLib.Order.IntervalOrderClass.isSelfDual_mk]
  exact PaperLib.Order.finChainPoset_isSelfDual 3

-- The 1-element chain and 2-element chain yield two distinct self-dual interval orders of
-- reduced size `1` (matching `[[1]]` and `[[1, 0], [0, 1]]` in `FixedSelfDualFishburnMatrix 1`).
example : ∃ x y : PaperLib.Order.SelfDualIntervalOrder 1, x ≠ y := by
  let M1 : SelfDualFishburnMatrix 1 :=
    ⟨_root_.Matrix.of fun _ _ ↦ 1,
      (PaperLib.Matrix.isFishburn_iff _).mpr
        ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
         fun i ↦ ⟨0, by simp⟩, fun j ↦ ⟨0, by simp⟩⟩,
      by rw [PaperLib.Matrix.isAntiSelfDual_iff_forall]; intro i j; fin_cases i; fin_cases j; rfl⟩
  let M2 : SelfDualFishburnMatrix 2 :=
    ⟨selfDualWitness2, selfDualWitness2_isFishburn, selfDualWitness2_isAntiSelfDual⟩
  have h1 : PaperLib.Matrix.reducedSize M1.toMatrix = 1 := by
    rw [PaperLib.Matrix.reducedSize_def]
    decide
  have h2 : PaperLib.Matrix.reducedSize M2.toMatrix = 1 := by
    rw [PaperLib.Matrix.reducedSize_def]
    simp [M2]
  refine ⟨(jelinekSelfDualEquiv 1).symm ⟨1, M1, h1⟩,
    (jelinekSelfDualEquiv 1).symm ⟨2, M2, h2⟩, fun h ↦ ?_⟩
  have h' := (jelinekSelfDualEquiv 1).symm.injective h
  have hd := congrArg (fun z : FixedSelfDualFishburnMatrix 1 ↦ z.dim) h'
  simp at hd

end Witnesses

end PaperLib.Combinatorics
