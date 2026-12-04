/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.MatroidColoring.RainbowCircuit

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Bounded Rainbow Circuits, Families, and Theta-Circuit Pairs

This module develops a parameterized theory of cardinality-bounded rainbow circuits, disjoint
rainbow circuit and cycle pairs, finite bounded-overlap rainbow circuit and cycle families, and
matroid theta-subsets paired with disjoint rainbow circuits under standard Lean axioms.

## Main definitions

- `PaperLib.Matroid.IsBoundedRainbowCircuit`: a rainbow circuit of `(M, c)` with `C.encard ≤ b`.
- `PaperLib.Matroid.IsRainbowCircuitPair`, `PaperLib.Matroid.IsRainbowCyclePair`: disjoint pairs
  of rainbow circuits and rainbow cycles.
- `PaperLib.Matroid.IsBoundedRainbowCircuitPair`, `PaperLib.Matroid.IsBoundedRainbowCyclePair`,
  `PaperLib.Matroid.HasBoundedRainbowCircuitPair`: disjoint rainbow circuit and cycle pairs with
  total extended cardinality at most `b`.
- `PaperLib.Matroid.IsBoundedRainbowCircuitFamily`, `PaperLib.Matroid.IsBoundedRainbowCycleFamily`,
  `PaperLib.Matroid.HasBoundedRainbowCircuitFamily`: `[Fintype ι]`-indexed families of rainbow
  circuits or cycles with pointwise overlap at most `m` and cardinality sum at most `b`.
- `PaperLib.Matroid.IsThetaSubset`, `PaperLib.Matroid.IsRainbowThetaCircuitPair`,
  `PaperLib.Matroid.IsBoundedRainbowThetaCircuitPair`: matroid theta-subsets and disjoint rainbow
  theta-circuit pairs satisfying `C.encard + 2 * Θ.encard ≤ b`.

## Main results

- `PaperLib.Matroid.IsRainbowCyclePair.exists_isRainbowCircuitPair`,
  `PaperLib.Matroid.IsBoundedRainbowCyclePair.exists_isBoundedRainbowCircuitPair`,
  `PaperLib.Matroid.IsBoundedRainbowCycleFamily.exists_isBoundedRainbowCircuitFamily`:
  cycle-to-circuit reductions for pairs and families.
- `PaperLib.Matroid.IsBoundedRainbowCircuitPair.isBoundedRainbowCircuitFamily_replicate`,
  `PaperLib.Matroid.IsBoundedRainbowCircuitPair.isBoundedRainbowCircuitFamily_fin4`,
  `PaperLib.Matroid.HasBoundedRainbowCircuitPair.hasBoundedRainbowCircuitFamily_fin4`:
  replication of bounded rainbow circuit pairs into bounded-overlap families.
- `PaperLib.Matroid.IsBoundedRainbowCircuitFamily.exists_card_mul_encard_le`,
  `PaperLib.Matroid.IsBoundedRainbowCircuitFamily.exists_isBoundedRainbowCircuit_div`,
  `PaperLib.Matroid.IsBoundedRainbowCircuitFamily.exists_two_mul_encard_le_of_fin4`:
  averaging bounds extracting a bounded rainbow circuit from a family.
- `PaperLib.Matroid.isThetaSubset_iff_exists_partition`,
  `PaperLib.Matroid.isBoundedRainbowThetaCircuitPair_two_mul_iff_ncard`,
  `PaperLib.Matroid.IsBoundedRainbowThetaCircuitPair.hasBoundedRainbowCircuitFamily_fin4`:
  three-branch partition characterization of theta-subsets, `ℕ`-cardinality equivalence, and
  extraction of `(2, b)`-bounded `Fin 4` rainbow circuit families.

## References

- James Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI `10.1093/acprof:oso/9780198566946.001.0001`.
- Béla Bollobás, *Modern Graph Theory*, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- Jack Edmonds, *Minimum partition of a matroid into independent subsets*,
  J. Res. Nat. Bur. Standards Sect. B 69B (1965), 67–72,
  DOI `10.6028/jres.069b.004`.
- Richard A. Brualdi, *Comments on bases in dependence structures*,
  Bull. Austral. Math. Soc. 1 (1969), 161–167,
  DOI `10.1017/s000497270004140x`.
-/

public section

open Set Function
open _root_.Matroid
open scoped BigOperators symmDiff

namespace PaperLib.Matroid

/-! ### 1. Bounded Rainbow Circuits and Disjoint Pairs -/

section BoundedPairs

variable {α γ : Type*}

/-- A subset `C` is a `b`-bounded rainbow circuit of `(M, c)` if `C` is a rainbow circuit of
`(M, c)` and `C.encard ≤ b`. -/
def IsBoundedRainbowCircuit (M : Matroid α) (c : α → γ) (b : ℕ∞) (C : Set α) : Prop :=
  IsRainbowCircuit M c C ∧ C.encard ≤ b

/-- Logical characterization of `PaperLib.Matroid.IsBoundedRainbowCircuit`. -/
theorem isBoundedRainbowCircuit_iff {M : Matroid α} {c : α → γ} {b : ℕ∞} {C : Set α} :
    IsBoundedRainbowCircuit M c b C ↔ IsRainbowCircuit M c C ∧ C.encard ≤ b :=
  Iff.rfl

theorem IsBoundedRainbowCircuit.isRainbowCircuit {M : Matroid α} {c : α → γ} {b : ℕ∞}
    {C : Set α} (h : IsBoundedRainbowCircuit M c b C) : IsRainbowCircuit M c C :=
  h.left

theorem IsBoundedRainbowCircuit.encard_le {M : Matroid α} {c : α → γ} {b : ℕ∞} {C : Set α}
    (h : IsBoundedRainbowCircuit M c b C) : C.encard ≤ b :=
  h.right

theorem IsBoundedRainbowCircuit.mono {M : Matroid α} {c : α → γ} {b₁ b₂ : ℕ∞} {C : Set α}
    (h : IsBoundedRainbowCircuit M c b₁ C) (hb : b₁ ≤ b₂) :
    IsBoundedRainbowCircuit M c b₂ C :=
  ⟨h.left, h.right.trans hb⟩

@[simp]
theorem isBoundedRainbowCircuit_top_iff {M : Matroid α} {c : α → γ} {C : Set α} :
    IsBoundedRainbowCircuit M c ⊤ C ↔ IsRainbowCircuit M c C :=
  ⟨fun h ↦ h.left, fun h ↦ ⟨h, le_top⟩⟩

@[simp]
theorem not_isBoundedRainbowCircuit_zero {M : Matroid α} {c : α → γ} {C : Set α} :
    ¬ IsBoundedRainbowCircuit M c 0 C := by
  rintro ⟨hC, hle⟩
  have hne : C.Nonempty := hC.isCircuit.nonempty
  have hpos : (0 : ℕ∞) < C.encard := Set.encard_pos.mpr hne
  exact absurd (hpos.trans_le hle) (lt_irrefl 0)

theorem isBoundedRainbowCircuit_coe_iff_ncard {M : Matroid α} [M.Finite] {c : α → γ}
    {b : ℕ} {C : Set α} :
    IsBoundedRainbowCircuit M c (b : ℕ∞) C ↔ IsRainbowCircuit M c C ∧ C.ncard ≤ b := by
  refine ⟨fun ⟨hC, hle⟩ ↦ ⟨hC, ?_⟩, fun ⟨hC, hle⟩ ↦ ⟨hC, ?_⟩⟩
  · have hfin : C.Finite := M.ground_finite.subset hC.isCircuit.subset_ground
    rw [← hfin.cast_ncard_eq, Nat.cast_le] at hle
    exact hle
  · have hfin : C.Finite := M.ground_finite.subset hC.isCircuit.subset_ground
    rw [← hfin.cast_ncard_eq, Nat.cast_le]
    exact hle

/-- A pair `(C₁, C₂)` is a rainbow circuit pair of `(M, c)` if `C₁` and `C₂` are disjoint rainbow
circuits of `(M, c)`. -/
def IsRainbowCircuitPair (M : Matroid α) (c : α → γ) (C₁ C₂ : Set α) : Prop :=
  IsRainbowCircuit M c C₁ ∧ IsRainbowCircuit M c C₂ ∧ Disjoint C₁ C₂

/-- Logical characterization of `PaperLib.Matroid.IsRainbowCircuitPair`. -/
theorem isRainbowCircuitPair_iff {M : Matroid α} {c : α → γ} {C₁ C₂ : Set α} :
    IsRainbowCircuitPair M c C₁ C₂ ↔
      IsRainbowCircuit M c C₁ ∧ IsRainbowCircuit M c C₂ ∧ Disjoint C₁ C₂ :=
  Iff.rfl

theorem IsRainbowCircuitPair.isRainbowCircuit_left {M : Matroid α} {c : α → γ} {C₁ C₂ : Set α}
    (h : IsRainbowCircuitPair M c C₁ C₂) : IsRainbowCircuit M c C₁ :=
  h.left

theorem IsRainbowCircuitPair.isRainbowCircuit_right {M : Matroid α} {c : α → γ} {C₁ C₂ : Set α}
    (h : IsRainbowCircuitPair M c C₁ C₂) : IsRainbowCircuit M c C₂ :=
  h.right.left

theorem IsRainbowCircuitPair.disjoint {M : Matroid α} {c : α → γ} {C₁ C₂ : Set α}
    (h : IsRainbowCircuitPair M c C₁ C₂) : Disjoint C₁ C₂ :=
  h.right.right

theorem IsRainbowCircuitPair.symm {M : Matroid α} {c : α → γ} {C₁ C₂ : Set α}
    (h : IsRainbowCircuitPair M c C₁ C₂) : IsRainbowCircuitPair M c C₂ C₁ :=
  ⟨h.isRainbowCircuit_right, h.isRainbowCircuit_left, h.disjoint.symm⟩

/-- A pair `(S₁, S₂)` is a rainbow cycle pair of `(M, c)` if `S₁` and `S₂` are disjoint rainbow
cycles of `(M, c)`. -/
def IsRainbowCyclePair (M : Matroid α) (c : α → γ) (S₁ S₂ : Set α) : Prop :=
  IsRainbowCycle M c S₁ ∧ IsRainbowCycle M c S₂ ∧ Disjoint S₁ S₂

/-- Logical characterization of `PaperLib.Matroid.IsRainbowCyclePair`. -/
theorem isRainbowCyclePair_iff {M : Matroid α} {c : α → γ} {S₁ S₂ : Set α} :
    IsRainbowCyclePair M c S₁ S₂ ↔
      IsRainbowCycle M c S₁ ∧ IsRainbowCycle M c S₂ ∧ Disjoint S₁ S₂ :=
  Iff.rfl

theorem IsRainbowCyclePair.symm {M : Matroid α} {c : α → γ} {S₁ S₂ : Set α}
    (h : IsRainbowCyclePair M c S₁ S₂) : IsRainbowCyclePair M c S₂ S₁ :=
  ⟨h.right.left, h.left, h.right.right.symm⟩

theorem IsRainbowCyclePair.exists_isRainbowCircuitPair {M : Matroid α} {c : α → γ}
    {S₁ S₂ : Set α} (h : IsRainbowCyclePair M c S₁ S₂) :
    ∃ C₁ ⊆ S₁, ∃ C₂ ⊆ S₂, IsRainbowCircuitPair M c C₁ C₂ := by
  obtain ⟨hS₁, hS₂, hdisj⟩ := h
  obtain ⟨C₁, hC₁S, hC₁⟩ := hS₁.exists_isRainbowCircuit_subset
  obtain ⟨C₂, hC₂S, hC₂⟩ := hS₂.exists_isRainbowCircuit_subset
  exact ⟨C₁, hC₁S, C₂, hC₂S, hC₁, hC₂, hdisj.mono hC₁S hC₂S⟩

/-- A pair `(C₁, C₂)` is a `b`-bounded rainbow circuit pair of `(M, c)` if it is a rainbow
circuit pair satisfying `C₁.encard + C₂.encard ≤ b`. -/
def IsBoundedRainbowCircuitPair (M : Matroid α) (c : α → γ) (b : ℕ∞) (C₁ C₂ : Set α) : Prop :=
  IsRainbowCircuitPair M c C₁ C₂ ∧ C₁.encard + C₂.encard ≤ b

/-- Logical characterization of `PaperLib.Matroid.IsBoundedRainbowCircuitPair`. -/
theorem isBoundedRainbowCircuitPair_iff {M : Matroid α} {c : α → γ} {b : ℕ∞}
    {C₁ C₂ : Set α} :
    IsBoundedRainbowCircuitPair M c b C₁ C₂ ↔
      IsRainbowCircuitPair M c C₁ C₂ ∧ C₁.encard + C₂.encard ≤ b :=
  Iff.rfl

theorem IsBoundedRainbowCircuitPair.symm {M : Matroid α} {c : α → γ} {b : ℕ∞} {C₁ C₂ : Set α}
    (h : IsBoundedRainbowCircuitPair M c b C₁ C₂) :
    IsBoundedRainbowCircuitPair M c b C₂ C₁ :=
  ⟨h.left.symm, by rw [add_comm]; exact h.right⟩

theorem IsBoundedRainbowCircuitPair.mono {M : Matroid α} {c : α → γ} {b₁ b₂ : ℕ∞}
    {C₁ C₂ : Set α} (h : IsBoundedRainbowCircuitPair M c b₁ C₁ C₂) (hb : b₁ ≤ b₂) :
    IsBoundedRainbowCircuitPair M c b₂ C₁ C₂ :=
  ⟨h.left, h.right.trans hb⟩

@[simp]
theorem isBoundedRainbowCircuitPair_top_iff {M : Matroid α} {c : α → γ} {C₁ C₂ : Set α} :
    IsBoundedRainbowCircuitPair M c ⊤ C₁ C₂ ↔ IsRainbowCircuitPair M c C₁ C₂ :=
  ⟨fun h ↦ h.left, fun h ↦ ⟨h, le_top⟩⟩

theorem isBoundedRainbowCircuitPair_coe_iff_ncard {M : Matroid α} [M.Finite] {c : α → γ}
    {b : ℕ} {C₁ C₂ : Set α} :
    IsBoundedRainbowCircuitPair M c (b : ℕ∞) C₁ C₂ ↔
      IsRainbowCircuitPair M c C₁ C₂ ∧ C₁.ncard + C₂.ncard ≤ b := by
  refine ⟨fun ⟨hp, hle⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hle⟩ ↦ ⟨hp, ?_⟩⟩
  · have hfin₁ : C₁.Finite :=
      M.ground_finite.subset hp.isRainbowCircuit_left.isCircuit.subset_ground
    have hfin₂ : C₂.Finite :=
      M.ground_finite.subset hp.isRainbowCircuit_right.isCircuit.subset_ground
    rw [← hfin₁.cast_ncard_eq, ← hfin₂.cast_ncard_eq, ← Nat.cast_add, Nat.cast_le] at hle
    exact hle
  · have hfin₁ : C₁.Finite :=
      M.ground_finite.subset hp.isRainbowCircuit_left.isCircuit.subset_ground
    have hfin₂ : C₂.Finite :=
      M.ground_finite.subset hp.isRainbowCircuit_right.isCircuit.subset_ground
    rw [← hfin₁.cast_ncard_eq, ← hfin₂.cast_ncard_eq, ← Nat.cast_add, Nat.cast_le]
    exact hle

/-- A pair `(S₁, S₂)` is a `b`-bounded rainbow cycle pair of `(M, c)` if it is a rainbow cycle
pair satisfying `S₁.encard + S₂.encard ≤ b`. -/
def IsBoundedRainbowCyclePair (M : Matroid α) (c : α → γ) (b : ℕ∞) (S₁ S₂ : Set α) : Prop :=
  IsRainbowCyclePair M c S₁ S₂ ∧ S₁.encard + S₂.encard ≤ b

/-- Logical characterization of `PaperLib.Matroid.IsBoundedRainbowCyclePair`. -/
theorem isBoundedRainbowCyclePair_iff {M : Matroid α} {c : α → γ} {b : ℕ∞} {S₁ S₂ : Set α} :
    IsBoundedRainbowCyclePair M c b S₁ S₂ ↔
      IsRainbowCyclePair M c S₁ S₂ ∧ S₁.encard + S₂.encard ≤ b :=
  Iff.rfl

theorem IsBoundedRainbowCyclePair.symm {M : Matroid α} {c : α → γ} {b : ℕ∞} {S₁ S₂ : Set α}
    (h : IsBoundedRainbowCyclePair M c b S₁ S₂) :
    IsBoundedRainbowCyclePair M c b S₂ S₁ :=
  ⟨h.left.symm, by rw [add_comm]; exact h.right⟩

theorem IsBoundedRainbowCyclePair.mono {M : Matroid α} {c : α → γ} {b₁ b₂ : ℕ∞} {S₁ S₂ : Set α}
    (h : IsBoundedRainbowCyclePair M c b₁ S₁ S₂) (hb : b₁ ≤ b₂) :
    IsBoundedRainbowCyclePair M c b₂ S₁ S₂ :=
  ⟨h.left, h.right.trans hb⟩

@[simp]
theorem isBoundedRainbowCyclePair_top_iff {M : Matroid α} {c : α → γ} {S₁ S₂ : Set α} :
    IsBoundedRainbowCyclePair M c ⊤ S₁ S₂ ↔ IsRainbowCyclePair M c S₁ S₂ :=
  ⟨fun h ↦ h.left, fun h ↦ ⟨h, le_top⟩⟩

theorem IsBoundedRainbowCyclePair.exists_isBoundedRainbowCircuitPair {M : Matroid α} {c : α → γ}
    {b : ℕ∞} {S₁ S₂ : Set α} (h : IsBoundedRainbowCyclePair M c b S₁ S₂) :
    ∃ C₁ ⊆ S₁, ∃ C₂ ⊆ S₂, IsBoundedRainbowCircuitPair M c b C₁ C₂ := by
  obtain ⟨hp, hle⟩ := h
  obtain ⟨C₁, hC₁S, C₂, hC₂S, hC⟩ := hp.exists_isRainbowCircuitPair
  exact ⟨C₁, hC₁S, C₂, hC₂S, hC,
    (add_le_add (Set.encard_le_encard hC₁S) (Set.encard_le_encard hC₂S)).trans hle⟩

/-- `(M, c)` has a `b`-bounded rainbow circuit pair if there exist `C₁, C₂` forming a
`b`-bounded rainbow circuit pair of `(M, c)`. -/
def HasBoundedRainbowCircuitPair (M : Matroid α) (c : α → γ) (b : ℕ∞) : Prop :=
  ∃ C₁ C₂, IsBoundedRainbowCircuitPair M c b C₁ C₂

/-- Logical characterization of `PaperLib.Matroid.HasBoundedRainbowCircuitPair`. -/
theorem hasBoundedRainbowCircuitPair_iff {M : Matroid α} {c : α → γ} {b : ℕ∞} :
    HasBoundedRainbowCircuitPair M c b ↔ ∃ C₁ C₂, IsBoundedRainbowCircuitPair M c b C₁ C₂ :=
  Iff.rfl

theorem IsBoundedRainbowCyclePair.hasBoundedRainbowCircuitPair {M : Matroid α} {c : α → γ}
    {b : ℕ∞} {S₁ S₂ : Set α} (h : IsBoundedRainbowCyclePair M c b S₁ S₂) :
    HasBoundedRainbowCircuitPair M c b := by
  obtain ⟨C₁, _, C₂, _, hC⟩ := h.exists_isBoundedRainbowCircuitPair
  exact ⟨C₁, C₂, hC⟩

theorem HasBoundedRainbowCircuitPair.mono {M : Matroid α} {c : α → γ} {b₁ b₂ : ℕ∞}
    (h : HasBoundedRainbowCircuitPair M c b₁) (hb : b₁ ≤ b₂) :
    HasBoundedRainbowCircuitPair M c b₂ := by
  obtain ⟨C₁, C₂, hC⟩ := h
  exact ⟨C₁, C₂, hC.mono hb⟩

end BoundedPairs

/-! ### 2. Bounded Rainbow Circuit and Cycle Families -/

section BoundedFamilies

variable {α γ : Type*}

/-- An indexed family `C : ι → Set α` is an `(m, b)`-bounded rainbow circuit family of `(M, c)` if
every `C i` is a rainbow circuit, every element `e` belongs to at most `m` members of `C`, and
`∑ i : ι, (C i).encard ≤ b`. -/
def IsBoundedRainbowCircuitFamily (M : Matroid α) (c : α → γ) {ι : Type*} [Fintype ι]
    (m : ℕ) (b : ℕ∞) (C : ι → Set α) : Prop :=
  (∀ i, IsRainbowCircuit M c (C i)) ∧
    (∀ e, {i : ι | e ∈ C i}.ncard ≤ m) ∧
    (∑ i : ι, (C i).encard ≤ b)

/-- Logical characterization of `PaperLib.Matroid.IsBoundedRainbowCircuitFamily`. -/
theorem isBoundedRainbowCircuitFamily_iff {M : Matroid α} {c : α → γ} {ι : Type*} [Fintype ι]
    {m : ℕ} {b : ℕ∞} {C : ι → Set α} :
    IsBoundedRainbowCircuitFamily M c m b C ↔
      (∀ i, IsRainbowCircuit M c (C i)) ∧
        (∀ e, {i : ι | e ∈ C i}.ncard ≤ m) ∧
        (∑ i : ι, (C i).encard ≤ b) :=
  Iff.rfl

theorem IsBoundedRainbowCircuitFamily.mono {M : Matroid α} {c : α → γ} {ι : Type*} [Fintype ι]
    {m₁ m₂ : ℕ} {b₁ b₂ : ℕ∞} {C : ι → Set α}
    (h : IsBoundedRainbowCircuitFamily M c m₁ b₁ C) (hm : m₁ ≤ m₂) (hb : b₁ ≤ b₂) :
    IsBoundedRainbowCircuitFamily M c m₂ b₂ C :=
  ⟨h.left, fun e ↦ (h.right.left e).trans hm, h.right.right.trans hb⟩

/-- Cycle analogue of `PaperLib.Matroid.IsBoundedRainbowCircuitFamily`. -/
def IsBoundedRainbowCycleFamily (M : Matroid α) (c : α → γ) {ι : Type*} [Fintype ι]
    (m : ℕ) (b : ℕ∞) (S : ι → Set α) : Prop :=
  (∀ i, IsRainbowCycle M c (S i)) ∧
    (∀ e, {i : ι | e ∈ S i}.ncard ≤ m) ∧
    (∑ i : ι, (S i).encard ≤ b)

/-- Logical characterization of `PaperLib.Matroid.IsBoundedRainbowCycleFamily`. -/
theorem isBoundedRainbowCycleFamily_iff {M : Matroid α} {c : α → γ} {ι : Type*} [Fintype ι]
    {m : ℕ} {b : ℕ∞} {S : ι → Set α} :
    IsBoundedRainbowCycleFamily M c m b S ↔
      (∀ i, IsRainbowCycle M c (S i)) ∧
        (∀ e, {i : ι | e ∈ S i}.ncard ≤ m) ∧
        (∑ i : ι, (S i).encard ≤ b) :=
  Iff.rfl

/-- `(M, c)` has an `(m, b)`-bounded rainbow circuit family indexed by `ι` if there exists a family
`C : ι → Set α` satisfying `IsBoundedRainbowCircuitFamily M c m b C`. -/
def HasBoundedRainbowCircuitFamily (M : Matroid α) (c : α → γ) (ι : Type*) [Fintype ι]
    (m : ℕ) (b : ℕ∞) : Prop :=
  ∃ C : ι → Set α, IsBoundedRainbowCircuitFamily M c m b C

/-- Logical characterization of `PaperLib.Matroid.HasBoundedRainbowCircuitFamily`. -/
theorem hasBoundedRainbowCircuitFamily_iff {M : Matroid α} {c : α → γ} {ι : Type*} [Fintype ι]
    {m : ℕ} {b : ℕ∞} :
    HasBoundedRainbowCircuitFamily M c ι m b ↔
      ∃ C : ι → Set α, IsBoundedRainbowCircuitFamily M c m b C :=
  Iff.rfl

theorem HasBoundedRainbowCircuitFamily.mono {M : Matroid α} {c : α → γ} {ι : Type*} [Fintype ι]
    {m₁ m₂ : ℕ} {b₁ b₂ : ℕ∞}
    (h : HasBoundedRainbowCircuitFamily M c ι m₁ b₁) (hm : m₁ ≤ m₂) (hb : b₁ ≤ b₂) :
    HasBoundedRainbowCircuitFamily M c ι m₂ b₂ := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono hm hb⟩

theorem IsBoundedRainbowCycleFamily.exists_isBoundedRainbowCircuitFamily
    {M : Matroid α} {c : α → γ} {ι : Type*} [Fintype ι] {m : ℕ} {b : ℕ∞} {S : ι → Set α}
    (h : IsBoundedRainbowCycleFamily M c m b S) :
    ∃ C : ι → Set α, (∀ i, C i ⊆ S i) ∧ IsBoundedRainbowCircuitFamily M c m b C := by
  classical
  obtain ⟨hS, hmul, hsum⟩ := h
  have hpick : ∀ i : ι, ∃ C ⊆ S i, IsRainbowCircuit M c C :=
    fun i ↦ (hS i).exists_isRainbowCircuit_subset
  let C : ι → Set α := fun i ↦ Classical.choose (hpick i)
  have hCS : ∀ i, C i ⊆ S i := fun i ↦ (Classical.choose_spec (hpick i)).left
  have hCcirc : ∀ i, IsRainbowCircuit M c (C i) :=
    fun i ↦ (Classical.choose_spec (hpick i)).right
  refine ⟨C, hCS, hCcirc, fun e ↦ ?_, ?_⟩
  · have hsub : {i : ι | e ∈ C i} ⊆ {i : ι | e ∈ S i} := fun i hi ↦ hCS i hi
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hmul e)
  · exact (Finset.sum_le_sum fun i _ ↦ Set.encard_le_encard (hCS i)).trans hsum

theorem IsBoundedRainbowCircuitPair.isBoundedRainbowCircuitFamily_replicate
    {M : Matroid α} {c : α → γ} {b : ℕ∞} {C₁ C₂ : Set α}
    (h : IsBoundedRainbowCircuitPair M c b C₁ C₂) {k : ℕ} :
    IsBoundedRainbowCircuitFamily M c k ((k : ℕ∞) * b)
      (fun p : Fin k × Bool ↦ if p.snd then C₁ else C₂) := by
  obtain ⟨⟨hC₁, hC₂, hdisj⟩, hsum⟩ := h
  refine ⟨fun p ↦ ?_, fun e ↦ ?_, ?_⟩
  · by_cases hps : p.snd
    · simp [hps, hC₁]
    · simp [hps, hC₂]
  · by_cases he₁ : e ∈ C₁
    · have he₂ : e ∉ C₂ := Set.disjoint_left.mp hdisj he₁
      have hsub : {p : Fin k × Bool | e ∈ if p.snd then C₁ else C₂} ⊆
          (Set.univ : Set (Fin k)) ×ˢ ({true} : Set Bool) := by
        rintro ⟨j, t⟩ ht
        cases t
        · exact absurd ht he₂
        · exact ⟨Set.mem_univ j, rfl⟩
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin, Set.ncard_singleton, mul_one]
    · have hsub : {p : Fin k × Bool | e ∈ if p.snd then C₁ else C₂} ⊆
          (Set.univ : Set (Fin k)) ×ˢ ({false} : Set Bool) := by
        rintro ⟨j, t⟩ ht
        cases t
        · exact ⟨Set.mem_univ j, rfl⟩
        · exact absurd ht he₁
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fin, Set.ncard_singleton, mul_one]
  · rw [Fintype.sum_prod_type]
    have hbool : ∀ j : Fin k,
        (∑ t : Bool, (if (j, t).snd then C₁ else C₂).encard) = C₁.encard + C₂.encard := by
      intro j
      simp
    simp_rw [hbool, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_right hsum (k : ℕ∞)

theorem IsBoundedRainbowCircuitPair.isBoundedRainbowCircuitFamily_fin4
    {M : Matroid α} {c : α → γ} {b : ℕ∞} {C₁ C₂ : Set α}
    (h : IsBoundedRainbowCircuitPair M c b C₁ C₂) :
    IsBoundedRainbowCircuitFamily M c 2 (2 * b) ![C₁, C₁, C₂, C₂] := by
  obtain ⟨⟨hC₁, hC₂, hdisj⟩, hsum⟩ := h
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, ?_⟩
  · fin_cases i <;> assumption
  · by_cases he₁ : e ∈ C₁
    · have he₂ : e ∉ C₂ := Set.disjoint_left.mp hdisj he₁
      have hsub : {i : Fin 4 | e ∈ ![C₁, C₁, C₂, C₂] i} ⊆ ({0, 1} : Set (Fin 4)) := by
        intro i hi
        fin_cases i
        · simp
        · simp
        · exact absurd hi he₂
        · exact absurd hi he₂
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      rw [Set.ncard_pair (by decide)]
    · have hsub : {i : Fin 4 | e ∈ ![C₁, C₁, C₂, C₂] i} ⊆ ({2, 3} : Set (Fin 4)) := by
        intro i hi
        fin_cases i
        · exact absurd hi he₁
        · exact absurd hi he₁
        · simp
        · simp
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      rw [Set.ncard_pair (by decide)]
  · rw [Fin.sum_univ_four]
    calc
      C₁.encard + C₁.encard + C₂.encard + C₂.encard
          = 2 * (C₁.encard + C₂.encard) := by ring
      _ ≤ 2 * b := mul_le_mul_right hsum 2

theorem HasBoundedRainbowCircuitPair.hasBoundedRainbowCircuitFamily_fin4
    {M : Matroid α} {c : α → γ} {b : ℕ∞} (h : HasBoundedRainbowCircuitPair M c b) :
    HasBoundedRainbowCircuitFamily M c (Fin 4) 2 (2 * b) := by
  obtain ⟨C₁, C₂, hC⟩ := h
  exact ⟨![C₁, C₁, C₂, C₂], hC.isBoundedRainbowCircuitFamily_fin4⟩

theorem IsBoundedRainbowCircuitFamily.exists_card_mul_encard_le
    {M : Matroid α} {c : α → γ} {ι : Type*} [Fintype ι] [Nonempty ι] {m : ℕ} {b : ℕ∞}
    {C : ι → Set α} (h : IsBoundedRainbowCircuitFamily M c m b C) :
    ∃ i : ι, (Fintype.card ι : ℕ∞) * (C i).encard ≤ b := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_min_image Finset.univ (fun i ↦ (C i).encard) Finset.univ_nonempty
  refine ⟨i₀, ?_⟩
  have hle : (Fintype.card ι : ℕ∞) * (C i₀).encard ≤ ∑ i : ι, (C i).encard := by
    calc
      (Fintype.card ι : ℕ∞) * (C i₀).encard = ∑ _i : ι, (C i₀).encard := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : ι, (C i).encard := Finset.sum_le_sum fun i hi ↦ hi₀ i hi
  exact hle.trans h.right.right

theorem IsBoundedRainbowCircuitFamily.exists_isBoundedRainbowCircuit_div
    {M : Matroid α} {c : α → γ} {ι : Type*} [Fintype ι] [Nonempty ι] {m b : ℕ}
    {C : ι → Set α} (h : IsBoundedRainbowCircuitFamily M c m (b : ℕ∞) C) :
    ∃ i : ι, IsBoundedRainbowCircuit M c (b / Fintype.card ι : ℕ) (C i) := by
  obtain ⟨i, hi⟩ := h.exists_card_mul_encard_le
  refine ⟨i, h.left i, ?_⟩
  have hne : (C i).encard ≠ ⊤ := by
    intro htop
    rw [htop] at hi
    have hcard : (Fintype.card ι : ℕ∞) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [ENat.mul_top hcard] at hi
    exact not_le_of_gt (ENat.natCast_lt_top b) hi
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hn] at hi ⊢
  norm_cast at hi ⊢
  exact (Nat.le_div_iff_mul_le Fintype.card_pos).mpr (by simpa [mul_comm] using hi)

theorem IsBoundedRainbowCircuitFamily.exists_two_mul_encard_le_of_fin4
    {M : Matroid α} {c : α → γ} {m : ℕ} {b : ℕ∞} {C : Fin 4 → Set α}
    (h : IsBoundedRainbowCircuitFamily M c m (2 * b) C) :
    ∃ i : Fin 4, 2 * (C i).encard ≤ b := by
  obtain ⟨i, hi⟩ := h.exists_card_mul_encard_le
  rw [Fintype.card_fin] at hi
  refine ⟨i, ?_⟩
  cases b with
  | top => exact le_top
  | coe n =>
    have hne : (C i).encard ≠ ⊤ := by
      intro htop
      rw [htop] at hi
      have h4 : ((4 : ℕ) : ℕ∞) ≠ 0 := by decide
      rw [ENat.mul_top h4] at hi
      have h2n : ((2 * n : ℕ) : ℕ∞) = 2 * (n : ℕ∞) := by push_cast; rfl
      rw [← h2n] at hi
      exact not_le_of_gt (ENat.natCast_lt_top (2 * n)) hi
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hk] at hi ⊢
    norm_cast at hi ⊢
    omega

end BoundedFamilies

/-! ### 3. Theta-Subsets and Bounded Rainbow Theta-Circuit Pairs -/

section ThetaCircuitPairs

variable {α γ : Type*}

/-- A subset `Θ` is a theta-subset of `M` if there exist circuits `C₁, C₂` of `M` whose symmetric
difference `C₁ ∆ C₂` is also a circuit of `M` and whose union is `Θ`. -/
def IsThetaSubset (M : Matroid α) (Θ : Set α) : Prop :=
  ∃ C₁ C₂ : Set α, M.IsCircuit C₁ ∧ M.IsCircuit C₂ ∧ M.IsCircuit (C₁ ∆ C₂) ∧ Θ = C₁ ∪ C₂

/-- Logical characterization of `PaperLib.Matroid.IsThetaSubset`. -/
theorem isThetaSubset_iff {M : Matroid α} {Θ : Set α} :
    IsThetaSubset M Θ ↔
      ∃ C₁ C₂ : Set α, M.IsCircuit C₁ ∧ M.IsCircuit C₂ ∧ M.IsCircuit (C₁ ∆ C₂) ∧ Θ = C₁ ∪ C₂ :=
  Iff.rfl

theorem IsThetaSubset.subset_ground {M : Matroid α} {Θ : Set α} (h : IsThetaSubset M Θ) :
    Θ ⊆ M.E := by
  obtain ⟨C₁, C₂, hC₁, hC₂, _, rfl⟩ := h
  exact Set.union_subset hC₁.subset_ground hC₂.subset_ground

@[simp]
theorem not_isThetaSubset_empty {M : Matroid α} : ¬ IsThetaSubset M ∅ := by
  rintro ⟨C₁, C₂, hC₁, _, _, hΘ⟩
  have hC₁e : C₁ = ∅ := Set.subset_empty_iff.mp (hΘ ▸ Set.subset_union_left)
  exact hC₁.nonempty.ne_empty hC₁e

theorem isThetaSubset_iff_exists_partition {M : Matroid α} {Θ : Set α} :
    IsThetaSubset M Θ ↔
      ∃ P₁ P₂ P₃ : Set α,
        P₁.Nonempty ∧ P₂.Nonempty ∧ P₃.Nonempty ∧
        Disjoint P₁ P₂ ∧ Disjoint P₂ P₃ ∧ Disjoint P₁ P₃ ∧
        M.IsCircuit (P₁ ∪ P₂) ∧ M.IsCircuit (P₂ ∪ P₃) ∧ M.IsCircuit (P₁ ∪ P₃) ∧
        Θ = P₁ ∪ P₂ ∪ P₃ := by
  constructor
  · rintro ⟨C₁, C₂, hC₁, hC₂, hC₃, rfl⟩
    have hne : C₁ ≠ C₂ := by
      intro heq
      rw [heq, symmDiff_self] at hC₃
      exact hC₃.nonempty.ne_empty rfl
    refine ⟨C₁ \ C₂, C₁ ∩ C₂, C₂ \ C₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.nonempty_iff_ne_empty]
      intro h0
      exact hne (hC₁.eq_of_subset_isCircuit hC₂ (Set.sdiff_eq_empty.mp h0))
    · by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub1 : C₁ ⊆ C₁ ∆ C₂ := fun x hx ↦
        Or.inl ⟨hx, fun hx₂ ↦ (Set.eq_empty_iff_forall_notMem.mp hemp x) ⟨hx, hx₂⟩⟩
      have heq1 : C₁ = C₁ ∆ C₂ := hC₁.eq_of_subset_isCircuit hC₃ hsub1
      have hsub2 : C₂ ⊆ C₁ := fun x hx₂ ↦ by
        by_cases hx₁ : x ∈ C₁
        · exact hx₁
        · have hxmem : x ∈ C₁ ∆ C₂ := Or.inr ⟨hx₂, hx₁⟩
          rw [← heq1] at hxmem
          exact hxmem
      exact hne (hC₂.eq_of_subset_isCircuit hC₁ hsub2).symm
    · rw [Set.nonempty_iff_ne_empty]
      intro h0
      exact hne (hC₂.eq_of_subset_isCircuit hC₁ (Set.sdiff_eq_empty.mp h0)).symm
    · exact Set.disjoint_sdiff_inter
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.1
    · exact disjoint_sdiff_sdiff
    · rw [Set.sdiff_union_inter]
      exact hC₁
    · rw [Set.inter_comm, Set.inter_union_sdiff]
      exact hC₂
    · exact hC₃
    · ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
  · rintro ⟨P₁, P₂, P₃, _, _, _, h12, h23, h13, hC₁, hC₂, hC₃, rfl⟩
    refine ⟨P₁ ∪ P₂, P₂ ∪ P₃, hC₁, hC₂, ?_, ?_⟩
    · have hsd : (P₁ ∪ P₂) ∆ (P₂ ∪ P₃) = P₁ ∪ P₃ := by
        ext x
        simp only [Set.mem_symmDiff, Set.mem_union]
        have hx12 : ¬ (x ∈ P₁ ∧ x ∈ P₂) := fun ⟨h1, h2⟩ ↦ Set.disjoint_left.mp h12 h1 h2
        have hx23 : ¬ (x ∈ P₂ ∧ x ∈ P₃) := fun ⟨h2, h3⟩ ↦ Set.disjoint_left.mp h23 h2 h3
        have hx13 : ¬ (x ∈ P₁ ∧ x ∈ P₃) := fun ⟨h1, h3⟩ ↦ Set.disjoint_left.mp h13 h1 h3
        tauto
      rw [hsd]
      exact hC₃
    · ext x
      simp only [Set.mem_union]
      tauto

/-- A pair `(Θ, C)` is a rainbow theta-circuit pair of `(M, c)` if `Θ` is a theta-subset of `M`,
`c` is injective on `Θ`, `C` is a rainbow circuit of `(M, c)`, and `Θ` and `C` are disjoint. -/
def IsRainbowThetaCircuitPair (M : Matroid α) (c : α → γ) (Θ C : Set α) : Prop :=
  IsThetaSubset M Θ ∧ Set.InjOn c Θ ∧ IsRainbowCircuit M c C ∧ Disjoint Θ C

/-- Logical characterization of `PaperLib.Matroid.IsRainbowThetaCircuitPair`. -/
theorem isRainbowThetaCircuitPair_iff {M : Matroid α} {c : α → γ} {Θ C : Set α} :
    IsRainbowThetaCircuitPair M c Θ C ↔
      IsThetaSubset M Θ ∧ Set.InjOn c Θ ∧ IsRainbowCircuit M c C ∧ Disjoint Θ C :=
  Iff.rfl

theorem IsRainbowThetaCircuitPair.isThetaSubset {M : Matroid α} {c : α → γ} {Θ C : Set α}
    (h : IsRainbowThetaCircuitPair M c Θ C) : IsThetaSubset M Θ :=
  h.left

theorem IsRainbowThetaCircuitPair.injOn_theta {M : Matroid α} {c : α → γ} {Θ C : Set α}
    (h : IsRainbowThetaCircuitPair M c Θ C) : Set.InjOn c Θ :=
  h.right.left

theorem IsRainbowThetaCircuitPair.isRainbowSubset_theta {M : Matroid α} {c : α → γ} {Θ C : Set α}
    (h : IsRainbowThetaCircuitPair M c Θ C) : IsRainbowSubset M c Θ :=
  isRainbowSubset_iff.mpr ⟨h.isThetaSubset.subset_ground, h.injOn_theta⟩

theorem IsRainbowThetaCircuitPair.isRainbowCircuit {M : Matroid α} {c : α → γ} {Θ C : Set α}
    (h : IsRainbowThetaCircuitPair M c Θ C) : IsRainbowCircuit M c C :=
  h.right.right.left

theorem IsRainbowThetaCircuitPair.disjoint {M : Matroid α} {c : α → γ} {Θ C : Set α}
    (h : IsRainbowThetaCircuitPair M c Θ C) : Disjoint Θ C :=
  h.right.right.right

/-- A pair `(Θ, C)` is a `b`-bounded rainbow theta-circuit pair of `(M, c)` if it is a rainbow
theta-circuit pair satisfying `C.encard + 2 * Θ.encard ≤ b`. -/
def IsBoundedRainbowThetaCircuitPair (M : Matroid α) (c : α → γ) (b : ℕ∞)
    (Θ C : Set α) : Prop :=
  IsRainbowThetaCircuitPair M c Θ C ∧ C.encard + 2 * Θ.encard ≤ b

/-- Logical characterization of `PaperLib.Matroid.IsBoundedRainbowThetaCircuitPair`. -/
theorem isBoundedRainbowThetaCircuitPair_iff {M : Matroid α} {c : α → γ} {b : ℕ∞}
    {Θ C : Set α} :
    IsBoundedRainbowThetaCircuitPair M c b Θ C ↔
      IsRainbowThetaCircuitPair M c Θ C ∧ C.encard + 2 * Θ.encard ≤ b :=
  Iff.rfl

theorem IsBoundedRainbowThetaCircuitPair.mono {M : Matroid α} {c : α → γ} {b₁ b₂ : ℕ∞}
    {Θ C : Set α} (h : IsBoundedRainbowThetaCircuitPair M c b₁ Θ C) (hb : b₁ ≤ b₂) :
    IsBoundedRainbowThetaCircuitPair M c b₂ Θ C :=
  ⟨h.left, h.right.trans hb⟩

@[simp]
theorem isBoundedRainbowThetaCircuitPair_top_iff {M : Matroid α} {c : α → γ} {Θ C : Set α} :
    IsBoundedRainbowThetaCircuitPair M c ⊤ Θ C ↔ IsRainbowThetaCircuitPair M c Θ C :=
  ⟨fun h ↦ h.left, fun h ↦ ⟨h, le_top⟩⟩

theorem isBoundedRainbowThetaCircuitPair_two_mul_iff_ncard {M : Matroid α} [M.Finite]
    {c : α → γ} {k : ℕ} {Θ C : Set α} :
    IsBoundedRainbowThetaCircuitPair M c (2 * (k : ℕ∞)) Θ C ↔
      IsRainbowThetaCircuitPair M c Θ C ∧ (C.ncard + 1) / 2 + Θ.ncard ≤ k := by
  refine ⟨fun ⟨hp, hle⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hle⟩ ↦ ⟨hp, ?_⟩⟩
  · have hΘfin : Θ.Finite := M.ground_finite.subset hp.isThetaSubset.subset_ground
    have hCfin : C.Finite := M.ground_finite.subset hp.isRainbowCircuit.isCircuit.subset_ground
    rw [← hCfin.cast_ncard_eq, ← hΘfin.cast_ncard_eq] at hle
    norm_cast at hle
    omega
  · have hΘfin : Θ.Finite := M.ground_finite.subset hp.isThetaSubset.subset_ground
    have hCfin : C.Finite := M.ground_finite.subset hp.isRainbowCircuit.isCircuit.subset_ground
    rw [← hCfin.cast_ncard_eq, ← hΘfin.cast_ncard_eq]
    norm_cast
    omega

theorem IsBoundedRainbowThetaCircuitPair.hasBoundedRainbowCircuitFamily_fin4
    {M : Matroid α} {c : α → γ} {b : ℕ∞} {Θ C : Set α}
    (h : IsBoundedRainbowThetaCircuitPair M c b Θ C) :
    HasBoundedRainbowCircuitFamily M c (Fin 4) 2 b := by
  obtain ⟨⟨hΘ, hΘinj, hC, hdisj⟩, hbound⟩ := h
  obtain ⟨P₁, P₂, P₃, _, _, _, h12, h23, h13, hC₁, hC₂, hC₃, rfl⟩ :=
    isThetaSubset_iff_exists_partition.mp hΘ
  let C₁ : Set α := P₁ ∪ P₂
  let C₂ : Set α := P₂ ∪ P₃
  let C₃ : Set α := P₁ ∪ P₃
  have hC₁sub : C₁ ⊆ P₁ ∪ P₂ ∪ P₃ := fun _ hx ↦ hx.elim (fun h ↦ Or.inl (Or.inl h))
    (fun h ↦ Or.inl (Or.inr h))
  have hC₂sub : C₂ ⊆ P₁ ∪ P₂ ∪ P₃ := fun _ hx ↦ hx.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr
  have hC₃sub : C₃ ⊆ P₁ ∪ P₂ ∪ P₃ := fun _ hx ↦ hx.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr
  refine ⟨![C, C₁, C₂, C₃], fun i ↦ ?_, fun e ↦ ?_, ?_⟩
  · fin_cases i
    · exact hC
    · exact isRainbowCircuit_iff.mpr ⟨hC₁, hΘinj.mono hC₁sub⟩
    · exact isRainbowCircuit_iff.mpr ⟨hC₂, hΘinj.mono hC₂sub⟩
    · exact isRainbowCircuit_iff.mpr ⟨hC₃, hΘinj.mono hC₃sub⟩
  · by_cases heC : e ∈ C
    · have heΘ : e ∉ P₁ ∪ P₂ ∪ P₃ := Set.disjoint_right.mp hdisj heC
      have hsub : {i : Fin 4 | e ∈ ![C, C₁, C₂, C₃] i} ⊆ ({0} : Set (Fin 4)) := by
        intro i hi
        fin_cases i
        · simp
        · exact absurd (hC₁sub hi) heΘ
        · exact absurd (hC₂sub hi) heΘ
        · exact absurd (hC₃sub hi) heΘ
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      rw [Set.ncard_singleton]
      decide
    · by_cases heP₁ : e ∈ P₁
      · have heP₂ : e ∉ P₂ := Set.disjoint_left.mp h12 heP₁
        have heP₃ : e ∉ P₃ := Set.disjoint_left.mp h13 heP₁
        have hsub : {i : Fin 4 | e ∈ ![C, C₁, C₂, C₃] i} ⊆ ({1, 3} : Set (Fin 4)) := by
          intro i hi
          fin_cases i
          · exact absurd hi heC
          · simp
          · exact absurd hi (fun h ↦ h.elim heP₂ heP₃)
          · simp
        refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
        rw [Set.ncard_pair (by decide)]
      · by_cases heP₂ : e ∈ P₂
        · have heP₃ : e ∉ P₃ := Set.disjoint_left.mp h23 heP₂
          have hsub : {i : Fin 4 | e ∈ ![C, C₁, C₂, C₃] i} ⊆ ({1, 2} : Set (Fin 4)) := by
            intro i hi
            fin_cases i
            · exact absurd hi heC
            · simp
            · simp
            · exact absurd hi (fun h ↦ h.elim heP₁ heP₃)
          refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
          rw [Set.ncard_pair (by decide)]
        · have hsub : {i : Fin 4 | e ∈ ![C, C₁, C₂, C₃] i} ⊆ ({2, 3} : Set (Fin 4)) := by
            intro i hi
            fin_cases i
            · exact absurd hi heC
            · exact absurd hi (fun h ↦ h.elim heP₁ heP₂)
            · simp
            · simp
          refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
          rw [Set.ncard_pair (by decide)]
  · rw [Fin.sum_univ_four]
    have h12_3 : Disjoint (P₁ ∪ P₂) P₃ := disjoint_union_left.mpr ⟨h13, h23⟩
    have hc1 : C₁.encard = P₁.encard + P₂.encard := Set.encard_union_eq h12
    have hc2 : C₂.encard = P₂.encard + P₃.encard := Set.encard_union_eq h23
    have hc3 : C₃.encard = P₁.encard + P₃.encard := Set.encard_union_eq h13
    have hθ : (P₁ ∪ P₂ ∪ P₃).encard = P₁.encard + P₂.encard + P₃.encard := by
      rw [Set.encard_union_eq h12_3, Set.encard_union_eq h12]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hc1, hc2, hc3]
    calc
      C.encard + (P₁.encard + P₂.encard) + (P₂.encard + P₃.encard) + (P₁.encard + P₃.encard)
          = C.encard + 2 * (P₁.encard + P₂.encard + P₃.encard) := by ring
      _ = C.encard + 2 * (P₁ ∪ P₂ ∪ P₃).encard := by rw [hθ]
      _ ≤ b := hbound

end ThetaCircuitPairs

/-! ### 4. Non-Vacuity Examples -/

section Examples

example : ∃ (M : Matroid (Fin 6)) (c : Fin 6 → Fin 3),
    M.Finite ∧ M.E.ncard = 6 ∧ (∀ I ⊆ M.E, I.encard ≤ 2 → M.Indep I) ∧
      HasBoundedRainbowCircuitPair M c (M.eRank + 2) := by
  let E₁ : Set (Fin 6) := {0, 1, 2}
  let E₂ : Set (Fin 6) := {3, 4, 5}
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl | rfl) hx₂ <;> rcases hx₂ with h | h | h <;> exact absurd h (by decide)
  let M₁ : Matroid (Fin 6) := unifOn E₁ 2
  let M₂ : Matroid (Fin 6) := unifOn E₂ 2
  have hMdisj : Disjoint M₁.E M₂.E := by simpa [M₁, M₂] using hdisj
  let M : Matroid (Fin 6) := M₁.disjointSum M₂ hMdisj
  let c : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]
  have hME : M.E = Set.univ := by
    ext x
    fin_cases x <;> simp [M, M₁, M₂, E₁, E₂]
  have hsimp : ∀ I ⊆ M.E, I.encard ≤ 2 → M.Indep I := by
    intro I hIE hIcard
    rw [disjointSum_indep_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [unifOn_indep_iff]
      exact ⟨Set.inter_subset_right, (Set.encard_le_encard Set.inter_subset_left).trans hIcard⟩
    · rw [unifOn_indep_iff]
      exact ⟨Set.inter_subset_right, (Set.encard_le_encard Set.inter_subset_left).trans hIcard⟩
    · simpa [M, M₁, M₂] using hIE
  have hE₁card : E₁.encard = 3 := by
    dsimp only [E₁]
    rw [Set.encard_insert_of_notMem (by decide), Set.encard_insert_of_notMem (by decide),
      Set.encard_singleton]
    norm_num
  have hE₂card : E₂.encard = 3 := by
    dsimp only [E₂]
    rw [Set.encard_insert_of_notMem (by decide), Set.encard_insert_of_notMem (by decide),
      Set.encard_singleton]
    norm_num
  have hE₁circ : M.IsCircuit E₁ := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, by simp [hME]⟩, fun e he ↦ hsimp _ (by simp [hME]) ?_⟩
    · dsimp only [M, M₁, M₂] at hind
      rw [disjointSum_indep_iff, unifOn_indep_iff, unifOn_ground, Set.inter_self] at hind
      have h3 : (3 : ℕ∞) ≤ 2 := hE₁card ▸ hind.left.right
      exact absurd h3 (by decide)
    · have hss : E₁ \ {e} ⊂ E₁ := Set.ssubset_iff_subset_ne.mpr
        ⟨Set.sdiff_subset, fun heq ↦ (heq ▸ he).2 rfl⟩
      have hlt : (E₁ \ {e}).encard < 3 := hE₁card ▸ (Set.toFinite _).encard_lt_encard hss
      have hlt' : (E₁ \ {e}).encard < (2 : ℕ∞) + 1 := by
        have h3 : ((2 : ℕ∞) + 1) = 3 := by norm_num
        exact h3 ▸ hlt
      exact Order.le_of_lt_add_one hlt'
  have hE₂circ : M.IsCircuit E₂ := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, by simp [hME]⟩, fun e he ↦ hsimp _ (by simp [hME]) ?_⟩
    · dsimp only [M, M₁, M₂] at hind
      rw [disjointSum_indep_iff] at hind
      have h2 := hind.right.left
      rw [unifOn_indep_iff, unifOn_ground, Set.inter_self] at h2
      have h3 : (3 : ℕ∞) ≤ 2 := hE₂card ▸ h2.right
      exact absurd h3 (by decide)
    · have hss : E₂ \ {e} ⊂ E₂ := Set.ssubset_iff_subset_ne.mpr
        ⟨Set.sdiff_subset, fun heq ↦ (heq ▸ he).2 rfl⟩
      have hlt : (E₂ \ {e}).encard < 3 := hE₂card ▸ (Set.toFinite _).encard_lt_encard hss
      have hlt' : (E₂ \ {e}).encard < (2 : ℕ∞) + 1 := by
        have h3 : ((2 : ℕ∞) + 1) = 3 := by norm_num
        exact h3 ▸ hlt
      exact Order.le_of_lt_add_one hlt'
  have hinj₁ : Set.InjOn c E₁ := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
      first | rfl | exact absurd hxy (by decide)
  have hinj₂ : Set.InjOn c E₂ := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
      first | rfl | exact absurd hxy (by decide)
  have heRank : M.eRank = 4 := by
    dsimp only [M]
    rw [disjointSum_eRank, unifOn_eRank_eq, unifOn_eRank_eq, hE₁card, hE₂card]
    decide
  refine ⟨M, c, ⟨Set.toFinite _⟩, ?_, hsimp, E₁, E₂,
    ⟨isRainbowCircuit_iff.mpr ⟨hE₁circ, hinj₁⟩,
      isRainbowCircuit_iff.mpr ⟨hE₂circ, hinj₂⟩, hdisj⟩, ?_⟩
  · rw [hME, Set.ncard_univ, Nat.card_fin]
  · rw [hE₁card, hE₂card, heRank]
    decide

example : ∃ (M : Matroid (Fin 6)) (c : Fin 6 → Fin 3) (Θ C : Set (Fin 6)),
    M.Finite ∧ IsBoundedRainbowThetaCircuitPair M c (2 * (5 : ℕ∞)) Θ C := by
  let E₁ : Set (Fin 6) := {0, 1, 2}
  let E₂ : Set (Fin 6) := {3, 4, 5}
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro x (rfl | rfl | rfl) hx₂ <;> rcases hx₂ with h | h | h <;> exact absurd h (by decide)
  let M₁ : Matroid (Fin 6) := unifOn E₁ 1
  let M₂ : Matroid (Fin 6) := unifOn E₂ 2
  have hMdisj : Disjoint M₁.E M₂.E := by simpa [M₁, M₂] using hdisj
  let M : Matroid (Fin 6) := M₁.disjointSum M₂ hMdisj
  let c : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]
  have hME : M.E = Set.univ := by
    ext x
    fin_cases x <;> simp [M, M₁, M₂, E₁, E₂]
  have hM_union : M₁.E ∪ M₂.E = Set.univ := by
    simpa [M, disjointSum_ground_eq] using hME
  have hpair₁ : ∀ {S : Set (Fin 6)}, S ⊆ E₁ → S.encard = 2 → M.IsCircuit S := by
    intro S hSE hScard
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, by simp [hME]⟩, fun e he ↦ ?_⟩
    · dsimp only [M, M₁, M₂] at hind
      rw [disjointSum_indep_iff, unifOn_indep_iff, unifOn_ground,
        Set.inter_eq_left.mpr hSE] at hind
      have h2 : (2 : ℕ∞) ≤ 1 := hScard ▸ hind.left.right
      exact absurd h2 (by decide)
    · rw [disjointSum_indep_iff]
      refine ⟨?_, ?_, by rw [hM_union]; exact Set.subset_univ _⟩
      · rw [unifOn_indep_iff, unifOn_ground]
        refine ⟨Set.inter_subset_right, (Set.encard_le_encard Set.inter_subset_left).trans ?_⟩
        have hss : S \ {e} ⊂ S := Set.ssubset_iff_subset_ne.mpr
          ⟨Set.sdiff_subset, fun heq ↦ (heq ▸ he).2 rfl⟩
        have hlt : (S \ {e}).encard < 2 := hScard ▸ (Set.toFinite _).encard_lt_encard hss
        have hlt' : (S \ {e}).encard < (1 : ℕ∞) + 1 := by
          have h2 : ((1 : ℕ∞) + 1) = 2 := by norm_num
          exact h2 ▸ hlt
        exact Order.le_of_lt_add_one hlt'
      · rw [unifOn_indep_iff, unifOn_ground]
        have hdisjSE₂ : Disjoint S E₂ := hdisj.mono_left hSE
        have hinter : (S \ {e}) ∩ E₂ = ∅ :=
          Set.disjoint_iff_inter_eq_empty.mp (hdisjSE₂.mono_left Set.sdiff_subset)
        rw [hinter]
        simp
  have h01 : M.IsCircuit ({0, 1} : Set (Fin 6)) :=
    hpair₁ (by rintro x (rfl | rfl) <;> simp [E₁]) (Set.encard_pair (by decide))
  have h12 : M.IsCircuit ({1, 2} : Set (Fin 6)) :=
    hpair₁ (by rintro x (rfl | rfl) <;> simp [E₁]) (Set.encard_pair (by decide))
  have h02 : M.IsCircuit ({0, 2} : Set (Fin 6)) :=
    hpair₁ (by rintro x (rfl | rfl) <;> simp [E₁]) (Set.encard_pair (by decide))
  have hsd : symmDiff ({0, 1} : Set (Fin 6)) {1, 2} = {0, 2} := by
    ext x
    fin_cases x <;> simp [Set.mem_symmDiff]
  have hunion : E₁ = ({0, 1} : Set (Fin 6)) ∪ {1, 2} := by
    ext x
    fin_cases x <;> simp [E₁]
  have hΘ : IsThetaSubset M E₁ := ⟨{0, 1}, {1, 2}, h01, h12, hsd ▸ h02, hunion⟩
  have hE₁card : E₁.encard = 3 := by
    dsimp only [E₁]
    rw [Set.encard_insert_of_notMem (by decide), Set.encard_insert_of_notMem (by decide),
      Set.encard_singleton]
    norm_num
  have hE₂card : E₂.encard = 3 := by
    dsimp only [E₂]
    rw [Set.encard_insert_of_notMem (by decide), Set.encard_insert_of_notMem (by decide),
      Set.encard_singleton]
    norm_num
  have hE₂circ : M.IsCircuit E₂ := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, by simp [hME]⟩, fun e he ↦ ?_⟩
    · dsimp only [M, M₁, M₂] at hind
      rw [disjointSum_indep_iff] at hind
      have h2 := hind.right.left
      rw [unifOn_indep_iff, unifOn_ground, Set.inter_self] at h2
      have h3 : (3 : ℕ∞) ≤ 2 := hE₂card ▸ h2.right
      exact absurd h3 (by decide)
    · rw [disjointSum_indep_iff]
      refine ⟨?_, ?_, by rw [hM_union]; exact Set.subset_univ _⟩
      · rw [unifOn_indep_iff, unifOn_ground]
        have hinter : (E₂ \ {e}) ∩ E₁ = ∅ :=
          Set.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left Set.sdiff_subset)
        rw [hinter]
        simp
      · rw [unifOn_indep_iff, unifOn_ground]
        refine ⟨Set.inter_subset_right, (Set.encard_le_encard Set.inter_subset_left).trans ?_⟩
        have hss : E₂ \ {e} ⊂ E₂ := Set.ssubset_iff_subset_ne.mpr
          ⟨Set.sdiff_subset, fun heq ↦ (heq ▸ he).2 rfl⟩
        have hlt : (E₂ \ {e}).encard < 3 := hE₂card ▸ (Set.toFinite _).encard_lt_encard hss
        have hlt' : (E₂ \ {e}).encard < (2 : ℕ∞) + 1 := by
          have h3 : ((2 : ℕ∞) + 1) = 3 := by norm_num
          exact h3 ▸ hlt
        exact Order.le_of_lt_add_one hlt'
  have hinj₁ : Set.InjOn c E₁ := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
      first | rfl | exact absurd hxy (by decide)
  have hinj₂ : Set.InjOn c E₂ := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
      first | rfl | exact absurd hxy (by decide)
  refine ⟨M, c, E₁, E₂, ⟨Set.toFinite _⟩,
    ⟨hΘ, hinj₁, isRainbowCircuit_iff.mpr ⟨hE₂circ, hinj₂⟩, hdisj⟩, ?_⟩
  rw [hE₂card, hE₁card]
  decide

end Examples

end PaperLib.Matroid
