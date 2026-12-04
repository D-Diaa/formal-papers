/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.LocalConnectivity
public import PaperLib.Combinatorics.Matroid.WheelWhirl

import Mathlib.Tactic.FinCases

/-!
# Matroid Flowers, Anemones, Paddles, Copaddles, Spikes, and Path-Width Three

This module develops the theory of flowers, anemones, paddles, spike-like anemones, copaddles,
tipless spikes, and matroids of path-width three on `Matroid α`, all under standard Lean axioms:

1. **Flowers and anemones (`PaperLib.Matroid.IsFlower`, `PaperLib.Matroid.IsAnemone`)**: cyclic
   petal partitions of `M.E` with petal size at least `2` and Tutte connectivity at most `2` on
   petals and adjacent unions, and arbitrary-union anemones, together with ground-set inclusion,
   Whitney duality on finite matroids, and permutation reindexing.
2. **Paddles, spike-like anemones, and copaddles (`PaperLib.Matroid.IsPaddle`,
   `PaperLib.Matroid.IsSpikeLikeAnemone`, `PaperLib.Matroid.IsCopaddle`)**: anemones of order at
   least `3` classified by constant pairwise local connectivity `2`, `1`, and `0`.
3. **Local connectivity duality and `3`-connected flower duality**: the subtraction-free identity
   `localConn M X Y + localConn M✶ X Y + M.tutteConn (X ∪ Y) = M.tutteConn X + M.tutteConn Y`
   for disjoint subsets `X, Y ⊆ M.E` in a finite matroid `M`, and the duality correspondence in
   `3`-connected finite matroids interchanging paddles and copaddles while preserving spike-like
   anemones.
4. **Spikes and path-width three (`PaperLib.Matroid.IsSpike`,
   `PaperLib.Matroid.HasPathWidthThree`)**: partitions into `m ≥ 3` pairs whose pairwise unions
   are both circuits and cocircuits, linear orderings of `M.E` with prefix Tutte connectivity at
   most `2`, Whitney duality, and isomorphism invariance across all seven predicates.
5. **Non-degenerate witnesses**: witnesses under standard Lean axioms showing
   `wheelMatroid 3 le_rfl` is both a spike and a spike-like anemone via its three opposite-edge
   pairs, `unif 2 4` admits no paddle, and `unif 2 4` has path-width three.
-/

public section

open Set Function
open scoped Graph

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Flowers, Anemones, Paddles, Spike-Like Anemones, and Copaddles -/

section FlowerDefs

variable {α : Type*} {M : Matroid α} {m : ℕ} {P : Fin m → Set α}

/-- An `m`-petal *flower* in `M` is a partition `P : Fin m → Set α` of `M.E` (`2 ≤ m`) into sets
of cardinality at least `2` such that `M.tutteConn (P i) ≤ 2` and
`M.tutteConn (P i ∪ P (i + 1 mod m)) ≤ 2` for every `i : Fin m`. -/
@[expose] def IsFlower (M : Matroid α) {m : ℕ} (P : Fin m → Set α) : Prop :=
  2 ≤ m ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = M.E ∧
    (∀ i : Fin m, 2 ≤ (P i).ncard) ∧ (∀ i : Fin m, M.tutteConn (P i) ≤ 2) ∧
    ∀ i : Fin m,
      M.tutteConn (P i ∪ P ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ≤ 2

/-- Characterization of `PaperLib.Matroid.IsFlower`. -/
theorem isFlower_iff :
    IsFlower M P ↔
      2 ≤ m ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = M.E ∧
        (∀ i : Fin m, 2 ≤ (P i).ncard) ∧ (∀ i : Fin m, M.tutteConn (P i) ≤ 2) ∧
        ∀ i : Fin m,
          M.tutteConn
            (P i ∪ P ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ≤ 2 :=
  Iff.rfl

/-- An *anemone* in `M` is a flower `P : Fin m → Set α` such that every subset `J : Set (Fin m)`
of petals satisfies `M.tutteConn (⋃ j ∈ J, P j) ≤ 2`. -/
@[expose] def IsAnemone (M : Matroid α) {m : ℕ} (P : Fin m → Set α) : Prop :=
  IsFlower M P ∧ ∀ J : Set (Fin m), M.tutteConn (⋃ j ∈ J, P j) ≤ 2

/-- Characterization of `PaperLib.Matroid.IsAnemone`. -/
theorem isAnemone_iff :
    IsAnemone M P ↔ IsFlower M P ∧ ∀ J : Set (Fin m), M.tutteConn (⋃ j ∈ J, P j) ≤ 2 :=
  Iff.rfl

/-- A *paddle* in `M` is an anemone `P : Fin m → Set α` with `3 ≤ m` in which every pair of
distinct petals has local connectivity `2`. -/
@[expose] def IsPaddle (M : Matroid α) {m : ℕ} (P : Fin m → Set α) : Prop :=
  3 ≤ m ∧ IsAnemone M P ∧ ∀ i j : Fin m, i ≠ j → localConn M (P i) (P j) = 2

/-- Characterization of `PaperLib.Matroid.IsPaddle`. -/
theorem isPaddle_iff :
    IsPaddle M P ↔
      3 ≤ m ∧ IsAnemone M P ∧ ∀ i j : Fin m, i ≠ j → localConn M (P i) (P j) = 2 :=
  Iff.rfl

/-- A *spike-like anemone* in `M` is an anemone `P : Fin m → Set α` with `3 ≤ m` in which every
pair of distinct petals has local connectivity `1`. -/
@[expose] def IsSpikeLikeAnemone (M : Matroid α) {m : ℕ} (P : Fin m → Set α) : Prop :=
  3 ≤ m ∧ IsAnemone M P ∧ ∀ i j : Fin m, i ≠ j → localConn M (P i) (P j) = 1

/-- Characterization of `PaperLib.Matroid.IsSpikeLikeAnemone`. -/
theorem isSpikeLikeAnemone_iff :
    IsSpikeLikeAnemone M P ↔
      3 ≤ m ∧ IsAnemone M P ∧ ∀ i j : Fin m, i ≠ j → localConn M (P i) (P j) = 1 :=
  Iff.rfl

/-- A *copaddle* in `M` is an anemone `P : Fin m → Set α` with `3 ≤ m` in which every pair of
distinct petals has local connectivity `0`. -/
@[expose] def IsCopaddle (M : Matroid α) {m : ℕ} (P : Fin m → Set α) : Prop :=
  3 ≤ m ∧ IsAnemone M P ∧ ∀ i j : Fin m, i ≠ j → localConn M (P i) (P j) = 0

/-- Characterization of `PaperLib.Matroid.IsCopaddle`. -/
theorem isCopaddle_iff :
    IsCopaddle M P ↔
      3 ≤ m ∧ IsAnemone M P ∧ ∀ i j : Fin m, i ≠ j → localConn M (P i) (P j) = 0 :=
  Iff.rfl

end FlowerDefs

/-! ### 2. Spikes and Path-Width Three -/

section SpikeAndPathWidth

variable {α : Type*} {M : Matroid α}

/-- A matroid `M` is a *(tipless) spike* if `M.E` can be partitioned into `m ≥ 3` sets
`P : Fin m → Set α` of cardinality `2` such that `P i ∪ P j` is both a circuit and a cocircuit
of `M` for all distinct `i, j : Fin m`. -/
@[expose] def IsSpike (M : Matroid α) : Prop :=
  ∃ (m : ℕ) (P : Fin m → Set α), 3 ≤ m ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = M.E ∧
    (∀ i : Fin m, (P i).ncard = 2) ∧
    ∀ i j : Fin m, i ≠ j → M.IsCircuit (P i ∪ P j) ∧ M.IsCocircuit (P i ∪ P j)

/-- Characterization of `PaperLib.Matroid.IsSpike`. -/
theorem isSpike_iff :
    IsSpike M ↔
      ∃ (m : ℕ) (P : Fin m → Set α), 3 ≤ m ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = M.E ∧
        (∀ i : Fin m, (P i).ncard = 2) ∧
        ∀ i j : Fin m, i ≠ j → M.IsCircuit (P i ∪ P j) ∧ M.IsCocircuit (P i ∪ P j) :=
  Iff.rfl

/-- A matroid `M` has *path-width three* (at most `3` in the Tutte-connectivity convention) if
there exists a duplicate-free list `L : List α` enumerating `M.E` such that every prefix
`L.take k` (`k ≤ L.length`) satisfies `M.tutteConn {x | x ∈ L.take k} ≤ 2`. -/
@[expose] def HasPathWidthThree (M : Matroid α) : Prop :=
  ∃ L : List α, L.Nodup ∧ {x | x ∈ L} = M.E ∧
    ∀ k : ℕ, k ≤ L.length → M.tutteConn {x | x ∈ L.take k} ≤ 2

/-- Characterization of `PaperLib.Matroid.HasPathWidthThree`. -/
theorem hasPathWidthThree_iff :
    HasPathWidthThree M ↔
      ∃ L : List α, L.Nodup ∧ {x | x ∈ L} = M.E ∧
        ∀ k : ℕ, k ≤ L.length → M.tutteConn {x | x ∈ L.take k} ≤ 2 :=
  Iff.rfl

end SpikeAndPathWidth

/-! ### 3. Basic API, Reindexing, and Duality of Flowers and Anemones -/

section FlowerAPI

variable {α : Type*} {M : Matroid α} {m : ℕ} {P : Fin m → Set α}

/-- Every petal of a flower in `M` is a subset of the ground set `M.E`. -/
theorem IsFlower.subset_ground (h : IsFlower M P) (i : Fin m) : P i ⊆ M.E :=
  h.2.2.1 ▸ Set.subset_iUnion P i

/-- In a finite matroid `M`, `P` is a flower in `M✶` if and only if `P` is a flower in `M`. -/
theorem IsFlower.dual_iff [M.Finite] : IsFlower M✶ P ↔ IsFlower M P := by
  simp only [isFlower_iff, dual_ground, dual_tutteConn_eq]

/-- Every flower of a finite matroid `M` is also a flower of `M✶`. -/
theorem IsFlower.dual [M.Finite] (h : IsFlower M P) : IsFlower M✶ P :=
  IsFlower.dual_iff.mpr h

/-- Every anemone of `M` is a flower of `M`. -/
theorem IsAnemone.isFlower (h : IsAnemone M P) : IsFlower M P := h.1

/-- In a finite matroid `M`, `P` is an anemone in `M✶` if and only if `P` is an anemone in `M`. -/
theorem IsAnemone.dual_iff [M.Finite] : IsAnemone M✶ P ↔ IsAnemone M P := by
  simp only [isAnemone_iff, IsFlower.dual_iff, dual_tutteConn_eq]

/-- Every anemone of a finite matroid `M` is also an anemone of `M✶`. -/
theorem IsAnemone.dual [M.Finite] (h : IsAnemone M P) : IsAnemone M✶ P :=
  IsAnemone.dual_iff.mpr h

private lemma iUnion_comp_subset_eq {ι α : Type*} (P : ι → Set α) (e : ι ≃ ι) (J : Set ι) :
    (⋃ j ∈ J, P (e j)) = ⋃ k ∈ e '' J, P k := by
  ext x
  simp only [mem_iUnion, mem_image, exists_prop]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨e j, ⟨j, hj, rfl⟩, hx⟩,
    fun ⟨_, ⟨j, hj, rfl⟩, hx⟩ ↦ ⟨j, hj, hx⟩⟩

/-- Reindexing an anemone by any permutation `e : Fin m ≃ Fin m` yields an anemone. -/
theorem IsAnemone.comp_equiv (h : IsAnemone M P) (e : Fin m ≃ Fin m) :
    IsAnemone M (P ∘ e) := by
  rcases h with ⟨⟨hm, hdisj, hunion, hcard, htc, _⟩, hJ⟩
  have hunion' : (⋃ i, (P ∘ e) i) = M.E := by
    rw [← hunion]
    ext x
    simp only [Function.comp_apply, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, by simpa using hj⟩⟩
  refine ⟨⟨hm, fun i j hij ↦ hdisj (e.injective.ne hij), hunion', fun i ↦ hcard (e i),
    fun i ↦ htc (e i), fun i ↦ ?_⟩, fun J ↦ ?_⟩
  · let k : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have hunion_pair :
        P (e i) ∪ P (e k) = ⋃ j ∈ ({e i, e k} : Set (Fin m)), P j := by
      ext x; simp
    rw [Function.comp_apply, Function.comp_apply, hunion_pair]
    exact hJ {e i, e k}
  · simpa [Function.comp_apply, iUnion_comp_subset_eq] using hJ (e '' J)

/-- Reindexing the petals of an anemone by `e : Fin m ≃ Fin m` yields a flower. -/
theorem IsFlower.comp_equiv (h : IsAnemone M P) (e : Fin m ≃ Fin m) :
    IsFlower M (P ∘ e) :=
  (h.comp_equiv e).isFlower

/-- Reindexing a paddle by any permutation `e : Fin m ≃ Fin m` yields a paddle. -/
theorem IsPaddle.comp_equiv (h : IsPaddle M P) (e : Fin m ≃ Fin m) :
    IsPaddle M (P ∘ e) :=
  ⟨h.1, h.2.1.comp_equiv e, fun i j hij ↦ h.2.2 (e i) (e j) (e.injective.ne hij)⟩

/-- Reindexing a spike-like anemone by any permutation `e : Fin m ≃ Fin m` yields a spike-like
anemone. -/
theorem IsSpikeLikeAnemone.comp_equiv (h : IsSpikeLikeAnemone M P) (e : Fin m ≃ Fin m) :
    IsSpikeLikeAnemone M (P ∘ e) :=
  ⟨h.1, h.2.1.comp_equiv e, fun i j hij ↦ h.2.2 (e i) (e j) (e.injective.ne hij)⟩

/-- Reindexing a copaddle by any permutation `e : Fin m ≃ Fin m` yields a copaddle. -/
theorem IsCopaddle.comp_equiv (h : IsCopaddle M P) (e : Fin m ≃ Fin m) :
    IsCopaddle M (P ∘ e) :=
  ⟨h.1, h.2.1.comp_equiv e, fun i j hij ↦ h.2.2 (e i) (e j) (e.injective.ne hij)⟩

end FlowerAPI

/-! ### 4. Local Connectivity Duality and Duality of Paddles, Copaddles, and Spike-Like Anemones -/

section LocalConnDuality

variable {α : Type*} {M : Matroid α} {m : ℕ} {P : Fin m → Set α} {X Y : Set α}

private lemma rk_add_dual_rk_eq_tutteConn_add_ncard [M.Finite] {A : Set α} (hA : A ⊆ M.E) :
    M.rk A + M✶.rk A = M.tutteConn A + A.ncard := by
  have h1 := M.tutteConn_add_rank A
  have h2 := M.dual_rk_add_rank hA
  omega

/-- Subtraction-free local connectivity duality identity: in a finite matroid `M`, for any
disjoint subsets `X ⊆ M.E` and `Y ⊆ M.E`,
`localConn M X Y + localConn M✶ X Y + M.tutteConn (X ∪ Y) = M.tutteConn X + M.tutteConn Y`. -/
theorem localConn_add_dual_localConn_add_tutteConn_union [M.Finite]
    (hX : X ⊆ M.E) (hY : Y ⊆ M.E) (hdj : Disjoint X Y) :
    localConn M X Y + localConn M✶ X Y + M.tutteConn (X ∪ Y) =
      M.tutteConn X + M.tutteConn Y := by
  have h1 := localConn_add_rk_union (M := M) X Y
  have h2 := localConn_add_rk_union (M := M✶) X Y
  have hX' := rk_add_dual_rk_eq_tutteConn_add_ncard hX
  have hY' := rk_add_dual_rk_eq_tutteConn_add_ncard hY
  have hXY' := rk_add_dual_rk_eq_tutteConn_add_ncard (union_subset hX hY)
  have hcard : (X ∪ Y).ncard = X.ncard + Y.ncard :=
    ncard_union_eq hdj (M.set_finite X hX) (M.set_finite Y hY)
  omega

/-- Subtraction-free local connectivity duality identity expressed via
`PaperLib.Matroid.dualLocalConn`. -/
theorem localConn_add_dualLocalConn_add_tutteConn_union [M.Finite]
    (hX : X ⊆ M.E) (hY : Y ⊆ M.E) (hdj : Disjoint X Y) :
    localConn M X Y + dualLocalConn M X Y + M.tutteConn (X ∪ Y) =
      M.tutteConn X + M.tutteConn Y := by
  rw [dualLocalConn_def]
  exact localConn_add_dual_localConn_add_tutteConn_union hX hY hdj

/-- Local connectivity duality identity in difference form on disjoint ground-set subsets of a
finite matroid `M`. -/
theorem localConn_add_dualLocalConn_eq [M.Finite]
    (hX : X ⊆ M.E) (hY : Y ⊆ M.E) (hdj : Disjoint X Y) :
    localConn M X Y + dualLocalConn M X Y =
      M.tutteConn X + M.tutteConn Y - M.tutteConn (X ∪ Y) := by
  have h := localConn_add_dualLocalConn_add_tutteConn_union hX hY hdj
  omega

private lemma exists_ne_of_three_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ k : Fin n, k ≠ i :=
  ⟨⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, fun h ↦ by
    have hv : (i.val + 1) % n = i.val := congr_arg Fin.val h
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hi : i.val = n - 1 := by omega
      rw [hi, show n - 1 + 1 = n by omega, Nat.mod_self] at hv; omega⟩

private lemma exists_ne_pair_of_three_le {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  classical
  have hcard : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]; omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

private lemma threeConnected_isAnemone_tutteConn_petal [M.Finite]
    (h3 : M.ThreeConnected) (hm : 3 ≤ m) (hA : IsAnemone M P) (i : Fin m) :
    M.tutteConn (P i) = 2 := by
  have hle : M.tutteConn (P i) ≤ 2 := hA.isFlower.2.2.2.2.1 i
  by_contra hne
  have hlt : M.tutteConn (P i) ≤ 1 := by omega
  obtain ⟨k, hki⟩ := exists_ne_of_three_le hm i
  have hksub : P k ⊆ M.E \ P i :=
    subset_sdiff.mpr ⟨hA.isFlower.subset_ground k, hA.isFlower.2.1 hki⟩
  have hcompl_card : 2 ≤ (M.E \ P i).ncard :=
    (hA.isFlower.2.2.2.1 k).trans (ncard_le_ncard hksub M.ground_finite.sdiff)
  have hsep : M.IsTutteSeparation 2 (P i) :=
    isTutteSeparation_iff.mpr
      ⟨by decide, hA.isFlower.subset_ground i, hA.isFlower.2.2.2.1 i, hcompl_card, hlt⟩
  exact (threeConnected_iff.mp h3 (P i)).2 hsep

private lemma threeConnected_isAnemone_tutteConn_pair [M.Finite]
    (h3 : M.ThreeConnected) (hm : 3 ≤ m) (hA : IsAnemone M P) (i j : Fin m) :
    M.tutteConn (P i ∪ P j) = 2 := by
  have hunion_eq : P i ∪ P j = ⋃ k ∈ ({i, j} : Set (Fin m)), P k := by
    ext x; simp
  have hle : M.tutteConn (P i ∪ P j) ≤ 2 := by
    rw [hunion_eq]; exact hA.2 {i, j}
  by_contra hne
  have hlt : M.tutteConn (P i ∪ P j) ≤ 1 := by omega
  have hsubE : P i ∪ P j ⊆ M.E :=
    union_subset (hA.isFlower.subset_ground i) (hA.isFlower.subset_ground j)
  have hpair_card : 2 ≤ (P i ∪ P j).ncard :=
    (hA.isFlower.2.2.2.1 i).trans (ncard_le_ncard subset_union_left (M.set_finite _ hsubE))
  obtain ⟨k, hki, hkj⟩ := exists_ne_pair_of_three_le hm i j
  have hksub : P k ⊆ M.E \ (P i ∪ P j) :=
    subset_sdiff.mpr ⟨hA.isFlower.subset_ground k,
      disjoint_union_right.mpr ⟨hA.isFlower.2.1 hki, hA.isFlower.2.1 hkj⟩⟩
  have hcompl_card : 2 ≤ (M.E \ (P i ∪ P j)).ncard :=
    (hA.isFlower.2.2.2.1 k).trans (ncard_le_ncard hksub M.ground_finite.sdiff)
  have hsep : M.IsTutteSeparation 2 (P i ∪ P j) :=
    isTutteSeparation_iff.mpr ⟨by decide, hsubE, hpair_card, hcompl_card, hlt⟩
  exact (threeConnected_iff.mp h3 (P i ∪ P j)).2 hsep

private lemma threeConnected_isAnemone_localConn_add_dual [M.Finite]
    (h3 : M.ThreeConnected) (hm : 3 ≤ m) (hA : IsAnemone M P) {i j : Fin m} (hij : i ≠ j) :
    localConn M (P i) (P j) + localConn M✶ (P i) (P j) = 2 := by
  have hid := localConn_add_dual_localConn_add_tutteConn_union
    (hA.isFlower.subset_ground i) (hA.isFlower.subset_ground j) (hA.isFlower.2.1 hij)
  rw [threeConnected_isAnemone_tutteConn_petal h3 hm hA i,
    threeConnected_isAnemone_tutteConn_petal h3 hm hA j,
    threeConnected_isAnemone_tutteConn_pair h3 hm hA i j] at hid
  omega

/-- In a finite `3`-connected matroid `M`, every paddle of `M✶` is a copaddle of `M`. -/
theorem IsPaddle.dual_isCopaddle [M.Finite] (h3 : M.ThreeConnected)
    (h : IsPaddle M✶ P) : IsCopaddle M P := by
  rcases h with ⟨hm, hA_dual, hloc⟩
  have hA : IsAnemone M P := IsAnemone.dual_iff.mp hA_dual
  refine ⟨hm, hA, fun i j hij ↦ ?_⟩
  have hsum := threeConnected_isAnemone_localConn_add_dual h3 hm hA hij
  have h2 := hloc i j hij
  omega

/-- In a finite `3`-connected matroid `M`, every copaddle of `M✶` is a paddle of `M`. -/
theorem IsCopaddle.dual_isPaddle [M.Finite] (h3 : M.ThreeConnected)
    (h : IsCopaddle M✶ P) : IsPaddle M P := by
  rcases h with ⟨hm, hA_dual, hloc⟩
  have hA : IsAnemone M P := IsAnemone.dual_iff.mp hA_dual
  refine ⟨hm, hA, fun i j hij ↦ ?_⟩
  have hsum := threeConnected_isAnemone_localConn_add_dual h3 hm hA hij
  have h0 := hloc i j hij
  omega

/-- In a finite `3`-connected matroid `M`, `P` is a paddle of `M✶` if and only if `P` is a
copaddle of `M`. -/
theorem isCopaddle_dual_iff [M.Finite] (h3 : M.ThreeConnected) :
    IsPaddle M✶ P ↔ IsCopaddle M P := by
  refine ⟨IsPaddle.dual_isCopaddle h3, fun h ↦ ?_⟩
  have h' : IsCopaddle (M✶)✶ P := by rwa [dual_dual]
  exact IsCopaddle.dual_isPaddle h3.dual h'

/-- In a finite `3`-connected matroid `M`, `P` is a copaddle of `M✶` if and only if `P` is a
paddle of `M`. -/
theorem isPaddle_dual_iff [M.Finite] (h3 : M.ThreeConnected) :
    IsCopaddle M✶ P ↔ IsPaddle M P := by
  have h := isCopaddle_dual_iff (M := M✶) h3.dual (P := P)
  rw [dual_dual] at h
  exact h.symm

/-- In a finite `3`-connected matroid `M`, `P` is a spike-like anemone of `M✶` if and only if `P`
is a spike-like anemone of `M`. -/
theorem isSpikeLikeAnemone_dual_iff [M.Finite] (h3 : M.ThreeConnected) :
    IsSpikeLikeAnemone M✶ P ↔ IsSpikeLikeAnemone M P := by
  refine ⟨fun ⟨hm, hA_dual, hloc⟩ ↦ ?_, fun ⟨hm, hA, hloc⟩ ↦ ?_⟩
  · have hA : IsAnemone M P := IsAnemone.dual_iff.mp hA_dual
    refine ⟨hm, hA, fun i j hij ↦ ?_⟩
    have hsum := threeConnected_isAnemone_localConn_add_dual h3 hm hA hij
    have h1 := hloc i j hij
    omega
  · have hA_dual : IsAnemone M✶ P := IsAnemone.dual_iff.mpr hA
    refine ⟨hm, hA_dual, fun i j hij ↦ ?_⟩
    have hsum := threeConnected_isAnemone_localConn_add_dual h3 hm hA hij
    have h1 := hloc i j hij
    omega

end LocalConnDuality

/-! ### 5. Duality of Spikes and Path-Width Three -/

section SpikeAndPathWidthDuality

variable {α : Type*} {M : Matroid α}

/-- A matroid `M✶` is a spike if and only if `M` is a spike. -/
@[simp] theorem IsSpike.dual_iff : IsSpike M✶ ↔ IsSpike M := by
  simp only [isSpike_iff, dual_ground, dual_isCocircuit_iff, isCocircuit_def]
  exact exists_congr fun m ↦ exists_congr fun P ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ and_comm

/-- In a finite matroid `M`, `M✶` has path-width three if and only if `M` has path-width three. -/
theorem HasPathWidthThree.dual_iff [M.Finite] :
    HasPathWidthThree M✶ ↔ HasPathWidthThree M := by
  simp only [hasPathWidthThree_iff, dual_ground, dual_tutteConn_eq]

end SpikeAndPathWidthDuality

/-! ### 6. Isomorphism Invariance -/

section Isomorphism

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {m : ℕ} {P : Fin m → Set α}

private lemma iso_image_iUnion {ι : Type*} (e : M.Iso N) (f : ι → Set α) :
    e.image (⋃ i, f i) = ⋃ i, e.image (f i) := by
  ext y
  simp only [Iso.image_def, preimage_iUnion, Set.image_iUnion, mem_iUnion]

private lemma iso_image_biUnion {ι : Type*} (e : M.Iso N) (J : Set ι) (f : ι → Set α) :
    e.image (⋃ j ∈ J, f j) = ⋃ j ∈ J, e.image (f j) := by
  ext y
  simp only [Iso.image_def, preimage_iUnion, Set.image_iUnion, mem_iUnion]

private lemma iso_image_disjoint (e : M.Iso N) {X Y : Set α} (hdj : Disjoint X Y) :
    Disjoint (e.image X) (e.image Y) := by
  rw [disjoint_iff_inter_eq_empty, ← e.image_inter, hdj.inter_eq, e.image_empty]

/-- Bundled matroid isomorphisms map flowers of `M` to flowers of `N`. -/
theorem IsFlower.iso_image (h : IsFlower M P) (e : M.Iso N) :
    IsFlower N (fun i ↦ e.image (P i)) := by
  rcases h with ⟨hm, hdisj, hunion, hcard, htc, htc_adj⟩
  have hP : ∀ i, P i ⊆ M.E := fun i ↦ hunion ▸ subset_iUnion P i
  refine ⟨hm, fun i j hij ↦ iso_image_disjoint e (hdisj hij), ?_, fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ ?_⟩
  · rw [← iso_image_iUnion, hunion, e.image_ground]
  · rw [e.ncard_image (hP i)]; exact hcard i
  · rw [e.tutteConn_image (hP i)]; exact htc i
  · let k : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    rw [← e.image_union, e.tutteConn_image (union_subset (hP i) (hP k))]
    exact htc_adj i

/-- Bundled matroid isomorphisms preserve flowers on ground-set petal families. -/
theorem Iso.isFlower_iff (e : M.Iso N) (hP : ∀ i, P i ⊆ M.E) :
    IsFlower N (fun i ↦ e.image (P i)) ↔ IsFlower M P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.iso_image e⟩
  have hback : (fun i ↦ e.symm.image (e.image (P i))) = P := by
    ext i x; rw [e.symm_image_image (hP i)]
  simpa only [hback] using h.iso_image e.symm

/-- Bundled matroid isomorphisms map anemones of `M` to anemones of `N`. -/
theorem IsAnemone.iso_image (h : IsAnemone M P) (e : M.Iso N) :
    IsAnemone N (fun i ↦ e.image (P i)) := by
  refine ⟨h.isFlower.iso_image e, fun J ↦ ?_⟩
  rw [← iso_image_biUnion,
    e.tutteConn_image (iUnion₂_subset fun j _ ↦ h.isFlower.subset_ground j)]
  exact h.2 J

/-- Bundled matroid isomorphisms preserve anemones on ground-set petal families. -/
theorem Iso.isAnemone_iff (e : M.Iso N) (hP : ∀ i, P i ⊆ M.E) :
    IsAnemone N (fun i ↦ e.image (P i)) ↔ IsAnemone M P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.iso_image e⟩
  have hback : (fun i ↦ e.symm.image (e.image (P i))) = P := by
    ext i x; rw [e.symm_image_image (hP i)]
  simpa only [hback] using h.iso_image e.symm

/-- Bundled matroid isomorphisms map paddles of `M` to paddles of `N`. -/
theorem IsPaddle.iso_image (h : IsPaddle M P) (e : M.Iso N) :
    IsPaddle N (fun i ↦ e.image (P i)) := by
  refine ⟨h.1, h.2.1.iso_image e, fun i j hij ↦ ?_⟩
  rw [Iso.localConn_image e (h.2.1.isFlower.subset_ground i) (h.2.1.isFlower.subset_ground j)]
  exact h.2.2 i j hij

/-- Bundled matroid isomorphisms preserve paddles on ground-set petal families. -/
theorem Iso.isPaddle_iff (e : M.Iso N) (hP : ∀ i, P i ⊆ M.E) :
    IsPaddle N (fun i ↦ e.image (P i)) ↔ IsPaddle M P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.iso_image e⟩
  have hback : (fun i ↦ e.symm.image (e.image (P i))) = P := by
    ext i x; rw [e.symm_image_image (hP i)]
  simpa only [hback] using h.iso_image e.symm

/-- Bundled matroid isomorphisms map spike-like anemones of `M` to spike-like anemones of `N`. -/
theorem IsSpikeLikeAnemone.iso_image (h : IsSpikeLikeAnemone M P) (e : M.Iso N) :
    IsSpikeLikeAnemone N (fun i ↦ e.image (P i)) := by
  refine ⟨h.1, h.2.1.iso_image e, fun i j hij ↦ ?_⟩
  rw [Iso.localConn_image e (h.2.1.isFlower.subset_ground i) (h.2.1.isFlower.subset_ground j)]
  exact h.2.2 i j hij

/-- Bundled matroid isomorphisms preserve spike-like anemones on ground-set petal families. -/
theorem Iso.isSpikeLikeAnemone_iff (e : M.Iso N) (hP : ∀ i, P i ⊆ M.E) :
    IsSpikeLikeAnemone N (fun i ↦ e.image (P i)) ↔ IsSpikeLikeAnemone M P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.iso_image e⟩
  have hback : (fun i ↦ e.symm.image (e.image (P i))) = P := by
    ext i x; rw [e.symm_image_image (hP i)]
  simpa only [hback] using h.iso_image e.symm

/-- Bundled matroid isomorphisms map copaddles of `M` to copaddles of `N`. -/
theorem IsCopaddle.iso_image (h : IsCopaddle M P) (e : M.Iso N) :
    IsCopaddle N (fun i ↦ e.image (P i)) := by
  refine ⟨h.1, h.2.1.iso_image e, fun i j hij ↦ ?_⟩
  rw [Iso.localConn_image e (h.2.1.isFlower.subset_ground i) (h.2.1.isFlower.subset_ground j)]
  exact h.2.2 i j hij

/-- Bundled matroid isomorphisms preserve copaddles on ground-set petal families. -/
theorem Iso.isCopaddle_iff (e : M.Iso N) (hP : ∀ i, P i ⊆ M.E) :
    IsCopaddle N (fun i ↦ e.image (P i)) ↔ IsCopaddle M P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.iso_image e⟩
  have hback : (fun i ↦ e.symm.image (e.image (P i))) = P := by
    ext i x; rw [e.symm_image_image (hP i)]
  simpa only [hback] using h.iso_image e.symm

private lemma isSpike_of_iso (e : M.Iso N) (h : IsSpike M) : IsSpike N := by
  rcases h with ⟨m, P, hm, hdisj, hunion, hcard, hcc⟩
  have hP : ∀ i, P i ⊆ M.E := fun i ↦ hunion ▸ subset_iUnion P i
  refine ⟨m, fun i ↦ e.image (P i), hm, fun i j hij ↦ iso_image_disjoint e (hdisj hij), ?_,
    fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← iso_image_iUnion, hunion, e.image_ground]
  · rw [e.ncard_image (hP i)]; exact hcard i
  · have hij_sub : P i ∪ P j ⊆ M.E := union_subset (hP i) (hP j)
    rw [← e.image_union, e.isCircuit_image_iff hij_sub, Iso.isCocircuit_image_iff e hij_sub]
    exact hcc i j hij

/-- Bundled matroid isomorphisms preserve `PaperLib.Matroid.IsSpike`. -/
theorem Iso.isSpike_iff (e : M.Iso N) : IsSpike M ↔ IsSpike N :=
  ⟨isSpike_of_iso e, isSpike_of_iso e.symm⟩

/-- Matroid isomorphism preserves `PaperLib.Matroid.IsSpike`. -/
theorem IsIso.isSpike_iff (h : M.IsIso N) : IsSpike M ↔ IsSpike N :=
  let ⟨e⟩ := h; Iso.isSpike_iff e

private lemma list_take_pmap {γ δ : Type*} {p : γ → Prop} (f : ∀ a, p a → δ) :
    ∀ (L : List γ) (h : ∀ a ∈ L, p a) (k : ℕ),
      (L.pmap f h).take k = (L.take k).pmap f (fun a ha ↦ h a (List.mem_of_mem_take ha))
  | [], _, _ => by simp
  | _ :: _, _, 0 => by simp
  | a :: L, h, k + 1 => by simp [list_take_pmap f L _ k]

private lemma hasPathWidthThree_of_iso (e : M.Iso N) (h : HasPathWidthThree M) :
    HasPathWidthThree N := by
  rcases h with ⟨L, hnodup, hunion, htc⟩
  have hmem : ∀ x ∈ L, x ∈ M.E := fun x hx ↦ hunion ▸ hx
  let f : ∀ x : α, x ∈ M.E → β := fun x hx ↦ (e.toEquiv ⟨x, hx⟩).1
  have hinj : ∀ (a : α) (ha : a ∈ M.E) (b : α) (hb : b ∈ M.E), f a ha = f b hb → a = b := by
    intro a ha b hb hab
    exact congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext hab))
  let L' : List β := L.pmap f hmem
  refine ⟨L', hnodup.pmap hinj, ?_, fun k hk ↦ ?_⟩
  · ext y
    simp only [L', mem_ofPred_eq, List.mem_pmap]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hxL, rfl⟩; exact (e.toEquiv ⟨x, hmem x hxL⟩).2
    · obtain ⟨⟨x, hxM⟩, hx_eq⟩ := e.toEquiv.surjective ⟨y, hy⟩
      have hxL : x ∈ L := by change x ∈ {z | z ∈ L}; rw [hunion]; exact hxM
      exact ⟨x, hxL, congr_arg Subtype.val hx_eq⟩
  · rw [List.length_pmap] at hk
    have htake : L'.take k = (L.take k).pmap f (fun x hx ↦ hmem x (List.mem_of_mem_take hx)) :=
      list_take_pmap f L hmem k
    have himg : {y | y ∈ L'.take k} = e.image {x | x ∈ L.take k} := by
      ext y
      rw [htake]
      simp only [mem_ofPred_eq, List.mem_pmap, _root_.Matroid.Iso.image_def, mem_image,
        mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hxL, rfl⟩
        have hxM : x ∈ M.E := hmem x (List.mem_of_mem_take hxL)
        exact ⟨e.toEquiv ⟨x, hxM⟩, ⟨⟨x, hxM⟩, hxL, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, hxM⟩, hxL, rfl⟩, rfl⟩
        exact ⟨x, hxL, rfl⟩
    have hsub : {x | x ∈ L.take k} ⊆ M.E := fun x hx ↦ hmem x (List.mem_of_mem_take hx)
    rw [himg, e.tutteConn_image hsub]
    exact htc k hk

/-- Bundled matroid isomorphisms preserve `PaperLib.Matroid.HasPathWidthThree`. -/
theorem Iso.hasPathWidthThree_iff (e : M.Iso N) :
    HasPathWidthThree M ↔ HasPathWidthThree N :=
  ⟨hasPathWidthThree_of_iso e, hasPathWidthThree_of_iso e.symm⟩

/-- Matroid isomorphism preserves `PaperLib.Matroid.HasPathWidthThree`. -/
theorem IsIso.hasPathWidthThree_iff (h : M.IsIso N) :
    HasPathWidthThree M ↔ HasPathWidthThree N :=
  let ⟨e⟩ := h; Iso.hasPathWidthThree_iff e

end Isomorphism

/-! ### 7. Non-Degenerate Witnesses Under Standard Lean Axioms -/

section Witnesses

private def wheel3Petal : Fin 3 → Set (Fin 6)
  | 0 => {0, 3}
  | 1 => {1, 4}
  | 2 => {2, 5}

private lemma wheel3Petal_disjoint : Pairwise (Disjoint on wheel3Petal) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, wheel3Petal]

private lemma wheel3Petal_iUnion : (⋃ i, wheel3Petal i) = (wheelMatroid 3 le_rfl).E := by
  rw [wheelMatroid_ground]
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  fin_cases x
  · exact ⟨0, by simp [wheel3Petal]⟩
  · exact ⟨1, by simp [wheel3Petal]⟩
  · exact ⟨2, by simp [wheel3Petal]⟩
  · exact ⟨0, by simp [wheel3Petal]⟩
  · exact ⟨1, by simp [wheel3Petal]⟩
  · exact ⟨2, by simp [wheel3Petal]⟩

private lemma wheel3Petal_ncard (i : Fin 3) : (wheel3Petal i).ncard = 2 := by
  fin_cases i <;> simp [wheel3Petal]

private lemma wheel3_isLink0 :
    (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink 0 none (some 0) :=
  ⟨0, rfl, Or.inl ⟨by simp, by simp⟩⟩

private lemma wheel3_isLink1 :
    (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink 1 (some 0) (some 1) :=
  ⟨1, rfl, Or.inl ⟨by simp, by simp⟩⟩

private lemma wheel3_isLink2 :
    (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink 2 none (some 1) :=
  ⟨2, rfl, Or.inl ⟨by simp, by simp⟩⟩

private lemma wheel3_isLink3 :
    (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink 3 (some 1) (some 2) :=
  ⟨3, rfl, Or.inl ⟨by simp, by simp⟩⟩

private lemma wheel3_isLink4 :
    (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink 4 none (some 2) :=
  ⟨4, rfl, Or.inl ⟨by simp, by simp⟩⟩

private lemma wheel3_isLink5 :
    (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink 5 (some 2) (some 0) :=
  ⟨5, rfl, Or.inl ⟨by simp, by simp⟩⟩

private lemma wheel3_cycle4_isCircuit
    {e₁ e₂ e₃ e₄ : Fin 6} {v₁ v₂ v₃ v₄ : Option (Fin 3)}
    (h₁ : (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink e₁ v₁ v₂)
    (h₂ : (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink e₂ v₂ v₃)
    (h₃ : (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink e₃ v₃ v₄)
    (h₄ : (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink e₄ v₄ v₁)
    (hv : [v₁, v₂, v₃, v₄].Nodup) (he : [e₁, e₂, e₃, e₄].Nodup) :
    (wheelMatroid 3 le_rfl).IsCircuit {e₁, e₂, e₃, e₄} := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hv he
  rcases hv with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  rcases he with ⟨⟨he12, he13, he14⟩, _⟩
  rw [wheelMatroid_def, Graph.cycleMatroid_isCircuit_iff]
  refine ⟨v₁, Set.mem_univ _,
    Graph.Walk.cons e₁ h₁ (Graph.Walk.cons e₂ h₂
      (Graph.Walk.cons e₃ h₃ (Graph.Walk.cons e₄ h₄ Graph.Walk.nil))),
    (Graph.Walk.cons_isCycle_iff _ _ _).mpr
      ⟨(Graph.Walk.isPath_cons _ _ _).mpr
        ⟨(Graph.Walk.isPath_cons _ _ _).mpr
          ⟨(Graph.Walk.isPath_cons _ _ _).mpr
            ⟨by simp, by simp [Ne.symm h14]⟩,
            by simp [h34, Ne.symm h13]⟩,
          by simp [Ne.symm h12, h23, h24]⟩,
        by simp [he12, he13, he14]⟩,
    by
      ext d
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Graph.Walk.edges_cons,
        Graph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]⟩

private lemma deleteEdges_pair_reachable {V E : Type*} {G : Graph V E}
    {D : Set E} {f : E} {u v : V} (hf : (G.deleteEdges D).IsLink f u v) :
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({u, v} : Set V), (G.deleteEdges D).Reachable a b := by
  intro a ha b hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Graph.Reachable.refl hf.left_mem
  · exact hf.reachable
  · exact hf.symm.reachable
  · exact Graph.Reachable.refl hf.right_mem

private lemma wheel3_bond4_isCocircuit
    {D : Set (Fin 6)} {f₀ f₁ : Fin 6} {u₀ u₁ w₀ w₁ : Option (Fin 3)}
    (hf₀ : f₀ ∉ D) (hf₁ : f₁ ∉ D)
    (hcompl : ∀ e : Fin 6, e ∉ D → e = f₀ ∨ e = f₁)
    (hl₀ : (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink f₀ u₀ u₁)
    (hl₁ : (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink f₁ w₀ w₁)
    (hdisj : u₀ ≠ w₀ ∧ u₀ ≠ w₁ ∧ u₁ ≠ w₀ ∧ u₁ ≠ w₁)
    (huniv : ∀ z : Option (Fin 3), z = u₀ ∨ z = u₁ ∨ z = w₀ ∨ z = w₁)
    (hbridge : ∀ e ∈ D,
      ∃ x ∈ ({u₀, u₁} : Set (Option (Fin 3))), ∃ y ∈ ({w₀, w₁} : Set (Option (Fin 3))),
        (wheelGraph 3 le_rfl (Function.Embedding.refl _)).IsLink e x y) :
    (wheelMatroid 3 le_rfl).IsCocircuit D := by
  let G := wheelGraph 3 le_rfl (Function.Embedding.refl _)
  rw [isCocircuit_def, wheelMatroid_def, ← Graph.bondMatroid_def]
  change G.bondMatroid.IsCircuit D
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  have hEG : E(G) = Set.univ := by
    rw [wheelGraph_edgeSet]; exact Set.range_eq_univ.mpr fun x ↦ ⟨x, rfl⟩
  have hreach_G : ∀ x y : Option (Fin 3), G.Reachable x y := by
    have h0 : ∀ z : Option (Fin 3), G.Reachable none z := fun z ↦ by
      cases z with
      | none => exact Graph.Reachable.refl (Set.mem_univ _)
      | some j =>
        fin_cases j
        · exact wheel3_isLink0.reachable
        · exact wheel3_isLink2.reachable
        · exact wheel3_isLink4.reachable
    exact fun x y ↦ (h0 x).symm.trans (h0 y)
  refine ⟨?_, fun e heD ↦ ?_⟩
  · rw [dep_iff, Graph.bondMatroid_indep_iff, Graph.bondMatroid_ground, hEG,
      and_iff_left (Set.subset_univ _)]
    intro hreach
    obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp ((hreach.2 (x := u₀) (y := w₀)).mpr (hreach_G u₀ w₀))
    have hstay : ∀ {x y : Option (Fin 3)}, (G.deleteEdges D).Walk x y →
        x ∈ ({u₀, u₁} : Set (Option (Fin 3))) → y ∈ ({u₀, u₁} : Set (Option (Fin 3))) := by
      intro x y q
      induction q with
      | nil => exact fun hx ↦ hx
      | cons e' hlink' _ ih =>
        intro hx
        rw [Graph.deleteEdges_isLink] at hlink'
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hcompl e' hlink'.2 with rfl | rfl
        · rcases G.eq_or_eq_of_isLink_of_isLink hlink'.1.symm hl₀ with rfl | rfl
          · exact ih (Or.inl rfl)
          · exact ih (Or.inr rfl)
        · rcases G.eq_or_eq_of_isLink_of_isLink hlink'.1 hl₁ with h1 | h1 <;>
            rcases hx with rfl | rfl
          · exact absurd h1 hdisj.1
          · exact absurd h1 hdisj.2.2.1
          · exact absurd h1 hdisj.2.1
          · exact absurd h1 hdisj.2.2.2
    have hw₀ : w₀ ∈ ({u₀, u₁} : Set (Option (Fin 3))) := hstay p (Or.inl rfl)
    rcases hw₀ with h1 | h1
    · exact hdisj.1 h1.symm
    · exact hdisj.2.2.1 h1.symm
  · rw [Graph.bondMatroid_indep_iff, hEG, and_iff_right (Set.subset_univ _)]
    obtain ⟨x₀, hx₀, y₀, hy₀, hle⟩ := hbridge e heD
    have hl₀' : (G.deleteEdges (D \ {e})).IsLink f₀ u₀ u₁ := by
      rw [Graph.deleteEdges_isLink]; exact ⟨hl₀, fun h ↦ hf₀ h.1⟩
    have hl₁' : (G.deleteEdges (D \ {e})).IsLink f₁ w₀ w₁ := by
      rw [Graph.deleteEdges_isLink]; exact ⟨hl₁, fun h ↦ hf₁ h.1⟩
    have hle' : (G.deleteEdges (D \ {e})).IsLink e x₀ y₀ := by
      rw [Graph.deleteEdges_isLink]; exact ⟨hle, fun h ↦ h.2 rfl⟩
    have hu_reach := deleteEdges_pair_reachable hl₀'
    have hw_reach := deleteEdges_pair_reachable hl₁'
    have hall : ∀ z : Option (Fin 3), (G.deleteEdges (D \ {e})).Reachable u₀ z := by
      intro z
      rcases huniv z with rfl | rfl | rfl | rfl
      · exact Graph.Reachable.refl (Set.mem_univ _)
      · exact hu_reach u₀ (Or.inl rfl) z (Or.inr rfl)
      · exact (hu_reach u₀ (Or.inl rfl) x₀ hx₀).trans
          (hle'.reachable.trans (hw_reach y₀ hy₀ z (Or.inl rfl)))
      · exact (hu_reach u₀ (Or.inl rfl) x₀ hx₀).trans
          (hle'.reachable.trans (hw_reach y₀ hy₀ z (Or.inr rfl)))
    exact fun a b ↦ iff_of_true ((hall a).symm.trans (hall b)) (hreach_G a b)

private lemma wheel3Petal_union_cases {Q : Set (Fin 6) → Prop}
    (h01 : Q {0, 1, 3, 4}) (h12 : Q {1, 2, 4, 5}) (h02 : Q {0, 2, 3, 5})
    {i j : Fin 3} (hij : i ≠ j) : Q (wheel3Petal i ∪ wheel3Petal j) := by
  have e01 : wheel3Petal 0 ∪ wheel3Petal 1 = {0, 1, 3, 4} := by
    ext x; simp only [wheel3Petal, mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  have e12 : wheel3Petal 1 ∪ wheel3Petal 2 = {1, 2, 4, 5} := by
    ext x; simp only [wheel3Petal, mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  have e02 : wheel3Petal 0 ∪ wheel3Petal 2 = {0, 2, 3, 5} := by
    ext x; simp only [wheel3Petal, mem_union, mem_insert_iff, mem_singleton_iff]; tauto
  fin_cases i <;> fin_cases j <;> dsimp
  · exact absurd rfl hij
  · rwa [e01]
  · rwa [e02]
  · rwa [union_comm, e01]
  · exact absurd rfl hij
  · rwa [e12]
  · rwa [union_comm, e02]
  · rwa [union_comm, e12]
  · exact absurd rfl hij

private lemma wheel3Petal_union_isCircuit {i j : Fin 3} (hij : i ≠ j) :
    (wheelMatroid 3 le_rfl).IsCircuit (wheel3Petal i ∪ wheel3Petal j) :=
  wheel3Petal_union_cases
    (wheel3_cycle4_isCircuit wheel3_isLink0 wheel3_isLink1 wheel3_isLink3 wheel3_isLink4.symm
      (by decide) (by decide))
    (wheel3_cycle4_isCircuit wheel3_isLink1 wheel3_isLink2.symm wheel3_isLink4 wheel3_isLink5
      (by decide) (by decide))
    (wheel3_cycle4_isCircuit wheel3_isLink0.symm wheel3_isLink2 wheel3_isLink3 wheel3_isLink5
      (by decide) (by decide))
    hij

private lemma wheel3Petal_union_isCocircuit {i j : Fin 3} (hij : i ≠ j) :
    (wheelMatroid 3 le_rfl).IsCocircuit (wheel3Petal i ∪ wheel3Petal j) := by
  refine wheel3Petal_union_cases ?_ ?_ ?_ hij
  · refine wheel3_bond4_isCocircuit (f₀ := 2) (f₁ := 5)
      (u₀ := none) (u₁ := some 1) (w₀ := some 2) (w₁ := some 0)
      (by decide) (by decide) (fun e he ↦ by fin_cases e <;> simp_all)
      wheel3_isLink2 wheel3_isLink5 (by decide) (fun z ↦ by fin_cases z <;> simp)
      fun e he ↦ ?_
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨none, Or.inl rfl, some 0, Or.inr rfl, wheel3_isLink0⟩
    · exact ⟨some 1, Or.inr rfl, some 0, Or.inr rfl, wheel3_isLink1.symm⟩
    · exact ⟨some 1, Or.inr rfl, some 2, Or.inl rfl, wheel3_isLink3⟩
    · exact ⟨none, Or.inl rfl, some 2, Or.inl rfl, wheel3_isLink4⟩
  · refine wheel3_bond4_isCocircuit (f₀ := 0) (f₁ := 3)
      (u₀ := none) (u₁ := some 0) (w₀ := some 1) (w₁ := some 2)
      (by decide) (by decide) (fun e he ↦ by fin_cases e <;> simp_all)
      wheel3_isLink0 wheel3_isLink3 (by decide) (fun z ↦ by fin_cases z <;> simp)
      fun e he ↦ ?_
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨some 0, Or.inr rfl, some 1, Or.inl rfl, wheel3_isLink1⟩
    · exact ⟨none, Or.inl rfl, some 1, Or.inl rfl, wheel3_isLink2⟩
    · exact ⟨none, Or.inl rfl, some 2, Or.inr rfl, wheel3_isLink4⟩
    · exact ⟨some 0, Or.inr rfl, some 2, Or.inr rfl, wheel3_isLink5.symm⟩
  · refine wheel3_bond4_isCocircuit (f₀ := 1) (f₁ := 4)
      (u₀ := some 0) (u₁ := some 1) (w₀ := none) (w₁ := some 2)
      (by decide) (by decide) (fun e he ↦ by fin_cases e <;> simp_all)
      wheel3_isLink1 wheel3_isLink4 (by decide) (fun z ↦ by fin_cases z <;> simp)
      fun e he ↦ ?_
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨some 0, Or.inl rfl, none, Or.inl rfl, wheel3_isLink0.symm⟩
    · exact ⟨some 1, Or.inr rfl, none, Or.inl rfl, wheel3_isLink2.symm⟩
    · exact ⟨some 1, Or.inr rfl, some 2, Or.inr rfl, wheel3_isLink3⟩
    · exact ⟨some 0, Or.inl rfl, some 2, Or.inr rfl, wheel3_isLink5.symm⟩

/-- The wheel matroid `wheelMatroid 3 le_rfl` (`M(K_4)`) is a spike, witnessed by its three
opposite-edge pairs `{0, 3}`, `{1, 4}`, and `{2, 5}`. -/
theorem wheelMatroid_three_isSpike : IsSpike (wheelMatroid 3 le_rfl) :=
  ⟨3, wheel3Petal, le_rfl, wheel3Petal_disjoint, wheel3Petal_iUnion, wheel3Petal_ncard,
    fun _ _ hij ↦ ⟨wheel3Petal_union_isCircuit hij, wheel3Petal_union_isCocircuit hij⟩⟩

private lemma wheel3Petal_rk (i : Fin 3) :
    (wheelMatroid 3 le_rfl).rk (wheel3Petal i) = 2 := by
  obtain ⟨j, hji⟩ := exists_ne_of_three_le le_rfl i
  have hC : (wheelMatroid 3 le_rfl).IsCircuit (wheel3Petal i ∪ wheel3Petal j) :=
    wheel3Petal_union_isCircuit hji.symm
  obtain ⟨e, hej⟩ := (Set.ncard_pos (Set.toFinite (wheel3Petal j))).mp
    (by rw [wheel3Petal_ncard]; decide)
  have hind : (wheelMatroid 3 le_rfl).Indep ((wheel3Petal i ∪ wheel3Petal j) \ {e}) :=
    hC.sdiff_singleton_indep (Or.inr hej)
  have hsub : wheel3Petal i ⊆ (wheel3Petal i ∪ wheel3Petal j) \ {e} :=
    subset_sdiff.mpr ⟨subset_union_left,
      disjoint_singleton_right.mpr fun hei ↦
        disjoint_left.mp (wheel3Petal_disjoint hji.symm) hei hej⟩
  rw [(hind.subset hsub).rk_eq_ncard, wheel3Petal_ncard]

private lemma wheel3Petal_union_rk {i j : Fin 3} (hij : i ≠ j) :
    (wheelMatroid 3 le_rfl).rk (wheel3Petal i ∪ wheel3Petal j) = 3 := by
  have hC := wheel3Petal_union_isCircuit hij
  have h1 := isCircuit_rk_add_one hC
  have hcard : (wheel3Petal i ∪ wheel3Petal j).ncard = 4 := by
    rw [ncard_union_eq (wheel3Petal_disjoint hij) (Set.toFinite _) (Set.toFinite _),
      wheel3Petal_ncard, wheel3Petal_ncard]
  omega

private lemma wheel3Petal_compl_eq (i : Fin 3) :
    ∃ j k : Fin 3, j ≠ k ∧ (wheelMatroid 3 le_rfl).E \ wheel3Petal i =
      wheel3Petal j ∪ wheel3Petal k := by
  fin_cases i
  · refine ⟨1, 2, by decide, ?_⟩
    rw [wheelMatroid_ground]; ext x; fin_cases x <;> simp [wheel3Petal]
  · refine ⟨0, 2, by decide, ?_⟩
    rw [wheelMatroid_ground]; ext x; fin_cases x <;> simp [wheel3Petal]
  · refine ⟨0, 1, by decide, ?_⟩
    rw [wheelMatroid_ground]; ext x; fin_cases x <;> simp [wheel3Petal]

private lemma wheel3Petal_tutteConn (i : Fin 3) :
    (wheelMatroid 3 le_rfl).tutteConn (wheel3Petal i) = 2 := by
  obtain ⟨j, k, hjk, hcompl⟩ := wheel3Petal_compl_eq i
  have h1 := (wheelMatroid 3 le_rfl).tutteConn_add_rank (wheel3Petal i)
  rw [hcompl, wheel3Petal_rk i, wheel3Petal_union_rk hjk, wheelMatroid_rank] at h1
  omega

private lemma wheel3Petal_union_tutteConn {i j : Fin 3} (hij : i ≠ j) :
    (wheelMatroid 3 le_rfl).tutteConn (wheel3Petal i ∪ wheel3Petal j) = 2 := by
  obtain ⟨k, hki, hkj⟩ := exists_ne_pair_of_three_le le_rfl i j
  have hcompl : (wheelMatroid 3 le_rfl).E \ (wheel3Petal i ∪ wheel3Petal j) = wheel3Petal k := by
    rw [wheelMatroid_ground]
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      first
      | exact absurd rfl hij
      | exact absurd rfl hki
      | exact absurd rfl hkj
      | (ext x; fin_cases x <;> simp [wheel3Petal])
  have h1 := (wheelMatroid 3 le_rfl).tutteConn_add_rank (wheel3Petal i ∪ wheel3Petal j)
  rw [hcompl, wheel3Petal_union_rk hij, wheel3Petal_rk k, wheelMatroid_rank] at h1
  omega

/-- The wheel matroid `wheelMatroid 3 le_rfl` (`M(K_4)`) admits a spike-like anemone of order `3`
given by its three opposite-edge pairs `{0, 3}`, `{1, 4}`, and `{2, 5}`. -/
theorem wheelMatroid_three_isSpikeLikeAnemone :
    ∃ P : Fin 3 → Set (Fin 6), IsSpikeLikeAnemone (wheelMatroid 3 le_rfl) P := by
  classical
  refine ⟨wheel3Petal, le_rfl, ⟨⟨by decide, wheel3Petal_disjoint, wheel3Petal_iUnion,
    fun i ↦ (wheel3Petal_ncard i).ge, fun i ↦ (wheel3Petal_tutteConn i).le, fun i ↦ ?_⟩,
    fun J ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · let k : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    have hik : i ≠ k := by fin_cases i <;> decide
    exact (wheel3Petal_union_tutteConn hik).le
  · have hJ : (⋃ j ∈ J, wheel3Petal j) =
        (if 0 ∈ J then wheel3Petal 0 else ∅) ∪
        ((if 1 ∈ J then wheel3Petal 1 else ∅) ∪
          (if 2 ∈ J then wheel3Petal 2 else ∅)) := by
      ext x
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ,
        Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false]
      by_cases h0 : 0 ∈ J <;> by_cases h1 : 1 ∈ J <;> by_cases h2 : 2 ∈ J <;>
        simp [h0, h1, h2]
    rw [hJ]
    by_cases h0 : 0 ∈ J <;> by_cases h1 : 1 ∈ J <;> by_cases h2 : 2 ∈ J <;>
      simp only [h0, h1, h2, ↓reduceIte, empty_union, union_empty, tutteConn_empty]
    · have huniv : wheel3Petal 0 ∪ (wheel3Petal 1 ∪ wheel3Petal 2) =
          (wheelMatroid 3 le_rfl).E := by
        rw [← wheel3Petal_iUnion]
        ext x
        simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.isValue,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false]
      rw [huniv, tutteConn_ground]; decide
    · exact (wheel3Petal_union_tutteConn (by decide : (0 : Fin 3) ≠ 1)).le
    · exact (wheel3Petal_union_tutteConn (by decide : (0 : Fin 3) ≠ 2)).le
    · exact (wheel3Petal_tutteConn 0).le
    · exact (wheel3Petal_union_tutteConn (by decide : (1 : Fin 3) ≠ 2)).le
    · exact (wheel3Petal_tutteConn 1).le
    · exact (wheel3Petal_tutteConn 2).le
    · decide
  · have h1 := localConn_add_rk_union (M := wheelMatroid 3 le_rfl) (wheel3Petal i) (wheel3Petal j)
    rw [wheel3Petal_rk i, wheel3Petal_rk j, wheel3Petal_union_rk hij] at h1
    omega

private lemma ncard_biUnion_finset {ι α : Type*} (s : Finset ι)
    (f : ι → Set α) (hdisj : Pairwise (Disjoint on f)) (hfin : ∀ i, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih,
      ncard_union_eq
        (disjoint_iUnion₂_right.mpr fun b hb ↦ hdisj (ne_of_mem_of_not_mem hb ha).symm)
        (hfin a) (s.finite_toSet.biUnion fun b _ ↦ hfin b)]

/-- The uniform matroid `unif 2 4` admits no paddle (since `3` pairwise disjoint petals of size at
least `2` would require at least `6` elements). -/
theorem unif_two_four_not_isPaddle (m : ℕ) :
    ¬ ∃ P : Fin m → Set (Fin 4), IsPaddle (unif 2 4) P := by
  rintro ⟨P, hm, ⟨⟨_, hdisj, _, hcard, _⟩, _⟩, _⟩
  have hsum_le : ∑ i : Fin m, (P i).ncard ≤ (Set.univ : Set (Fin 4)).ncard := by
    have hunion_sub : (⋃ i ∈ (Finset.univ : Finset (Fin m)), P i) ⊆ Set.univ :=
      Set.subset_univ _
    rw [← ncard_biUnion_finset Finset.univ P hdisj fun i ↦ Set.toFinite (P i)]
    exact Set.ncard_le_ncard hunion_sub Set.finite_univ
  have htwo_le : ∑ _i : Fin m, 2 ≤ ∑ i : Fin m, (P i).ncard :=
    Finset.sum_le_sum fun i _ ↦ hcard i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Set.ncard_univ, Nat.card_eq_fintype_card] at hsum_le htwo_le
  omega

/-- The uniform matroid `unif 2 4` has path-width three, witnessed by `[0, 1, 2, 3]`. -/
theorem unif_two_four_hasPathWidthThree : HasPathWidthThree (unif 2 4) := by
  refine ⟨[0, 1, 2, 3], by decide, ?_, fun k _ ↦ ?_⟩
  · rw [unif_ground]; ext x; fin_cases x <;> simp
  · rw [tutteConn_def, unif_rk_eq, unif_rk_eq, unif_rank_eq]
    omega

/-- Negative boundary witness: the empty matroid is not a spike. -/
example (α : Type*) : ¬ IsSpike (emptyOn α) := by
  rintro ⟨m, P, hm, _, hunion, hcard, _⟩
  have h0 : P ⟨0, by omega⟩ ⊆ ∅ := by
    rw [← emptyOn_ground (α := α), ← hunion]
    exact Set.subset_iUnion P ⟨0, by omega⟩
  have hnc := hcard ⟨0, by omega⟩
  rw [Set.subset_empty_iff.mp h0, Set.ncard_empty] at hnc
  omega

/-- Negative boundary witness: `unif 2 4` is not a spike (since `3 ≤ m` requires at least `6`
elements). -/
example : ¬ IsSpike (unif 2 4) := by
  rintro ⟨m, P, hm, hdisj, _, hcard, _⟩
  have hsum_le : ∑ i : Fin m, (P i).ncard ≤ (Set.univ : Set (Fin 4)).ncard := by
    rw [← ncard_biUnion_finset Finset.univ P hdisj fun i ↦ Set.toFinite (P i)]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  have htwo_le : ∑ _i : Fin m, 2 ≤ ∑ i : Fin m, (P i).ncard :=
    Finset.sum_le_sum fun i _ ↦ (hcard i).ge
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Set.ncard_univ, Nat.card_eq_fintype_card] at hsum_le htwo_le
  omega

private def unif26Petal : Fin 3 → Set (Fin 6)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {4, 5}

private lemma unif_two_six_threeConnected : (unif 2 6).ThreeConnected :=
  threeConnected_iff.mpr fun X ↦
    ⟨connected_iff_forall_not_isTutteSeparation_one.mp
        (unif_connected_iff.mpr (Or.inr ⟨by decide, by decide⟩)) X,
      fun h2 ↦ by
        have htc := h2.tutteConn_le
        have hX := h2.le_ncard
        have hXc := h2.le_ncard_compl
        rw [tutteConn_def, unif_rk_eq, unif_rk_eq, unif_rank_eq] at htc
        omega⟩

private lemma unif_two_six_isPaddle : IsPaddle (unif 2 6) unif26Petal := by
  have hdisj : Pairwise (Disjoint on unif26Petal) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, unif26Petal]
  have hunion : (⋃ i, unif26Petal i) = (unif 2 6).E := by
    rw [unif_ground]
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    fin_cases x
    · exact ⟨0, by simp [unif26Petal]⟩
    · exact ⟨0, by simp [unif26Petal]⟩
    · exact ⟨1, by simp [unif26Petal]⟩
    · exact ⟨1, by simp [unif26Petal]⟩
    · exact ⟨2, by simp [unif26Petal]⟩
    · exact ⟨2, by simp [unif26Petal]⟩
  have hcard : ∀ i : Fin 3, (unif26Petal i).ncard = 2 := by
    intro i
    fin_cases i <;> simp [unif26Petal]
  have htc : ∀ X : Set (Fin 6), (unif 2 6).tutteConn X ≤ 2 := fun X ↦ by
    rw [tutteConn_def, unif_rk_eq, unif_rk_eq, unif_rank_eq]
    omega
  refine ⟨le_rfl, ⟨⟨by decide, hdisj, hunion, fun i ↦ (hcard i).ge, fun i ↦ htc _,
    fun i ↦ htc _⟩, fun J ↦ htc _⟩, fun i j _ ↦ ?_⟩
  rw [localConn_def, unif_rk_eq, unif_rk_eq, unif_rk_eq, hcard i, hcard j]
  have hunion_card : 2 ≤ (unif26Petal i ∪ unif26Petal j).ncard :=
    (hcard i).symm.trans_le (Set.ncard_le_ncard subset_union_left (Set.toFinite _))
  omega

/-- Positive non-vacuity witness: `unif 2 6` is finite and `3`-connected, and admits the `3`-petal
paddle `unif26Petal` (`0 ↦ {0, 1}`, `1 ↦ {2, 3}`, `2 ↦ {4, 5}`). -/
example : (unif 2 6).Finite ∧ (unif 2 6).ThreeConnected ∧ IsPaddle (unif 2 6) unif26Petal :=
  ⟨inferInstance, unif_two_six_threeConnected, unif_two_six_isPaddle⟩

/-- Positive non-vacuity witness: `(unif 2 6)✶` is finite and `3`-connected, and admits
`unif26Petal` as a copaddle via `PaperLib.Matroid.IsPaddle.dual_isCopaddle`. -/
example : (unif 2 6)✶.Finite ∧ (unif 2 6)✶.ThreeConnected ∧ IsCopaddle (unif 2 6)✶ unif26Petal := by
  have h3_dual : (unif 2 6)✶.ThreeConnected := unif_two_six_threeConnected.dual
  have hp_dual : IsPaddle ((unif 2 6)✶)✶ unif26Petal := by
    rw [dual_dual]
    exact unif_two_six_isPaddle
  exact ⟨inferInstance, h3_dual, IsPaddle.dual_isCopaddle h3_dual hp_dual⟩

/-- Positive joint-hypothesis witness for `PaperLib.Matroid.IsPaddle.dual_isCopaddle`,
`PaperLib.Matroid.IsCopaddle.dual_isPaddle`, `PaperLib.Matroid.isCopaddle_dual_iff`, and
`PaperLib.Matroid.isPaddle_dual_iff`: `unif 2 6` and `(unif 2 6)✶` are finite `3`-connected
matroids jointly inhabiting both directions of the paddle–copaddle duality correspondence on the
`3`-petal partition `0 ↦ {0, 1}`, `1 ↦ {2, 3}`, `2 ↦ {4, 5}`. -/
example :
    ∃ P : Fin 3 → Set (Fin 6),
      P 0 = {0, 1} ∧ P 1 = {2, 3} ∧ P 2 = {4, 5} ∧
      (unif 2 6).Finite ∧
      (unif 2 6)✶.Finite ∧
      (unif 2 6).ThreeConnected ∧
      (unif 2 6)✶.ThreeConnected ∧
      IsPaddle (unif 2 6) P ∧
      IsCopaddle (unif 2 6)✶ P ∧
      (IsPaddle ((unif 2 6)✶)✶ P ↔ IsCopaddle (unif 2 6)✶ P) ∧
      (IsCopaddle (unif 2 6)✶ P ↔ IsPaddle (unif 2 6) P) := by
  have h3 : (unif 2 6).ThreeConnected := unif_two_six_threeConnected
  have h3_dual : (unif 2 6)✶.ThreeConnected := h3.dual
  have hp : IsPaddle (unif 2 6) unif26Petal := unif_two_six_isPaddle
  have hp_dual : IsPaddle ((unif 2 6)✶)✶ unif26Petal := by
    rw [dual_dual]
    exact hp
  have hc : IsCopaddle (unif 2 6)✶ unif26Petal := IsPaddle.dual_isCopaddle h3_dual hp_dual
  have hp_back : IsPaddle (unif 2 6) unif26Petal := IsCopaddle.dual_isPaddle h3 hc
  exact ⟨unif26Petal, rfl, rfl, rfl, inferInstance, inferInstance, h3, h3_dual, hp_back, hc,
    isCopaddle_dual_iff h3_dual, isPaddle_dual_iff h3⟩

end Witnesses

end PaperLib.Matroid
