/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.SetPair

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Equality Rigidity in Bollobás's Two-Families Theorem

This module formalizes the exact equality case of Bollobás's two-families theorem (Bollobás 1965)
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Injectivity and covering of separating loci**: in any cross-disjoint set-pair family `(A, B)`,
   both `A` and `B` are injective (even when `A i = ∅` or `B i = ∅`), and when `Fintype.card ι =
   (a + b).choose a` on a finite ground type `X` with uniform sizes `(A i).card = a` and
   `(B i).card = b`, the pairwise disjoint separating loci `Numbering.separatingFinset (A i) (B i)`
   cover all of `Finset.univ : Finset (Numbering X)`.
2. **Permutation swap lemma**: for any `i₀ : ι`, `x ∈ A i₀`, and `y ∈ B i₀`, constructing
   five-block linear orderings on `U := Finset.univ.biUnion fun i ↦ A i ∪ B i` produces an index
   `k : ι` with `A k = insert y (A i₀ \ {x})` and `B k = insert x (B i₀ \ {y})`.
3. **Equality classification**: whenever `IsCrossDisjointPairs A B` holds with `(A i).card = a`,
   `(B i).card = b`, and `Fintype.card ι = (a + b).choose a` (or `Nat.card ι = (a + b).choose a`
   without assuming `[Fintype ι]`), there exists `S : Finset α` with `S.card = a + b`,
   `B i = S \ A i` for all `i`, and `Set.range A = (S.powersetCard a : Set (Finset α))`; in
   particular `A i ∪ B i` is constant in `i`.
4. **Strengthening under upper size bounds**: when `1 ≤ a` and `1 ≤ b`, replacing exact sizes by
   `(A i).card ≤ a` and `(B i).card ≤ b` together with `Fintype.card ι = (a + b).choose a` still
   forces `(A i).card = a` and `(B i).card = b` for all `i`, yielding the same full classification.
5. **Realizations and sharpness counterexamples**: concrete `a = 2, b = 1` realization on `ℤ`,
   strict-inequality failure when `Fintype.card ι < (a + b).choose a`, and an `a = 0, b = 1`
   counterexample showing `1 ≤ a` cannot be dropped from the upper-bounded classification.

## Main results

* `PaperLib.Finset.IsCrossDisjointPairs.inj_left`,
  `PaperLib.Finset.IsCrossDisjointPairs.inj_right`,
  `PaperLib.Finset.IsCrossDisjointPairs.biUnion_separatingFinset_eq_univ_of_card_eq`,
  `PaperLib.Finset.IsCrossDisjointPairs.exists_separatesPair_of_card_eq`: injectivity of `A` and
  `B` and full covering of `Numbering X` at equality.
* `PaperLib.Finset.IsCrossDisjointPairs.exists_insert_sdiff_of_card_eq`: permutation swap lemma
  producing the single-element exchange `(insert y (A i₀ \ {x}), insert x (B i₀ \ {y}))`.
* `PaperLib.Finset.exists_powersetCard_eq_of_isCrossDisjointPairs_of_card_eq`,
  `PaperLib.Finset.exists_powersetCard_eq_of_isCrossDisjointPairs_of_natCard_eq`: full equality
  classification of Bollobás's two-families theorem (`Fintype` and `Nat.card` forms).
* `PaperLib.Finset.union_eq_of_isCrossDisjointPairs_of_card_eq`,
  `PaperLib.Finset.powersetCard_eq_union_of_isCrossDisjointPairs_of_card_eq`: constancy of
  `A i ∪ B i` and explicit `S = A i₀ ∪ B i₀` presentation.
* `PaperLib.Finset.forall_card_eq_of_isCrossDisjointPairs_of_card_le`,
  `PaperLib.Finset.exists_powersetCard_eq_of_isCrossDisjointPairs_of_card_le`: equality rigidity
  under upper size bounds `(A i).card ≤ a`, `(B i).card ≤ b` when `1 ≤ a` and `1 ≤ b`.
* `PaperLib.Finset.exists_bollobasEquality_realization_int`,
  `PaperLib.Finset.exists_bollobasEquality_strict_lt_counterexample_int`,
  `PaperLib.Finset.exists_bollobasEquality_zero_left_counterexample_int`: concrete realization on
  `ℤ`, strict-inequality non-rigidity witness, and `a = 0` sharpness counterexample.

## References

* Béla Bollobás, *On generalized graphs*, Acta Math. Acad. Sci. Hungar. **16** (1965), 447–452,
  `doi:10.1007/bf01904851`.
* Gyula O. H. Katona, *A simple proof of the Erdős–Chao Ko–Rado theorem*, J. Combin. Theory
  Ser. B **13** (1972), 183–184, `doi:10.1016/0095-8956(72)90054-8`.
* Stasys Jukna, *Extremal Combinatorics*, 2nd ed., Texts in Theoretical Computer Science,
  Springer, Heidelberg, 2011, `doi:10.1007/978-3-642-17364-6`.
* László Lovász, *Combinatorial Problems and Exercises*, 2nd ed., AMS Chelsea Publishing,
  Providence, 2007, `doi:10.1090/chel/361`.

## Tags

extremal combinatorics, set families, Bollobás two-families theorem, equality rigidity
-/

public section

open Finset

namespace PaperLib.Finset

section InjectivityAndCovering

/-- In any cross-disjoint set-pair family `(A, B)` over an arbitrary ground type `α`, the left
component `A` is injective (even if some `A i = ∅`). -/
lemma IsCrossDisjointPairs.inj_left {α ι : Type*} {A B : ι → Finset α}
    (h : IsCrossDisjointPairs A B) : Function.Injective A := by
  intro i j hA
  by_contra hij
  exact h.not_disjoint hij (hA ▸ h.disjoint j)

/-- In any cross-disjoint set-pair family `(A, B)` over an arbitrary ground type `α`, the right
component `B` is injective (even if some `B i = ∅`). -/
lemma IsCrossDisjointPairs.inj_right {α ι : Type*} {A B : ι → Finset α}
    (h : IsCrossDisjointPairs A B) : Function.Injective B :=
  IsCrossDisjointPairs.inj_left h.symm

/-- When `(A, B)` is a cross-disjoint family of `(a, b)`-sized subsets of a finite type `X` with
`Fintype.card ι = (a + b).choose a`, the pairwise disjoint separating loci
`Numbering.separatingFinset (A i) (B i)` cover all of `Finset.univ : Finset (Numbering X)`. -/
theorem IsCrossDisjointPairs.biUnion_separatingFinset_eq_univ_of_card_eq
    {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] {A B : ι → Finset X} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, (A i).card = a)
    (hB : ∀ i, (B i).card = b) (hcard : Fintype.card ι = (a + b).choose a) :
    (Finset.univ.biUnion fun i ↦ Numbering.separatingFinset (A i) (B i)) = Finset.univ := by
  let S : Finset (Numbering X) :=
    Finset.univ.biUnion fun i ↦ Numbering.separatingFinset (A i) (B i)
  have hsum : S.card = ∑ i : ι, (Numbering.separatingFinset (A i) (B i)).card :=
    Finset.card_biUnion fun i _ j _ hij ↦ Numbering.pairwiseDisjoint_separatingFinset h hij
  have hmul :
      S.card * (a + b).choose a = Nat.factorial (Fintype.card X) * (a + b).choose a := by
    calc
      S.card * (a + b).choose a
          = (∑ i : ι, (Numbering.separatingFinset (A i) (B i)).card) * (a + b).choose a := by
            rw [hsum]
      _ = ∑ i : ι, (Numbering.separatingFinset (A i) (B i)).card * (a + b).choose a :=
            Finset.sum_mul _ _ _
      _ = ∑ _i : ι, Nat.factorial (Fintype.card X) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hid := Numbering.card_separatingFinset_mul_choose (h.disjoint i)
            rwa [hA i, hB i] at hid
      _ = Fintype.card ι * Nat.factorial (Fintype.card X) := by simp
      _ = Nat.factorial (Fintype.card X) * (a + b).choose a := by rw [hcard, Nat.mul_comm]
  have hScard : S.card = Nat.factorial (Fintype.card X) :=
    Nat.eq_of_mul_eq_mul_right (Nat.choose_add_pos a b) hmul
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [hScard, Finset.card_univ, Fintype.card_numbering]

/-- When `(A, B)` is a cross-disjoint family of `(a, b)`-sized subsets of a finite type `X` with
`Fintype.card ι = (a + b).choose a`, every numbering `σ : Numbering X` separates `(A k, B k)` for
some index `k : ι`. -/
theorem IsCrossDisjointPairs.exists_separatesPair_of_card_eq
    {X ι : Type*} [Fintype X] [Fintype ι] {A B : ι → Finset X} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, (A i).card = a)
    (hB : ∀ i, (B i).card = b) (hcard : Fintype.card ι = (a + b).choose a)
    (σ : Numbering X) :
    ∃ k : ι, Numbering.SeparatesPair σ (A k) (B k) := by
  classical
  have huniv := IsCrossDisjointPairs.biUnion_separatingFinset_eq_univ_of_card_eq h hA hB hcard
  have hmem : σ ∈ Finset.univ.biUnion fun i ↦ Numbering.separatingFinset (A i) (B i) := by
    rw [huniv]
    exact Finset.mem_univ σ
  rcases Finset.mem_biUnion.1 hmem with ⟨k, _, hk⟩
  exact ⟨k, Numbering.mem_separatingFinset.1 hk⟩

end InjectivityAndCovering

section PermutationSwap

private noncomputable def numberingOfRank {X : Type*} [Fintype X] (r : X → ℕ)
    (hr : Function.Injective r) : Numbering X :=
  let S : Finset ℕ := Finset.univ.image r
  have hS : S.card = Fintype.card X := by
    rw [Finset.card_image_of_injective _ hr, Finset.card_univ]
  let θ : ↥S ≃o Fin (Fintype.card X) := (S.orderIsoOfFin hS).symm
  let f : X → Fin (Fintype.card X) := fun x ↦
    θ ⟨r x, Finset.mem_image_of_mem r (Finset.mem_univ x)⟩
  have hf : Function.Injective f := fun _ _ hxy ↦
    hr (congrArg Subtype.val (θ.injective hxy))
  Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by rw [Fintype.card_fin]⟩)

private lemma numberingOfRank_lt_iff {X : Type*} [Fintype X] (r : X → ℕ)
    (hr : Function.Injective r) {x y : X} :
    numberingOfRank r hr x < numberingOfRank r hr y ↔ r x < r y := by
  simp only [numberingOfRank, Equiv.ofBijective_apply]
  exact OrderIso.lt_iff_lt _

private lemma block_rank_lt {X : Type*} [Fintype X] (b : X → ℕ) {x y : X} (hxy : b x < b y) :
    b x * (Fintype.card X + 1) + (Fintype.equivFin X x : ℕ) <
      b y * (Fintype.card X + 1) + (Fintype.equivFin X y : ℕ) := by
  let g := Fintype.equivFin X
  let N := Fintype.card X + 1
  have hx : (g x : ℕ) < N := Nat.lt_succ_of_lt (g x).2
  have hle : (b x + 1) * N ≤ b y * N := Nat.mul_le_mul_right N hxy
  calc
    b x * N + (g x : ℕ) < b x * N + N := Nat.add_lt_add_left hx _
    _ = (b x + 1) * N := by rw [Nat.succ_mul]
    _ ≤ b y * N := hle
    _ ≤ b y * N + (g y : ℕ) := Nat.le_add_right _ _

private lemma blockNumbering_rank_inj {X : Type*} [Fintype X] (b : X → ℕ) :
    Function.Injective (fun x ↦ b x * (Fintype.card X + 1) + (Fintype.equivFin X x : ℕ)) := by
  intro x y hxy
  dsimp only at hxy
  have hbx : ¬ b x < b y := fun hlt ↦ (block_rank_lt b hlt).ne hxy
  have hby : ¬ b y < b x := fun hlt ↦ (block_rank_lt b hlt).ne hxy.symm
  have hbeq : b x = b y := le_antisymm (not_lt.1 hby) (not_lt.1 hbx)
  rw [hbeq] at hxy
  exact (Fintype.equivFin X).injective (Fin.ext (Nat.add_left_cancel hxy))

private noncomputable def blockNumbering {X : Type*} [Fintype X] (b : X → ℕ) : Numbering X :=
  numberingOfRank _ (blockNumbering_rank_inj b)

private lemma blockNumbering_lt_of_lt {X : Type*} [Fintype X] (b : X → ℕ) {x y : X}
    (hxy : b x < b y) : blockNumbering b x < blockNumbering b y := by
  simp only [blockNumbering, numberingOfRank_lt_iff]
  exact block_rank_lt b hxy

private lemma le_of_blockNumbering_lt {X : Type*} [Fintype X] (b : X → ℕ) {x y : X}
    (hxy : blockNumbering b x < blockNumbering b y) : b x ≤ b y :=
  not_lt.1 fun hyx ↦ lt_asymm hxy (blockNumbering_lt_of_lt b hyx)

private lemma isCrossDisjointPairs_subtype {α ι : Type*} [DecidableEq α] {U : Finset α}
    {A B : ι → Finset α} (h : IsCrossDisjointPairs A B) (hsubA : ∀ i, A i ⊆ U) :
    IsCrossDisjointPairs (fun i ↦ (A i).subtype (· ∈ U)) (fun i ↦ (B i).subtype (· ∈ U)) := by
  refine ⟨fun i ↦ ?_, fun i j hij hdisj ↦ h.not_disjoint hij ?_⟩
  · rw [Finset.disjoint_left]
    intro u huA huB
    exact Finset.disjoint_left.1 (h.disjoint i)
      (Finset.mem_subtype.1 huA) (Finset.mem_subtype.1 huB)
  · rw [Finset.disjoint_left]
    intro z hzA hzB
    exact Finset.disjoint_left.1 hdisj
      (Finset.mem_subtype.2 hzA : (⟨z, hsubA i hzA⟩ : ↥U) ∈ (A i).subtype (· ∈ U))
      (Finset.mem_subtype.2 hzB : (⟨z, hsubA i hzA⟩ : ↥U) ∈ (B j).subtype (· ∈ U))

private lemma subtype_eq_insert_sdiff_imp {α : Type*} [DecidableEq α] {U S T : Finset α}
    (hS : S ⊆ U) (hT : T ⊆ U) {x y : ↥U}
    (hsub : S.subtype (· ∈ U) = insert y (T.subtype (· ∈ U) \ {x})) :
    S = insert y.1 (T \ {x.1}) := by
  have himg := congrArg (Finset.image Subtype.val) hsub
  have hS_img : (S.subtype (· ∈ U)).image Subtype.val = S := by
    ext z
    simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hS hz, hz⟩⟩
  have hT_img : (T.subtype (· ∈ U)).image Subtype.val = T := by
    ext z
    simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hT hz, hz⟩⟩
  rw [hS_img, Finset.image_insert, Finset.image_sdiff _ _ Subtype.val_injective, hT_img,
    Finset.image_singleton] at himg
  exact himg

private lemma exists_left_eq_insert_sdiff_of_card_eq
    {α ι : Type*} [DecidableEq α] [Fintype ι] {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, (A i).card = a)
    (hB : ∀ i, (B i).card = b) (hcard : Fintype.card ι = (a + b).choose a)
    {i₀ : ι} {x y : α} (hx : x ∈ A i₀) (hy : y ∈ B i₀) :
    ∃ k : ι, A k = insert y (A i₀ \ {x}) := by
  -- Step 1: Restrict `(A, B)` to the finite ambient union `U := ⋃ i, (A i ∪ B i)`.
  let U : Finset α := Finset.univ.biUnion fun i ↦ A i ∪ B i
  have hsubA : ∀ i, A i ⊆ U := fun i _ hz ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hz⟩
  have hsubB : ∀ i, B i ⊆ U := fun i _ hz ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hz⟩
  let A' : ι → Finset ↥U := fun i ↦ (A i).subtype (· ∈ U)
  let B' : ι → Finset ↥U := fun i ↦ (B i).subtype (· ∈ U)
  have hA' : ∀ i, (A' i).card = a := fun i ↦ by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun _ hz ↦ hsubA i hz), hA i]
  have hB' : ∀ i, (B' i).card = b := fun i ↦ by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun _ hz ↦ hsubB i hz), hB i]
  have hcross' : IsCrossDisjointPairs A' B' := isCrossDisjointPairs_subtype h hsubA
  let x' : ↥U := ⟨x, hsubA i₀ hx⟩
  let y' : ↥U := ⟨y, hsubB i₀ hy⟩
  have hx' : x' ∈ A' i₀ := Finset.mem_subtype.2 hx
  have hy' : y' ∈ B' i₀ := Finset.mem_subtype.2 hy
  -- Step 2: Order the five blocks `A' i₀ \ {x'}`, `{y'}`, `{x'}`, `B' i₀ \ {y'}`, `Z`
  -- and pick `k ≠ i₀` separated by the resulting numbering `σ₁`.
  let block₁ : ↥U → ℕ := fun u ↦
    if u ∈ A' i₀ then (if u = x' then 2 else 0)
    else if u ∈ B' i₀ then (if u = y' then 1 else 3)
    else 4
  have hb₁_x : block₁ x' = 2 := by simp [block₁, hx']
  have hb₁_y : block₁ y' = 1 := by
    have hyA : y' ∉ A' i₀ := Finset.disjoint_right.1 (hcross'.disjoint i₀) hy'
    simp [block₁, hyA, hy']
  let σ₁ : Numbering ↥U := blockNumbering block₁
  obtain ⟨k, hk⟩ :=
    IsCrossDisjointPairs.exists_separatesPair_of_card_eq hcross' hA' hB' hcard σ₁
  have hk_ne : k ≠ i₀ := by
    rintro rfl
    have hlt : σ₁ x' < σ₁ y' := (Numbering.separatesPair_iff.1 hk) hx' hy'
    exact lt_asymm hlt (blockNumbering_lt_of_lt block₁ (by rw [hb₁_y, hb₁_x]; decide))
  -- Step 3: Use `w ∈ A' i₀ ∩ B' k` and separation under `σ₁` to force
  -- `A' k = insert y' (A' i₀ \ {x'})`.
  have hnk : ¬ Disjoint (A' i₀) (B' k) := hcross'.not_disjoint hk_ne.symm
  rw [Finset.not_disjoint_iff] at hnk
  rcases hnk with ⟨w, hwA, hwB⟩
  have hbw : block₁ w ≤ 2 := by
    by_cases hwx : w = x'
    · subst hwx; simp [hb₁_x]
    · simp [block₁, hwA, hwx]
  have hAx_notMem : x' ∉ A' k := by
    intro hxAk
    by_cases hwx : w = x'
    · exact Finset.disjoint_left.1 (hcross'.disjoint k) hxAk (hwx ▸ hwB)
    · have hbw0 : block₁ w = 0 := by simp [block₁, hwA, hwx]
      have hlt : σ₁ x' < σ₁ w := (Numbering.separatesPair_iff.1 hk) hxAk hwB
      have hle := le_of_blockNumbering_lt block₁ hlt
      omega
  have hAk_sub : A' k ⊆ insert y' (A' i₀ \ {x'}) := by
    intro u hu
    have hlt : σ₁ u < σ₁ w := (Numbering.separatesPair_iff.1 hk) hu hwB
    have hle := (le_of_blockNumbering_lt block₁ hlt).trans hbw
    have hux : u ≠ x' := fun heq ↦ hAx_notMem (heq ▸ hu)
    by_cases huA : u ∈ A' i₀
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨huA, Finset.notMem_singleton.2 hux⟩)
    · by_cases huB : u ∈ B' i₀
      · by_cases huy : u = y'
        · exact Finset.mem_insert.2 (Or.inl huy)
        · have hbu3 : block₁ u = 3 := by simp [block₁, huA, huB, huy]
          omega
      · have hbu4 : block₁ u = 4 := by simp [block₁, huA, huB]
        omega
  have hAk_card : (insert y' (A' i₀ \ {x'})).card ≤ (A' k).card := by
    have hy_notMem : y' ∉ A' i₀ \ {x'} := fun hm ↦
      Finset.disjoint_right.1 (hcross'.disjoint i₀) hy' (Finset.mem_sdiff.1 hm).1
    rw [Finset.card_insert_of_notMem hy_notMem,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hx'), Finset.card_singleton,
      hA' i₀, hA' k]
    have hpos : 1 ≤ a := hA' i₀ ▸ Finset.card_pos.2 ⟨x', hx'⟩
    omega
  have hAk_eq : A' k = insert y' (A' i₀ \ {x'}) :=
    Finset.eq_of_subset_of_card_le hAk_sub hAk_card
  exact ⟨k, subtype_eq_insert_sdiff_imp (hsubA k) (hsubA i₀) hAk_eq⟩

/-- **Permutation Swap Lemma**: if `(A, B)` is a cross-disjoint family of `(a, b)`-sized subsets
with `Fintype.card ι = (a + b).choose a`, then for every `i₀ : ι`, `x ∈ A i₀`, and `y ∈ B i₀`,
there exists `k : ι` with `A k = insert y (A i₀ \ {x})` and `B k = insert x (B i₀ \ {y})`. -/
theorem IsCrossDisjointPairs.exists_insert_sdiff_of_card_eq
    {α ι : Type*} [DecidableEq α] [Fintype ι] {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, (A i).card = a)
    (hB : ∀ i, (B i).card = b) (hcard : Fintype.card ι = (a + b).choose a)
    {i₀ : ι} {x y : α} (hx : x ∈ A i₀) (hy : y ∈ B i₀) :
    ∃ k : ι, A k = insert y (A i₀ \ {x}) ∧ B k = insert x (B i₀ \ {y}) := by
  -- Step 1: Produce `k` realizing the left-side exchange `A k = insert y (A i₀ \ {x})`.
  obtain ⟨k, hkA⟩ := exists_left_eq_insert_sdiff_of_card_eq h hA hB hcard hx hy
  -- Step 2: By symmetry `h.symm`, produce `k'` realizing `B k' = insert x (B i₀ \ {y})`.
  have hcard' : Fintype.card ι = (b + a).choose b := by
    rw [hcard, Nat.add_comm, Nat.choose_symm_add, Nat.add_comm]
  obtain ⟨k', hk'B⟩ := exists_left_eq_insert_sdiff_of_card_eq h.symm hB hA hcard' hy hx
  -- Step 3: Show `Disjoint (A k) (B k')`, which forces `k = k'` by cross-disjointness.
  have hxy : x ≠ y := fun heq ↦ Finset.disjoint_left.1 (h.disjoint i₀) hx (heq ▸ hy)
  have hdisj_kk' : Disjoint (A k) (B k') := by
    rw [Finset.disjoint_left, hkA, hk'B]
    intro u huA huB
    rcases Finset.mem_insert.1 huA with rfl | huA'
    · rcases Finset.mem_insert.1 huB with hux | huB'
      · exact hxy hux.symm
      · exact (Finset.mem_sdiff.1 huB').2 (Finset.mem_singleton.2 rfl)
    · rcases Finset.mem_insert.1 huB with rfl | huB'
      · exact (Finset.mem_sdiff.1 huA').2 (Finset.mem_singleton.2 rfl)
      · exact Finset.disjoint_left.1 (h.disjoint i₀)
          (Finset.mem_sdiff.1 huA').1 (Finset.mem_sdiff.1 huB').1
  have hkk' : k = k' := by
    by_contra hne
    exact h.not_disjoint hne hdisj_kk'
  exact ⟨k, hkA, hkk' ▸ hk'B⟩

end PermutationSwap

section EqualityTheorem

private lemma union_insert_sdiff_eq {α : Type*} [DecidableEq α] {A B : Finset α}
    {x y : α} (hx : x ∈ A) (hy : y ∈ B) :
    insert y (A \ {x}) ∪ insert x (B \ {y}) = A ∪ B := by
  ext z
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ((rfl | ⟨hzA, _⟩) | (rfl | ⟨hzB, _⟩))
    · exact Or.inr hy
    · exact Or.inl hzA
    · exact Or.inl hx
    · exact Or.inr hzB
  · rintro (hzA | hzB)
    · by_cases hzx : z = x
      · exact Or.inr (Or.inl hzx)
      · exact Or.inl (Or.inr ⟨hzA, hzx⟩)
    · by_cases hzy : z = y
      · exact Or.inl (Or.inl hzy)
      · exact Or.inr (Or.inr ⟨hzB, hzy⟩)

private lemma sdiff_insert_sdiff_eq_erase {α : Type*} [DecidableEq α] {X A : Finset α}
    {x y : α} (hx : x ∉ X) :
    X \ insert y (A \ {x}) = (X \ A).erase y := by
  ext z
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro ⟨hzX, hzn⟩
    refine ⟨fun hzy ↦ hzn (Or.inl hzy), hzX, fun hzA ↦
      hzn (Or.inr ⟨hzA, fun hzx ↦ hx (hzx ▸ hzX)⟩)⟩
  · rintro ⟨hzy, hzX, hzA⟩
    refine ⟨hzX, ?_⟩
    rintro (rfl | ⟨hzA', _⟩)
    · exact hzy rfl
    · exact hzA hzA'

private lemma exists_eq_of_mem_powersetCard_of_card_sdiff
    {α ι : Type*} [DecidableEq α] [Fintype ι] {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, (A i).card = a)
    (hB : ∀ i, (B i).card = b) (hcard : Fintype.card ι = (a + b).choose a)
    {S : Finset α} (d : ℕ) {X : Finset α} (hX : X ∈ S.powersetCard a)
    (hex : ∃ i : ι, A i ∪ B i = S ∧ (X \ A i).card = d) :
    ∃ k : ι, A k = X ∧ B k = S \ X := by
  induction d generalizing X with
  | zero =>
    rcases hex with ⟨i, hiU, hdiff⟩
    have hXA : X ⊆ A i := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hdiff)
    have hX_eq : A i = X :=
      (Finset.eq_of_subset_of_card_le hXA
        (by rw [hA i, (Finset.mem_powersetCard.1 hX).2])).symm
    refine ⟨i, hX_eq, ?_⟩
    rw [← hiU, hX_eq]
    exact (Finset.union_sdiff_cancel_left (hX_eq ▸ h.disjoint i)).symm
  | succ d ih =>
    rcases hex with ⟨i, hiU, hdiff⟩
    have hXA_ne : (X \ A i).Nonempty := Finset.card_pos.1 (by omega)
    rcases hXA_ne with ⟨y, hy⟩
    rw [Finset.mem_sdiff] at hy
    have hyS : y ∈ S := (Finset.mem_powersetCard.1 hX).1 hy.1
    have hyB : y ∈ B i := by
      rw [← hiU, Finset.mem_union] at hyS
      exact hyS.resolve_left hy.2
    have hAX_ne : (A i \ X).Nonempty := by
      by_contra hAX_empty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hAX_empty
      have hAX_eq : A i = X :=
        Finset.eq_of_subset_of_card_le hAX_empty
          (by rw [hA i, (Finset.mem_powersetCard.1 hX).2])
      exact hy.2 (hAX_eq ▸ hy.1)
    rcases hAX_ne with ⟨x, hx⟩
    rw [Finset.mem_sdiff] at hx
    obtain ⟨j, hjA, hjB⟩ :=
      IsCrossDisjointPairs.exists_insert_sdiff_of_card_eq h hA hB hcard hx.1 hyB
    have hjU : A j ∪ B j = S := by
      rw [← hiU, hjA, hjB]
      exact union_insert_sdiff_eq hx.1 hyB
    have hj_diff : (X \ A j).card = d := by
      rw [hjA, sdiff_insert_sdiff_eq_erase hx.2,
        Finset.card_erase_of_mem (Finset.mem_sdiff.2 hy), hdiff, Nat.succ_sub_one]
    exact ih hX ⟨j, hjU, hj_diff⟩

/-- **Equality Case of Bollobás's Two-Families Theorem (`Fintype` form)**: if `(A, B)` is a
cross-disjoint family of finite subsets of an arbitrary type `α` with `(A i).card = a`,
`(B i).card = b`, and `Fintype.card ι = (a + b).choose a`, then there exists `S : Finset α` of
cardinality `a + b` such that `B i = S \ A i` for every `i : ι` and
`Set.range A = (S.powersetCard a : Set (Finset α))`. -/
theorem exists_powersetCard_eq_of_isCrossDisjointPairs_of_card_eq
    {α ι : Type*} [DecidableEq α] [Fintype ι] {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, (A i).card = a)
    (hB : ∀ i, (B i).card = b) (hcard : Fintype.card ι = (a + b).choose a) :
    ∃ S : Finset α, S.card = a + b ∧ (∀ i, B i = S \ A i) ∧
      Set.range A = (S.powersetCard a : Set (Finset α)) := by
  -- Step 1: Fix an index `i₀` and set `S := A i₀ ∪ B i₀` of cardinality `a + b`.
  have hι_pos : 0 < Fintype.card ι := hcard ▸ Nat.choose_add_pos a b
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hι_pos
  let S : Finset α := A i₀ ∪ B i₀
  have hS_card : S.card = a + b := by
    rw [Finset.card_union_of_disjoint (h.disjoint i₀), hA i₀, hB i₀]
  -- Step 2: Reach every `X ∈ S.powersetCard a` by single-element swaps from `i₀`,
  -- and match cardinalities using injectivity of `A`.
  have hcover : ∀ X ∈ S.powersetCard a, ∃ k : ι, A k = X ∧ B k = S \ X := fun X hX ↦
    exists_eq_of_mem_powersetCard_of_card_sdiff h hA hB hcard (X \ A i₀).card hX ⟨i₀, rfl, rfl⟩
  have hsub : S.powersetCard a ⊆ Finset.univ.image A := by
    intro X hX
    obtain ⟨k, hk, _⟩ := hcover X hX
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩
  have himg_eq : S.powersetCard a = Finset.univ.image A := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ (IsCrossDisjointPairs.inj_left h), Finset.card_univ,
      Finset.card_powersetCard, hS_card, hcard]
  -- Step 3: Deduce `B i = S \ A i` for all `i` and `Set.range A = S.powersetCard a`.
  refine ⟨S, hS_card, fun i ↦ ?_, ?_⟩
  · have hAi_mem : A i ∈ S.powersetCard a := by
      rw [himg_eq]
      exact Finset.mem_image_of_mem A (Finset.mem_univ i)
    obtain ⟨k, hkA, hkB⟩ := hcover (A i) hAi_mem
    have hki : k = i := IsCrossDisjointPairs.inj_left h hkA
    exact hki ▸ hkB
  · ext X
    simp only [Set.mem_range, Finset.mem_coe]
    rw [himg_eq, Finset.mem_image]
    simp

/-- At equality in Bollobás's two-families theorem, the pairwise unions `A i ∪ B i` are constant
across all `i : ι`. -/
theorem union_eq_of_isCrossDisjointPairs_of_card_eq
    {α ι : Type*} [DecidableEq α] [Fintype ι] {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, (A i).card = a)
    (hB : ∀ i, (B i).card = b) (hcard : Fintype.card ι = (a + b).choose a) (i j : ι) :
    A i ∪ B i = A j ∪ B j := by
  obtain ⟨S, _, hBeq, hrange⟩ :=
    exists_powersetCard_eq_of_isCrossDisjointPairs_of_card_eq h hA hB hcard
  have hsub : ∀ k : ι, A k ∪ B k = S := fun k ↦ by
    have hk : A k ∈ S.powersetCard a := by
      rw [← Finset.mem_coe, ← hrange]
      exact Set.mem_range_self k
    rw [hBeq k, Finset.union_sdiff_of_subset (Finset.mem_powersetCard.1 hk).1]
  rw [hsub i, hsub j]

/-- Explicit ground-set presentation of Bollobás's equality theorem: for any chosen index `i₀ : ι`,
`S := A i₀ ∪ B i₀` satisfies `(A i₀ ∪ B i₀).card = a + b`, `B i = (A i₀ ∪ B i₀) \ A i` for all
`i`, and `Set.range A = ((A i₀ ∪ B i₀).powersetCard a : Set (Finset α))`. -/
theorem powersetCard_eq_union_of_isCrossDisjointPairs_of_card_eq
    {α ι : Type*} [DecidableEq α] [Fintype ι] {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, (A i).card = a)
    (hB : ∀ i, (B i).card = b) (hcard : Fintype.card ι = (a + b).choose a) (i₀ : ι) :
    (A i₀ ∪ B i₀).card = a + b ∧ (∀ i, B i = (A i₀ ∪ B i₀) \ A i) ∧
      Set.range A = ((A i₀ ∪ B i₀).powersetCard a : Set (Finset α)) := by
  obtain ⟨S, hScard, hBeq, hrange⟩ :=
    exists_powersetCard_eq_of_isCrossDisjointPairs_of_card_eq h hA hB hcard
  have hi₀_sub : A i₀ ⊆ S := by
    have hi₀ : A i₀ ∈ S.powersetCard a := by
      rw [← Finset.mem_coe, ← hrange]
      exact Set.mem_range_self i₀
    exact (Finset.mem_powersetCard.1 hi₀).1
  have hSeq : A i₀ ∪ B i₀ = S := by
    rw [hBeq i₀, Finset.union_sdiff_of_subset hi₀_sub]
  rw [hSeq]
  exact ⟨hScard, hBeq, hrange⟩

/-- **Equality Case of Bollobás's Two-Families Theorem (`Nat.card` form)**: without assuming
`[Fintype ι]` or `[Finite ι]` in advance, any cross-disjoint family `(A, B)` with `(A i).card = a`,
`(B i).card = b`, and `Nat.card ι = (a + b).choose a` is supported on a single `(a + b)`-element
set `S : Finset α` with `B i = S \ A i` and `Set.range A = (S.powersetCard a : Set (Finset α))`. -/
theorem exists_powersetCard_eq_of_isCrossDisjointPairs_of_natCard_eq
    {α ι : Type*} [DecidableEq α] {A B : ι → Finset α} {a b : ℕ}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, (A i).card = a)
    (hB : ∀ i, (B i).card = b) (hcard : Nat.card ι = (a + b).choose a) :
    ∃ S : Finset α, S.card = a + b ∧ (∀ i, B i = S \ A i) ∧
      Set.range A = (S.powersetCard a : Set (Finset α)) := by
  have : Finite ι :=
    finite_of_isCrossDisjointPairs_of_card_le h (fun i ↦ (hA i).le) (fun i ↦ (hB i).le)
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card] at hcard
  exact exists_powersetCard_eq_of_isCrossDisjointPairs_of_card_eq h hA hB hcard

private lemma choose_add_lt_of_lt_left {x y a b : ℕ} (hb : 1 ≤ b) (hx : x < a) (hy : y ≤ b) :
    (x + y).choose x < (a + b).choose a := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h1 : (x + y).choose x ≤ (x + (b' + 1)).choose (b' + 1) := by
    calc
      (x + y).choose x ≤ (x + (b' + 1)).choose x := Nat.choose_add_mono (le_refl x) hy
      _ = (x + (b' + 1)).choose (b' + 1) := Nat.choose_symm_add
  have h2 : (x + (b' + 1)).choose (b' + 1) < ((x + 1) + (b' + 1)).choose (b' + 1) := by
    have hpos : 0 < (x + (b' + 1)).choose b' := Nat.choose_pos (by omega)
    rw [show (x + 1) + (b' + 1) = (x + (b' + 1)) + 1 by omega,
      Nat.choose_succ_succ, Nat.succ_eq_add_one]
    omega
  have h3 : ((x + 1) + (b' + 1)).choose (b' + 1) ≤ (a + (b' + 1)).choose a := by
    calc
      ((x + 1) + (b' + 1)).choose (b' + 1)
          ≤ (a + (b' + 1)).choose (b' + 1) := Nat.choose_le_choose _ (by omega)
      _ = (a + (b' + 1)).choose a := Nat.choose_symm_add.symm
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

private lemma choose_add_lt_of_lt_right {x y a b : ℕ} (ha : 1 ≤ a) (hx : x ≤ a) (hy : y < b) :
    (x + y).choose x < (a + b).choose a := by
  have hxy : (x + y).choose x = (y + x).choose y := by rw [Nat.choose_symm_add, Nat.add_comm]
  have hab : (a + b).choose a = (b + a).choose b := by rw [Nat.choose_symm_add, Nat.add_comm]
  rw [hxy, hab]
  exact choose_add_lt_of_lt_left ha hy hx

/-- When `1 ≤ a`, `1 ≤ b`, `(A i).card ≤ a`, `(B i).card ≤ b`, and
`Fintype.card ι = (a + b).choose a` for a cross-disjoint family `(A, B)`, every pair `(A i, B i)`
must achieve exact cardinalities `(A i).card = a` and `(B i).card = b`. -/
theorem forall_card_eq_of_isCrossDisjointPairs_of_card_le
    {α ι : Type*} [Fintype ι] {A B : ι → Finset α} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : IsCrossDisjointPairs A B)
    (hA : ∀ i, (A i).card ≤ a) (hB : ∀ i, (B i).card ≤ b)
    (hcard : Fintype.card ι = (a + b).choose a) :
    ∀ i, (A i).card = a ∧ (B i).card = b := by
  -- Step 1: Compare `∑ i, ((a + b).choose a)⁻¹ = 1` against Bollobás's inequality over `ℚ`.
  have hle : ∀ i ∈ (Finset.univ : Finset ι),
      (((a + b).choose a : ℚ)⁻¹) ≤ (((#(A i) + #(B i)).choose #(A i) : ℚ)⁻¹) := by
    intro i _
    have hi_pos : (0 : ℚ) < ((#(A i) + #(B i)).choose #(A i) : ℚ) :=
      Nat.cast_pos.2 (Nat.choose_add_pos #(A i) #(B i))
    have hi_le : ((#(A i) + #(B i)).choose #(A i) : ℚ) ≤ ((a + b).choose a : ℚ) := by
      exact_mod_cast Nat.choose_add_mono (hA i) (hB i)
    exact inv_anti₀ hi_pos hi_le
  have hpos : (((a + b).choose a : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_add_pos a b).ne'
  have hsum_const : ∑ _i : ι, (((a + b).choose a : ℚ)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact mul_inv_cancel₀ hpos
  have hsum_eq :
      ∑ _i : ι, (((a + b).choose a : ℚ)⁻¹) =
        ∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : ℚ)⁻¹) := by
    refine le_antisymm (Finset.sum_le_sum hle) ?_
    rw [hsum_const]
    exact sum_inv_choose_add_le_one_of_isCrossDisjointPairs h
  -- Step 2: Pointwise equality forces `(#(A i) + #(B i)).choose #(A i) = (a + b).choose a`,
  -- which by strict monotonicity forces `#(A i) = a` and `#(B i) = b`.
  have hpoint := (Finset.sum_eq_sum_iff_of_le hle).1 hsum_eq
  intro i
  have hi_inv : (((a + b).choose a : ℚ)⁻¹) = (((#(A i) + #(B i)).choose #(A i) : ℚ)⁻¹) :=
    hpoint i (Finset.mem_univ i)
  have hi_choose : (#(A i) + #(B i)).choose #(A i) = (a + b).choose a := by
    exact_mod_cast (inv_inj.1 hi_inv).symm
  refine ⟨?_, ?_⟩
  · by_contra hne
    have hlt : #(A i) < a := lt_of_le_of_ne (hA i) hne
    exact (choose_add_lt_of_lt_left hb hlt (hB i)).ne hi_choose
  · by_contra hne
    have hlt : #(B i) < b := lt_of_le_of_ne (hB i) hne
    exact (choose_add_lt_of_lt_right ha (hA i) hlt).ne hi_choose

/-- **Strengthened Equality Case of Bollobás's Two-Families Theorem under Upper Size Bounds**: when
`1 ≤ a` and `1 ≤ b`, any cross-disjoint family `(A, B)` with `(A i).card ≤ a`, `(B i).card ≤ b`,
and `Fintype.card ι = (a + b).choose a` satisfies `(A i).card = a` and `(B i).card = b` for all
`i` and therefore has `S : Finset α` with `S.card = a + b`, `B i = S \ A i`, and
`Set.range A = (S.powersetCard a : Set (Finset α))`. -/
theorem exists_powersetCard_eq_of_isCrossDisjointPairs_of_card_le
    {α ι : Type*} [DecidableEq α] [Fintype ι] {A B : ι → Finset α} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : IsCrossDisjointPairs A B)
    (hA : ∀ i, (A i).card ≤ a) (hB : ∀ i, (B i).card ≤ b)
    (hcard : Fintype.card ι = (a + b).choose a) :
    ∃ S : Finset α, S.card = a + b ∧ (∀ i, B i = S \ A i) ∧
      Set.range A = (S.powersetCard a : Set (Finset α)) := by
  have heq := forall_card_eq_of_isCrossDisjointPairs_of_card_le ha hb h hA hB hcard
  exact exists_powersetCard_eq_of_isCrossDisjointPairs_of_card_eq
    h (fun i ↦ (heq i).1) (fun i ↦ (heq i).2) hcard

end EqualityTheorem

section Witnesses

/-- Concrete equality realization of Bollobás's two-families theorem on `ℤ` with `a = 2`, `b = 1`,
and ground set `S = {0, 1, 2}`. -/
theorem exists_bollobasEquality_realization_int :
    Nontrivial ℤ ∧
      ∃ A B : Fin 3 → Finset ℤ,
        IsCrossDisjointPairs A B ∧ (∀ i, (A i).card = 2) ∧ (∀ i, (B i).card = 1) ∧
          Fintype.card (Fin 3) = (2 + 1).choose 2 ∧
          ({0, 1, 2} : Finset ℤ).card = 2 + 1 ∧
          (∀ i, B i = {0, 1, 2} \ A i) ∧
          Set.range A = (({0, 1, 2} : Finset ℤ).powersetCard 2 : Set (Finset ℤ)) := by
  let A : Fin 3 → Finset ℤ := fun i ↦ if i = 0 then {0, 1} else if i = 1 then {0, 2} else {1, 2}
  let B : Fin 3 → Finset ℤ := fun i ↦ if i = 0 then {2} else if i = 1 then {1} else {0}
  have hcross : IsCrossDisjointPairs A B := by
    refine ⟨by decide, ?_⟩
    intro i j hij
    revert i j hij
    decide
  have hA : ∀ i, (A i).card = 2 := by decide
  have hB : ∀ i, (B i).card = 1 := by decide
  have hBeq : ∀ i, B i = {0, 1, 2} \ A i := by decide
  have hpow : ({0, 1, 2} : Finset ℤ).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have hrange : Set.range A = (({0, 1, 2} : Finset ℤ).powersetCard 2 : Set (Finset ℤ)) := by
    ext X
    rw [Finset.mem_coe, hpow]
    simp only [Set.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      revert i
      decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  exact ⟨inferInstance, A, B, hcross, hA, hB, by decide, by decide, hBeq, hrange⟩

/-- Strict-inequality failure witness on `ℤ`: when `a = 2`, `b = 1`, and `Fintype.card (Fin 2) = 2 <
(2 + 1).choose 2`, a cross-disjoint `(2, 1)`-sized family need not have constant union `A i ∪ B i`
nor cover `S.powersetCard 2` for any `3`-element set `S`. -/
theorem exists_bollobasEquality_strict_lt_counterexample_int :
    Nontrivial ℤ ∧
      ∃ A B : Fin 2 → Finset ℤ,
        IsCrossDisjointPairs A B ∧ (∀ i, (A i).card = 2) ∧ (∀ i, (B i).card = 1) ∧
          Fintype.card (Fin 2) < (2 + 1).choose 2 ∧
          A 0 ∪ B 0 ≠ A 1 ∪ B 1 ∧
          ¬ ∃ S : Finset ℤ, S.card = 2 + 1 ∧ (∀ i, B i = S \ A i) ∧
            Set.range A = (S.powersetCard 2 : Set (Finset ℤ)) := by
  let A : Fin 2 → Finset ℤ := fun i ↦ if i = 0 then {0, 1} else {2, 3}
  let B : Fin 2 → Finset ℤ := fun i ↦ if i = 0 then {2} else {0}
  have hcross : IsCrossDisjointPairs A B := by
    refine ⟨by decide, ?_⟩
    intro i j hij
    revert i j hij
    decide
  have hA : ∀ i, (A i).card = 2 := by decide
  have hB : ∀ i, (B i).card = 1 := by decide
  refine ⟨inferInstance, A, B, hcross, hA, hB, by decide, by decide, ?_⟩
  rintro ⟨S, hScard, _, hrange⟩
  have hcard1 : (Finset.univ.image A).card ≤ 2 :=
    (Finset.card_image_le).trans (by simp)
  have hsub : S.powersetCard 2 ⊆ Finset.univ.image A := by
    intro X hX
    have hmem : X ∈ Set.range A := hrange.symm ▸ (Finset.mem_coe.2 hX)
    rcases hmem with ⟨i, rfl⟩
    exact Finset.mem_image_of_mem A (Finset.mem_univ i)
  have hcard2 := Finset.card_le_card hsub
  have hchoose : (2 + 1).choose 2 = 3 := by decide
  rw [Finset.card_powersetCard, hScard, hchoose] at hcard2
  omega

/-- Sharpness counterexample on `ℤ` showing that the lower bound `1 ≤ a` is essential in
`PaperLib.Finset.exists_powersetCard_eq_of_isCrossDisjointPairs_of_card_le`: for `a = 0` and
`b = 1`, the single pair `(∅, ∅)` satisfies `(A 0).card ≤ 0`, `(B 0).card ≤ 1`, and
`Fintype.card (Fin 1) = (0 + 1).choose 0`, yet `(B 0).card ≠ 1` and no `1`-element set `S`
represents `B 0 = S \ A 0`. -/
theorem exists_bollobasEquality_zero_left_counterexample_int :
    Nontrivial ℤ ∧
      ∃ A B : Fin 1 → Finset ℤ,
        IsCrossDisjointPairs A B ∧ (∀ i, (A i).card ≤ 0) ∧ (∀ i, (B i).card ≤ 1) ∧
          Fintype.card (Fin 1) = (0 + 1).choose 0 ∧
          (B 0).card ≠ 1 ∧
          ¬ ∃ S : Finset ℤ, S.card = 0 + 1 ∧ (∀ i, B i = S \ A i) ∧
            Set.range A = (S.powersetCard 0 : Set (Finset ℤ)) := by
  let A : Fin 1 → Finset ℤ := fun _ ↦ ∅
  let B : Fin 1 → Finset ℤ := fun _ ↦ ∅
  have hcross : IsCrossDisjointPairs A B :=
    ⟨fun _ ↦ Finset.disjoint_empty_left _, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  refine ⟨inferInstance, A, B, hcross, fun _ ↦ by simp [A], fun _ ↦ by simp [B],
    by decide, by simp [B], ?_⟩
  rintro ⟨S, hScard, hBeq, _⟩
  have hS : B 0 = S := by simpa [A] using hBeq 0
  have h0 : (B 0).card = 0 := by simp [B]
  rw [hS, hScard] at h0
  omega

end Witnesses

end PaperLib.Finset
