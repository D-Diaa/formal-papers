module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Slice Rank of Higher-Order Tensors and Tao's Diagonal Lemma

This module develops the general theory of slice rank for heterogeneous order-`d` tensors
`T : (∀ j : Fin d, A j) → R` over commutative semirings, rings, and fields, together with Tao's
diagonal tensor slice-rank lower bound for all orders `2 ≤ d` and the exact slice rank of the
co-diagonal binary tensor on `Fin d → Fin 2`.

1. **Mode Slices, Slices, and Slice Rank (`PaperLib.PiTensor.IsModeSlice`,
   `PaperLib.PiTensor.IsSlice`, `PaperLib.PiTensor.HasSliceRankLe`,
   `PaperLib.PiTensor.sliceRank`)**: Over any commutative semiring `R`, a tensor `S` is a mode-`i`
   slice if `S u = f (u i) * g (fun j ↦ u j.1)`, has slice rank at most `r` if it sums `m ≤ r`
   slices, and has `ℕ`-valued slice rank `sInf {r | HasSliceRankLe T r}`. Includes mode-grouped
   decompositions, subadditivity under binary and finite sums, scalar/ring invariance, monotonicity
   under arbitrary coordinate pullbacks `φ : ∀ j, B j → A j` (without injectivity), invariance under
   coordinate bijections and mode equivalences, and finite-domain slice bounds
   `hasSliceRankLe_card` guarding the conditional infimum on `ℕ`.
2. **Tao's Diagonal Tensor Slice Rank Theorem
   (`PaperLib.PiTensor.exists_mem_ncard_support_ge_finrank`,
   `PaperLib.PiTensor.HasSliceRankLe.card_le_of_isDiagonal`,
   `PaperLib.PiTensor.sliceRank_eq_card_of_isDiagonal`)**: Over any field `K` and finite index type
   `I`, every linear subspace `V ≤ (I → K)` contains a vector of support cardinality at least
   `finrank K V`, and every order-`d` tensor (`2 ≤ d`) on `Fin d → I` with nonzero diagonal entries
   and vanishing off-diagonal entries satisfies `Fintype.card I ≤ r` for any slice-rank upper bound
   `r` and hence `sliceRank T = Fintype.card I`, with subtensor consequence
   `finset_card_le_sliceRank_of_isDiagonalOn`.
3. **Co-Diagonal Binary Tensor and Sharpness (`PaperLib.PiTensor.coDiagonalTensor`,
   `PaperLib.PiTensor.not_isSlice_coDiagonalTensor`,
   `PaperLib.PiTensor.sliceRank_coDiagonalTensor`)**: For `2 ≤ d` and any nontrivial commutative
   semiring `R`, the `(0, 1)`-valued co-diagonal tensor on `Fin d → Fin 2` is not a slice and has
   slice rank `2`. Explicit witnesses at `d = 1` and `d = 0` over `ℚ` show sharpness of `2 ≤ d` in
   Tao's diagonal lemma and `1 ≤ d` for finite slice-rank admissibility.

## Main declarations

* `PaperLib.PiTensor.IsModeSlice`, `PaperLib.PiTensor.isModeSlice_def`,
  `PaperLib.PiTensor.isModeSlice_iff`, `PaperLib.PiTensor.IsSlice`,
  `PaperLib.PiTensor.isSlice_def`, `PaperLib.PiTensor.isSlice_iff`,
  `PaperLib.PiTensor.HasSliceRankLe`, `PaperLib.PiTensor.hasSliceRankLe_def`,
  `PaperLib.PiTensor.hasSliceRankLe_iff`, `PaperLib.PiTensor.sliceRank`,
  `PaperLib.PiTensor.sliceRank_def`: mode slices, slices, slice-rank bounds, and slice rank.
* `PaperLib.PiTensor.HasSliceRankLe.zero`, `PaperLib.PiTensor.hasSliceRankLe_zero_iff`,
  `PaperLib.PiTensor.HasSliceRankLe.mono`, `PaperLib.PiTensor.HasSliceRankLe.add`,
  `PaperLib.PiTensor.HasSliceRankLe.sum`, `PaperLib.PiTensor.HasSliceRankLe.smul`,
  `PaperLib.PiTensor.IsSlice.hasSliceRankLe_one`, `PaperLib.PiTensor.hasSliceRankLe_one_iff`,
  `PaperLib.PiTensor.hasSliceRankLe_iff_exists_mode_sum`: algebraic laws and mode-grouped slice
  decompositions.
* `PaperLib.PiTensor.IsModeSlice.comp`, `PaperLib.PiTensor.IsSlice.comp`,
  `PaperLib.PiTensor.HasSliceRankLe.comp`, `PaperLib.PiTensor.hasSliceRankLe_comp_equiv_iff`,
  `PaperLib.PiTensor.sliceRank_comp_equiv`, `PaperLib.PiTensor.HasSliceRankLe.reindex`,
  `PaperLib.PiTensor.sliceRank_reindex`: coordinate pullbacks, bijections, and mode permutations.
* `PaperLib.PiTensor.hasSliceRankLe_card`, `PaperLib.PiTensor.exists_hasSliceRankLe_of_pos`,
  `PaperLib.PiTensor.hasSliceRankLe_sliceRank`,
  `PaperLib.PiTensor.hasSliceRankLe_sliceRank_of_pos`, `PaperLib.PiTensor.sliceRank_le_iff`,
  `PaperLib.PiTensor.sliceRank_le_iff_of_pos`, `PaperLib.PiTensor.sliceRank_zero`,
  `PaperLib.PiTensor.sliceRank_eq_zero_iff`, `PaperLib.PiTensor.sliceRank_eq_one_iff`,
  `PaperLib.PiTensor.sliceRank_eq_one_iff_of_pos`, `PaperLib.PiTensor.sliceRank_le_card`,
  `PaperLib.PiTensor.sliceRank_add_le`, `PaperLib.PiTensor.sliceRank_comp_le`,
  `PaperLib.PiTensor.sliceRank_comp_le_of_pos`: finite-domain slice bounds and `sliceRank` API.
* `PaperLib.PiTensor.exists_mem_ncard_support_ge_finrank`,
  `PaperLib.PiTensor.HasSliceRankLe.card_le_of_isDiagonal`,
  `PaperLib.PiTensor.sliceRank_eq_card_of_isDiagonal`,
  `PaperLib.PiTensor.HasSliceRankLe.finset_card_le_of_isDiagonalOn`,
  `PaperLib.PiTensor.finset_card_le_sliceRank_of_isDiagonalOn`: maximum-support subspace vector,
  Tao's diagonal tensor slice-rank theorem, and subtensor lower bound.
* `PaperLib.PiTensor.coDiagonalTensor`, `PaperLib.PiTensor.not_isSlice_coDiagonalTensor`,
  `PaperLib.PiTensor.sliceRank_coDiagonalTensor`,
  `PaperLib.PiTensor.sliceRank_const_one_finOne_finTwo_rat`,
  `PaperLib.PiTensor.exists_finOne_isDiagonal_sliceRank_lt_card`,
  `PaperLib.PiTensor.not_exists_hasSliceRankLe_const_one_finZero_rat`: co-diagonal binary tensor
  and order-threshold sharpness witnesses.
-/

public section

namespace PaperLib.PiTensor

/-! ### 1. Mode Slices, Slices, and Slice Rank -/

section Semiring

variable {d : ℕ} {A B : Fin d → Type*} {R : Type*} [CommSemiring R]

/-- An order-`d` tensor `S : (∀ j : Fin d, A j) → R` over a commutative semiring `R` is a
*mode-`i` slice* if it factors as `S u = f (u i) * g (fun j ↦ u j.1)` for a univariate function
`f` on mode `i` and a `(d - 1)`-tensor `g` on the remaining modes `{j : Fin d // j ≠ i}`. -/
def IsModeSlice (i : Fin d) (S : (∀ j : Fin d, A j) → R) : Prop :=
  ∃ (f : A i → R) (g : (∀ j : {j : Fin d // j ≠ i}, A j.1) → R),
    ∀ u : ∀ j : Fin d, A j, S u = f (u i) * g (fun j ↦ u j.1)

theorem isModeSlice_def (i : Fin d) (S : (∀ j : Fin d, A j) → R) :
    IsModeSlice i S =
      ∃ (f : A i → R) (g : (∀ j : {j : Fin d // j ≠ i}, A j.1) → R),
        ∀ u : ∀ j : Fin d, A j, S u = f (u i) * g (fun j ↦ u j.1) := by
  rfl

@[grind =]
theorem isModeSlice_iff {i : Fin d} {S : (∀ j : Fin d, A j) → R} :
    IsModeSlice i S ↔
      ∃ (f : A i → R) (g : (∀ j : {j : Fin d // j ≠ i}, A j.1) → R),
        ∀ u : ∀ j : Fin d, A j, S u = f (u i) * g (fun j ↦ u j.1) :=
  Iff.rfl

/-- An order-`d` tensor `S : (∀ j : Fin d, A j) → R` is a *slice* if it is a mode-`i` slice for
some coordinate mode `i : Fin d`. -/
def IsSlice (S : (∀ j : Fin d, A j) → R) : Prop :=
  ∃ i : Fin d, IsModeSlice i S

theorem isSlice_def (S : (∀ j : Fin d, A j) → R) :
    IsSlice S = ∃ i : Fin d, IsModeSlice i S := by
  rfl

@[grind =]
theorem isSlice_iff {S : (∀ j : Fin d, A j) → R} :
    IsSlice S ↔ ∃ i : Fin d, IsModeSlice i S :=
  Iff.rfl

/-- An order-`d` tensor `T : (∀ j : Fin d, A j) → R` has *slice rank at most `r`* if it can be
written as a sum of `m ≤ r` slices. -/
def HasSliceRankLe (T : (∀ j : Fin d, A j) → R) (r : ℕ) : Prop :=
  ∃ m ≤ r, ∃ S : Fin m → (∀ j : Fin d, A j) → R,
    (∀ a : Fin m, IsSlice (S a)) ∧ T = ∑ a : Fin m, S a

theorem hasSliceRankLe_def (T : (∀ j : Fin d, A j) → R) (r : ℕ) :
    HasSliceRankLe T r =
      (∃ m ≤ r, ∃ S : Fin m → (∀ j : Fin d, A j) → R,
        (∀ a : Fin m, IsSlice (S a)) ∧ T = ∑ a : Fin m, S a) := by
  rfl

@[grind =]
theorem hasSliceRankLe_iff {T : (∀ j : Fin d, A j) → R} {r : ℕ} :
    HasSliceRankLe T r ↔
      ∃ m ≤ r, ∃ S : Fin m → (∀ j : Fin d, A j) → R,
        (∀ a : Fin m, IsSlice (S a)) ∧ T = ∑ a : Fin m, S a :=
  Iff.rfl

/-- The *slice rank* of an order-`d` tensor `T : (∀ j : Fin d, A j) → R`, defined as the least
`r : ℕ` such that `HasSliceRankLe T r` holds (taking `0` if no finite slice decomposition exists;
see `hasSliceRankLe_card` and `sliceRank_le_iff` for finite-domain admissibility). -/
noncomputable def sliceRank (T : (∀ j : Fin d, A j) → R) : ℕ :=
  sInf {r : ℕ | HasSliceRankLe T r}

theorem sliceRank_def (T : (∀ j : Fin d, A j) → R) :
    sliceRank T = sInf {r : ℕ | HasSliceRankLe T r} := by
  rfl

/-! ### 2. Basic Algebraic Properties, Pullbacks, and Finite-Domain Slice Bounds -/

/-- Every mode-`i` slice is a slice. -/
theorem IsModeSlice.isSlice {i : Fin d} {S : (∀ j : Fin d, A j) → R} (h : IsModeSlice i S) :
    IsSlice S :=
  ⟨i, h⟩

/-- Explicit product constructor for a mode-`i` slice. -/
theorem isModeSlice_mul (i : Fin d) (f : A i → R)
    (g : (∀ j : {j : Fin d // j ≠ i}, A j.1) → R) :
    IsModeSlice i (fun u : ∀ j : Fin d, A j ↦ f (u i) * g (fun j ↦ u j.1)) :=
  ⟨f, g, fun _ ↦ rfl⟩

/-- Explicit product constructor for a mode-`i` slice with factors in reverse order. -/
theorem isModeSlice_mul_comm (i : Fin d) (g : (∀ j : {j : Fin d // j ≠ i}, A j.1) → R)
    (f : A i → R) :
    IsModeSlice i (fun u : ∀ j : Fin d, A j ↦ g (fun j ↦ u j.1) * f (u i)) :=
  ⟨f, g, fun _ ↦ mul_comm _ _⟩

/-- Explicit product constructor for a slice in mode `i`. -/
theorem isSlice_mul (i : Fin d) (f : A i → R)
    (g : (∀ j : {j : Fin d // j ≠ i}, A j.1) → R) :
    IsSlice (fun u : ∀ j : Fin d, A j ↦ f (u i) * g (fun j ↦ u j.1)) :=
  ⟨i, isModeSlice_mul i f g⟩

/-- For every mode `i : Fin d`, the zero tensor is a mode-`i` slice. -/
theorem isModeSlice_zero (i : Fin d) : IsModeSlice i (0 : (∀ j : Fin d, A j) → R) :=
  ⟨0, 0, fun _ ↦ (zero_mul 0).symm⟩

/-- For `1 ≤ d`, the zero tensor is a slice. -/
theorem isSlice_zero (hd : 1 ≤ d) : IsSlice (0 : (∀ j : Fin d, A j) → R) :=
  ⟨⟨0, by omega⟩, isModeSlice_zero _⟩

/-- The zero tensor has slice rank at most `0`. -/
theorem HasSliceRankLe.zero : HasSliceRankLe (0 : (∀ j : Fin d, A j) → R) 0 :=
  ⟨0, le_rfl, Fin.elim0, fun a ↦ a.elim0, by simp⟩

/-- A tensor has slice rank at most `0` if and only if it is the zero tensor. -/
theorem hasSliceRankLe_zero_iff {T : (∀ j : Fin d, A j) → R} :
    HasSliceRankLe T 0 ↔ T = 0 := by
  constructor
  · rintro ⟨m, hm, S, -, rfl⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  · rintro rfl
    exact HasSliceRankLe.zero

/-- Slice-rank upper bounds are monotone in the bound `r`. -/
theorem HasSliceRankLe.mono {T : (∀ j : Fin d, A j) → R} {r s : ℕ}
    (h : HasSliceRankLe T r) (hrs : r ≤ s) : HasSliceRankLe T s := by
  rcases h with ⟨m, hm, S, hS, hT⟩
  exact ⟨m, hm.trans hrs, S, hS, hT⟩

/-- Every slice has slice rank at most `1`. -/
theorem IsSlice.hasSliceRankLe_one {T : (∀ j : Fin d, A j) → R} (h : IsSlice T) :
    HasSliceRankLe T 1 :=
  ⟨1, le_rfl, fun _ ↦ T, fun _ ↦ h, by simp⟩

/-- A tensor has slice rank at most `1` if and only if it is zero or is a slice. -/
theorem hasSliceRankLe_one_iff {T : (∀ j : Fin d, A j) → R} :
    HasSliceRankLe T 1 ↔ T = 0 ∨ IsSlice T := by
  constructor
  · rintro ⟨m, hm, S, hS, rfl⟩
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · exact Or.inl (by simp)
    · exact Or.inr (by simpa using hS 0)
  · rintro (rfl | hT)
    · exact HasSliceRankLe.zero.mono (Nat.zero_le 1)
    · exact hT.hasSliceRankLe_one

/-- Subadditivity of slice-rank upper bounds under tensor addition. -/
theorem HasSliceRankLe.add {T₁ T₂ : (∀ j : Fin d, A j) → R} {r₁ r₂ : ℕ}
    (h₁ : HasSliceRankLe T₁ r₁) (h₂ : HasSliceRankLe T₂ r₂) :
    HasSliceRankLe (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨m₁, hm₁, S₁, hS₁, rfl⟩
  rcases h₂ with ⟨m₂, hm₂, S₂, hS₂, rfl⟩
  refine ⟨m₁ + m₂, Nat.add_le_add hm₁ hm₂, Fin.addCases S₁ S₂, ?_, ?_⟩
  · intro a
    exact Fin.addCases (motive := fun x ↦ IsSlice (Fin.addCases S₁ S₂ x))
      (fun i ↦ by simpa using hS₁ i) (fun j ↦ by simpa using hS₂ j) a
  · rw [Fin.sum_univ_add]
    simp

/-- Subadditivity of slice-rank upper bounds over arbitrary finite sums. -/
theorem HasSliceRankLe.sum {ι : Type*} (s : Finset ι) {F : ι → (∀ j : Fin d, A j) → R}
    {r : ι → ℕ} (h : ∀ b ∈ s, HasSliceRankLe (F b) (r b)) :
    HasSliceRankLe (∑ b ∈ s, F b) (∑ b ∈ s, r b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact HasSliceRankLe.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- A finite sum of slices indexed by `s : Finset ι` has slice rank at most `s.card`. -/
theorem hasSliceRankLe_sum_of_isSlice {ι : Type*} (s : Finset ι)
    {F : ι → (∀ j : Fin d, A j) → R} (h : ∀ b ∈ s, IsSlice (F b)) :
    HasSliceRankLe (∑ b ∈ s, F b) s.card := by
  simpa using HasSliceRankLe.sum s (r := fun _ ↦ 1) fun b hb ↦ (h b hb).hasSliceRankLe_one

/-- Scalar multiplication preserves mode-`i` slices. -/
theorem IsModeSlice.smul {i : Fin d} {S : (∀ j : Fin d, A j) → R} (h : IsModeSlice i S)
    (c : R) : IsModeSlice i (c • S) := by
  rcases h with ⟨f, g, hfg⟩
  exact ⟨fun x ↦ c * f x, g, fun u ↦ by simp [Pi.smul_apply, hfg u, mul_assoc]⟩

/-- Scalar multiplication preserves slices. -/
theorem IsSlice.smul {S : (∀ j : Fin d, A j) → R} (h : IsSlice S) (c : R) :
    IsSlice (c • S) := by
  rcases h with ⟨i, hi⟩
  exact ⟨i, hi.smul c⟩

/-- Scalar multiplication preserves slice-rank upper bounds. -/
theorem HasSliceRankLe.smul {T : (∀ j : Fin d, A j) → R} {r : ℕ}
    (h : HasSliceRankLe T r) (c : R) : HasSliceRankLe (c • T) r := by
  rcases h with ⟨m, hm, S, hS, rfl⟩
  exact ⟨m, hm, fun a ↦ c • S a, fun a ↦ (hS a).smul c, by rw [Finset.smul_sum]⟩

/-- Mode-grouped characterization of `HasSliceRankLe`: a tensor has slice rank at most `r` if and
only if it decomposes into mode-`i` slices with per-mode counts `c : Fin d → ℕ` summing to at
most `r`. -/
theorem hasSliceRankLe_iff_exists_mode_sum {T : (∀ j : Fin d, A j) → R} {r : ℕ} :
    HasSliceRankLe T r ↔
      ∃ c : Fin d → ℕ, (∑ i : Fin d, c i) ≤ r ∧
        ∃ S : ∀ i : Fin d, Fin (c i) → (∀ j : Fin d, A j) → R,
          (∀ (i : Fin d) (a : Fin (c i)), IsModeSlice i (S i a)) ∧
          T = ∑ i : Fin d, ∑ a : Fin (c i), S i a := by
  classical
  constructor
  · rintro ⟨m, hm, S, hS, rfl⟩
    let μ : Fin m → Fin d := fun a ↦ (hS a).choose
    have hμ : ∀ a : Fin m, IsModeSlice (μ a) (S a) := fun a ↦ (hS a).choose_spec
    let fiber : Fin d → Finset (Fin m) := fun i ↦ Finset.univ.filter fun a ↦ μ a = i
    let e : ∀ i : Fin d, Fin (fiber i).card ≃ {a : Fin m // a ∈ fiber i} :=
      fun i ↦ (Fintype.equivFinOfCardEq (Fintype.card_coe (fiber i))).symm
    refine ⟨fun i ↦ (fiber i).card, ?_, fun i b ↦ S ((e i b).1), ?_, ?_⟩
    · have hcard : ∑ i : Fin d, (fiber i).card = m := by
        simpa [fiber, Fintype.card_fin] using
          (Finset.card_eq_sum_card_fiberwise
            (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin d)))
            (f := μ) fun a _ ↦ Finset.mem_univ (μ a)).symm
      dsimp only
      omega
    · intro i b
      dsimp only
      have hb : μ (e i b).1 = i := (Finset.mem_filter.mp (e i b).2).2
      exact hb.rec (motive := fun k _ ↦ IsModeSlice k (S (e i b).1)) (hμ (e i b).1)
    · rw [← Finset.sum_fiberwise_of_maps_to (g := μ) (fun a _ ↦ Finset.mem_univ (μ a))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort (fiber i)]
      exact (Equiv.sum_comp (e i) fun x ↦ S x.1).symm
  · rintro ⟨c, hc, S, hS, rfl⟩
    have hsum : HasSliceRankLe (∑ i : Fin d, ∑ a : Fin (c i), S i a) (∑ i : Fin d, c i) := by
      refine HasSliceRankLe.sum Finset.univ fun i _ ↦ ?_
      simpa using hasSliceRankLe_sum_of_isSlice Finset.univ fun a _ ↦ (hS i a).isSlice
    exact hsum.mono hc

/-- Coordinate pullback preserves mode-`i` slices for arbitrary maps `φ : ∀ j, B j → A j`
(without requiring injectivity). -/
theorem IsModeSlice.comp {i : Fin d} {S : (∀ j : Fin d, A j) → R} (h : IsModeSlice i S)
    (φ : ∀ j : Fin d, B j → A j) :
    IsModeSlice i (fun v : ∀ j : Fin d, B j ↦ S (fun j ↦ φ j (v j))) := by
  rcases h with ⟨f, g, hfg⟩
  exact ⟨fun y ↦ f (φ i y), fun w ↦ g (fun j ↦ φ j.1 (w j)), fun v ↦ hfg (fun j ↦ φ j (v j))⟩

/-- Coordinate pullback preserves slices for arbitrary maps `φ : ∀ j, B j → A j`. -/
theorem IsSlice.comp {S : (∀ j : Fin d, A j) → R} (h : IsSlice S)
    (φ : ∀ j : Fin d, B j → A j) :
    IsSlice (fun v : ∀ j : Fin d, B j ↦ S (fun j ↦ φ j (v j))) := by
  rcases h with ⟨i, hi⟩
  exact ⟨i, hi.comp φ⟩

/-- Coordinate pullback preserves slice-rank upper bounds for arbitrary maps
`φ : ∀ j, B j → A j`. -/
theorem HasSliceRankLe.comp {T : (∀ j : Fin d, A j) → R} {r : ℕ} (h : HasSliceRankLe T r)
    (φ : ∀ j : Fin d, B j → A j) :
    HasSliceRankLe (fun v : ∀ j : Fin d, B j ↦ T (fun j ↦ φ j (v j))) r := by
  rcases h with ⟨m, hm, S, hS, rfl⟩
  refine ⟨m, hm, fun a v ↦ S a (fun j ↦ φ j (v j)), fun a ↦ (hS a).comp φ, ?_⟩
  ext v
  simp

/-- Pulling back coordinates along modewise equivalences preserves `HasSliceRankLe`
equivalently. -/
theorem hasSliceRankLe_comp_equiv_iff (e : ∀ j : Fin d, B j ≃ A j)
    {T : (∀ j : Fin d, A j) → R} {r : ℕ} :
    HasSliceRankLe (fun v : ∀ j : Fin d, B j ↦ T (fun j ↦ e j (v j))) r ↔
      HasSliceRankLe T r := by
  constructor
  · intro h
    simpa using h.comp fun j ↦ (e j).symm
  · intro h
    exact h.comp fun j ↦ e j

/-- Pulling back coordinates along modewise equivalences preserves `sliceRank`. -/
theorem sliceRank_comp_equiv (e : ∀ j : Fin d, B j ≃ A j)
    (T : (∀ j : Fin d, A j) → R) :
    sliceRank (fun v : ∀ j : Fin d, B j ↦ T (fun j ↦ e j (v j))) = sliceRank T := by
  simp only [sliceRank_def, hasSliceRankLe_comp_equiv_iff e]

/-- Reindexing coordinate modes of a homogeneous tensor along `σ : Fin d' ≃ Fin d` sends a
mode-`i` slice to a mode-`(σ.symm i)` slice. -/
theorem IsModeSlice.reindex {d' : ℕ} {I : Type*} {i : Fin d} {S : (Fin d → I) → R}
    (h : IsModeSlice i S) (σ : Fin d' ≃ Fin d) :
    IsModeSlice (σ.symm i) (fun w : Fin d' → I ↦ S (fun j ↦ w (σ.symm j))) := by
  rcases h with ⟨f, g, hfg⟩
  refine ⟨f,
    fun v ↦ g (fun j ↦ v ⟨σ.symm j.1, fun hk ↦ j.2 (by simpa using congrArg σ hk)⟩),
    fun w ↦ hfg (fun j ↦ w (σ.symm j))⟩

/-- Reindexing coordinate modes of a homogeneous tensor along `σ : Fin d' ≃ Fin d` preserves
slices. -/
theorem IsSlice.reindex {d' : ℕ} {I : Type*} {S : (Fin d → I) → R} (h : IsSlice S)
    (σ : Fin d' ≃ Fin d) :
    IsSlice (fun w : Fin d' → I ↦ S (fun j ↦ w (σ.symm j))) := by
  rcases h with ⟨i, hi⟩
  exact ⟨σ.symm i, hi.reindex σ⟩

/-- Reindexing coordinate modes of a homogeneous tensor along `σ : Fin d' ≃ Fin d` preserves
`HasSliceRankLe`. -/
theorem HasSliceRankLe.reindex {d' : ℕ} {I : Type*} {T : (Fin d → I) → R} {r : ℕ}
    (h : HasSliceRankLe T r) (σ : Fin d' ≃ Fin d) :
    HasSliceRankLe (fun w : Fin d' → I ↦ T (fun j ↦ w (σ.symm j))) r := by
  rcases h with ⟨m, hm, S, hS, rfl⟩
  refine ⟨m, hm, fun a w ↦ S a (fun j ↦ w (σ.symm j)), fun a ↦ (hS a).reindex σ, ?_⟩
  ext w
  simp

/-- Reindexing coordinate modes of a homogeneous tensor along `σ : Fin d' ≃ Fin d` preserves
`HasSliceRankLe` equivalently. -/
theorem hasSliceRankLe_reindex_iff {d' : ℕ} {I : Type*} (σ : Fin d' ≃ Fin d)
    {T : (Fin d → I) → R} {r : ℕ} :
    HasSliceRankLe (fun w : Fin d' → I ↦ T (fun j ↦ w (σ.symm j))) r ↔
      HasSliceRankLe T r := by
  constructor
  · intro h
    simpa using h.reindex σ.symm
  · exact fun h ↦ h.reindex σ

/-- Reindexing coordinate modes of a homogeneous tensor along `σ : Fin d' ≃ Fin d` preserves
`sliceRank`. -/
theorem sliceRank_reindex {d' : ℕ} {I : Type*} (σ : Fin d' ≃ Fin d) (T : (Fin d → I) → R) :
    sliceRank (fun w : Fin d' → I ↦ T (fun j ↦ w (σ.symm j))) = sliceRank T := by
  simp only [sliceRank_def, hasSliceRankLe_reindex_iff σ]

/-- Kronecker-delta coordinate expansion along any finite mode `i : Fin d` yields a slice
decomposition of length `Fintype.card (A i)`. -/
theorem hasSliceRankLe_card (i : Fin d) [Fintype (A i)] (T : (∀ j : Fin d, A j) → R) :
    HasSliceRankLe T (Fintype.card (A i)) := by
  classical
  let e : Fin (Fintype.card (A i)) ≃ A i := (Fintype.equivFin (A i)).symm
  let f : Fin (Fintype.card (A i)) → A i → R := fun a y ↦ if y = e a then 1 else 0
  let g : Fin (Fintype.card (A i)) → (∀ j : {j : Fin d // j ≠ i}, A j.1) → R :=
    fun a w ↦ T (fun j ↦ if h : j = i then h ▸ e a else w ⟨j, h⟩)
  refine ⟨Fintype.card (A i), le_rfl,
    fun a u ↦ f a (u i) * g a (fun j ↦ u j.1),
    fun a ↦ isSlice_mul i (f a) (g a), ?_⟩
  ext u
  rw [Finset.sum_apply, Finset.sum_eq_single (e.symm (u i))]
  · simp only [f, Equiv.apply_symm_apply, ↓reduceIte, one_mul, g]
    congr 1
    ext j
    split_ifs with h
    · subst h; rfl
    · rfl
  · intro a _ ha
    have hne : u i ≠ e a := fun heq ↦ ha (by simpa using congrArg e.symm heq.symm)
    simp [f, hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- When `1 ≤ d` and every coordinate mode `A j` is finite, every tensor `T` admits a finite slice
decomposition. -/
theorem exists_hasSliceRankLe_of_pos (hd : 1 ≤ d) [∀ j, Finite (A j)]
    (T : (∀ j : Fin d, A j) → R) : ∃ s, HasSliceRankLe T s := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let _ := Fintype.ofFinite (A i₀)
  exact ⟨Fintype.card (A i₀), hasSliceRankLe_card i₀ T⟩

/-- Every slice-rank upper bound `r` of `T` bounds `sliceRank T` above. -/
theorem sliceRank_le {T : (∀ j : Fin d, A j) → R} {r : ℕ} (hr : HasSliceRankLe T r) :
    sliceRank T ≤ r :=
  Nat.sInf_le hr

/-- Whenever `T` admits a finite slice decomposition, `T` has slice rank at most `sliceRank T`. -/
theorem hasSliceRankLe_sliceRank {T : (∀ j : Fin d, A j) → R} (h : ∃ r, HasSliceRankLe T r) :
    HasSliceRankLe T (sliceRank T) := by
  rcases h with ⟨r, hr⟩
  exact Nat.sInf_mem (s := {s | HasSliceRankLe T s}) ⟨r, hr⟩

/-- When `1 ≤ d` and every mode `A j` is finite, `T` has slice rank at most `sliceRank T`. -/
theorem hasSliceRankLe_sliceRank_of_pos (hd : 1 ≤ d) [∀ j, Finite (A j)]
    (T : (∀ j : Fin d, A j) → R) : HasSliceRankLe T (sliceRank T) :=
  hasSliceRankLe_sliceRank (exists_hasSliceRankLe_of_pos hd T)

/-- Whenever `T` admits a finite slice decomposition, `sliceRank T ≤ r` holds if and only if
`HasSliceRankLe T r`. -/
theorem sliceRank_le_iff {T : (∀ j : Fin d, A j) → R} {r : ℕ} (h : ∃ s, HasSliceRankLe T s) :
    sliceRank T ≤ r ↔ HasSliceRankLe T r :=
  ⟨fun hle ↦ (hasSliceRankLe_sliceRank h).mono hle, sliceRank_le⟩

/-- When `1 ≤ d` and every mode `A j` is finite, `sliceRank T ≤ r` holds if and only if
`HasSliceRankLe T r`. -/
theorem sliceRank_le_iff_of_pos (hd : 1 ≤ d) [∀ j, Finite (A j)]
    {T : (∀ j : Fin d, A j) → R} {r : ℕ} :
    sliceRank T ≤ r ↔ HasSliceRankLe T r :=
  sliceRank_le_iff (exists_hasSliceRankLe_of_pos hd T)

/-- The slice rank of the zero tensor is `0`. -/
@[simp]
theorem sliceRank_zero : sliceRank (0 : (∀ j : Fin d, A j) → R) = 0 :=
  Nat.eq_zero_of_le_zero (sliceRank_le HasSliceRankLe.zero)

/-- Whenever `T` admits a finite slice decomposition, `sliceRank T = 0` if and only if `T = 0`. -/
theorem sliceRank_eq_zero_iff {T : (∀ j : Fin d, A j) → R} (h : ∃ s, HasSliceRankLe T s) :
    sliceRank T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, sliceRank_le_iff h, hasSliceRankLe_zero_iff]

/-- When `1 ≤ d` and every mode `A j` is finite, `sliceRank T = 0` if and only if `T = 0`. -/
theorem sliceRank_eq_zero_iff_of_pos (hd : 1 ≤ d) [∀ j, Finite (A j)]
    {T : (∀ j : Fin d, A j) → R} :
    sliceRank T = 0 ↔ T = 0 :=
  sliceRank_eq_zero_iff (exists_hasSliceRankLe_of_pos hd T)

/-- Whenever `T` admits a finite slice decomposition, `sliceRank T = 1` if and only if `T ≠ 0` and
`T` is a slice. -/
theorem sliceRank_eq_one_iff {T : (∀ j : Fin d, A j) → R} (h : ∃ s, HasSliceRankLe T s) :
    sliceRank T = 1 ↔ T ≠ 0 ∧ IsSlice T := by
  have hle1 := sliceRank_le_iff (r := 1) h
  have heq0 := sliceRank_eq_zero_iff h
  rw [hasSliceRankLe_one_iff] at hle1
  constructor
  · intro h1
    have hne0 : T ≠ 0 := by
      intro h0
      have : sliceRank T = 0 := heq0.mpr h0
      omega
    have hor : T = 0 ∨ IsSlice T := hle1.mp (by omega)
    exact ⟨hne0, hor.resolve_left hne0⟩
  · rintro ⟨hne0, hS⟩
    have hle : sliceRank T ≤ 1 := hle1.mpr (Or.inr hS)
    have hne : sliceRank T ≠ 0 := mt heq0.mp hne0
    omega

/-- When `1 ≤ d` and every mode `A j` is finite, `sliceRank T = 1` if and only if `T ≠ 0` and `T`
is a slice. -/
theorem sliceRank_eq_one_iff_of_pos (hd : 1 ≤ d) [∀ j, Finite (A j)]
    {T : (∀ j : Fin d, A j) → R} :
    sliceRank T = 1 ↔ T ≠ 0 ∧ IsSlice T :=
  sliceRank_eq_one_iff (exists_hasSliceRankLe_of_pos hd T)

/-- The slice rank of `T` is bounded above by the cardinality of any finite coordinate mode
`A i`. -/
theorem sliceRank_le_card (i : Fin d) [Fintype (A i)] (T : (∀ j : Fin d, A j) → R) :
    sliceRank T ≤ Fintype.card (A i) :=
  sliceRank_le (hasSliceRankLe_card i T)

/-- Subadditivity of `sliceRank` when both summands admit finite slice decompositions. -/
theorem sliceRank_add_le {T₁ T₂ : (∀ j : Fin d, A j) → R}
    (h₁ : ∃ s, HasSliceRankLe T₁ s) (h₂ : ∃ s, HasSliceRankLe T₂ s) :
    sliceRank (T₁ + T₂) ≤ sliceRank T₁ + sliceRank T₂ :=
  sliceRank_le ((hasSliceRankLe_sliceRank h₁).add (hasSliceRankLe_sliceRank h₂))

/-- Subadditivity of `sliceRank` when `1 ≤ d` and every mode `A j` is finite. -/
theorem sliceRank_add_le_of_pos (hd : 1 ≤ d) [∀ j, Finite (A j)]
    (T₁ T₂ : (∀ j : Fin d, A j) → R) :
    sliceRank (T₁ + T₂) ≤ sliceRank T₁ + sliceRank T₂ :=
  sliceRank_add_le (exists_hasSliceRankLe_of_pos hd T₁) (exists_hasSliceRankLe_of_pos hd T₂)

/-- Finite-sum subadditivity of `sliceRank` when every summand admits a finite slice
decomposition. -/
theorem sliceRank_sum_le {ι : Type*} (s : Finset ι) {F : ι → (∀ j : Fin d, A j) → R}
    (h : ∀ b ∈ s, ∃ r, HasSliceRankLe (F b) r) :
    sliceRank (∑ b ∈ s, F b) ≤ ∑ b ∈ s, sliceRank (F b) :=
  sliceRank_le (HasSliceRankLe.sum s fun b hb ↦ hasSliceRankLe_sliceRank (h b hb))

/-- Scalar multiplication never increases `sliceRank` when `T` admits a finite slice
decomposition. -/
theorem sliceRank_smul_le {T : (∀ j : Fin d, A j) → R} (c : R) (h : ∃ s, HasSliceRankLe T s) :
    sliceRank (c • T) ≤ sliceRank T :=
  sliceRank_le ((hasSliceRankLe_sliceRank h).smul c)

/-- Scalar multiplication never increases `sliceRank` when `1 ≤ d` and all modes are finite. -/
theorem sliceRank_smul_le_of_pos (hd : 1 ≤ d) [∀ j, Finite (A j)] (c : R)
    (T : (∀ j : Fin d, A j) → R) :
    sliceRank (c • T) ≤ sliceRank T :=
  sliceRank_smul_le c (exists_hasSliceRankLe_of_pos hd T)

/-- Coordinate pullback along arbitrary maps `φ : ∀ j, B j → A j` never increases `sliceRank`
whenever `T` admits a finite slice decomposition. -/
theorem sliceRank_comp_le {T : (∀ j : Fin d, A j) → R} (φ : ∀ j : Fin d, B j → A j)
    (h : ∃ s, HasSliceRankLe T s) :
    sliceRank (fun v : ∀ j : Fin d, B j ↦ T (fun j ↦ φ j (v j))) ≤ sliceRank T :=
  sliceRank_le ((hasSliceRankLe_sliceRank h).comp φ)

/-- Coordinate pullback along arbitrary maps `φ : ∀ j, B j → A j` never increases `sliceRank`
when `1 ≤ d` and every mode `A j` is finite. -/
theorem sliceRank_comp_le_of_pos (hd : 1 ≤ d) [∀ j, Finite (A j)]
    (T : (∀ j : Fin d, A j) → R) (φ : ∀ j : Fin d, B j → A j) :
    sliceRank (fun v : ∀ j : Fin d, B j ↦ T (fun j ↦ φ j (v j))) ≤ sliceRank T :=
  sliceRank_comp_le φ (exists_hasSliceRankLe_of_pos hd T)

end Semiring

section CommRing

variable {d : ℕ} {A : Fin d → Type*} {R : Type*} [CommRing R]

/-- Negation preserves mode-`i` slices over a commutative ring. -/
theorem IsModeSlice.neg {i : Fin d} {S : (∀ j : Fin d, A j) → R} (h : IsModeSlice i S) :
    IsModeSlice i (-S) := by
  simpa using h.smul (-1 : R)

/-- Negation preserves slices over a commutative ring. -/
theorem IsSlice.neg {S : (∀ j : Fin d, A j) → R} (h : IsSlice S) : IsSlice (-S) := by
  simpa using h.smul (-1 : R)

/-- Negation preserves slice-rank upper bounds over a commutative ring. -/
theorem HasSliceRankLe.neg {T : (∀ j : Fin d, A j) → R} {r : ℕ} (h : HasSliceRankLe T r) :
    HasSliceRankLe (-T) r := by
  simpa using h.smul (-1 : R)

/-- Negation preserves `HasSliceRankLe` equivalently over a commutative ring. -/
theorem hasSliceRankLe_neg_iff {T : (∀ j : Fin d, A j) → R} {r : ℕ} :
    HasSliceRankLe (-T) r ↔ HasSliceRankLe T r :=
  ⟨fun h ↦ by simpa using h.neg, HasSliceRankLe.neg⟩

/-- Subadditivity of `HasSliceRankLe` under subtraction over a commutative ring. -/
theorem HasSliceRankLe.sub {T₁ T₂ : (∀ j : Fin d, A j) → R} {r₁ r₂ : ℕ}
    (h₁ : HasSliceRankLe T₁ r₁) (h₂ : HasSliceRankLe T₂ r₂) :
    HasSliceRankLe (T₁ - T₂) (r₁ + r₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Slice rank is invariant under negation over a commutative ring. -/
@[simp]
theorem sliceRank_neg (T : (∀ j : Fin d, A j) → R) : sliceRank (-T) = sliceRank T := by
  simp only [sliceRank_def, hasSliceRankLe_neg_iff]

/-- Subadditivity of `sliceRank` under subtraction when both tensors admit finite slice
decompositions. -/
theorem sliceRank_sub_le {T₁ T₂ : (∀ j : Fin d, A j) → R}
    (h₁ : ∃ s, HasSliceRankLe T₁ s) (h₂ : ∃ s, HasSliceRankLe T₂ s) :
    sliceRank (T₁ - T₂) ≤ sliceRank T₁ + sliceRank T₂ := by
  rcases h₂ with ⟨s₂, hs₂⟩
  rw [sub_eq_add_neg, ← sliceRank_neg T₂]
  exact sliceRank_add_le h₁ ⟨s₂, hs₂.neg⟩

end CommRing

/-! ### 3. Tao's Diagonal Tensor Slice Rank Theorem -/

section Diagonal

private lemma matrix_rank_add_le {I K : Type*} [Field K] [Fintype I]
    (A B : Matrix I I K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

private lemma matrix_rank_sum_le {I K α : Type*} [Field K] [Fintype I]
    (s : Finset α) (F : α → Matrix I I K) :
    (∑ a ∈ s, F a).rank ≤ ∑ a ∈ s, (F a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le (F a) (∑ b ∈ s, F b)).trans (Nat.add_le_add_left ih _)

private lemma exists_mem_support_card_ge_finrank {I K : Type*} [Field K] [Fintype I]
    [DecidableEq K] (V : Submodule K (I → K)) :
    ∃ c ∈ V, Module.finrank K V ≤ (Finset.univ.filter fun x : I ↦ c x ≠ 0).card := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ c ∈ V, (Finset.univ.filter fun x : I ↦ c x ≠ 0).card = k
  have hP0 : P 0 := ⟨0, V.zero_mem, by simp⟩
  let k₀ : ℕ := Nat.findGreatest P (Fintype.card I)
  have hk₀ : P k₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  rcases hk₀ with ⟨c, hcV, hc_card⟩
  have hc_max : ∀ c' ∈ V, (Finset.univ.filter fun x : I ↦ c' x ≠ 0).card ≤ k₀ := fun c' hc' ↦
    Nat.le_findGreatest ((Finset.card_filter_le _ _).trans_eq Finset.card_univ) ⟨c', hc', rfl⟩
  let S : Finset I := Finset.univ.filter fun x : I ↦ c x ≠ 0
  refine ⟨c, hcV, ?_⟩
  change Module.finrank K V ≤ S.card
  by_contra hlt
  push Not at hlt
  let ρ : V →ₗ[K] ({x // x ∈ S} → K) :=
    { toFun := fun v s ↦ v.1 s.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker ρ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    have h2 : Module.finrank K (LinearMap.range ρ) ≤ S.card :=
      (Submodule.finrank_le _).trans_eq <|
        (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe S)
    omega
  have hker_ne : LinearMap.ker ρ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_zero_on_S : ∀ x ∈ S, v.1 x = 0 := fun x hx ↦ congrFun hv_ker ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I, v.1 x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (Subtype.ext (funext hall))
  have hx₀_notMem : x₀ ∉ S := fun hx₀S ↦ hx₀ (hv_zero_on_S x₀ hx₀S)
  have hc_x₀ : c x₀ = 0 := by
    by_contra hne
    exact hx₀_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  let S' : Finset I := Finset.univ.filter fun x : I ↦ (c + v.1) x ≠ 0
  have hsub : S ⊂ S' := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x₀, ?_, hx₀_notMem⟩
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, hc_x₀, zero_add]
      exact hx₀
    · intro x hx
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        hv_zero_on_S x hx, add_zero]
      exact (Finset.mem_filter.mp hx).2
  have hcard_lt : S.card < S'.card := Finset.card_lt_card hsub
  have hcard_le : S'.card ≤ S.card := hc_card.symm ▸ hc_max (c + v.1) (V.add_mem hcV v.2)
  omega

/-- Over any field `K` and finite index type `I`, every `K`-linear subspace `V ≤ (I → K)` contains
a vector `c ∈ V` whose support has cardinality at least `Module.finrank K V`. -/
theorem exists_mem_ncard_support_ge_finrank {I K : Type*} [Field K] [Finite I]
    (V : Submodule K (I → K)) :
    ∃ c ∈ V, Module.finrank K V ≤ (Function.support c).ncard := by
  classical
  cases nonempty_fintype I
  obtain ⟨c, hcV, hcard⟩ := exists_mem_support_card_ge_finrank V
  refine ⟨c, hcV, hcard.trans_eq ?_⟩
  have hEq :
      ((Finset.univ.filter fun x : I ↦ c x ≠ 0 : Finset I) : Set I) = Function.support c := by
    ext x; simp [Function.mem_support]
  rw [← Set.ncard_coe_finset, hEq]

private lemma card_le_of_isDiagonal_two {I K : Type*} [Field K] [Fintype I]
    {T : (Fin 2 → I) → K} {r : ℕ}
    (hdiag : ∀ x : I, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin 2 → I, T u ≠ 0 → ∀ i j : Fin 2, u i = u j)
    (hr : HasSliceRankLe T r) :
    Fintype.card I ≤ r := by
  classical
  rcases hr with ⟨m, hm, S, hS, hT⟩
  let toMat : ((Fin 2 → I) → K) → Matrix I I K :=
    fun F ↦ Matrix.of fun x y ↦ F (fun i ↦ if i = 0 then x else y)
  have hM_diag : toMat T = Matrix.diagonal (fun x ↦ T (fun _ ↦ x)) := by
    ext x y
    simp only [toMat, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      congr 1
      ext i
      split_ifs <;> rfl
    · simp only [hxy, ↓reduceIte]
      by_contra hne
      have heq := hoff (fun i ↦ if i = 0 then x else y) hne 0 1
      exact hxy (by simpa using heq)
  have hM_rank : (toMat T).rank = Fintype.card I := by
    rw [hM_diag, Matrix.rank_diagonal]
    exact Fintype.card_congr
      { toFun := fun x ↦ x.1
        invFun := fun x ↦ ⟨x, hdiag x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hM_decomp : toMat T = ∑ a : Fin m, toMat (S a) := by
    ext x y
    simp [toMat, hT, Matrix.sum_apply]
  have hS_rank : ∀ a : Fin m, (toMat (S a)).rank ≤ 1 := by
    intro a
    rcases hS a with ⟨i, f, g, hfg⟩
    fin_cases i
    · have hEq : toMat (S a) = Matrix.vecMulVec f (fun y ↦ g (fun _ ↦ y)) := by
        ext x y
        simp only [toMat, Matrix.of_apply, Matrix.vecMulVec_apply, hfg]
        congr 2
        ext j
        split_ifs with h
        · exact absurd h j.2
        · rfl
      rw [hEq]
      exact Matrix.rank_vecMulVec_le _ _
    · have hEq : toMat (S a) = Matrix.vecMulVec (fun x ↦ g (fun _ ↦ x)) f := by
        ext x y
        simp only [toMat, Matrix.of_apply, Matrix.vecMulVec_apply, hfg]
        rw [mul_comm]
        congr 2
        ext j
        have hj0 : j.1 = 0 := by
          have hne : j.1.1 ≠ 1 := fun h1 ↦ j.2 (Fin.ext h1)
          exact Fin.ext (by omega)
        rw [hj0]
        simp
      rw [hEq]
      exact Matrix.rank_vecMulVec_le _ _
  have hle : (toMat T).rank ≤ m := by
    rw [hM_decomp]
    exact (matrix_rank_sum_le Finset.univ (fun a ↦ toMat (S a))).trans <|
      (Finset.sum_le_sum fun a _ ↦ hS_rank a).trans_eq (by simp)
  omega

private lemma card_le_of_isDiagonal_add_two (k : ℕ) {I K : Type*} [Field K] [Fintype I]
    {T : (Fin (k + 2) → I) → K} {r : ℕ}
    (hdiag : ∀ x : I, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin (k + 2) → I, T u ≠ 0 → ∀ i j : Fin (k + 2), u i = u j)
    (hr : HasSliceRankLe T r) :
    Fintype.card I ≤ r := by
  induction k generalizing I r with
  | zero =>
    exact card_le_of_isDiagonal_two hdiag hoff hr
  | succ k ih =>
    classical
    let d' : ℕ := k + 2
    change ∀ u : Fin (d' + 1) → I, T u ≠ 0 → ∀ i j : Fin (d' + 1), u i = u j at hoff
    change HasSliceRankLe (d := d' + 1) T r at hr
    rcases hr with ⟨m, hm, S, hS, hT⟩
    let μ : Fin m → Fin (d' + 1) := fun a ↦ (hS a).choose
    let f : Fin m → I → K := fun a ↦ (hS a).choose_spec.choose
    let g : ∀ a : Fin m, ({j : Fin (d' + 1) // j ≠ μ a} → I) → K :=
      fun a ↦ (hS a).choose_spec.choose_spec.choose
    have hfg : ∀ (a : Fin m) (u : Fin (d' + 1) → I),
        S a u = f a (u (μ a)) * g a (fun j ↦ u j.1) :=
      fun a ↦ (hS a).choose_spec.choose_spec.choose_spec
    let A₀ : Finset (Fin m) := Finset.univ.filter fun a : Fin m ↦ μ a = 0
    let A' : Finset (Fin m) := Finset.univ.filter fun a : Fin m ↦ μ a ≠ 0
    have hcard_part : A₀.card + A'.card = m := by
      simpa [A₀, A'] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (fun a : Fin m ↦ μ a = 0)
    let Φ : (I → K) →ₗ[K] ({a : Fin m // a ∈ A₀} → K) :=
      { toFun := fun c a ↦ ∑ x : I, c x * f a.1 x
        map_add' := fun c₁ c₂ ↦ by ext a; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s c ↦ by ext a; simp [mul_assoc, ← Finset.mul_sum] }
    have hrank_nullity : Fintype.card I ≤ A₀.card + Module.finrank K (LinearMap.ker Φ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker Φ
      have hdom : Module.finrank K (I → K) = Fintype.card I :=
        Module.finrank_fintype_fun_eq_card K
      have hcod : Module.finrank K (LinearMap.range Φ) ≤ A₀.card :=
        (Submodule.finrank_le _).trans_eq <|
          (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe A₀)
      omega
    obtain ⟨c, hcV, hfinrank_le_U⟩ := exists_mem_support_card_ge_finrank (LinearMap.ker Φ)
    let U : Finset I := Finset.univ.filter fun x : I ↦ c x ≠ 0
    have hker_le_U : Module.finrank K (LinearMap.ker Φ) ≤ U.card := hfinrank_le_U
    let J := {x : I // x ∈ U}
    let T' : (Fin d' → J) → K := fun w ↦ ∑ x : I, c x * T (Fin.cons x (fun q ↦ (w q).1))
    have hdiag' : ∀ y : J, T' (fun _ ↦ y) ≠ 0 := by
      intro y
      have hcy : c y.1 ≠ 0 := (Finset.mem_filter.mp y.2).2
      have hsum : T' (fun _ ↦ y) = c y.1 * T (fun _ ↦ y.1) := by
        simp only [T']
        rw [Finset.sum_eq_single y.1]
        · congr 2
          ext i
          exact Fin.cases rfl (fun _ ↦ rfl) i
        · intro x _ hxy
          have h0 : T (Fin.cons x (fun _ : Fin d' ↦ y.1)) = 0 := by
            by_contra hne
            have heq := hoff (Fin.cons x (fun _ : Fin d' ↦ y.1)) hne 0 (Fin.succ 0)
            simp only [Fin.cons_zero, Fin.cons_succ] at heq
            exact hxy heq
          rw [h0, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ y.1) hmem
      rw [hsum]
      exact mul_ne_zero hcy (hdiag y.1)
    have hoff' : ∀ w : Fin d' → J, T' w ≠ 0 → ∀ i j : Fin d', w i = w j := by
      intro w hw i j
      obtain ⟨x, -, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      have hTne : T (Fin.cons x (fun q ↦ (w q).1)) ≠ 0 := right_ne_zero_of_mul hxne
      have heq := hoff (Fin.cons x (fun q ↦ (w q).1)) hTne (Fin.succ i) (Fin.succ j)
      simp only [Fin.cons_succ] at heq
      exact Subtype.ext heq
    let S' : Fin m → (Fin d' → J) → K :=
      fun a w ↦ ∑ x : I, c x * S a (Fin.cons x (fun q ↦ (w q).1))
    have hT'_eq : T' = ∑ a ∈ A', S' a := by
      ext w
      simp only [T', S', Finset.sum_apply]
      have hsplit : ∑ x : I, c x * T (Fin.cons x (fun q ↦ (w q).1)) =
          (∑ a ∈ A₀, ∑ x : I, c x * S a (Fin.cons x (fun q ↦ (w q).1))) +
          (∑ a ∈ A', ∑ x : I, c x * S a (Fin.cons x (fun q ↦ (w q).1))) := by
        calc ∑ x : I, c x * T (Fin.cons x (fun q ↦ (w q).1))
            = ∑ x : I, ∑ a : Fin m, c x * S a (Fin.cons x (fun q ↦ (w q).1)) := by
              simp_rw [hT, Finset.sum_apply, Finset.mul_sum]
              rfl
          _ = ∑ a : Fin m, ∑ x : I, c x * S a (Fin.cons x (fun q ↦ (w q).1)) :=
              Finset.sum_comm
          _ = _ := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin m ↦ μ a = 0)]
      rw [hsplit]
      have hzero : ∑ a ∈ A₀, ∑ x : I, c x * S a (Fin.cons x (fun q ↦ (w q).1)) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hμ0 : μ a = 0 := (Finset.mem_filter.mp ha).2
        have hc0 : ∑ x : I, c x * f a x = 0 := congrFun hcV ⟨a, ha⟩
        let w₀ : {j : Fin (d' + 1) // j ≠ μ a} → I :=
          fun j ↦ (w (j.1.pred (hμ0 ▸ j.2))).1
        have hconst : ∀ x : I, S a (Fin.cons x (fun q ↦ (w q).1)) = f a x * g a w₀ := by
          intro x
          rw [hfg]
          congr 1
          · rw [hμ0, Fin.cons_zero]
          · congr 1
            ext j
            simp only [w₀]
            conv_lhs => rw [← Fin.succ_pred j.1 (hμ0 ▸ j.2)]
            rw [Fin.cons_succ]
        calc ∑ x : I, c x * S a (Fin.cons x (fun q ↦ (w q).1))
            = ∑ x : I, c x * (f a x * g a w₀) := by simp_rw [hconst]
          _ = (∑ x : I, c x * f a x) * g a w₀ := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
          _ = 0 := by rw [hc0, zero_mul]
      rw [hzero, zero_add]
    have hS'_slice : ∀ a ∈ A', IsSlice (S' a) := by
      intro a ha
      have hμ_ne : μ a ≠ 0 := (Finset.mem_filter.mp ha).2
      let i' : Fin d' := (μ a).pred hμ_ne
      have hi'_succ : Fin.succ i' = μ a := Fin.succ_pred (μ a) hμ_ne
      let f' : J → K := fun y ↦ f a y.1
      let g' : ({q : Fin d' // q ≠ i'} → J) → K :=
        fun v ↦ ∑ x : I, c x * g a (fun j ↦
          if hj0 : j.1 = 0 then x
          else (v ⟨j.1.pred hj0, fun hqi ↦ j.2 (by
            rw [← Fin.succ_pred j.1 hj0, hqi, hi'_succ])⟩).1)
      refine ⟨i', f', g', fun w ↦ ?_⟩
      simp only [S', f', g', Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hfg]
      have h1 :
          (Fin.cons (α := fun _ ↦ I) x (fun q ↦ (w q).1)) (μ a) = (w i').1 := by
        rw [← hi'_succ, Fin.cons_succ]
      have h2 : (fun j : {j : Fin (d' + 1) // j ≠ μ a} ↦
          (Fin.cons (α := fun _ ↦ I) x (fun q ↦ (w q).1)) j.1) =
          (fun j : {j : Fin (d' + 1) // j ≠ μ a} ↦
            if hj0 : j.1 = 0 then x else (w (j.1.pred hj0)).1) := by
        ext j
        split_ifs with hj0
        · rw [hj0, Fin.cons_zero]
        · conv_lhs => rw [← Fin.succ_pred j.1 hj0]
          rw [Fin.cons_succ]
      rw [h1, h2]
      ring
    have hr' : HasSliceRankLe T' A'.card := by
      rw [hT'_eq]
      exact hasSliceRankLe_sum_of_isSlice A' hS'_slice
    have hU_le : U.card ≤ A'.card := by
      have hcardJ := ih hdiag' hoff' hr'
      rwa [Fintype.card_coe] at hcardJ
    omega

/-- **Tao's Diagonal Tensor Slice Rank Theorem**: over any field `K` and finite index type `I`, if
an order-`d` tensor `T : (Fin d → I) → K` (`2 ≤ d`) has nonzero diagonal entries and vanishes off
the diagonal, then every slice-rank upper bound `r` of `T` satisfies `Fintype.card I ≤ r`. -/
theorem HasSliceRankLe.card_le_of_isDiagonal {d : ℕ} (hd : 2 ≤ d) {I K : Type*}
    [Field K] [Fintype I] {T : (Fin d → I) → K} {r : ℕ}
    (hdiag : ∀ x : I, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin d → I, T u ≠ 0 → ∀ i j : Fin d, u i = u j)
    (hr : HasSliceRankLe T r) :
    Fintype.card I ≤ r := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  exact card_le_of_isDiagonal_add_two k hdiag hoff hr

/-- Over any field `K` and finite index type `I`, every order-`d` diagonal tensor
`T : (Fin d → I) → K` (`2 ≤ d`) with nonzero diagonal entries has exact slice rank
`Fintype.card I`. -/
theorem sliceRank_eq_card_of_isDiagonal {d : ℕ} (hd : 2 ≤ d) {I K : Type*}
    [Field K] [Fintype I] {T : (Fin d → I) → K}
    (hdiag : ∀ x : I, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin d → I, T u ≠ 0 → ∀ i j : Fin d, u i = u j) :
    sliceRank T = Fintype.card I := by
  refine le_antisymm (sliceRank_le_card (⟨0, by omega⟩ : Fin d) T) ?_
  exact (hasSliceRankLe_sliceRank_of_pos (by omega) T).card_le_of_isDiagonal hd hdiag hoff

/-- **Diagonal Subtensor Lower Bound**: if `T : (Fin d → I) → K` (`2 ≤ d`) restricts to a diagonal
tensor with nonzero diagonal entries on a finite subset `S : Finset I`, then every slice-rank upper
bound `r` of `T` satisfies `S.card ≤ r`. -/
theorem HasSliceRankLe.finset_card_le_of_isDiagonalOn {d : ℕ} (hd : 2 ≤ d) {I K : Type*}
    [Field K] {S : Finset I} {T : (Fin d → I) → K} {r : ℕ}
    (hdiag : ∀ x ∈ S, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin d → I, (∀ i : Fin d, u i ∈ S) → T u ≠ 0 → ∀ i j : Fin d, u i = u j)
    (hr : HasSliceRankLe T r) :
    S.card ≤ r := by
  have hrS := hr.comp (fun _ : Fin d ↦ (Subtype.val : {x : I // x ∈ S} → I))
  have hcard := hrS.card_le_of_isDiagonal hd
    (fun x ↦ hdiag x.1 x.2)
    (fun u hne i j ↦ Subtype.ext (hoff (fun k ↦ (u k).1) (fun k ↦ (u k).2) hne i j))
  rwa [Fintype.card_coe] at hcard

/-- If `T : (Fin d → I) → K` (`2 ≤ d`, `[Finite I]`) restricts to a diagonal tensor with nonzero
diagonal entries on `S : Finset I`, then `S.card ≤ sliceRank T`. -/
theorem finset_card_le_sliceRank_of_isDiagonalOn {d : ℕ} (hd : 2 ≤ d) {I K : Type*}
    [Field K] [Finite I] {S : Finset I} {T : (Fin d → I) → K}
    (hdiag : ∀ x ∈ S, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin d → I, (∀ i : Fin d, u i ∈ S) → T u ≠ 0 → ∀ i j : Fin d, u i = u j) :
    S.card ≤ sliceRank T :=
  (hasSliceRankLe_sliceRank_of_pos (by omega) T).finset_card_le_of_isDiagonalOn hd hdiag hoff

end Diagonal

/-! ### 4. Co-Diagonal Binary Tensor and Hypothesis-Sharpness Witnesses -/

section CoDiagonalDefs

/-- The order-`d` *co-diagonal binary tensor* on `Fin d → Fin 2`, equal to `0` on constant tuples
and `1` on all nonconstant tuples. -/
def coDiagonalTensor (d : ℕ) (R : Type*) [Zero R] [One R] : (Fin d → Fin 2) → R :=
  fun u ↦ if ∀ i j : Fin d, u i = u j then 0 else 1

theorem coDiagonalTensor_def (d : ℕ) (R : Type*) [Zero R] [One R] :
    coDiagonalTensor d R = fun u ↦ if ∀ i j : Fin d, u i = u j then 0 else 1 := by
  rfl

@[simp, grind =]
theorem coDiagonalTensor_apply (d : ℕ) (R : Type*) [Zero R] [One R] (u : Fin d → Fin 2) :
    coDiagonalTensor d R u = if ∀ i j : Fin d, u i = u j then 0 else 1 := by
  rfl

/-- The co-diagonal binary tensor vanishes on constant tuples. -/
theorem coDiagonalTensor_const (d : ℕ) (R : Type*) [Zero R] [One R] (x : Fin 2) :
    coDiagonalTensor d R (fun _ ↦ x) = 0 := by
  simp

theorem coDiagonalTensor_eq_one_of_ne {d : ℕ} (R : Type*) [Zero R] [One R]
    {u : Fin d → Fin 2} {i j : Fin d} (hij : u i ≠ u j) :
    coDiagonalTensor d R u = 1 := by
  rw [coDiagonalTensor_apply]
  split_ifs with hall
  · exact absurd (hall i j) hij
  · rfl

end CoDiagonalDefs

section CoDiagonalSemiring

variable {d : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]

/-- For `2 ≤ d` over any nontrivial commutative semiring `R` (in particular any integral domain or
any field), the co-diagonal binary tensor `coDiagonalTensor d R` is not a slice. -/
theorem not_isSlice_coDiagonalTensor (hd : 2 ≤ d) :
    ¬ IsSlice (coDiagonalTensor d R) := by
  rintro ⟨i, f, g, hfg⟩
  classical
  let j₀ : Fin d := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₀ : j₀ ≠ i := by
    intro heq
    have hval := congrArg Fin.val heq
    by_cases hi0 : i.1 = 0
    · simp [j₀, hi0] at hval
    · simp [j₀, hi0] at hval
      exact hi0 hval.symm
  have h00 : f 0 * g (fun _ ↦ 0) = 0 := by
    have h := hfg (fun _ ↦ 0)
    simpa using h.symm
  let u₁₀ : Fin d → Fin 2 := fun j ↦ if j = i then 1 else 0
  have h10 : f 1 * g (fun _ ↦ 0) = 1 := by
    have hval : coDiagonalTensor d R u₁₀ = 1 := by
      refine coDiagonalTensor_eq_one_of_ne R (i := i) (j := j₀) ?_
      simp [u₁₀, hj₀]
    have h := (hfg u₁₀).symm.trans hval
    have hrest : (fun j : {j : Fin d // j ≠ i} ↦ u₁₀ j.1) = fun _ ↦ 0 := by
      ext j
      simp only [u₁₀]
      split_ifs with hj
      · exact absurd hj j.2
      · rfl
    simpa [u₁₀, hrest] using h
  let u₀₁ : Fin d → Fin 2 := fun j ↦ if j = i then 0 else 1
  have h01 : f 0 * g (fun _ ↦ 1) = 1 := by
    have hval : coDiagonalTensor d R u₀₁ = 1 := by
      refine coDiagonalTensor_eq_one_of_ne R (i := i) (j := j₀) ?_
      simp [u₀₁, hj₀]
    have h := (hfg u₀₁).symm.trans hval
    have hrest : (fun j : {j : Fin d // j ≠ i} ↦ u₀₁ j.1) = fun _ ↦ 1 := by
      ext j
      simp only [u₀₁]
      split_ifs with hj
      · exact absurd hj j.2
      · rfl
    simpa [u₀₁, hrest] using h
  have hone_eq_zero : (1 : R) = 0 :=
    calc (1 : R)
        = f 0 * g (fun _ ↦ 1) := h01.symm
      _ = (1 * f 0) * g (fun _ ↦ 1) := by rw [one_mul]
      _ = ((f 1 * g (fun _ ↦ 0)) * f 0) * g (fun _ ↦ 1) := by rw [h10]
      _ = (f 1 * (f 0 * g (fun _ ↦ 0))) * g (fun _ ↦ 1) := by ring
      _ = (f 1 * 0) * g (fun _ ↦ 1) := by rw [h00]
      _ = 0 := by simp
  exact one_ne_zero hone_eq_zero

/-- For `2 ≤ d` over any nontrivial commutative semiring `R` (in particular any integral domain or
any field), the co-diagonal binary tensor `coDiagonalTensor d R` has exact slice rank `2`. -/
theorem sliceRank_coDiagonalTensor (hd : 2 ≤ d) :
    sliceRank (coDiagonalTensor d R) = 2 := by
  have hle : sliceRank (coDiagonalTensor d R) ≤ 2 := by
    simpa using sliceRank_le_card (⟨0, by omega⟩ : Fin d) (coDiagonalTensor d R)
  have hne_tensor : coDiagonalTensor d R ≠ 0 := by
    intro hzero
    let u : Fin d → Fin 2 := fun j ↦ if j = ⟨0, by omega⟩ then 1 else 0
    have hu1 : coDiagonalTensor d R u = 1 := by
      refine coDiagonalTensor_eq_one_of_ne R (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) ?_
      have h10 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
        intro h
        simpa using congrArg Fin.val h
      simp [u, h10]
    have hu0 : coDiagonalTensor d R u = 0 := congrFun hzero u
    exact one_ne_zero (hu1.symm.trans hu0)
  have hne0 : sliceRank (coDiagonalTensor d R) ≠ 0 :=
    mt (sliceRank_eq_zero_iff_of_pos (by omega)).mp hne_tensor
  have hne1 : sliceRank (coDiagonalTensor d R) ≠ 1 := by
    intro h1
    rw [sliceRank_eq_one_iff_of_pos (by omega)] at h1
    exact not_isSlice_coDiagonalTensor hd h1.2
  omega

end CoDiagonalSemiring

section Sharpness

/-- At order `d = 1`, the constant-`1` rational tensor on `Fin 1 → Fin 2` has slice rank `1`. -/
theorem sliceRank_const_one_finOne_finTwo_rat :
    sliceRank (fun _ : Fin 1 → Fin 2 ↦ (1 : ℚ)) = 1 := by
  rw [sliceRank_eq_one_iff_of_pos (by omega)]
  refine ⟨?_, ?_⟩
  · intro h0
    exact one_ne_zero (congrFun h0 (fun _ ↦ 0))
  · exact ⟨0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ (one_mul 1).symm⟩

/-- **Sharpness of `2 ≤ d` in Tao's Diagonal Tensor Slice Rank Theorem**: at `d = 1` on `Fin 2`
over `ℚ`, the constant-`1` tensor satisfies both diagonal hypotheses (`T (fun _ ↦ x) ≠ 0` and
`∀ u, T u ≠ 0 → ∀ i j : Fin 1, u i = u j`), yet `sliceRank T = 1 < 2 = Fintype.card (Fin 2)`. -/
theorem exists_finOne_isDiagonal_sliceRank_lt_card :
    ∃ T : (Fin 1 → Fin 2) → ℚ,
      (∀ x : Fin 2, T (fun _ ↦ x) ≠ 0) ∧
      (∀ u : Fin 1 → Fin 2, T u ≠ 0 → ∀ i j : Fin 1, u i = u j) ∧
      sliceRank T = 1 ∧
      sliceRank T < Fintype.card (Fin 2) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun u _ i j ↦ by rw [Subsingleton.elim i j],
    sliceRank_const_one_finOne_finTwo_rat, ?_⟩
  rw [sliceRank_const_one_finOne_finTwo_rat]
  decide

/-- **Sharpness of `1 ≤ d` for Finite Slice Decompositions**: at `d = 0` on `Fin 2` over `ℚ`, the
constant-`1` tensor admits no finite slice decomposition of any bound `r : ℕ`, while `sliceRank`
evaluates to `0` under `sInf ∅ = 0`. -/
theorem not_exists_hasSliceRankLe_const_one_finZero_rat :
    (¬ ∃ r : ℕ, HasSliceRankLe (fun _ : Fin 0 → Fin 2 ↦ (1 : ℚ)) r) ∧
      sliceRank (fun _ : Fin 0 → Fin 2 ↦ (1 : ℚ)) = 0 := by
  have hno : ¬ ∃ r : ℕ, HasSliceRankLe (fun _ : Fin 0 → Fin 2 ↦ (1 : ℚ)) r := by
    rintro ⟨r, m, -, S, hS, hT⟩
    cases m with
    | zero =>
      have h0 : (1 : ℚ) = 0 := by
        simpa using congrFun hT Fin.elim0
      exact one_ne_zero h0
    | succ m' =>
      rcases hS 0 with ⟨i, -⟩
      exact i.elim0
  refine ⟨hno, ?_⟩
  rw [sliceRank_def, Nat.sInf_eq_zero]
  refine Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ hno ⟨r, hr⟩)

end Sharpness

end PaperLib.PiTensor
