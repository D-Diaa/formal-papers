/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.DuVal.Basic
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Models
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.RelativePositivity
public import PaperLib.AlgebraicGeometry.Threefold.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RepresentationTheory.Quiver.Preprojective.ADE.FiniteDimensional
public import TauCeti.RingTheory.IwanagaGorenstein

/-!
# Threefold Flopping Contractions, Proper Transforms, Reid's Elephant, and ADE Combinatorics

Under standard Lean axioms, scheme-theoretic and root-system foundations for threefold flopping
contractions:

1. **ADE highest-root labels and Katz–Morrison pairs**: highest-root coefficients
   `adeHighestRootLabel` on `TauCeti.DynkinType`, range bounds `1 ≤ mᵢ ≤ 6`, Coxeter number
   identity `1 + ∑ mᵢ = h`, Cartan-matrix dominance certificates `C *ᵥ m ≥ 0`, Katz–Morrison's
   six single-curve flop pairs `katzMorrisonPair` (`ℓ = 1, …, 6`), and finite-dimensionality of
   ADE preprojective algebras (`finiteDimensional_preprojectiveAlgebra_ade`).
2. **Proper transform of Weil divisors**: `properTransform` along a birational contraction
   `φ : X ⤏ Y` built via `WeilDivisor.pullback hφ.codimOneMap_injective`, together with
   additivity, compatibility with `SchemeRealWeilDivisor.birationalPushforward`, and identity law.
3. **Threefold flopping contractions and flops**: `IsThreefoldFloppingContraction`,
   `IsSingleCurveFloppingContraction`, and `IsThreefoldFlop` (with codimension-1 isomorphism,
   birational compatibility over `Spec R`, `ℚ`-Cartier condition, and relative nefness of
   proper transforms), plus `ℚ`-Cartier and numerical-triviality preservation and negative
   witnesses on `Spec k` and `ℙ¹_ℚ`.
4. **Reid's general elephant**: the base-change fiber product `reidGeneralElephant`, projections
   `reidGeneralElephantMap` and `reidGeneralElephantSlice`, universal property, and closed
   immersion.
5. **Toda's dimension formula**: `todaDimension`, `Icc 1 ℓ` reformulation, `∑ i²` lower bound,
   length-1 and length-2 specializations, and the `9 = 5 + 1 · 2²` witness.

## Main declarations

- `AlgebraicGeometry.adeHighestRootLabel`, `AlgebraicGeometry.adeHighestRootLabel_bounds`,
  `AlgebraicGeometry.one_add_sum_adeHighestRootLabel_eq_coxeterNumber`,
  `AlgebraicGeometry.cartanMatrix_mulVec_adeHighestRootLabel_nonneg`,
  `AlgebraicGeometry.katzMorrisonPair`, `AlgebraicGeometry.adeHighestRootLabel_katzMorrisonPair`,
  `AlgebraicGeometry.finiteDimensional_preprojectiveAlgebra_ade`.
- `AlgebraicGeometry.properTransform`, `AlgebraicGeometry.toRealWeilDivisor_properTransform`,
  `AlgebraicGeometry.properTransform_id`.
- `AlgebraicGeometry.IsThreefoldFloppingContraction`,
  `AlgebraicGeometry.IsSingleCurveFloppingContraction`, `AlgebraicGeometry.IsThreefoldFlop`,
  `AlgebraicGeometry.IsThreefoldFlop.isQCartier_properTransform`,
  `AlgebraicGeometry.IsThreefoldFlop.isRelRNumericallyTrivial`,
  `AlgebraicGeometry.not_isThreefoldFlop_id_spec`,
  `AlgebraicGeometry.not_isThreefoldFlop_projectiveLine_id`.
- `AlgebraicGeometry.reidGeneralElephant`, `AlgebraicGeometry.reidGeneralElephantMap`,
  `AlgebraicGeometry.reidGeneralElephantSlice`, `AlgebraicGeometry.reidGeneralElephant_isPullback`,
  `AlgebraicGeometry.isClosedImmersion_reidGeneralElephantMap`.
- `AlgebraicGeometry.todaDimension`, `AlgebraicGeometry.todaDimension_eq_sum_Icc_one`,
  `AlgebraicGeometry.sum_sq_le_todaDimension`, `AlgebraicGeometry.todaDimension_nine_example`.
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory Matrix TauCeti TauCeti.AlgebraicGeometry

/-! ### Part 1: ADE Dynkin Diagrams with Highest-Root Labels and Katz–Morrison Pairs -/

section ADEDynkin

/-- Highest-root coefficients of a simply-laced ADE Dynkin type in Bourbaki node numbering
(with Bourbaki node `i + 1` at index `i : Fin t.rank`). Returns `0` on non-simply-laced types. -/
def adeHighestRootLabel : (t : DynkinType) → Fin t.rank → ℕ
  | .A _ => fun _ ↦ 1
  | .D n => fun i ↦ if 1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 < n then 2 else 1
  | .E6 => ![1, 2, 2, 3, 2, 1]
  | .E7 => ![2, 2, 3, 4, 3, 2, 1]
  | .E8 => ![2, 3, 4, 6, 5, 4, 3, 2]
  | .B _ | .C _ | .F4 | .G2 => fun _ ↦ 0

/-- Definitional unfolding of `adeHighestRootLabel`. -/
theorem adeHighestRootLabel_def (t : DynkinType) :
    adeHighestRootLabel t =
      match t with
      | .A _ => fun _ ↦ 1
      | .D n => fun i ↦ if 1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 < n then 2 else 1
      | .E6 => ![1, 2, 2, 3, 2, 1]
      | .E7 => ![2, 2, 3, 4, 3, 2, 1]
      | .E8 => ![2, 3, 4, 6, 5, 4, 3, 2]
      | .B _ | .C _ | .F4 | .G2 => fun _ ↦ 0 := (rfl)

/-- Every node of `A n` has highest-root label `1`. -/
@[simp] theorem adeHighestRootLabel_A (n : ℕ) (i : Fin n) :
    adeHighestRootLabel (.A n) i = 1 := (rfl)

/-- Highest-root label of `D n`: `2` on interior nodes `1 ≤ i ≤ n - 3`, and `1` on the three
leaves `0`, `n - 2`, and `n - 1`. -/
@[simp] theorem adeHighestRootLabel_D (n : ℕ) (i : Fin n) :
    adeHighestRootLabel (.D n) i = if 1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 < n then 2 else 1 := (rfl)

/-- Highest-root labels of `E₆` in Bourbaki numbering. -/
@[simp] theorem adeHighestRootLabel_E6 :
    adeHighestRootLabel .E6 = ![1, 2, 2, 3, 2, 1] := (rfl)

/-- Highest-root labels of `E₇` in Bourbaki numbering. -/
@[simp] theorem adeHighestRootLabel_E7 :
    adeHighestRootLabel .E7 = ![2, 2, 3, 4, 3, 2, 1] := (rfl)

/-- Highest-root labels of `E₈` in Bourbaki numbering. -/
@[simp] theorem adeHighestRootLabel_E8 :
    adeHighestRootLabel .E8 = ![2, 3, 4, 6, 5, 4, 3, 2] := (rfl)

/-- For every simply-laced Dynkin type `t`, every highest-root label lies between `1` and `6`
inclusive. -/
theorem adeHighestRootLabel_bounds {t : DynkinType} (hsl : t.IsSimplyLaced)
    (i : Fin t.rank) :
    1 ≤ adeHighestRootLabel t i ∧ adeHighestRootLabel t i ≤ 6 := by
  cases t with
  | A n =>
    change Fin n at i
    simp
  | D n =>
    change Fin n at i
    simp only [adeHighestRootLabel_D]
    split_ifs <;> omega
  | E6 =>
    change 1 ≤ (![1, 2, 2, 3, 2, 1] : Fin 6 → ℕ) i ∧
      (![1, 2, 2, 3, 2, 1] : Fin 6 → ℕ) i ≤ 6
    fin_cases i <;> decide
  | E7 =>
    change 1 ≤ (![2, 2, 3, 4, 3, 2, 1] : Fin 7 → ℕ) i ∧
      (![2, 2, 3, 4, 3, 2, 1] : Fin 7 → ℕ) i ≤ 6
    fin_cases i <;> decide
  | E8 =>
    change 1 ≤ (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℕ) i ∧
      (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℕ) i ≤ 6
    fin_cases i <;> decide
  | B _ | C _ | F4 | G2 => simp at hsl

/-- Every highest-root label of a simply-laced Dynkin type is strictly positive. -/
theorem adeHighestRootLabel_pos {t : DynkinType} (hsl : t.IsSimplyLaced)
    (i : Fin t.rank) : 0 < adeHighestRootLabel t i :=
  (adeHighestRootLabel_bounds hsl i).1

/-- Every highest-root label of a simply-laced Dynkin type is at most `6`. -/
theorem adeHighestRootLabel_le_six {t : DynkinType} (hsl : t.IsSimplyLaced)
    (i : Fin t.rank) : adeHighestRootLabel t i ≤ 6 :=
  (adeHighestRootLabel_bounds hsl i).2

/-- For every valid affine simply-laced Dynkin type `t`, adding `1` (the mark of the affine node)
to the sum of the highest-root labels of `t.toDynkinType` yields the Coxeter number of `t`. -/
theorem one_add_sum_adeHighestRootLabel_eq_coxeterNumber {t : AffineDynkinType}
    (ht : t.Valid) :
    1 + ∑ i : Fin t.toDynkinType.rank, adeHighestRootLabel t.toDynkinType i =
      t.coxeterNumber := by
  cases t with
  | A n =>
    rw [AffineDynkinType.toDynkinType_A, AffineDynkinType.coxeterNumber_A]
    change 1 + ∑ _i : Fin n, 1 = n + 1
    simp [Nat.add_comm]
  | D n =>
    simp only [AffineDynkinType.valid_D] at ht
    rw [AffineDynkinType.toDynkinType_D, AffineDynkinType.coxeterNumber_D]
    change 1 + ∑ i : Fin n, (if 1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 < n then 2 else 1) = 2 * n - 2
    have hsplit : ∀ i : Fin n,
        (if 1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 < n then 2 else 1) =
          1 + if 1 ≤ (i : ℕ) ∧ (i : ℕ) + 2 < n then 1 else 0 := fun i ↦ by
      split_ifs <;> rfl
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one,
      Fin.sum_univ_eq_sum_range (fun k ↦ if 1 ≤ k ∧ k + 2 < n then 1 else 0),
      Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.range n).filter (fun k ↦ 1 ≤ k ∧ k + 2 < n) =
        Finset.Icc 1 (n - 3) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  | E6 =>
    rw [AffineDynkinType.toDynkinType_E6, AffineDynkinType.coxeterNumber_E6]
    decide
  | E7 =>
    rw [AffineDynkinType.toDynkinType_E7, AffineDynkinType.coxeterNumber_E7]
    decide
  | E8 =>
    rw [AffineDynkinType.toDynkinType_E8, AffineDynkinType.coxeterNumber_E8]
    decide

/-- For every valid affine simply-laced Dynkin type `t`, `1` plus the sum of the highest-root
labels equals the sum of the affine null-vector marks `t.marks`. -/
theorem one_add_sum_adeHighestRootLabel_eq_sum_marks {t : AffineDynkinType} (ht : t.Valid) :
    (1 : ℤ) + ∑ i : Fin t.toDynkinType.rank, (adeHighestRootLabel t.toDynkinType i : ℤ) =
      ∑ j : Fin t.nodes, t.marks j := by
  rw [AffineDynkinType.sum_marks_eq_coxeterNumber ht,
    ← one_add_sum_adeHighestRootLabel_eq_coxeterNumber ht]
  push_cast
  rfl

/-- Exact Cartan-matrix action on the highest-root label vector for type `A n`:
it equals `2` when `n = 1`, and `1` at the two endpoints `0` and `n - 1` (and `0` elsewhere) when
`n ≥ 2`. -/
theorem cartanMatrix_A_mulVec_adeHighestRootLabel {n : ℕ} (i : Fin n) :
    ((DynkinType.A n).cartanMatrix *ᵥ fun j ↦ (adeHighestRootLabel (.A n) j : ℤ)) i =
      if n = 1 then 2 else if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then 1 else 0 := by
  rw [DynkinType.cartanMatrix_A]
  change (CartanMatrix.A n *ᵥ fun _ : Fin n ↦ (1 : ℤ)) i = _
  rw [Matrix.mulVec, dotProduct]
  have hentry : ∀ j : Fin n, CartanMatrix.A n i j * (1 : ℤ) =
      (if j = i then (2 : ℤ) else 0) +
      (if (j : ℕ) + 1 = (i : ℕ) then (-1 : ℤ) else 0) +
      (if (i : ℕ) + 1 = (j : ℕ) then (-1 : ℤ) else 0) := fun j ↦ by
    rw [mul_one, CartanMatrix.A, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      split_ifs <;> omega
  simp_rw [hentry, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, (if j = i then (2 : ℤ) else 0) = 2 := by simp
  have h2 : ∑ j : Fin n, (if (j : ℕ) + 1 = (i : ℕ) then (-1 : ℤ) else 0) =
      if (i : ℕ) = 0 then 0 else -1 := by
    by_cases hi0 : (i : ℕ) = 0
    · simp only [hi0, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right (by omega : ¬ ((j : ℕ) + 1 = 0))
    · simp only [hi0, ↓reduceIte]
      let p : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single p]
      · simp [p]; omega
      · intro j _ hjp
        have hne : ¬ ((j : ℕ) + 1 = (i : ℕ)) := fun h ↦ hjp (Fin.ext (by dsimp [p]; omega))
        simp [hne]
      · intro hp; exact absurd (Finset.mem_univ p) hp
  have h3 : ∑ j : Fin n, (if (i : ℕ) + 1 = (j : ℕ) then (-1 : ℤ) else 0) =
      if (i : ℕ) + 1 = n then 0 else -1 := by
    by_cases hin : (i : ℕ) + 1 = n
    · simp only [hin, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hj : (j : ℕ) < n := j.isLt
        exact ite_eq_right (by omega)
    · simp only [hin, ↓reduceIte]
      let s : Fin n := ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
      rw [Finset.sum_eq_single s]
      · dsimp [s]; simp
      · intro j _ hjs
        have hne : ¬ ((i : ℕ) + 1 = (j : ℕ)) := fun h ↦ hjs (Fin.ext (by dsimp [s]; omega))
        simp [hne]
      · intro hs; exact absurd (Finset.mem_univ s) hs
  rw [h1, h2, h3]
  have hi : (i : ℕ) < n := i.isLt
  split_ifs <;> omega

private lemma cartanMatrix_D_eq_neg_one {n : ℕ} (hn : 4 ≤ n) {i j : Fin n}
    (h : ((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) + 2 < n) ∨
         ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) + 2 < n) ∨
         ((i : ℕ) + 3 = n ∧ ((j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n)) ∨
         ((j : ℕ) + 3 = n ∧ ((i : ℕ) + 2 = n ∨ (i : ℕ) + 1 = n))) :
    CartanMatrix.D n i j = -1 := by
  have hij : i ≠ j := by rintro rfl; omega
  have hnot2 : ¬ n ≤ 2 := by omega
  rw [CartanMatrix.D, Matrix.of_apply]
  simp only [hij, hnot2, ↓reduceIte]
  rcases h with h1 | h2 | h3 | h4
  · rw [ite_eq_left h1]
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl

private lemma cartanMatrix_D_eq_zero {n : ℕ} (hn : 4 ≤ n) {i j : Fin n} (hij : i ≠ j)
    (h1 : ¬ ((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) + 2 < n))
    (h2 : ¬ ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) + 2 < n))
    (h3 : ¬ ((i : ℕ) + 3 = n ∧ ((j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n)))
    (h4 : ¬ ((j : ℕ) + 3 = n ∧ ((i : ℕ) + 2 = n ∨ (i : ℕ) + 1 = n))) :
    CartanMatrix.D n i j = 0 := by
  have hnot2 : ¬ n ≤ 2 := by omega
  rw [CartanMatrix.D, Matrix.of_apply]
  simp only [hij, hnot2, h1, h2, h3, h4, ↓reduceIte]

private lemma sum_cartanMatrix_D_mulVec_of_list {n : ℕ} (f : Fin n → ℤ) (i : Fin n)
    (l : List (Fin n)) (hl : l.Nodup) (hnot : i ∉ l)
    (hsupp : ∀ j : Fin n, j ≠ i → j ∉ l → CartanMatrix.D n i j = 0)
    (hadj : ∀ j ∈ l, CartanMatrix.D n i j = -1) :
    (CartanMatrix.D n *ᵥ f) i = 2 * f i - (l.map f).sum := by
  rw [Matrix.mulVec, dotProduct]
  let s : Finset (Fin n) := insert i l.toFinset
  have hsub : ∑ j : Fin n, CartanMatrix.D n i j * f j =
      ∑ j ∈ s, CartanMatrix.D n i j * f j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ s) fun j _ hjs ↦ ?_
    simp only [s, Finset.mem_insert, List.mem_toFinset, not_or] at hjs
    rw [hsupp j hjs.1 hjs.2, zero_mul]
  rw [hsub, Finset.sum_insert (by simp [hnot]), CartanMatrix.D_diag]
  have hrest : ∑ j ∈ l.toFinset, CartanMatrix.D n i j * f j = -(l.map f).sum := by
    rw [← List.sum_toFinset f hl, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [List.mem_toFinset] at hj
    rw [hadj j hj, neg_one_mul]
  rw [hrest]
  ring

/-- Exact Cartan-matrix action on the highest-root label vector for type `D n` (`n ≥ 4`):
it equals `1` at Bourbaki node `2` (index `1`) and `0` at every other node. -/
theorem cartanMatrix_D_mulVec_adeHighestRootLabel {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    ((DynkinType.D n).cartanMatrix *ᵥ fun j ↦ (adeHighestRootLabel (.D n) j : ℤ)) i =
      if (i : ℕ) = 1 then 1 else 0 := by
  rw [DynkinType.cartanMatrix_D]
  rcases eq_or_lt_of_le hn with rfl | hn5
  · fin_cases i <;> decide
  have hi : (i : ℕ) < n := i.isLt
  let f : Fin n → ℤ := fun j ↦ (adeHighestRootLabel (.D n) j : ℤ)
  change (CartanMatrix.D n *ᵥ f) i = _
  have hf : ∀ j : Fin n,
      f j = if 1 ≤ (j : ℕ) ∧ (j : ℕ) + 2 < n then 2 else 1 := fun j ↦ by
    dsimp only [f]
    rw [adeHighestRootLabel_D]
    split_ifs <;> rfl
  have hrole : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (2 ≤ (i : ℕ) ∧ (i : ℕ) + 4 ≤ n) ∨
      (i : ℕ) + 3 = n ∨ (i : ℕ) + 2 = n ∨ (i : ℕ) + 1 = n := by omega
  rcases hrole with h0 | h1 | hmid | hbr | hl1 | hl2
  · rw [sum_cartanMatrix_D_mulVec_of_list f i [⟨1, by omega⟩] (by simp)
      (by simp [Fin.ext_iff]; omega)
      (fun j hji hjl ↦ cartanMatrix_D_eq_zero hn hji.symm (by simp [Fin.ext_iff] at hjl; omega)
        (by omega) (by omega) (by omega))
      (fun j hj ↦ by
        simp only [List.mem_singleton] at hj; subst hj
        exact cartanMatrix_D_eq_neg_one hn (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf]
    split_ifs <;> omega
  · rw [sum_cartanMatrix_D_mulVec_of_list f i [⟨0, by omega⟩, ⟨2, by omega⟩]
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
      (fun j hji hjl ↦ cartanMatrix_D_eq_zero hn hji.symm
        (by simp [Fin.ext_iff] at hjl; omega) (by simp [Fin.ext_iff] at hjl; omega)
        (by omega) (by omega))
      (fun j hj ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact cartanMatrix_D_eq_neg_one hn (Or.inr (Or.inl ⟨by dsimp; omega, by omega⟩))
        · exact cartanMatrix_D_eq_neg_one hn (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf]
    split_ifs <;> omega
  · rw [sum_cartanMatrix_D_mulVec_of_list f i
      [⟨(i : ℕ) - 1, by omega⟩, ⟨(i : ℕ) + 1, by omega⟩]
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
      (fun j hji hjl ↦ cartanMatrix_D_eq_zero hn hji.symm
        (by simp [Fin.ext_iff] at hjl; omega) (by simp [Fin.ext_iff] at hjl; omega)
        (by omega) (by omega))
      (fun j hj ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · exact cartanMatrix_D_eq_neg_one hn (Or.inr (Or.inl ⟨by dsimp; omega, by omega⟩))
        · exact cartanMatrix_D_eq_neg_one hn (Or.inl ⟨rfl, by dsimp; omega⟩))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf]
    split_ifs <;> omega
  · rw [sum_cartanMatrix_D_mulVec_of_list f i
      [⟨n - 4, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩]
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (fun j hji hjl ↦ cartanMatrix_D_eq_zero hn hji.symm
        (by omega) (by simp [Fin.ext_iff] at hjl; omega)
        (by simp [Fin.ext_iff] at hjl; omega) (by omega))
      (fun j hj ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl
        · exact cartanMatrix_D_eq_neg_one hn (Or.inr (Or.inl ⟨by dsimp; omega, by omega⟩))
        · exact cartanMatrix_D_eq_neg_one hn
            (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by dsimp; omega)⟩)))
        · exact cartanMatrix_D_eq_neg_one hn
            (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by dsimp; omega)⟩))))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf]
    split_ifs <;> omega
  · rw [sum_cartanMatrix_D_mulVec_of_list f i [⟨n - 3, by omega⟩] (by simp)
      (by simp [Fin.ext_iff]; omega)
      (fun j hji hjl ↦ cartanMatrix_D_eq_zero hn hji.symm
        (by omega) (by omega) (by omega) (by simp [Fin.ext_iff] at hjl; omega))
      (fun j hj ↦ by
        simp only [List.mem_singleton] at hj; subst hj
        exact cartanMatrix_D_eq_neg_one hn
          (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, Or.inl (by omega)⟩))))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf]
    split_ifs <;> omega
  · rw [sum_cartanMatrix_D_mulVec_of_list f i [⟨n - 3, by omega⟩] (by simp)
      (by simp [Fin.ext_iff]; omega)
      (fun j hji hjl ↦ cartanMatrix_D_eq_zero hn hji.symm
        (by omega) (by omega) (by omega) (by simp [Fin.ext_iff] at hjl; omega))
      (fun j hj ↦ by
        simp only [List.mem_singleton] at hj; subst hj
        exact cartanMatrix_D_eq_neg_one hn
          (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, Or.inr (by omega)⟩))))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hf]
    split_ifs <;> omega

/-- Exact Cartan-matrix action on the highest-root label vector for type `E₆`:
it equals `1` at Bourbaki node `2` (index `1`) and `0` elsewhere. -/
theorem cartanMatrix_E6_mulVec_adeHighestRootLabel :
    (DynkinType.E6.cartanMatrix *ᵥ fun j ↦ (adeHighestRootLabel .E6 j : ℤ)) =
      ![0, 1, 0, 0, 0, 0] := by
  rw [DynkinType.cartanMatrix_E6]
  ext i
  fin_cases i <;> decide

/-- Exact Cartan-matrix action on the highest-root label vector for type `E₇`:
it equals `1` at Bourbaki node `1` (index `0`) and `0` elsewhere. -/
theorem cartanMatrix_E7_mulVec_adeHighestRootLabel :
    (DynkinType.E7.cartanMatrix *ᵥ fun j ↦ (adeHighestRootLabel .E7 j : ℤ)) =
      ![1, 0, 0, 0, 0, 0, 0] := by
  rw [DynkinType.cartanMatrix_E7]
  ext i
  fin_cases i <;> decide

/-- Exact Cartan-matrix action on the highest-root label vector for type `E₈`:
it equals `1` at Bourbaki node `8` (index `7`) and `0` elsewhere. -/
theorem cartanMatrix_E8_mulVec_adeHighestRootLabel :
    (DynkinType.E8.cartanMatrix *ᵥ fun j ↦ (adeHighestRootLabel .E8 j : ℤ)) =
      ![0, 0, 0, 0, 0, 0, 0, 1] := by
  rw [DynkinType.cartanMatrix_E8]
  ext i
  fin_cases i <;> decide

/-- Cartan-matrix dominance certificate for highest-root labels: for every valid simply-laced
Dynkin type `t` and every node `i`, the pairing `⟨θ, αᵢ^∨⟩` is nonnegative. -/
theorem cartanMatrix_mulVec_adeHighestRootLabel_nonneg {t : DynkinType} (ht : t.Valid)
    (hsl : t.IsSimplyLaced) (i : Fin t.rank) :
    0 ≤ (t.cartanMatrix *ᵥ fun j ↦ (adeHighestRootLabel t j : ℤ)) i := by
  cases t with
  | A n =>
    change Fin n at i
    rw [cartanMatrix_A_mulVec_adeHighestRootLabel i]
    split_ifs <;> norm_num
  | D n =>
    change Fin n at i
    rw [cartanMatrix_D_mulVec_adeHighestRootLabel (DynkinType.valid_D.mp ht) i]
    split_ifs <;> norm_num
  | E6 =>
    rw [cartanMatrix_E6_mulVec_adeHighestRootLabel]
    fin_cases i <;> decide
  | E7 =>
    rw [cartanMatrix_E7_mulVec_adeHighestRootLabel]
    fin_cases i <;> decide
  | E8 =>
    rw [cartanMatrix_E8_mulVec_adeHighestRootLabel]
    fin_cases i <;> decide
  | B _ | C _ | F4 | G2 => simp at hsl

/-- The six Katz–Morrison pairs `(Δ, v)` for Kollár lengths `ℓ = 1, …, 6` (indexed by
`k : Fin 6` with `ℓ = k + 1`):
`(A₁, 1)`, `(D₄, 2)`, `(E₆, 4)`, `(E₇, 4)`, `(E₈, 5)`, and `(E₈, 4)` in 1-based Bourbaki
numbering (indices `0, 1, 3, 3, 4, 3` in 0-based `Fin t.rank`). -/
def katzMorrisonPair : Fin 6 → (t : DynkinType) × Fin t.rank
  | ⟨0, _⟩ => ⟨.A 1, ⟨0, by decide⟩⟩
  | ⟨1, _⟩ => ⟨.D 4, ⟨1, by decide⟩⟩
  | ⟨2, _⟩ => ⟨.E6, ⟨3, by decide⟩⟩
  | ⟨3, _⟩ => ⟨.E7, ⟨3, by decide⟩⟩
  | ⟨4, _⟩ => ⟨.E8, ⟨4, by decide⟩⟩
  | ⟨5, _⟩ => ⟨.E8, ⟨3, by decide⟩⟩

/-- Definitional unfolding of `katzMorrisonPair`. -/
theorem katzMorrisonPair_def (k : Fin 6) :
    katzMorrisonPair k =
      match k with
      | ⟨0, _⟩ => ⟨.A 1, ⟨0, by decide⟩⟩
      | ⟨1, _⟩ => ⟨.D 4, ⟨1, by decide⟩⟩
      | ⟨2, _⟩ => ⟨.E6, ⟨3, by decide⟩⟩
      | ⟨3, _⟩ => ⟨.E7, ⟨3, by decide⟩⟩
      | ⟨4, _⟩ => ⟨.E8, ⟨4, by decide⟩⟩
      | ⟨5, _⟩ => ⟨.E8, ⟨3, by decide⟩⟩ := by
  fin_cases k <;> rfl

/-- The length-1 Katz–Morrison pair is `(A₁, 0)`. -/
@[simp] theorem katzMorrisonPair_zero :
    katzMorrisonPair 0 = ⟨.A 1, ⟨0, by decide⟩⟩ := (rfl)

/-- The length-2 Katz–Morrison pair is `(D₄, 1)`. -/
@[simp] theorem katzMorrisonPair_one :
    katzMorrisonPair 1 = ⟨.D 4, ⟨1, by decide⟩⟩ := (rfl)

/-- The length-3 Katz–Morrison pair is `(E₆, 3)`. -/
@[simp] theorem katzMorrisonPair_two :
    katzMorrisonPair 2 = ⟨.E6, ⟨3, by decide⟩⟩ := (rfl)

/-- The length-4 Katz–Morrison pair is `(E₇, 3)`. -/
@[simp] theorem katzMorrisonPair_three :
    katzMorrisonPair 3 = ⟨.E7, ⟨3, by decide⟩⟩ := (rfl)

/-- The length-5 Katz–Morrison pair is `(E₈, 4)`. -/
@[simp] theorem katzMorrisonPair_four :
    katzMorrisonPair 4 = ⟨.E8, ⟨4, by decide⟩⟩ := (rfl)

/-- The length-6 Katz–Morrison pair is `(E₈, 3)`. -/
@[simp] theorem katzMorrisonPair_five :
    katzMorrisonPair 5 = ⟨.E8, ⟨3, by decide⟩⟩ := (rfl)

/-- Every Katz–Morrison pair has a valid Dynkin type. -/
theorem katzMorrisonPair_valid (k : Fin 6) : (katzMorrisonPair k).1.Valid := by
  fin_cases k <;> simp

/-- Every Katz–Morrison pair has a simply-laced (ADE) Dynkin type. -/
theorem katzMorrisonPair_isSimplyLaced (k : Fin 6) : (katzMorrisonPair k).1.IsSimplyLaced := by
  fin_cases k <;> simp

/-- The `k`-th Katz–Morrison pair (`k : Fin 6`) has highest-root label `k + 1`. -/
theorem adeHighestRootLabel_katzMorrisonPair (k : Fin 6) :
    adeHighestRootLabel (katzMorrisonPair k).1 (katzMorrisonPair k).2 = k.1 + 1 := by
  fin_cases k <;> decide

/-- The six Katz–Morrison pairs are pairwise distinct. -/
theorem katzMorrisonPair_injective : Function.Injective katzMorrisonPair := by
  intro a b hab
  have hlen : (a : ℕ) + 1 = (b : ℕ) + 1 := by
    rw [← adeHighestRootLabel_katzMorrisonPair a, ← adeHighestRootLabel_katzMorrisonPair b, hab]
  exact Fin.ext (by omega)

/-- The preprojective algebra of every orientation of the Dynkin diagram of any standard Dynkin
type is finite-dimensional over every field `K`. -/
theorem finiteDimensional_preprojectiveAlgebra_ade (K : Type*) [Field K] (t : DynkinType)
    (o : DoubledQuiver.Orientation (diagramGraph t.cartanMatrix)) :
    FiniteDimensional K
      (preprojectiveAlgebra K (DoubledQuiver.OrientedQuiver (diagramGraph t.cartanMatrix) o)) :=
  finiteDimensional_preprojectiveAlgebra_of_iso K (t := t) SimpleGraph.Iso.refl o

/-- Every Katz–Morrison pair gives rise to a finite-dimensional ADE preprojective algebra over any
field `K`. -/
theorem finiteDimensional_preprojectiveAlgebra_katzMorrison (K : Type*) [Field K] (k : Fin 6)
    (o : DoubledQuiver.Orientation (diagramGraph (katzMorrisonPair k).1.cartanMatrix)) :
    FiniteDimensional K
      (preprojectiveAlgebra K
        (DoubledQuiver.OrientedQuiver (diagramGraph (katzMorrisonPair k).1.cartanMatrix) o)) :=
  finiteDimensional_preprojectiveAlgebra_ade K (katzMorrisonPair k).1 o

/-- Non-vacuity and negative witnesses for `adeHighestRootLabel`: non-simply-laced types fail
`IsSimplyLaced` and degenerate types fail `Valid`, while `E₈` attains the maximum label `6`. -/
theorem adeHighestRootLabel_witnesses :
    (DynkinType.E8.Valid ∧ DynkinType.E8.IsSimplyLaced ∧
      adeHighestRootLabel .E8 ⟨3, by decide⟩ = 6) ∧
    (¬ (DynkinType.B 2).IsSimplyLaced ∧ ¬ (DynkinType.D 3).Valid) := by
  refine ⟨⟨by simp, by simp, by decide⟩, ⟨by simp, by simp⟩⟩

end ADEDynkin

/-! ### Part 2: Proper Transform of Weil Divisors along a Birational Contraction -/

section ProperTransform

universe u

variable {X Y : Scheme.{u}}
  [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
  [IsIntegral Y] [IsNormalScheme Y] [IsLocallyNoetherian Y] [Y.IsSeparated]

/-- Proper transform (birational pushforward) `SchemeWeilDivisor X →+ SchemeWeilDivisor Y`
along a birational contraction `φ : X ⤏ Y`, induced by pulling back coefficients along the
injective strict-transform map `hφ.codimOneMap : Y⁽¹⁾ → X⁽¹⁾`. -/
noncomputable def properTransform (φ : X ⤏ Y) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) :
    SchemeWeilDivisor X →+ SchemeWeilDivisor Y :=
  WeilDivisor.pullback hφ.codimOneMap_injective

/-- Definitional unfolding of `properTransform`. -/
theorem properTransform_def (φ : X ⤏ Y) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) :
    properTransform φ hφ = WeilDivisor.pullback hφ.codimOneMap_injective := (rfl)

/-- Coefficient of the proper transform `properTransform φ hφ D` at `y : CodimensionOnePoint Y`. -/
@[simp, grind =]
theorem properTransform_apply (φ : X ⤏ Y) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) (D : SchemeWeilDivisor X)
    (y : CodimensionOnePoint Y) :
    WeilDivisor.coeff (properTransform φ hφ D) y = WeilDivisor.coeff D (hφ.codimOneMap y) :=
  WeilDivisor.coeff_pullback hφ.codimOneMap_injective D y

/-- Proper transform sends `0` to `0`. -/
@[simp]
theorem properTransform_zero (φ : X ⤏ Y) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) :
    properTransform φ hφ 0 = 0 :=
  map_zero _

/-- Proper transform preserves addition of Weil divisors. -/
@[simp]
theorem properTransform_add (φ : X ⤏ Y) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) (D₁ D₂ : SchemeWeilDivisor X) :
    properTransform φ hφ (D₁ + D₂) = properTransform φ hφ D₁ + properTransform φ hφ D₂ :=
  map_add _ D₁ D₂

/-- Proper transform preserves negation of Weil divisors. -/
@[simp]
theorem properTransform_neg (φ : X ⤏ Y) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) (D : SchemeWeilDivisor X) :
    properTransform φ hφ (-D) = -properTransform φ hφ D :=
  map_neg _ D

/-- Passing from `SchemeWeilDivisor` to `SchemeRealWeilDivisor` intertwines `properTransform`
with `SchemeRealWeilDivisor.birationalPushforward`. -/
@[simp]
theorem toRealWeilDivisor_properTransform (φ : X ⤏ Y) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) (D : SchemeWeilDivisor X) :
    WeilDivisor.toRealWeilDivisor (properTransform φ hφ D) =
      SchemeRealWeilDivisor.birationalPushforward φ hφ (WeilDivisor.toRealWeilDivisor D) := by
  ext y
  rw [WeilDivisor.toRealWeilDivisor_apply, SchemeRealWeilDivisor.birationalPushforward_apply,
    WeilDivisor.toRealWeilDivisor_apply]
  exact congrArg (Int.cast : ℤ → ℝ) (properTransform_apply φ hφ D y)

/-- Proper transform along the identity birational contraction is the identity on Weil divisors. -/
@[simp]
theorem properTransform_id {Z : Scheme.{u}} [IsIntegral Z] [IsNormalScheme Z]
    [IsLocallyNoetherian Z] [Z.IsSeparated] (D : SchemeWeilDivisor Z) :
    properTransform (Scheme.RationalMap.id Z) (Scheme.RationalMap.IsBirationalContraction.id Z) D =
      D := by
  refine WeilDivisor.ext fun y ↦ ?_
  rw [properTransform_apply, Scheme.RationalMap.IsBirationalContraction.codimOneMap_id]

/-- `properTransform φ hφ` is independent of the choice of witness
`hφ : Scheme.RationalMap.IsBirationalContraction φ` (assuming `Y` is separated). -/
theorem properTransform_congr (φ : X ⤏ Y) [φ.IsBirational]
    (hφ₁ hφ₂ : Scheme.RationalMap.IsBirationalContraction φ) :
    properTransform φ hφ₁ = properTransform φ hφ₂ :=
  rfl

end ProperTransform

/-! ### Part 3: Threefold Flopping Contractions, Flops, and Reid's General Elephant -/

section FlopsAndElephant

universe u

section FloppingDefs

variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] {X : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
  [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- A morphism `f : X ⟶ Spec (.of R)` over a field `k` together with a Weil divisor `K_X` is a
**threefold flopping contraction** if `X` is smooth of dimension `3` over `k`, `f` is a projective
small contraction over `k`, `K_X` is canonical and relatively `f`-numerically trivial (crepant),
and `R` is a Noetherian Iwanaga–Gorenstein `k`-algebra admitting a maximal ideal `m` such that `R`
is regular local at every prime `p ≠ m` (isolated singularity at `m`; this uses an algebraic
isolated-singularity ring `R` rather than its `m`-adic completion so `Spec R` remains compatible
with `LocallyOfFiniteType` and `IsCanonicalDivisor k` over `k`). -/
def IsThreefoldFloppingContraction (f : X ⟶ Spec (.of R)) (K_X : SchemeWeilDivisor X) : Prop :=
  let _ : (Spec (.of R)).Over (Spec (.of k)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap k R))⟩
  let _ : X.Over (Spec (.of R)) := ⟨f⟩
  Smooth (X ↘ Spec (.of k)) ∧
    f.IsOver (Spec (.of k)) ∧
    X.IsProjectiveOver R ∧
    IsSmallContraction f ∧
    K_X.IsCanonicalDivisor k ∧
    SchemeRealWeilDivisor.IsRelRNumericallyTrivial f (WeilDivisor.toRealWeilDivisor K_X) ∧
    topologicalKrullDim X = 3 ∧
    IsNoetherianRing R ∧
    TauCeti.IsIwanagaGorenstein R ∧
    ∃ m : Ideal R, m.IsMaximal ∧
      ∀ p : PrimeSpectrum R, p.asIdeal ≠ m →
        IsRegularLocalRing (Localization.AtPrime p.asIdeal)

/-- Definitional unfolding of `IsThreefoldFloppingContraction`. -/
theorem isThreefoldFloppingContraction_def (f : X ⟶ Spec (.of R)) (K_X : SchemeWeilDivisor X) :
    IsThreefoldFloppingContraction k f K_X =
      (let _ : (Spec (.of R)).Over (Spec (.of k)) :=
        ⟨Spec.map (CommRingCat.ofHom (algebraMap k R))⟩
      let _ : X.Over (Spec (.of R)) := ⟨f⟩
      Smooth (X ↘ Spec (.of k)) ∧
        f.IsOver (Spec (.of k)) ∧
        X.IsProjectiveOver R ∧
        IsSmallContraction f ∧
        K_X.IsCanonicalDivisor k ∧
        SchemeRealWeilDivisor.IsRelRNumericallyTrivial f (WeilDivisor.toRealWeilDivisor K_X) ∧
        topologicalKrullDim X = 3 ∧
        IsNoetherianRing R ∧
        TauCeti.IsIwanagaGorenstein R ∧
        ∃ m : Ideal R, m.IsMaximal ∧
          ∀ p : PrimeSpectrum R, p.asIdeal ≠ m →
            IsRegularLocalRing (Localization.AtPrime p.asIdeal)) := (rfl)

/-- Characterization of `IsThreefoldFloppingContraction`. -/
@[grind =] theorem isThreefoldFloppingContraction_iff
    (f : X ⟶ Spec (.of R)) (K_X : SchemeWeilDivisor X) :
    IsThreefoldFloppingContraction k f K_X ↔
      (let _ : (Spec (.of R)).Over (Spec (.of k)) :=
        ⟨Spec.map (CommRingCat.ofHom (algebraMap k R))⟩
      let _ : X.Over (Spec (.of R)) := ⟨f⟩
      Smooth (X ↘ Spec (.of k)) ∧
        f.IsOver (Spec (.of k)) ∧
        X.IsProjectiveOver R ∧
        IsSmallContraction f ∧
        K_X.IsCanonicalDivisor k ∧
        SchemeRealWeilDivisor.IsRelRNumericallyTrivial f (WeilDivisor.toRealWeilDivisor K_X) ∧
        topologicalKrullDim X = 3 ∧
        IsNoetherianRing R ∧
        TauCeti.IsIwanagaGorenstein R ∧
        ∃ m : Ideal R, m.IsMaximal ∧
          ∀ p : PrimeSpectrum R, p.asIdeal ≠ m →
            IsRegularLocalRing (Localization.AtPrime p.asIdeal)) := (Iff.rfl)

/-- A **single-curve threefold flopping contraction** is a threefold flopping contraction whose
exceptional locus is irreducible of topological Krull dimension `1`. -/
def IsSingleCurveFloppingContraction (f : X ⟶ Spec (.of R)) (K_X : SchemeWeilDivisor X) : Prop :=
  IsThreefoldFloppingContraction k f K_X ∧
    IsIrreducible f.exceptionalLocus ∧
    topologicalKrullDim f.exceptionalLocus = 1

/-- Definitional unfolding of `IsSingleCurveFloppingContraction`. -/
theorem isSingleCurveFloppingContraction_def
    (f : X ⟶ Spec (.of R)) (K_X : SchemeWeilDivisor X) :
    IsSingleCurveFloppingContraction k f K_X =
      (IsThreefoldFloppingContraction k f K_X ∧
        IsIrreducible f.exceptionalLocus ∧
        topologicalKrullDim f.exceptionalLocus = 1) := (rfl)

/-- Characterization of `IsSingleCurveFloppingContraction`. -/
@[grind =] theorem isSingleCurveFloppingContraction_iff
    (f : X ⟶ Spec (.of R)) (K_X : SchemeWeilDivisor X) :
    IsSingleCurveFloppingContraction k f K_X ↔
      IsThreefoldFloppingContraction k f K_X ∧
        IsIrreducible f.exceptionalLocus ∧
        topologicalKrullDim f.exceptionalLocus = 1 := (Iff.rfl)

variable {k}

/-- A threefold flopping contraction has smooth source over `k`. -/
theorem IsThreefoldFloppingContraction.smooth
    {f : X ⟶ Spec (.of R)} {K_X : SchemeWeilDivisor X}
    (h : IsThreefoldFloppingContraction k f K_X) : Smooth (X ↘ Spec (.of k)) := h.1

/-- A threefold flopping contraction is a small contraction. -/
theorem IsThreefoldFloppingContraction.isSmallContraction
    {f : X ⟶ Spec (.of R)} {K_X : SchemeWeilDivisor X}
    (h : IsThreefoldFloppingContraction k f K_X) : IsSmallContraction f := h.2.2.2.1

/-- A threefold flopping contraction has topological Krull dimension `3`. -/
theorem IsThreefoldFloppingContraction.topologicalKrullDim_eq_three
    {f : X ⟶ Spec (.of R)} {K_X : SchemeWeilDivisor X}
    (h : IsThreefoldFloppingContraction k f K_X) : topologicalKrullDim X = 3 :=
  h.2.2.2.2.2.2.1

/-- The base ring of a threefold flopping contraction is Iwanaga–Gorenstein. -/
theorem IsThreefoldFloppingContraction.isIwanagaGorenstein
    {f : X ⟶ Spec (.of R)} {K_X : SchemeWeilDivisor X}
    (h : IsThreefoldFloppingContraction k f K_X) : TauCeti.IsIwanagaGorenstein R :=
  h.2.2.2.2.2.2.2.2.1

end FloppingDefs

section ThreefoldFlopDefs

variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
  {X XPlus : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over XPlus (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [IsIntegral XPlus] [IsNormalScheme XPlus] [IsNoetherian XPlus]
  [LocallyOfFiniteType (XPlus ↘ Spec (.of k))] [XPlus.IsSeparated]

/-- A birational rational map `φ : X ⤏ XPlus` over `Spec (.of R)` is a **threefold flop**
connecting `f : X ⟶ Spec (.of R)` and `fPlus : XPlus ⟶ Spec (.of R)` if both `f` and `fPlus`
are threefold flopping contractions, `φ` induces a bijection on codimension-one points
(isomorphism in codimension `1`), and for every Cartier divisor `D` on `X` with `-D` relatively
`f`-nef, `properTransform φ hφ D.toWeilDivisor` is `ℚ`-Cartier and relatively `fPlus`-nef. -/
def IsThreefoldFlop (f : X ⟶ Spec (.of R)) (fPlus : XPlus ⟶ Spec (.of R))
    (K_X : SchemeWeilDivisor X) (K_XPlus : SchemeWeilDivisor XPlus)
    (φ : X ⤏ XPlus) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) : Prop :=
  IsThreefoldFloppingContraction k f K_X ∧
    IsThreefoldFloppingContraction k fPlus K_XPlus ∧
    φ.IsOver f fPlus ∧
    Function.Bijective hφ.codimOneMap ∧
    ∀ D : Scheme.CartierDivisor X,
      SchemeRealWeilDivisor.IsRelRNef f (-WeilDivisor.toRealWeilDivisor D.toWeilDivisor) →
        (∃ (m : ℕ) (C : Scheme.CartierDivisor XPlus),
          0 < m ∧ (m : ℤ) • properTransform φ hφ D.toWeilDivisor = C.toWeilDivisor) ∧
        SchemeRealWeilDivisor.IsRelRNef fPlus
          (WeilDivisor.toRealWeilDivisor (properTransform φ hφ D.toWeilDivisor))

/-- Definitional unfolding of `IsThreefoldFlop`. -/
theorem isThreefoldFlop_def (f : X ⟶ Spec (.of R)) (fPlus : XPlus ⟶ Spec (.of R))
    (K_X : SchemeWeilDivisor X) (K_XPlus : SchemeWeilDivisor XPlus)
    (φ : X ⤏ XPlus) [φ.IsBirational]
    (hφ : Scheme.RationalMap.IsBirationalContraction φ) :
    IsThreefoldFlop k f fPlus K_X K_XPlus φ hφ =
      (IsThreefoldFloppingContraction k f K_X ∧
        IsThreefoldFloppingContraction k fPlus K_XPlus ∧
        φ.IsOver f fPlus ∧
        Function.Bijective hφ.codimOneMap ∧
        ∀ D : Scheme.CartierDivisor X,
          SchemeRealWeilDivisor.IsRelRNef f (-WeilDivisor.toRealWeilDivisor D.toWeilDivisor) →
            (∃ (m : ℕ) (C : Scheme.CartierDivisor XPlus),
              0 < m ∧ (m : ℤ) • properTransform φ hφ D.toWeilDivisor = C.toWeilDivisor) ∧
            SchemeRealWeilDivisor.IsRelRNef fPlus
              (WeilDivisor.toRealWeilDivisor (properTransform φ hφ D.toWeilDivisor))) := (rfl)

/-- Characterization of `IsThreefoldFlop`. -/
@[grind =] theorem isThreefoldFlop_iff
    {f : X ⟶ Spec (.of R)} {fPlus : XPlus ⟶ Spec (.of R)}
    {K_X : SchemeWeilDivisor X} {K_XPlus : SchemeWeilDivisor XPlus}
    {φ : X ⤏ XPlus} [φ.IsBirational]
    {hφ : Scheme.RationalMap.IsBirationalContraction φ} :
    IsThreefoldFlop k f fPlus K_X K_XPlus φ hφ ↔
      IsThreefoldFloppingContraction k f K_X ∧
        IsThreefoldFloppingContraction k fPlus K_XPlus ∧
        φ.IsOver f fPlus ∧
        Function.Bijective hφ.codimOneMap ∧
        ∀ D : Scheme.CartierDivisor X,
          SchemeRealWeilDivisor.IsRelRNef f (-WeilDivisor.toRealWeilDivisor D.toWeilDivisor) →
            (∃ (m : ℕ) (C : Scheme.CartierDivisor XPlus),
              0 < m ∧ (m : ℤ) • properTransform φ hφ D.toWeilDivisor = C.toWeilDivisor) ∧
            SchemeRealWeilDivisor.IsRelRNef fPlus
              (WeilDivisor.toRealWeilDivisor (properTransform φ hφ D.toWeilDivisor)) := (Iff.rfl)

variable {k}
  {f : X ⟶ Spec (.of R)} {fPlus : XPlus ⟶ Spec (.of R)}
  {K_X : SchemeWeilDivisor X} {K_XPlus : SchemeWeilDivisor XPlus}
  {φ : X ⤏ XPlus} [φ.IsBirational]
  {hφ : Scheme.RationalMap.IsBirationalContraction φ}

/-- Under a threefold flop, the proper transform of a Cartier divisor `D` with `-D` relatively
`f`-nef is `ℚ`-Cartier. -/
theorem IsThreefoldFlop.isQCartier_properTransform
    (hflop : IsThreefoldFlop k f fPlus K_X K_XPlus φ hφ) {D : Scheme.CartierDivisor X}
    (hD : SchemeRealWeilDivisor.IsRelRNef f (-WeilDivisor.toRealWeilDivisor D.toWeilDivisor)) :
    SchemeRatWeilDivisor.IsQCartier
      (WeilDivisor.toRatWeilDivisor (properTransform φ hφ D.toWeilDivisor)) := by
  obtain ⟨m, C, hm, hC⟩ := (hflop.2.2.2.2 D hD).1
  refine SchemeRatWeilDivisor.isQCartier_iff.mpr ⟨((m : ℚ)⁻¹) ⊗ₜ[ℤ] C, ?_⟩
  rw [Scheme.RatCartierDivisor.toSchemeRatWeilDivisor_tmul, ← hC, map_zsmul,
    ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, inv_mul_cancel₀ (by positivity),
    one_smul]

/-- Under a threefold flop, the proper transform of a Cartier divisor `D` with `-D` relatively
`f`-nef is relatively `fPlus`-nef. -/
theorem IsThreefoldFlop.isRelRNef_properTransform
    (hflop : IsThreefoldFlop k f fPlus K_X K_XPlus φ hφ) {D : Scheme.CartierDivisor X}
    (hD : SchemeRealWeilDivisor.IsRelRNef f (-WeilDivisor.toRealWeilDivisor D.toWeilDivisor)) :
    SchemeRealWeilDivisor.IsRelRNef fPlus
      (WeilDivisor.toRealWeilDivisor (properTransform φ hφ D.toWeilDivisor)) :=
  (hflop.2.2.2.2 D hD).2

/-- Sign-reversal invariance on numerically trivial Cartier divisors along a threefold flop: if `D`
is relatively `f`-numerically trivial, then `properTransform φ hφ D.toWeilDivisor` is relatively
`fPlus`-numerically trivial. -/
theorem IsThreefoldFlop.isRelRNumericallyTrivial
    (hflop : IsThreefoldFlop k f fPlus K_X K_XPlus φ hφ) {D : Scheme.CartierDivisor X}
    (hD : SchemeRealWeilDivisor.IsRelRNumericallyTrivial f
      (WeilDivisor.toRealWeilDivisor D.toWeilDivisor)) :
    SchemeRealWeilDivisor.IsRelRNumericallyTrivial fPlus
      (WeilDivisor.toRealWeilDivisor (properTransform φ hφ D.toWeilDivisor)) := by
  have hpos : SchemeRealWeilDivisor.IsRelRNef fPlus
      (WeilDivisor.toRealWeilDivisor (properTransform φ hφ D.toWeilDivisor)) :=
    (hflop.2.2.2.2 D hD.2).2
  have hneg_eq : (-D).toWeilDivisor = -D.toWeilDivisor := by
    rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_neg,
      Scheme.CartierDivisor.toWeilDivisorHom_apply]
  have hnegD : SchemeRealWeilDivisor.IsRelRNef f
      (-WeilDivisor.toRealWeilDivisor (-D).toWeilDivisor) := by
    rw [hneg_eq, map_neg, neg_neg]
    exact hD.1
  have hneg : SchemeRealWeilDivisor.IsRelRNef fPlus
      (-WeilDivisor.toRealWeilDivisor (properTransform φ hφ D.toWeilDivisor)) := by
    have h := (hflop.2.2.2.2 (-D) hnegD).2
    rwa [hneg_eq, properTransform_neg, map_neg] at h
  exact ⟨hpos, hneg⟩

end ThreefoldFlopDefs

/-- Negative witness on `Spec k`: over any field `k`, `𝟙 (Spec k)` is not a threefold flopping
contraction (it has empty exceptional locus and topological Krull dimension `0 ≠ 3`). -/
theorem not_isThreefoldFloppingContraction_id_spec (k : Type u) [Field k]
    (K : SchemeWeilDivisor (Spec (.of k))) :
    ¬ IsThreefoldFloppingContraction k (𝟙 (Spec (.of k))) K := by
  intro h
  have hs := h.isSmallContraction.hasSmallExceptionalLocus.1
  rw [Scheme.Hom.exceptionalLocus_eq_empty_of_isIso (𝟙 (Spec (.of k)))] at hs
  exact hs.ne_empty rfl

/-- Negative witness on `Spec k`: `𝟙 (Spec k)` does not satisfy `IsThreefoldFlop`. -/
theorem not_isThreefoldFlop_id_spec (k : Type u) [Field k]
    (K : SchemeWeilDivisor (Spec (.of k))) :
    ¬ IsThreefoldFlop k (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k))) K K
      (Scheme.RationalMap.id _) (Scheme.RationalMap.IsBirationalContraction.id _) :=
  fun h ↦ not_isThreefoldFloppingContraction_id_spec k K h.1

/-- Negative witness on `ℙ¹_ℚ`: `ℙ¹_ℚ → Spec ℚ` is not a threefold flopping contraction. -/
theorem not_isThreefoldFloppingContraction_projectiveLine
    (K : SchemeWeilDivisor (projectiveLine ℚ)) :
    ¬ IsThreefoldFloppingContraction ℚ (projectiveLine ℚ ↘ Spec (.of ℚ)) K := fun h ↦
  h.isSmallContraction.not_isFiberContraction (projectiveLine.instIsFiberContractionOverField ℚ)

/-- Negative witness on `ℙ¹_ℚ`: `ℙ¹_ℚ → Spec ℚ` does not satisfy `IsThreefoldFlop`. -/
theorem not_isThreefoldFlop_projectiveLine_id (K : SchemeWeilDivisor (projectiveLine ℚ)) :
    ¬ IsThreefoldFlop ℚ (projectiveLine ℚ ↘ Spec (.of ℚ))
      (projectiveLine ℚ ↘ Spec (.of ℚ)) K K
      (Scheme.RationalMap.id _) (Scheme.RationalMap.IsBirationalContraction.id _) :=
  fun h ↦ not_isThreefoldFloppingContraction_projectiveLine K h.1

/-! #### Reid's General Elephant Base-Change Square -/

section ReidGeneralElephant

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- **Reid's general elephant**: `X ×_{Spec R} Spec (R ⧸ (g))` along `g ∈ R`. -/
noncomputable def reidGeneralElephant (f : X ⟶ Spec (.of R)) (g : R) : Scheme.{u} :=
  Limits.pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g}))))

/-- Definitional unfolding of `reidGeneralElephant`. -/
theorem reidGeneralElephant_def (f : X ⟶ Spec (.of R)) (g : R) :
    reidGeneralElephant f g = Limits.pullback f
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))) := (rfl)

/-- Canonical morphism `reidGeneralElephant f g ⟶ X`. -/
noncomputable def reidGeneralElephantMap (f : X ⟶ Spec (.of R)) (g : R) :
    reidGeneralElephant f g ⟶ X :=
  Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g}))))

/-- Base-changed slice morphism `reidGeneralElephant f g ⟶ Spec (R ⧸ (g))`. -/
noncomputable def reidGeneralElephantSlice (f : X ⟶ Spec (.of R)) (g : R) :
    reidGeneralElephant f g ⟶ Spec (.of (R ⧸ Ideal.span {g})) :=
  Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g}))))

/-- Commutativity of Reid's general elephant base-change square. -/
theorem reidGeneralElephant_condition (f : X ⟶ Spec (.of R)) (g : R) :
    reidGeneralElephantMap f g ≫ f = reidGeneralElephantSlice f g ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g}))) :=
  Limits.pullback.condition

/-- Reid's general elephant forms a categorical pullback square in `Scheme`. -/
theorem reidGeneralElephant_isPullback (f : X ⟶ Spec (.of R)) (g : R) :
    IsPullback (reidGeneralElephantMap f g) (reidGeneralElephantSlice f g)
      f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))) :=
  IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g}))))

/-- Universal-property lift into Reid's general elephant `reidGeneralElephant f g`. -/
noncomputable def reidGeneralElephantLift (f : X ⟶ Spec (.of R)) (g : R)
    {W : Scheme.{u}} (a : W ⟶ X) (b : W ⟶ Spec (.of (R ⧸ Ideal.span {g})))
    (hab : a ≫ f = b ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))) :
    W ⟶ reidGeneralElephant f g := Limits.pullback.lift a b hab

/-- Composing the universal lift with `reidGeneralElephantMap` recovers `a`. -/
@[simp] theorem reidGeneralElephantLift_fst (f : X ⟶ Spec (.of R)) (g : R)
    {W : Scheme.{u}} (a : W ⟶ X) (b : W ⟶ Spec (.of (R ⧸ Ideal.span {g})))
    (hab : a ≫ f = b ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))) :
    reidGeneralElephantLift f g a b hab ≫ reidGeneralElephantMap f g = a :=
  Limits.pullback.lift_fst a b hab

/-- Composing the universal lift with `reidGeneralElephantSlice` recovers `b`. -/
@[simp] theorem reidGeneralElephantLift_snd (f : X ⟶ Spec (.of R)) (g : R)
    {W : Scheme.{u}} (a : W ⟶ X) (b : W ⟶ Spec (.of (R ⧸ Ideal.span {g})))
    (hab : a ≫ f = b ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))) :
    reidGeneralElephantLift f g a b hab ≫ reidGeneralElephantSlice f g = b :=
  Limits.pullback.lift_snd a b hab

/-- Uniqueness part of the universal property of Reid's general elephant. -/
theorem reidGeneralElephant_hom_ext (f : X ⟶ Spec (.of R)) (g : R)
    {W : Scheme.{u}} {h₁ h₂ : W ⟶ reidGeneralElephant f g}
    (hfst : h₁ ≫ reidGeneralElephantMap f g = h₂ ≫ reidGeneralElephantMap f g)
    (hsnd : h₁ ≫ reidGeneralElephantSlice f g = h₂ ≫ reidGeneralElephantSlice f g) :
    h₁ = h₂ := Limits.pullback.hom_ext hfst hsnd

/-- `reidGeneralElephantMap f g : reidGeneralElephant f g ⟶ X` is a closed immersion. -/
theorem isClosedImmersion_reidGeneralElephantMap (f : X ⟶ Spec (.of R)) (g : R) :
    IsClosedImmersion (reidGeneralElephantMap f g) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  change IsClosedImmersion (Limits.pullback.fst f _); exact inferInstance

end ReidGeneralElephant
end FlopsAndElephant

/-! ### Part 4: Toda's Dimension Formula -/

section TodaDimension

/-- **Toda's dimension formula** for a single-curve flop with Kollár length `ℓ` and
Gopakumar–Vafa invariants `n : ℕ → ℕ`: `n 1 + ∑ i ∈ Icc 2 ℓ, n i · i²`. -/
def todaDimension (n : ℕ → ℕ) (ℓ : ℕ) : ℕ := n 1 + ∑ i ∈ Finset.Icc 2 ℓ, n i * i ^ 2

/-- Definitional unfolding of `todaDimension`. -/
theorem todaDimension_def (n : ℕ → ℕ) (ℓ : ℕ) :
    todaDimension n ℓ = n 1 + ∑ i ∈ Finset.Icc 2 ℓ, n i * i ^ 2 := (rfl)

/-- For `1 ≤ ℓ`, Toda's dimension formula combines into a single sum over `i ∈ Icc 1 ℓ`. -/
theorem todaDimension_eq_sum_Icc_one {n : ℕ → ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    todaDimension n ℓ = ∑ i ∈ Finset.Icc 1 ℓ, n i * i ^ 2 := by
  rw [todaDimension_def, ← Finset.insert_Icc_add_one_left_eq_Icc hℓ, Finset.sum_insert (by simp)]
  simp

/-- If `∀ i ∈ Icc 1 ℓ, 0 < n i`, then `∑ i ∈ Icc 1 ℓ, i² ≤ todaDimension n ℓ`. -/
theorem sum_sq_le_todaDimension {n : ℕ → ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hpos : ∀ i ∈ Finset.Icc 1 ℓ, 0 < n i) :
    ∑ i ∈ Finset.Icc 1 ℓ, i ^ 2 ≤ todaDimension n ℓ := by
  rw [todaDimension_eq_sum_Icc_one hℓ]
  exact Finset.sum_le_sum fun i hi ↦ Nat.le_mul_of_pos_left (i ^ 2) (hpos i hi)

/-- Specialization of Toda's dimension formula to Kollár length `ℓ = 1`. -/
@[simp] theorem todaDimension_length_one (n : ℕ → ℕ) : todaDimension n 1 = n 1 := by
  simp [todaDimension_def]

/-- Specialization of Toda's dimension formula to Kollár length `ℓ = 2`. -/
theorem todaDimension_length_two (n : ℕ → ℕ) : todaDimension n 2 = n 1 + 4 * n 2 := by
  simp [todaDimension_def, mul_comm]

/-- Toda's concrete dimension-9 example (`n₁ = 5`, `n₂ = 1`, `ℓ = 2`): `5 + 1 · 2² = 9`. -/
theorem todaDimension_nine_example :
    todaDimension (fun i ↦ if i = 1 then 5 else if i = 2 then 1 else 0) 2 = 9 := by
  rw [todaDimension_length_two]; norm_num

end TodaDimension

end AlgebraicGeometry
