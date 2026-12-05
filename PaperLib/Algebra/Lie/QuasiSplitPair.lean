/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic
public import TauCeti.Algebra.Lie.Presentation.Serre.Automorphism
public import TauCeti.Algebra.Lie.Subalgebra.Fixed.Basic

import Mathlib.Algebra.Lie.OfAssociative

/-!
# Quasi-split symmetric pairs and Satake diagrams of ADE type

This module formalizes the combinatorial and Lie-algebraic foundations of quasi-split symmetric
pairs `(𝔤, 𝔤^ω₀)` associated with involutive diagram automorphisms of generalized Cartan
matrices, together with the canonical ADE families and their Chevalley-type involutions:

1. **Diagram involutions and orbit partition**: `LieAlgebra.IsDiagramInvolution C τ`
   (`τ ^ 2 = 1 ∧ C.submatrix τ τ = C`) on `C : Matrix ι ι ℤ` and `τ : Equiv.Perm ι`, fixed
   predicate `LieAlgebra.isDiagramFixed τ i`, fixed locus `LieAlgebra.diagramFixedSet τ`, and,
   under `[LinearOrder ι]`, the orbit-representative partition into `diagramFixedSet τ`,
   `diagramNonfixedReps τ`, and `(diagramNonfixedReps τ).image τ`.
2. **Canonical ADE families**: `LieAlgebra.QuasiSplitADEType` (`AIII n`, `DII n hn`, `EII6`),
   `typeAIII_isDiagramInvolution`, `typeDII_isDiagramInvolution`, `typeEII6_isDiagramInvolution`,
   and the extended type-`A` family on `CartanMatrix.A (N + 1)` and `TauCeti.graphPermA (N + 1)`.
3. **Quasi-split Chevalley involution**: `ω₀ = ϖ ∘ τ` (`LieAlgebra.chevalleyInvolution R C τ hτ`)
   on `Matrix.ToLieAlgebra R C`, `LieAlgebra.fixedSubalgebra R C τ hτ`, `LieAlgebra.thetaGen R C τ`,
   and `LieAlgebra.flatGen R C τ`.
4. **Compiled witnesses**: `LieAlgebra.typeAIII_three_witness`,
   `LieAlgebra.exists_nontrivial_quasiSplitPair_witness`,
   `LieAlgebra.not_quasiSplit_nonAut_perm_A3`, and `LieAlgebra.not_isDiagramInvolution_A3_swap01`.

## Main declarations

* `LieAlgebra.IsDiagramInvolution`, `LieAlgebra.isDiagramFixed`, `LieAlgebra.diagramFixedSet`,
  `LieAlgebra.diagramOrbitReps`, `LieAlgebra.diagramNonfixedReps`
* `LieAlgebra.QuasiSplitADEType`, `LieAlgebra.typeAIII_isDiagramInvolution`,
  `LieAlgebra.typeDII_isDiagramInvolution`, `LieAlgebra.typeEII6_isDiagramInvolution`,
  `LieAlgebra.affineTypeA_isDiagramInvolution`
* `LieAlgebra.chevalleyInvolution`, `LieAlgebra.fixedSubalgebra`, `LieAlgebra.thetaGen`,
  `LieAlgebra.flatGen`
* `LieAlgebra.typeAIII_three_witness`, `LieAlgebra.exists_nontrivial_quasiSplitPair_witness`,
  `LieAlgebra.not_quasiSplit_nonAut_perm_A3`, `LieAlgebra.not_isDiagramInvolution_A3_swap01`
-/

public section

namespace LieAlgebra

/-! ### Diagram involutions and orbit partition -/

private lemma perm_apply_apply_of_sq {ι : Type*} {τ : Equiv.Perm ι} (hτ : τ ^ 2 = 1) (i : ι) :
    τ (τ i) = i := by
  have h : (τ ^ 2) i = i := by rw [hτ, Equiv.Perm.one_apply]
  simpa [pow_two, Equiv.Perm.mul_apply] using h

/-- A permutation `τ : Equiv.Perm ι` is a *diagram involution* of an integer matrix
`C : Matrix ι ι ℤ` when `τ ^ 2 = 1` and `C.submatrix τ τ = C`. -/
@[expose] def IsDiagramInvolution {ι : Type*} (C : Matrix ι ι ℤ) (τ : Equiv.Perm ι) : Prop :=
  τ ^ 2 = 1 ∧ C.submatrix τ τ = C

/-- Definitional unfolding of `LieAlgebra.IsDiagramInvolution`. -/
theorem isDiagramInvolution_def {ι : Type*} (C : Matrix ι ι ℤ) (τ : Equiv.Perm ι) :
    IsDiagramInvolution C τ = (τ ^ 2 = 1 ∧ C.submatrix τ τ = C) := rfl

/-- Characterization of `LieAlgebra.IsDiagramInvolution`. -/
theorem isDiagramInvolution_iff {ι : Type*} (C : Matrix ι ι ℤ) (τ : Equiv.Perm ι) :
    IsDiagramInvolution C τ ↔ τ ^ 2 = 1 ∧ C.submatrix τ τ = C := Iff.rfl

namespace IsDiagramInvolution

variable {ι : Type*} {C : Matrix ι ι ℤ} {τ : Equiv.Perm ι}

/-- The permutation `τ` of a diagram involution squares to `1`. -/
theorem tau_sq (hτ : IsDiagramInvolution C τ) : τ ^ 2 = 1 := hτ.1

/-- The matrix `C` is invariant under simultaneous reindexing by a diagram involution `τ`. -/
@[simp] theorem submatrix_tau (hτ : IsDiagramInvolution C τ) : C.submatrix τ τ = C := hτ.2

/-- Applying a diagram involution `τ` twice returns the original index. -/
theorem tau_apply_tau (hτ : IsDiagramInvolution C τ) (i : ι) : τ (τ i) = i :=
  perm_apply_apply_of_sq hτ.tau_sq i

/-- A diagram involution `τ` is its own inverse. -/
theorem tau_symm (hτ : IsDiagramInvolution C τ) : τ.symm = τ := by
  ext i; exact τ.symm_apply_eq.mpr (hτ.tau_apply_tau i).symm

/-- Rewriting `τ i = j` to `i = τ j` for a diagram involution `τ`. -/
theorem tau_eq_iff (hτ : IsDiagramInvolution C τ) (i j : ι) : τ i = j ↔ i = τ j := by
  constructor
  · rintro rfl; exact (hτ.tau_apply_tau i).symm
  · rintro rfl; exact hτ.tau_apply_tau j

/-- Pointwise invariance of `C` under a diagram involution `τ`. -/
theorem cartan_tau_apply (hτ : IsDiagramInvolution C τ) (i j : ι) :
    C (τ i) (τ j) = C i j :=
  congrFun (congrFun hτ.submatrix_tau i) j

/-- Moving a diagram involution `τ` from the first index of `C` to the second index. -/
theorem cartan_tau_left (hτ : IsDiagramInvolution C τ) (i j : ι) :
    C (τ i) j = C i (τ j) := by
  have h := (hτ.cartan_tau_apply i (τ j)).symm
  rw [hτ.tau_apply_tau] at h
  exact h.symm

end IsDiagramInvolution

section OrbitPartition

/-- An index `i : ι` is fixed by a permutation `τ` when `τ i = i`. -/
@[expose] def isDiagramFixed {ι : Type*} (τ : Equiv.Perm ι) (i : ι) : Prop := τ i = i

/-- Unfolding lemma for `LieAlgebra.isDiagramFixed`. -/
theorem isDiagramFixed_def {ι : Type*} (τ : Equiv.Perm ι) :
    isDiagramFixed τ = fun i => τ i = i := rfl

/-- Characterization of `LieAlgebra.isDiagramFixed`. -/
theorem isDiagramFixed_iff {ι : Type*} (τ : Equiv.Perm ι) (i : ι) :
    isDiagramFixed τ i ↔ τ i = i := Iff.rfl

instance instDecidablePredIsDiagramFixed {ι : Type*} [DecidableEq ι] (τ : Equiv.Perm ι) :
    DecidablePred (isDiagramFixed τ) :=
  fun i => inferInstanceAs (Decidable (τ i = i))

/-- The finite set of indices fixed by `τ`. -/
@[expose] def diagramFixedSet {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : Equiv.Perm ι) :
    Finset ι :=
  Finset.univ.filter (isDiagramFixed τ)

/-- Unfolding lemma for `LieAlgebra.diagramFixedSet`. -/
theorem diagramFixedSet_def {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : Equiv.Perm ι) :
    diagramFixedSet τ = Finset.univ.filter (isDiagramFixed τ) := rfl

/-- Membership in `diagramFixedSet τ` is equivalent to `isDiagramFixed τ`. -/
@[simp] theorem mem_diagramFixedSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : Equiv.Perm ι) (i : ι) :
    i ∈ diagramFixedSet τ ↔ isDiagramFixed τ i := by simp [diagramFixedSet]

section LinearOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Canonical orbit representatives for `τ`: indices `i` with `i ≤ τ i`. -/
@[expose] def diagramOrbitReps (τ : Equiv.Perm ι) : Finset ι :=
  Finset.univ.filter fun i => i ≤ τ i

/-- Unfolding lemma for `LieAlgebra.diagramOrbitReps`. -/
theorem diagramOrbitReps_def (τ : Equiv.Perm ι) :
    diagramOrbitReps τ = Finset.univ.filter fun i => i ≤ τ i := rfl

/-- Membership in `diagramOrbitReps τ`. -/
@[simp] theorem mem_diagramOrbitReps_iff (τ : Equiv.Perm ι) (i : ι) :
    i ∈ diagramOrbitReps τ ↔ i ≤ τ i := by simp [diagramOrbitReps]

/-- Canonical representatives of nontrivial `τ`-orbits: indices `i` with `i < τ i`. -/
@[expose] def diagramNonfixedReps (τ : Equiv.Perm ι) : Finset ι :=
  Finset.univ.filter fun i => i < τ i

/-- Unfolding lemma for `LieAlgebra.diagramNonfixedReps`. -/
theorem diagramNonfixedReps_def (τ : Equiv.Perm ι) :
    diagramNonfixedReps τ = Finset.univ.filter fun i => i < τ i := rfl

/-- Membership in `diagramNonfixedReps τ`. -/
@[simp] theorem mem_diagramNonfixedReps_iff (τ : Equiv.Perm ι) (i : ι) :
    i ∈ diagramNonfixedReps τ ↔ i < τ i := by simp [diagramNonfixedReps]

/-- Fixed indices and strict orbit representatives are disjoint. -/
theorem disjoint_diagramFixedSet_diagramNonfixedReps (τ : Equiv.Perm ι) :
    Disjoint (diagramFixedSet τ) (diagramNonfixedReps τ) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  rw [mem_diagramFixedSet_iff, isDiagramFixed_iff] at hi1
  rw [mem_diagramNonfixedReps_iff, hi1] at hi2
  exact lt_irrefl i hi2

/-- `diagramOrbitReps τ` decomposes into fixed points and strict orbit representatives. -/
theorem diagramFixedSet_union_diagramNonfixedReps (τ : Equiv.Perm ι) :
    diagramFixedSet τ ∪ diagramNonfixedReps τ = diagramOrbitReps τ := by
  ext i
  simp only [Finset.mem_union, mem_diagramFixedSet_iff, isDiagramFixed_iff,
    mem_diagramNonfixedReps_iff, mem_diagramOrbitReps_iff]
  rw [eq_comm]; exact le_iff_eq_or_lt.symm

/-- `diagramOrbitReps τ` and `(diagramNonfixedReps τ).image τ` are disjoint. -/
theorem disjoint_diagramOrbitReps_image_diagramNonfixedReps (τ : Equiv.Perm ι) (hτ : τ ^ 2 = 1) :
    Disjoint (diagramOrbitReps τ) ((diagramNonfixedReps τ).image τ) := by
  rw [Finset.disjoint_left]; intro i hi1 hi2
  rw [Finset.mem_image] at hi2; rcases hi2 with ⟨j, hj, rfl⟩
  rw [mem_diagramNonfixedReps_iff] at hj
  rw [mem_diagramOrbitReps_iff, perm_apply_apply_of_sq hτ] at hi1
  exact not_lt_of_ge hi1 hj

/-- Fixed points and the `τ`-image of `diagramNonfixedReps τ` are disjoint. -/
theorem disjoint_diagramFixedSet_image_diagramNonfixedReps (τ : Equiv.Perm ι) (hτ : τ ^ 2 = 1) :
    Disjoint (diagramFixedSet τ) ((diagramNonfixedReps τ).image τ) :=
  (disjoint_diagramOrbitReps_image_diagramNonfixedReps τ hτ).mono_left
    (diagramFixedSet_union_diagramNonfixedReps τ ▸ Finset.subset_union_left)

/-- Strict orbit representatives and their `τ`-images are disjoint. -/
theorem disjoint_diagramNonfixedReps_image_diagramNonfixedReps (τ : Equiv.Perm ι)
    (hτ : τ ^ 2 = 1) :
    Disjoint (diagramNonfixedReps τ) ((diagramNonfixedReps τ).image τ) :=
  (disjoint_diagramOrbitReps_image_diagramNonfixedReps τ hτ).mono_left
    (diagramFixedSet_union_diagramNonfixedReps τ ▸ Finset.subset_union_right)

/-- `diagramOrbitReps τ` and `(diagramNonfixedReps τ).image τ` cover `Finset.univ`. -/
theorem diagramOrbitReps_union_image_diagramNonfixedReps (τ : Equiv.Perm ι) (hτ : τ ^ 2 = 1) :
    diagramOrbitReps τ ∪ (diagramNonfixedReps τ).image τ = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_diagramOrbitReps_iff, Finset.mem_image,
    mem_diagramNonfixedReps_iff, Finset.mem_univ, iff_true]
  rcases le_total i (τ i) with hi | hi
  · exact Or.inl hi
  · rcases lt_or_eq_of_le hi with hlt | heq
    · refine Or.inr ⟨τ i, ?_, perm_apply_apply_of_sq hτ i⟩
      rwa [perm_apply_apply_of_sq hτ]
    · exact Or.inl (le_of_eq heq.symm)

/-- Three-way partition of `Finset.univ` into fixed points, lower orbit representatives, and
upper orbit representatives. -/
theorem diagramFixedSet_union_diagramNonfixedReps_union_image (τ : Equiv.Perm ι)
    (hτ : τ ^ 2 = 1) :
    diagramFixedSet τ ∪ diagramNonfixedReps τ ∪ (diagramNonfixedReps τ).image τ = Finset.univ := by
  rw [diagramFixedSet_union_diagramNonfixedReps,
    diagramOrbitReps_union_image_diagramNonfixedReps τ hτ]

/-- Orbit-size identity `|diagramOrbitReps τ| + |diagramNonfixedReps τ| = |ι|`. -/
theorem card_diagramOrbitReps_add_diagramNonfixedReps (τ : Equiv.Perm ι) (hτ : τ ^ 2 = 1) :
    (diagramOrbitReps τ).card + (diagramNonfixedReps τ).card = Fintype.card ι := by
  have h1 := Finset.card_union_of_disjoint
    (disjoint_diagramOrbitReps_image_diagramNonfixedReps τ hτ)
  rw [diagramOrbitReps_union_image_diagramNonfixedReps τ hτ, Finset.card_univ,
    Finset.card_image_of_injective _ τ.injective] at h1
  exact h1.symm

/-- Orbit-size identity `|diagramFixedSet τ| + 2 * |diagramNonfixedReps τ| = |ι|`. -/
theorem card_diagramFixedSet_add_two_mul_diagramNonfixedReps (τ : Equiv.Perm ι) (hτ : τ ^ 2 = 1) :
    (diagramFixedSet τ).card + 2 * (diagramNonfixedReps τ).card = Fintype.card ι := by
  have h1 := Finset.card_union_of_disjoint (disjoint_diagramFixedSet_diagramNonfixedReps τ)
  rw [diagramFixedSet_union_diagramNonfixedReps] at h1
  have h2 := card_diagramOrbitReps_add_diagramNonfixedReps τ hτ
  omega

end LinearOrder

end OrbitPartition

/-! ### Canonical quasi-split ADE families -/

section Families

/-- Type `AIIIₙ` chain reversal `TauCeti.graphPermA n` is a diagram involution of
`CartanMatrix.A n`. -/
theorem typeAIII_isDiagramInvolution (n : ℕ) :
    IsDiagramInvolution (CartanMatrix.A n) (TauCeti.graphPermA n) := by
  refine ⟨TauCeti.graphPermA_sq n, ?_⟩
  ext i j
  simpa only [Matrix.submatrix_apply, TauCeti.DynkinType.cartanMatrix_A] using
    TauCeti.cartanMatrix_A_graphPermA n i j

/-- An index `i : Fin n` is fixed in type `AIIIₙ` if and only if `2 * i + 1 = n`. -/
@[simp] theorem typeAIII_isFixed_iff (n : ℕ) (i : Fin n) :
    isDiagramFixed (TauCeti.graphPermA n) i ↔ 2 * (i : ℕ) + 1 = n := by
  rw [isDiagramFixed_iff, TauCeti.graphPermA_apply, Fin.ext_iff, Fin.val_rev]
  have hi := i.isLt; omega

/-- For even rank `2 * (m + 1)`, the middle pair `(m, τ m)` in type `AIII` is adjacent in the
Dynkin diagram, so its Cartan entry equals `-1`. -/
@[simp] theorem typeAIII_even_middle_cartan (m : ℕ) :
    CartanMatrix.A (2 * (m + 1)) ⟨m, by omega⟩
      (TauCeti.graphPermA (2 * (m + 1)) ⟨m, by omega⟩) = -1 := by
  simp only [CartanMatrix.A, Matrix.of_apply, TauCeti.graphPermA_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> omega

/-- Type `DIIₙ` fork transposition `TauCeti.graphPermD n _` (`4 ≤ n`) is a diagram involution of
`CartanMatrix.D n`. -/
theorem typeDII_isDiagramInvolution (n : ℕ) (hn : 4 ≤ n) :
    IsDiagramInvolution (CartanMatrix.D n) (TauCeti.graphPermD n (by omega)) := by
  refine ⟨TauCeti.graphPermD_sq n (by omega), ?_⟩
  ext i j
  simpa only [Matrix.submatrix_apply, TauCeti.DynkinType.cartanMatrix_D] using
    TauCeti.cartanMatrix_D_graphPermD n hn i j

/-- An index `i : Fin n` is fixed in type `DIIₙ` (`4 ≤ n`) if and only if `i + 2 < n`. -/
@[simp] theorem typeDII_isFixed_iff (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    isDiagramFixed (TauCeti.graphPermD n (by omega)) i ↔ (i : ℕ) + 2 < n := by
  rw [isDiagramFixed_iff]; have hi := i.isLt
  constructor
  · intro h; by_contra hge
    have hcases : (i : ℕ) = n - 2 ∨ (i : ℕ) = n - 1 := by omega
    rcases hcases with h2 | h1
    · have hi' : i = ⟨n - 2, by omega⟩ := Fin.ext h2
      rw [hi', TauCeti.graphPermD_apply_left] at h; have : n - 1 = n - 2 := congrArg Fin.val h
      omega
    · have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext h1
      rw [hi', TauCeti.graphPermD_apply_right] at h; have : n - 2 = n - 1 := congrArg Fin.val h
      omega
  · intro hlt; exact TauCeti.graphPermD_apply_of_ne_of_ne n (by omega) i (by omega) (by omega)

/-- Type `EII₆` symmetry `TauCeti.graphPermE6` is a diagram involution of `CartanMatrix.E 6`. -/
theorem typeEII6_isDiagramInvolution :
    IsDiagramInvolution (CartanMatrix.E 6) TauCeti.graphPermE6 := by
  refine ⟨TauCeti.graphPermE6_sq, ?_⟩
  ext i j
  simpa only [Matrix.submatrix_apply, TauCeti.DynkinType.cartanMatrix_E6] using
    TauCeti.cartanMatrix_E6_graphPermE6 i j

/-- The fixed indices of `TauCeti.graphPermE6` are nodes `1` and `3`. -/
@[simp] theorem typeEII6_isFixed_iff (i : Fin 6) :
    isDiagramFixed TauCeti.graphPermE6 i ↔ i = 1 ∨ i = 3 := by
  rw [isDiagramFixed_iff]; fin_cases i <;> simp

/-- Extended type-`A` pair `(CartanMatrix.A (N + 1), TauCeti.graphPermA (N + 1))` on `Fin (N + 1)`
is a diagram involution. -/
theorem affineTypeA_isDiagramInvolution (N : ℕ) :
    IsDiagramInvolution (CartanMatrix.A (N + 1)) (TauCeti.graphPermA (N + 1)) :=
  typeAIII_isDiagramInvolution (N + 1)

/-- The extended type-`A` involution sends `0` to `Fin.last N`. -/
@[simp] theorem affineTypeA_tau_zero (N : ℕ) :
    TauCeti.graphPermA (N + 1) 0 = Fin.last N := by
  ext; simp [TauCeti.graphPermA_apply]

/-- The extended type-`A` involution sends `Fin.last N` to `0`. -/
@[simp] theorem affineTypeA_tau_last (N : ℕ) :
    TauCeti.graphPermA (N + 1) (Fin.last N) = 0 := by
  ext; simp [TauCeti.graphPermA_apply]

/-- Diagonal Cartan entry at `0` in `CartanMatrix.A (N + 1)`. -/
@[simp] theorem affineTypeA_cartan_zero_zero (N : ℕ) :
    CartanMatrix.A (N + 1) 0 0 = 2 := by
  simp [CartanMatrix.A]

/-- Diagonal Cartan entry at `Fin.last N` in `CartanMatrix.A (N + 1)`. -/
@[simp] theorem affineTypeA_cartan_last_last (N : ℕ) :
    CartanMatrix.A (N + 1) (Fin.last N) (Fin.last N) = 2 := by
  simp [CartanMatrix.A]

/-- Adjacent Cartan entry `c_{0, 1} = -1` in `CartanMatrix.A (N + 1)` for `1 ≤ N`. -/
@[simp] theorem affineTypeA_cartan_zero_one (N : ℕ) (hN : 1 ≤ N) :
    CartanMatrix.A (N + 1) 0 1 = -1 := by
  have h1 : (1 : Fin (N + 1)) = ⟨1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < N + 1)])
  rw [h1]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_zero]
  dsimp

/-- Adjacent Cartan entry `c_{N, N-1} = -1` in `CartanMatrix.A (N + 1)` for `1 ≤ N`. -/
@[simp] theorem affineTypeA_cartan_last_sub_one (N : ℕ) (hN : 1 ≤ N) :
    CartanMatrix.A (N + 1) (Fin.last N) (Fin.last N - 1) = -1 := by
  have h1 : (1 : Fin (N + 1)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
  have hle : (1 : Fin (N + 1)) ≤ Fin.last N :=
    Fin.le_iff_val_le_val.mpr (by rw [Fin.val_last, h1]; exact hN)
  have hsub : (Fin.last N - 1 : Fin (N + 1)).val = N - 1 := by
    rw [Fin.coe_sub_iff_le.mpr hle, Fin.val_last, h1]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_last, hsub]
  split_ifs <;> omega

/-- Adjacent Cartan entry `c_{N, ⟨N - 1, _⟩} = -1` in `CartanMatrix.A (N + 1)` for `1 ≤ N`. -/
theorem affineTypeA_cartan_last_pred (N : ℕ) (hN : 1 ≤ N) :
    CartanMatrix.A (N + 1) (Fin.last N) ⟨N - 1, by omega⟩ = -1 := by
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_last]
  split_ifs <;> omega

end Families

/-- Classification of the quasi-split Satake diagram families of finite ADE type. -/
inductive QuasiSplitADEType : Type
  | AIII (n : ℕ)
  | DII (n : ℕ) (hn : 4 ≤ n)
  | EII6

namespace QuasiSplitADEType

/-- The rank (number of simple root nodes) of a quasi-split ADE type. -/
@[expose] def rank : QuasiSplitADEType → ℕ
  | AIII n => n
  | DII n _ => n
  | EII6 => 6

/-- Unfolding lemma for `LieAlgebra.QuasiSplitADEType.rank`. -/
theorem rank_def :
    rank = fun t => match t with | AIII n => n | DII n _ => n | EII6 => 6 := rfl

/-- Rank of `QuasiSplitADEType.AIII n`. -/
@[simp] theorem rank_AIII (n : ℕ) : (AIII n).rank = n := rfl

/-- Rank of `QuasiSplitADEType.DII n hn`. -/
@[simp] theorem rank_DII (n : ℕ) (hn : 4 ≤ n) : (DII n hn).rank = n := rfl

/-- Rank of `QuasiSplitADEType.EII6`. -/
@[simp] theorem rank_EII6 : EII6.rank = 6 := rfl

/-- The canonical Cartan matrix attached to a quasi-split ADE type. -/
@[expose] def cartan : (t : QuasiSplitADEType) → Matrix (Fin t.rank) (Fin t.rank) ℤ
  | AIII n => CartanMatrix.A n
  | DII n _ => CartanMatrix.D n
  | EII6 => CartanMatrix.E 6

/-- Unfolding lemma for `LieAlgebra.QuasiSplitADEType.cartan`. -/
theorem cartan_def : cartan = fun t => match t with
    | AIII n => CartanMatrix.A n
    | DII n _ => CartanMatrix.D n
    | EII6 => CartanMatrix.E 6 := rfl

/-- Cartan matrix of `QuasiSplitADEType.AIII n`. -/
@[simp] theorem cartan_AIII (n : ℕ) : (AIII n).cartan = CartanMatrix.A n := rfl

/-- Cartan matrix of `QuasiSplitADEType.DII n hn`. -/
@[simp] theorem cartan_DII (n : ℕ) (hn : 4 ≤ n) :
    (DII n hn).cartan = CartanMatrix.D n := rfl

/-- Cartan matrix of `QuasiSplitADEType.EII6`. -/
@[simp] theorem cartan_EII6 : EII6.cartan = CartanMatrix.E 6 := rfl

/-- The canonical diagram involution attached to a quasi-split ADE type. -/
@[expose] def tau : (t : QuasiSplitADEType) → Equiv.Perm (Fin t.rank)
  | AIII n => TauCeti.graphPermA n
  | DII n hn => TauCeti.graphPermD n (by omega)
  | EII6 => TauCeti.graphPermE6

/-- Unfolding lemma for `LieAlgebra.QuasiSplitADEType.tau`. -/
theorem tau_def : tau = fun t => match t with
    | AIII n => TauCeti.graphPermA n
    | DII n hn => TauCeti.graphPermD n (by omega)
    | EII6 => TauCeti.graphPermE6 := rfl

/-- Diagram involution of `QuasiSplitADEType.AIII n`. -/
@[simp] theorem tau_AIII (n : ℕ) : (AIII n).tau = TauCeti.graphPermA n := rfl

/-- Diagram involution of `QuasiSplitADEType.DII n hn`. -/
@[simp] theorem tau_DII (n : ℕ) (hn : 4 ≤ n) :
    (DII n hn).tau = TauCeti.graphPermD n (by omega) := rfl

/-- Diagram involution of `QuasiSplitADEType.EII6`. -/
@[simp] theorem tau_EII6 : EII6.tau = TauCeti.graphPermE6 := rfl

/-- For every quasi-split ADE type `t`, `t.tau` is a diagram involution of `t.cartan`. -/
theorem isDiagramInvolution (t : QuasiSplitADEType) :
    LieAlgebra.IsDiagramInvolution t.cartan t.tau := by
  cases t with
  | AIII n => exact typeAIII_isDiagramInvolution n
  | DII n hn => exact typeDII_isDiagramInvolution n hn
  | EII6 => exact typeEII6_isDiagramInvolution

/-- Every quasi-split ADE type has a simply-laced Cartan matrix. -/
theorem isSimplyLaced (t : QuasiSplitADEType) : t.cartan.IsSimplyLaced := by
  cases t with
  | AIII n => exact CartanMatrix.isSimplyLaced_A n
  | DII n hn => exact CartanMatrix.isSimplyLaced_D n
  | EII6 => exact CartanMatrix.isSimplyLaced_E 6

end QuasiSplitADEType

/-! ### Quasi-split Chevalley involution and fixed-point subalgebra -/

section Chevalley

variable {ι : Type*} [DecidableEq ι] (R : Type*) [CommRing R]
variable (C : Matrix ι ι ℤ) (τ : Equiv.Perm ι)

/-- The quasi-split Chevalley involution `ω₀ = ϖ ∘ τ` on `Matrix.ToLieAlgebra R C`,
sending `Hᵢ ↦ -H_{τ i}`, `Eᵢ ↦ -F_{τ i}`, and `Fᵢ ↦ -E_{τ i}`. -/
@[expose] noncomputable def chevalleyInvolution (hτ : IsDiagramInvolution C τ) :
    Matrix.ToLieAlgebra R C ≃ₗ⁅R⁆ Matrix.ToLieAlgebra R C :=
  (TauCeti.serreDiagramAut R C hτ.submatrix_tau).trans
    (TauCeti.serreChevalleyInvolution R C)

/-- Unfolding lemma for `LieAlgebra.chevalleyInvolution`. -/
theorem chevalleyInvolution_def (hτ : IsDiagramInvolution C τ) :
    chevalleyInvolution R C τ hτ = (TauCeti.serreDiagramAut R C hτ.submatrix_tau).trans
      (TauCeti.serreChevalleyInvolution R C) := rfl

/-- Action of `chevalleyInvolution R C τ hτ` on Cartan generators `serreH`. -/
@[simp] theorem chevalleyInvolution_serreH (hτ : IsDiagramInvolution C τ) (i : ι) :
    chevalleyInvolution R C τ hτ (TauCeti.serreH R C i) = -TauCeti.serreH R C (τ i) := by
  simp [chevalleyInvolution]

/-- Action of `chevalleyInvolution R C τ hτ` on raising generators `serreE`. -/
@[simp] theorem chevalleyInvolution_serreE (hτ : IsDiagramInvolution C τ) (i : ι) :
    chevalleyInvolution R C τ hτ (TauCeti.serreE R C i) = -TauCeti.serreF R C (τ i) := by
  simp [chevalleyInvolution]

/-- Action of `chevalleyInvolution R C τ hτ` on lowering generators `serreF`. -/
@[simp] theorem chevalleyInvolution_serreF (hτ : IsDiagramInvolution C τ) (i : ι) :
    chevalleyInvolution R C τ hτ (TauCeti.serreF R C i) = -TauCeti.serreE R C (τ i) := by
  simp [chevalleyInvolution]

/-- Composing `chevalleyInvolution R C τ hτ` with itself yields `LieEquiv.refl`. -/
@[simp] theorem chevalleyInvolution_trans_self (hτ : IsDiagramInvolution C τ) :
    (chevalleyInvolution R C τ hτ).trans (chevalleyInvolution R C τ hτ) = LieEquiv.refl :=
  TauCeti.serre_equiv_ext (fun i => by simp [hτ.tau_apply_tau])
    fun i => by simp [hτ.tau_apply_tau]

/-- Applying `chevalleyInvolution R C τ hτ` twice is the identity. -/
@[simp] theorem chevalleyInvolution_sq (hτ : IsDiagramInvolution C τ)
    (x : Matrix.ToLieAlgebra R C) :
    chevalleyInvolution R C τ hτ (chevalleyInvolution R C τ hτ x) = x :=
  DFunLike.congr_fun (chevalleyInvolution_trans_self R C τ hτ) x

/-- `chevalleyInvolution R C τ hτ` is an involution. -/
theorem chevalleyInvolution_involutive (hτ : IsDiagramInvolution C τ) :
    Function.Involutive (chevalleyInvolution R C τ hτ) :=
  chevalleyInvolution_sq R C τ hτ

/-- `chevalleyInvolution R C τ hτ` is its own inverse. -/
@[simp] theorem chevalleyInvolution_symm (hτ : IsDiagramInvolution C τ) :
    (chevalleyInvolution R C τ hτ).symm = chevalleyInvolution R C τ hτ :=
  TauCeti.serre_equiv_ext
    (fun i => (LieEquiv.symm_apply_eq _).2 (by simp [hτ.tau_apply_tau]))
    (fun i => (LieEquiv.symm_apply_eq _).2 (by simp [hτ.tau_apply_tau]))

/-- The fixed-point Lie subalgebra of `chevalleyInvolution R C τ hτ` in
`Matrix.ToLieAlgebra R C`. -/
@[expose] noncomputable def fixedSubalgebra (hτ : IsDiagramInvolution C τ) :
    LieSubalgebra R (Matrix.ToLieAlgebra R C) :=
  LieHom.fixedSubalgebra (chevalleyInvolution R C τ hτ :
    Matrix.ToLieAlgebra R C →ₗ⁅R⁆ Matrix.ToLieAlgebra R C)

/-- Unfolding lemma for `LieAlgebra.fixedSubalgebra`. -/
theorem fixedSubalgebra_def (hτ : IsDiagramInvolution C τ) :
    (fixedSubalgebra R C τ hτ : Set (Matrix.ToLieAlgebra R C)) =
      {x | chevalleyInvolution R C τ hτ x = x} := by
  ext x
  exact LieHom.mem_fixedSubalgebra

/-- Membership in `fixedSubalgebra R C τ hτ`. -/
@[simp] theorem mem_fixedSubalgebra_iff (hτ : IsDiagramInvolution C τ)
    (x : Matrix.ToLieAlgebra R C) :
    x ∈ fixedSubalgebra R C τ hτ ↔ chevalleyInvolution R C τ hτ x = x :=
  LieHom.mem_fixedSubalgebra

/-- The Cartan difference generator `H_{τ i} - H_i` in `Matrix.ToLieAlgebra R C`. -/
@[expose] noncomputable def thetaGen (i : ι) : Matrix.ToLieAlgebra R C :=
  TauCeti.serreH R C (τ i) - TauCeti.serreH R C i

/-- Unfolding lemma for `LieAlgebra.thetaGen`. -/
theorem thetaGen_def : thetaGen R C τ =
    fun i => TauCeti.serreH R C (τ i) - TauCeti.serreH R C i := rfl

/-- Applying `τ` negates `thetaGen R C τ i`. -/
@[simp] theorem thetaGen_tau (hτ : IsDiagramInvolution C τ) (i : ι) :
    thetaGen R C τ (τ i) = -thetaGen R C τ i := by
  simp [thetaGen, hτ.tau_apply_tau, neg_sub]

/-- At a fixed index, `thetaGen R C τ i` vanishes. -/
theorem thetaGen_eq_zero_of_isFixed {i : ι} (hi : isDiagramFixed τ i) :
    thetaGen R C τ i = 0 := by
  rw [isDiagramFixed_iff] at hi; simp [thetaGen, hi]

/-- `thetaGen R C τ i` is fixed by `chevalleyInvolution R C τ hτ`. -/
@[simp] theorem chevalleyInvolution_thetaGen (hτ : IsDiagramInvolution C τ) (i : ι) :
    chevalleyInvolution R C τ hτ (thetaGen R C τ i) = thetaGen R C τ i := by
  simp [thetaGen, hτ.tau_apply_tau, sub_eq_add_neg, add_comm]

/-- `thetaGen R C τ i` belongs to `fixedSubalgebra R C τ hτ`. -/
theorem thetaGen_mem_fixedSubalgebra (hτ : IsDiagramInvolution C τ) (i : ι) :
    thetaGen R C τ i ∈ fixedSubalgebra R C τ hτ := by simp

/-- The quasi-split root generator `F_i - E_{τ i}` in `Matrix.ToLieAlgebra R C`. -/
@[expose] noncomputable def flatGen (i : ι) : Matrix.ToLieAlgebra R C :=
  TauCeti.serreF R C i - TauCeti.serreE R C (τ i)

/-- Unfolding lemma for `LieAlgebra.flatGen`. -/
theorem flatGen_def : flatGen R C τ =
    fun i => TauCeti.serreF R C i - TauCeti.serreE R C (τ i) := rfl

/-- `flatGen R C τ i` is fixed by `chevalleyInvolution R C τ hτ`. -/
@[simp] theorem chevalleyInvolution_flatGen (hτ : IsDiagramInvolution C τ) (i : ι) :
    chevalleyInvolution R C τ hτ (flatGen R C τ i) = flatGen R C τ i := by
  simp [flatGen, hτ.tau_apply_tau, sub_eq_add_neg, add_comm]

/-- `flatGen R C τ i` belongs to `fixedSubalgebra R C τ hτ`. -/
theorem flatGen_mem_fixedSubalgebra (hτ : IsDiagramInvolution C τ) (i : ι) :
    flatGen R C τ i ∈ fixedSubalgebra R C τ hτ := by simp

/-- Cartan difference generators commute pairwise. -/
@[simp] theorem lie_thetaGen_thetaGen (i j : ι) :
    ⁅thetaGen R C τ i, thetaGen R C τ j⁆ = 0 := by
  simp [thetaGen, TauCeti.lie_serreH_serreH]

/-- Bracket between `thetaGen R C τ i` and `flatGen R C τ j`. -/
theorem lie_thetaGen_flatGen (hτ : IsDiagramInvolution C τ) (i j : ι) :
    ⁅thetaGen R C τ i, flatGen R C τ j⁆ =
      (C i j - C (τ i) j) • flatGen R C τ j := by
  simp only [thetaGen, flatGen, lie_sub, sub_lie, TauCeti.lie_serreH_serreF,
    TauCeti.lie_serreH_serreE, hτ.cartan_tau_left, hτ.tau_apply_tau, smul_sub, sub_smul]
  abel

end Chevalley

/-! ### Compiled positive and negative witnesses -/

private def eUnit (p q : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun a b => if a = p ∧ b = q then 1 else 0

private lemma eUnit_mul (p q r s : Fin 4) :
    eUnit p q * eUnit r s = if q = r then eUnit p s else 0 := by
  ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · by_cases hqr : q = r <;> by_cases hap : a = p <;> by_cases hbs : b = s <;>
      simp [eUnit, hqr, hap, hbs]
  · intro k _ hkq; simp [eUnit, hkq]
  · intro h; exact absurd (Finset.mem_univ q) h

private def sl4E (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ := eUnit i.castSucc i.succ

private def sl4F (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ := eUnit i.succ i.castSucc

private def sl4H (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℚ :=
  eUnit i.castSucc i.castSucc - eUnit i.succ i.succ

private lemma sl4_lie_H_H (i j : Fin 3) : sl4H i * sl4H j - sl4H j * sl4H i = 0 := by
  fin_cases i <;> fin_cases j <;> simp [sl4H, sub_mul, mul_sub, eUnit_mul]

private lemma sl4_lie_E_F (i j : Fin 3) :
    sl4E i * sl4F j - sl4F j * sl4E i = if i = j then sl4H i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [sl4E, sl4F, sl4H, eUnit_mul]

private lemma sl4_lie_H_E (i j : Fin 3) :
    sl4H i * sl4E j - sl4E j * sl4H i = CartanMatrix.A 3 i j • sl4E j := by
  fin_cases i <;> fin_cases j <;>
    simp [sl4H, sl4E, CartanMatrix.A, sub_mul, mul_sub, eUnit_mul, ← two_smul ℤ]

private lemma sl4_lie_H_F (i j : Fin 3) :
    sl4H i * sl4F j - sl4F j * sl4H i = -(CartanMatrix.A 3 i j • sl4F j) := by
  fin_cases i <;> fin_cases j <;>
    simp [sl4H, sl4F, CartanMatrix.A, sub_mul, mul_sub, eUnit_mul, two_smul] <;> abel

private lemma sl4_serre_aux (M : Fin 3 → Matrix (Fin 4) (Fin 4) ℚ)
    (hM : M = sl4E ∨ M = sl4F) (i j : Fin 3) :
    let _ : LieRing (Matrix (Fin 4) (Fin 4) ℚ) := LieRing.ofAssociativeRing
    let _ : LieAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ) := LieAlgebra.ofAssociativeAlgebra
    (ad ℚ (Matrix (Fin 4) (Fin 4) ℚ) (M i) ^ (-CartanMatrix.A 3 i j).toNat)
        ⁅M i, M j⁆ = 0 := by
  let _ : LieRing (Matrix (Fin 4) (Fin 4) ℚ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ) := LieAlgebra.ofAssociativeAlgebra
  rcases hM with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp [CartanMatrix.A, ad_apply, LieRing.of_associative_ring_bracket, sl4E, sl4F, eUnit_mul]

/-- Explicit nontriviality witness for type `AIII₃` over `ℚ`:
`TauCeti.graphPermA 3` is a nontrivial diagram involution of `CartanMatrix.A 3`, node `1` is fixed,
node `0` is not fixed, and `flatGen ℚ (CartanMatrix.A 3) (TauCeti.graphPermA 3) 0` is a nonzero
element of `fixedSubalgebra ℚ (CartanMatrix.A 3) (TauCeti.graphPermA 3) _`. -/
theorem typeAIII_three_witness :
    IsDiagramInvolution (CartanMatrix.A 3) (TauCeti.graphPermA 3) ∧
      TauCeti.graphPermA 3 ≠ 1 ∧
      isDiagramFixed (TauCeti.graphPermA 3) 1 ∧
      ¬ isDiagramFixed (TauCeti.graphPermA 3) 0 ∧
      flatGen ℚ (CartanMatrix.A 3) (TauCeti.graphPermA 3) 0 ∈
        fixedSubalgebra ℚ (CartanMatrix.A 3) (TauCeti.graphPermA 3)
          (typeAIII_isDiagramInvolution 3) ∧
      flatGen ℚ (CartanMatrix.A 3) (TauCeti.graphPermA 3) 0 ≠ 0 := by
  refine ⟨typeAIII_isDiagramInvolution 3, TauCeti.graphPermA_ne_one (by decide),
    by simp, by simp, flatGen_mem_fixedSubalgebra ℚ _ _ _ 0, ?_⟩
  intro hzero
  let _ : LieRing (Matrix (Fin 4) (Fin 4) ℚ) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ (Matrix (Fin 4) (Fin 4) ℚ) := LieAlgebra.ofAssociativeAlgebra
  have hsl4 : TauCeti.IsSerreSystem ℚ (CartanMatrix.A 3) sl4H sl4E sl4F :=
    { lie_H_H := sl4_lie_H_H
      lie_E_F_self := fun i => by
        simpa [LieRing.of_associative_ring_bracket] using sl4_lie_E_F i i
      lie_E_F_of_ne := fun i j hij => by
        simpa [LieRing.of_associative_ring_bracket, hij] using sl4_lie_E_F i j
      lie_H_E := sl4_lie_H_E
      lie_H_F := sl4_lie_H_F
      ad_pow_lie_E_E := sl4_serre_aux sl4E (Or.inl rfl)
      ad_pow_lie_F_F := sl4_serre_aux sl4F (Or.inr rfl) }
  have hmap := congrArg (TauCeti.serreLift hsl4) hzero
  have htau : TauCeti.graphPermA 3 0 = 2 := by
    rw [TauCeti.graphPermA_apply]; decide
  rw [flatGen, htau] at hmap
  change TauCeti.serreLift hsl4
      (TauCeti.serreF ℚ (CartanMatrix.A 3) 0 - TauCeti.serreE ℚ (CartanMatrix.A 3) 2) =
    TauCeti.serreLift hsl4 0 at hmap
  rw [map_sub, TauCeti.serreLift_serreF, TauCeti.serreLift_serreE, map_zero] at hmap
  have hentry : (sl4F 0 - sl4E 2) 1 0 = (0 : Matrix (Fin 4) (Fin 4) ℚ) 1 0 :=
    congrFun (congrFun hmap 1) 0
  simp [sl4F, sl4E, eUnit] at hentry

/-- Existence of a nontrivial diagram involution over `ℚ` with a fixed node, a non-fixed node,
and a nonzero fixed generator `flatGen ℚ C τ 0 ∈ fixedSubalgebra ℚ C τ hτ`. -/
theorem exists_nontrivial_quasiSplitPair_witness :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℤ) (τ : Equiv.Perm (Fin 3))
      (hτ : IsDiagramInvolution C τ),
      τ ≠ 1 ∧ isDiagramFixed τ 1 ∧ ¬ isDiagramFixed τ 0 ∧
        flatGen ℚ C τ 0 ∈ fixedSubalgebra ℚ C τ hτ ∧ flatGen ℚ C τ 0 ≠ 0 :=
  ⟨CartanMatrix.A 3, TauCeti.graphPermA 3, typeAIII_isDiagramInvolution 3,
    typeAIII_three_witness.2⟩

/-- Negative witness: `Equiv.swap (0 : Fin 3) 1` does not preserve `CartanMatrix.A 3`. -/
theorem not_quasiSplit_nonAut_perm_A3 :
    ¬ ∀ i j : Fin 3,
      CartanMatrix.A 3 (Equiv.swap (0 : Fin 3) 1 i) (Equiv.swap (0 : Fin 3) 1 j) =
        CartanMatrix.A 3 i j := by
  intro h; have h02 := h 0 2; revert h02; decide

/-- Negative witness: `Equiv.swap (0 : Fin 3) 1` is not a diagram involution of
`CartanMatrix.A 3`. -/
theorem not_isDiagramInvolution_A3_swap01 :
    ¬ IsDiagramInvolution (CartanMatrix.A 3) (Equiv.swap (0 : Fin 3) 1) := by
  intro h; exact not_quasiSplit_nonAut_perm_A3 h.cartan_tau_apply

end LieAlgebra
