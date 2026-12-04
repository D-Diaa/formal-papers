/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Pareto Eigenvalue Complementarity and Supportwise Decomposition

This module develops Pareto eigenvalues (`Matrix.IsParetoEigenvalue`, `Matrix.paretoSpectrum`) for
real square matrices over finite index types, Seeger's supportwise production decomposition
(`Matrix.ProducesPareto`, `Matrix.paretoSupportSpectrum`), characteristic-polynomial root bounds
and finiteness, and Baillon–Seeger regular supportwise production (`Matrix.RegularlyProducesPareto`,
`Matrix.IsRegularParetoEigenvalue`, `Matrix.regularParetoSpectrum`) under standard Lean axioms.

## Main declarations

- `Matrix.IsParetoEigenvalue`, `Matrix.isParetoEigenvalue_iff_exists_isLCPSolution`,
  `Matrix.paretoSpectrum`, `Matrix.paretoSpectrum_isEmpty`, `Matrix.paretoSpectrum_zero`,
  `Matrix.paretoSpectrum_one`.
- `Matrix.ProducesPareto`, `Matrix.paretoSupportSpectrum`, `Matrix.producesPareto_singleton_iff`,
  `Matrix.producesPareto_univ_iff`, `Matrix.isParetoEigenvalue_iff_exists_producesPareto`,
  `Matrix.paretoSpectrum_eq_iUnion`, `Matrix.ProducesPareto.submatrix_embedding`,
  `Matrix.isRoot_charpoly_of_producesPareto`, `Matrix.mem_roots_charpoly_of_producesPareto`,
  `Matrix.finite_paretoSupportSpectrum`, `Matrix.ncard_paretoSupportSpectrum_le_card`,
  `Matrix.finite_paretoSpectrum`, `Matrix.instFiniteParetoSpectrum`.
- `Matrix.RegularlyProducesPareto`, `Matrix.regularlyProducesPareto_singleton_iff`,
  `Matrix.regularlyProducesPareto_univ_iff`,
  `Matrix.regularlyProducesPareto_iff_forall_pos_eigenvector`,
  `Matrix.IsRegularParetoEigenvalue`, `Matrix.regularParetoSpectrum`,
  `Matrix.regularParetoSpectrum_subset_paretoSpectrum`, `Matrix.finite_regularParetoSpectrum`,
  `Matrix.instFiniteRegularParetoSpectrum`.
- `Matrix.producesPareto_one_fin_two`, `Matrix.regularParetoSpectrum_one_fin_two`.
-/

public section

noncomputable section

open Complementarity Polynomial

namespace Matrix

/-! ### 1. Pareto eigenvalues and the Pareto spectrum -/

section ParetoSpectrum

variable {ι : Type*} [Fintype ι]

/-- A real scalar `μ` is a **Pareto eigenvalue** of `A : Matrix ι ι ℝ` if there exists a nonzero
nonnegative vector `x : ι → ℝ` such that `A *ᵥ x - μ • x` is coordinatewise nonnegative and
orthogonal to `x`. -/
def IsParetoEigenvalue (A : Matrix ι ι ℝ) (μ : ℝ) : Prop :=
  ∃ x : ι → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (A *ᵥ x - μ • x) i) ∧
    x ⬝ᵥ (A *ᵥ x - μ • x) = 0

theorem isParetoEigenvalue_def (A : Matrix ι ι ℝ) (μ : ℝ) :
    A.IsParetoEigenvalue μ ↔
      ∃ x : ι → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (A *ᵥ x - μ • x) i) ∧
        x ⬝ᵥ (A *ᵥ x - μ • x) = 0 := Iff.rfl

@[grind =]
theorem isParetoEigenvalue_iff {A : Matrix ι ι ℝ} {μ : ℝ} :
    A.IsParetoEigenvalue μ ↔
      ∃ x : ι → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (A *ᵥ x - μ • x) i) ∧
        x ⬝ᵥ (A *ᵥ x - μ • x) = 0 := Iff.rfl

/-- Characterization of Pareto eigenvalues via nonzero solutions of `LCP(A - μ • 1, 0)`. -/
theorem isParetoEigenvalue_iff_exists_isLCPSolution [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℝ} :
    A.IsParetoEigenvalue μ ↔ ∃ x : ι → ℝ, x ≠ 0 ∧ IsLCPSolution (A - μ • 1) 0 x := by
  have hmv : ∀ x : ι → ℝ, (A - μ • (1 : Matrix ι ι ℝ)) *ᵥ x + 0 = A *ᵥ x - μ • x := fun x ↦ by
    rw [add_zero, sub_mulVec, smul_mulVec, one_mulVec]
  simp only [isParetoEigenvalue_iff, isLCPSolution_iff_dotProduct_eq_zero, hmv]

/-- The **Pareto spectrum** of `A : Matrix ι ι ℝ` is the set of all real Pareto eigenvalues of
`A`. -/
def paretoSpectrum (A : Matrix ι ι ℝ) : Set ℝ := {μ : ℝ | A.IsParetoEigenvalue μ}

theorem paretoSpectrum_def (A : Matrix ι ι ℝ) :
    A.paretoSpectrum = {μ : ℝ | A.IsParetoEigenvalue μ} := by rfl

@[simp, grind =]
theorem mem_paretoSpectrum_iff {A : Matrix ι ι ℝ} {μ : ℝ} :
    μ ∈ A.paretoSpectrum ↔ A.IsParetoEigenvalue μ := Iff.rfl

/-- Over an empty index type, the Pareto spectrum of any matrix is empty. -/
@[simp]
theorem paretoSpectrum_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) : A.paretoSpectrum = ∅ := by
  ext μ
  simp only [mem_paretoSpectrum_iff, isParetoEigenvalue_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, hx, -⟩
  exact hx (Subsingleton.elim x 0)

/-- Over a nonempty finite index type, the Pareto spectrum of the zero matrix is `{0}`. -/
@[simp]
theorem paretoSpectrum_zero [Nonempty ι] : (0 : Matrix ι ι ℝ).paretoSpectrum = {0} := by
  ext μ
  simp only [mem_paretoSpectrum_iff, isParetoEigenvalue_iff, zero_mulVec, zero_sub,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx_ne, hx_nn, hw_nn, hdot⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
    have hmul0 : x i₀ * (-(μ • x)) i₀ = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hx_nn j) (hw_nn j)) |>.mp hdot
        i₀ (Finset.mem_univ i₀)
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg, neg_eq_zero, mul_eq_zero] at hmul0
    exact (hmul0.resolve_left hi₀).resolve_right hi₀
  · rintro rfl
    let i₀ : ι := Classical.arbitrary ι
    exact ⟨fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h i₀).symm, fun _ ↦ zero_le_one,
      fun _ ↦ by simp, by simp⟩

/-- Over a nonempty finite index type, the Pareto spectrum of the identity matrix is `{1}`. -/
@[simp]
theorem paretoSpectrum_one [DecidableEq ι] [Nonempty ι] :
    (1 : Matrix ι ι ℝ).paretoSpectrum = {1} := by
  ext μ
  simp only [mem_paretoSpectrum_iff, isParetoEigenvalue_iff, one_mulVec, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx_ne, hx_nn, hw_nn, hdot⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
    have hmul0 : x i₀ * (x - μ • x) i₀ = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hx_nn j) (hw_nn j)) |>.mp hdot
        i₀ (Finset.mem_univ i₀)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at hmul0
    have hsub : x i₀ - μ * x i₀ = 0 := hmul0.resolve_left hi₀
    have h1 : 1 - μ = 0 := (mul_eq_zero.mp (by linarith : (1 - μ) * x i₀ = 0)).resolve_right hi₀
    linarith
  · rintro rfl
    let i₀ : ι := Classical.arbitrary ι
    exact ⟨fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h i₀).symm, fun _ ↦ zero_le_one,
      fun _ ↦ by simp, by simp⟩

end ParetoSpectrum

/-! ### 2. Supportwise production, Seeger's theorem, and finiteness -/

section SupportProduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite index subset `J : Finset ι` **produces** the Pareto eigenvalue `μ` for
`A : Matrix ι ι ℝ` if `J` is nonempty and `A_J` admits a strictly positive `μ`-eigenvector
`u : J → ℝ` with nonnegative outside slack `A_{Jᶜ, J} *ᵥ u ≥ 0`. -/
def ProducesPareto (A : Matrix ι ι ℝ) (J : Finset ι) (μ : ℝ) : Prop :=
  J.Nonempty ∧ ∃ u : J → ℝ, (∀ i, 0 < u i) ∧
    (A.submatrix (Subtype.val : J → ι) Subtype.val) *ᵥ u = μ • u ∧
    ∀ i : (Jᶜ : Finset ι),
      0 ≤ ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ u) i

theorem producesPareto_def (A : Matrix ι ι ℝ) (J : Finset ι) (μ : ℝ) :
    A.ProducesPareto J μ ↔
      J.Nonempty ∧ ∃ u : J → ℝ, (∀ i, 0 < u i) ∧
        (A.submatrix (Subtype.val : J → ι) Subtype.val) *ᵥ u = μ • u ∧
        ∀ i : (Jᶜ : Finset ι),
          0 ≤ ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ u) i := Iff.rfl

@[grind =]
theorem producesPareto_iff {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ} :
    A.ProducesPareto J μ ↔
      J.Nonempty ∧ ∃ u : J → ℝ, (∀ i, 0 < u i) ∧
        (A.submatrix (Subtype.val : J → ι) Subtype.val) *ᵥ u = μ • u ∧
        ∀ i : (Jᶜ : Finset ι),
          0 ≤ ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ u) i := Iff.rfl

/-- Any index subset producing a Pareto eigenvalue is nonempty. -/
theorem ProducesPareto.nonempty {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ}
    (h : A.ProducesPareto J μ) : J.Nonempty := h.1

@[simp]
theorem not_producesPareto_empty (A : Matrix ι ι ℝ) (μ : ℝ) : ¬ A.ProducesPareto ∅ μ :=
  fun h ↦ Finset.not_nonempty_empty h.nonempty

/-- The **support Pareto spectrum** of `A` on `J : Finset ι` is `{μ | A.ProducesPareto J μ}`. -/
def paretoSupportSpectrum (A : Matrix ι ι ℝ) (J : Finset ι) : Set ℝ :=
  {μ : ℝ | A.ProducesPareto J μ}

theorem paretoSupportSpectrum_def (A : Matrix ι ι ℝ) (J : Finset ι) :
    A.paretoSupportSpectrum J = {μ : ℝ | A.ProducesPareto J μ} := by rfl

@[simp, grind =]
theorem mem_paretoSupportSpectrum_iff {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ} :
    μ ∈ A.paretoSupportSpectrum J ↔ A.ProducesPareto J μ := Iff.rfl

@[simp]
theorem paretoSupportSpectrum_empty (A : Matrix ι ι ℝ) : A.paretoSupportSpectrum ∅ = ∅ := by
  ext μ; simp

/-- A singleton support `{i}` produces `μ` for `A` if and only if `μ = A i i` and all off-diagonal
entries in column `i` are nonnegative. -/
@[simp]
theorem producesPareto_singleton_iff (A : Matrix ι ι ℝ) (i : ι) (μ : ℝ) :
    A.ProducesPareto {i} μ ↔ μ = A i i ∧ ∀ j, j ≠ i → 0 ≤ A j i := by
  let i₀ : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self i⟩
  constructor
  · rintro ⟨-, u, hu_pos, heig, hslack⟩
    have hi₀ := congrFun heig i₀
    simp only [mulVec, dotProduct, Finset.univ_unique, Unique.default_eq i₀, Finset.sum_singleton,
      submatrix_apply, Pi.smul_apply, smul_eq_mul, i₀] at hi₀
    refine ⟨mul_right_cancel₀ (hu_pos i₀).ne' hi₀.symm, fun j hj ↦ ?_⟩
    have hjc : j ∈ ({i}ᶜ : Finset ι) := Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hj)
    have hs := hslack ⟨j, hjc⟩
    simp only [mulVec, dotProduct, Finset.univ_unique, Unique.default_eq i₀, Finset.sum_singleton,
      submatrix_apply, i₀] at hs
    exact nonneg_of_mul_nonneg_left hs (hu_pos i₀)
  · rintro ⟨rfl, hcol⟩
    refine ⟨Finset.singleton_nonempty i, fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_, ?_⟩
    · ext k
      rcases Subsingleton.elim k i₀ with rfl
      simp [mulVec, dotProduct, Finset.univ_unique, Unique.default_eq i₀, i₀]
    · intro k
      have hne : k.1 ≠ i := Finset.notMem_singleton.mp (Finset.mem_compl.mp k.2)
      simpa [mulVec, dotProduct, Finset.univ_unique, Unique.default_eq i₀, i₀] using hcol k.1 hne

/-- Over a nonempty finite index type, `Finset.univ` produces `μ` for `A` if and only if `A` admits
a strictly positive `μ`-eigenvector on `ι`. -/
theorem producesPareto_univ_iff [Nonempty ι] (A : Matrix ι ι ℝ) (μ : ℝ) :
    A.ProducesPareto Finset.univ μ ↔ ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = μ • x := by
  let e : ↥(Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  constructor
  · rintro ⟨-, u, hu_pos, heig, -⟩
    refine ⟨fun i ↦ u ⟨i, Finset.mem_univ i⟩, fun i ↦ hu_pos ⟨i, Finset.mem_univ i⟩, ?_⟩
    ext i
    have hi := congrFun heig ⟨i, Finset.mem_univ i⟩
    simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [← hi]
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  · rintro ⟨x, hx_pos, heig⟩
    refine ⟨Finset.univ_nonempty, fun j ↦ x j.1, fun j ↦ hx_pos j.1, ?_,
      fun k ↦ False.elim (by simpa using k.2)⟩
    ext j
    have hj := congrFun heig j.1
    simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    rw [← hj]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma mulVec_dite_mem (A : Matrix ι ι ℝ) (J : Finset ι) (u : J → ℝ) (i : ι) :
    (A *ᵥ fun j ↦ if hj : j ∈ J then u ⟨j, hj⟩ else 0) i = ∑ j : J, A i j.1 * u j := by
  simp only [mulVec, dotProduct, mul_dite, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ J), Finset.univ_eq_attach]
  · refine (Finset.sum_attach J fun j ↦ if hj : j ∈ J then A i j * u ⟨j, hj⟩ else 0).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rfl
    · exact (h j.2).elim
  · intro j _ hj; split_ifs; rfl

/-- **Seeger's support theorem**: `μ` is a Pareto eigenvalue of `A` if and only if some finite
support `J : Finset ι` produces `μ` for `A`. -/
theorem isParetoEigenvalue_iff_exists_producesPareto {A : Matrix ι ι ℝ} {μ : ℝ} :
    A.IsParetoEigenvalue μ ↔ ∃ J : Finset ι, A.ProducesPareto J μ := by
  constructor
  · rintro ⟨x, hx_ne, hx_nn, hw_nn, hdot⟩
    let J : Finset ι := Finset.univ.filter fun i ↦ 0 < x i
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
    have hJ : J.Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, lt_of_le_of_ne (hx_nn i₀) hi₀.symm⟩⟩
    have hx_eq : x = fun j ↦ if hj : j ∈ J then x j else 0 := by
      ext j; split_ifs with hj
      · rfl
      · exact le_antisymm (not_lt.mp fun hp ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩))
          (hx_nn j)
    have hmul0 : ∀ i, x i * (A *ᵥ x - μ • x) i = 0 := fun i ↦
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hx_nn j) (hw_nn j)) |>.mp hdot
        i (Finset.mem_univ i)
    refine ⟨J, hJ, fun j ↦ x j.1, fun j ↦ (Finset.mem_filter.mp j.2).2, ?_, ?_⟩
    · ext i
      have hi_pos : 0 < x i.1 := (Finset.mem_filter.mp i.2).2
      have hwi : (A *ᵥ x - μ • x) i.1 = 0 := (mul_eq_zero.mp (hmul0 i.1)).resolve_left hi_pos.ne'
      have hmv : (A *ᵥ x) i.1 =
          ((A.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι)) *ᵥ fun j : J ↦ x j.1) i := by
        conv_lhs => rw [hx_eq]
        exact mulVec_dite_mem A J (fun j ↦ x j.1) i.1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero, hmv] at hwi
      exact hwi
    · intro i
      have hiJ : i.1 ∉ J := Finset.mem_compl.mp i.2
      have hxi0 : x i.1 = 0 := by
        conv_lhs => rw [hx_eq]
        exact dite_eq_right_iff.mpr fun h ↦ (hiJ h).elim
      have hmv : (A *ᵥ x) i.1 = ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι)
          (Subtype.val : J → ι)) *ᵥ fun j : J ↦ x j.1) i := by
        conv_lhs => rw [hx_eq]
        exact mulVec_dite_mem A J (fun j ↦ x j.1) i.1
      have hwi := hw_nn i.1
      rwa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hxi0, mul_zero, sub_zero, hmv] at hwi
  · rintro ⟨J, ⟨i₀, hi₀⟩, u, hu_pos, heig, hslack⟩
    let x : ι → ℝ := fun i ↦ if hi : i ∈ J then u ⟨i, hi⟩ else 0
    have hx_i₀ : x i₀ = u ⟨i₀, hi₀⟩ := by dsimp only [x]; split_ifs; rfl
    have hx_ne : x ≠ 0 := fun h0 ↦ (hu_pos ⟨i₀, hi₀⟩).ne' (hx_i₀.symm.trans (congrFun h0 i₀))
    have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by
      dsimp only [x]; split_ifs with hi
      · exact (hu_pos ⟨i, hi⟩).le
      · exact le_rfl
    have hw_eq : ∀ i, (A *ᵥ x - μ • x) i =
        if hi : i ∈ J then 0
        else ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ u)
          ⟨i, Finset.mem_compl.mpr hi⟩ := by
      intro i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x, mulVec_dite_mem]
      split_ifs with hi
      · exact sub_eq_zero.mpr (congrFun heig ⟨i, hi⟩)
      · rw [mul_zero, sub_zero]; rfl
    refine ⟨x, hx_ne, hx_nn, fun i ↦ ?_, Finset.sum_eq_zero fun i _ ↦ ?_⟩
    · rw [hw_eq i]; split_ifs with hi
      · exact le_rfl
      · exact hslack ⟨i, Finset.mem_compl.mpr hi⟩
    · rw [hw_eq i]; dsimp only [x]; split_ifs <;> simp

/-- Supportwise union decomposition of the Pareto spectrum over all index subsets `J : Finset ι`. -/
theorem paretoSpectrum_eq_iUnion (A : Matrix ι ι ℝ) :
    A.paretoSpectrum = ⋃ J : Finset ι, A.paretoSupportSpectrum J := by
  ext μ
  simp only [mem_paretoSpectrum_iff, Set.mem_iUnion, mem_paretoSupportSpectrum_iff,
    isParetoEigenvalue_iff_exists_producesPareto]

/-- Principal submatrix restriction: if `J.map e` produces `μ` for `A` along an injection
`e : κ ↪ ι`, then `J` produces `μ` for `A.submatrix e e`. -/
theorem ProducesPareto.submatrix_embedding {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (e : κ ↪ ι) {J : Finset κ} {μ : ℝ}
    (h : A.ProducesPareto (J.map e) μ) :
    (A.submatrix e e).ProducesPareto J μ := by
  obtain ⟨hJe, w, hw_pos, heig, hslack⟩ := h
  let eJ : J ≃ ↥(J.map e) :=
    { toFun := fun j ↦ ⟨e j.1, Finset.mem_map_of_mem e j.2⟩
      invFun := fun k ↦ ⟨(Finset.mem_map.mp k.2).choose, (Finset.mem_map.mp k.2).choose_spec.1⟩
      left_inv := fun j ↦ Subtype.ext <| e.injective
        (Finset.mem_map.mp (Finset.mem_map_of_mem e j.2)).choose_spec.2
      right_inv := fun k ↦ Subtype.ext (Finset.mem_map.mp k.2).choose_spec.2 }
  refine ⟨Finset.map_nonempty.mp hJe, fun j ↦ w (eJ j), fun j ↦ hw_pos (eJ j), ?_, ?_⟩
  · ext i
    have hi := congrFun heig (eJ i)
    simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [← hi]
    exact Fintype.sum_equiv eJ _ _ fun _ ↦ rfl
  · intro i
    have hi_not : e i.1 ∉ J.map e := (Finset.mem_map' e).not.mpr (Finset.mem_compl.mp i.2)
    have hs := hslack ⟨e i.1, Finset.mem_compl.mpr hi_not⟩
    simp only [mulVec, dotProduct, submatrix_apply] at hs ⊢
    exact hs.trans_eq (Fintype.sum_equiv eJ _ _ fun _ ↦ rfl).symm

/-- Every Pareto eigenvalue produced by `J` is a root of `(A_J).charpoly`. -/
theorem isRoot_charpoly_of_producesPareto {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ}
    (h : A.ProducesPareto J μ) :
    (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly.IsRoot μ := by
  obtain ⟨⟨i₀, hi₀⟩, u, hu_pos, heig, -⟩ := h
  have hu_ne : u ≠ 0 := fun h0 ↦ (hu_pos ⟨i₀, hi₀⟩).ne' (congrFun h0 ⟨i₀, hi₀⟩)
  exact mem_spectrum_iff_isRoot_charpoly.mp
    (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu_ne, heig⟩)

/-- Every Pareto eigenvalue produced by `J` belongs to the root multiset of `(A_J).charpoly`. -/
theorem mem_roots_charpoly_of_producesPareto {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ}
    (h : A.ProducesPareto J μ) :
    μ ∈ (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly.roots :=
  (Polynomial.mem_roots (charpoly_monic _).ne_zero).mpr (isRoot_charpoly_of_producesPareto h)

/-- The support Pareto spectrum on any finite index subset `J` is finite. -/
theorem finite_paretoSupportSpectrum (A : Matrix ι ι ℝ) (J : Finset ι) :
    (A.paretoSupportSpectrum J).Finite :=
  (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly.roots.toFinset.finite_toSet.subset
    fun _ hμ ↦ Multiset.mem_toFinset.mpr (mem_roots_charpoly_of_producesPareto hμ)

/-- The number of distinct Pareto eigenvalues produced by `J` is at most `J.card`. -/
theorem ncard_paretoSupportSpectrum_le_card (A : Matrix ι ι ℝ) (J : Finset ι) :
    (A.paretoSupportSpectrum J).ncard ≤ J.card := by
  let p := (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly
  have hsub : A.paretoSupportSpectrum J ⊆ (p.roots.toFinset : Set ℝ) := fun _ hμ ↦
    Multiset.mem_toFinset.mpr (mem_roots_charpoly_of_producesPareto hμ)
  calc
    (A.paretoSupportSpectrum J).ncard ≤ (p.roots.toFinset : Set ℝ).ncard :=
      Set.ncard_le_ncard hsub p.roots.toFinset.finite_toSet
    _ = p.roots.toFinset.card := Set.ncard_coe_finset p.roots.toFinset
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ = Fintype.card J := charpoly_natDegree_eq_dim _
    _ = J.card := Fintype.card_coe J

end SupportProduction

section FiniteParetoSpectrum

variable {ι : Type*} [Fintype ι]

/-- Every real matrix over a finite index type has a finite Pareto spectrum. -/
theorem finite_paretoSpectrum (A : Matrix ι ι ℝ) : A.paretoSpectrum.Finite := by
  classical
  rw [paretoSpectrum_eq_iUnion]
  exact Set.finite_iUnion (finite_paretoSupportSpectrum A)

/-- `Finite` typeclass instance on the Pareto spectrum of a finite real square matrix. -/
instance instFiniteParetoSpectrum (A : Matrix ι ι ℝ) : Finite A.paretoSpectrum :=
  (finite_paretoSpectrum A).to_subtype

end FiniteParetoSpectrum

/-! ### 3. Regular supportwise production and regular Pareto eigenvalues -/

section RegularProduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite index subset `J : Finset ι` **regularly produces** `μ` for `A : Matrix ι ι ℝ` if `J`
is nonempty, `μ` has algebraic multiplicity `1` in `(A_J).charpoly`, and `A_J` admits a strictly
positive `μ`-eigenvector `u : J → ℝ` with strict outside slack `(A_{Jᶜ, J} *ᵥ u) i > 0`. -/
def RegularlyProducesPareto (A : Matrix ι ι ℝ) (J : Finset ι) (μ : ℝ) : Prop :=
  J.Nonempty ∧
    Polynomial.rootMultiplicity μ (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly = 1 ∧
    ∃ u : J → ℝ, (∀ i, 0 < u i) ∧
      (A.submatrix (Subtype.val : J → ι) Subtype.val) *ᵥ u = μ • u ∧
      ∀ i : (Jᶜ : Finset ι),
        0 < ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ u) i

theorem regularlyProducesPareto_def (A : Matrix ι ι ℝ) (J : Finset ι) (μ : ℝ) :
    A.RegularlyProducesPareto J μ ↔
      J.Nonempty ∧
        Polynomial.rootMultiplicity μ
          (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly = 1 ∧
        ∃ u : J → ℝ, (∀ i, 0 < u i) ∧
          (A.submatrix (Subtype.val : J → ι) Subtype.val) *ᵥ u = μ • u ∧
          ∀ i : (Jᶜ : Finset ι),
            0 < ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ u) i := Iff.rfl

@[grind =]
theorem regularlyProducesPareto_iff {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ} :
    A.RegularlyProducesPareto J μ ↔
      J.Nonempty ∧
        Polynomial.rootMultiplicity μ
          (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly = 1 ∧
        ∃ u : J → ℝ, (∀ i, 0 < u i) ∧
          (A.submatrix (Subtype.val : J → ι) Subtype.val) *ᵥ u = μ • u ∧
          ∀ i : (Jᶜ : Finset ι),
            0 < ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ u) i := Iff.rfl

/-- Regular supportwise production implies supportwise production. -/
theorem RegularlyProducesPareto.producesPareto {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ}
    (h : A.RegularlyProducesPareto J μ) : A.ProducesPareto J μ := by
  obtain ⟨hJ, -, u, hu_pos, heig, hslack⟩ := h
  exact ⟨hJ, u, hu_pos, heig, fun i ↦ (hslack i).le⟩

/-- Any support regularly producing a Pareto eigenvalue is nonempty. -/
theorem RegularlyProducesPareto.nonempty {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ}
    (h : A.RegularlyProducesPareto J μ) : J.Nonempty := h.1

/-- Any regularly produced Pareto eigenvalue has root multiplicity `1` in `(A_J).charpoly`. -/
theorem RegularlyProducesPareto.rootMultiplicity_eq_one {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ}
    (h : A.RegularlyProducesPareto J μ) :
    Polynomial.rootMultiplicity μ (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly = 1 :=
  h.2.1

@[simp]
theorem not_regularlyProducesPareto_empty (A : Matrix ι ι ℝ) (μ : ℝ) :
    ¬ A.RegularlyProducesPareto ∅ μ :=
  fun h ↦ Finset.not_nonempty_empty h.nonempty

/-- A singleton support `{i}` regularly produces `μ` for `A` if and only if `μ = A i i` and all
off-diagonal entries in column `i` are strictly positive. -/
@[simp]
theorem regularlyProducesPareto_singleton_iff (A : Matrix ι ι ℝ) (i : ι) (μ : ℝ) :
    A.RegularlyProducesPareto {i} μ ↔ μ = A i i ∧ ∀ j, j ≠ i → 0 < A j i := by
  let i₀ : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self i⟩
  have hchar : (A.submatrix (Subtype.val : ↥({i} : Finset ι) → ι) Subtype.val).charpoly =
      X - C (A i i) := by
    have hdiag : A.submatrix (Subtype.val : ↥({i} : Finset ι) → ι) Subtype.val =
        diagonal fun _ ↦ A i i := by
      refine Matrix.ext fun j k ↦ ?_
      rcases Subsingleton.elim j i₀ with rfl
      rcases Subsingleton.elim k i₀ with rfl
      simp [i₀]
    rw [hdiag, charpoly_diagonal]
    simp [Finset.univ_unique, Unique.default_eq i₀]
  constructor
  · rintro ⟨-, -, u, hu_pos, heig, hslack⟩
    have hi₀ := congrFun heig i₀
    simp only [mulVec, dotProduct, Finset.univ_unique, Unique.default_eq i₀, Finset.sum_singleton,
      submatrix_apply, Pi.smul_apply, smul_eq_mul, i₀] at hi₀
    refine ⟨mul_right_cancel₀ (hu_pos i₀).ne' hi₀.symm, fun j hj ↦ ?_⟩
    have hjc : j ∈ ({i}ᶜ : Finset ι) := Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hj)
    have hs := hslack ⟨j, hjc⟩
    simp only [mulVec, dotProduct, Finset.univ_unique, Unique.default_eq i₀, Finset.sum_singleton,
      submatrix_apply, i₀] at hs
    exact pos_of_mul_pos_left hs (hu_pos i₀).le
  · rintro ⟨rfl, hcol⟩
    refine ⟨Finset.singleton_nonempty i, hchar ▸ Polynomial.rootMultiplicity_X_sub_C_self,
      fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_, ?_⟩
    · ext k
      rcases Subsingleton.elim k i₀ with rfl
      simp [mulVec, dotProduct, Finset.univ_unique, Unique.default_eq i₀, i₀]
    · intro k
      have hne : k.1 ≠ i := Finset.notMem_singleton.mp (Finset.mem_compl.mp k.2)
      simpa [mulVec, dotProduct, Finset.univ_unique, Unique.default_eq i₀, i₀] using hcol k.1 hne

/-- Over a nonempty finite index type, `Finset.univ` regularly produces `μ` for `A` if and only if
`μ` has root multiplicity `1` in `A.charpoly` and `A` admits a strictly positive `μ`-eigenvector. -/
theorem regularlyProducesPareto_univ_iff [Nonempty ι] (A : Matrix ι ι ℝ) (μ : ℝ) :
    A.RegularlyProducesPareto Finset.univ μ ↔
      Polynomial.rootMultiplicity μ A.charpoly = 1 ∧
        ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = μ • x := by
  let e : ↥(Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hchar : (A.submatrix (Subtype.val : ↥(Finset.univ : Finset ι) → ι) Subtype.val).charpoly =
      A.charpoly := by
    change (reindex e.symm e.symm A).charpoly = A.charpoly
    exact charpoly_reindex e.symm A
  constructor
  · rintro ⟨hJ, hmult, u, hu_pos, heig, hslack⟩
    exact ⟨hchar ▸ hmult,
      (producesPareto_univ_iff A μ).mp ⟨hJ, u, hu_pos, heig, fun k ↦ (hslack k).le⟩⟩
  · rintro ⟨hmult, hx⟩
    obtain ⟨-, u, hu_pos, heig, -⟩ := (producesPareto_univ_iff A μ).mpr hx
    exact ⟨Finset.univ_nonempty, hchar.symm ▸ hmult, u, hu_pos, heig,
      fun k ↦ False.elim (by simpa using k.2)⟩

private lemma exists_smul_of_rootMultiplicity_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {μ : ℝ} (hmult : Polynomial.rootMultiplicity μ M.charpoly = 1)
    {u w : n → ℝ} (hu_ne : u ≠ 0) (hu : M *ᵥ u = μ • u) (hw : M *ᵥ w = μ • w) :
    ∃ c : ℝ, w = c • u := by
  let E := Module.End.eigenspace M.toLin' μ
  have hfin : Module.finrank ℝ E ≤ 1 := by
    have hle := LinearMap.finrank_eigenspace_le M.toLin' μ
    rwa [charpoly_toLin', hmult] at hle
  let u' : E := ⟨u, Module.End.mem_eigenspace_iff.mpr (by simpa using hu)⟩
  let w' : E := ⟨w, Module.End.mem_eigenspace_iff.mpr (by simpa using hw)⟩
  have hu'_ne : u' ≠ 0 := fun h0 ↦ hu_ne (congrArg Subtype.val h0)
  have hspan_fin : Module.finrank ℝ (Submodule.span ℝ ({u'} : Set E)) = 1 :=
    finrank_span_singleton hu'_ne
  have hE_fin : Module.finrank ℝ E = 1 :=
    le_antisymm hfin (hspan_fin ▸ Submodule.finrank_le _)
  have htop : Submodule.span ℝ ({u'} : Set E) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hspan_fin.trans hE_fin.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : w' ∈ _)
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Universal positive-eigenvector characterization of regular supportwise production: under root
multiplicity `1`, strict outside slack holds for some positive `μ`-eigenvector of `A_J` if and only
if it holds for every positive `μ`-eigenvector of `A_J`. -/
theorem regularlyProducesPareto_iff_forall_pos_eigenvector
    {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ} :
    A.RegularlyProducesPareto J μ ↔
      J.Nonempty ∧
        Polynomial.rootMultiplicity μ
          (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly = 1 ∧
        (∃ u : J → ℝ, (∀ i, 0 < u i) ∧
          (A.submatrix (Subtype.val : J → ι) Subtype.val) *ᵥ u = μ • u) ∧
        ∀ v : J → ℝ, (∀ i, 0 < v i) →
          (A.submatrix (Subtype.val : J → ι) Subtype.val) *ᵥ v = μ • v →
          ∀ i : (Jᶜ : Finset ι),
            0 < ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ v) i := by
  constructor
  · rintro ⟨hJ, hmult, u, hu_pos, hu_eig, hu_slack⟩
    refine ⟨hJ, hmult, ⟨u, hu_pos, hu_eig⟩, fun v hv_pos hv_eig ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := hJ
    have hu_ne : u ≠ 0 := fun h0 ↦ (hu_pos ⟨j₀, hj₀⟩).ne' (congrFun h0 ⟨j₀, hj₀⟩)
    obtain ⟨c, rfl⟩ := exists_smul_of_rootMultiplicity_eq_one hmult hu_ne hu_eig hv_eig
    have hc_pos : 0 < c := pos_of_mul_pos_left (hv_pos ⟨j₀, hj₀⟩) (hu_pos ⟨j₀, hj₀⟩).le
    intro i
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hc_pos (hu_slack i)
  · rintro ⟨hJ, hmult, ⟨u, hu_pos, hu_eig⟩, hforall⟩
    exact ⟨hJ, hmult, u, hu_pos, hu_eig, hforall u hu_pos hu_eig⟩

/-- A real scalar `μ` is a **regular Pareto eigenvalue** of `A : Matrix ι ι ℝ` if some finite
support `J : Finset ι` regularly produces `μ` for `A`. -/
def IsRegularParetoEigenvalue (A : Matrix ι ι ℝ) (μ : ℝ) : Prop :=
  ∃ J : Finset ι, A.RegularlyProducesPareto J μ

theorem isRegularParetoEigenvalue_def (A : Matrix ι ι ℝ) (μ : ℝ) :
    A.IsRegularParetoEigenvalue μ ↔ ∃ J : Finset ι, A.RegularlyProducesPareto J μ := Iff.rfl

@[grind =]
theorem isRegularParetoEigenvalue_iff {A : Matrix ι ι ℝ} {μ : ℝ} :
    A.IsRegularParetoEigenvalue μ ↔ ∃ J : Finset ι, A.RegularlyProducesPareto J μ := Iff.rfl

/-- Every regular Pareto eigenvalue is a Pareto eigenvalue. -/
theorem IsRegularParetoEigenvalue.isParetoEigenvalue {A : Matrix ι ι ℝ} {μ : ℝ}
    (h : A.IsRegularParetoEigenvalue μ) : A.IsParetoEigenvalue μ := by
  obtain ⟨J, hJ⟩ := h
  exact isParetoEigenvalue_iff_exists_producesPareto.mpr ⟨J, hJ.producesPareto⟩

/-- The **regular Pareto spectrum** of `A : Matrix ι ι ℝ` is the set of regular Pareto eigenvalues
of `A`. -/
def regularParetoSpectrum (A : Matrix ι ι ℝ) : Set ℝ :=
  {μ : ℝ | A.IsRegularParetoEigenvalue μ}

theorem regularParetoSpectrum_def (A : Matrix ι ι ℝ) :
    A.regularParetoSpectrum = {μ : ℝ | A.IsRegularParetoEigenvalue μ} := by rfl

@[simp, grind =]
theorem mem_regularParetoSpectrum_iff {A : Matrix ι ι ℝ} {μ : ℝ} :
    μ ∈ A.regularParetoSpectrum ↔ A.IsRegularParetoEigenvalue μ := Iff.rfl

/-- The regular Pareto spectrum is contained in the Pareto spectrum. -/
theorem regularParetoSpectrum_subset_paretoSpectrum (A : Matrix ι ι ℝ) :
    A.regularParetoSpectrum ⊆ A.paretoSpectrum :=
  fun _ h ↦ h.isParetoEigenvalue

/-- The regular Pareto spectrum of any finite real square matrix is finite. -/
theorem finite_regularParetoSpectrum (A : Matrix ι ι ℝ) : A.regularParetoSpectrum.Finite :=
  (finite_paretoSpectrum A).subset (regularParetoSpectrum_subset_paretoSpectrum A)

/-- `Finite` typeclass instance on the regular Pareto spectrum of a finite real square matrix. -/
instance instFiniteRegularParetoSpectrum (A : Matrix ι ι ℝ) : Finite A.regularParetoSpectrum :=
  (finite_regularParetoSpectrum A).to_subtype

end RegularProduction

/-! ### 4. Two-dimensional identity-matrix regularity sharpness benchmark -/

section IdentityBenchmark

private lemma finset_fin_two_cases (J : Finset (Fin 2)) :
    J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])

/-- Every nonempty index subset of `Fin 2` produces `1` for the `2 × 2` identity matrix. -/
theorem producesPareto_one_fin_two {J : Finset (Fin 2)} (hJ : J.Nonempty) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).ProducesPareto J 1 := by
  rcases finset_fin_two_cases J with rfl | rfl | rfl | rfl
  · exact (Finset.not_nonempty_empty hJ).elim
  · rw [producesPareto_singleton_iff]
    refine ⟨rfl, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all
  · rw [producesPareto_singleton_iff]
    refine ⟨rfl, fun j hj ↦ ?_⟩; fin_cases j <;> simp_all
  · rw [producesPareto_univ_iff]
    exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp⟩

/-- The `2 × 2` identity matrix has empty regular Pareto spectrum: singleton supports have zero
off-diagonal slack and `{0, 1}` has characteristic root multiplicity `2`. -/
theorem regularParetoSpectrum_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).regularParetoSpectrum = ∅ := by
  ext μ
  simp only [mem_regularParetoSpectrum_iff, isRegularParetoEigenvalue_iff,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨J, hJ⟩
  rcases finset_fin_two_cases J with rfl | rfl | rfl | rfl
  · exact not_regularlyProducesPareto_empty _ _ hJ
  · rw [regularlyProducesPareto_singleton_iff] at hJ
    have h10 := hJ.2 1 (by decide); simp at h10
  · rw [regularlyProducesPareto_singleton_iff] at hJ
    have h01 := hJ.2 0 (by decide); simp at h01
  · rw [regularlyProducesPareto_univ_iff] at hJ
    obtain ⟨hmult, x, hx_pos, heig⟩ := hJ
    have hx0 := congrFun heig 0
    simp only [one_mulVec, Pi.smul_apply, smul_eq_mul] at hx0
    have hμ1 : μ = 1 := by nlinarith [hx_pos 0, hx0]
    subst hμ1
    rw [charpoly_one, Fintype.card_fin] at hmult
    have hmult2 : Polynomial.rootMultiplicity (1 : ℝ) ((X - 1 : ℝ[X]) ^ 2) = 2 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_pow (1 : ℝ) 2
    omega

end IdentityBenchmark

end Matrix
