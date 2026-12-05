/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.CartanWeylSubspace
public import PaperLib.Geometry.Lie.HadamardSymmetricSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Diagonal and Block-Diagonal Weyl Chambers and Cross-Sections

This module constructs concrete Cartan subspaces, Weyl group identifications, closed Weyl chambers,
and continuous Weyl chamber cross-sections for three canonical classes of self-adjoint matrix Lie
groups inside `GL n ℂ`:

* **Full general linear group `GL(n)` (`⊤`)**: the diagonal Hermitian subspace
  `Matrix.diagHermSubmodule n` is a Cartan subspace
  (`Matrix.isCartanSubspace_top_diagHermSubmodule`),
  its Weyl group `W(GL(n), diag)` is canonically isomorphic to `Equiv.Perm n`
  (`Matrix.weylGroupTopDiagEquivPerm`), and the sorted-spectrum map `Matrix.specDiagMap` onto the
  antitone cone `Matrix.sortedDiagChamber k` defines a Weyl chamber cross-section
  `Matrix.sortedDiagWeylChamberCrossSection k`, with sharpness witness
  `Matrix.not_mem_sortedDiagChamber_unsorted_fin_two`.
* **Diagonal torus `Matrix.diagMatrixSubgroup n ℂ`**: its Hermitian Lie algebra equals
  `Matrix.diagHermSubmodule n` (`Matrix.hadamardSymmetricHermLieAlg_diagMatrixSubgroup_eq`), its
  Weyl group is `Subsingleton` (`Matrix.subsingleton_weylGroup_diag`), and the identity map is a
  Weyl chamber cross-section (`Matrix.diagTrivialWeylChamberCrossSection`).
* **Block-diagonal products `Matrix.blockDiagSubgroup m ℂ` (`∏_l GL(m l)`)**: its Hermitian Lie
  algebra equals `Matrix.blockDiagHermSubmodule m`
  (`Matrix.hadamardSymmetricHermLieAlg_blockDiagSubgroup_eq`), `Matrix.diagHermSubmodule (Σ l, m l)`
  is a Cartan subspace (`Matrix.isCartanSubspace_blockDiag`), its Weyl group is canonically
  isomorphic to `∀ l, Equiv.Perm (m l)` (`Matrix.weylGroupBlockDiagEquivPerm`), and blockwise
  spectral sorting defines `Matrix.blockDiagWeylChamberCrossSection`.

All proofs use only standard Lean axioms.

## Main declarations

* `Matrix.diagHermSubmodule`, `Matrix.diagRealMatrix`,
  `Matrix.isCartanSubspace_top_diagHermSubmodule`, `Matrix.isCartanSubspace_diagMatrixSubgroup`.
* `Matrix.permUnitaryGL`, `Matrix.hermConjGL_permUnitaryGL_diagRealMatrix`,
  `Matrix.weylGroupTopDiagEquivPerm`, `Matrix.weylGroupTopDiagEquivPerm_def`,
  `Matrix.weylGroupTopDiagEquivPerm_symm_apply`, `Matrix.weylGroupTopDiagEquivPerm_mk`,
  `Matrix.weylGroupTopDiagEquivPerm_symm_act`, `Matrix.weylGroupTopDiagEquivPerm_apply_act`,
  `Matrix.hermConjGL_eq_diagRealMatrix_weylGroupTopDiagEquivPerm`.
* `Matrix.sortedDiagChamber`, `Matrix.specDiagMap`, `Matrix.sortedDiagWeylChamberCrossSection`,
  `Matrix.sortedDiagWeylChamberCrossSection_def`,
  `Matrix.sortedDiagWeylChamberCrossSection_chamber`,
  `Matrix.sortedDiagWeylChamberCrossSection_map`,
  `Matrix.not_mem_sortedDiagChamber_unsorted_fin_two`.
* `Matrix.hadamardSymmetricHermLieAlg_diagMatrixSubgroup_eq`,
  `Matrix.hermConjGL_eq_self_of_mem_maxCompact_diag`, `Matrix.subsingleton_weylGroup_diag`,
  `Matrix.diagTrivialWeylChamberCrossSection`, `Matrix.diagTrivialWeylChamberCrossSection_def`,
  `Matrix.diagTrivialWeylChamberCrossSection_chamber`,
  `Matrix.diagTrivialWeylChamberCrossSection_map`.
* `Matrix.blockHermMatrix`, `Matrix.extractBlockHerm`, `Matrix.blockDiagHermSubmodule`,
  `Matrix.hadamardSymmetricHermLieAlg_blockDiagSubgroup_eq`, `Matrix.isCartanSubspace_blockDiag`,
  `Matrix.weylGroupBlockDiagEquivPerm`, `Matrix.weylGroupBlockDiagEquivPerm_def`,
  `Matrix.weylGroupBlockDiagEquivPerm_symm_apply`, `Matrix.weylGroupBlockDiagEquivPerm_mk`,
  `Matrix.weylGroupBlockDiagEquivPerm_apply_act`, `Matrix.weylGroupBlockDiagEquivPerm_symm_act`,
  `Matrix.blockDiagSortedChamber`, `Matrix.blockDiagSpecMap`,
  `Matrix.blockDiagWeylChamberCrossSection`, `Matrix.blockDiagWeylChamberCrossSection_def`,
  `Matrix.blockDiagWeylChamberCrossSection_chamber`,
  `Matrix.blockDiagWeylChamberCrossSection_map`, `Matrix.cartanWeylSubspace_fin_two_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Set TopologicalSpace PaperLib.Matrix
open scoped ComplexOrder MatrixOrder Topology

namespace Matrix

/-! ### 1. Diagonal Cartan Subspace and Weyl Group of `GL(n)` -/

section DiagonalAndGL

/-- Real subspace of diagonal Hermitian matrices `diag(n → ℝ) ≤ HermMatrix n`. -/
def diagHermSubmodule (n : Type*) : Submodule ℝ (HermMatrix n) where
  carrier := { X : HermMatrix n | ∀ i j : n, i ≠ j → X.val i j = 0 }
  add_mem' {X Y} hX hY i j hij := by simp [hX i j hij, hY i j hij]
  zero_mem' _ _ _ := by simp
  smul_mem' c {X} hX i j hij := by simp [hX i j hij]

/-- Definitional unfolding of `Matrix.diagHermSubmodule`. -/
theorem diagHermSubmodule_def (n : Type*) :
    (diagHermSubmodule n : Set (HermMatrix n)) =
      { X : HermMatrix n | ∀ i j : n, i ≠ j → X.val i j = 0 } := by
  rw [diagHermSubmodule]; rfl

/-- Membership characterization for `Matrix.diagHermSubmodule`. -/
@[simp]
theorem mem_diagHermSubmodule_iff {n : Type*} {X : HermMatrix n} :
    X ∈ diagHermSubmodule n ↔ ∀ i j : n, i ≠ j → X.val i j = 0 := by
  rw [← SetLike.mem_coe, diagHermSubmodule_def]; rfl

/-- A real diagonal matrix `Matrix.diagonal (fun i ↦ (p i : ℂ))` is Hermitian. -/
theorem isHermitian_diagReal {n : Type*} [DecidableEq n] (p : n → ℝ) :
    (Matrix.diagonal (fun i ↦ (p i : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp [hij, hji]

/-- Embed a real vector `p : n → ℝ` as a diagonal Hermitian matrix `diag(p)`. -/
def diagRealMatrix {n : Type*} [DecidableEq n] (p : n → ℝ) : HermMatrix n :=
  ⟨Matrix.diagonal (fun i ↦ (p i : ℂ)), isHermitian_diagReal p⟩

/-- Underlying matrix of `Matrix.diagRealMatrix p`. -/
@[simp]
theorem val_diagRealMatrix {n : Type*} [DecidableEq n] (p : n → ℝ) :
    (diagRealMatrix p).val = Matrix.diagonal (fun i ↦ (p i : ℂ)) := by
  rw [diagRealMatrix]

/-- Definitional unfolding of `Matrix.diagRealMatrix`. -/
theorem diagRealMatrix_def {n : Type*} [DecidableEq n] (p : n → ℝ) :
    diagRealMatrix p = ⟨Matrix.diagonal (fun i ↦ (p i : ℂ)), isHermitian_diagReal p⟩ :=
  HermMatrix.ext (val_diagRealMatrix p)

/-- Every real diagonal matrix `diagRealMatrix p` lies in `diagHermSubmodule n`. -/
theorem diagRealMatrix_mem_diagHermSubmodule {n : Type*} [DecidableEq n]
    (p : n → ℝ) : diagRealMatrix p ∈ diagHermSubmodule n := by
  rw [mem_diagHermSubmodule_iff, val_diagRealMatrix]
  exact fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij

private lemma herm_diag_im_zero {n : Type*} (X : HermMatrix n) (i : n) :
    (X.val i i).im = 0 := by
  have h : star (X.val i i) = X.val i i := congrFun (congrFun X.isHerm.eq i) i
  have him : -(X.val i i).im = (X.val i i).im := by
    simpa [Complex.star_def] using congrArg Complex.im h
  linarith

/-- Every element of `diagHermSubmodule n` is of the form `diagRealMatrix p`. -/
theorem eq_diagRealMatrix_of_mem_diagHermSubmodule {n : Type*} [DecidableEq n]
    {X : HermMatrix n} (hX : X ∈ diagHermSubmodule n) :
    X = diagRealMatrix (fun i ↦ (X.val i i).re) := by
  ext i j; rw [val_diagRealMatrix]
  by_cases hij : i = j
  · subst hij; simp [Complex.ext_iff, herm_diag_im_zero X i]
  · simp [mem_diagHermSubmodule_iff.mp hX i j hij, hij]

private lemma eq_diag_of_commute_diag {n : Type*} [Fintype n]
    {Z : HermMatrix n} (hcomm : ∀ X ∈ diagHermSubmodule n, Commute Z.val X.val) :
    Z ∈ diagHermSubmodule n := by
  classical
  rw [mem_diagHermSubmodule_iff]; intro i j hij
  have hc := congrFun (congrFun
    (hcomm _ (diagRealMatrix_mem_diagHermSubmodule (Pi.single j (1 : ℝ)))).eq i) j
  simpa [val_diagRealMatrix, Pi.single_eq_same, Pi.single_eq_of_ne hij] using hc

/-- `diagHermSubmodule n` is a Cartan subspace for `GL n ℂ` (`⊤`). -/
theorem isCartanSubspace_top_diagHermSubmodule (n : Type*) [Fintype n] [DecidableEq n] :
    IsCartanSubspace (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n) := by
  rw [isCartanSubspace_def]
  refine ⟨fun _ _ ↦ (mem_hadamardSymmetricHermLieAlg_iff).mpr fun _ ↦ Subgroup.mem_top _, ?_, ?_⟩
  · intro X hX Y hY
    rw [eq_diagRealMatrix_of_mem_diagHermSubmodule hX,
      eq_diagRealMatrix_of_mem_diagHermSubmodule hY, val_diagRealMatrix, val_diagRealMatrix]
    change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  · exact fun _ _ hcomm ↦ eq_diag_of_commute_diag hcomm

/-- `diagHermSubmodule n` is a Cartan subspace for the diagonal subgroup
`diagMatrixSubgroup n ℂ`. -/
theorem isCartanSubspace_diagMatrixSubgroup (n : Type*) [Fintype n] [DecidableEq n] :
    IsCartanSubspace (diagMatrixSubgroup n ℂ) (diagHermSubmodule n) := by
  rw [isCartanSubspace_def]
  refine ⟨fun X hX ↦ (mem_hadamardSymmetricHermLieAlg_iff).mpr fun t ↦ ?_, ?_, ?_⟩
  · rw [eq_diagRealMatrix_of_mem_diagHermSubmodule hX, val_diagRealMatrix,
      mem_diagMatrixSubgroup_iff, coe_expGL, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    exact fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij
  · exact ((isCartanSubspace_def _ _).mp (isCartanSubspace_top_diagHermSubmodule n)).2.1
  · exact fun _ _ hcomm ↦ eq_diag_of_commute_diag hcomm

/-- Permutation unitary homomorphism `Equiv.Perm n →* GL n ℂ` sending `σ` to `(σ⁻¹).permMatrix ℂ`,
which acts on diagonal matrices by `diag(p) ↦ diag(fun i ↦ p (σ⁻¹ i))`. -/
def permUnitaryGL (n : Type*) [Fintype n] [DecidableEq n] : Equiv.Perm n →* GL n ℂ where
  toFun σ := Units.mkOfMulEqOne (σ⁻¹.permMatrix ℂ) (σ.permMatrix ℂ) (by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one])
  map_one' := Units.ext (by simp)
  map_mul' σ τ := Units.ext (by
    change ((σ * τ)⁻¹.permMatrix ℂ) = (σ⁻¹.permMatrix ℂ) * (τ⁻¹.permMatrix ℂ)
    rw [_root_.mul_inv_rev, Matrix.permMatrix_mul])

/-- Definitional unfolding of `Matrix.permUnitaryGL`. -/
theorem permUnitaryGL_def {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    (permUnitaryGL n σ : Matrix n n ℂ) = σ⁻¹.permMatrix ℂ := by
  rw [permUnitaryGL]; rfl

/-- Underlying matrix of `Matrix.permUnitaryGL n σ`. -/
@[simp]
theorem coe_permUnitaryGL {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    (permUnitaryGL n σ : Matrix n n ℂ) = σ⁻¹.permMatrix ℂ :=
  permUnitaryGL_def σ

/-- Every permutation matrix `Matrix.permUnitaryGL n σ` is unitary. -/
theorem permUnitaryGL_mem_unitaryMatrixSubgroup {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : permUnitaryGL n σ ∈ unitaryMatrixSubgroup n := by
  rw [mem_unitaryMatrixSubgroup_iff, star_eq_conjTranspose, coe_permUnitaryGL,
    Matrix.conjTranspose_permMatrix, inv_inv, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Conjugation by `Matrix.permUnitaryGL n σ` permutes diagonal entries via `p ↦ p (σ⁻¹ ·)`. -/
@[simp]
theorem hermConjGL_permUnitaryGL_diagRealMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (p : n → ℝ) :
    hermConjGL (permUnitaryGL n σ) (diagRealMatrix p) = diagRealMatrix (fun i ↦ p (σ⁻¹ i)) := by
  ext i j
  rw [val_hermConjGL, coe_permUnitaryGL, Matrix.conjTranspose_permMatrix, inv_inv,
    val_diagRealMatrix, val_diagRealMatrix, Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ i)]
  · rw [Matrix.mul_diagonal]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Matrix.of_apply, ↓reduceIte, one_mul,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro k _ hk; rw [Matrix.mul_diagonal]
    simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.Perm.coe_inv, Option.mem_def,
      Option.some.injEq, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_eq_right_iff,
      Complex.ofReal_eq_zero]
    exact fun _ h ↦ False.elim (hk h.symm)
  · exact fun hi ↦ (hi (Finset.mem_univ _)).elim

private lemma diag_idempotent_trace_one_unique_index {n : Type*} [Fintype n]
    {d : n → ℝ} (hidem : ∀ j : n, d j * d j = d j) (htr : ∑ j : n, d j = 1) :
    ∃! j : n, d j = 1 := by
  classical
  have h01 : ∀ j : n, d j = 0 ∨ d j = 1 := fun j ↦ by
    rcases mul_eq_zero.mp (show d j * (d j - 1) = 0 by linarith [hidem j]) with h0 | h1
    exacts [Or.inl h0, Or.inr (sub_eq_zero.mp h1)]
  have hnonneg : ∀ j : n, 0 ≤ d j := fun j ↦ by rcases h01 j with h | h <;> linarith
  obtain ⟨j₀, hj₀⟩ : ∃ j : n, d j = 1 := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ j : n, d j = 0 := Finset.sum_eq_zero fun j _ ↦ (h01 j).resolve_right (hnone j)
    linarith
  refine ⟨j₀, hj₀, fun j₁ hj₁ ↦ ?_⟩
  by_contra hne
  have := Finset.add_sum_erase Finset.univ d (Finset.mem_univ j₀)
  have := Finset.add_sum_erase (Finset.univ.erase j₀) d
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩)
  have hsum_nn : 0 ≤ ∑ j ∈ (Finset.univ.erase j₀).erase j₁, d j :=
    Finset.sum_nonneg fun k _ ↦ hnonneg k
  linarith

private lemma extract_perm_of_normalizer_diag {n : Type*} [Fintype n] [DecidableEq n]
    {u : GL n ℂ} (huU : u ∈ unitaryMatrixSubgroup n)
    (huN : ∀ X : HermMatrix n, X ∈ diagHermSubmodule n → hermConjGL u X ∈ diagHermSubmodule n) :
    ∃ σ : Equiv.Perm n,
      ∀ i : n, hermConjGL u (diagRealMatrix (Pi.single i (1 : ℝ))) =
        diagRealMatrix (Pi.single (σ i) (1 : ℝ)) := by
  let E : n → HermMatrix n := fun i ↦ diagRealMatrix (Pi.single i (1 : ℝ))
  let D : n → HermMatrix n := fun i ↦ hermConjGL u (E i)
  have hD_diag : ∀ i : n, D i ∈ diagHermSubmodule n :=
    fun i ↦ huN (E i) (diagRealMatrix_mem_diagHermSubmodule _)
  have hD_mul (i₁ i₂ : n) : (D i₁).val * (D i₂).val =
      (u : Matrix n n ℂ) * ((E i₁).val * (E i₂).val) * (u : Matrix n n ℂ)ᴴ := by
    simp only [D, val_hermConjGL, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (u : Matrix n n ℂ)ᴴ (u : Matrix n n ℂ),
      conjTranspose_mul_self_of_mem_unitary huU, Matrix.one_mul]
  have hD_idem : ∀ i : n, (D i).val * (D i).val = (D i).val := fun i ↦ by
    have hE2 : (E i).val * (E i).val = (E i).val := by
      simp only [E, val_diagRealMatrix, Matrix.diagonal_mul_diagonal]
      congr 1; funext k; simp only [Pi.single_apply]; split_ifs <;> simp
    rw [hD_mul i i, hE2]; exact (val_hermConjGL u (E i)).symm
  have hD_tr : ∀ i : n, ∑ j : n, ((D i).val j j).re = 1 := fun i ↦ by
    have htrC : ((D i).val).trace = 1 := by
      simp only [D, val_hermConjGL]
      rw [Matrix.trace_mul_cycle, conjTranspose_mul_self_of_mem_unitary huU, Matrix.one_mul]
      simp [E, val_diagRealMatrix, Matrix.trace_diagonal, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)]
    simpa [Matrix.trace, Complex.re_sum] using congrArg Complex.re htrC
  have hD_entry_idem : ∀ i j : n, ((D i).val j j).re * ((D i).val j j).re = ((D i).val j j).re :=
    fun i j ↦ by
      have hmul := congrFun (congrFun (hD_idem i) j) j
      rw [eq_diagRealMatrix_of_mem_diagHermSubmodule (hD_diag i), val_diagRealMatrix,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hmul
      simpa using congrArg Complex.re hmul
  have huniq : ∀ i : n, ∃! j : n, ((D i).val j j).re = 1 :=
    fun i ↦ diag_idempotent_trace_one_unique_index (hD_entry_idem i) (hD_tr i)
  let f : n → n := fun i ↦ (huniq i).choose
  have hD_eq_E : ∀ i : n, D i = E (f i) := fun i ↦ by
    have hD_all (j : n) : ((D i).val j j).re = (Pi.single (f i) (1 : ℝ) : n → ℝ) j := by
      by_cases hj : j = f i
      · subst hj; simp only [Pi.single_eq_same]; exact (huniq i).choose_spec.1
      · have h01 : ((D i).val j j).re = 0 ∨ ((D i).val j j).re = 1 := by
          rcases mul_eq_zero.mp (show ((D i).val j j).re * (((D i).val j j).re - 1) = 0 by
            linarith [hD_entry_idem i j]) with h0 | h1
          exacts [Or.inl h0, Or.inr (sub_eq_zero.mp h1)]
        simp [hj, h01.resolve_right fun heq ↦ hj ((huniq i).choose_spec.2 j heq)]
    calc D i = diagRealMatrix (fun j ↦ ((D i).val j j).re) :=
          eq_diagRealMatrix_of_mem_diagHermSubmodule (hD_diag i)
      _ = diagRealMatrix (Pi.single (f i) (1 : ℝ)) := by congr 1; funext j; exact hD_all j
  have hfinj : Function.Injective f := fun i₁ i₂ hfeq ↦ by
    by_contra hne
    have hE0 : (E i₁).val * (E i₂).val = 0 := by
      ext r c; simp only [E, val_diagRealMatrix, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply,
        Pi.single_apply, Matrix.zero_apply]
      split_ifs with hrc h1 h2
      · subst hrc; exact absurd (h1.symm.trans h2) hne
      all_goals simp
    have hD0 : (D i₁).val * (D i₂).val = 0 := by
      rw [hD_mul i₁ i₂, hE0, Matrix.mul_zero, Matrix.zero_mul]
    rw [hD_eq_E i₁, hD_eq_E i₂, hfeq] at hD0
    have hdiag := congrFun (congrFun hD0 (f i₂)) (f i₂)
    simp [E, val_diagRealMatrix] at hdiag
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩),
    hD_eq_E⟩

private lemma diagHermSubmodule_eq_span_single {n : Type*} [Fintype n] [DecidableEq n]
    {X : HermMatrix n} (hX : X ∈ diagHermSubmodule n) :
    X = ∑ i : n, (X.val i i).re • diagRealMatrix (Pi.single i (1 : ℝ)) := by
  ext r c; conv_lhs => rw [eq_diagRealMatrix_of_mem_diagHermSubmodule hX]
  rw [val_diagRealMatrix]
  have hsum : (∑ i : n, (X.val i i).re • diagRealMatrix (Pi.single i (1 : ℝ))).val =
      ∑ i : n, (X.val i i).re • (diagRealMatrix (Pi.single i (1 : ℝ))).val := by
    clear hX; induction (Finset.univ : Finset n) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]; simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul]
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte]; rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hxr; simp [Pi.single_apply, hxr.symm]
    · exact fun hr ↦ (hr (Finset.mem_univ _)).elim
  · simp [hrc]

private lemma eq_of_diagRealMatrix_single_eq {n : Type*} [DecidableEq n] {a b : n}
    (h : diagRealMatrix (Pi.single a (1 : ℝ)) = diagRealMatrix (Pi.single b (1 : ℝ))) :
    a = b := by
  have h0 := congrArg (fun M : HermMatrix n ↦ (M.val b b).re) h
  simp only [val_diagRealMatrix, Matrix.diagonal_apply_eq, Pi.single_apply] at h0
  by_cases hab : b = a
  · exact hab.symm
  · simp [hab] at h0

private def topDiagToPerm {n : Type*} [Fintype n] [DecidableEq n]
    (u : weylNormalizer (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n)) : Equiv.Perm n :=
  (extract_perm_of_normalizer_diag
    ((mem_hadamardSymmetricMaxCompact_iff _ _).mp u.1.2).2
    (mem_weylNormalizer_iff.mp u.2)).choose

private lemma topDiagToPerm_spec {n : Type*} [Fintype n] [DecidableEq n]
    (u : weylNormalizer (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n)) (i : n) :
    hermConjGL u.1.1 (diagRealMatrix (Pi.single i (1 : ℝ))) =
      diagRealMatrix (Pi.single (topDiagToPerm u i) (1 : ℝ)) :=
  (extract_perm_of_normalizer_diag
    ((mem_hadamardSymmetricMaxCompact_iff _ _).mp u.1.2).2
    (mem_weylNormalizer_iff.mp u.2)).choose_spec i

private def topDiagToPermHom (n : Type*) [Fintype n] [DecidableEq n] :
    weylNormalizer (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n) →* Equiv.Perm n where
  toFun := topDiagToPerm
  map_one' := by
    ext i
    have hs := topDiagToPerm_spec
      (1 : weylNormalizer (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n)) i
    change hermConjGL (1 : GL n ℂ) (diagRealMatrix (Pi.single i (1 : ℝ))) =
      diagRealMatrix (Pi.single (topDiagToPerm 1 i) (1 : ℝ)) at hs
    rw [hermConjGL_one] at hs
    exact (eq_of_diagRealMatrix_single_eq hs).symm
  map_mul' u v := by
    ext i
    have huv := topDiagToPerm_spec (u * v) i
    change hermConjGL (u.1.1 * v.1.1) (diagRealMatrix (Pi.single i (1 : ℝ))) =
      diagRealMatrix (Pi.single (topDiagToPerm (u * v) i) (1 : ℝ)) at huv
    rw [hermConjGL_mul, topDiagToPerm_spec v i, topDiagToPerm_spec u (topDiagToPerm v i)] at huv
    exact (eq_of_diagRealMatrix_single_eq huv).symm

private def topDiagPermNormalizer (n : Type*) [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) :
    weylNormalizer (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n) :=
  ⟨⟨permUnitaryGL n σ, (mem_hadamardSymmetricMaxCompact_iff _ _).mpr
    ⟨Subgroup.mem_top _, permUnitaryGL_mem_unitaryMatrixSubgroup σ⟩⟩, by
    rw [mem_weylNormalizer_iff]; intro X hX
    rw [eq_diagRealMatrix_of_mem_diagHermSubmodule hX, hermConjGL_permUnitaryGL_diagRealMatrix]
    exact diagRealMatrix_mem_diagHermSubmodule _⟩

private lemma topDiagToPermHom_permUnitary (n : Type*) [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) :
    topDiagToPermHom n (topDiagPermNormalizer n σ) = σ := by
  ext i
  have hs := topDiagToPerm_spec (topDiagPermNormalizer n σ) i
  change hermConjGL (permUnitaryGL n σ) (diagRealMatrix (Pi.single i (1 : ℝ))) =
    diagRealMatrix (Pi.single (topDiagToPermHom n (topDiagPermNormalizer n σ) i) (1 : ℝ)) at hs
  rw [hermConjGL_permUnitaryGL_diagRealMatrix] at hs
  have hsingle : (fun j : n ↦ (Pi.single i (1 : ℝ) : n → ℝ) (σ⁻¹ j)) =
      (Pi.single (σ i) (1 : ℝ) : n → ℝ) := by
    funext j; simp only [Pi.single_apply]
    by_cases hj : j = σ i
    · subst hj; simp
    · simp [hj, show (Equiv.symm σ) j ≠ i from
        fun h ↦ hj (by have := congrArg σ h; simpa using this)]
  rw [hsingle] at hs
  exact (eq_of_diagRealMatrix_single_eq hs).symm

private lemma ker_topDiagToPermHom (n : Type*) [Fintype n] [DecidableEq n] :
    (topDiagToPermHom n).ker =
      weylCentralizer (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n) := by
  ext u
  rw [MonoidHom.mem_ker, mem_weylCentralizer_iff]
  refine ⟨fun h X hX ↦ ?_, fun h ↦ ?_⟩
  · have hsingle (i : n) : hermConjGL u.1.1 (diagRealMatrix (Pi.single i (1 : ℝ))) =
        diagRealMatrix (Pi.single i (1 : ℝ)) := by
      have hid : topDiagToPerm u i = i := congrArg (fun p : Equiv.Perm n ↦ p i) h
      simpa [hid] using topDiagToPerm_spec u i
    rw [diagHermSubmodule_eq_span_single hX]
    clear hX; induction (Finset.univ : Finset n) using Finset.induction_on with
    | empty =>
        have : hermConjGL u.1.1 (0 : HermMatrix n) = 0 := by ext r c; simp
        simpa using this
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, hermConjGL_add, hermConjGL_smul, hsingle a, ih]
  · ext i
    have hs := topDiagToPerm_spec u i
    rw [h _ (diagRealMatrix_mem_diagHermSubmodule (Pi.single i (1 : ℝ)))] at hs
    exact (eq_of_diagRealMatrix_single_eq hs).symm

/-- The Weyl group `W = N_K(diag) / Z_K(diag)` of `GL(n)` (`⊤`) is isomorphic to `Equiv.Perm n`. -/
def weylGroupTopDiagEquivPerm (n : Type*) [Fintype n] [DecidableEq n] :
    WeylGroup (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n) ≃* Equiv.Perm n :=
  (QuotientGroup.quotientMulEquivOfEq (ker_topDiagToPermHom n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (topDiagToPermHom n)
      fun σ ↦ ⟨topDiagPermNormalizer n σ, topDiagToPermHom_permUnitary n σ⟩)

private lemma weylGroupTopDiagEquivPerm_mk_perm (n : Type*) [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) :
    weylGroupTopDiagEquivPerm n (QuotientGroup.mk (topDiagPermNormalizer n σ)) = σ := by
  dsimp only [weylGroupTopDiagEquivPerm, MulEquiv.trans_apply]
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact topDiagToPermHom_permUnitary n σ

/-- Inverse of `Matrix.weylGroupTopDiagEquivPerm` sends `σ` to the coset of
`permUnitaryGL n σ`. -/
@[simp]
theorem weylGroupTopDiagEquivPerm_symm_apply (n : Type*) [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) :
    (weylGroupTopDiagEquivPerm n).symm σ =
      QuotientGroup.mk
        ⟨⟨permUnitaryGL n σ, (mem_hadamardSymmetricMaxCompact_iff _ _).mpr
          ⟨Subgroup.mem_top _, permUnitaryGL_mem_unitaryMatrixSubgroup σ⟩⟩,
         mem_weylNormalizer_iff.mpr fun X hX ↦ by
           rw [eq_diagRealMatrix_of_mem_diagHermSubmodule hX,
             hermConjGL_permUnitaryGL_diagRealMatrix]
           exact diagRealMatrix_mem_diagHermSubmodule _⟩ :=
  (MulEquiv.symm_apply_eq (weylGroupTopDiagEquivPerm n)).mpr
    (weylGroupTopDiagEquivPerm_mk_perm n σ).symm

/-- `Matrix.weylGroupTopDiagEquivPerm` sends the coset of `permUnitaryGL n σ` to `σ`. -/
@[simp]
theorem weylGroupTopDiagEquivPerm_mk (n : Type*) [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n)
    (hK : permUnitaryGL n σ ∈ hadamardSymmetricMaxCompact (⊤ : Subgroup (GL n ℂ)))
    (hN : (⟨permUnitaryGL n σ, hK⟩ :
      hadamardSymmetricMaxCompact (⊤ : Subgroup (GL n ℂ))) ∈
      weylNormalizer (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n)) :
    weylGroupTopDiagEquivPerm n (QuotientGroup.mk ⟨⟨permUnitaryGL n σ, hK⟩, hN⟩) = σ :=
  weylGroupTopDiagEquivPerm_mk_perm n σ

/-- Action of `(weylGroupTopDiagEquivPerm n).symm σ` on diagonal Hermitian matrices. -/
theorem weylGroupTopDiagEquivPerm_symm_act (n : Type*) [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (p : n → ℝ) :
    (weylGroupActHom (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n)
      ((weylGroupTopDiagEquivPerm n).symm σ)
      ⟨diagRealMatrix p, diagRealMatrix_mem_diagHermSubmodule p⟩ : HermMatrix n) =
      diagRealMatrix (fun i ↦ p (σ⁻¹ i)) := by
  rw [weylGroupTopDiagEquivPerm_symm_apply, weylGroupActHom_mk]
  exact hermConjGL_permUnitaryGL_diagRealMatrix σ p

/-- Action of `w : WeylGroup ⊤ (diagHermSubmodule n)` on diagonal Hermitian matrices via
`weylGroupTopDiagEquivPerm`. -/
theorem weylGroupTopDiagEquivPerm_apply_act (n : Type*) [Fintype n] [DecidableEq n]
    (w : WeylGroup (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n)) (p : n → ℝ) :
    (weylGroupActHom (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n) w
      ⟨diagRealMatrix p, diagRealMatrix_mem_diagHermSubmodule p⟩ : HermMatrix n) =
      diagRealMatrix (fun i ↦ p ((weylGroupTopDiagEquivPerm n w)⁻¹ i)) := by
  simpa only [MulEquiv.symm_apply_apply] using
    weylGroupTopDiagEquivPerm_symm_act n (weylGroupTopDiagEquivPerm n w) p

/-- Unfolding characterization of `Matrix.weylGroupTopDiagEquivPerm`: `w` maps to `σ` iff
`w` acts on `diagHermSubmodule n` via `diag(p) ↦ diag(p ∘ σ⁻¹)`. -/
theorem weylGroupTopDiagEquivPerm_def (n : Type*) [Fintype n] [DecidableEq n]
    (w : WeylGroup (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n)) (σ : Equiv.Perm n) :
    weylGroupTopDiagEquivPerm n w = σ ↔
      ∀ p : n → ℝ,
        (weylGroupActHom (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n) w
          ⟨diagRealMatrix p, diagRealMatrix_mem_diagHermSubmodule p⟩ : HermMatrix n) =
          diagRealMatrix (fun i ↦ p (σ⁻¹ i)) := by
  refine ⟨fun h p ↦ h ▸ weylGroupTopDiagEquivPerm_apply_act n w p, fun h ↦ ?_⟩
  rw [← (weylGroupTopDiagEquivPerm n).apply_symm_apply σ, EquivLike.apply_eq_iff_eq]
  apply weylGroupActHom_injective (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n)
  ext ⟨X, hX⟩ i j
  obtain ⟨p, rfl⟩ : ∃ p, X = diagRealMatrix p :=
    ⟨_, eq_diagRealMatrix_of_mem_diagHermSubmodule hX⟩
  exact congrArg (fun M : HermMatrix n ↦ M.val i j)
    ((h p).trans (weylGroupTopDiagEquivPerm_symm_act n σ p).symm)

/-- Conjugation by a normalizer element `u` on diagonal matrices equals permuting by
`weylGroupTopDiagEquivPerm n (QuotientGroup.mk u)`. -/
theorem hermConjGL_eq_diagRealMatrix_weylGroupTopDiagEquivPerm {n : Type*} [Fintype n]
    [DecidableEq n]
    (u : weylNormalizer (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n)) (p : n → ℝ) :
    hermConjGL u.1.1 (diagRealMatrix p) =
      diagRealMatrix (fun i ↦ p ((weylGroupTopDiagEquivPerm n (QuotientGroup.mk u))⁻¹ i)) := by
  rw [← weylGroupActHom_mk (⊤ : Subgroup (GL n ℂ)) (diagHermSubmodule n) u
    ⟨diagRealMatrix p, diagRealMatrix_mem_diagHermSubmodule p⟩]
  exact weylGroupTopDiagEquivPerm_apply_act n (QuotientGroup.mk u) p

/-! ### 2. Sorted Weyl Chamber and Continuous Orbit Selector for `GL(Fin k)` -/

/-- Closed Weyl chamber `C = diag(ℝ^k_↓)` inside `diagHermSubmodule (Fin k)`. -/
def sortedDiagChamber (k : ℕ) : Set (HermMatrix (Fin k)) :=
  { X : HermMatrix (Fin k) |
    X ∈ diagHermSubmodule (Fin k) ∧ Antitone (fun i : Fin k ↦ (X.val i i).re) }

/-- Definitional unfolding of `Matrix.sortedDiagChamber`. -/
theorem sortedDiagChamber_def (k : ℕ) :
    sortedDiagChamber k =
      { X : HermMatrix (Fin k) |
        X ∈ diagHermSubmodule (Fin k) ∧ Antitone (fun i : Fin k ↦ (X.val i i).re) } := by
  rw [sortedDiagChamber]

/-- Membership characterization for `Matrix.sortedDiagChamber`. -/
@[simp]
theorem mem_sortedDiagChamber_iff {k : ℕ} {X : HermMatrix (Fin k)} :
    X ∈ sortedDiagChamber k ↔
      X ∈ diagHermSubmodule (Fin k) ∧ Antitone (fun i : Fin k ↦ (X.val i i).re) := by
  rw [sortedDiagChamber_def]; rfl

/-- A real diagonal matrix `diagRealMatrix p` lies in `sortedDiagChamber k` iff `Antitone p`. -/
theorem diagRealMatrix_mem_sortedDiagChamber_iff {k : ℕ} {p : Fin k → ℝ} :
    diagRealMatrix p ∈ sortedDiagChamber k ↔ Antitone p := by
  simp only [mem_sortedDiagChamber_iff, diagRealMatrix_mem_diagHermSubmodule, true_and,
    val_diagRealMatrix, Matrix.diagonal_apply_eq, Complex.ofReal_re]

/-- Sharpness witness: the unsorted diagonal Hermitian matrix `diag(1, 3)` does not belong to
`sortedDiagChamber 2`. -/
theorem not_mem_sortedDiagChamber_unsorted_fin_two :
    diagRealMatrix ![1, 3] ∉ sortedDiagChamber 2 := by
  rw [diagRealMatrix_mem_sortedDiagChamber_iff]
  intro hant
  have hle : (![1, 3] : Fin 2 → ℝ) 1 ≤ (![1, 3] : Fin 2 → ℝ) 0 := hant (Fin.zero_le 1)
  norm_num at hle

/-- Canonical `spec`-to-diagonal map `s(X) = diag(spec(X))` for Hermitian matrices on `Fin k`. -/
def specDiagMap (k : ℕ) (X : HermMatrix (Fin k)) : HermMatrix (Fin k) :=
  diagRealMatrix (fun i : Fin k ↦ X.isHerm.eigenvalues₀ (i.cast (Fintype.card_fin k).symm))

/-- Definitional unfolding of `Matrix.specDiagMap`. -/
theorem specDiagMap_def (k : ℕ) (X : HermMatrix (Fin k)) :
    specDiagMap k X =
      diagRealMatrix (fun i : Fin k ↦ X.isHerm.eigenvalues₀ (i.cast (Fintype.card_fin k).symm)) :=
  by rw [specDiagMap]

/-- `Matrix.specDiagMap k X` always belongs to `Matrix.sortedDiagChamber k`. -/
theorem specDiagMap_mem_sortedDiagChamber (k : ℕ) (X : HermMatrix (Fin k)) :
    specDiagMap k X ∈ sortedDiagChamber k := by
  rw [specDiagMap_def, diagRealMatrix_mem_sortedDiagChamber_iff]
  exact fun _ _ hij ↦ X.isHerm.eigenvalues₀_antitone hij

private lemma continuous_hermMatrix_of_entry {α n : Type*} [TopologicalSpace α] [Fintype n]
    (f : α → HermMatrix n) (hf : ∀ r c : n, Continuous fun a ↦ (f a).val r c) :
    Continuous f := by
  have heq : f = fun a ↦ HermMatrix.hermitianizeCLM (fun r c ↦ (f a).val r c) := by
    funext a; apply HermMatrix.ext
    rw [HermMatrix.hermitianizeCLM_apply, show Matrix.of (fun r c ↦ (f a).val r c) = (f a).val
      from Matrix.ext fun _ _ ↦ rfl, HermMatrix.val_hermitianize_of_isHermitian (f a).isHerm]
  exact heq ▸ HermMatrix.hermitianizeCLM.continuous.comp
    (continuous_pi fun r ↦ continuous_pi fun c ↦ hf r c)

/-- The sorted-spectrum map `Matrix.specDiagMap k` is continuous on `HermMatrix (Fin k)`. -/
theorem continuous_specDiagMap (k : ℕ) : Continuous (specDiagMap k) := by
  have heig : Continuous (fun X : HermMatrix (Fin k) ↦ fun i : Fin k ↦
      X.isHerm.eigenvalues₀ (i.cast (Fintype.card_fin k).symm)) :=
    continuous_pi fun i ↦ ((continuous_apply (i.cast (Fintype.card_fin k).symm)).comp
      (Matrix.continuous_eigenvalues₀ (n := Fin k) (𝕜 := ℂ))).comp
      (Continuous.subtype_mk HermMatrix.continuous_val fun X ↦ X.isHerm)
  refine continuous_hermMatrix_of_entry _ fun r c ↦ ?_
  simp only [specDiagMap_def, val_diagRealMatrix]
  by_cases hrc : r = c
  · subst hrc; simp only [Matrix.diagonal_apply_eq]
    exact Complex.continuous_ofReal.comp ((continuous_apply r).comp heig)
  · simp [Matrix.diagonal_apply_ne _ hrc, continuous_const]

private lemma charpoly_hermConjGL {k : ℕ} (u : GL (Fin k) ℂ) (X : Matrix (Fin k) (Fin k) ℂ) :
    ((u : Matrix (Fin k) (Fin k) ℂ) * X *
      ((u⁻¹ : GL (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ)).charpoly = X.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

private lemma herm_spec_eq_of_unitary_conj {k : ℕ} {X Y : HermMatrix (Fin k)}
    {u : GL (Fin k) ℂ} (hu : u ∈ unitaryMatrixSubgroup (Fin k)) (hY : Y = hermConjGL u X) :
    specDiagMap k Y = specDiagMap k X := by
  have hcp : Y.val.charpoly = X.val.charpoly := by
    rw [hY, val_hermConjGL, ← coe_inv_eq_conjTranspose_of_mem_unitary hu]
    exact charpoly_hermConjGL u X.val
  have heig : Y.isHerm.eigenvalues₀ = X.isHerm.eigenvalues₀ := List.ofFn_injective <| by
    rw [← Y.isHerm.sort_roots_charpoly_eq_eigenvalues₀, hcp,
      X.isHerm.sort_roots_charpoly_eq_eigenvalues₀]
  simp [specDiagMap_def, heig]

private lemma specDiagMap_eq_self_of_mem_sortedDiagChamber {k : ℕ} {Y : HermMatrix (Fin k)}
    (hY : Y ∈ sortedDiagChamber k) : specDiagMap k Y = Y := by
  rw [mem_sortedDiagChamber_iff] at hY
  let p : Fin k → ℝ := fun i ↦ (Y.val i i).re
  have hYd : Y = diagRealMatrix p := eq_diagRealMatrix_of_mem_diagHermSubmodule hY.1
  have hroots : Y.val.charpoly.roots.map Complex.re = Multiset.ofList (List.ofFn p) := by
    rw [hYd, val_diagRealMatrix, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton,
      Multiset.map_map, Function.comp_def, Complex.ofReal_re]
    exact Fin.univ_val_map p
  have hsort : List.ofFn Y.isHerm.eigenvalues₀ = List.ofFn p := by
    rw [← Y.isHerm.sort_roots_charpoly_eq_eigenvalues₀]
    change ((Y.val.charpoly.roots.map Complex.re).sort (· ≥ ·)) = List.ofFn p
    rw [hroots, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise
      (by simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hY.2.sortedGE_ofFn)
  have heig : (fun i : Fin k ↦ Y.isHerm.eigenvalues₀ (i.cast (Fintype.card_fin k).symm)) = p := by
    funext i
    have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hsort
    simpa [i.isLt] using hget
  rw [specDiagMap_def, heig, ← hYd]

/-- For every `X : HermMatrix (Fin k)`, `Matrix.specDiagMap k X` lies in the `U(k)`-orbit
of `X`. -/
theorem exists_unitary_conj_specDiagMap {k : ℕ} (X : HermMatrix (Fin k)) :
    ∃ u ∈ unitaryMatrixSubgroup (Fin k), specDiagMap k X = hermConjGL u X := by
  let u₀ : GL (Fin k) ℂ := Unitary.toUnits (star X.isHerm.eigenvectorUnitary)
  have hu₀ : u₀ ∈ unitaryMatrixSubgroup (Fin k) := by
    rw [mem_unitaryMatrixSubgroup_iff, Unitary.val_toUnits_apply]
    exact Matrix.UnitaryGroup.star_mul_self (star X.isHerm.eigenvectorUnitary)
  have hu₀_conj : hermConjGL u₀ X = diagRealMatrix X.isHerm.eigenvalues := by
    apply HermMatrix.ext; rw [val_hermConjGL, val_diagRealMatrix]
    simpa only [u₀, Unitary.conjStarAlgAut_apply, Unitary.val_toUnits_apply,
      star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      X.isHerm.conjStarAlgAut_star_eigenvectorUnitary
  let eCast : Fin k ≃ Fin (Fintype.card (Fin k)) := (Fin.castOrderIso (Fintype.card_fin k)).symm
  let eCard : Fin (Fintype.card (Fin k)) ≃ Fin k := Fintype.equivOfCardEq (Fintype.card_fin _)
  let σ : Equiv.Perm (Fin k) := (eCast.trans eCard).symm
  refine ⟨permUnitaryGL (Fin k) σ * u₀,
    (unitaryMatrixSubgroup (Fin k)).mul_mem (permUnitaryGL_mem_unitaryMatrixSubgroup σ) hu₀, ?_⟩
  rw [hermConjGL_mul, hu₀_conj, hermConjGL_permUnitaryGL_diagRealMatrix, specDiagMap_def]
  congr 1; funext i; simp only [Matrix.IsHermitian.eigenvalues]; congr 1; ext; simp [σ, eCast,
    eCard]

private lemma isClosed_diagHermSubmodule (n : Type*) [Fintype n] :
    IsClosed (diagHermSubmodule n : Set (HermMatrix n)) := by
  have h : (diagHermSubmodule n : Set (HermMatrix n)) =
      ⋂ i : n, ⋂ j : n, ⋂ _ : i ≠ j,
        ((HermMatrix.entryCLM (n := n) i j) ⁻¹' {(0 : ℂ)}) := by
    ext X
    simp [diagHermSubmodule_def, HermMatrix.entryCLM_apply]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (HermMatrix.entryCLM (n := n) i j).continuous

/-- Canonical Weyl chamber cross-section for `GL(Fin k)` and `diagHermSubmodule (Fin k)`,
given by the sorted diagonal cone `sortedDiagChamber k` and spectrum selector `specDiagMap k`. -/
def sortedDiagWeylChamberCrossSection (k : ℕ) :
    WeylChamberCrossSection (⊤ : Subgroup (GL (Fin k) ℂ)) (diagHermSubmodule (Fin k)) where
  chamber := sortedDiagChamber k
  subset_cartan _ h := (mem_sortedDiagChamber_iff.mp h).1
  isClosed := by
    have h2 : {X : HermMatrix (Fin k) | Antitone (fun i : Fin k ↦ (X.val i i).re)} =
        ⋂ i : Fin k, ⋂ j : Fin k, ⋂ _ : i ≤ j,
          {X : HermMatrix (Fin k) |
            HermMatrix.entryReCLM (n := Fin k) j j X ≤
              HermMatrix.entryReCLM (n := Fin k) i i X} := by
      ext X
      simp [Antitone, HermMatrix.entryReCLM_apply]
    have h2c : IsClosed {X : HermMatrix (Fin k) | Antitone (fun i : Fin k ↦ (X.val i i).re)} := by
      rw [h2]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (HermMatrix.entryReCLM (n := Fin k) j j).continuous
          (HermMatrix.entryReCLM (n := Fin k) i i).continuous
    exact (isClosed_diagHermSubmodule (Fin k)).inter h2c
  isConvex := fun X hX Y hY a b ha hb _ ↦ by
    rw [mem_sortedDiagChamber_iff] at hX hY ⊢
    refine ⟨(diagHermSubmodule (Fin k)).add_mem ((diagHermSubmodule (Fin k)).smul_mem a hX.1)
      ((diagHermSubmodule (Fin k)).smul_mem b hY.1), fun i j hij ↦ ?_⟩
    simpa [HermMatrix.val_add, HermMatrix.val_smul] using add_le_add
      (mul_le_mul_of_nonneg_left (hX.2 hij) ha) (mul_le_mul_of_nonneg_left (hY.2 hij) hb)
  cone_smul {t} ht {X} hX := by
    rw [mem_sortedDiagChamber_iff] at hX ⊢
    refine ⟨(diagHermSubmodule (Fin k)).smul_mem t hX.1, fun i j hij ↦ ?_⟩
    simpa [HermMatrix.val_smul] using mul_le_mul_of_nonneg_left (hX.2 hij) ht
  map X := specDiagMap k X.1
  map_mem X := specDiagMap_mem_sortedDiagChamber k X.1
  continuous_map := (continuous_specDiagMap k).comp continuous_subtype_val
  orbit_unique X Y hY := by
    refine ⟨?_, fun hYX ↦ ?_⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← specDiagMap_eq_self_of_mem_sortedDiagChamber hY]
      exact herm_spec_eq_of_unitary_conj ((mem_hadamardSymmetricMaxCompact_iff _ _).mp hu).2 rfl
    · obtain ⟨u, hu, heq⟩ := exists_unitary_conj_specDiagMap X.1
      exact ⟨u, (mem_hadamardSymmetricMaxCompact_iff _ _).mpr ⟨Subgroup.mem_top u, hu⟩,
        hYX.trans heq⟩

/-- Underlying chamber of `Matrix.sortedDiagWeylChamberCrossSection`. -/
@[simp]
theorem sortedDiagWeylChamberCrossSection_chamber (k : ℕ) :
    (sortedDiagWeylChamberCrossSection k).chamber = sortedDiagChamber k := by
  rw [sortedDiagWeylChamberCrossSection]

/-- Evaluation of `sortedDiagWeylChamberCrossSection`'s orbit selector. -/
@[simp]
theorem sortedDiagWeylChamberCrossSection_map (k : ℕ)
    (X : hadamardSymmetricHermLieAlg (⊤ : Subgroup (GL (Fin k) ℂ))) :
    (sortedDiagWeylChamberCrossSection k).map X = specDiagMap k X.1 := by
  rw [sortedDiagWeylChamberCrossSection]

/-- Definitional unfolding of `Matrix.sortedDiagWeylChamberCrossSection`. -/
theorem sortedDiagWeylChamberCrossSection_def (k : ℕ) :
    (sortedDiagWeylChamberCrossSection k).chamber = sortedDiagChamber k ∧
      (sortedDiagWeylChamberCrossSection k).map = fun X ↦ specDiagMap k X.1 :=
  ⟨sortedDiagWeylChamberCrossSection_chamber k, funext (sortedDiagWeylChamberCrossSection_map k)⟩

/-! ### 3. Diagonal Subgroup `diagMatrixSubgroup n ℂ` -/

open scoped Matrix.Norms.L2Operator in
private lemma hasDerivAt_exp_entry {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i j : n) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • A)) i j) (A i j) (0 : ℝ) := by
  have hode := (autonomous_matrix_ode_iff 1 A (fun t : ℝ ↦ NormedSpace.exp (t • A))).mpr
    (fun t ↦ (Matrix.one_mul _).symm)
  have h0 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A)) A (0 : ℝ) := by
    simpa [hode.2, Matrix.one_mul] using hode.1 (0 : ℝ)
  let L : Matrix n n ℂ →L[ℝ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h0

/-- The Hermitian Lie algebra of `diagMatrixSubgroup n ℂ` equals `diagHermSubmodule n`. -/
theorem hadamardSymmetricHermLieAlg_diagMatrixSubgroup_eq (n : Type*) [Fintype n] [DecidableEq n] :
    hadamardSymmetricHermLieAlg (diagMatrixSubgroup n ℂ) = diagHermSubmodule n := by
  refine le_antisymm (fun X hX ↦ mem_diagHermSubmodule_iff.mpr fun i j hij ↦ ?_)
    ((isCartanSubspace_def _ _).mp (isCartanSubspace_diagMatrixSubgroup n)).1
  have h0 : (fun t : ℝ ↦ (NormedSpace.exp (t • X.val)) i j) = fun _ ↦ 0 := funext fun t ↦ by
    rw [← coe_expGL]
    exact mem_diagMatrixSubgroup_iff.mp (mem_hadamardSymmetricHermLieAlg_iff.mp hX t) i j hij
  have hd := hasDerivAt_exp_entry X.val i j
  rw [h0] at hd; exact hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))

/-- Every element of `hadamardSymmetricMaxCompact (diagMatrixSubgroup n ℂ)` centralizes
`diagHermSubmodule n`. -/
theorem hermConjGL_eq_self_of_mem_maxCompact_diag {n : Type*} [Fintype n] [DecidableEq n]
    {u : GL n ℂ} (hu : u ∈ hadamardSymmetricMaxCompact (diagMatrixSubgroup n ℂ))
    {X : HermMatrix n} (hX : X ∈ diagHermSubmodule n) :
    hermConjGL u X = X := by
  obtain ⟨hud, huU⟩ := (mem_hadamardSymmetricMaxCompact_iff _ _).mp hu
  obtain ⟨d, hd⟩ := mem_diagMatrixSubgroup_iff_exists_diagonal.mp hud
  obtain ⟨d_inv, hd_inv⟩ :=
    mem_diagMatrixSubgroup_iff_exists_diagonal.mp ((diagMatrixSubgroup n ℂ).inv_mem hud)
  have h1 : Matrix.diagonal d * Matrix.diagonal d_inv = 1 := by
    rw [← hd, ← hd_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  apply HermMatrix.ext
  rw [val_hermConjGL, eq_diagRealMatrix_of_mem_diagHermSubmodule hX, val_diagRealMatrix,
    ← coe_inv_eq_conjTranspose_of_mem_unitary huU, hd, hd_inv,
    show Matrix.diagonal d * Matrix.diagonal (fun i ↦ ((X.val i i).re : ℂ)) *
        Matrix.diagonal d_inv =
      Matrix.diagonal (fun i ↦ ((X.val i i).re : ℂ)) *
        (Matrix.diagonal d * Matrix.diagonal d_inv) by
      simp only [Matrix.diagonal_mul_diagonal]; congr 1; funext i; ring,
    h1, Matrix.mul_one]

/-- The Weyl group of `(diagMatrixSubgroup n ℂ, diagHermSubmodule n)` is trivial
(`Subsingleton`). -/
instance subsingleton_weylGroup_diag (n : Type*) [Fintype n] [DecidableEq n] :
    Subsingleton (WeylGroup (diagMatrixSubgroup n ℂ) (diagHermSubmodule n)) := by
  refine ⟨fun w₁ w₂ ↦ ?_⟩
  induction w₁ using QuotientGroup.induction_on with | H u₁ =>
  induction w₂ using QuotientGroup.induction_on with | H u₂ =>
  refine QuotientGroup.eq.mpr ((mem_weylCentralizer_iff).mpr fun X hX ↦ ?_)
  have hmul : ((u₁⁻¹ * u₂ : weylNormalizer (diagMatrixSubgroup n ℂ) (diagHermSubmodule n)).1.1) =
      u₁.1.1⁻¹ * u₂.1.1 := rfl
  rw [hmul, hermConjGL_mul, hermConjGL_eq_self_of_mem_maxCompact_diag u₂.1.2 hX,
    hermConjGL_eq_self_of_mem_maxCompact_diag ((hadamardSymmetricMaxCompact _).inv_mem u₁.1.2) hX]

/-- Canonical trivial Weyl chamber cross-section for `diagMatrixSubgroup n ℂ`:
`chamber = diagHermSubmodule n` and `map X = X.1`. -/
def diagTrivialWeylChamberCrossSection (n : Type*) [Fintype n] [DecidableEq n] :
    WeylChamberCrossSection (diagMatrixSubgroup n ℂ) (diagHermSubmodule n) where
  chamber := (diagHermSubmodule n : Set (HermMatrix n))
  subset_cartan := Subset.rfl
  isClosed := isClosed_diagHermSubmodule n
  isConvex := (diagHermSubmodule n).convex
  cone_smul {t} _ {X} hX := (diagHermSubmodule n).smul_mem t hX
  map X := X.1
  map_mem X := (hadamardSymmetricHermLieAlg_diagMatrixSubgroup_eq n ▸ X.2)
  continuous_map := continuous_subtype_val
  orbit_unique X Y hY := by
    have hXdiag : X.1 ∈ diagHermSubmodule n :=
      hadamardSymmetricHermLieAlg_diagMatrixSubgroup_eq n ▸ X.2
    refine ⟨?_, fun hYX ↦ ⟨1, (hadamardSymmetricMaxCompact _).one_mem, by simp [hYX]⟩⟩
    rintro ⟨u, hu, rfl⟩; exact hermConjGL_eq_self_of_mem_maxCompact_diag hu hXdiag

/-- Underlying chamber of `Matrix.diagTrivialWeylChamberCrossSection`. -/
@[simp]
theorem diagTrivialWeylChamberCrossSection_chamber (n : Type*) [Fintype n] [DecidableEq n] :
    (diagTrivialWeylChamberCrossSection n).chamber =
      (diagHermSubmodule n : Set (HermMatrix n)) := by
  rw [diagTrivialWeylChamberCrossSection]

/-- Evaluation of `diagTrivialWeylChamberCrossSection`'s orbit selector. -/
@[simp]
theorem diagTrivialWeylChamberCrossSection_map (n : Type*) [Fintype n] [DecidableEq n]
    (X : hadamardSymmetricHermLieAlg (diagMatrixSubgroup n ℂ)) :
    (diagTrivialWeylChamberCrossSection n).map X = X.1 := by
  rw [diagTrivialWeylChamberCrossSection]

/-- Definitional unfolding of `Matrix.diagTrivialWeylChamberCrossSection`. -/
theorem diagTrivialWeylChamberCrossSection_def (n : Type*) [Fintype n] [DecidableEq n] :
    (diagTrivialWeylChamberCrossSection n).chamber =
        (diagHermSubmodule n : Set (HermMatrix n)) ∧
      (diagTrivialWeylChamberCrossSection n).map = fun X ↦ X.1 :=
  ⟨diagTrivialWeylChamberCrossSection_chamber n, funext (diagTrivialWeylChamberCrossSection_map n)⟩
end DiagonalAndGL
/-! ### 4. Concrete Block-Diagonal Realization `∏_l GL(m l)` -/
section BlockDiagonal
/-- Assemble a family of Hermitian matrices `B l : HermMatrix (m l)` into a block-diagonal
Hermitian matrix in `HermMatrix (Σ l, m l)`. -/
def blockHermMatrix {ι : Type*} {m : ι → Type*} [DecidableEq ι] (B : ∀ l, HermMatrix (m l)) :
    HermMatrix (Σ l, m l) :=
  ⟨Matrix.blockDiagonal' (fun l ↦ (B l).val), by
    rw [Matrix.IsHermitian, Matrix.blockDiagonal'_conjTranspose]
    exact congrArg Matrix.blockDiagonal' (funext fun l ↦ (B l).isHerm.eq)⟩

/-- Underlying matrix of `Matrix.blockHermMatrix B`. -/
@[simp]
theorem val_blockHermMatrix {ι : Type*} {m : ι → Type*} [DecidableEq ι]
    (B : ∀ l, HermMatrix (m l)) :
    (blockHermMatrix B).val = Matrix.blockDiagonal' (fun l ↦ (B l).val) := by
  rw [blockHermMatrix]

/-- Definitional unfolding of `Matrix.blockHermMatrix`. -/
theorem blockHermMatrix_def {ι : Type*} {m : ι → Type*} [DecidableEq ι]
    (B : ∀ l, HermMatrix (m l)) :
    (blockHermMatrix B).val = Matrix.blockDiagonal' (fun l ↦ (B l).val) :=
  val_blockHermMatrix B

/-- Extract the `l`-th diagonal Hermitian block of `X : HermMatrix (Σ k, m k)`. -/
def extractBlockHerm {ι : Type*} {m : ι → Type*} (l : ι) (X : HermMatrix (Σ k, m k)) :
    HermMatrix (m l) :=
  ⟨Matrix.of fun i j ↦ X.val ⟨l, i⟩ ⟨l, j⟩, by
    rw [Matrix.IsHermitian]; ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun X.isHerm.eq ⟨l, i⟩) ⟨l, j⟩⟩

/-- Underlying matrix entry of `Matrix.extractBlockHerm l X`. -/
@[simp]
theorem val_extractBlockHerm {ι : Type*} {m : ι → Type*} (l : ι) (X : HermMatrix (Σ k, m k))
    (i j : m l) :
    (extractBlockHerm l X).val i j = X.val ⟨l, i⟩ ⟨l, j⟩ := by
  rw [extractBlockHerm]; rfl

/-- Definitional unfolding of `Matrix.extractBlockHerm`. -/
theorem extractBlockHerm_def {ι : Type*} {m : ι → Type*} (l : ι) (X : HermMatrix (Σ k, m k)) :
    (extractBlockHerm l X).val = Matrix.of fun i j ↦ X.val ⟨l, i⟩ ⟨l, j⟩ := by
  ext i j; exact val_extractBlockHerm l X i j

/-- Extracting the `l`-th block of `blockHermMatrix B` recovers `B l`. -/
@[simp]
theorem extractBlockHerm_blockHermMatrix {ι : Type*} {m : ι → Type*} [DecidableEq ι]
    (B : ∀ k, HermMatrix (m k)) (l : ι) :
    extractBlockHerm l (blockHermMatrix B) = B l := by
  ext i j; simp

/-- Extracting the `l`-th diagonal Hermitian block is continuous. -/
theorem continuous_extractBlockHerm {ι : Type*} {m : ι → Type*} [Fintype ι]
    [∀ l, Fintype (m l)] (l : ι) :
    Continuous (extractBlockHerm (m := m) l) :=
  continuous_hermMatrix_of_entry _ fun i j ↦ by
    simp only [val_extractBlockHerm]
    exact (continuous_apply (Sigma.mk l j : Σ k, m k)).comp
      ((continuous_apply (Sigma.mk l i : Σ k, m k)).comp
        (HermMatrix.continuous_val (n := Σ k, m k)))

/-- Assembling block-diagonal Hermitian matrices `Matrix.blockHermMatrix` is continuous. -/
theorem continuous_blockHermMatrix {ι : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] :
    Continuous (blockHermMatrix (m := m)) :=
  continuous_hermMatrix_of_entry _ fun ⟨l₁, i⟩ ⟨l₂, j⟩ ↦ by
    by_cases h : l₁ = l₂
    · subst h; simp only [val_blockHermMatrix, Matrix.blockDiagonal'_apply_eq]
      exact (continuous_apply j).comp ((continuous_apply i).comp
        ((HermMatrix.continuous_val (n := m l₁)).comp
          (continuous_apply (ι := ι) (A := fun l ↦ HermMatrix (m l)) l₁)))
    · simp [val_blockHermMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ h, continuous_const]

/-- Real subspace of block-diagonal Hermitian matrices inside `HermMatrix (Σ l, m l)`. -/
def blockDiagHermSubmodule {ι : Type*} (m : ι → Type*) :
    Submodule ℝ (HermMatrix (Σ l, m l)) where
  carrier := { X : HermMatrix (Σ l, m l) |
    ∀ (l₁ l₂ : ι) (i : m l₁) (j : m l₂), l₁ ≠ l₂ → X.val ⟨l₁, i⟩ ⟨l₂, j⟩ = 0 }
  add_mem' {X Y} hX hY l₁ l₂ i j h := by simp [hX l₁ l₂ i j h, hY l₁ l₂ i j h]
  zero_mem' _ _ _ _ _ := by simp
  smul_mem' c {X} hX l₁ l₂ i j h := by simp [hX l₁ l₂ i j h]

/-- Definitional unfolding of `Matrix.blockDiagHermSubmodule`. -/
theorem blockDiagHermSubmodule_def {ι : Type*} (m : ι → Type*) :
    (blockDiagHermSubmodule m : Set (HermMatrix (Σ l, m l))) =
      { X : HermMatrix (Σ l, m l) |
        ∀ (l₁ l₂ : ι) (i : m l₁) (j : m l₂), l₁ ≠ l₂ → X.val ⟨l₁, i⟩ ⟨l₂, j⟩ = 0 } := by
  rw [blockDiagHermSubmodule]; rfl

/-- Membership characterization for `Matrix.blockDiagHermSubmodule`. -/
@[simp]
theorem mem_blockDiagHermSubmodule_iff {ι : Type*} {m : ι → Type*}
    {X : HermMatrix (Σ l, m l)} :
    X ∈ blockDiagHermSubmodule m ↔
      ∀ (l₁ l₂ : ι) (i : m l₁) (j : m l₂), l₁ ≠ l₂ → X.val ⟨l₁, i⟩ ⟨l₂, j⟩ = 0 := by
  rw [← SetLike.mem_coe, blockDiagHermSubmodule_def]; rfl

/-- Every block-diagonal Hermitian matrix `blockHermMatrix B` lies in `blockDiagHermSubmodule m`. -/
theorem blockHermMatrix_mem_blockDiagHermSubmodule {ι : Type*} {m : ι → Type*} [DecidableEq ι]
    (B : ∀ l, HermMatrix (m l)) : blockHermMatrix B ∈ blockDiagHermSubmodule m := by
  rw [mem_blockDiagHermSubmodule_iff]; intro _ _ _ _ h
  rw [val_blockHermMatrix]; exact Matrix.blockDiagonal'_apply_ne _ _ _ h

/-- Every element of `blockDiagHermSubmodule m` is assembled from its diagonal blocks. -/
theorem eq_blockHermMatrix_of_mem_blockDiagHermSubmodule {ι : Type*} {m : ι → Type*}
    [DecidableEq ι] {X : HermMatrix (Σ l, m l)} (hX : X ∈ blockDiagHermSubmodule m) :
    X = blockHermMatrix (fun l ↦ extractBlockHerm l X) := by
  ext ⟨l₁, i⟩ ⟨l₂, j⟩; rw [val_blockHermMatrix]
  by_cases h : l₁ = l₂
  · subst h; simp
  · simp [mem_blockDiagHermSubmodule_iff.mp hX l₁ l₂ i j h,
      Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- Every diagonal Hermitian matrix on `Σ l, m l` is block-diagonal. -/
theorem diagHermSubmodule_le_blockDiagHermSubmodule {ι : Type*} (m : ι → Type*) :
    diagHermSubmodule (Σ l, m l) ≤ blockDiagHermSubmodule m :=
  fun _ hX ↦ mem_blockDiagHermSubmodule_iff.mpr fun _ _ _ _ hne ↦
    mem_diagHermSubmodule_iff.mp hX _ _ (fun heq ↦ hne (congrArg Sigma.fst heq))

/-- The Hermitian Lie algebra of `blockDiagSubgroup m ℂ` equals `blockDiagHermSubmodule m`. -/
theorem hadamardSymmetricHermLieAlg_blockDiagSubgroup_eq {ι : Type*} (m : ι → Type*) [Fintype ι]
    [DecidableEq ι] [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] :
    hadamardSymmetricHermLieAlg (blockDiagSubgroup m ℂ) = blockDiagHermSubmodule m := by
  refine le_antisymm (fun X hX ↦ mem_blockDiagHermSubmodule_iff.mpr fun l₁ l₂ i j hne ↦ ?_)
    (fun X hX ↦ mem_hadamardSymmetricHermLieAlg_iff.mpr fun t ↦ ?_)
  · have h0 : (fun t : ℝ ↦ (NormedSpace.exp (t • X.val)) ⟨l₁, i⟩ ⟨l₂, j⟩) = fun _ ↦ 0 :=
      funext fun t ↦ coe_expGL (t • X.val) ▸
        mem_blockDiagSubgroup_iff.mp (mem_hadamardSymmetricHermLieAlg_iff.mp hX t) l₁ l₂ i j hne
    have hd := hasDerivAt_exp_entry X.val ⟨l₁, i⟩ ⟨l₂, j⟩
    rw [h0] at hd; exact hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  · rw [eq_blockHermMatrix_of_mem_blockDiagHermSubmodule hX, mem_blockDiagSubgroup_iff]
    intro l₁ l₂ i j hne
    rw [coe_expGL, val_blockHermMatrix, ← Matrix.blockDiagonal'_smul, Matrix.exp_blockDiagonal',
      Matrix.blockDiagonal'_apply_ne _ _ _ hne]

/-- `diagHermSubmodule (Σ l, m l)` is a Cartan subspace for `blockDiagSubgroup m ℂ`. -/
theorem isCartanSubspace_blockDiag {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] :
    IsCartanSubspace (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l)) := by
  rw [isCartanSubspace_def]
  refine ⟨hadamardSymmetricHermLieAlg_blockDiagSubgroup_eq m ▸
      diagHermSubmodule_le_blockDiagHermSubmodule m,
    ((isCartanSubspace_def _ _).mp (isCartanSubspace_top_diagHermSubmodule (Σ l, m l))).2.1,
    fun _ _ hcomm ↦ eq_diag_of_commute_diag hcomm⟩

private def blockExtractGL {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (g : GL (Σ l, m l) ℂ) (hg : g ∈ blockDiagSubgroup m ℂ) (l : ι) : GL (m l) ℂ :=
  Units.mkOfMulEqOne
    (Matrix.of fun i j ↦ (g : Matrix (Σ k, m k) (Σ k, m k) ℂ) ⟨l, i⟩ ⟨l, j⟩)
    (Matrix.of fun i j ↦ ((g⁻¹ : GL (Σ k, m k) ℂ) : Matrix (Σ k, m k) (Σ k, m k) ℂ)
      ⟨l, i⟩ ⟨l, j⟩) (by
      obtain ⟨B, hB⟩ := (mem_blockDiagSubgroup_iff_exists_blockDiagonal' m ℂ).mp hg
      obtain ⟨Binv, hBinv⟩ := (mem_blockDiagSubgroup_iff_exists_blockDiagonal' m ℂ).mp
        ((blockDiagSubgroup m ℂ).inv_mem hg)
      have hbd : Matrix.blockDiagonal' (fun k ↦ B k * Binv k) = 1 := by
        rw [Matrix.blockDiagonal'_mul, ← hB, ← hBinv, ← Units.val_mul, mul_inv_cancel,
          Units.val_one]
      ext i j
      have hent := congrFun (congrFun hbd ⟨l, i⟩) ⟨l, j⟩
      rw [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply] at hent
      have hBi : B l = Matrix.of fun a b ↦ (g : Matrix (Σ k, m k) (Σ k, m k) ℂ) ⟨l, a⟩ ⟨l, b⟩ := by
        ext a b; simpa [Matrix.blockDiagonal'_apply_eq] using
          (congrFun (congrFun hB ⟨l, a⟩) ⟨l, b⟩).symm
      have hBinvi : Binv l = Matrix.of fun a b ↦
          ((g⁻¹ : GL (Σ k, m k) ℂ) : Matrix (Σ k, m k) (Σ k, m k) ℂ) ⟨l, a⟩ ⟨l, b⟩ := by
        ext a b; simpa [Matrix.blockDiagonal'_apply_eq] using
          (congrFun (congrFun hBinv ⟨l, a⟩) ⟨l, b⟩).symm
      rw [← hBi, ← hBinvi]
      simpa only [Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and] using hent)

private lemma coe_blockExtractGL {ι : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (g : GL (Σ l, m l) ℂ) (hg : g ∈ blockDiagSubgroup m ℂ) (l : ι) :
    (blockExtractGL m g hg l : Matrix (m l) (m l) ℂ) =
      Matrix.of fun i j ↦ (g : Matrix (Σ k, m k) (Σ k, m k) ℂ) ⟨l, i⟩ ⟨l, j⟩ := rfl

private lemma blockDiagGLHom_blockExtractGL {ι : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (g : GL (Σ l, m l) ℂ) (hg : g ∈ blockDiagSubgroup m ℂ) :
    blockDiagGLHom m ℂ (blockExtractGL m g hg) = g := by
  apply Units.ext; rw [coe_blockDiagGLHom_apply]; ext ⟨l₁, i⟩ ⟨l₂, j⟩
  by_cases h : l₁ = l₂
  · subst h; simp [coe_blockExtractGL, Matrix.blockDiagonal'_apply_eq]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ h,
      (mem_blockDiagSubgroup_iff.mp hg l₁ l₂ i j h).symm]

private lemma blockDiagGLHom_mem_unitary {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    {f : ∀ l, GL (m l) ℂ} (hf : ∀ l, f l ∈ unitaryMatrixSubgroup (m l)) :
    blockDiagGLHom m ℂ f ∈ unitaryMatrixSubgroup (Σ l, m l) := by
  rw [mem_unitaryMatrixSubgroup_iff, star_eq_conjTranspose, coe_blockDiagGLHom_apply,
    Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
    show (fun l ↦ (f l : Matrix (m l) (m l) ℂ)ᴴ * (f l : Matrix (m l) (m l) ℂ)) = 1 from
      funext fun l ↦ mem_unitaryMatrixSubgroup_iff.mp (hf l), Matrix.blockDiagonal'_one]

private lemma blockExtractGL_mem_unitary_of_mem {ι : Type*} {m : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    {u : GL (Σ l, m l) ℂ} (hu_bd : u ∈ blockDiagSubgroup m ℂ)
    (hu_U : u ∈ unitaryMatrixSubgroup (Σ l, m l)) (l : ι) :
    blockExtractGL m u hu_bd l ∈ unitaryMatrixSubgroup (m l) := by
  rw [mem_unitaryMatrixSubgroup_iff, star_eq_conjTranspose] at hu_U ⊢
  have h1 : (u : Matrix (Σ l, m l) (Σ l, m l) ℂ)ᴴ *
      (u : Matrix (Σ l, m l) (Σ l, m l) ℂ) = 1 := hu_U
  rw [← blockDiagGLHom_blockExtractGL u hu_bd, coe_blockDiagGLHom_apply,
    Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul] at h1
  ext i j; simpa [Matrix.one_apply] using congrFun (congrFun h1 ⟨l, i⟩) ⟨l, j⟩

private lemma hermConjGL_blockDiagGLHom {ι : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (f : ∀ l, GL (m l) ℂ) (B : ∀ l, HermMatrix (m l)) :
    hermConjGL (blockDiagGLHom m ℂ f) (blockHermMatrix B) =
      blockHermMatrix (fun l ↦ hermConjGL (f l) (B l)) := by
  apply HermMatrix.ext
  rw [val_hermConjGL, val_blockHermMatrix, val_blockHermMatrix, coe_blockDiagGLHom_apply,
    Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1; funext l; exact (val_hermConjGL (f l) (B l)).symm

private lemma hermConjGL_blockExtract_eq {ι : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    {u : GL (Σ l, m l) ℂ} (hu : u ∈ blockDiagSubgroup m ℂ)
    {X : HermMatrix (Σ l, m l)} (hX : X ∈ blockDiagHermSubmodule m) :
    hermConjGL u X =
      blockHermMatrix (fun l ↦ hermConjGL (blockExtractGL m u hu l) (extractBlockHerm l X)) := by
  conv_lhs =>
    rw [← blockDiagGLHom_blockExtractGL u hu, eq_blockHermMatrix_of_mem_blockDiagHermSubmodule hX]
  exact hermConjGL_blockDiagGLHom (blockExtractGL m u hu) (fun l ↦ extractBlockHerm l X)

private lemma blockHermMatrix_diagRealMatrix {ι : Type*} (m : ι → Type*) [DecidableEq ι]
    [∀ l, DecidableEq (m l)] (p : (Σ l, m l) → ℝ) :
    blockHermMatrix (fun l ↦ diagRealMatrix fun i ↦ p ⟨l, i⟩) = diagRealMatrix p := by
  ext ⟨l₁, i₁⟩ ⟨l₂, i₂⟩
  by_cases hl : l₁ = l₂
  · subst hl
    simp only [val_blockHermMatrix, Matrix.blockDiagonal'_apply_eq, val_diagRealMatrix,
      Matrix.diagonal_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  · simp [val_blockHermMatrix, Matrix.blockDiagonal'_apply_ne _ _ _ hl, val_diagRealMatrix, hl]

private def singleBlockHerm {ι : Type*} {m : ι → Type*} [DecidableEq ι]
    (l : ι) (A : HermMatrix (m l)) (k : ι) : HermMatrix (m k) :=
  if h : k = l then h ▸ A else 0

private lemma blockHermMatrix_singleBlockHerm_mem_diag {ι : Type*} {m : ι → Type*}
    [DecidableEq ι] (l : ι) {A : HermMatrix (m l)} (hA : A ∈ diagHermSubmodule (m l)) :
    blockHermMatrix (singleBlockHerm l A) ∈ diagHermSubmodule (Σ k, m k) := by
  rw [mem_diagHermSubmodule_iff]; intro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne; rw [val_blockHermMatrix]
  by_cases hk : k₁ = k₂
  · subst hk; simp only [Matrix.blockDiagonal'_apply_eq]
    by_cases hkl : k₁ = l
    · subst hkl; simp only [singleBlockHerm, dite_eq_left]
      exact mem_diagHermSubmodule_iff.mp hA i₁ i₂ (fun h ↦ hne (by subst h; rfl))
    · simp [singleBlockHerm, hkl]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk]

private lemma blockDiagLiftNormalizer_preserves {ι : Type*} (m : ι → Type*) [Fintype ι]
    [DecidableEq ι] [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (u : weylNormalizer (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l)))
    (l : ι) {A : HermMatrix (m l)} (hA : A ∈ diagHermSubmodule (m l)) :
    hermConjGL (blockExtractGL m u.1.1
      ((mem_hadamardSymmetricMaxCompact_iff _ _).mp u.1.2).1 l) A ∈
      diagHermSubmodule (m l) := by
  have hB := blockHermMatrix_singleBlockHerm_mem_diag l hA
  have hconj := (mem_weylNormalizer_iff.mp u.2) (blockHermMatrix (singleBlockHerm l A)) hB
  rw [hermConjGL_blockExtract_eq ((mem_hadamardSymmetricMaxCompact_iff _ _).mp u.1.2).1
    (diagHermSubmodule_le_blockDiagHermSubmodule m hB)] at hconj
  rw [mem_diagHermSubmodule_iff]; intro i₁ i₂ hi
  simpa [singleBlockHerm] using mem_diagHermSubmodule_iff.mp hconj ⟨l, i₁⟩ ⟨l, i₂⟩
    (fun h ↦ hi (by injection h))

private def blockDiagLiftNormalizer {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (u : weylNormalizer (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l))) (l : ι) :
    weylNormalizer (⊤ : Subgroup (GL (m l) ℂ)) (diagHermSubmodule (m l)) :=
  ⟨⟨blockExtractGL m u.1.1 ((mem_hadamardSymmetricMaxCompact_iff _ _).mp u.1.2).1 l,
    (mem_hadamardSymmetricMaxCompact_iff _ _).mpr ⟨Subgroup.mem_top _,
      blockExtractGL_mem_unitary_of_mem
        ((mem_hadamardSymmetricMaxCompact_iff _ _).mp u.1.2).1
        ((mem_hadamardSymmetricMaxCompact_iff _ _).mp u.1.2).2 l⟩⟩,
    (mem_weylNormalizer_iff).mpr fun _ hA ↦ blockDiagLiftNormalizer_preserves m u l hA⟩

private lemma blockDiagLiftNormalizer_one {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (l : ι) :
    blockDiagLiftNormalizer m 1 l = 1 := by
  apply Subtype.ext; apply Subtype.ext; apply Units.ext; ext r c
  simp [blockDiagLiftNormalizer, coe_blockExtractGL, Matrix.one_apply]

private lemma blockDiagLiftNormalizer_mul {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (u v : weylNormalizer (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l))) (l : ι) :
    blockDiagLiftNormalizer m (u * v) l =
      blockDiagLiftNormalizer m u l * blockDiagLiftNormalizer m v l := by
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  have hu_bd := ((mem_hadamardSymmetricMaxCompact_iff _ _).mp u.1.2).1
  have hv_bd := ((mem_hadamardSymmetricMaxCompact_iff _ _).mp v.1.2).1
  have huv_bd := ((mem_hadamardSymmetricMaxCompact_iff _ _).mp (u * v).1.2).1
  have hgl : blockDiagGLHom m ℂ (blockExtractGL m (u * v).1.1 huv_bd) =
      blockDiagGLHom m ℂ (fun k ↦ blockExtractGL m u.1.1 hu_bd k *
        blockExtractGL m v.1.1 hv_bd k) := by
    rw [blockDiagGLHom_blockExtractGL,
      show (fun k ↦ blockExtractGL m u.1.1 hu_bd k * blockExtractGL m v.1.1 hv_bd k) =
        blockExtractGL m u.1.1 hu_bd * blockExtractGL m v.1.1 hv_bd from rfl,
      map_mul, blockDiagGLHom_blockExtractGL, blockDiagGLHom_blockExtractGL]; rfl
  have hmat := congrArg (fun g : GL (Σ k, m k) ℂ ↦ (g : Matrix (Σ k, m k) (Σ k, m k) ℂ)) hgl
  ext r c
  simpa [blockDiagLiftNormalizer, coe_blockDiagGLHom_apply, Matrix.blockDiagonal'_apply_eq] using
    congrFun (congrFun hmat ⟨l, r⟩) ⟨l, c⟩

private def blockDiagToPiHom {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] :
    weylNormalizer (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l)) →*
      (∀ l, Equiv.Perm (m l)) where
  toFun u l := weylGroupTopDiagEquivPerm (m l) (QuotientGroup.mk (blockDiagLiftNormalizer m u l))
  map_one' := by
    ext l; rw [blockDiagLiftNormalizer_one, QuotientGroup.mk_one, map_one, Pi.one_apply]
  map_mul' u v := by
    ext l; rw [blockDiagLiftNormalizer_mul, QuotientGroup.mk_mul, map_mul, Pi.mul_apply]

private lemma ker_blockDiagToPiHom {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] :
    (blockDiagToPiHom m).ker =
      weylCentralizer (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l)) := by
  ext u
  rw [MonoidHom.mem_ker, mem_weylCentralizer_iff,
    show blockDiagToPiHom m u = 1 ↔ ∀ l, blockDiagLiftNormalizer m u l ∈
      weylCentralizer (⊤ : Subgroup (GL (m l) ℂ)) (diagHermSubmodule (m l)) by
      simp [blockDiagToPiHom, funext_iff]]
  have hu_bd := ((mem_hadamardSymmetricMaxCompact_iff _ _).mp u.1.2).1
  refine ⟨fun h X hX ↦ ?_, fun h l ↦ mem_weylCentralizer_iff.mpr fun A hA ↦ ?_⟩
  · rw [hermConjGL_blockExtract_eq hu_bd (diagHermSubmodule_le_blockDiagHermSubmodule m hX)]
    conv_rhs => rw [eq_blockHermMatrix_of_mem_blockDiagHermSubmodule
      (diagHermSubmodule_le_blockDiagHermSubmodule m hX)]
    congr 1; funext l
    exact (mem_weylCentralizer_iff.mp (h l)) (extractBlockHerm l X)
      (mem_diagHermSubmodule_iff.mpr fun i j hij ↦
        mem_diagHermSubmodule_iff.mp hX ⟨l, i⟩ ⟨l, j⟩ (fun heq ↦ hij (by injection heq)))
  · have hB := blockHermMatrix_singleBlockHerm_mem_diag l hA
    have hfix := h (blockHermMatrix (singleBlockHerm l A)) hB
    rw [hermConjGL_blockExtract_eq hu_bd (diagHermSubmodule_le_blockDiagHermSubmodule m hB)] at hfix
    simpa [singleBlockHerm, blockDiagLiftNormalizer] using congrArg (extractBlockHerm l) hfix

private def blockDiagPermNormalizer {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (σ : ∀ l, Equiv.Perm (m l)) :
    weylNormalizer (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l)) :=
  ⟨⟨blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l)),
    (mem_hadamardSymmetricMaxCompact_iff _ _).mpr
      ⟨(range_blockDiagGLHom m ℂ).symm ▸ ⟨_, rfl⟩,
        blockDiagGLHom_mem_unitary m fun l ↦ permUnitaryGL_mem_unitaryMatrixSubgroup (σ l)⟩⟩,
   mem_weylNormalizer_iff.mpr fun X hX ↦ by
     have hdiag : ∀ p : (Σ l, m l) → ℝ,
         hermConjGL (blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l)))
           (diagRealMatrix p) = diagRealMatrix (fun ⟨l, i⟩ ↦ p ⟨l, (σ l)⁻¹ i⟩) := fun p ↦ by
       rw [← blockHermMatrix_diagRealMatrix m p, hermConjGL_blockDiagGLHom]
       simp_rw [hermConjGL_permUnitaryGL_diagRealMatrix]
       exact blockHermMatrix_diagRealMatrix m (fun ⟨l, i⟩ ↦ p ⟨l, (σ l)⁻¹ i⟩)
     rw [eq_diagRealMatrix_of_mem_diagHermSubmodule hX, hdiag]
     exact diagRealMatrix_mem_diagHermSubmodule _⟩

private lemma blockDiagToPiHom_permUnitary {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (σ : ∀ l, Equiv.Perm (m l)) :
    blockDiagToPiHom m (blockDiagPermNormalizer m σ) = σ := by
  ext l
  have hblk : blockDiagLiftNormalizer m (blockDiagPermNormalizer m σ) l =
      topDiagPermNormalizer (m l) (σ l) := by
    apply Subtype.ext; apply Subtype.ext; apply Units.ext; ext a b
    simp [blockDiagLiftNormalizer, blockDiagPermNormalizer, coe_blockExtractGL,
      coe_blockDiagGLHom_apply, topDiagPermNormalizer]
  have hact : weylGroupTopDiagEquivPerm (m l)
      (QuotientGroup.mk (blockDiagLiftNormalizer m (blockDiagPermNormalizer m σ) l)) =
      weylGroupTopDiagEquivPerm (m l) (QuotientGroup.mk (topDiagPermNormalizer (m l) (σ l))) :=
    congrArg (fun u ↦ weylGroupTopDiagEquivPerm (m l) (QuotientGroup.mk u)) hblk
  exact congrArg (fun f : Equiv.Perm (m l) ↦ f _)
    (hact.trans (weylGroupTopDiagEquivPerm_mk_perm (m l) (σ l)))

/-- The Weyl group of `(blockDiagSubgroup m ℂ, diagHermSubmodule (Σ l, m l))` is isomorphic
to `∀ l, Equiv.Perm (m l)`. -/
def weylGroupBlockDiagEquivPerm {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] :
    WeylGroup (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l)) ≃*
      (∀ l, Equiv.Perm (m l)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_blockDiagToPiHom m).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (blockDiagToPiHom m)
      fun σ ↦ ⟨blockDiagPermNormalizer m σ, blockDiagToPiHom_permUnitary m σ⟩)

private lemma weylGroupBlockDiagEquivPerm_mk_perm {ι : Type*} (m : ι → Type*) [Fintype ι]
    [DecidableEq ι] [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (σ : ∀ l, Equiv.Perm (m l)) :
    weylGroupBlockDiagEquivPerm m (QuotientGroup.mk (blockDiagPermNormalizer m σ)) = σ := by
  dsimp only [weylGroupBlockDiagEquivPerm, MulEquiv.trans_apply]
  rw [QuotientGroup.quotientMulEquivOfEq_mk]; exact blockDiagToPiHom_permUnitary m σ

/-- Every block-diagonal permutation matrix `blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l))`
is unitary. -/
theorem blockDiagGLHom_permUnitaryGL_mem_unitary {ι : Type*} (m : ι → Type*) [Fintype ι]
    [DecidableEq ι] [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (σ : ∀ l, Equiv.Perm (m l)) :
    blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l)) ∈
      unitaryMatrixSubgroup (Σ l, m l) :=
  blockDiagGLHom_mem_unitary m fun l ↦ permUnitaryGL_mem_unitaryMatrixSubgroup (σ l)

/-- Inverse of `Matrix.weylGroupBlockDiagEquivPerm` sends `σ` to the coset of the
block-diagonal permutation unitary `blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l))`. -/
@[simp]
theorem weylGroupBlockDiagEquivPerm_symm_apply {ι : Type*} (m : ι → Type*) [Fintype ι]
    [DecidableEq ι] [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (σ : ∀ l, Equiv.Perm (m l)) :
    (weylGroupBlockDiagEquivPerm m).symm σ =
      QuotientGroup.mk
        ⟨⟨blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l)),
          (mem_hadamardSymmetricMaxCompact_iff _ _).mpr
            ⟨(range_blockDiagGLHom m ℂ).symm ▸ ⟨_, rfl⟩,
              blockDiagGLHom_permUnitaryGL_mem_unitary m σ⟩⟩,
         mem_weylNormalizer_iff.mpr fun X hX ↦ by
           have hdiag : ∀ p : (Σ l, m l) → ℝ,
               hermConjGL (blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l)))
                 (diagRealMatrix p) = diagRealMatrix (fun ⟨l, i⟩ ↦ p ⟨l, (σ l)⁻¹ i⟩) := fun p ↦ by
             rw [← blockHermMatrix_diagRealMatrix m p, hermConjGL_blockDiagGLHom]
             simp_rw [hermConjGL_permUnitaryGL_diagRealMatrix]
             exact blockHermMatrix_diagRealMatrix m (fun ⟨l, i⟩ ↦ p ⟨l, (σ l)⁻¹ i⟩)
           rw [eq_diagRealMatrix_of_mem_diagHermSubmodule hX, hdiag]
           exact diagRealMatrix_mem_diagHermSubmodule _⟩ :=
  (MulEquiv.symm_apply_eq (weylGroupBlockDiagEquivPerm m)).mpr
    (weylGroupBlockDiagEquivPerm_mk_perm m σ).symm

/-- `Matrix.weylGroupBlockDiagEquivPerm` sends the coset of the block-diagonal permutation
unitary `blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l))` to `σ`. -/
@[simp]
theorem weylGroupBlockDiagEquivPerm_mk {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (σ : ∀ l, Equiv.Perm (m l))
    (hK : blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l)) ∈
      hadamardSymmetricMaxCompact (blockDiagSubgroup m ℂ))
    (hN : (⟨blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l)), hK⟩ :
      hadamardSymmetricMaxCompact (blockDiagSubgroup m ℂ)) ∈
      weylNormalizer (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l))) :
    weylGroupBlockDiagEquivPerm m
      (QuotientGroup.mk ⟨⟨blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l)), hK⟩, hN⟩) =
      σ :=
  weylGroupBlockDiagEquivPerm_mk_perm m σ

/-- Action of `(weylGroupBlockDiagEquivPerm m).symm σ` on diagonal Hermitian matrices. -/
theorem weylGroupBlockDiagEquivPerm_symm_act {ι : Type*} (m : ι → Type*) [Fintype ι]
    [DecidableEq ι] [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (σ : ∀ l, Equiv.Perm (m l)) (p : (Σ l, m l) → ℝ) :
    (weylGroupActHom (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l))
      ((weylGroupBlockDiagEquivPerm m).symm σ)
      ⟨diagRealMatrix p, diagRealMatrix_mem_diagHermSubmodule p⟩ : HermMatrix (Σ l, m l)) =
      diagRealMatrix (fun ⟨l, i⟩ ↦ p ⟨l, (σ l)⁻¹ i⟩) := by
  rw [weylGroupBlockDiagEquivPerm_symm_apply, weylGroupActHom_mk]
  change hermConjGL (blockDiagGLHom m ℂ (fun l ↦ permUnitaryGL (m l) (σ l))) (diagRealMatrix p) = _
  rw [← blockHermMatrix_diagRealMatrix m p, hermConjGL_blockDiagGLHom]
  simp_rw [hermConjGL_permUnitaryGL_diagRealMatrix]
  exact blockHermMatrix_diagRealMatrix m (fun ⟨l, i⟩ ↦ p ⟨l, (σ l)⁻¹ i⟩)

/-- Action of `w : WeylGroup (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l))` via
`weylGroupBlockDiagEquivPerm`. -/
theorem weylGroupBlockDiagEquivPerm_apply_act {ι : Type*} (m : ι → Type*) [Fintype ι]
    [DecidableEq ι] [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (w : WeylGroup (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l))) (p : (Σ l, m l) → ℝ) :
    (weylGroupActHom (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l)) w
      ⟨diagRealMatrix p, diagRealMatrix_mem_diagHermSubmodule p⟩ : HermMatrix (Σ l, m l)) =
      diagRealMatrix (fun ⟨l, i⟩ ↦ p ⟨l, (weylGroupBlockDiagEquivPerm m w l)⁻¹ i⟩) := by
  simpa only [MulEquiv.symm_apply_apply] using
    weylGroupBlockDiagEquivPerm_symm_act m (weylGroupBlockDiagEquivPerm m w) p

/-- Unfolding characterization of `Matrix.weylGroupBlockDiagEquivPerm`: `w` corresponds to `σ`
iff `w` acts on `diagHermSubmodule (Σ l, m l)` by permuting each block `l` via `(σ l)⁻¹`. -/
theorem weylGroupBlockDiagEquivPerm_def {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)]
    (w : WeylGroup (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l)))
    (σ : ∀ l, Equiv.Perm (m l)) :
    weylGroupBlockDiagEquivPerm m w = σ ↔
      ∀ p : (Σ l, m l) → ℝ,
        (weylGroupActHom (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l)) w
          ⟨diagRealMatrix p, diagRealMatrix_mem_diagHermSubmodule p⟩ :
          HermMatrix (Σ l, m l)) =
          diagRealMatrix (fun ⟨l, i⟩ ↦ p ⟨l, (σ l)⁻¹ i⟩) := by
  refine ⟨fun h p ↦ h ▸ weylGroupBlockDiagEquivPerm_apply_act m w p, fun h ↦ ?_⟩
  rw [← (weylGroupBlockDiagEquivPerm m).apply_symm_apply σ, EquivLike.apply_eq_iff_eq]
  apply weylGroupActHom_injective (blockDiagSubgroup m ℂ) (diagHermSubmodule (Σ l, m l))
  ext ⟨X, hX⟩ i j
  obtain ⟨p, rfl⟩ : ∃ p, X = diagRealMatrix p :=
    ⟨_, eq_diagRealMatrix_of_mem_diagHermSubmodule hX⟩
  exact congrArg (fun M : HermMatrix (Σ l, m l) ↦ M.val i j)
    ((h p).trans (weylGroupBlockDiagEquivPerm_symm_act m σ p).symm)

/-- Closed Weyl chamber `C = ∏_l diag(ℝ^{d l}_↓)` inside `diagHermSubmodule (Σ l, Fin (d l))`. -/
def blockDiagSortedChamber {ι : Type*} (d : ι → ℕ) :
    Set (HermMatrix (Σ l, Fin (d l))) :=
  { X : HermMatrix (Σ l, Fin (d l)) |
    X ∈ diagHermSubmodule (Σ l, Fin (d l)) ∧
      ∀ l : ι, Antitone (fun i : Fin (d l) ↦ (X.val ⟨l, i⟩ ⟨l, i⟩).re) }

/-- Definitional unfolding of `Matrix.blockDiagSortedChamber`. -/
theorem blockDiagSortedChamber_def {ι : Type*} (d : ι → ℕ) :
    blockDiagSortedChamber d =
      { X : HermMatrix (Σ l, Fin (d l)) |
        X ∈ diagHermSubmodule (Σ l, Fin (d l)) ∧
          ∀ l : ι, Antitone (fun i : Fin (d l) ↦ (X.val ⟨l, i⟩ ⟨l, i⟩).re) } := by
  rw [blockDiagSortedChamber]

/-- Membership characterization for `Matrix.blockDiagSortedChamber`. -/
@[simp]
theorem mem_blockDiagSortedChamber_iff {ι : Type*} (d : ι → ℕ)
    {X : HermMatrix (Σ l, Fin (d l))} :
    X ∈ blockDiagSortedChamber d ↔
      X ∈ diagHermSubmodule (Σ l, Fin (d l)) ∧
        ∀ l : ι, Antitone (fun i : Fin (d l) ↦ (X.val ⟨l, i⟩ ⟨l, i⟩).re) := by
  rw [blockDiagSortedChamber_def]; rfl

/-- Blockwise sorted-spectrum map `s(X) = blockDiag(spec(X_l))_l`. -/
def blockDiagSpecMap {ι : Type*} (d : ι → ℕ) [DecidableEq ι]
    (X : HermMatrix (Σ l, Fin (d l))) : HermMatrix (Σ l, Fin (d l)) :=
  blockHermMatrix (fun l ↦ specDiagMap (d l) (extractBlockHerm l X))

/-- Definitional unfolding of `Matrix.blockDiagSpecMap`. -/
theorem blockDiagSpecMap_def {ι : Type*} (d : ι → ℕ) [DecidableEq ι]
    (X : HermMatrix (Σ l, Fin (d l))) :
    blockDiagSpecMap d X =
      blockHermMatrix (fun l ↦ specDiagMap (d l) (extractBlockHerm l X)) := by
  rw [blockDiagSpecMap]

private lemma blockDiag_orbit_imp_eq_specMap {ι : Type*} (d : ι → ℕ) [Fintype ι] [DecidableEq ι]
    (X : hadamardSymmetricHermLieAlg (blockDiagSubgroup (fun l ↦ Fin (d l)) ℂ))
    {u : GL (Σ l, Fin (d l)) ℂ}
    (hu : u ∈ hadamardSymmetricMaxCompact (blockDiagSubgroup (fun l ↦ Fin (d l)) ℂ))
    (hY : hermConjGL u X.1 ∈ blockDiagSortedChamber d) :
    hermConjGL u X.1 = blockDiagSpecMap d X.1 := by
  let m : ι → Type := fun l ↦ Fin (d l)
  have hXbd : X.1 ∈ blockDiagHermSubmodule m :=
    hadamardSymmetricHermLieAlg_blockDiagSubgroup_eq m ▸ X.2
  have hu_mem := (mem_hadamardSymmetricMaxCompact_iff (blockDiagSubgroup m ℂ) u).mp hu
  rw [hermConjGL_blockExtract_eq hu_mem.1 hXbd] at hY ⊢
  rw [mem_blockDiagSortedChamber_iff] at hY
  rw [blockDiagSpecMap_def]
  congr 1; funext l
  have hYl : hermConjGL (blockExtractGL m u hu_mem.1 l) (extractBlockHerm l X.1) ∈
      sortedDiagChamber (d l) :=
    mem_sortedDiagChamber_iff.mpr
      ⟨mem_diagHermSubmodule_iff.mpr fun a b hab ↦ by
        simpa using mem_diagHermSubmodule_iff.mp hY.1 ⟨l, a⟩ ⟨l, b⟩
          (fun h ↦ hab (by injection h)),
       fun a b hab ↦ by simpa using hY.2 l hab⟩
  have hspec := herm_spec_eq_of_unitary_conj
    (u := blockExtractGL m u hu_mem.1 l) (X := extractBlockHerm l X.1)
    (Y := hermConjGL (blockExtractGL m u hu_mem.1 l) (extractBlockHerm l X.1))
    (blockExtractGL_mem_unitary_of_mem hu_mem.1 hu_mem.2 l) rfl
  rwa [specDiagMap_eq_self_of_mem_sortedDiagChamber hYl] at hspec

private lemma blockDiag_eq_specMap_imp_orbit {ι : Type*} (d : ι → ℕ) [Fintype ι] [DecidableEq ι]
    (X : hadamardSymmetricHermLieAlg (blockDiagSubgroup (fun l ↦ Fin (d l)) ℂ))
    {Y : HermMatrix (Σ l, Fin (d l))} (hYX : Y = blockDiagSpecMap d X.1) :
    ∃ u ∈ hadamardSymmetricMaxCompact (blockDiagSubgroup (fun l ↦ Fin (d l)) ℂ),
      Y = hermConjGL u X.1 := by
  let m : ι → Type := fun l ↦ Fin (d l)
  have hXbd : X.1 ∈ blockDiagHermSubmodule m :=
    hadamardSymmetricHermLieAlg_blockDiagSubgroup_eq m ▸ X.2
  choose f hfU hfeq using fun l : ι ↦ exists_unitary_conj_specDiagMap (extractBlockHerm l X.1)
  refine ⟨blockDiagGLHom m ℂ f, (mem_hadamardSymmetricMaxCompact_iff (blockDiagSubgroup m ℂ) _).mpr
    ⟨(range_blockDiagGLHom m ℂ).symm ▸ ⟨_, rfl⟩, blockDiagGLHom_mem_unitary m hfU⟩, ?_⟩
  rw [hYX, blockDiagSpecMap_def]
  conv_rhs => rw [eq_blockHermMatrix_of_mem_blockDiagHermSubmodule hXbd, hermConjGL_blockDiagGLHom]
  exact congrArg blockHermMatrix (funext hfeq)

/-- Canonical Weyl chamber cross-section for `blockDiagSubgroup (fun l ↦ Fin (d l)) ℂ`
and `diagHermSubmodule (Σ l, Fin (d l))`. -/
def blockDiagWeylChamberCrossSection {ι : Type*} (d : ι → ℕ) [Fintype ι] [DecidableEq ι] :
    WeylChamberCrossSection (blockDiagSubgroup (fun l ↦ Fin (d l)) ℂ)
      (diagHermSubmodule (Σ l, Fin (d l))) where
  chamber := blockDiagSortedChamber d
  subset_cartan _ h := (mem_blockDiagSortedChamber_iff d).mp h |>.1
  isClosed := by
    have h2 : {X : HermMatrix (Σ l, Fin (d l)) |
        ∀ l : ι, Antitone (fun i : Fin (d l) ↦ (X.val ⟨l, i⟩ ⟨l, i⟩).re)} =
        ⋂ l : ι, ⋂ i : Fin (d l), ⋂ j : Fin (d l), ⋂ _ : i ≤ j,
          {X : HermMatrix (Σ l, Fin (d l)) |
            HermMatrix.entryReCLM (n := Σ l, Fin (d l)) ⟨l, j⟩ ⟨l, j⟩ X ≤
              HermMatrix.entryReCLM (n := Σ l, Fin (d l)) ⟨l, i⟩ ⟨l, i⟩ X} := by
      ext X; simp [Antitone, HermMatrix.entryReCLM_apply]
    have h2c : IsClosed {X : HermMatrix (Σ l, Fin (d l)) |
        ∀ l : ι, Antitone (fun i : Fin (d l) ↦ (X.val ⟨l, i⟩ ⟨l, i⟩).re)} := by
      rw [h2]
      exact isClosed_iInter fun l ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_iInter fun _ ↦ isClosed_le
          (HermMatrix.entryReCLM (n := Σ l, Fin (d l)) ⟨l, j⟩ ⟨l, j⟩).continuous
          (HermMatrix.entryReCLM (n := Σ l, Fin (d l)) ⟨l, i⟩ ⟨l, i⟩).continuous
    rw [blockDiagSortedChamber_def]; exact (isClosed_diagHermSubmodule _).inter h2c
  isConvex := fun X hX Y hY a b ha hb _ ↦ by
    rw [mem_blockDiagSortedChamber_iff] at hX hY ⊢
    refine ⟨(diagHermSubmodule _).add_mem ((diagHermSubmodule _).smul_mem a hX.1)
      ((diagHermSubmodule _).smul_mem b hY.1), fun l i j hij ↦ ?_⟩
    simpa [HermMatrix.val_add, HermMatrix.val_smul] using add_le_add
      (mul_le_mul_of_nonneg_left (hX.2 l hij) ha) (mul_le_mul_of_nonneg_left (hY.2 l hij) hb)
  cone_smul {t} ht {X} hX := by
    rw [mem_blockDiagSortedChamber_iff] at hX ⊢
    refine ⟨(diagHermSubmodule _).smul_mem t hX.1, fun l i j hij ↦ ?_⟩
    simpa [HermMatrix.val_smul] using mul_le_mul_of_nonneg_left (hX.2 l hij) ht
  map X := blockDiagSpecMap d X.1
  map_mem X := by
    rw [mem_blockDiagSortedChamber_iff, mem_diagHermSubmodule_iff, blockDiagSpecMap_def]
    refine ⟨fun ⟨l₁, i₁⟩ ⟨l₂, i₂⟩ hne ↦ ?_, fun l i j hij ↦ by
      simpa using (mem_sortedDiagChamber_iff.mp
        (specDiagMap_mem_sortedDiagChamber (d l) (extractBlockHerm l X.1))).2 hij⟩
    rw [val_blockHermMatrix]
    by_cases hl : l₁ = l₂
    · subst hl; simp only [Matrix.blockDiagonal'_apply_eq]
      exact mem_diagHermSubmodule_iff.mp
        (specDiagMap_mem_sortedDiagChamber (d l₁) _).1 i₁ i₂ (fun h ↦ hne (by subst h; rfl))
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hl]
  continuous_map := continuous_blockHermMatrix.comp <| continuous_pi fun l ↦
    (continuous_specDiagMap (d l)).comp
      ((continuous_extractBlockHerm l).comp continuous_subtype_val)
  orbit_unique X _ hY :=
    ⟨by rintro ⟨u, hu, rfl⟩; exact blockDiag_orbit_imp_eq_specMap d X hu hY,
     blockDiag_eq_specMap_imp_orbit d X⟩

/-- Underlying chamber of `Matrix.blockDiagWeylChamberCrossSection`. -/
@[simp]
theorem blockDiagWeylChamberCrossSection_chamber {ι : Type*} (d : ι → ℕ)
    [Fintype ι] [DecidableEq ι] :
    (blockDiagWeylChamberCrossSection d).chamber = blockDiagSortedChamber d := by
  rw [blockDiagWeylChamberCrossSection]

/-- Evaluation of `blockDiagWeylChamberCrossSection`'s orbit selector. -/
@[simp]
theorem blockDiagWeylChamberCrossSection_map {ι : Type*} (d : ι → ℕ) [Fintype ι] [DecidableEq ι]
    (X : hadamardSymmetricHermLieAlg (blockDiagSubgroup (fun l ↦ Fin (d l)) ℂ)) :
    (blockDiagWeylChamberCrossSection d).map X = blockDiagSpecMap d X.1 := by
  rw [blockDiagWeylChamberCrossSection]

/-- Definitional unfolding of `Matrix.blockDiagWeylChamberCrossSection`. -/
theorem blockDiagWeylChamberCrossSection_def {ι : Type*} (d : ι → ℕ) [Fintype ι] [DecidableEq ι] :
    (blockDiagWeylChamberCrossSection d).chamber = blockDiagSortedChamber d ∧
      (blockDiagWeylChamberCrossSection d).map = fun X ↦ blockDiagSpecMap d X.1 :=
  ⟨blockDiagWeylChamberCrossSection_chamber d, funext (blockDiagWeylChamberCrossSection_map d)⟩

/-- Non-vacuity witness for `DiagonalWeylChamber`: exhibits the Weyl chamber cross-sections for
`GL(Fin 2)`, `diagMatrixSubgroup (Fin 2) ℂ`, and
`blockDiagSubgroup (fun l : Fin 2 ↦ Fin (if l.1 = 0 then 2 else 1)) ℂ`. -/
theorem cartanWeylSubspace_fin_two_witness :
    let X : HermMatrix (Fin 2) := diagRealMatrix ![1, 3]
    (sortedDiagWeylChamberCrossSection 2).map
        ⟨X, (mem_hadamardSymmetricHermLieAlg_iff).mpr fun _ ↦ Subgroup.mem_top _⟩ ∈
        sortedDiagChamber 2 ∧
      Nonempty (WeylChamberCrossSection (diagMatrixSubgroup (Fin 2) ℂ)
        (diagHermSubmodule (Fin 2))) ∧
      Nonempty (WeylChamberCrossSection
        (blockDiagSubgroup (fun l : Fin 2 ↦ Fin (if l.1 = 0 then 2 else 1)) ℂ)
        (diagHermSubmodule (Σ l : Fin 2, Fin (if l.1 = 0 then 2 else 1)))) :=
  ⟨specDiagMap_mem_sortedDiagChamber 2 _,
    ⟨diagTrivialWeylChamberCrossSection (Fin 2)⟩,
    ⟨blockDiagWeylChamberCrossSection (fun l : Fin 2 ↦ if l.1 = 0 then 2 else 1)⟩⟩
end BlockDiagonal
end Matrix
end
