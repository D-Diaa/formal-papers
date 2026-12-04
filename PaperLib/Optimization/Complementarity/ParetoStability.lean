/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Complementarity.ParetoEigenvalue

import PaperLib.Analysis.Calculus.ParametricImplicit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Pareto Eigenvalue Gauge Symmetries and Baillon–Seeger Supportwise Stability

This module establishes gauge invariances of Pareto eigenvalues and supportwise Pareto production
under index bijections, positive diagonal similarities, and positive affine transformations, proves
Jacobi's characteristic-polynomial derivative trace identity and the adjugate column certificate for
regular production, and derives Baillon–Seeger supportwise lower stability under small matrix
perturbations under standard Lean axioms.

## Main declarations

- Gauge invariances: `Matrix.isParetoEigenvalue_submatrix_equiv_iff`,
  `Matrix.paretoSpectrum_submatrix_equiv`, `Matrix.producesPareto_submatrix_equiv_iff`,
  `Matrix.regularlyProducesPareto_submatrix_equiv_iff`,
  `Matrix.paretoSupportSpectrum_submatrix_equiv`,
  `Matrix.isRegularParetoEigenvalue_submatrix_equiv_iff`,
  `Matrix.regularParetoSpectrum_submatrix_equiv`,
  `Matrix.producesPareto_inv_diagonal_mul_diagonal_iff`,
  `Matrix.regularlyProducesPareto_inv_diagonal_mul_diagonal_iff`,
  `Matrix.paretoSupportSpectrum_inv_diagonal_mul_diagonal`,
  `Matrix.isParetoEigenvalue_inv_diagonal_mul_diagonal_iff`,
  `Matrix.isRegularParetoEigenvalue_inv_diagonal_mul_diagonal_iff`,
  `Matrix.paretoSpectrum_inv_diagonal_mul_diagonal`,
  `Matrix.regularParetoSpectrum_inv_diagonal_mul_diagonal`,
  `Matrix.producesPareto_smul_add_smul_one_iff`,
  `Matrix.regularlyProducesPareto_smul_add_smul_one_iff`,
  `Matrix.paretoSupportSpectrum_smul_add_smul_one`,
  `Matrix.isParetoEigenvalue_smul_add_smul_one_iff`,
  `Matrix.isRegularParetoEigenvalue_smul_add_smul_one_iff`,
  `Matrix.paretoSpectrum_smul_add_smul_one`,
  `Matrix.regularParetoSpectrum_smul_add_smul_one`,
  `Matrix.producesPareto_smul_inv_diagonal_submatrix_add_iff`,
  `Matrix.regularlyProducesPareto_smul_inv_diagonal_submatrix_add_iff`,
  `Matrix.paretoSupportSpectrum_smul_inv_diagonal_submatrix_add`,
  `Matrix.regularParetoSpectrum_smul_inv_diagonal_submatrix_add`,
  `Matrix.paretoSpectrum_smul_inv_diagonal_submatrix_add`.
- Adjugate certificate and supportwise lower stability:
  `Matrix.regularlyProducesPareto_of_adjugate`,
  `Matrix.exists_open_nhds_regularlyProducesPareto`.
- Non-degenerate `2 × 2` benchmark:
  `Matrix.paretoSpectrum_of_zero_one_one_two`,
  `Matrix.regularParetoSpectrum_of_zero_one_one_two`,
  `Matrix.ncard_regularParetoSpectrum_of_zero_one_one_two`,
  `Matrix.ncard_paretoSpectrum_of_zero_one_one_two`.
-/

public section

noncomputable section

open Polynomial

namespace Matrix

/-! ### 1. Gauge invariances: permutations, positive diagonal similarity, and affine shifts -/

section Helpers

private lemma rootMultiplicity_eq_one_iff_eval {p : ℝ[X]} (hp : p ≠ 0) {μ : ℝ} :
    Polynomial.rootMultiplicity μ p = 1 ↔ p.eval μ = 0 ∧ p.derivative.eval μ ≠ 0 := by
  have hpos := Polynomial.rootMultiplicity_pos hp (x := μ)
  have hgt := Polynomial.one_lt_rootMultiplicity_iff_isRoot hp (t := μ)
  constructor
  · intro h1
    have h0 : p.IsRoot μ := hpos.mp (by omega)
    exact ⟨h0, fun hd ↦ hgt.not.mp (by omega) ⟨h0, hd⟩⟩
  · rintro ⟨h0, hd⟩
    have hp0 : 0 < Polynomial.rootMultiplicity μ p := hpos.mpr h0
    have hn1 : ¬ 1 < Polynomial.rootMultiplicity μ p := hgt.not.mpr fun ⟨_, hd'⟩ ↦ hd hd'
    omega

private lemma scalar_eq_smul_one {n : Type*} [Fintype n] [DecidableEq n] (t : ℝ) :
    Matrix.scalar n t = t • (1 : Matrix n n ℝ) :=
  (smul_one_eq_diagonal t).symm

private lemma inv_diagonal_of_pos {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, 0 < d i) : (diagonal d)⁻¹ = diagonal d⁻¹ := by
  refine inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal]
  have h1 : (fun i ↦ d⁻¹ i * d i) = 1 := funext fun i ↦ inv_mul_cancel₀ (hd i).ne'
  rw [h1, diagonal_one']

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

end Helpers

section EquivInvarianceNoDecidable

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma isParetoEigenvalue_submatrix_equiv_of (e : κ ≃ ι) {A : Matrix ι ι ℝ} {μ : ℝ}
    (h : A.IsParetoEigenvalue μ) : (A.submatrix e e).IsParetoEigenvalue μ := by
  obtain ⟨x, hx_ne, hx_nn, hw_nn, hdot⟩ := isParetoEigenvalue_iff.mp h
  have hmv : (A.submatrix e e) *ᵥ (x ∘ e) = (A *ᵥ x) ∘ e :=
    funext fun k ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl
  refine isParetoEigenvalue_iff.mpr
    ⟨x ∘ e, fun h0 ↦ hx_ne (by ext i; simpa using congrFun h0 (e.symm i)),
      fun k ↦ hx_nn (e k), fun k ↦ by simpa [hmv, Pi.sub_apply, Pi.smul_apply] using hw_nn (e k),
      ?_⟩
  simpa [dotProduct, hmv, Pi.sub_apply, Pi.smul_apply] using
    (Fintype.sum_equiv e _ _ fun _ ↦ rfl).trans hdot

/-- Reindexing along `e : κ ≃ ι` preserves and reflects Pareto eigenvalues. -/
theorem isParetoEigenvalue_submatrix_equiv_iff (e : κ ≃ ι) {A : Matrix ι ι ℝ} {μ : ℝ} :
    (A.submatrix e e).IsParetoEigenvalue μ ↔ A.IsParetoEigenvalue μ := by
  refine ⟨fun h ↦ ?_, isParetoEigenvalue_submatrix_equiv_of e⟩
  have h' := isParetoEigenvalue_submatrix_equiv_of e.symm h
  rwa [show (A.submatrix e e).submatrix e.symm e.symm = A from Matrix.ext fun _ _ ↦ by simp] at h'

/-- Reindexing along `e : κ ≃ ι` preserves the Pareto spectrum. -/
theorem paretoSpectrum_submatrix_equiv (e : κ ≃ ι) (A : Matrix ι ι ℝ) :
    (A.submatrix e e).paretoSpectrum = A.paretoSpectrum := by
  ext μ
  rw [mem_paretoSpectrum_iff, mem_paretoSpectrum_iff]
  exact isParetoEigenvalue_submatrix_equiv_iff e

end EquivInvarianceNoDecidable

section Invariances

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Simultaneous row and column reindexing along `e : κ ≃ ι` preserves and reflects supportwise
Pareto production. -/
theorem producesPareto_submatrix_equiv_iff (e : κ ≃ ι) {A : Matrix ι ι ℝ} {J : Finset κ}
    {μ : ℝ} :
    (A.submatrix e e).ProducesPareto J μ ↔ A.ProducesPareto (J.map e.toEmbedding) μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix_embedding e.toEmbedding⟩
  have hA : (A.submatrix e e).submatrix e.symm.toEmbedding e.symm.toEmbedding = A :=
    Matrix.ext fun i j ↦ by simp
  have hJ : (J.map e.toEmbedding).map e.symm.toEmbedding = J := by ext k; simp
  have hsub := ProducesPareto.submatrix_embedding (A := A.submatrix e e) e.symm.toEmbedding
    (J := J.map e.toEmbedding) (hJ.symm ▸ h)
  rwa [hA] at hsub

private lemma regularlyProducesPareto_submatrix_equiv_of_map (e : κ ≃ ι) {A : Matrix ι ι ℝ}
    {J : Finset κ} {μ : ℝ} (h : A.RegularlyProducesPareto (J.map e.toEmbedding) μ) :
    (A.submatrix e e).RegularlyProducesPareto J μ := by
  obtain ⟨hJe, hmult, w, hw_pos, heig, hslack⟩ := regularlyProducesPareto_iff.mp h
  let eJ : J ≃ ↥(J.map e.toEmbedding) :=
    { toFun := fun j ↦ ⟨e j.1, Finset.mem_map_of_mem e.toEmbedding j.2⟩
      invFun := fun i ↦ ⟨e.symm i.1, by
        obtain ⟨k, hk, hke⟩ := Finset.mem_map.mp i.2
        exact (e.symm_apply_eq.mpr hke.symm) ▸ hk⟩
      left_inv := fun j ↦ Subtype.ext (e.symm_apply_apply j.1)
      right_inv := fun i ↦ Subtype.ext (e.apply_symm_apply i.1) }
  have hchar : ((A.submatrix e e).submatrix (Subtype.val : J → κ) Subtype.val).charpoly =
      (A.submatrix (Subtype.val : ↥(J.map e.toEmbedding) → ι) Subtype.val).charpoly := by
    have hre : (A.submatrix e e).submatrix (Subtype.val : J → κ) Subtype.val =
        reindex eJ.symm eJ.symm
          (A.submatrix (Subtype.val : ↥(J.map e.toEmbedding) → ι) Subtype.val) :=
      Matrix.ext fun _ _ ↦ rfl
    rw [hre, charpoly_reindex]
  refine regularlyProducesPareto_iff.mpr ⟨Finset.map_nonempty.mp hJe, hchar.symm ▸ hmult,
    fun j ↦ w (eJ j), fun j ↦ hw_pos (eJ j), ?_, ?_⟩
  · ext j
    have hj := congrFun heig (eJ j)
    simp only [mulVec, dotProduct, submatrix_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    rw [← hj]
    exact Fintype.sum_equiv eJ _ _ fun _ ↦ rfl
  · intro k
    have hk_not : e k.1 ∉ J.map e.toEmbedding :=
      (Finset.mem_map' e.toEmbedding).not.mpr (Finset.mem_compl.mp k.2)
    have hs := hslack ⟨e k.1, Finset.mem_compl.mpr hk_not⟩
    simp only [mulVec, dotProduct, submatrix_apply] at hs ⊢
    exact hs.trans_eq (Fintype.sum_equiv eJ _ _ fun _ ↦ rfl).symm

/-- Simultaneous row and column reindexing along `e : κ ≃ ι` preserves and reflects regular
supportwise Pareto production. -/
theorem regularlyProducesPareto_submatrix_equiv_iff (e : κ ≃ ι) {A : Matrix ι ι ℝ}
    {J : Finset κ} {μ : ℝ} :
    (A.submatrix e e).RegularlyProducesPareto J μ ↔
      A.RegularlyProducesPareto (J.map e.toEmbedding) μ := by
  refine ⟨fun h ↦ ?_, regularlyProducesPareto_submatrix_equiv_of_map e⟩
  have hA : (A.submatrix e e).submatrix e.symm e.symm = A := Matrix.ext fun i j ↦ by simp
  have hJ : (J.map e.toEmbedding).map e.symm.toEmbedding = J := by ext k; simp
  have hsub := regularlyProducesPareto_submatrix_equiv_of_map e.symm (A := A.submatrix e e)
    (J := J.map e.toEmbedding) (hJ.symm ▸ h)
  rwa [hA] at hsub

/-- Reindexing along `e : κ ≃ ι` identifies the support Pareto spectrum on `J` with that on
`J.map e.toEmbedding`. -/
theorem paretoSupportSpectrum_submatrix_equiv (e : κ ≃ ι) (A : Matrix ι ι ℝ) (J : Finset κ) :
    (A.submatrix e e).paretoSupportSpectrum J = A.paretoSupportSpectrum (J.map e.toEmbedding) := by
  ext μ
  rw [mem_paretoSupportSpectrum_iff, mem_paretoSupportSpectrum_iff]
  exact producesPareto_submatrix_equiv_iff e

/-- Reindexing along `e : κ ≃ ι` preserves and reflects regular Pareto eigenvalues. -/
theorem isRegularParetoEigenvalue_submatrix_equiv_iff (e : κ ≃ ι) {A : Matrix ι ι ℝ} {μ : ℝ} :
    (A.submatrix e e).IsRegularParetoEigenvalue μ ↔ A.IsRegularParetoEigenvalue μ := by
  simp only [isRegularParetoEigenvalue_iff, regularlyProducesPareto_submatrix_equiv_iff]
  refine ⟨fun ⟨J, hJ⟩ ↦ ⟨J.map e.toEmbedding, hJ⟩, fun ⟨K, hK⟩ ↦ ⟨K.map e.symm.toEmbedding, ?_⟩⟩
  have hmap : (K.map e.symm.toEmbedding).map e.toEmbedding = K := by ext i; simp
  rwa [hmap]

/-- Reindexing along `e : κ ≃ ι` preserves the regular Pareto spectrum. -/
theorem regularParetoSpectrum_submatrix_equiv (e : κ ≃ ι) (A : Matrix ι ι ℝ) :
    (A.submatrix e e).regularParetoSpectrum = A.regularParetoSpectrum := by
  ext μ
  rw [mem_regularParetoSpectrum_iff, mem_regularParetoSpectrum_iff]
  exact isRegularParetoEigenvalue_submatrix_equiv_iff e

private lemma inv_diagonal_mul_diagonal_apply {A : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (i j : ι) : ((diagonal d)⁻¹ * A * diagonal d) i j = (d i)⁻¹ * A i j * d j := by
  have hM : (diagonal d)⁻¹ * A * diagonal d = diagonal d⁻¹ * A * diagonal d := by
    rw [inv_diagonal_of_pos hd]
  rw [hM, mul_diagonal, diagonal_mul]; rfl

private lemma charpoly_submatrix_inv_diagonal_mul_diagonal {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (J : Finset ι) :
    (((diagonal d)⁻¹ * A * diagonal d).submatrix (Subtype.val : J → ι) Subtype.val).charpoly =
      (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly := by
  let P : Matrix J J ℝ := diagonal fun j : J ↦ d j.1
  have hP_det : P.det ≠ 0 := by
    rw [det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hd j.1).ne'
  refine (charpoly_eq_of_mul_eq_mul hP_det ?_).symm
  refine Matrix.ext fun j₁ j₂ ↦ ?_
  rw [mul_diagonal, diagonal_mul, submatrix_apply, submatrix_apply,
    inv_diagonal_mul_diagonal_apply hd]
  have h1 := (hd j₁.1).ne'; field_simp [h1]

omit [Fintype ι] [DecidableEq ι] in
private lemma sum_inv_diagonal_conj_mul {A : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {J : Finset ι} (u : J → ℝ) (i : ι) :
    (∑ j : J, (d i)⁻¹ * A i j.1 * d j.1 * ((d j.1)⁻¹ * u j)) =
      (d i)⁻¹ * ∑ j : J, A i j.1 * u j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdj := (hd j.1).ne'; field_simp [hdj]

private lemma producesPareto_inv_diagonal_mul_diagonal_of {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {J : Finset ι} {μ : ℝ} (h : A.ProducesPareto J μ) :
    ((diagonal d)⁻¹ * A * diagonal d).ProducesPareto J μ := by
  obtain ⟨hJ, u, hu_pos, heig, hslack⟩ := producesPareto_iff.mp h
  refine producesPareto_iff.mpr
    ⟨hJ, fun j ↦ (d j.1)⁻¹ * u j, fun j ↦ mul_pos (inv_pos.mpr (hd j.1)) (hu_pos j), ?_, ?_⟩
  · ext i
    have hi := congrFun heig i
    simp only [mulVec, dotProduct, submatrix_apply, inv_diagonal_mul_diagonal_apply hd,
      Pi.smul_apply, smul_eq_mul, sum_inv_diagonal_conj_mul hd] at hi ⊢
    rw [hi]; ring
  · intro i
    have hs := hslack i
    simp only [mulVec, dotProduct, submatrix_apply, inv_diagonal_mul_diagonal_apply hd,
      sum_inv_diagonal_conj_mul hd] at hs ⊢
    exact mul_nonneg (inv_pos.mpr (hd i.1)).le hs

private lemma inv_diagonal_conj_inv {A : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d⁻¹)⁻¹ * ((diagonal d)⁻¹ * A * diagonal d) * diagonal d⁻¹ = A := by
  refine Matrix.ext fun i j ↦ ?_
  have hd_inv : ∀ k, 0 < d⁻¹ k := fun k ↦ inv_pos.mpr (hd k)
  rw [inv_diagonal_mul_diagonal_apply hd_inv, inv_diagonal_mul_diagonal_apply hd]
  simp only [Pi.inv_apply, inv_inv]
  have hdi := (hd i).ne'; have hdj := (hd j).ne'
  field_simp [hdi, hdj]

/-- Positive diagonal similarity `(diagonal d)⁻¹ * A * diagonal d` (`d > 0`) preserves and
reflects supportwise Pareto production on every index subset `J`. -/
theorem producesPareto_inv_diagonal_mul_diagonal_iff {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {J : Finset ι} {μ : ℝ} :
    ((diagonal d)⁻¹ * A * diagonal d).ProducesPareto J μ ↔ A.ProducesPareto J μ := by
  refine ⟨fun h ↦ ?_, producesPareto_inv_diagonal_mul_diagonal_of hd⟩
  have h' := producesPareto_inv_diagonal_mul_diagonal_of (d := d⁻¹) (fun i ↦ inv_pos.mpr (hd i)) h
  rwa [inv_diagonal_conj_inv hd] at h'

private lemma regularlyProducesPareto_inv_diagonal_mul_diagonal_of {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {J : Finset ι} {μ : ℝ} (h : A.RegularlyProducesPareto J μ) :
    ((diagonal d)⁻¹ * A * diagonal d).RegularlyProducesPareto J μ := by
  obtain ⟨hJ, hmult, u, hu_pos, heig, hslack⟩ := regularlyProducesPareto_iff.mp h
  refine regularlyProducesPareto_iff.mpr
    ⟨hJ, (charpoly_submatrix_inv_diagonal_mul_diagonal hd J).symm ▸ hmult,
      fun j ↦ (d j.1)⁻¹ * u j, fun j ↦ mul_pos (inv_pos.mpr (hd j.1)) (hu_pos j), ?_, ?_⟩
  · ext i
    have hi := congrFun heig i
    simp only [mulVec, dotProduct, submatrix_apply, inv_diagonal_mul_diagonal_apply hd,
      Pi.smul_apply, smul_eq_mul, sum_inv_diagonal_conj_mul hd] at hi ⊢
    rw [hi]; ring
  · intro i
    have hs := hslack i
    simp only [mulVec, dotProduct, submatrix_apply, inv_diagonal_mul_diagonal_apply hd,
      sum_inv_diagonal_conj_mul hd] at hs ⊢
    exact mul_pos (inv_pos.mpr (hd i.1)) hs

/-- Positive diagonal similarity `(diagonal d)⁻¹ * A * diagonal d` (`d > 0`) preserves and
reflects regular supportwise Pareto production on every index subset `J`. -/
theorem regularlyProducesPareto_inv_diagonal_mul_diagonal_iff {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {J : Finset ι} {μ : ℝ} :
    ((diagonal d)⁻¹ * A * diagonal d).RegularlyProducesPareto J μ ↔
      A.RegularlyProducesPareto J μ := by
  refine ⟨fun h ↦ ?_, regularlyProducesPareto_inv_diagonal_mul_diagonal_of hd⟩
  have h' := regularlyProducesPareto_inv_diagonal_mul_diagonal_of (d := d⁻¹)
    (fun i ↦ inv_pos.mpr (hd i)) h
  rwa [inv_diagonal_conj_inv hd] at h'

/-- Positive diagonal similarity preserves the support Pareto spectrum on every `J`. -/
theorem paretoSupportSpectrum_inv_diagonal_mul_diagonal (A : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (J : Finset ι) :
    ((diagonal d)⁻¹ * A * diagonal d).paretoSupportSpectrum J = A.paretoSupportSpectrum J := by
  ext μ
  rw [mem_paretoSupportSpectrum_iff, mem_paretoSupportSpectrum_iff]
  exact producesPareto_inv_diagonal_mul_diagonal_iff hd

/-- Positive diagonal similarity preserves and reflects Pareto eigenvalues. -/
theorem isParetoEigenvalue_inv_diagonal_mul_diagonal_iff {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {μ : ℝ} :
    ((diagonal d)⁻¹ * A * diagonal d).IsParetoEigenvalue μ ↔ A.IsParetoEigenvalue μ := by
  simp only [isParetoEigenvalue_iff_exists_producesPareto,
    producesPareto_inv_diagonal_mul_diagonal_iff hd]

/-- Positive diagonal similarity preserves and reflects regular Pareto eigenvalues. -/
theorem isRegularParetoEigenvalue_inv_diagonal_mul_diagonal_iff {A : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {μ : ℝ} :
    ((diagonal d)⁻¹ * A * diagonal d).IsRegularParetoEigenvalue μ ↔
      A.IsRegularParetoEigenvalue μ := by
  simp only [isRegularParetoEigenvalue_iff,
    regularlyProducesPareto_inv_diagonal_mul_diagonal_iff hd]

/-- Positive diagonal similarity preserves the Pareto spectrum. -/
theorem paretoSpectrum_inv_diagonal_mul_diagonal (A : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    ((diagonal d)⁻¹ * A * diagonal d).paretoSpectrum = A.paretoSpectrum := by
  ext μ
  rw [mem_paretoSpectrum_iff, mem_paretoSpectrum_iff]
  exact isParetoEigenvalue_inv_diagonal_mul_diagonal_iff hd

/-- Positive diagonal similarity preserves the regular Pareto spectrum. -/
theorem regularParetoSpectrum_inv_diagonal_mul_diagonal (A : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    ((diagonal d)⁻¹ * A * diagonal d).regularParetoSpectrum = A.regularParetoSpectrum := by
  ext μ
  rw [mem_regularParetoSpectrum_iff, mem_regularParetoSpectrum_iff]
  exact isRegularParetoEigenvalue_inv_diagonal_mul_diagonal_iff hd

private lemma rootMultiplicity_smul_add_smul_one_eq_one_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {α : ℝ} (hα : 0 < α) (β μ : ℝ) :
    Polynomial.rootMultiplicity (α * μ + β) (α • M + β • (1 : Matrix n n ℝ)).charpoly = 1 ↔
      Polynomial.rootMultiplicity μ M.charpoly = 1 := by
  let p := M.charpoly
  let q := (α • M + β • (1 : Matrix n n ℝ)).charpoly
  have hp_ne : p ≠ 0 := (charpoly_monic _).ne_zero
  have hq_ne : q ≠ 0 := (charpoly_monic _).ne_zero
  have heval : ∀ t : ℝ, q.eval t = α ^ Fintype.card n * p.eval (α⁻¹ * (t - β)) := fun t ↦ by
    dsimp only [p, q]
    rw [eval_charpoly, eval_charpoly, scalar_eq_smul_one, scalar_eq_smul_one]
    have hmat : t • (1 : Matrix n n ℝ) - (α • M + β • 1) =
        α • ((α⁻¹ * (t - β)) • (1 : Matrix n n ℝ) - M) := by
      rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hα.ne', sub_smul, sub_sub, add_comm (α • M)]
    rw [hmat, det_smul]
  have hlin : HasDerivAt (fun t : ℝ ↦ α⁻¹ * (t - β)) α⁻¹ (α * μ + β) := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (α * μ + β)).sub_const β).const_mul α⁻¹
  have harg : α⁻¹ * (α * μ + β - β) = μ := by
    have hα_ne := hα.ne'; field_simp [hα_ne]; ring
  have hderiv_rhs : HasDerivAt (fun t : ℝ ↦ α ^ Fintype.card n * p.eval (α⁻¹ * (t - β)))
      (α ^ Fintype.card n * (p.derivative.eval μ * α⁻¹)) (α * μ + β) := by
    have hp_d : HasDerivAt (fun s : ℝ ↦ p.eval s) (p.derivative.eval μ)
        (α⁻¹ * (α * μ + β - β)) := harg.symm ▸ p.hasDerivAt μ
    exact (hp_d.comp (α * μ + β) hlin).const_mul (α ^ Fintype.card n)
  have hd_eq : q.derivative.eval (α * μ + β) =
      α ^ Fintype.card n * (p.derivative.eval μ * α⁻¹) :=
    (q.hasDerivAt (α * μ + β)).unique ((funext heval) ▸ hderiv_rhs)
  rw [rootMultiplicity_eq_one_iff_eval hq_ne, rootMultiplicity_eq_one_iff_eval hp_ne,
    heval (α * μ + β), harg, hd_eq]
  simp [pow_ne_zero _ hα.ne', inv_ne_zero hα.ne']

private lemma submatrix_smul_add_smul_one_Jc (A : Matrix ι ι ℝ) (α β : ℝ) (J : Finset ι) :
    (α • A + β • (1 : Matrix ι ι ℝ)).submatrix
        (Subtype.val : ↥(Jᶜ : Finset ι) → ι) (Subtype.val : J → ι) =
      α • A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) (Subtype.val : J → ι) := by
  refine Matrix.ext fun i j ↦ ?_
  have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_compl.mp i.2) (h ▸ j.2)
  simp [one_apply_ne hne]

/-- Positive affine transformation `α • A + β • 1` (`0 < α`) shifts supportwise Pareto production
from `μ` to `α * μ + β`. -/
theorem producesPareto_smul_add_smul_one_iff {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) (β : ℝ)
    {J : Finset ι} {μ : ℝ} :
    (α • A + β • 1).ProducesPareto J (α * μ + β) ↔ A.ProducesPareto J μ := by
  have hsubJ : (α • A + β • (1 : Matrix ι ι ℝ)).submatrix (Subtype.val : J → ι) Subtype.val =
      α • A.submatrix (Subtype.val : J → ι) Subtype.val + β • (1 : Matrix J J ℝ) := by
    simp [submatrix_add, submatrix_smul, submatrix_one _ Subtype.val_injective]
  simp only [producesPareto_iff, hsubJ, submatrix_smul_add_smul_one_Jc]
  refine and_congr_right fun _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, add_smul, mul_smul]
    simp [hα.ne']
  · refine forall_congr' fun i ↦ ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg_iff_of_pos_left hα

/-- Positive affine transformation `α • A + β • 1` (`0 < α`) shifts regular supportwise Pareto
production from `μ` to `α * μ + β`. -/
theorem regularlyProducesPareto_smul_add_smul_one_iff {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α)
    (β : ℝ) {J : Finset ι} {μ : ℝ} :
    (α • A + β • 1).RegularlyProducesPareto J (α * μ + β) ↔ A.RegularlyProducesPareto J μ := by
  have hsubJ : (α • A + β • (1 : Matrix ι ι ℝ)).submatrix (Subtype.val : J → ι) Subtype.val =
      α • A.submatrix (Subtype.val : J → ι) Subtype.val + β • (1 : Matrix J J ℝ) := by
    simp [submatrix_add, submatrix_smul, submatrix_one _ Subtype.val_injective]
  simp only [regularlyProducesPareto_iff, hsubJ, submatrix_smul_add_smul_one_Jc,
    rootMultiplicity_smul_add_smul_one_eq_one_iff hα β μ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun u ↦
    and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, add_smul, mul_smul]
    simp [hα.ne']
  · refine forall_congr' fun i ↦ ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact mul_pos_iff_of_pos_left hα

private lemma setOf_smul_add_eq_image {P Q : ℝ → Prop} {α : ℝ} (hα : 0 < α) (β : ℝ)
    (hPQ : ∀ μ, P (α * μ + β) ↔ Q μ) :
    {ν : ℝ | P ν} = (fun μ ↦ α * μ + β) '' {μ : ℝ | Q μ} := by
  ext ν
  refine ⟨fun hν ↦ ?_, fun ⟨μ, hμ, hμν⟩ ↦ hμν ▸ (hPQ μ).mpr hμ⟩
  have heq : α * (α⁻¹ * (ν - β)) + β = ν := by have hne := hα.ne'; field_simp [hne]; ring
  exact ⟨α⁻¹ * (ν - β), (hPQ _).mp (heq.symm ▸ hν), heq⟩

/-- Positive affine transformation shifts the support Pareto spectrum on `J` by `μ ↦ α * μ + β`. -/
theorem paretoSupportSpectrum_smul_add_smul_one (A : Matrix ι ι ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    (J : Finset ι) :
    (α • A + β • 1).paretoSupportSpectrum J = (fun μ ↦ α * μ + β) '' A.paretoSupportSpectrum J := by
  rw [paretoSupportSpectrum_def, paretoSupportSpectrum_def]
  exact setOf_smul_add_eq_image hα β fun _ ↦ producesPareto_smul_add_smul_one_iff hα β

/-- Positive affine transformation shifts Pareto eigenvalues from `μ` to `α * μ + β`. -/
theorem isParetoEigenvalue_smul_add_smul_one_iff {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α) (β : ℝ)
    {μ : ℝ} :
    (α • A + β • 1).IsParetoEigenvalue (α * μ + β) ↔ A.IsParetoEigenvalue μ := by
  simp only [isParetoEigenvalue_iff_exists_producesPareto,
    producesPareto_smul_add_smul_one_iff hα β]

/-- Positive affine transformation shifts regular Pareto eigenvalues from `μ` to `α * μ + β`. -/
theorem isRegularParetoEigenvalue_smul_add_smul_one_iff {A : Matrix ι ι ℝ} {α : ℝ} (hα : 0 < α)
    (β : ℝ) {μ : ℝ} :
    (α • A + β • 1).IsRegularParetoEigenvalue (α * μ + β) ↔ A.IsRegularParetoEigenvalue μ := by
  simp only [isRegularParetoEigenvalue_iff, regularlyProducesPareto_smul_add_smul_one_iff hα β]

/-- Positive affine transformation shifts the Pareto spectrum by `μ ↦ α * μ + β`. -/
theorem paretoSpectrum_smul_add_smul_one (A : Matrix ι ι ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (α • A + β • 1).paretoSpectrum = (fun μ ↦ α * μ + β) '' A.paretoSpectrum := by
  rw [paretoSpectrum_def, paretoSpectrum_def]
  exact setOf_smul_add_eq_image hα β fun _ ↦ isParetoEigenvalue_smul_add_smul_one_iff hα β

/-- Positive affine transformation shifts the regular Pareto spectrum by `μ ↦ α * μ + β`. -/
theorem regularParetoSpectrum_smul_add_smul_one (A : Matrix ι ι ℝ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (α • A + β • 1).regularParetoSpectrum = (fun μ ↦ α * μ + β) '' A.regularParetoSpectrum := by
  rw [regularParetoSpectrum_def, regularParetoSpectrum_def]
  exact setOf_smul_add_eq_image hα β fun _ ↦ isRegularParetoEigenvalue_smul_add_smul_one_iff hα β

/-- Combined gauge transformation invariance of `Matrix.ProducesPareto` under simultaneous index
equivalence `e : κ ≃ ι`, positive diagonal similarity, and positive affine shift. -/
theorem producesPareto_smul_inv_diagonal_submatrix_add_iff (e : κ ≃ ι) {A : Matrix ι ι ℝ}
    {d : κ → ℝ} (hd : ∀ k, 0 < d k) {α : ℝ} (hα : 0 < α) (β : ℝ) {J : Finset κ} {μ : ℝ} :
    (α • (diagonal d)⁻¹ * (A.submatrix e e) * diagonal d + β • 1).ProducesPareto J (α * μ + β) ↔
      A.ProducesPareto (J.map e.toEmbedding) μ := by
  rw [show α • (diagonal d)⁻¹ * (A.submatrix e e) * diagonal d =
      α • ((diagonal d)⁻¹ * (A.submatrix e e) * diagonal d) by simp,
    producesPareto_smul_add_smul_one_iff hα β, producesPareto_inv_diagonal_mul_diagonal_iff hd,
    producesPareto_submatrix_equiv_iff e]

/-- Combined gauge transformation invariance of `Matrix.RegularlyProducesPareto` under simultaneous
index equivalence `e : κ ≃ ι`, positive diagonal similarity, and positive affine shift. -/
theorem regularlyProducesPareto_smul_inv_diagonal_submatrix_add_iff (e : κ ≃ ι) {A : Matrix ι ι ℝ}
    {d : κ → ℝ} (hd : ∀ k, 0 < d k) {α : ℝ} (hα : 0 < α) (β : ℝ) {J : Finset κ} {μ : ℝ} :
    (α • (diagonal d)⁻¹ * (A.submatrix e e) * diagonal d + β • 1).RegularlyProducesPareto J
        (α * μ + β) ↔
      A.RegularlyProducesPareto (J.map e.toEmbedding) μ := by
  rw [show α • (diagonal d)⁻¹ * (A.submatrix e e) * diagonal d =
      α • ((diagonal d)⁻¹ * (A.submatrix e e) * diagonal d) by simp,
    regularlyProducesPareto_smul_add_smul_one_iff hα β,
    regularlyProducesPareto_inv_diagonal_mul_diagonal_iff hd,
    regularlyProducesPareto_submatrix_equiv_iff e]

/-- Combined gauge transformation law for `Matrix.paretoSupportSpectrum` on `J : Finset κ`. -/
theorem paretoSupportSpectrum_smul_inv_diagonal_submatrix_add (e : κ ≃ ι) (A : Matrix ι ι ℝ)
    {d : κ → ℝ} (hd : ∀ k, 0 < d k) {α : ℝ} (hα : 0 < α) (β : ℝ) (J : Finset κ) :
    (α • (diagonal d)⁻¹ * (A.submatrix e e) * diagonal d + β • 1).paretoSupportSpectrum J =
      (fun μ ↦ α * μ + β) '' A.paretoSupportSpectrum (J.map e.toEmbedding) := by
  rw [show α • (diagonal d)⁻¹ * (A.submatrix e e) * diagonal d =
      α • ((diagonal d)⁻¹ * (A.submatrix e e) * diagonal d) by simp,
    paretoSupportSpectrum_smul_add_smul_one _ hα β,
    paretoSupportSpectrum_inv_diagonal_mul_diagonal _ hd, paretoSupportSpectrum_submatrix_equiv e]

/-- Combined gauge transformation law for `Matrix.regularParetoSpectrum`. -/
theorem regularParetoSpectrum_smul_inv_diagonal_submatrix_add (e : κ ≃ ι) (A : Matrix ι ι ℝ)
    {d : κ → ℝ} (hd : ∀ k, 0 < d k) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (α • (diagonal d)⁻¹ * (A.submatrix e e) * diagonal d + β • 1).regularParetoSpectrum =
      (fun μ ↦ α * μ + β) '' A.regularParetoSpectrum := by
  rw [show α • (diagonal d)⁻¹ * (A.submatrix e e) * diagonal d =
      α • ((diagonal d)⁻¹ * (A.submatrix e e) * diagonal d) by simp,
    regularParetoSpectrum_smul_add_smul_one _ hα β,
    regularParetoSpectrum_inv_diagonal_mul_diagonal _ hd,
    regularParetoSpectrum_submatrix_equiv e]

end Invariances

section CombinedParetoSpectrumInvariance

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Combined gauge transformation law for `Matrix.paretoSpectrum`. -/
theorem paretoSpectrum_smul_inv_diagonal_submatrix_add (e : κ ≃ ι) (A : Matrix ι ι ℝ)
    {d : κ → ℝ} (hd : ∀ k, 0 < d k) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (α • (diagonal d)⁻¹ * (A.submatrix e e) * diagonal d + β • 1).paretoSpectrum =
      (fun μ ↦ α * μ + β) '' A.paretoSpectrum := by
  rw [show α • (diagonal d)⁻¹ * (A.submatrix e e) * diagonal d =
      α • ((diagonal d)⁻¹ * (A.submatrix e e) * diagonal d) by simp,
    paretoSpectrum_smul_add_smul_one _ hα β,
    paretoSpectrum_inv_diagonal_mul_diagonal _ hd, paretoSpectrum_submatrix_equiv e]

end CombinedParetoSpectrumInvariance

/-! ### 2. Adjugate certificate, Jacobi derivative identity, and Baillon–Seeger stability -/

section JacobiIdentity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_det_smul_one_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (M : Matrix ι ι 𝕜) (t : 𝕜) :
    HasDerivAt (fun s : 𝕜 ↦ (s • (1 : Matrix ι ι 𝕜) - M).det)
      ((t • (1 : Matrix ι ι 𝕜) - M).adjugate.trace) t := by
  have h := (differentiable_det (t • (1 : Matrix ι ι 𝕜) - M)).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).smul_const (1 : Matrix ι ι 𝕜)).sub_const M)
  have hfd : fderiv 𝕜 (det : Matrix ι ι 𝕜 → 𝕜) (t • (1 : Matrix ι ι 𝕜) - M)
      ((1 : 𝕜) • (1 : Matrix ι ι 𝕜)) = (t • (1 : Matrix ι ι 𝕜) - M).adjugate.trace := by
    rw [one_smul, fderiv_det_apply_adjugate, Matrix.mul_one]
  exact h.congr_deriv hfd

private lemma eval_derivative_charpoly_eq_trace_adjugate (M : Matrix ι ι ℝ) (t : ℝ) :
    M.charpoly.derivative.eval t = (t • (1 : Matrix ι ι ℝ) - M).adjugate.trace := by
  have heval_eq : (fun s : ℝ ↦ M.charpoly.eval s) =
      fun s : ℝ ↦ (s • (1 : Matrix ι ι ℝ) - M).det := by
    ext s; rw [eval_charpoly, scalar_eq_smul_one]
  exact (heval_eq ▸ M.charpoly.hasDerivAt t).unique (hasDerivAt_det_smul_one_sub M t)

end JacobiIdentity

section AdjugateAndStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adjugate column certificate for regular Pareto production: if `μ` has root multiplicity `1` in
`(A_J).charpoly` for nonempty `J`, and some `σ`-scaled column `k` of `adjugate (μ • 1 - A_J)` is
strictly positive on `J` with strictly positive outside slack on `Jᶜ`, then `J` regularly produces
`μ` for `A`. -/
theorem regularlyProducesPareto_of_adjugate {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ}
    (hJ : J.Nonempty)
    (hmult : Polynomial.rootMultiplicity μ
      (A.submatrix (Subtype.val : J → ι) Subtype.val).charpoly = 1)
    (k : J) (σ : ℝ)
    (hv : ∀ i : J, 0 < σ * (((μ • (1 : Matrix J J ℝ) -
      A.submatrix (Subtype.val : J → ι) Subtype.val).adjugate) *ᵥ Pi.single k 1) i)
    (hslack : ∀ i : (Jᶜ : Finset ι), 0 < σ *
      ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ
        (((μ • (1 : Matrix J J ℝ) -
          A.submatrix (Subtype.val : J → ι) Subtype.val).adjugate) *ᵥ Pi.single k 1)) i) :
    A.RegularlyProducesPareto J μ := by
  set A_J : Matrix J J ℝ := A.submatrix (Subtype.val : J → ι) Subtype.val
  let M : Matrix J J ℝ := μ • 1 - A_J
  let w : J → ℝ := M.adjugate *ᵥ Pi.single k 1
  have hroot : A_J.charpoly.IsRoot μ :=
    (Polynomial.rootMultiplicity_pos (charpoly_monic _).ne_zero).mp (hmult ▸ Nat.one_pos)
  have hdet : M.det = 0 := by
    have hev := eval_charpoly A_J μ
    rwa [scalar_eq_smul_one, hroot.eq_zero, eq_comm] at hev
  have hMw : M *ᵥ w = 0 := by
    dsimp only [w]; rw [mulVec_mulVec, mul_adjugate, hdet, zero_smul, zero_mulVec]
  have heig_w : A_J *ᵥ w = μ • w :=
    (sub_eq_zero.mp (by simpa [M, sub_mulVec, smul_mulVec, one_mulVec] using hMw)).symm
  refine regularlyProducesPareto_iff.mpr ⟨hJ, hmult, σ • w, fun i ↦ hv i, ?_, fun i ↦ ?_⟩
  · rw [mulVec_smul, heig_w, smul_comm]
  · rw [mulVec_smul]; exact hslack i

private lemma exists_adjugate_col_sign_of_regular {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ}
    (hreg : A.RegularlyProducesPareto J μ) :
    ∃ (k : J) (σ : ℝ),
      (∀ i : J, 0 < σ * (((μ • (1 : Matrix J J ℝ) -
        A.submatrix (Subtype.val : J → ι) Subtype.val).adjugate) *ᵥ Pi.single k 1) i) ∧
      ∀ i : (Jᶜ : Finset ι), 0 < σ *
        ((A.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ
          (((μ • (1 : Matrix J J ℝ) -
            A.submatrix (Subtype.val : J → ι) Subtype.val).adjugate) *ᵥ Pi.single k 1)) i := by
  obtain ⟨⟨j₀, hj₀⟩, hmult, u, hu_pos, hu_eig, hu_slack⟩ := regularlyProducesPareto_iff.mp hreg
  set A_J : Matrix J J ℝ := A.submatrix (Subtype.val : J → ι) Subtype.val
  have hA_ed := (rootMultiplicity_eq_one_iff_eval (charpoly_monic A_J).ne_zero).mp hmult
  have hc₀ : (μ • (1 : Matrix J J ℝ) - A_J).adjugate.trace ≠ 0 :=
    eval_derivative_charpoly_eq_trace_adjugate A_J μ ▸ hA_ed.2
  have hex_k : ∃ k : J, (μ • (1 : Matrix J J ℝ) - A_J).adjugate k k ≠ 0 := by
    by_contra! hall; exact hc₀ (Finset.sum_eq_zero fun k _ ↦ hall k)
  obtain ⟨k, hk⟩ := hex_k
  let w₀ : J → ℝ := (μ • (1 : Matrix J J ℝ) - A_J).adjugate *ᵥ Pi.single k 1
  have hw₀_k : w₀ k ≠ 0 := by simpa [w₀, mulVec_single, MulOpposite.op_one, one_smul] using hk
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀_k (congrFun h0 k)
  have hdetA : (μ • (1 : Matrix J J ℝ) - A_J).det = 0 := by
    rw [← scalar_eq_smul_one, ← eval_charpoly]; exact hA_ed.1
  have hw₀_eig : A_J *ᵥ w₀ = μ • w₀ := by
    have hmul0 : (μ • (1 : Matrix J J ℝ) - A_J) *ᵥ w₀ = 0 := by
      dsimp only [w₀]; rw [mulVec_mulVec, mul_adjugate, hdetA, zero_smul, zero_mulVec]
    exact (sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hmul0)).symm
  have hu_ne : u ≠ 0 := fun h0 ↦ (hu_pos ⟨j₀, hj₀⟩).ne' (congrFun h0 ⟨j₀, hj₀⟩)
  obtain ⟨c, hc_eq⟩ := exists_smul_of_rootMultiplicity_eq_one hmult hu_ne hu_eig hw₀_eig
  have hc_ne : c ≠ 0 := fun hc0 ↦ hw₀_ne (by simp [hc_eq, hc0])
  let σ : ℝ := if 0 < c then 1 else -1
  have hσc : 0 < σ * c := by
    dsimp only [σ]; split_ifs with hcp
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hcp) hc_ne]
  refine ⟨k, σ, fun i ↦ ?_, fun i ↦ ?_⟩
  · change 0 < σ * w₀ i
    rw [hc_eq, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_pos hσc (hu_pos i)
  · change 0 < σ * (_ *ᵥ w₀) i
    rw [hc_eq, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_pos hσc (hu_slack i)

private lemma exists_open_nhds_simple_root {X : Type*} [TopologicalSpace X]
    {P : X → ℝ[X]} {x₀ : X} {μ : ℝ}
    (heval_cont : Continuous fun p : X × ℝ ↦ (P p.1).eval p.2)
    (hderiv_cont : Continuous fun p : X × ℝ ↦ (P p.1).derivative.eval p.2)
    (hroot : (P x₀).eval μ = 0) (hd_ne : (P x₀).derivative.eval μ ≠ 0) :
    ∃ (N : Set X) (ψ : X → ℝ),
      IsOpen N ∧ x₀ ∈ N ∧ ψ x₀ = μ ∧ ContinuousOn ψ N ∧
      ∀ x ∈ N, (P x).eval (ψ x) = 0 ∧ (P x).derivative.eval (ψ x) ≠ 0 := by
  let c₀ : ℝ := (P x₀).derivative.eval μ
  let F : X × ℝ → ℝ := fun p ↦ c₀⁻¹ * (P p.1).eval p.2
  let D₂F : X × ℝ → (ℝ →L[ℝ] ℝ) :=
    fun p ↦ (c₀⁻¹ * (P p.1).derivative.eval p.2) • ContinuousLinearMap.id ℝ ℝ
  have hF_cont : Continuous F := continuous_const.mul heval_cont
  have hD₂F_cont : Continuous D₂F := (continuous_const.mul hderiv_cont).smul continuous_const
  have hderiv : ∀ p ∈ (Set.univ : Set X) ×ˢ (Set.univ : Set ℝ),
      HasFDerivAt (fun t ↦ F (p.1, t)) (D₂F p) p.2 := fun ⟨x, t⟩ _ ↦
    (((P x).hasDerivAt t).const_mul c₀⁻¹).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun y ↦ by simp [D₂F, mul_comm])
  have hF0 : F (x₀, μ) = 0 := by simp [F, hroot]
  have hL : (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) = D₂F (x₀, μ) := by
    dsimp only [D₂F]; rw [inv_mul_cancel₀ hd_ne, one_smul]; rfl
  obtain ⟨N₁, _, ψ, hN₁_open, hx₀N₁, -, -, -, -, hψx₀, hψ_cont, hψ_sol, -⟩ :=
    exists_implicit_function_continuousOn isOpen_univ isOpen_univ (Set.mem_univ x₀)
      (Set.mem_univ μ) hF_cont.continuousOn hD₂F_cont.continuousOn hderiv hF0
      (ContinuousLinearEquiv.refl ℝ ℝ) hL
  let N : Set X := N₁ ∩ (fun x ↦ (P x).derivative.eval (ψ x)) ⁻¹' ({0}ᶜ : Set ℝ)
  have hdf_on : ContinuousOn (fun x ↦ (P x).derivative.eval (ψ x)) N₁ :=
    hderiv_cont.comp_continuousOn (continuousOn_id.prodMk hψ_cont)
  refine ⟨N, ψ, hdf_on.isOpen_inter_preimage hN₁_open isOpen_compl_singleton,
    ⟨hx₀N₁, by simpa [hψx₀] using hd_ne⟩, hψx₀, hψ_cont.mono Set.inter_subset_left,
    fun x hx ↦ ⟨(mul_eq_zero.mp (hψ_sol x hx.1).2).resolve_left (inv_ne_zero hd_ne), hx.2⟩⟩

/-- **Baillon–Seeger supportwise lower stability**: if `J` regularly produces `μ` for `A`, then
there exist an open neighborhood `V` of `A` in `Matrix ι ι ℝ` and a map `ψ : Matrix ι ι ℝ → ℝ`
continuous on `V` with `ψ A = μ` such that `J` regularly produces `ψ B` for every `B ∈ V`. -/
theorem exists_open_nhds_regularlyProducesPareto {A : Matrix ι ι ℝ} {J : Finset ι} {μ : ℝ}
    (hreg : A.RegularlyProducesPareto J μ) :
    ∃ (V : Set (Matrix ι ι ℝ)) (ψ : Matrix ι ι ℝ → ℝ),
      IsOpen V ∧ A ∈ V ∧ ψ A = μ ∧ ContinuousOn ψ V ∧
      ∀ B ∈ V, B.RegularlyProducesPareto J (ψ B) := by
  obtain ⟨k, σ, hvA, hslackA⟩ := exists_adjugate_col_sign_of_regular hreg
  have hpencil_cont : Continuous (fun p : Matrix ι ι ℝ × ℝ ↦
      p.2 • (1 : Matrix J J ℝ) - p.1.submatrix (Subtype.val : J → ι) Subtype.val) :=
    (continuous_snd.smul continuous_const).sub (continuous_fst.matrix_submatrix _ _)
  have hA_ed := (rootMultiplicity_eq_one_iff_eval
    (charpoly_monic (A.submatrix (Subtype.val : J → ι) Subtype.val)).ne_zero).mp
    hreg.rootMultiplicity_eq_one
  have heval_cont : Continuous (fun p : Matrix ι ι ℝ × ℝ ↦
      ((p.1.submatrix (Subtype.val : J → ι) Subtype.val).charpoly).eval p.2) := by
    have heq : (fun p : Matrix ι ι ℝ × ℝ ↦
        ((p.1.submatrix (Subtype.val : J → ι) Subtype.val).charpoly).eval p.2) =
        fun p ↦ (p.2 • (1 : Matrix J J ℝ) - p.1.submatrix (Subtype.val : J → ι) Subtype.val).det :=
      funext fun ⟨B, t⟩ ↦ by rw [eval_charpoly, scalar_eq_smul_one]
    rw [heq]; exact hpencil_cont.matrix_det
  have hderiv_cont : Continuous (fun p : Matrix ι ι ℝ × ℝ ↦
      ((p.1.submatrix (Subtype.val : J → ι) Subtype.val).charpoly).derivative.eval p.2) := by
    have heq : (fun p : Matrix ι ι ℝ × ℝ ↦
        ((p.1.submatrix (Subtype.val : J → ι) Subtype.val).charpoly).derivative.eval p.2) =
        fun p ↦ (p.2 • (1 : Matrix J J ℝ) -
          p.1.submatrix (Subtype.val : J → ι) Subtype.val).adjugate.trace :=
      funext fun ⟨B, t⟩ ↦ eval_derivative_charpoly_eq_trace_adjugate _ t
    rw [heq]; exact hpencil_cont.matrix_adjugate.matrix_trace
  obtain ⟨N, ψ, hN_open, hAN, hψA, hψ_cont, hψ_ed⟩ := exists_open_nhds_simple_root
    (P := fun B : Matrix ι ι ℝ ↦ (B.submatrix (Subtype.val : J → ι) Subtype.val).charpoly)
    heval_cont hderiv_cont hA_ed.1 hA_ed.2
  let wFn : Matrix ι ι ℝ → (J → ℝ) := fun B ↦
    ((ψ B • (1 : Matrix J J ℝ) - B.submatrix (Subtype.val : J → ι) Subtype.val).adjugate) *ᵥ
      Pi.single k 1
  have hpencil_on : ContinuousOn (fun B : Matrix ι ι ℝ ↦
      ψ B • (1 : Matrix J J ℝ) - B.submatrix (Subtype.val : J → ι) Subtype.val) N :=
    (hψ_cont.smul continuousOn_const).sub (continuous_id.matrix_submatrix _ _).continuousOn
  have hadj_vec_cont : Continuous (fun M : Matrix J J ℝ ↦ M.adjugate *ᵥ Pi.single k (1 : ℝ)) :=
    continuous_id.matrix_adjugate.matrix_mulVec (continuous_const (y := (Pi.single k 1 : J → ℝ)))
  have hw_cont : ContinuousOn wFn N := hadj_vec_cont.comp_continuousOn hpencil_on
  have hf_pos_cont : ∀ i : J, ContinuousOn (fun B ↦ σ * wFn B i) N := fun i ↦
    continuousOn_const.mul ((continuous_apply i).comp_continuousOn hw_cont)
  have hf_slack_cont : ∀ i : (Jᶜ : Finset ι), ContinuousOn (fun B : Matrix ι ι ℝ ↦ σ *
      ((B.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ wFn B) i) N := by
    intro i
    have hbilin : Continuous (fun q : Matrix ↥(Jᶜ : Finset ι) J ℝ × (J → ℝ) ↦ q.1 *ᵥ q.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact continuousOn_const.mul ((continuous_apply i).comp_continuousOn
      (hbilin.comp_continuousOn ((continuous_id.matrix_submatrix _ _).continuousOn.prodMk hw_cont)))
  let V : Set (Matrix ι ι ℝ) := N ∩ (⋂ i : J, N ∩ (fun B ↦ σ * wFn B i) ⁻¹' Set.Ioi 0) ∩
    (⋂ i : (Jᶜ : Finset ι), N ∩ (fun B : Matrix ι ι ℝ ↦ σ *
      ((B.submatrix (Subtype.val : ↥(Jᶜ : Finset ι) → ι) Subtype.val) *ᵥ wFn B) i) ⁻¹' Set.Ioi 0)
  have hV_open : IsOpen V :=
    (hN_open.inter (isOpen_iInter_of_finite fun i ↦
      (hf_pos_cont i).isOpen_inter_preimage hN_open isOpen_Ioi)).inter
      (isOpen_iInter_of_finite fun i ↦ (hf_slack_cont i).isOpen_inter_preimage hN_open isOpen_Ioi)
  have hAV : A ∈ V := by
    refine ⟨⟨hAN, Set.mem_iInter.mpr fun i ↦ ⟨hAN, ?_⟩⟩, Set.mem_iInter.mpr fun i ↦ ⟨hAN, ?_⟩⟩
    · simpa only [Set.mem_preimage, Set.mem_Ioi, wFn, hψA] using hvA i
    · simpa only [Set.mem_preimage, Set.mem_Ioi, wFn, hψA] using hslackA i
  have hVN : V ⊆ N := fun _ hB ↦ hB.1.1
  refine ⟨V, ψ, hV_open, hAV, hψA, hψ_cont.mono hVN, fun B hB ↦ ?_⟩
  have hmultB : Polynomial.rootMultiplicity (ψ B)
      (B.submatrix (Subtype.val : J → ι) Subtype.val).charpoly = 1 :=
    (rootMultiplicity_eq_one_iff_eval (charpoly_monic _).ne_zero).mpr (hψ_ed B (hVN hB))
  exact regularlyProducesPareto_of_adjugate hreg.nonempty hmultB k σ
    (fun i ↦ (Set.mem_iInter.mp hB.1.2 i).2) (fun i ↦ (Set.mem_iInter.mp hB.2 i).2)

end AdjugateAndStability

/-! ### 3. Two-dimensional non-degenerate regular Pareto benchmark -/

section FinTwoBenchmark

private def twoDimBenchmark : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 2]]

private lemma finset_fin_two_cases (J : Finset (Fin 2)) :
    J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
  · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])

private lemma regularlyProducesPareto_zero_twoDimBenchmark :
    twoDimBenchmark.RegularlyProducesPareto {0} 0 := by
  rw [regularlyProducesPareto_singleton_iff]
  refine ⟨by simp [twoDimBenchmark], fun j hj ↦ ?_⟩
  fin_cases j
  · exact (hj rfl).elim
  · simp [twoDimBenchmark]

private lemma regularlyProducesPareto_one_twoDimBenchmark :
    twoDimBenchmark.RegularlyProducesPareto {1} 2 := by
  rw [regularlyProducesPareto_singleton_iff]
  refine ⟨by simp [twoDimBenchmark], fun j hj ↦ ?_⟩
  fin_cases j
  · simp [twoDimBenchmark]
  · exact (hj rfl).elim

private lemma regularlyProducesPareto_univ_twoDimBenchmark :
    twoDimBenchmark.RegularlyProducesPareto Finset.univ (1 + √2) := by
  rw [regularlyProducesPareto_univ_iff]
  have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hM : (1 + √2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - twoDimBenchmark =
      Matrix.of ![![1 + √2, -1], ![-1, √2 - 1]] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp [twoDimBenchmark]
    · simp [twoDimBenchmark]
    · simp [twoDimBenchmark]
    · simp [twoDimBenchmark]; ring
  refine ⟨?_, ![1, 1 + √2], ?_, ?_⟩
  · refine (rootMultiplicity_eq_one_iff_eval (charpoly_monic _).ne_zero).mpr ⟨?_, ?_⟩
    · rw [eval_charpoly, scalar_eq_smul_one, hM, det_fin_two_of]; nlinarith [hsq]
    · rw [eval_derivative_charpoly_eq_trace_adjugate, hM, adjugate_fin_two, trace_fin_two]
      simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  · intro i; fin_cases i
    · simp
    · simp; linarith
  · ext i; fin_cases i
    · simp [twoDimBenchmark, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [twoDimBenchmark, mulVec, dotProduct, Fin.sum_univ_two]; nlinarith [hsq]

private lemma paretoSupportSpectrum_univ_twoDimBenchmark :
    twoDimBenchmark.paretoSupportSpectrum Finset.univ = {1 + √2} := by
  have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt_gt_one : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  ext μ; simp only [mem_paretoSupportSpectrum_iff, Set.mem_singleton_iff]
  constructor
  · intro hμ
    obtain ⟨x, hx_pos, heig⟩ := (producesPareto_univ_iff twoDimBenchmark μ).mp hμ
    have he0 := congrFun heig 0; have he1 := congrFun heig 1
    simp only [twoDimBenchmark, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, Pi.smul_apply,
      smul_eq_mul] at he0 he1
    have hμ_pos : 0 < μ := pos_of_mul_pos_left (he0 ▸ hx_pos 1) (hx_pos 0).le
    have hquad : (μ ^ 2 - 2 * μ - 1) * x 0 = 0 := by nlinarith [he0, he1]
    have hpoly : μ ^ 2 - 2 * μ - 1 = 0 := (mul_eq_zero.mp hquad).resolve_right (hx_pos 0).ne'
    have hfac : (μ - (1 + √2)) * (μ - (1 - √2)) = 0 := by nlinarith [hpoly, hsq]
    rcases mul_eq_zero.mp hfac with hplus | hminus <;> linarith
  · rintro rfl; exact regularlyProducesPareto_univ_twoDimBenchmark.producesPareto

private lemma subset_regularParetoSpectrum_twoDimBenchmark :
    ({0, 2, 1 + √2} : Set ℝ) ⊆ twoDimBenchmark.regularParetoSpectrum := by
  rintro μ (rfl | rfl | rfl)
  · exact mem_regularParetoSpectrum_iff.mpr
      (isRegularParetoEigenvalue_iff.mpr ⟨{0}, regularlyProducesPareto_zero_twoDimBenchmark⟩)
  · exact mem_regularParetoSpectrum_iff.mpr
      (isRegularParetoEigenvalue_iff.mpr ⟨{1}, regularlyProducesPareto_one_twoDimBenchmark⟩)
  · exact mem_regularParetoSpectrum_iff.mpr
      (isRegularParetoEigenvalue_iff.mpr
        ⟨Finset.univ, regularlyProducesPareto_univ_twoDimBenchmark⟩)

private lemma paretoSpectrum_twoDimBenchmark_subset :
    twoDimBenchmark.paretoSpectrum ⊆ {0, 2, 1 + √2} := by
  intro μ hμ
  obtain ⟨J, hJ⟩ := isParetoEigenvalue_iff_exists_producesPareto.mp
    (mem_paretoSpectrum_iff.mp hμ)
  rcases finset_fin_two_cases J with rfl | rfl | rfl | rfl
  · exact (not_producesPareto_empty _ _ hJ).elim
  · rw [producesPareto_singleton_iff] at hJ
    exact Or.inl (by simpa [twoDimBenchmark] using hJ.1)
  · rw [producesPareto_singleton_iff] at hJ
    exact Or.inr (Or.inl (by simpa [twoDimBenchmark] using hJ.1))
  · have hmem : μ ∈ twoDimBenchmark.paretoSupportSpectrum Finset.univ :=
      mem_paretoSupportSpectrum_iff.mpr hJ
    rw [paretoSupportSpectrum_univ_twoDimBenchmark, Set.mem_singleton_iff] at hmem
    exact Or.inr (Or.inr hmem)

/-- Exact Pareto spectrum `{0, 2, 1 + √2}` of `Matrix.of ![![0, 1], ![1, 2]]`. -/
theorem paretoSpectrum_of_zero_one_one_two :
    (Matrix.of ![![(0 : ℝ), 1], ![1, 2]]).paretoSpectrum = {0, 2, 1 + √2} :=
  Set.Subset.antisymm paretoSpectrum_twoDimBenchmark_subset
    (subset_regularParetoSpectrum_twoDimBenchmark.trans
      (regularParetoSpectrum_subset_paretoSpectrum _))

/-- Exact regular Pareto spectrum `{0, 2, 1 + √2}` of `Matrix.of ![![0, 1], ![1, 2]]`. -/
theorem regularParetoSpectrum_of_zero_one_one_two :
    (Matrix.of ![![(0 : ℝ), 1], ![1, 2]]).regularParetoSpectrum = {0, 2, 1 + √2} :=
  Set.Subset.antisymm ((regularParetoSpectrum_subset_paretoSpectrum _).trans
    paretoSpectrum_twoDimBenchmark_subset) subset_regularParetoSpectrum_twoDimBenchmark

/-- The regular Pareto spectrum of `Matrix.of ![![0, 1], ![1, 2]]` has cardinality `3`. -/
theorem ncard_regularParetoSpectrum_of_zero_one_one_two :
    (Matrix.of ![![(0 : ℝ), 1], ![1, 2]]).regularParetoSpectrum.ncard = 3 := by
  have hsqrt_gt_one : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [regularParetoSpectrum_of_zero_one_one_two, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_singleton]
  · simp only [Set.mem_singleton_iff]; linarith
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; push Not
    exact ⟨by norm_num, by linarith⟩

/-- The Pareto spectrum of `Matrix.of ![![0, 1], ![1, 2]]` has cardinality `3`. -/
theorem ncard_paretoSpectrum_of_zero_one_one_two :
    (Matrix.of ![![(0 : ℝ), 1], ![1, 2]]).paretoSpectrum.ncard = 3 := by
  rw [paretoSpectrum_of_zero_one_one_two, ← regularParetoSpectrum_of_zero_one_one_two,
    ncard_regularParetoSpectrum_of_zero_one_one_two]

end FinTwoBenchmark

end Matrix
