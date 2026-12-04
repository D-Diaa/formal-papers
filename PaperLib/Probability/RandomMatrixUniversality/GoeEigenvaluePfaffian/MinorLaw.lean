/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEigenvaluePfaffian.TridiagonalLaw
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Principal Minor Laws, Block Conjugation, and Fubini Orthogonal Invariance for GOE

Develops the joint principal-minor theory for the unscaled real symmetric Gaussian Orthogonal
Ensemble (`ProbabilityTheory.unscaledGoeMatrixReal n` under
`ProbabilityTheory.gaussianMatrixMeasure n`):

1. **Principal minors and block permutation conjugation**: `ProbabilityTheory.unscaledGoeMinor`
   and `ProbabilityTheory.unscaledGoeOffDiag` extract principal submatrices and rectangular
   off-diagonal blocks along `Finset.orderIsoOfFin`, with an explicit orthogonal block permutation
   conjugation `ProbabilityTheory.orthogonal_conj_unscaledGoeMinor_eq_fromBlocks` decomposing
   `unscaledGoeMinor α g` into `(unscaledGoeMinor (α \ γ) g, unscaledGoeOffDiag (α \ γ) γ g,
   unscaledGoeMinor γ g)`.
2. **Minor pushforward laws, mutual independence, and Fubini orthogonal invariance**:
   `ProbabilityTheory.map_unscaledGoeMinor_eq`, `ProbabilityTheory.map_unscaledGoeOffDiag_eq`,
   `ProbabilityTheory.indepFun_unscaledGoeMinor`,
   `ProbabilityTheory.indepFun_unscaledGoeMinor_pair_offDiag`,
   `ProbabilityTheory.iIndepFun_unscaledGoeMinor_family`,
   `ProbabilityTheory.iIndepFun_unscaledGoeMinor`,
   `ProbabilityTheory.map_unscaledGoeMinor_triple_eq`,
   `ProbabilityTheory.map_unscaledGoeMinor_conj_orthogonal`,
   `ProbabilityTheory.map_unscaledGoeOffDiag_left_mul_right_mul`,
   `ProbabilityTheory.map_unscaledGoeMinor_pair_fiber_mul_offDiag`, and
   `ProbabilityTheory.indepFun_unscaledGoeMinor_pair_fiber_mul_offDiag`.

## Main declarations

* `ProbabilityTheory.unscaledGoeMinor`, `ProbabilityTheory.unscaledGoeOffDiag`,
  `ProbabilityTheory.minorBlockEquiv`, `ProbabilityTheory.minorSumFinEquiv`,
  `ProbabilityTheory.minorBlockPerm`, `ProbabilityTheory.minorBlockPermOrthogonal`,
  `ProbabilityTheory.unscaledGoeMinor_submatrix_blockEquiv`,
  `ProbabilityTheory.orthogonal_conj_unscaledGoeMinor_eq_fromBlocks`,
  `ProbabilityTheory.isHermitian_fromBlocks_symm`.
* `ProbabilityTheory.map_unscaledGoeMinor_eq`, `ProbabilityTheory.map_unscaledGoeOffDiag_eq`,
  `ProbabilityTheory.indepFun_unscaledGoeMinor`,
  `ProbabilityTheory.indepFun_unscaledGoeMinor_pair_offDiag`,
  `ProbabilityTheory.iIndepFun_unscaledGoeMinor_family`,
  `ProbabilityTheory.iIndepFun_unscaledGoeMinor`,
  `ProbabilityTheory.map_unscaledGoeMinor_triple_eq`,
  `ProbabilityTheory.map_unscaledGoeMinor_conj_orthogonal`,
  `ProbabilityTheory.map_unscaledGoeOffDiag_left_mul_right_mul`,
  `ProbabilityTheory.indepFun_unscaledGoeMinor_pair_mul_offDiag`,
  `ProbabilityTheory.map_unscaledGoeMinor_triple_left_mul_right_mul`,
  `ProbabilityTheory.map_unscaledGoeMinor_pair_fiber_mul_offDiag`,
  `ProbabilityTheory.indepFun_unscaledGoeMinor_pair_fiber_mul_offDiag`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Section 1: Principal Minors, Off-Diagonal Blocks, and Block Conjugation -/

/-- Principal submatrix of `unscaledGoeMatrixReal n g` indexed in ascending order by a finite
subset `α : Finset (Fin n)`. -/
def unscaledGoeMinor {n : ℕ} (α : Finset (Fin n)) (g : Fin n × Fin n → ℝ) :
    Matrix (Fin α.card) (Fin α.card) ℝ :=
  Matrix.of fun i j ↦
    unscaledGoeMatrixReal n g (α.orderIsoOfFin rfl i).1 (α.orderIsoOfFin rfl j).1

/-- Definitional expansion of `ProbabilityTheory.unscaledGoeMinor`. -/
theorem unscaledGoeMinor_def {n : ℕ} (α : Finset (Fin n)) (g : Fin n × Fin n → ℝ) :
    unscaledGoeMinor α g =
      Matrix.of fun i j ↦
        unscaledGoeMatrixReal n g (α.orderIsoOfFin rfl i).1 (α.orderIsoOfFin rfl j).1 := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.unscaledGoeMinor`. -/
@[simp, grind =]
theorem unscaledGoeMinor_apply {n : ℕ} (α : Finset (Fin n)) (g : Fin n × Fin n → ℝ)
    (i j : Fin α.card) :
    unscaledGoeMinor α g i j =
      unscaledGoeMatrixReal n g (α.orderIsoOfFin rfl i).1 (α.orderIsoOfFin rfl j).1 := by
  rfl

/-- `unscaledGoeMinor α g` as a `Matrix.submatrix` of `unscaledGoeMatrixReal n g`. -/
theorem unscaledGoeMinor_eq_submatrix {n : ℕ} (α : Finset (Fin n)) (g : Fin n × Fin n → ℝ) :
    unscaledGoeMinor α g =
      (unscaledGoeMatrixReal n g).submatrix
        (fun i ↦ (α.orderIsoOfFin rfl i).1) (fun j ↦ (α.orderIsoOfFin rfl j).1) := by
  rfl

/-- Every principal minor `unscaledGoeMinor α g` is real symmetric (`IsHermitian`). -/
theorem isHermitian_unscaledGoeMinor {n : ℕ} (α : Finset (Fin n)) (g : Fin n × Fin n → ℝ) :
    (unscaledGoeMinor α g).IsHermitian :=
  (isHermitian_unscaledGoeMatrixReal n g).submatrix _

/-- `unscaledGoeMinor α` depends continuously on the Gaussian coordinate array `g`. -/
theorem continuous_unscaledGoeMinor {n : ℕ} (α : Finset (Fin n)) :
    Continuous (unscaledGoeMinor α) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [unscaledGoeMinor_apply]
  exact (continuous_apply _).comp ((continuous_apply _).comp
    (continuous_unscaledGoeMatrixReal n))

/-- `unscaledGoeMinor α` is Borel measurable on `Fin n × Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_unscaledGoeMinor {n : ℕ} (α : Finset (Fin n)) :
    Measurable (unscaledGoeMinor α) :=
  (continuous_unscaledGoeMinor α).measurable

/-- Every principal minor `unscaledGoeMinor α g` coincides with `unscaledGoeMatrixReal α.card`
evaluated on the pulled-back Gaussian array along `α.orderIsoOfFin rfl`. -/
theorem unscaledGoeMinor_eq_unscaledGoeMatrixReal {n : ℕ} (α : Finset (Fin n))
    (g : Fin n × Fin n → ℝ) :
    unscaledGoeMinor α g =
      unscaledGoeMatrixReal α.card
        (fun p ↦ g ((α.orderIsoOfFin rfl p.1).1, (α.orderIsoOfFin rfl p.2).1)) := by
  ext i j
  simp only [unscaledGoeMinor_apply, unscaledGoeMatrixReal_apply]
  have hinj : Function.Injective (fun k : Fin α.card ↦ (α.orderIsoOfFin rfl k).1) :=
    Subtype.val_injective.comp (α.orderIsoOfFin rfl).injective
  have hmono : StrictMono (fun k : Fin α.card ↦ (α.orderIsoOfFin rfl k).1) :=
    fun _ _ hab ↦ (α.orderIsoOfFin rfl).strictMono hab
  simp_rw [hinj.eq_iff, hmono.lt_iff_lt]

/-- On `Finset.univ : Finset (Fin n)`, `unscaledGoeMinor Finset.univ g` recovers
`unscaledGoeMatrixReal n g` up to the canonical `finCongr` size cast. -/
theorem unscaledGoeMinor_univ {n : ℕ} (g : Fin n × Fin n → ℝ) :
    (unscaledGoeMinor (Finset.univ : Finset (Fin n)) g).submatrix
        (finCongr (Finset.card_fin n).symm) (finCongr (Finset.card_fin n).symm) =
      unscaledGoeMatrixReal n g := by
  ext i j
  have hord : ∀ k : Fin n,
      ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl
        (finCongr (Finset.card_fin n).symm k)).1 = k := fun k ↦ by
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    simp_rw [Fin.sort_univ]
    ext
    simp
    rfl
  rw [Matrix.submatrix_apply, unscaledGoeMinor_apply, hord i, hord j]

/-- Rectangular off-diagonal block `(unscaledGoeMatrixReal n g)_{i ∈ β, j ∈ γ}` indexed in
ascending order by `β, γ : Finset (Fin n)`. -/
def unscaledGoeOffDiag {n : ℕ} (β γ : Finset (Fin n)) (g : Fin n × Fin n → ℝ) :
    Matrix (Fin β.card) (Fin γ.card) ℝ :=
  Matrix.of fun i j ↦
    unscaledGoeMatrixReal n g (β.orderIsoOfFin rfl i).1 (γ.orderIsoOfFin rfl j).1

/-- Definitional expansion of `ProbabilityTheory.unscaledGoeOffDiag`. -/
theorem unscaledGoeOffDiag_def {n : ℕ} (β γ : Finset (Fin n)) (g : Fin n × Fin n → ℝ) :
    unscaledGoeOffDiag β γ g =
      Matrix.of fun i j ↦
        unscaledGoeMatrixReal n g (β.orderIsoOfFin rfl i).1 (γ.orderIsoOfFin rfl j).1 := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.unscaledGoeOffDiag`. -/
@[simp, grind =]
theorem unscaledGoeOffDiag_apply {n : ℕ} (β γ : Finset (Fin n)) (g : Fin n × Fin n → ℝ)
    (i : Fin β.card) (j : Fin γ.card) :
    unscaledGoeOffDiag β γ g i j =
      unscaledGoeMatrixReal n g (β.orderIsoOfFin rfl i).1 (γ.orderIsoOfFin rfl j).1 := by
  rfl

/-- Transposing `unscaledGoeOffDiag β γ g` swaps the row and column subsets. -/
@[simp]
theorem unscaledGoeOffDiag_transpose {n : ℕ} (β γ : Finset (Fin n)) (g : Fin n × Fin n → ℝ) :
    (unscaledGoeOffDiag β γ g)ᵀ = unscaledGoeOffDiag γ β g := by
  ext i j
  have hsym := congr_fun (congr_fun (isHermitian_unscaledGoeMatrixReal n g)
    (γ.orderIsoOfFin rfl i).1) (β.orderIsoOfFin rfl j).1
  simpa [Matrix.transpose_apply, unscaledGoeOffDiag_apply, Matrix.conjTranspose_apply] using hsym

/-- `unscaledGoeOffDiag β γ` depends continuously on the Gaussian coordinate array `g`. -/
theorem continuous_unscaledGoeOffDiag {n : ℕ} (β γ : Finset (Fin n)) :
    Continuous (unscaledGoeOffDiag β γ) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [unscaledGoeOffDiag_apply]
  exact (continuous_apply _).comp ((continuous_apply _).comp
    (continuous_unscaledGoeMatrixReal n))

/-- `unscaledGoeOffDiag β γ` is Borel measurable on `Fin n × Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_unscaledGoeOffDiag {n : ℕ} (β γ : Finset (Fin n)) :
    Measurable (unscaledGoeOffDiag β γ) :=
  (continuous_unscaledGoeOffDiag β γ).measurable

/-- Equivalence decomposing the ordered minor index set `Fin α.card` into the complement block
`Fin (α \ γ).card` and the sub-minor block `Fin γ.card` for `γ ⊆ α`. -/
def minorBlockEquiv {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α) :
    Fin (α \ γ).card ⊕ Fin γ.card ≃ Fin α.card :=
  (((α \ γ).orderIsoOfFin rfl).toEquiv.sumCongr (γ.orderIsoOfFin rfl).toEquiv).trans
    ((Equiv.Finset.disjUnionEquiv (α \ γ) γ _root_.disjoint_sdiff_self_left).trans
      ((Equiv.subtypeEquivRight fun x ↦ by
          rw [Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hγ]).trans
        (α.orderIsoOfFin rfl).symm.toEquiv))

/-- Definitional expansion of `ProbabilityTheory.minorBlockEquiv`. -/
theorem minorBlockEquiv_def {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α) :
    minorBlockEquiv hγ =
      (((α \ γ).orderIsoOfFin rfl).toEquiv.sumCongr (γ.orderIsoOfFin rfl).toEquiv).trans
        ((Equiv.Finset.disjUnionEquiv (α \ γ) γ _root_.disjoint_sdiff_self_left).trans
          ((Equiv.subtypeEquivRight fun x ↦ by
              rw [Finset.disjUnion_eq_union, Finset.sdiff_union_of_subset hγ]).trans
            (α.orderIsoOfFin rfl).symm.toEquiv)) := by
  rfl

/-- Left block action of `minorBlockEquiv` under `α.orderIsoOfFin rfl`. -/
@[grind =]
theorem minorBlockEquiv_inl {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α)
    (i : Fin (α \ γ).card) :
    (α.orderIsoOfFin rfl (minorBlockEquiv hγ (Sum.inl i))).1 =
      ((α \ γ).orderIsoOfFin rfl i).1 := by
  simp only [minorBlockEquiv_def, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    OrderIso.coe_toEquiv, Equiv.Finset.disjUnionEquiv_inl, Equiv.subtypeEquivRight_apply,
    OrderIso.apply_symm_apply]

/-- Right block action of `minorBlockEquiv` under `α.orderIsoOfFin rfl`. -/
@[grind =]
theorem minorBlockEquiv_inr {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α) (j : Fin γ.card) :
    (α.orderIsoOfFin rfl (minorBlockEquiv hγ (Sum.inr j))).1 = (γ.orderIsoOfFin rfl j).1 := by
  simp only [minorBlockEquiv_def, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    OrderIso.coe_toEquiv, Equiv.Finset.disjUnionEquiv_inr, Equiv.subtypeEquivRight_apply,
    OrderIso.apply_symm_apply]

/-- Canonical sum-to-linear equivalence `Fin (α \ γ).card ⊕ Fin γ.card ≃ Fin α.card`. -/
def minorSumFinEquiv {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α) :
    Fin (α \ γ).card ⊕ Fin γ.card ≃ Fin α.card :=
  finSumFinEquiv.trans (Fin.castOrderIso (Finset.card_sdiff_add_card_eq_card hγ)).toEquiv

/-- Definitional expansion of `ProbabilityTheory.minorSumFinEquiv`. -/
theorem minorSumFinEquiv_def {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α) :
    minorSumFinEquiv hγ =
      finSumFinEquiv.trans (Fin.castOrderIso (Finset.card_sdiff_add_card_eq_card hγ)).toEquiv := by
  rfl

/-- Permutation of `Fin α.card` aligning `minorSumFinEquiv hγ` with `minorBlockEquiv hγ`. -/
def minorBlockPerm {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α) : Equiv.Perm (Fin α.card) :=
  (minorSumFinEquiv hγ).symm.trans (minorBlockEquiv hγ)

/-- Definitional expansion of `ProbabilityTheory.minorBlockPerm`. -/
theorem minorBlockPerm_def {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α) :
    minorBlockPerm hγ = (minorSumFinEquiv hγ).symm.trans (minorBlockEquiv hγ) := by
  rfl

private lemma permMatrix_mem_orthogonalGroup {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm.permMatrix ℝ σ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

/-- Orthogonal permutation matrix `P ∈ O(|α|)` conjugating `unscaledGoeMinor α g` into
`(α \ γ, γ)` block order. -/
def minorBlockPermOrthogonal {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α) :
    Matrix.orthogonalGroup (Fin α.card) ℝ :=
  ⟨Equiv.Perm.permMatrix ℝ (minorBlockPerm hγ)⁻¹,
    permMatrix_mem_orthogonalGroup (minorBlockPerm hγ)⁻¹⟩

/-- Definitional expansion of `ProbabilityTheory.minorBlockPermOrthogonal`. -/
theorem minorBlockPermOrthogonal_def {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α) :
    (minorBlockPermOrthogonal hγ : Matrix (Fin α.card) (Fin α.card) ℝ) =
      Equiv.Perm.permMatrix ℝ (minorBlockPerm hγ)⁻¹ := by
  rfl

/-- Reindexing `unscaledGoeMinor α g` by `minorBlockEquiv hγ` yields the `2 × 2` block matrix
built from `unscaledGoeMinor (α \ γ) g`, `unscaledGoeOffDiag (α \ γ) γ g`, and
`unscaledGoeMinor γ g`. -/
theorem unscaledGoeMinor_submatrix_blockEquiv {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α)
    (g : Fin n × Fin n → ℝ) :
    (unscaledGoeMinor α g).submatrix (minorBlockEquiv hγ) (minorBlockEquiv hγ) =
      Matrix.fromBlocks (unscaledGoeMinor (α \ γ) g) (unscaledGoeOffDiag (α \ γ) γ g)
        (unscaledGoeOffDiag (α \ γ) γ g)ᵀ (unscaledGoeMinor γ g) := by
  ext (i | i) (j | j)
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, unscaledGoeMinor_apply,
      minorBlockEquiv_inl]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, unscaledGoeMinor_apply,
      unscaledGoeOffDiag_apply, minorBlockEquiv_inl, minorBlockEquiv_inr]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, unscaledGoeMinor_apply,
      unscaledGoeOffDiag_transpose, unscaledGoeOffDiag_apply, minorBlockEquiv_inr,
      minorBlockEquiv_inl]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, unscaledGoeMinor_apply,
      minorBlockEquiv_inr]

/-- Orthogonal conjugation by `P = minorBlockPermOrthogonal hγ` sends `unscaledGoeMinor α g` to
the block matrix `(G_{α \ γ}, V; Vᵀ, G_γ)` under the canonical sum equivalence
`minorSumFinEquiv hγ`. -/
theorem orthogonal_conj_unscaledGoeMinor_eq_fromBlocks {n : ℕ} {α γ : Finset (Fin n)} (hγ : γ ⊆ α)
    (g : Fin n × Fin n → ℝ) :
    let P := minorBlockPermOrthogonal hγ
    ((P : Matrix (Fin α.card) (Fin α.card) ℝ)ᵀ * unscaledGoeMinor α g *
        (P : Matrix (Fin α.card) (Fin α.card) ℝ)).submatrix
        (minorSumFinEquiv hγ) (minorSumFinEquiv hγ) =
      Matrix.fromBlocks (unscaledGoeMinor (α \ γ) g) (unscaledGoeOffDiag (α \ γ) γ g)
        (unscaledGoeOffDiag (α \ γ) γ g)ᵀ (unscaledGoeMinor γ g) := by
  intro P
  let σ : Equiv.Perm (Fin α.card) := minorBlockPerm hγ
  have hP : (P : Matrix (Fin α.card) (Fin α.card) ℝ) = Equiv.Perm.permMatrix ℝ σ⁻¹ := rfl
  have hPT : (P : Matrix (Fin α.card) (Fin α.card) ℝ)ᵀ = Equiv.Perm.permMatrix ℝ σ := by
    rw [hP, Matrix.transpose_permMatrix, inv_inv]
  have hmul : (P : Matrix (Fin α.card) (Fin α.card) ℝ)ᵀ * unscaledGoeMinor α g *
      (P : Matrix (Fin α.card) (Fin α.card) ℝ) = (unscaledGoeMinor α g).submatrix σ σ := by
    rw [hPT, hP, Matrix.mul_assoc]
    ext i j
    have hrow : ∀ x : Fin α.card,
        (Equiv.Perm.permMatrix ℝ σ * (unscaledGoeMinor α g * Equiv.Perm.permMatrix ℝ σ⁻¹)) i x =
          (unscaledGoeMinor α g * Equiv.Perm.permMatrix ℝ σ⁻¹) (σ i) x := by
      intro x
      simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
      rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrow j]
    simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (σ j)]
    · simp
    · intro k _ hkj
      have hne : Equiv.symm σ k ≠ j := fun h ↦ hkj (by
        have h' : σ.symm k = j := h
        calc k = σ (σ.symm k) := (σ.apply_symm_apply k).symm
          _ = σ j := by rw [h'])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmul, Matrix.submatrix_submatrix]
  have hcomp : σ ∘ minorSumFinEquiv hγ = minorBlockEquiv hγ := by
    ext x; simp [σ, minorBlockPerm_def]
  rw [hcomp]
  exact unscaledGoeMinor_submatrix_blockEquiv hγ g

/-- Symmetry (`IsHermitian`) of a `2 × 2` real block matrix `fromBlocks A B Bᵀ D`. -/
theorem isHermitian_fromBlocks_symm {p q : Type*} {A : Matrix p p ℝ} {D : Matrix q q ℝ}
    (hA : A.IsHermitian) (B : Matrix p q ℝ) (hD : D.IsHermitian) :
    (Matrix.fromBlocks A B Bᵀ D).IsHermitian :=
  hA.fromBlocks (by simp [Matrix.conjTranspose_eq_transpose_of_trivial]) hD

/-! ### Section 2: Minor Pushforward Laws, Independence, and Fubini Orthogonal Invariance -/

private lemma measurePreserving_pi_comp_embedding {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (emb : ι ↪ κ) :
    MeasurePreserving (fun g : κ → ℝ ↦ g ∘ emb)
      (Measure.pi fun _ : κ ↦ μ) (Measure.pi fun _ : ι ↦ μ) := by
  classical
  have hmeas : Measurable (fun g : κ → ℝ ↦ g ∘ emb) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (emb i)
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let S : κ → Set ℝ := fun q ↦ if h : ∃ i : ι, emb i = q then s h.choose else Set.univ
  have hS : ∀ i : ι, S (emb i) = s i := fun i ↦ by
    have hex : ∃ j : ι, emb j = emb i := ⟨i, rfl⟩
    dsimp only [S]; rw [dite_eq_left hex]; congr 1; exact emb.injective hex.choose_spec
  have hpre : (fun g : κ → ℝ ↦ g ∘ emb) ⁻¹' Set.univ.pi s = Set.univ.pi S := by
    ext g; simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    refine ⟨fun hg q ↦ ?_, fun hg i ↦ by simpa only [hS i] using hg (emb i)⟩
    dsimp only [S]; split_ifs with h
    · have hmem : g (emb h.choose) ∈ s h.choose := hg h.choose; rwa [h.choose_spec] at hmem
    · trivial
  rw [hpre, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.prod_map]; exact Finset.prod_congr rfl fun i _ ↦ by rw [hS i]
  · intro q _ hnot
    have hnex : ¬ ∃ i : ι, emb i = q := by
      rintro ⟨i, rfl⟩; exact hnot (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    dsimp only [S]; rw [dite_eq_right hnex, measure_univ]

/-- **Minor pushforward law**: the principal minor `unscaledGoeMinor α` under
`gaussianMatrixMeasure n` has the exact same law as `unscaledGoeMatrixReal α.card` under
`gaussianMatrixMeasure α.card`. -/
theorem map_unscaledGoeMinor_eq {n : ℕ} (α : Finset (Fin n)) :
    (gaussianMatrixMeasure n).map (unscaledGoeMinor α) =
      (gaussianMatrixMeasure α.card).map (unscaledGoeMatrixReal α.card) := by
  let emb : Fin α.card × Fin α.card ↪ Fin n × Fin n :=
    ⟨fun p ↦ ((α.orderIsoOfFin rfl p.1).1, (α.orderIsoOfFin rfl p.2).1), fun p q hpq ↦ by
      rcases Prod.mk.inj hpq with ⟨h1, h2⟩
      exact Prod.ext ((α.orderIsoOfFin rfl).injective (Subtype.ext h1))
        ((α.orderIsoOfFin rfl).injective (Subtype.ext h2))⟩
  have hmp : MeasurePreserving (fun g : Fin n × Fin n → ℝ ↦ g ∘ emb)
      (gaussianMatrixMeasure n) (gaussianMatrixMeasure α.card) := by
    rw [gaussianMatrixMeasure_def, gaussianMatrixMeasure_def]
    exact measurePreserving_pi_comp_embedding (gaussianReal 0 1) emb
  have hcomp : unscaledGoeMinor α =
      unscaledGoeMatrixReal α.card ∘ (fun g : Fin n × Fin n → ℝ ↦ g ∘ emb) :=
    funext fun g ↦ unscaledGoeMinor_eq_unscaledGoeMatrixReal α g
  rw [hcomp, ← Measure.map_map (continuous_unscaledGoeMatrixReal α.card).measurable hmp.measurable,
    hmp.map_eq]

private def offDiagIndexEmb {n : ℕ} {β γ : Finset (Fin n)} (hdisj : Disjoint β γ) :
    Fin β.card × Fin γ.card ↪ Fin n × Fin n where
  toFun p :=
    let x := (β.orderIsoOfFin rfl p.1).1
    let y := (γ.orderIsoOfFin rfl p.2).1
    if x < y then (x, y) else (y, x)
  inj' p q hpq := by
    dsimp only at hpq
    set x := (β.orderIsoOfFin rfl p.1).1; set y := (γ.orderIsoOfFin rfl p.2).1
    set x' := (β.orderIsoOfFin rfl q.1).1; set y' := (γ.orderIsoOfFin rfl q.2).1
    have hxβ : x ∈ β := (β.orderIsoOfFin rfl p.1).2
    have hyγ : y ∈ γ := (γ.orderIsoOfFin rfl p.2).2
    have hx'β : x' ∈ β := (β.orderIsoOfFin rfl q.1).2
    have hy'γ : y' ∈ γ := (γ.orderIsoOfFin rfl q.2).2
    have hdisj' := Finset.disjoint_left.mp hdisj
    have hxy : x = x' ∧ y = y' := by
      split_ifs at hpq with hp hq hq
      · exact Prod.mk.inj hpq
      · exact absurd (Prod.mk.inj hpq).1 (fun e ↦ hdisj' hxβ (e ▸ hy'γ))
      · exact absurd (Prod.mk.inj hpq).1.symm (fun e ↦ hdisj' hx'β (e ▸ hyγ))
      · exact (Prod.mk.inj hpq).symm
    exact Prod.ext ((β.orderIsoOfFin rfl).injective (Subtype.ext hxy.1))
      ((γ.orderIsoOfFin rfl).injective (Subtype.ext hxy.2))

private lemma unscaledGoeOffDiag_eq_comp_offDiagIndexEmb {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) (g : Fin n × Fin n → ℝ) :
    unscaledGoeOffDiag β γ g =
      Matrix.of fun i j ↦ g (offDiagIndexEmb hdisj (i, j)) := by
  ext i j
  have hne : (β.orderIsoOfFin rfl i).1 ≠ (γ.orderIsoOfFin rfl j).1 := fun h ↦
    Finset.disjoint_left.mp hdisj (β.orderIsoOfFin rfl i).2 (h ▸ (γ.orderIsoOfFin rfl j).2)
  simp only [unscaledGoeOffDiag_apply, unscaledGoeMatrixReal_apply, Matrix.of_apply,
    ite_eq_right hne]
  have hcoe : offDiagIndexEmb hdisj (i, j) =
      if (β.orderIsoOfFin rfl i).1 < (γ.orderIsoOfFin rfl j).1 then
        ((β.orderIsoOfFin rfl i).1, (γ.orderIsoOfFin rfl j).1)
      else ((γ.orderIsoOfFin rfl j).1, (β.orderIsoOfFin rfl i).1) := rfl
  rw [hcoe]; split_ifs <;> rfl

/-- When `β` and `γ` are disjoint, `unscaledGoeOffDiag β γ` has the law of an i.i.d.
`β.card × γ.card` array of standard `N(0, 1)` entries. -/
theorem map_unscaledGoeOffDiag_eq {n : ℕ} {β γ : Finset (Fin n)} (hdisj : Disjoint β γ) :
    (gaussianMatrixMeasure n).map (unscaledGoeOffDiag β γ) =
      (Measure.pi fun _ : Fin β.card × Fin γ.card ↦ gaussianReal 0 1).map
        (fun M ↦ Matrix.of fun i j ↦ M (i, j)) := by
  have hmp : MeasurePreserving (fun g : Fin n × Fin n → ℝ ↦ g ∘ offDiagIndexEmb hdisj)
      (gaussianMatrixMeasure n)
      (Measure.pi fun _ : Fin β.card × Fin γ.card ↦ gaussianReal 0 1) := by
    rw [gaussianMatrixMeasure_def]
    exact measurePreserving_pi_comp_embedding (gaussianReal 0 1) (offDiagIndexEmb hdisj)
  have hmeas_of : Measurable (fun M : Fin β.card × Fin γ.card → ℝ ↦
      Matrix.of fun i j ↦ M (i, j)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
  have hcomp : unscaledGoeOffDiag β γ =
      (fun M : Fin β.card × Fin γ.card → ℝ ↦ Matrix.of fun i j ↦ M (i, j)) ∘
        (fun g : Fin n × Fin n → ℝ ↦ g ∘ offDiagIndexEmb hdisj) :=
    funext fun g ↦ unscaledGoeOffDiag_eq_comp_offDiagIndexEmb hdisj g
  rw [hcomp, ← Measure.map_map hmeas_of hmp.measurable, hmp.map_eq]

private def minorUpperFinset {n : ℕ} (β : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 ∈ β ∧ p.2 ∈ β ∧ p.1 ≤ p.2

private def offDiagFinset {n : ℕ} (β γ : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
    p.1 ≤ p.2 ∧ ((p.1 ∈ β ∧ p.2 ∈ γ) ∨ (p.1 ∈ γ ∧ p.2 ∈ β))

private lemma offDiagIndexEmb_mem_offDiagFinset {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) (a : Fin β.card) (b : Fin γ.card) :
    offDiagIndexEmb hdisj (a, b) ∈ offDiagFinset β γ := by
  have hxβ : (β.orderIsoOfFin rfl a).1 ∈ β := (β.orderIsoOfFin rfl a).2
  have hyγ : (γ.orderIsoOfFin rfl b).1 ∈ γ := (γ.orderIsoOfFin rfl b).2
  change (let x := (β.orderIsoOfFin rfl a).1
    let y := (γ.orderIsoOfFin rfl b).1
    if x < y then (x, y) else (y, x)) ∈ offDiagFinset β γ
  dsimp only
  split_ifs with hlt
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le, Or.inl ⟨hxβ, hyγ⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hlt, Or.inr ⟨hyγ, hxβ⟩⟩

private def minorFromUpperFinset {n : ℕ} (β : Finset (Fin n))
    (u : ↥(minorUpperFinset β) → ℝ) : Matrix (Fin β.card) (Fin β.card) ℝ :=
  Matrix.of fun a b ↦
    let x := (β.orderIsoOfFin rfl a).1
    let y := (β.orderIsoOfFin rfl b).1
    let hx := (β.orderIsoOfFin rfl a).2; let hy := (β.orderIsoOfFin rfl b).2
    if x = y then
      Real.sqrt 2 * u ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hx, le_rfl⟩⟩
    else if hlt : x < y then
      u ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy, hlt.le⟩⟩
    else u ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hx, le_of_not_gt hlt⟩⟩

private lemma measurable_minorFromUpperFinset {n : ℕ} (β : Finset (Fin n)) :
    Measurable (minorFromUpperFinset β) := by
  refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
  dsimp only [minorFromUpperFinset, Matrix.of_apply]
  split_ifs <;> fun_prop

private lemma minorFromUpperFinset_eq {n : ℕ} (β : Finset (Fin n)) (g : Fin n × Fin n → ℝ) :
    minorFromUpperFinset β (fun p : ↥(minorUpperFinset β) ↦ g p.1) = unscaledGoeMinor β g := by
  ext a b
  simp only [minorFromUpperFinset, Matrix.of_apply, unscaledGoeMinor_apply,
    unscaledGoeMatrixReal_apply]
  split_ifs <;> rfl

private lemma measurable_matrix_of_eval {Ω : Type*} {m : MeasurableSpace Ω} {p q : ℕ}
    {f : Ω → Matrix (Fin p) (Fin q) ℝ}
    (hf : ∀ i j, Measurable[m] (fun ω ↦ f ω i j)) : Measurable[m] f :=
  (@measurable_pi_iff Ω (Fin p) (fun _ ↦ Fin q → ℝ) m _ _).mpr fun i ↦
    (@measurable_pi_iff Ω (Fin q) (fun _ ↦ ℝ) m _ _).mpr fun j ↦ hf i j

private lemma measurable_unscaledGoeMinor_blockSigma {n : ℕ} (β : Finset (Fin n)) :
    Measurable[TauCeti.Probability.blockSigma
        (fun p (g : Fin n × Fin n → ℝ) ↦ g p) (minorUpperFinset β : Set (Fin n × Fin n))]
      (unscaledGoeMinor β) := by
  refine measurable_matrix_of_eval fun i j ↦ ?_
  set x := (β.orderIsoOfFin rfl i).1; set y := (β.orderIsoOfFin rfl j).1
  have hx : x ∈ β := (β.orderIsoOfFin rfl i).2; have hy : y ∈ β := (β.orderIsoOfFin rfl j).2
  have hfun : (fun g : Fin n × Fin n → ℝ ↦ unscaledGoeMinor β g i j) =
      if x = y then fun g ↦ Real.sqrt 2 * g (x, x)
      else if x < y then fun g ↦ g (x, y) else fun g ↦ g (y, x) := by
    funext g; simp only [unscaledGoeMinor_apply, unscaledGoeMatrixReal_apply]; split_ifs <;> rfl
  rw [hfun]; split_ifs with heq hlt
  · exact (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun p (g : Fin n × Fin n → ℝ) ↦ g p) (by simp [minorUpperFinset, hx])).const_mul _
  · exact TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun p (g : Fin n × Fin n → ℝ) ↦ g p) (by simp [minorUpperFinset, hx, hy, hlt.le])
  · exact TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun p (g : Fin n × Fin n → ℝ) ↦ g p)
      (by simp [minorUpperFinset, hx, hy, le_of_not_gt hlt])

private lemma measurable_unscaledGoeOffDiag_blockSigma {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) :
    Measurable[TauCeti.Probability.blockSigma
        (fun p (g : Fin n × Fin n → ℝ) ↦ g p) (offDiagFinset β γ : Set (Fin n × Fin n))]
      (unscaledGoeOffDiag β γ) := by
  refine measurable_matrix_of_eval fun i j ↦ ?_
  have heq : (fun g : Fin n × Fin n → ℝ ↦ unscaledGoeOffDiag β γ g i j) =
      fun g ↦ g (offDiagIndexEmb hdisj (i, j)) :=
    funext fun g ↦ congr_fun (congr_fun (unscaledGoeOffDiag_eq_comp_offDiagIndexEmb hdisj g) i) j
  rw [heq]
  exact TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun p (g : Fin n × Fin n → ℝ) ↦ g p)
    (Finset.mem_coe.mpr (offDiagIndexEmb_mem_offDiagFinset hdisj i j))

private lemma disjoint_minorUpperFinset {n : ℕ} {β γ : Finset (Fin n)} (hdisj : Disjoint β γ) :
    Disjoint (minorUpperFinset β) (minorUpperFinset γ) := Finset.disjoint_left.mpr fun p hβ hγ ↦ by
  simp only [minorUpperFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hβ hγ
  exact Finset.disjoint_left.mp hdisj hβ.1 hγ.1

private lemma disjoint_minorUpperFinset_offDiagFinset {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) : Disjoint (minorUpperFinset β) (offDiagFinset β γ) :=
  Finset.disjoint_left.mpr fun p hβ hbd ↦ by
    simp only [minorUpperFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
    simp only [offDiagFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hbd
    rcases hbd.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Finset.disjoint_left.mp hdisj hβ.2.1 h2
    · exact Finset.disjoint_left.mp hdisj hβ.1 h1

private lemma disjoint_minorUpperFinset_right_offDiagFinset {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) : Disjoint (minorUpperFinset γ) (offDiagFinset β γ) :=
  (disjoint_minorUpperFinset_offDiagFinset hdisj.symm).mono_right fun p hp ↦ by
    simp only [offDiagFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2.symm⟩

private lemma indepFun_of_disjoint_blockSigma {n : ℕ} {S T : Set (Fin n × Fin n)}
    (hST : Disjoint S T) {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {U : (Fin n × Fin n → ℝ) → α₁} {V : (Fin n × Fin n → ℝ) → α₂}
    (hU : Measurable[TauCeti.Probability.blockSigma (fun p g ↦ g p) S] U)
    (hV : Measurable[TauCeti.Probability.blockSigma (fun p g ↦ g p) T] V) :
    IndepFun U V (gaussianMatrixMeasure n) :=
  TauCeti.Probability.indepFun_of_measurable_blockSigma
    ((iIndepFun_eval_gaussianMatrixMeasure n).precomp Subtype.val_injective :
      iIndepFun (fun p : ↥(S ∪ T) ↦ fun (g : Fin n × Fin n → ℝ) ↦ g p.1) (gaussianMatrixMeasure n))
    (fun p _ ↦ measurable_pi_apply p) hST hU hV

/-- Two principal minors `unscaledGoeMinor β` and `unscaledGoeMinor γ` over disjoint subsets
`β` and `γ` are independent under `gaussianMatrixMeasure n`. -/
theorem indepFun_unscaledGoeMinor {n : ℕ} {β γ : Finset (Fin n)} (hdisj : Disjoint β γ) :
    IndepFun (unscaledGoeMinor β) (unscaledGoeMinor γ) (gaussianMatrixMeasure n) :=
  indepFun_of_disjoint_blockSigma (Finset.disjoint_coe.mpr (disjoint_minorUpperFinset hdisj))
    (measurable_unscaledGoeMinor_blockSigma β) (measurable_unscaledGoeMinor_blockSigma γ)

/-- For disjoint `β` and `γ`, `(unscaledGoeMinor β, unscaledGoeMinor γ)` is independent of the
off-diagonal block `unscaledGoeOffDiag β γ` under `gaussianMatrixMeasure n`. -/
theorem indepFun_unscaledGoeMinor_pair_offDiag {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) :
    IndepFun (fun g ↦ (unscaledGoeMinor β g, unscaledGoeMinor γ g))
      (unscaledGoeOffDiag β γ) (gaussianMatrixMeasure n) := by
  have hST : Disjoint ((minorUpperFinset β : Set (Fin n × Fin n)) ∪ minorUpperFinset γ)
      (offDiagFinset β γ : Set (Fin n × Fin n)) :=
    disjoint_union_left.mpr
      ⟨Finset.disjoint_coe.mpr (disjoint_minorUpperFinset_offDiagFinset hdisj),
       Finset.disjoint_coe.mpr (disjoint_minorUpperFinset_right_offDiagFinset hdisj)⟩
  have hβ_m : Measurable[TauCeti.Probability.blockSigma (fun p g ↦ g p)
        ((minorUpperFinset β : Set (Fin n × Fin n)) ∪ minorUpperFinset γ)] (unscaledGoeMinor β) :=
    (measurable_unscaledGoeMinor_blockSigma β).mono
      (TauCeti.Probability.blockSigma_mono subset_union_left) le_rfl
  have hγ_m : Measurable[TauCeti.Probability.blockSigma (fun p g ↦ g p)
        ((minorUpperFinset β : Set (Fin n × Fin n)) ∪ minorUpperFinset γ)] (unscaledGoeMinor γ) :=
    (measurable_unscaledGoeMinor_blockSigma γ).mono
      (TauCeti.Probability.blockSigma_mono subset_union_right) le_rfl
  exact indepFun_of_disjoint_blockSigma hST (hβ_m.prodMk hγ_m)
    (measurable_unscaledGoeOffDiag_blockSigma hdisj)

private lemma indepFun_unscaledGoeMinor_left_pair {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) :
    IndepFun (unscaledGoeMinor β) (fun g ↦ (unscaledGoeOffDiag β γ g, unscaledGoeMinor γ g))
      (gaussianMatrixMeasure n) := by
  have hST : Disjoint (minorUpperFinset β : Set (Fin n × Fin n))
      ((offDiagFinset β γ : Set (Fin n × Fin n)) ∪ minorUpperFinset γ) :=
    disjoint_union_right.mpr
      ⟨Finset.disjoint_coe.mpr (disjoint_minorUpperFinset_offDiagFinset hdisj),
       Finset.disjoint_coe.mpr (disjoint_minorUpperFinset hdisj)⟩
  have hV_m : Measurable[TauCeti.Probability.blockSigma (fun p g ↦ g p)
        ((offDiagFinset β γ : Set (Fin n × Fin n)) ∪ minorUpperFinset γ)]
      (unscaledGoeOffDiag β γ) :=
    (measurable_unscaledGoeOffDiag_blockSigma hdisj).mono
      (TauCeti.Probability.blockSigma_mono subset_union_left) le_rfl
  have hγ_m : Measurable[TauCeti.Probability.blockSigma (fun p g ↦ g p)
        ((offDiagFinset β γ : Set (Fin n × Fin n)) ∪ minorUpperFinset γ)] (unscaledGoeMinor γ) :=
    (measurable_unscaledGoeMinor_blockSigma γ).mono
      (TauCeti.Probability.blockSigma_mono subset_union_right) le_rfl
  exact indepFun_of_disjoint_blockSigma hST (measurable_unscaledGoeMinor_blockSigma β)
    (hV_m.prodMk hγ_m)

private lemma indepFun_unscaledGoeOffDiag_minor_right {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) :
    IndepFun (unscaledGoeOffDiag β γ) (unscaledGoeMinor γ) (gaussianMatrixMeasure n) :=
  indepFun_of_disjoint_blockSigma
    (Finset.disjoint_coe.mpr (disjoint_minorUpperFinset_right_offDiagFinset hdisj)).symm
    (measurable_unscaledGoeOffDiag_blockSigma hdisj) (measurable_unscaledGoeMinor_blockSigma γ)

/-- Mutual independence of an arbitrary pairwise disjoint family of principal GOE minors under
`gaussianMatrixMeasure n`. -/
theorem iIndepFun_unscaledGoeMinor_family {n : ℕ} {ι : Type*} (S : ι → Finset (Fin n))
    (hdisj : Pairwise (Disjoint on S)) :
    iIndepFun (fun i g ↦ unscaledGoeMinor (S i) g) (gaussianMatrixMeasure n) := by
  have hblocks : Pairwise (Disjoint on fun i ↦ minorUpperFinset (S i)) :=
    fun _ _ hij ↦ disjoint_minorUpperFinset (hdisj hij)
  have hind := (iIndepFun_eval_gaussianMatrixMeasure n).finsets_comp
    (fun p ↦ (measurable_pi_apply p).aemeasurable) (fun i ↦ minorUpperFinset (S i)) hblocks
  refine (hind.comp (fun i ↦ minorFromUpperFinset (S i))
    (fun i ↦ measurable_minorFromUpperFinset (S i))).congr fun i ↦ .of_forall fun g ↦ ?_
  exact minorFromUpperFinset_eq (S i) g

/-- Three-way mutual independence of `(unscaledGoeMinor β, unscaledGoeOffDiag β γ,
unscaledGoeMinor γ)` for disjoint `β` and `γ` under `gaussianMatrixMeasure n`. -/
theorem iIndepFun_unscaledGoeMinor {n : ℕ} {β γ : Finset (Fin n)} (hdisj : Disjoint β γ) :
    iIndepFun
      ![fun g ↦ (Sum.inl (unscaledGoeMinor β g) :
          Matrix (Fin β.card) (Fin β.card) ℝ ⊕
          Matrix (Fin β.card) (Fin γ.card) ℝ ⊕
          Matrix (Fin γ.card) (Fin γ.card) ℝ),
        fun g ↦ Sum.inr (Sum.inl (unscaledGoeOffDiag β γ g)),
        fun g ↦ Sum.inr (Sum.inr (unscaledGoeMinor γ g))]
      (gaussianMatrixMeasure n) := by
  let B : Fin 3 → Finset (Fin n × Fin n) :=
    ![minorUpperFinset β, offDiagFinset β γ, minorUpperFinset γ]
  have hblocks : Pairwise (Disjoint on B) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_minorUpperFinset_offDiagFinset hdisj
    · exact disjoint_minorUpperFinset hdisj
    · exact (disjoint_minorUpperFinset_offDiagFinset hdisj).symm
    · exact absurd rfl hij
    · exact (disjoint_minorUpperFinset_right_offDiagFinset hdisj).symm
    · exact (disjoint_minorUpperFinset hdisj).symm
    · exact disjoint_minorUpperFinset_right_offDiagFinset hdisj
    · exact absurd rfl hij
  have hind := (iIndepFun_eval_gaussianMatrixMeasure n).finsets_comp
    (fun p ↦ (measurable_pi_apply p).aemeasurable) B hblocks
  let T := Matrix (Fin β.card) (Fin β.card) ℝ ⊕
    Matrix (Fin β.card) (Fin γ.card) ℝ ⊕ Matrix (Fin γ.card) (Fin γ.card) ℝ
  let Φ : (k : Fin 3) → (↥(B k) → ℝ) → T := fun k ↦
    match k with
    | ⟨0, _⟩ => fun u ↦ Sum.inl (minorFromUpperFinset β u)
    | ⟨1, _⟩ => fun u ↦ Sum.inr (Sum.inl (Matrix.of fun a b ↦
        u ⟨offDiagIndexEmb hdisj (a, b), offDiagIndexEmb_mem_offDiagFinset hdisj a b⟩))
    | ⟨2, _⟩ => fun u ↦ Sum.inr (Sum.inr (minorFromUpperFinset γ u))
  have hΦ : ∀ k : Fin 3, Measurable (Φ k) := fun k ↦ by
    fin_cases k
    · exact measurable_inl.comp (measurable_minorFromUpperFinset β)
    · exact measurable_inr.comp (measurable_inl.comp
        (measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ measurable_pi_apply _))
    · exact measurable_inr.comp (measurable_inr.comp (measurable_minorFromUpperFinset γ))
  refine (hind.comp Φ hΦ).congr fun k ↦ .of_forall fun g ↦ ?_
  fin_cases k
  · exact congrArg Sum.inl (minorFromUpperFinset_eq β g)
  · refine congrArg (Sum.inr ∘ Sum.inl) ?_
    ext a b
    exact (congr_fun (congr_fun (unscaledGoeOffDiag_eq_comp_offDiagIndexEmb hdisj g) a) b).symm
  · exact congrArg (Sum.inr ∘ Sum.inr) (minorFromUpperFinset_eq γ g)

/-- Joint pushforward law of `(unscaledGoeMinor β, unscaledGoeOffDiag β γ, unscaledGoeMinor γ)`
for disjoint `β` and `γ` factorizes as the product of the three marginals. -/
theorem map_unscaledGoeMinor_triple_eq {n : ℕ} {β γ : Finset (Fin n)} (hdisj : Disjoint β γ) :
    (gaussianMatrixMeasure n).map (fun g ↦
        (unscaledGoeMinor β g, unscaledGoeOffDiag β γ g, unscaledGoeMinor γ g)) =
      ((gaussianMatrixMeasure n).map (unscaledGoeMinor β)).prod
        (((gaussianMatrixMeasure n).map (unscaledGoeOffDiag β γ)).prod
          ((gaussianMatrixMeasure n).map (unscaledGoeMinor γ))) := by
  have h1 := (indepFun_unscaledGoeMinor_left_pair hdisj).map_prod_eq_prod_map_map
    (measurable_unscaledGoeMinor β).aemeasurable
    ((measurable_unscaledGoeOffDiag β γ).prodMk (measurable_unscaledGoeMinor γ)).aemeasurable
  have h2 := (indepFun_unscaledGoeOffDiag_minor_right hdisj).map_prod_eq_prod_map_map
    (measurable_unscaledGoeOffDiag β γ).aemeasurable (measurable_unscaledGoeMinor γ).aemeasurable
  rw [h2] at h1
  exact h1

/-- **Orthogonal invariance of principal GOE minors**: conjugating `unscaledGoeMinor α` by any
deterministic `O ∈ O(|α|)` preserves its distribution under `gaussianMatrixMeasure n`. -/
theorem map_unscaledGoeMinor_conj_orthogonal {n : ℕ} (α : Finset (Fin n))
    (O : Matrix.orthogonalGroup (Fin α.card) ℝ) :
    (gaussianMatrixMeasure n).map
        (fun g ↦ (O : Matrix (Fin α.card) (Fin α.card) ℝ) * unscaledGoeMinor α g *
          (O : Matrix (Fin α.card) (Fin α.card) ℝ)ᵀ) =
      (gaussianMatrixMeasure n).map (unscaledGoeMinor α) := by
  let conjO : Matrix (Fin α.card) (Fin α.card) ℝ → Matrix (Fin α.card) (Fin α.card) ℝ :=
    fun M ↦ O.1 * M * O.1ᵀ
  have hconjO : Measurable conjO :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hlhs :
      (gaussianMatrixMeasure n).map (fun g ↦ O.1 * unscaledGoeMinor α g * O.1ᵀ) =
        ((gaussianMatrixMeasure n).map (unscaledGoeMinor α)).map conjO :=
    (Measure.map_map hconjO (measurable_unscaledGoeMinor α)).symm
  have hrhs :
      (gaussianMatrixMeasure α.card).map
          (fun g ↦ O.1 * unscaledGoeMatrixReal α.card g * O.1ᵀ) =
        ((gaussianMatrixMeasure α.card).map (unscaledGoeMatrixReal α.card)).map conjO :=
    (Measure.map_map hconjO (continuous_unscaledGoeMatrixReal α.card).measurable).symm
  rw [hlhs, map_unscaledGoeMinor_eq, ← hrhs, map_unscaledGoeMatrixReal_conj_orthogonal O,
    ← map_unscaledGoeMinor_eq]

private lemma orthogonal_transpose_mul_self {m : ℕ} (Q : Matrix.orthogonalGroup (Fin m) ℝ) :
    Q.1ᵀ * Q.1 = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.mem_unitaryGroup_iff'.mp Q.2)

private def offDiagOrthogonalLIE {k l : ℕ} (Q₁ : Matrix.orthogonalGroup (Fin k) ℝ)
    (Q₂ : Matrix.orthogonalGroup (Fin l) ℝ) :
    EuclideanSpace ℝ (Fin k × Fin l) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k × Fin l) := by
  let toMat : (Fin k × Fin l → ℝ) → Matrix (Fin k) (Fin l) ℝ := fun x ↦ Matrix.of fun i j ↦ x (i, j)
  let L : EuclideanSpace ℝ (Fin k × Fin l) →ₗ[ℝ] EuclideanSpace ℝ (Fin k × Fin l) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦ (Q₁.1 * toMat x.ofLp * Q₂.1ᵀ) p.1 p.2
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2; funext ⟨i, j⟩
        have hadd : toMat (x.ofLp + y.ofLp) = toMat x.ofLp + toMat y.ofLp := by ext a b; rfl
        simp [hadd, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective 2; funext ⟨i, j⟩
        have hsmul : toMat (c • x.ofLp) = c • toMat x.ofLp := by ext a b; rfl
        simp [hsmul, Matrix.mul_smul, Matrix.smul_mul] }
  have hnorm (x : EuclideanSpace ℝ (Fin k × Fin l)) : ‖L x‖ = ‖x‖ := by
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      let V := toMat x.ofLp
      have htr_sq (M : Matrix (Fin k) (Fin l) ℝ) :
          (M * Mᵀ).trace = ∑ p : Fin k × Fin l, M p.1 p.2 ^ 2 := by
        rw [Fintype.sum_prod_type, Matrix.trace]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm
      have htr : ((Q₁.1 * V * Q₂.1ᵀ) * (Q₁.1 * V * Q₂.1ᵀ)ᵀ).trace = (V * Vᵀ).trace := by
        calc ((Q₁.1 * V * Q₂.1ᵀ) * (Q₁.1 * V * Q₂.1ᵀ)ᵀ).trace
            = (Q₁.1 * (V * (Q₂.1ᵀ * Q₂.1) * Vᵀ) * Q₁.1ᵀ).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
              simp only [Matrix.mul_assoc]
          _ = (Q₁.1 * (V * Vᵀ) * Q₁.1ᵀ).trace := by
              rw [orthogonal_transpose_mul_self Q₂, Matrix.mul_one]
          _ = (Q₁.1ᵀ * (Q₁.1 * (V * Vᵀ))).trace := Matrix.trace_mul_comm _ _
          _ = ((Q₁.1ᵀ * Q₁.1) * (V * Vᵀ)).trace := by rw [← Matrix.mul_assoc]
          _ = (V * Vᵀ).trace := by rw [orthogonal_transpose_mul_self Q₁, Matrix.one_mul]
      have h1 : ∑ p : Fin k × Fin l, (L x) p ^ 2 =
          ((Q₁.1 * V * Q₂.1ᵀ) * (Q₁.1 * V * Q₂.1ᵀ)ᵀ).trace :=
        (htr_sq (Q₁.1 * V * Q₂.1ᵀ)).symm
      have h2 : ∑ p : Fin k × Fin l, x p ^ 2 = (V * Vᵀ).trace := (htr_sq V).symm
      simpa only [sq] using h1.trans (htr.trans h2.symm)
    nlinarith [norm_nonneg (L x), norm_nonneg x]
  exact LinearIsometry.toLinearIsometryEquiv ⟨L, hnorm⟩ rfl

private lemma measurable_left_mul_right_mul {k l : ℕ}
    (Q₁ : Matrix.orthogonalGroup (Fin k) ℝ) (Q₂ : Matrix.orthogonalGroup (Fin l) ℝ) :
    Measurable (fun V : Matrix (Fin k) (Fin l) ℝ ↦ Q₁.1 * V * Q₂.1ᵀ) := by
  refine (continuous_matrix fun i j ↦ ?_).measurable
  simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop

/-- Left and right multiplication by deterministic orthogonal matrices `Q₁ ∈ O(|β|)` and
`Q₂ ∈ O(|γ|)` preserves the law of `unscaledGoeOffDiag β γ` when `Disjoint β γ`. -/
theorem map_unscaledGoeOffDiag_left_mul_right_mul {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) (Q₁ : Matrix.orthogonalGroup (Fin β.card) ℝ)
    (Q₂ : Matrix.orthogonalGroup (Fin γ.card) ℝ) :
    (gaussianMatrixMeasure n).map (fun g ↦ Q₁.1 * unscaledGoeOffDiag β γ g * Q₂.1ᵀ) =
      (gaussianMatrixMeasure n).map (unscaledGoeOffDiag β γ) := by
  let toMat : EuclideanSpace ℝ (Fin β.card × Fin γ.card) → Matrix (Fin β.card) (Fin γ.card) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ x (i, j)
  have htoMat : Measurable toMat := (continuous_matrix fun i j ↦
    (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)).measurable
  let U := offDiagOrthogonalLIE Q₁ Q₂
  have hpi : (Measure.pi fun _ : Fin β.card × Fin γ.card ↦ gaussianReal 0 1).map
        (WithLp.toLp 2 : (Fin β.card × Fin γ.card → ℝ) →
          EuclideanSpace ℝ (Fin β.card × Fin γ.card)) =
      stdGaussian (EuclideanSpace ℝ (Fin β.card × Fin γ.card)) := map_pi_eq_stdGaussian
  have hstd : (Measure.pi fun _ : Fin β.card × Fin γ.card ↦ gaussianReal 0 1).map
        (fun M ↦ toMat (U (WithLp.toLp 2 M))) =
      (Measure.pi fun _ : Fin β.card × Fin γ.card ↦ gaussianReal 0 1).map
        (fun M ↦ Matrix.of fun i j ↦ M (i, j)) := by
    have htoLp : Measurable (WithLp.toLp 2 : (Fin β.card × Fin γ.card → ℝ) →
        EuclideanSpace ℝ (Fin β.card × Fin γ.card)) := (PiLp.continuous_toLp 2 _).measurable
    rw [show (fun M ↦ toMat (U (WithLp.toLp 2 M))) = toMat ∘ U ∘ WithLp.toLp 2 from rfl,
      ← Measure.map_map htoMat (U.continuous.measurable.comp htoLp),
      ← Measure.map_map U.continuous.measurable htoLp, hpi, stdGaussian_map U, ← hpi,
      Measure.map_map htoMat htoLp]
    rfl
  have hmeas_mul := measurable_left_mul_right_mul Q₁ Q₂
  have hcomm : ((fun V : Matrix (Fin β.card) (Fin γ.card) ℝ ↦ Q₁.1 * V * Q₂.1ᵀ) ∘
        fun M : Fin β.card × Fin γ.card → ℝ ↦ Matrix.of fun i j ↦ M (i, j)) =
      fun M ↦ toMat (U (WithLp.toLp 2 M)) := funext fun M ↦ by ext i j; rfl
  rw [show (fun g ↦ Q₁.1 * unscaledGoeOffDiag β γ g * Q₂.1ᵀ) =
      (fun V ↦ Q₁.1 * V * Q₂.1ᵀ) ∘ unscaledGoeOffDiag β γ from rfl,
    ← Measure.map_map hmeas_mul (measurable_unscaledGoeOffDiag β γ),
    map_unscaledGoeOffDiag_eq hdisj,
    Measure.map_map hmeas_mul (continuous_matrix fun i j ↦ continuous_apply (i, j)).measurable,
    hcomm, hstd, ← map_unscaledGoeOffDiag_eq hdisj]

/-- Left and right orthogonal rotation of `unscaledGoeOffDiag β γ` remains independent of
`(unscaledGoeMinor β, unscaledGoeMinor γ)`. -/
theorem indepFun_unscaledGoeMinor_pair_mul_offDiag {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) (Q₁ : Matrix.orthogonalGroup (Fin β.card) ℝ)
    (Q₂ : Matrix.orthogonalGroup (Fin γ.card) ℝ) :
    IndepFun (fun g ↦ (unscaledGoeMinor β g, unscaledGoeMinor γ g))
      (fun g ↦ Q₁.1 * unscaledGoeOffDiag β γ g * Q₂.1ᵀ) (gaussianMatrixMeasure n) :=
  (indepFun_unscaledGoeMinor_pair_offDiag hdisj).comp measurable_id
    (measurable_left_mul_right_mul Q₁ Q₂)

/-- Triple pushforward invariance under left/right orthogonal rotation of the off-diagonal block. -/
theorem map_unscaledGoeMinor_triple_left_mul_right_mul {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ) (Q₁ : Matrix.orthogonalGroup (Fin β.card) ℝ)
    (Q₂ : Matrix.orthogonalGroup (Fin γ.card) ℝ) :
    (gaussianMatrixMeasure n).map (fun g ↦
        (unscaledGoeMinor β g, Q₁.1 * unscaledGoeOffDiag β γ g * Q₂.1ᵀ, unscaledGoeMinor γ g)) =
      (gaussianMatrixMeasure n).map (fun g ↦
        (unscaledGoeMinor β g, unscaledGoeOffDiag β γ g, unscaledGoeMinor γ g)) := by
  let rot := Prod.map (id : Matrix (Fin β.card) (Fin β.card) ℝ → _)
    (Prod.map (fun V : Matrix (Fin β.card) (Fin γ.card) ℝ ↦ Q₁.1 * V * Q₂.1ᵀ)
      (id : Matrix (Fin γ.card) (Fin γ.card) ℝ → _))
  have hrot : Measurable rot :=
    measurable_id.prodMap ((measurable_left_mul_right_mul Q₁ Q₂).prodMap measurable_id)
  rw [show (fun g ↦ (unscaledGoeMinor β g, Q₁.1 * unscaledGoeOffDiag β γ g * Q₂.1ᵀ,
      unscaledGoeMinor γ g)) =
      rot ∘ (fun g ↦ (unscaledGoeMinor β g, unscaledGoeOffDiag β γ g, unscaledGoeMinor γ g))
      from rfl,
    ← Measure.map_map hrot ((measurable_unscaledGoeMinor β).prodMk
      ((measurable_unscaledGoeOffDiag β γ).prodMk (measurable_unscaledGoeMinor γ))),
    map_unscaledGoeMinor_triple_eq hdisj,
    ← Measure.map_prod_map _ _ measurable_id
      ((measurable_left_mul_right_mul Q₁ Q₂).prodMap measurable_id),
    ← Measure.map_prod_map _ _ (measurable_left_mul_right_mul Q₁ Q₂) measurable_id,
    Measure.map_id, Measure.map_id,
    Measure.map_map (measurable_left_mul_right_mul Q₁ Q₂) (measurable_unscaledGoeOffDiag β γ)]
  change ((gaussianMatrixMeasure n).map (unscaledGoeMinor β)).prod
    (((gaussianMatrixMeasure n).map (fun g ↦ Q₁.1 * unscaledGoeOffDiag β γ g * Q₂.1ᵀ)).prod
      ((gaussianMatrixMeasure n).map (unscaledGoeMinor γ))) = _
  rw [map_unscaledGoeOffDiag_left_mul_right_mul hdisj Q₁ Q₂]

private lemma map_prod_fiber_eq_minor {α₁ α₂ γ δ : Type*} [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν : Measure δ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    {f : α₁ → γ} {T : α₁ → α₂ → δ} (hf : Measurable f) (hT : Measurable (Function.uncurry T))
    (hfib : ∀ x, μ₂.map (T x) = ν) :
    (μ₁.prod μ₂).map (fun p : α₁ × α₂ ↦ (f p.1, T p.1 p.2)) = (μ₁.map f).prod ν := by
  have hmeas : Measurable (fun p : α₁ × α₂ ↦ (f p.1, T p.1 p.2)) :=
    (hf.comp measurable_fst).prodMk hT
  have hprob_map : IsProbabilityMeasure (μ₁.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hmeas (hs.prod ht), Measure.prod_apply (hmeas (hs.prod ht)),
    Measure.prod_prod, Measure.map_apply hf hs]
  have hsec (x : α₁) :
      μ₂ (Prod.mk x ⁻¹' ((fun p : α₁ × α₂ ↦ (f p.1, T p.1 p.2)) ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ ↦ ν t) (f x) := by
    by_cases hfx : f x ∈ s
    · have hTx : Measurable (T x) := hT.comp (measurable_const.prodMk measurable_id)
      rw [Set.indicator_of_mem hfx, ← hfib x, Measure.map_apply hTx ht]
      congr 1; ext y; simp [hfx]
    · rw [Set.indicator_of_notMem hfx]
      have hemp : Prod.mk x ⁻¹' ((fun p : α₁ × α₂ ↦ (f p.1, T p.1 p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext y; simp [hfx]
      rw [hemp, measure_empty]
  simp_rw [hsec]
  rw [show (fun x ↦ s.indicator (fun _ ↦ ν t) (f x)) =
      (f ⁻¹' s).indicator (fun _ ↦ ν t) by funext x; by_cases h : f x ∈ s <;> simp [h],
    lintegral_indicator (hf hs), setLIntegral_const, mul_comm]

private lemma measurable_matrix_mul_three {Ω : Type*} [MeasurableSpace Ω] {k l : ℕ}
    {A : Ω → Matrix (Fin k) (Fin k) ℝ} {V : Ω → Matrix (Fin k) (Fin l) ℝ}
    {B : Ω → Matrix (Fin l) (Fin l) ℝ}
    (hA : Measurable A) (hV : Measurable V) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω * V ω * (B ω)ᵀ) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hAij : ∀ a b, Measurable (fun ω ↦ A ω a b) := fun a b ↦
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hA)
  have hVij : ∀ a b, Measurable (fun ω ↦ V ω a b) := fun a b ↦
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hV)
  have hBij : ∀ a b, Measurable (fun ω ↦ B ω a b) := fun a b ↦
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hB)
  fun_prop

private lemma map_prod_fiber_comp_eq {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → A} {V : Ω → B} {T : A → B → B}
    (hX : Measurable X) (hV : Measurable V) (hT : Measurable (Function.uncurry T))
    (hind : IndepFun X V μ) (hfib : ∀ a : A, (μ.map V).map (T a) = μ.map V) :
    μ.map (fun ω ↦ (X ω, T (X ω) (V ω))) = μ.map (fun ω ↦ (X ω, V ω)) := by
  have hprod : μ.map (fun ω ↦ (X ω, V ω)) = (μ.map X).prod (μ.map V) :=
    hind.map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable
  have hmeas_pair : Measurable (fun q : A × B ↦ (q.1, T q.1 q.2)) := measurable_fst.prodMk hT
  have hcomp : (fun ω ↦ (X ω, T (X ω) (V ω))) =
      (fun q : A × B ↦ (q.1, T q.1 q.2)) ∘ (fun ω ↦ (X ω, V ω)) := rfl
  have hfib_eq := map_prod_fiber_eq_minor (μ₁ := μ.map X) (μ₂ := μ.map V) (ν := μ.map V)
    measurable_id hT hfib
  rw [Measure.map_id] at hfib_eq
  rw [hcomp, ← Measure.map_map hmeas_pair (hX.prodMk hV), hprod]
  exact hfib_eq

/-- **Fubini orthogonal invariance for measurable minor-dependent rotations**: if `Disjoint β γ`
and `Q₁, Q₂` are measurable orthogonal-valued maps of the principal minors `unscaledGoeMinor β` and
`unscaledGoeMinor γ`, then `((unscaledGoeMinor β, unscaledGoeMinor γ), Q₁(G_β) * V * Q₂(G_γ)ᵀ)`
has the exact same joint distribution as `((unscaledGoeMinor β, unscaledGoeMinor γ), V)`. -/
theorem map_unscaledGoeMinor_pair_fiber_mul_offDiag {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ)
    {Q₁ : Matrix (Fin β.card) (Fin β.card) ℝ → Matrix.orthogonalGroup (Fin β.card) ℝ}
    {Q₂ : Matrix (Fin γ.card) (Fin γ.card) ℝ → Matrix.orthogonalGroup (Fin γ.card) ℝ}
    (hQ₁ : Measurable Q₁) (hQ₂ : Measurable Q₂) :
    (gaussianMatrixMeasure n).map (fun g ↦
        ((unscaledGoeMinor β g, unscaledGoeMinor γ g),
          (Q₁ (unscaledGoeMinor β g)).1 * unscaledGoeOffDiag β γ g *
            (Q₂ (unscaledGoeMinor γ g)).1ᵀ)) =
      (gaussianMatrixMeasure n).map (fun g ↦
        ((unscaledGoeMinor β g, unscaledGoeMinor γ g), unscaledGoeOffDiag β γ g)) := by
  let X := fun g ↦ (unscaledGoeMinor β g, unscaledGoeMinor γ g)
  have hX : Measurable X := (measurable_unscaledGoeMinor β).prodMk (measurable_unscaledGoeMinor γ)
  have hV : Measurable (unscaledGoeOffDiag β γ) := measurable_unscaledGoeOffDiag β γ
  let T : (Matrix (Fin β.card) (Fin β.card) ℝ × Matrix (Fin γ.card) (Fin γ.card) ℝ) →
      Matrix (Fin β.card) (Fin γ.card) ℝ → Matrix (Fin β.card) (Fin γ.card) ℝ :=
    fun p V ↦ (Q₁ p.1).1 * V * (Q₂ p.2).1ᵀ
  have hT : Measurable (Function.uncurry T) :=
    measurable_matrix_mul_three
      (measurable_subtype_coe.comp (hQ₁.comp (measurable_fst.comp measurable_fst)))
      measurable_snd
      (measurable_subtype_coe.comp (hQ₂.comp (measurable_snd.comp measurable_fst)))
  have hfib : ∀ p, ((gaussianMatrixMeasure n).map (unscaledGoeOffDiag β γ)).map (T p) =
      (gaussianMatrixMeasure n).map (unscaledGoeOffDiag β γ) := fun p ↦ by
    rw [Measure.map_map (measurable_left_mul_right_mul (Q₁ p.1) (Q₂ p.2)) hV]
    exact map_unscaledGoeOffDiag_left_mul_right_mul hdisj (Q₁ p.1) (Q₂ p.2)
  exact map_prod_fiber_comp_eq hX hV hT (indepFun_unscaledGoeMinor_pair_offDiag hdisj) hfib

/-- Under `map_unscaledGoeMinor_pair_fiber_mul_offDiag`, the rotated off-diagonal block
`Q₁(G_β) * V * Q₂(G_γ)ᵀ` remains independent of `(G_β, G_γ)`. -/
theorem indepFun_unscaledGoeMinor_pair_fiber_mul_offDiag {n : ℕ} {β γ : Finset (Fin n)}
    (hdisj : Disjoint β γ)
    {Q₁ : Matrix (Fin β.card) (Fin β.card) ℝ → Matrix.orthogonalGroup (Fin β.card) ℝ}
    {Q₂ : Matrix (Fin γ.card) (Fin γ.card) ℝ → Matrix.orthogonalGroup (Fin γ.card) ℝ}
    (hQ₁ : Measurable Q₁) (hQ₂ : Measurable Q₂) :
    IndepFun (fun g ↦ (unscaledGoeMinor β g, unscaledGoeMinor γ g))
      (fun g ↦ (Q₁ (unscaledGoeMinor β g)).1 * unscaledGoeOffDiag β γ g *
        (Q₂ (unscaledGoeMinor γ g)).1ᵀ)
      (gaussianMatrixMeasure n) := by
  let X := fun g ↦ (unscaledGoeMinor β g, unscaledGoeMinor γ g)
  let Y := fun g ↦ (Q₁ (unscaledGoeMinor β g)).1 * unscaledGoeOffDiag β γ g *
    (Q₂ (unscaledGoeMinor γ g)).1ᵀ
  have hX : Measurable X := (measurable_unscaledGoeMinor β).prodMk (measurable_unscaledGoeMinor γ)
  have hY : Measurable Y :=
    measurable_matrix_mul_three
      (measurable_subtype_coe.comp (hQ₁.comp (measurable_unscaledGoeMinor β)))
      (measurable_unscaledGoeOffDiag β γ)
      (measurable_subtype_coe.comp (hQ₂.comp (measurable_unscaledGoeMinor γ)))
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
  have hmarg : (gaussianMatrixMeasure n).map Y =
      (gaussianMatrixMeasure n).map (unscaledGoeOffDiag β γ) := by
    rw [show Y = Prod.snd ∘ (fun g ↦ (X g, Y g)) from rfl,
      ← Measure.map_map measurable_snd (hX.prodMk hY),
      map_unscaledGoeMinor_pair_fiber_mul_offDiag hdisj hQ₁ hQ₂,
      Measure.map_map measurable_snd (hX.prodMk (measurable_unscaledGoeOffDiag β γ))]
    rfl
  rw [map_unscaledGoeMinor_pair_fiber_mul_offDiag hdisj hQ₁ hQ₂, hmarg]
  exact (indepFun_unscaledGoeMinor_pair_offDiag hdisj).map_prod_eq_prod_map_map hX.aemeasurable
    (measurable_unscaledGoeOffDiag β γ).aemeasurable

end ProbabilityTheory
