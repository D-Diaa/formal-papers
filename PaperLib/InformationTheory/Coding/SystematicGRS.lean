module

public import PaperLib.InformationTheory.Coding.ProjectiveGRS
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.Superregular
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Systematic MDS Codes, Generalized Cauchy Matrices, and Reciprocal Minor Criteria

Over an arbitrary field `F`, this module develops systematic generator matrices `[1 | A]`
(`Matrix.fromCols (1 : Matrix ρ ρ F) A`), superregular parity blocks, generalized and projective
Cauchy matrices, and the entrywise reciprocal `3 × 3` minor criteria for systematic GRS and
extended GRS codes (Roth–Seroussi 1985; Dür 1987; Beelen–Puchinger–Nielsen 2017):

1. **Systematic presentations**: `[1 | A]` has linearly independent rows, dimension `|ρ|`,
   information set `Set.range Sum.inl`, and unique parity block `A`.
2. **Superregularity and MDS optimality**: `(Matrix.fromCols 1 A).generatedBy` satisfies
   `TauCeti.IsMDS` iff `Nonempty ρ` and `IsSuperregularMatrix A`.
3. **Reciprocal minor criteria**: systematic `grsCode`s and `extGrsCode`s correspond to
   `IsGeneralizedCauchyMatrix A` and `IsProjectiveCauchyMatrix A`, characterized among superregular
   matrices by vanishing `3 × 3` minors of `reciprocalMatrix A = A.map (·⁻¹)`, so any nonzero
   `3 × 3` reciprocal minor certifies `IsNonReedSolomonCode`.
4. **Concrete witnesses**: explicit matrices over `ZMod 7` and `ZMod 2` witness a `[6, 3, 4]_7`
   Cauchy GRS code, a `[6, 3, 4]_7` non-RS MDS code, and hypothesis sharpness.

## Main declarations

* `CodingTheory.IsSuperregularMatrix`,
  `CodingTheory.isSuperregularMatrix_iff_matrix_isSuperregular`,
  `CodingTheory.isMDS_generatedBy_fromCols_one_iff`,
  `CodingTheory.reciprocalMatrix`, `CodingTheory.generalizedCauchyMatrix`,
  `CodingTheory.IsGeneralizedCauchyMatrix`, `CodingTheory.projectiveCross`,
  `CodingTheory.projectiveCauchyMatrix`, `CodingTheory.IsProjectiveCauchyMatrix`.
* `CodingTheory.exists_grsCode_eq_generatedBy_fromCols_one_iff`,
  `CodingTheory.isProjectiveCauchyMatrix_of_generatedBy_fromCols_one_eq_extGrsCode`,
  `CodingTheory.isProjectiveCauchyMatrix_iff_of_two_le_card`,
  `CodingTheory.exists_grsCode_eq_generatedBy_fromCols_one_iff_reciprocal_three_minors`,
  `CodingTheory.isNonReedSolomonCode_generatedBy_fromCols_one_of_det_reciprocalMatrix_ne_zero`,
  `CodingTheory.isNonReedSolomonCode_generatedBy_of_det_reciprocalMatrix_ne_zero`,
  `CodingTheory.isNonReedSolomonCode_of_isInformationSet_of_det_reciprocalMatrix_ne_zero`.
-/

public section

namespace CodingTheory

open Matrix TauCeti
open scoped Polynomial

/-! ### 1. Systematic generator matrices `[1 | A]` -/

section SystematicGenerator

variable {F ρ τ σ : Type*} [Field F]

private lemma generatedBy_eq_bot_of_isEmpty {ι : Type*} [Fintype ρ] [IsEmpty ρ]
    (G : Matrix ρ ι F) : G.generatedBy = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  ext p; rw [Matrix.vecMul_apply, dotProduct]; exact Finset.sum_eq_zero fun i _ ↦ isEmptyElim i

/-- The rows of `Matrix.fromCols (1 : Matrix ρ ρ F) A` are linearly independent over `F`. -/
theorem linearIndependent_row_fromCols_one [DecidableEq ρ] (A : Matrix ρ τ F) :
    LinearIndependent F (Matrix.fromCols (1 : Matrix ρ ρ F) A).row := by
  rw [linearIndependent_iff']; intro s c hc i hi; have hi_eval := congrFun hc (Sum.inl i)
  simp only [Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
    Matrix.fromCols_apply_inl, Matrix.one_apply] at hi_eval
  rw [Finset.sum_eq_single i (fun r _ hri ↦ by simp [hri]) (fun h ↦ False.elim (h hi))] at hi_eval
  simpa using hi_eval

/-- `(Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy` has exact dimension `Fintype.card ρ`. -/
theorem finrank_generatedBy_fromCols_one [Fintype ρ] [DecidableEq ρ] (A : Matrix ρ τ F) :
    Module.finrank F (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy = Fintype.card ρ :=
  (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy _) (linearIndependent_row_fromCols_one A)).symm

/-- When `ρ` is nonempty, `(Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy` is nonzero. -/
theorem generatedBy_fromCols_one_ne_bot [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    (A : Matrix ρ τ F) : (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy ≠ ⊥ := fun h ↦ by
  have hdim := finrank_generatedBy_fromCols_one A
  rw [h, finrank_bot F (ρ ⊕ τ → F)] at hdim; exact Nat.ne_of_gt Fintype.card_pos hdim.symm

/-- `Set.range Sum.inl` is an information set for `(Matrix.fromCols 1 A).generatedBy`. -/
theorem isInformationSet_range_inl_fromCols_one [Fintype ρ] [DecidableEq ρ] (A : Matrix ρ τ F) :
    IsInformationSet (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy
      (Set.range (Sum.inl : ρ → ρ ⊕ τ)) := by
  rw [isInformationSet_iff_existsUnique]; intro y
  let a : ρ → F := fun i ↦ y ⟨Sum.inl i, ⟨i, rfl⟩⟩
  refine ⟨⟨a ᵥ* Matrix.fromCols (1 : Matrix ρ ρ F) A, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩⟩,
    fun ⟨_, i, rfl⟩ ↦ by simp [a, Matrix.vecMul_fromCols], fun ⟨x, hx⟩ hxy ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  have hba : b = a := funext fun i ↦ by
    simpa [a, Matrix.vecMul_fromCols] using hxy ⟨Sum.inl i, ⟨i, rfl⟩⟩
  exact Subtype.ext (congrArg (· ᵥ* Matrix.fromCols (1 : Matrix ρ ρ F) A) hba)

/-- `G.generatedBy ≤ (Matrix.fromCols 1 A).generatedBy` iff `G.toCols₁ * A = G.toCols₂`. -/
theorem generatedBy_le_generatedBy_fromCols_one_iff [Fintype σ] [Fintype ρ] [DecidableEq ρ]
    {G : Matrix σ (ρ ⊕ τ) F} {A : Matrix ρ τ F} :
    G.generatedBy ≤ (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy ↔
      G.toCols₁ * A = G.toCols₂ := by
  rw [Matrix.generatedBy_le_iff]; constructor
  · intro h; refine Matrix.ext fun r j ↦ ?_
    obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp (h r)
    have hc_inl : ∀ i : ρ, c i = G r (Sum.inl i) := fun i ↦ by
      simpa [Matrix.vecMul_fromCols, Matrix.row_apply] using congrFun hc (Sum.inl i)
    have hj := congrFun hc (Sum.inr j)
    simp only [Matrix.vecMul_fromCols, Sum.elim_inr, Matrix.row_apply] at hj
    rw [Matrix.toCols₂_apply, ← hj, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hc_inl i]
  · intro h r; refine Matrix.mem_generatedBy_iff.mpr ⟨fun i ↦ G r (Sum.inl i), funext fun p ↦ ?_⟩
    cases p with
    | inl i => simp [Matrix.vecMul_fromCols, Matrix.row_apply]
    | inr j =>
      have hj := congrFun (congrFun h r) j
      simp only [Matrix.mul_apply, Matrix.toCols₁_apply, Matrix.toCols₂_apply] at hj
      simpa [Matrix.vecMul_fromCols, Matrix.vecMul_apply, dotProduct, Matrix.row_apply] using hj

/-- **Uniqueness of the systematic parity matrix**: `[1 | A]` and `[1 | B]` generate the same
linear code iff `A = B`. -/
theorem generatedBy_fromCols_one_eq_iff [Fintype ρ] [DecidableEq ρ] {A B : Matrix ρ τ F} :
    (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy =
      (Matrix.fromCols (1 : Matrix ρ ρ F) B).generatedBy ↔ A = B :=
  ⟨fun h ↦ by simpa using (generatedBy_le_generatedBy_fromCols_one_iff.mp h.le).symm,
    fun h ↦ h ▸ rfl⟩

/-- `G : Matrix ρ (ρ ⊕ τ) F` generates `(Matrix.fromCols 1 A).generatedBy` iff `IsUnit G.toCols₁`
and `G.toCols₁ * A = G.toCols₂`. -/
theorem generatedBy_eq_generatedBy_fromCols_one_iff [Fintype ρ] [DecidableEq ρ]
    {G : Matrix ρ (ρ ⊕ τ) F} {A : Matrix ρ τ F} :
    G.generatedBy = (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy ↔
      IsUnit G.toCols₁ ∧ G.toCols₁ * A = G.toCols₂ := by
  constructor
  · intro h
    choose d hd using fun i : ρ ↦ Matrix.mem_generatedBy_iff.mp
      (h.symm ▸ Matrix.row_mem_generatedBy (Matrix.fromCols (1 : Matrix ρ ρ F) A) i)
    have hDG : Matrix.of d * G.toCols₁ = 1 := Matrix.ext fun i j ↦ by
      simpa [Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Matrix.row_apply] using
        congrFun (hd i) (Sum.inl j)
    have h1 : (Matrix.of d).det * G.toCols₁.det = 1 := by rw [← Matrix.det_mul, hDG, Matrix.det_one]
    exact ⟨(Matrix.isUnit_iff_isUnit_det G.toCols₁).mpr
      (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)),
      generatedBy_le_generatedBy_fromCols_one_iff.mp h.le⟩
  · rintro ⟨hunit, hmul⟩
    have hG : G = G.toCols₁ * Matrix.fromCols (1 : Matrix ρ ρ F) A := by
      rw [Matrix.mul_fromCols, Matrix.mul_one, hmul, Matrix.fromCols_toCols]
    exact hG ▸ Matrix.generatedBy_mul_eq_of_isUnit G.toCols₁ _ hunit

/-- When `IsUnit G.toCols₁`, `[1 | G.toCols₁⁻¹ * G.toCols₂]` generates `G.generatedBy`. -/
theorem generatedBy_fromCols_one_inv_mul [Fintype ρ] [DecidableEq ρ]
    {G : Matrix ρ (ρ ⊕ τ) F} (hG : IsUnit G.toCols₁) :
    (Matrix.fromCols (1 : Matrix ρ ρ F) (G.toCols₁⁻¹ * G.toCols₂)).generatedBy = G.generatedBy :=
  (generatedBy_eq_generatedBy_fromCols_one_iff.mpr ⟨hG, by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG),
      Matrix.one_mul]⟩).symm

end SystematicGenerator

/-! ### 2. Superregular matrices and the systematic MDS criterion -/

section SuperregularMDS

variable {F ρ τ : Type*} [Field F]

/-- A matrix `A : Matrix ρ τ F` over a field `F` is *superregular* (totally nonsingular) if every
square submatrix determined by embeddings `r : Fin s ↪ ρ` and `c : Fin s ↪ τ` is nonsingular. -/
def IsSuperregularMatrix (A : Matrix ρ τ F) : Prop :=
  ∀ (s : ℕ) (r : Fin s ↪ ρ) (c : Fin s ↪ τ), (A.submatrix r c).det ≠ 0

/-- Definitional unfolding of `IsSuperregularMatrix`. -/
theorem isSuperregularMatrix_def (A : Matrix ρ τ F) :
    IsSuperregularMatrix A = ∀ (s : ℕ) (r : Fin s ↪ ρ) (c : Fin s ↪ τ), (A.submatrix r c).det ≠ 0 :=
  (rfl)

/-- Equivalence unfolding `IsSuperregularMatrix`. -/
@[simp, grind =] theorem isSuperregularMatrix_iff {A : Matrix ρ τ F} :
    IsSuperregularMatrix A ↔ ∀ (s : ℕ) (r : Fin s ↪ ρ) (c : Fin s ↪ τ), (A.submatrix r c).det ≠ 0 :=
  Iff.rfl

private def pairEmbedding {α : Type*} {a b : α} (h : a ≠ b) : Fin 2 ↪ α :=
  ⟨![a, b], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h]⟩

/-- Order-`1` minor corollary: every entry of a superregular matrix is nonzero. -/
theorem IsSuperregularMatrix.entry_ne_zero {A : Matrix ρ τ F}
    (hA : IsSuperregularMatrix A) (i : ρ) (j : τ) : A i j ≠ 0 := by
  have h := hA 1 ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩; rwa [Matrix.det_fin_one] at h

/-- Order-`2` minor corollary: every `2 × 2` minor on distinct rows and columns is nonzero. -/
theorem IsSuperregularMatrix.two_minor_ne_zero {A : Matrix ρ τ F}
    (hA : IsSuperregularMatrix A) {i₁ i₂ : ρ} {j₁ j₂ : τ} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ ≠ 0 := by
  have h := hA 2 (pairEmbedding hi) (pairEmbedding hj); rwa [Matrix.det_fin_two] at h

/-- The transpose of a superregular matrix is superregular. -/
theorem IsSuperregularMatrix.transpose {A : Matrix ρ τ F} (hA : IsSuperregularMatrix A) :
    IsSuperregularMatrix Aᵀ := fun s r c ↦ by
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]; exact hA s c r

/-- Transpose invariance of `IsSuperregularMatrix`. -/
theorem isSuperregularMatrix_transpose_iff {A : Matrix ρ τ F} :
    IsSuperregularMatrix Aᵀ ↔ IsSuperregularMatrix A := ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Restricting rows and columns along embeddings preserves superregularity. -/
theorem IsSuperregularMatrix.submatrix {ρ' τ' : Type*} {A : Matrix ρ τ F}
    (hA : IsSuperregularMatrix A) (f : ρ' ↪ ρ) (g : τ' ↪ τ) :
    IsSuperregularMatrix (A.submatrix f g) := fun s r c ↦ by
  simpa [Matrix.submatrix_submatrix] using hA s (r.trans f) (c.trans g)

/-- Scaling rows and columns by nowhere-vanishing units preserves superregularity. -/
theorem IsSuperregularMatrix.scale_units {A : Matrix ρ τ F}
    (hA : IsSuperregularMatrix A) (u : ρ → Fˣ) (w : τ → Fˣ) :
    IsSuperregularMatrix (Matrix.of fun i j ↦ (u i : F) * (w j : F) * A i j) := fun s r c ↦ by
  have hsub : (Matrix.of fun i j ↦ (u i : F) * (w j : F) * A i j).submatrix r c =
      Matrix.diagonal (fun a ↦ (u (r a) : F)) * A.submatrix r c *
        Matrix.diagonal (fun b ↦ (w (c b) : F)) := by
    ext a b; simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_right_comm]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _) (hA s r c))
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _)

/-- `CodingTheory.IsSuperregularMatrix A` coincides with `Matrix.IsSuperregular A`. -/
theorem isSuperregularMatrix_iff_matrix_isSuperregular {A : Matrix ρ τ F} :
    IsSuperregularMatrix A ↔ A.IsSuperregular := by
  rw [isSuperregularMatrix_iff, Matrix.isSuperregular_iff_det_ne_zero]
  exact ⟨fun h s f g hf hg ↦ h s ⟨f, hf⟩ ⟨g, hg⟩, fun h s r c ↦ h s r c r.injective c.injective⟩

/-- **Unconditional superregularity criterion for systematic MDS codes**: `[1 | A]` generates an
MDS code iff `Nonempty ρ` and `IsSuperregularMatrix A`. -/
theorem isMDS_generatedBy_fromCols_one_iff [DecidableEq F]
    [Fintype ρ] [DecidableEq ρ] [Fintype τ] {A : Matrix ρ τ F} :
    IsMDS (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy ↔
      Nonempty ρ ∧ IsSuperregularMatrix A :=
  (Coding.isMDS_generatedBy_one_fromCols_iff A).trans
    (and_congr_right fun _ ↦ isSuperregularMatrix_iff_matrix_isSuperregular.symm)

/-- **Superregularity criterion for systematic MDS codes** (`[Nonempty ρ]`): `[1 | A]` generates an
MDS code iff `IsSuperregularMatrix A`. -/
theorem isMDS_generatedBy_fromCols_one_iff_nonempty [DecidableEq F]
    [Fintype ρ] [DecidableEq ρ] [Fintype τ] [Nonempty ρ] {A : Matrix ρ τ F} :
    IsMDS (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy ↔ IsSuperregularMatrix A := by
  simpa [‹Nonempty ρ›] using (isMDS_generatedBy_fromCols_one_iff (A := A))

end SuperregularMDS

/-! ### 3. Entrywise reciprocal matrices and rank-`2` vanishing of `3 × 3` minors -/

section ReciprocalMatrix

/-- Entrywise multiplicative inverse matrix `A.map (·⁻¹)`, whose `(i, j)`-entry is `(A i j)⁻¹`. -/
def reciprocalMatrix {F ρ τ : Type*} [Inv F] (A : Matrix ρ τ F) : Matrix ρ τ F := A.map (·⁻¹)

/-- Definitional unfolding of `reciprocalMatrix`. -/
theorem reciprocalMatrix_def {F ρ τ : Type*} [Inv F] (A : Matrix ρ τ F) :
    reciprocalMatrix A = A.map (·⁻¹) := (rfl)

/-- Entrywise evaluation of `reciprocalMatrix`. -/
@[simp, grind =] theorem reciprocalMatrix_apply {F ρ τ : Type*} [Inv F] (A : Matrix ρ τ F)
    (i : ρ) (j : τ) : reciprocalMatrix A i j = (A i j)⁻¹ := (rfl)

/-- `reciprocalMatrix` is involutive over any type with involutive inversion. -/
@[simp] theorem reciprocalMatrix_reciprocalMatrix {F ρ τ : Type*} [InvolutiveInv F]
    (A : Matrix ρ τ F) : reciprocalMatrix (reciprocalMatrix A) = A := by ext i j; simp

/-- `reciprocalMatrix` commutes with matrix transposition. -/
@[simp] theorem reciprocalMatrix_transpose {F ρ τ : Type*} [Inv F] (A : Matrix ρ τ F) :
    (reciprocalMatrix A)ᵀ = reciprocalMatrix Aᵀ := (rfl)

/-- `reciprocalMatrix` commutes with `Matrix.submatrix`. -/
theorem reciprocalMatrix_submatrix {F ρ τ ρ' τ' : Type*} [Inv F] (A : Matrix ρ τ F)
    (r : ρ' → ρ) (c : τ' → τ) :
    (reciprocalMatrix A).submatrix r c = reciprocalMatrix (A.submatrix r c) := (rfl)

/-- `reciprocalMatrix` commutes with negation over a division ring. -/
@[simp] theorem reciprocalMatrix_neg {F ρ τ : Type*} [DivisionRing F] (A : Matrix ρ τ F) :
    reciprocalMatrix (-A) = -reciprocalMatrix A := by ext i j; simp

/-- Exact `2 × 2` minor relation between `reciprocalMatrix A` and `A` when entries are nonzero. -/
theorem det_submatrix_reciprocalMatrix_fin_two {F ρ τ : Type*} [Field F] {A : Matrix ρ τ F}
    (r : Fin 2 → ρ) (c : Fin 2 → τ) (h00 : A (r 0) (c 0) ≠ 0) (h01 : A (r 0) (c 1) ≠ 0)
    (h10 : A (r 1) (c 0) ≠ 0) (h11 : A (r 1) (c 1) ≠ 0) :
    ((reciprocalMatrix A).submatrix r c).det = -(A.submatrix r c).det /
      (A (r 0) (c 0) * A (r 0) (c 1) * A (r 1) (c 0) * A (r 1) (c 1)) := by
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, reciprocalMatrix_apply]; field_simp; ring

/-- Every `2 × 2` minor of `reciprocalMatrix A` on distinct rows and columns is nonzero when `A`
is superregular. -/
theorem IsSuperregularMatrix.two_minor_reciprocalMatrix_ne_zero {F ρ τ : Type*} [Field F]
    {A : Matrix ρ τ F} (hA : IsSuperregularMatrix A) {i₁ i₂ : ρ} {j₁ j₂ : τ}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    ((reciprocalMatrix A).submatrix ![i₁, i₂] ![j₁, j₂]).det ≠ 0 := by
  rw [det_submatrix_reciprocalMatrix_fin_two ![i₁, i₂] ![j₁, j₂] (hA.entry_ne_zero i₁ j₁)
    (hA.entry_ne_zero i₁ j₂) (hA.entry_ne_zero i₂ j₁) (hA.entry_ne_zero i₂ j₂)]
  exact div_ne_zero (neg_ne_zero.mpr (by rw [Matrix.det_fin_two]; exact hA.two_minor_ne_zero hi hj))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hA.entry_ne_zero i₁ j₁)
      (hA.entry_ne_zero i₁ j₂)) (hA.entry_ne_zero i₂ j₁)) (hA.entry_ne_zero i₂ j₂))

private lemma det_mul_fin_two_eq_zero {R : Type*} [CommRing R]
    (P : Matrix (Fin 3) (Fin 2) R) (Q : Matrix (Fin 2) (Fin 3) R) : (P * Q).det = 0 := by
  simp only [Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]; ring

/-- Any matrix factoring through `Fin 2` as `B = P * Q` has vanishing `3 × 3` minors. -/
theorem det_submatrix_fin_three_eq_zero_of_mul_fin_two {R ρ τ : Type*} [CommRing R]
    {B : Matrix ρ τ R} (P : Matrix ρ (Fin 2) R) (Q : Matrix (Fin 2) τ R) (hB : B = P * Q)
    (r : Fin 3 → ρ) (c : Fin 3 → τ) : (B.submatrix r c).det = 0 := by
  rw [hB, ← Matrix.submatrix_mul_equiv P Q r (Equiv.refl (Fin 2)) c]
  exact det_mul_fin_two_eq_zero (P.submatrix r id) (Q.submatrix id c)

/-- Vanishing of `3 × 3` minors for all maps `Fin 3 → _` is equivalent to vanishing on injective
embeddings `Fin 3 ↪ _`. -/
theorem forall_submatrix_fin_three_det_eq_zero_iff_embedding {R ρ τ : Type*} [CommRing R]
    {B : Matrix ρ τ R} :
    (∀ (r : Fin 3 → ρ) (c : Fin 3 → τ), (B.submatrix r c).det = 0) ↔
      ∀ (r : Fin 3 ↪ ρ) (c : Fin 3 ↪ τ), (B.submatrix r c).det = 0 := by
  refine ⟨fun h r c ↦ h r c, fun h r c ↦ ?_⟩
  by_cases hr : Function.Injective r
  · by_cases hc : Function.Injective c
    · exact h ⟨r, hr⟩ ⟨c, hc⟩
    · simp only [Function.Injective, not_forall] at hc; obtain ⟨a, b, hab, hne⟩ := hc
      exact Matrix.det_zero_of_column_eq hne fun i ↦ by simp [hab]
  · simp only [Function.Injective, not_forall] at hr; obtain ⟨a, b, hab, hne⟩ := hr
    exact Matrix.det_zero_of_row_eq hne (funext fun j ↦ by simp [hab])

end ReciprocalMatrix

/-! ### 4. Generalized and projective Cauchy matrices and systematic GRS codes -/

section CauchyAndGRS

/-- Projective cross-difference on `Option F` (`none = ∞`, `some a = [a : 1]`), evaluating to
`a - b` on finite points, `-1` on `(some a, none)`, `1` on `(none, some b)`, and `0` at `(∞, ∞)`. -/
def projectiveCross {F : Type*} [Ring F] : Option F → Option F → F
  | some a, some b => a - b | some _, none => -1 | none, some _ => 1 | none, none => 0

/-- Definitional case split for `projectiveCross`. -/
theorem projectiveCross_def {F : Type*} [Ring F] (p q : Option F) :
    projectiveCross p q = match p, q with
      | some a, some b => a - b | some _, none => -1 | none, some _ => 1 | none, none => 0 := (rfl)

/-- `projectiveCross` on two finite points `some a` and `some b`. -/
@[simp, grind =] theorem projectiveCross_some_some {F : Type*} [Ring F] (a b : F) :
    projectiveCross (some a) (some b) = a - b := (rfl)

/-- `projectiveCross` at `(some a, none)`. -/
@[simp, grind =] theorem projectiveCross_some_none {F : Type*} [Ring F] (a : F) :
    projectiveCross (some a) none = -1 := (rfl)

/-- `projectiveCross` at `(none, some b)`. -/
@[simp, grind =] theorem projectiveCross_none_some {F : Type*} [Ring F] (b : F) :
    projectiveCross none (some b) = 1 := (rfl)

/-- `projectiveCross` at `(none, none)`. -/
@[simp, grind =] theorem projectiveCross_none_none {F : Type*} [Ring F] :
    projectiveCross (none : Option F) none = 0 := (rfl)

/-- `projectiveCross` is skew-symmetric under swapping its two `Option F` arguments. -/
theorem projectiveCross_swap {F : Type*} [Ring F] (p q : Option F) :
    projectiveCross p q = -projectiveCross q p := by cases p <;> cases q <;> simp

/-- Over any nontrivial ring, `projectiveCross p q = 0` iff `p = q`. -/
@[simp] theorem projectiveCross_eq_zero_iff {F : Type*} [Ring F] [Nontrivial F] {p q : Option F} :
    projectiveCross p q = 0 ↔ p = q := by cases p <;> cases q <;> simp [sub_eq_zero]

/-- Over any nontrivial ring, `projectiveCross p q ≠ 0` iff `p ≠ q`. -/
theorem projectiveCross_ne_zero_iff {F : Type*} [Ring F] [Nontrivial F] {p q : Option F} :
    projectiveCross p q ≠ 0 ↔ p ≠ q := not_congr projectiveCross_eq_zero_iff

private def homCoord {F : Type*} [Ring F] : Option F → Fin 2 → F
  | some a => ![a, 1] | none => ![1, 0]

private theorem projectiveCross_eq_homCoord {F : Type*} [Ring F] (p q : Option F) :
    projectiveCross p q = homCoord p 0 * homCoord q 1 - homCoord p 1 * homCoord q 0 := by
  cases p <;> cases q <;> simp [homCoord]

variable {F ρ τ : Type*} [Field F]

/-- Generalized Cauchy matrix over `F` with scalings `u : ρ → Fˣ`, `w : τ → Fˣ` and nodes
`x : ρ → F`, `y : τ → F`, with `(i, j)`-entry `(u i : F) * (w j : F) * (x i - y j)⁻¹`. -/
def generalizedCauchyMatrix (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → F) (y : τ → F) : Matrix ρ τ F :=
  Matrix.of fun i j ↦ (u i : F) * (w j : F) * (x i - y j)⁻¹

/-- Definitional unfolding of `generalizedCauchyMatrix`. -/
theorem generalizedCauchyMatrix_def (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → F) (y : τ → F) :
    generalizedCauchyMatrix u w x y =
      Matrix.of fun i j ↦ (u i : F) * (w j : F) * (x i - y j)⁻¹ := (rfl)

/-- Entrywise evaluation of `generalizedCauchyMatrix`. -/
@[simp, grind =] theorem generalizedCauchyMatrix_apply
    (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → F) (y : τ → F) (i : ρ) (j : τ) :
    generalizedCauchyMatrix u w x y i j = (u i : F) * (w j : F) * (x i - y j)⁻¹ := (rfl)

/-- `A : Matrix ρ τ F` is a *generalized Cauchy matrix* if `A = generalizedCauchyMatrix u w x y`
for unit scalings `u, w` and disjoint injective node families `x : ρ → F`, `y : τ → F`. -/
def IsGeneralizedCauchyMatrix (A : Matrix ρ τ F) : Prop :=
  ∃ (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → F) (y : τ → F),
    Function.Injective x ∧ Function.Injective y ∧
      (∀ i j, x i - y j ≠ 0) ∧ A = generalizedCauchyMatrix u w x y

/-- Definitional unfolding of `IsGeneralizedCauchyMatrix`. -/
theorem isGeneralizedCauchyMatrix_def (A : Matrix ρ τ F) :
    IsGeneralizedCauchyMatrix A = ∃ (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → F) (y : τ → F),
      Function.Injective x ∧ Function.Injective y ∧
        (∀ i j, x i - y j ≠ 0) ∧ A = generalizedCauchyMatrix u w x y := (rfl)

/-- Equivalence unfolding `IsGeneralizedCauchyMatrix`. -/
@[simp, grind =] theorem isGeneralizedCauchyMatrix_iff {A : Matrix ρ τ F} :
    IsGeneralizedCauchyMatrix A ↔ ∃ (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → F) (y : τ → F),
      Function.Injective x ∧ Function.Injective y ∧
        (∀ i j, x i - y j ≠ 0) ∧ A = generalizedCauchyMatrix u w x y := Iff.rfl

/-- Every generalized Cauchy matrix with injective disjoint node families is superregular. -/
theorem isSuperregularMatrix_generalizedCauchyMatrix (u : ρ → Fˣ) (w : τ → Fˣ) {x : ρ → F}
    {y : τ → F} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i j, x i - y j ≠ 0) : IsSuperregularMatrix (generalizedCauchyMatrix u w x y) :=
    fun s r c ↦ by
  have hsub : (generalizedCauchyMatrix u w x y).submatrix r c =
      Matrix.diagonal (fun a ↦ (u (r a) : F)) * Matrix.cauchySubMatrix (x ∘ r) (y ∘ c) *
        Matrix.diagonal (fun b ↦ (w (c b) : F)) := by
    ext a b; simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_right_comm]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _)
      (Matrix.det_cauchySubMatrix_ne_zero (fun a b ↦ hxy (r a) (c b))
        (hx.comp r.injective) (hy.comp c.injective)))
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _)

/-- Every matrix satisfying `IsGeneralizedCauchyMatrix` is superregular. -/
theorem IsGeneralizedCauchyMatrix.isSuperregularMatrix {A : Matrix ρ τ F}
    (hA : IsGeneralizedCauchyMatrix A) : IsSuperregularMatrix A := by
  rcases hA with ⟨u, w, x, y, hx, hy, hxy, rfl⟩
  exact isSuperregularMatrix_generalizedCauchyMatrix u w hx hy hxy

/-- Projective Cauchy matrix over `F` attached to unit scalings `u : ρ → Fˣ`, `w : τ → Fˣ` and
node maps `x : ρ → Option F`, `y : τ → Option F`, with `(i, j)`-entry
`(u i : F) * (w j : F) * (projectiveCross (x i) (y j))⁻¹`. -/
def projectiveCauchyMatrix (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → Option F) (y : τ → Option F) :
    Matrix ρ τ F :=
  Matrix.of fun i j ↦ (u i : F) * (w j : F) * (projectiveCross (x i) (y j))⁻¹

/-- Definitional unfolding of `projectiveCauchyMatrix`. -/
theorem projectiveCauchyMatrix_def (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → Option F) (y : τ → Option F) :
    projectiveCauchyMatrix u w x y =
      Matrix.of fun i j ↦ (u i : F) * (w j : F) * (projectiveCross (x i) (y j))⁻¹ := (rfl)

/-- Entrywise evaluation of `projectiveCauchyMatrix`. -/
@[simp, grind =] theorem projectiveCauchyMatrix_apply
    (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → Option F) (y : τ → Option F) (i : ρ) (j : τ) :
    projectiveCauchyMatrix u w x y i j =
      (u i : F) * (w j : F) * (projectiveCross (x i) (y j))⁻¹ := (rfl)

/-- Restricting `projectiveCauchyMatrix` to finite nodes recovers `generalizedCauchyMatrix`. -/
@[simp] theorem projectiveCauchyMatrix_some (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → F) (y : τ → F) :
    projectiveCauchyMatrix u w (some ∘ x) (some ∘ y) = generalizedCauchyMatrix u w x y := (rfl)

/-- `A : Matrix ρ τ F` is a *projective Cauchy matrix* if `A = projectiveCauchyMatrix u w x y` for
unit scalings `u, w` and jointly injective projective nodes `Sum.elim x y : ρ ⊕ τ → Option F`. -/
def IsProjectiveCauchyMatrix (A : Matrix ρ τ F) : Prop :=
  ∃ (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → Option F) (y : τ → Option F),
    Function.Injective (Sum.elim x y) ∧ A = projectiveCauchyMatrix u w x y

/-- Definitional unfolding of `IsProjectiveCauchyMatrix`. -/
theorem isProjectiveCauchyMatrix_def (A : Matrix ρ τ F) :
    IsProjectiveCauchyMatrix A = ∃ (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → Option F) (y : τ → Option F),
      Function.Injective (Sum.elim x y) ∧ A = projectiveCauchyMatrix u w x y := (rfl)

/-- Equivalence unfolding `IsProjectiveCauchyMatrix`. -/
@[simp, grind =] theorem isProjectiveCauchyMatrix_iff {A : Matrix ρ τ F} :
    IsProjectiveCauchyMatrix A ↔ ∃ (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → Option F) (y : τ → Option F),
      Function.Injective (Sum.elim x y) ∧ A = projectiveCauchyMatrix u w x y := Iff.rfl

private theorem injective_sumElim_iff {α : Type*} {x : ρ → α} {y : τ → α} :
    Function.Injective (Sum.elim x y) ↔
      Function.Injective x ∧ Function.Injective y ∧ ∀ i j, x i ≠ y j := by
  refine ⟨fun h ↦ ⟨h.comp Sum.inl_injective, h.comp Sum.inr_injective,
    fun i j hij ↦ Sum.inl_ne_inr (h (by simpa using hij))⟩, ?_⟩
  rintro ⟨hx, hy, hxy⟩ (i₁ | j₁) (i₂ | j₂) h
  · exact congrArg Sum.inl (hx h)
  · exact False.elim (hxy i₁ j₂ h)
  · exact False.elim (hxy i₂ j₁ h.symm)
  · exact congrArg Sum.inr (hy h)

private lemma eq_some_getD {p : Option F} (hp : p ≠ none) : p = some (p.getD 0) := by
  cases p with | none => exact False.elim (hp rfl) | some _ => rfl

/-- Every generalized Cauchy matrix is a projective Cauchy matrix via `some : F → Option F`. -/
theorem IsGeneralizedCauchyMatrix.isProjectiveCauchyMatrix {A : Matrix ρ τ F}
    (hA : IsGeneralizedCauchyMatrix A) : IsProjectiveCauchyMatrix A := by
  rcases hA with ⟨u, w, x, y, hx, hy, hxy, rfl⟩
  exact ⟨u, w, some ∘ x, some ∘ y, injective_sumElim_iff.mpr ⟨(Option.some_injective F).comp hx,
    (Option.some_injective F).comp hy,
    fun i j h ↦ hxy i j (sub_eq_zero.mpr (Option.some_injective F h))⟩,
    (projectiveCauchyMatrix_some u w x y).symm⟩

private theorem det_projectiveCross_inv_col_none_ne_zero {s : ℕ}
    {a : Fin s → F} {y : Fin s → Option F} (ha : Function.Injective a)
    (hy : Function.Injective y) (hay : ∀ i j, some (a i) ≠ y j) (j₀ : Fin s) (hj₀ : y j₀ = none) :
    (Matrix.of fun i j ↦ (projectiveCross (some (a i)) (y j))⁻¹).det ≠ 0 := by
  cases s with
  | zero => exact Fin.elim0 j₀
  | succ m =>
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j₀; let y' := y ∘ σ
    have hy'0 : y' 0 = none := by simp [y', σ, hj₀]
    have hy'_inj : Function.Injective y' := hy.comp σ.injective
    let b : Fin m → F := fun q ↦ (y' q.succ).getD 0
    have hy'_succ : ∀ q : Fin m, y' q.succ = some (b q) := fun q ↦
      eq_some_getD fun hq ↦ Fin.succ_ne_zero q (hy'_inj (hq.trans hy'0.symm))
    have hb_inj : Function.Injective b := fun q₁ q₂ hq ↦
      Fin.succ_injective _ (hy'_inj (by rw [hy'_succ, hy'_succ, hq]))
    have hab : ∀ (i : Fin (m + 1)) (q : Fin m), a i - b q ≠ 0 := fun i q h ↦
      hay i (σ q.succ) (by rw [show y (σ q.succ) = y' q.succ from rfl, hy'_succ, sub_eq_zero.mp h])
    let M := Matrix.of fun (i j : Fin (m + 1)) ↦ (projectiveCross (some (a i)) (y' j))⁻¹
    suffices hM_ne : M.det ≠ 0 by
      intro hdet
      rw [show M = (Matrix.of fun i j ↦ (projectiveCross (some (a i)) (y j))⁻¹).submatrix id σ
        from rfl, Matrix.det_permute' σ] at hM_ne; exact hM_ne (by simp [hdet])
    let L := Matrix.of fun (i k : Fin (m + 1)) ↦ if i = k then (1 : F) else if k = 0 then -1 else 0
    have hL_tri : L.IsLowerTriangular := fun i k hik ↦ by
      have hne : i ≠ k := ne_of_lt hik; have hk0 : k ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hik)
      simp only [L, Matrix.of_apply, hne, hk0, ↓reduceIte]
    have hL_det : L.det = 1 := by rw [Matrix.det_of_isLowerTriangular L hL_tri]; simp [L]
    let B := L * M
    have hB00 : B 0 0 = -1 := by
      simp only [B, Matrix.mul_apply]
      rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [L, hk, hk.symm]) (by simp)]
      simp [L, M, hy'0]
    have hB_succ_zero : ∀ p : Fin m, B p.succ 0 = 0 := fun p ↦ by
      simp only [B, Matrix.mul_apply]; rw [Fin.sum_univ_succ, Finset.sum_eq_single p
        (fun k _ hk ↦ by simp [L, Fin.succ_ne_zero, hk.symm]) (by simp)]
      simp [L, M, hy'0, Fin.succ_ne_zero]
    have hB_succ_succ : B.submatrix Fin.succ Fin.succ =
        Matrix.diagonal (fun p ↦ -(a p.succ - a 0)) * Matrix.cauchySubMatrix (a ∘ Fin.succ) b *
          Matrix.diagonal (fun q ↦ (a 0 - b q)⁻¹) := by
      ext p q; have hrhs : (Matrix.diagonal (fun p : Fin m ↦ -(a p.succ - a 0)) *
          Matrix.cauchySubMatrix (a ∘ Fin.succ) b *
          Matrix.diagonal (fun q : Fin m ↦ (a 0 - b q)⁻¹)) p q =
          -(a p.succ - a 0) * (a p.succ - b q)⁻¹ * (a 0 - b q)⁻¹ := by
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hrhs, Matrix.submatrix_apply]; simp only [B, Matrix.mul_apply]
      rw [Fin.sum_univ_succ, Finset.sum_eq_single p
        (fun k _ hk ↦ by simp [L, Fin.succ_ne_zero, hk.symm]) (by simp)]
      simp only [L, M, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, hy'_succ,
        projectiveCross_some_some, one_mul, neg_one_mul]
      have := hab 0 q; have := hab p.succ q; field_simp; ring
    have hdet_col0 : B.det = -((B.submatrix Fin.succ Fin.succ).det) := by
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
      · simp [hB00, Fin.succAbove_zero]
      · intro i _ hi; obtain ⟨p, rfl⟩ := Fin.eq_succ_of_ne_zero hi; simp [hB_succ_zero p]
      · simp
    rw [show M.det = B.det by simp [B, Matrix.det_mul, hL_det], hdet_col0, hB_succ_succ,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun p _ ↦ neg_ne_zero.mpr (sub_ne_zero.mpr fun h ↦
          Fin.succ_ne_zero p (ha h)))
        (Matrix.det_cauchySubMatrix_ne_zero (fun p q ↦ hab p.succ q)
          (ha.comp (Fin.succ_injective _)) hb_inj))
      (Finset.prod_ne_zero_iff.mpr fun q _ ↦ inv_ne_zero (hab 0 q)))

/-- Every projective Cauchy matrix with jointly injective `Option F` nodes is superregular. -/
theorem isSuperregularMatrix_projectiveCauchyMatrix (u : ρ → Fˣ) (w : τ → Fˣ)
    {x : ρ → Option F} {y : τ → Option F} (hxy : Function.Injective (Sum.elim x y)) :
    IsSuperregularMatrix (projectiveCauchyMatrix u w x y) := by
  obtain ⟨hx, hy, hdisj⟩ := injective_sumElim_iff.mp hxy; intro s r c
  let x' : Fin s → Option F := x ∘ r; let y' : Fin s → Option F := y ∘ c
  have hx' : Function.Injective x' := hx.comp r.injective
  have hy' : Function.Injective y' := hy.comp c.injective
  have hdisj' : ∀ a b, x' a ≠ y' b := fun a b ↦ hdisj (r a) (c b)
  have hsub : (projectiveCauchyMatrix u w x y).submatrix r c =
      Matrix.diagonal (fun a ↦ (u (r a) : F)) *
        (Matrix.of fun a b ↦ (projectiveCross (x' a) (y' b))⁻¹) *
        Matrix.diagonal (fun b ↦ (w (c b) : F)) := by
    ext a b; simp [x', y', Matrix.diagonal_mul, Matrix.mul_diagonal, mul_right_comm]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _) ?_)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _)
  by_cases hx_none : ∃ a₀ : Fin s, x' a₀ = none
  · obtain ⟨a₀, ha₀⟩ := hx_none; let b_fin : Fin s → F := fun b ↦ (y' b).getD 0
    have hy_eq : ∀ b, y' b = some (b_fin b) := fun b ↦
      eq_some_getD fun hb ↦ hdisj' a₀ b (ha₀.trans hb.symm)
    have htr : (Matrix.of fun a b ↦ (projectiveCross (x' a) (y' b))⁻¹)ᵀ =
        -(Matrix.of fun b a ↦ (projectiveCross (some (b_fin b)) (x' a))⁻¹) := by
      ext b a; rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.of_apply,
        ← hy_eq b, projectiveCross_swap (x' a) (y' b), inv_neg]
    rw [← Matrix.det_transpose, htr, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (det_projectiveCross_inv_col_none_ne_zero (fun b₁ b₂ hb ↦ hy' (by rw [hy_eq, hy_eq, hb]))
        hx' (fun b a h ↦ hdisj' a b (by rw [hy_eq b, ← h])) a₀ ha₀)
  · push Not at hx_none; let a_fin : Fin s → F := fun a ↦ (x' a).getD 0
    have hx_eq : ∀ a, x' a = some (a_fin a) := fun a ↦ eq_some_getD (hx_none a)
    have ha_inj : Function.Injective a_fin := fun a₁ a₂ ha ↦ hx' (by rw [hx_eq, hx_eq, ha])
    rw [show (Matrix.of fun a b ↦ (projectiveCross (x' a) (y' b))⁻¹) =
      Matrix.of fun a b ↦ (projectiveCross (some (a_fin a)) (y' b))⁻¹ by
        ext a b; rw [Matrix.of_apply, Matrix.of_apply, hx_eq a]]
    by_cases hy_none : ∃ b₀ : Fin s, y' b₀ = none
    · obtain ⟨b₀, hb₀⟩ := hy_none; exact det_projectiveCross_inv_col_none_ne_zero ha_inj hy'
        (fun a b h ↦ hdisj' a b (by rw [hx_eq a, h])) b₀ hb₀
    · push Not at hy_none; let b_fin : Fin s → F := fun b ↦ (y' b).getD 0
      have hy_eq : ∀ b, y' b = some (b_fin b) := fun b ↦ eq_some_getD (hy_none b)
      rw [show (Matrix.of fun a b ↦ (projectiveCross (some (a_fin a)) (y' b))⁻¹) =
        Matrix.cauchySubMatrix a_fin b_fin by ext a b; simp [hy_eq b]]
      exact Matrix.det_cauchySubMatrix_ne_zero
        (fun a b h ↦ hdisj' a b (by rw [hx_eq a, hy_eq b, sub_eq_zero.mp h]))
        ha_inj (fun b₁ b₂ hb ↦ hy' (by rw [hy_eq, hy_eq, hb]))

/-- Every matrix satisfying `IsProjectiveCauchyMatrix` is superregular. -/
theorem IsProjectiveCauchyMatrix.isSuperregularMatrix {A : Matrix ρ τ F}
    (hA : IsProjectiveCauchyMatrix A) : IsSuperregularMatrix A := by
  rcases hA with ⟨u, w, x, y, hxy, rfl⟩; exact isSuperregularMatrix_projectiveCauchyMatrix u w hxy

private lemma reciprocalMatrix_projectiveCauchyMatrix_factors_fin_two
    (u : ρ → Fˣ) (w : τ → Fˣ) (x : ρ → Option F) (y : τ → Option F) :
    ∃ (P : Matrix ρ (Fin 2) F) (Q : Matrix (Fin 2) τ F),
      reciprocalMatrix (projectiveCauchyMatrix u w x y) = P * Q := by
  refine ⟨Matrix.of fun i ↦ ![(↑(u i)⁻¹ : F) * homCoord (x i) 0,
      -(↑(u i)⁻¹ : F) * homCoord (x i) 1],
    Matrix.of fun t j ↦ ![(↑(w j)⁻¹ : F) * homCoord (y j) 1,
      (↑(w j)⁻¹ : F) * homCoord (y j) 0] t, ?_⟩; ext i j
  simp only [reciprocalMatrix_apply, projectiveCauchyMatrix_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, projectiveCross_eq_homCoord,
    show ((u i : F))⁻¹ = (↑(u i)⁻¹ : F) by simp, show ((w j : F))⁻¹ = (↑(w j)⁻¹ : F) by simp]; ring

/-- Every `3 × 3` minor of `reciprocalMatrix A` vanishes when `IsProjectiveCauchyMatrix A`. -/
theorem IsProjectiveCauchyMatrix.det_submatrix_reciprocalMatrix_fin_three_eq_zero
    {A : Matrix ρ τ F} (hA : IsProjectiveCauchyMatrix A) (r : Fin 3 → ρ) (c : Fin 3 → τ) :
    ((reciprocalMatrix A).submatrix r c).det = 0 := by
  rcases hA with ⟨u, w, x, y, _, rfl⟩
  obtain ⟨P, Q, hPQ⟩ := reciprocalMatrix_projectiveCauchyMatrix_factors_fin_two u w x y
  exact det_submatrix_fin_three_eq_zero_of_mul_fin_two P Q hPQ r c

/-- Every `3 × 3` minor of `reciprocalMatrix A` vanishes when `IsGeneralizedCauchyMatrix A`. -/
theorem IsGeneralizedCauchyMatrix.det_submatrix_reciprocalMatrix_fin_three_eq_zero
    {A : Matrix ρ τ F} (hA : IsGeneralizedCauchyMatrix A) (r : Fin 3 → ρ) (c : Fin 3 → τ) :
    ((reciprocalMatrix A).submatrix r c).det = 0 :=
  hA.isProjectiveCauchyMatrix.det_submatrix_reciprocalMatrix_fin_three_eq_zero r c

private lemma fromCols_one_apply_of_extGrsCode [Fintype ρ] [DecidableEq ρ]
    {α : ρ ⊕ τ → Option F} {v : ρ ⊕ τ → Fˣ} {A : Matrix ρ τ F}
    (hC : (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy = extGrsCode α v (Fintype.card ρ))
    {i : ρ} {P : F[X]} (hP : P ∈ Polynomial.degreeLT F (Fintype.card ρ))
    (hinl : ∀ r : ρ, (v (Sum.inl r) : F) * extPolyEval (α (Sum.inl r)) (Fintype.card ρ) P =
      if r = i then 1 else 0) (j : τ) :
    A i j = (v (Sum.inr j) : F) * extPolyEval (α (Sum.inr j)) (Fintype.card ρ) P := by
  have hmem : extGrsEvalLinearMap α v (Fintype.card ρ) ⟨P, hP⟩ ∈
      (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy := by
    rw [hC, extGrsCode_def]; exact LinearMap.mem_range_self _ _
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hmem
  have ha_eq : ∀ r : ρ, a r = if r = i then 1 else 0 := fun r ↦ by
    have hr := congrFun ha (Sum.inl r)
    simp only [Matrix.vecMul_fromCols, Sum.elim_inl, Matrix.vecMul_one,
      extGrsEvalLinearMap_apply] at hr; exact hr.trans (hinl r)
  have hj := congrFun ha (Sum.inr j); rw [Matrix.vecMul_fromCols, Sum.elim_inr] at hj
  simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, extGrsEvalLinearMap_apply] at hj
  rw [Finset.sum_eq_single i (fun r _ hri ↦ by simp [ha_eq r, hri]) (by simp)] at hj
  simpa [ha_eq i] using hj

private lemma smul_basis_degree_lt {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι → F}
    (hx : Set.InjOn x s) {i : ι} (hi : i ∈ s) (c : F) :
    (c • Lagrange.basis s x i).degree < ↑s.card :=
  (Polynomial.degree_smul_le _ _).trans_lt (by
    rw [Lagrange.degree_basis hx hi]
    exact Nat.cast_lt.mpr (Nat.sub_lt (Finset.card_pos.mpr ⟨i, hi⟩) Nat.one_pos))

private lemma smul_basis_mem_degreeLT {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → F}
    (hx : Function.Injective x) (i : ι) (c : F) :
    c • Lagrange.basis Finset.univ x i ∈ Polynomial.degreeLT F (Fintype.card ι) := by
  rw [Polynomial.mem_degreeLT, ← Finset.card_univ]
  exact smul_basis_degree_lt hx.injOn (Finset.mem_univ i) c

private lemma mul_eval_inv_smul_basis {ι : Type*} [DecidableEq ι] {s : Finset ι} {x : ι → F}
    (hx : Set.InjOn x s) (i r : ι) (hr : r ∈ s) (u : ι → Fˣ) :
    (u r : F) * ((↑(u i)⁻¹ : F) • Lagrange.basis s x i).eval (x r) = if r = i then 1 else 0 := by
  rw [Polynomial.eval_smul, smul_eq_mul]; rcases eq_or_ne r i with rfl | hri
  · rw [Lagrange.eval_basis_self hx hr]; simp
  · rw [Lagrange.eval_basis_of_ne hri.symm hr]; simp [hri]

/-- **Explicit Lagrange formula for systematic GRS parity blocks**: if `[1 | A]` generates
`grsCode α v (Fintype.card ρ)` with `α` injective, then `A` is explicitly a generalized Cauchy
matrix on `α ∘ Sum.inl` and `α ∘ Sum.inr`. -/
theorem grs_systematic_parity_eq_generalizedCauchyMatrix
    [Fintype ρ] [DecidableEq ρ] {α : ρ ⊕ τ → F}
    (hα : Function.Injective α) (v : ρ ⊕ τ → Fˣ) {A : Matrix ρ τ F}
    (hC : (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy = grsCode α v (Fintype.card ρ)) :
    let hx : Function.Injective (α ∘ Sum.inl) := hα.comp Sum.inl_injective
    let hxy : ∀ (r : ρ) (j : τ), α (Sum.inr j) - α (Sum.inl r) ≠ 0 :=
      fun _ _ ↦ sub_ne_zero.mpr (hα.ne Sum.inl_ne_inr.symm)
    A = generalizedCauchyMatrix (fun i ↦ (v (Sum.inl i))⁻¹ * grsNodalUnit hx i)
      (fun j ↦ -(v (Sum.inr j) * Units.mk0 (∏ r : ρ, (α (Sum.inr j) - α (Sum.inl r)))
        (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hxy r j))) (α ∘ Sum.inl) (α ∘ Sum.inr) := by
  intro hx hxy
  have hC_ext : (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy =
      extGrsCode (some ∘ α) v (Fintype.card ρ) := by rwa [extGrsCode_some]
  refine Matrix.ext fun i j ↦ ?_
  have hinl : ∀ r : ρ, (v (Sum.inl r) : F) * extPolyEval (some (α (Sum.inl r))) (Fintype.card ρ)
      ((↑(v (Sum.inl i))⁻¹ : F) • Lagrange.basis Finset.univ (α ∘ Sum.inl) i) =
      if r = i then 1 else 0 := fun r ↦ by
    rw [extPolyEval_some]
    exact mul_eval_inv_smul_basis hx.injOn i r (Finset.mem_univ r) (v ∘ Sum.inl)
  have hij := fromCols_one_apply_of_extGrsCode hC_ext (smul_basis_mem_degreeLT hx i _) hinl j
  simp only [Function.comp_apply, extPolyEval_some, Polynomial.eval_smul, smul_eq_mul] at hij
  rw [hij, Lagrange.eval_basis_not_at_node (Finset.mem_univ i)
    (sub_ne_zero.mp (hxy i j)), Lagrange.eval_nodal, generalizedCauchyMatrix_apply]
  simp only [Units.val_neg, Units.val_mul, Units.val_mk0, coe_grsNodalUnit_eq_nodalWeight,
    Function.comp_apply]
  rw [show (α (Sum.inr j) - α (Sum.inl i))⁻¹ = -(α (Sum.inl i) - α (Sum.inr j))⁻¹ by
    rw [← neg_sub (α (Sum.inl i)) (α (Sum.inr j)), inv_neg]]; ring

/-- **Explicit GRS presentation for systematic generalized Cauchy codes**: every generalized
Cauchy parity block `generalizedCauchyMatrix u w x y` generates an explicit `grsCode`. -/
theorem generatedBy_fromCols_one_generalizedCauchyMatrix_eq_grsCode
    [Fintype ρ] [DecidableEq ρ] [Finite τ] (u : ρ → Fˣ) (w : τ → Fˣ) {x : ρ → F} {y : τ → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i - y j ≠ 0) :
    let α : ρ ⊕ τ → F := Sum.elim x y
    let v : ρ ⊕ τ → Fˣ := Sum.elim (fun i ↦ (u i)⁻¹ * grsNodalUnit hx i)
      (fun j ↦ -(w j * (Units.mk0 (∏ r : ρ, (y j - x r))
        (Finset.prod_ne_zero_iff.mpr fun r _ ↦ sub_ne_zero.mpr
          (fun h ↦ hxy r j (sub_eq_zero.mpr h.symm))))⁻¹))
    Function.Injective α ∧
      (Matrix.fromCols (1 : Matrix ρ ρ F) (generalizedCauchyMatrix u w x y)).generatedBy =
        grsCode α v (Fintype.card ρ) := by
  intro α v; cases nonempty_fintype τ
  have hα : Function.Injective α := injective_sumElim_iff.mpr
    ⟨hx, hy, fun i j h ↦ hxy i j (sub_eq_zero.mpr h)⟩
  refine ⟨hα, ?_⟩; by_cases hρ : Nonempty ρ
  · refine Submodule.eq_of_le_of_finrank_eq (Matrix.generatedBy_le_iff.mpr fun i ↦ ?_)
      (by rw [finrank_generatedBy_fromCols_one, finrank_grsCode hα v (by simp)])
    let L : F[X] := (↑(v (Sum.inl i))⁻¹ : F) • Lagrange.basis Finset.univ x i
    refine mem_grsCode.mpr ⟨L, smul_basis_mem_degreeLT hx i _, fun p ↦ ?_⟩; cases p with
    | inl r =>
      simp only [α, Sum.elim_inl, Matrix.row_apply, Matrix.fromCols_apply_inl, Matrix.one_apply]
      exact (mul_eval_inv_smul_basis hx.injOn i r (Finset.mem_univ r) (v ∘ Sum.inl)).trans
        (if_congr eq_comm rfl rfl)
    | inr j =>
      simp only [L, Polynomial.eval_smul, smul_eq_mul, α, Sum.elim_inr, Matrix.row_apply,
        Matrix.fromCols_apply_inr, generalizedCauchyMatrix_apply]
      rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ i)
        (fun h ↦ hxy i j (sub_eq_zero.mpr h.symm)), Lagrange.eval_nodal]
      have hv_inl : (↑(v (Sum.inl i))⁻¹ : F) =
          (u i : F) * (Lagrange.nodalWeight Finset.univ x i)⁻¹ := by
        simp [v, _root_.mul_inv_rev, mul_comm, coe_grsNodalUnit_eq_nodalWeight]
      have hv_inr : (v (Sum.inr j) : F) = -(w j : F) * (∏ r : ρ, (y j - x r))⁻¹ := by
        simp [v, neg_mul]
      have := Finset.prod_ne_zero_iff.mpr fun r (_ : r ∈ Finset.univ) ↦
        sub_ne_zero.mpr fun h ↦ hxy r j (sub_eq_zero.mpr h.symm)
      have : Lagrange.nodalWeight Finset.univ x i ≠ 0 := by
        rw [← coe_grsNodalUnit_eq_nodalWeight hx i]; exact Units.ne_zero _
      have := sub_ne_zero.mpr fun h : y j = x i ↦ hxy i j (sub_eq_zero.mpr h.symm)
      have := hxy i j; rw [hv_inl, hv_inr]; field_simp; ring
  · have : IsEmpty ρ := not_nonempty_iff.mp hρ
    rw [Fintype.card_eq_zero, grsCode_zero, generatedBy_eq_bot_of_isEmpty _]

/-- **Roth–Seroussi GRS Cauchy characterization**: `[1 | A]` generates `grsCode α v |ρ|` (`α`
injective) iff `IsGeneralizedCauchyMatrix A`. -/
theorem exists_grsCode_eq_generatedBy_fromCols_one_iff
    [Fintype ρ] [DecidableEq ρ] [Finite τ] {A : Matrix ρ τ F} :
    (∃ (α : ρ ⊕ τ → F) (v : ρ ⊕ τ → Fˣ), Function.Injective α ∧
      (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy = grsCode α v (Fintype.card ρ)) ↔
      IsGeneralizedCauchyMatrix A :=
  ⟨fun ⟨α, v, hα, hC⟩ ↦ ⟨_, _, α ∘ Sum.inl, α ∘ Sum.inr, hα.comp Sum.inl_injective,
    hα.comp Sum.inr_injective, fun _ _ ↦ sub_ne_zero.mpr (hα.ne Sum.inl_ne_inr),
    grs_systematic_parity_eq_generalizedCauchyMatrix hα v hC⟩,
    fun ⟨u, w, _, _, hx, hy, hxy, hA⟩ ↦ by
      subst hA
      obtain ⟨hα, hC⟩ := generatedBy_fromCols_one_generalizedCauchyMatrix_eq_grsCode u w hx hy hxy
      exact ⟨_, _, hα, hC⟩⟩

/-- Any linear code monomially equivalent to `grsCode β w k` (`β` injective) equals `grsCode α v k`
for an injective locus `α`. -/
theorem eq_grsCode_of_isMonomialEquivalent_grsCode {ι κ : Type*}
    {C : LinearCode F ι} {β : κ → F} (hβ : Function.Injective β) (w : κ → Fˣ) {k : ℕ}
    (h : IsMonomialEquivalent C (grsCode β w k)) :
    ∃ (α : ι → F) (v : ι → Fˣ), Function.Injective α ∧ C = grsCode α v k := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h.symm
  refine ⟨β ∘ e.symm, fun i ↦ u (e.symm i) * w (e.symm i), hβ.comp e.symm.injective, ?_⟩
  ext x; rw [Submodule.mem_map_equiv, mem_grsCode, mem_grsCode]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ⟨fun hf i ↦ ?_, fun hf p ↦ ?_⟩
  · have hp := hf (e.symm i); rw [monomialEquiv_symm_apply, e.apply_symm_apply] at hp
    rw [Function.comp_apply, Units.val_mul, mul_assoc, hp, ← mul_assoc, Units.mul_inv, one_mul]
  · have hi := hf (e p); rw [monomialEquiv_symm_apply]
    simp only [Function.comp_apply, e.symm_apply_apply, Units.val_mul] at hi
    rw [← hi, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]

/-- `(Matrix.fromCols 1 A).generatedBy` is monomially equivalent to `reedSolomonCode α |ρ|` (`α`
injective) iff `IsGeneralizedCauchyMatrix A`. -/
theorem exists_reedSolomonCode_monomialEquivalent_fromCols_one_iff
    [Fintype ρ] [DecidableEq ρ] [Finite τ] {A : Matrix ρ τ F} :
    (∃ α : ρ ⊕ τ → F, Function.Injective α ∧
      IsMonomialEquivalent (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy
        (reedSolomonCode α (Fintype.card ρ))) ↔ IsGeneralizedCauchyMatrix A := by
  rw [← exists_grsCode_eq_generatedBy_fromCols_one_iff]
  refine ⟨fun ⟨β, hβ, hmon⟩ ↦ eq_grsCode_of_isMonomialEquivalent_grsCode hβ 1
    (by rwa [reedSolomonCode_def] at hmon), fun ⟨α, v, hα, hC⟩ ↦
      ⟨α, hα, hC ▸ isMonomialEquivalent_grsCode_reedSolomonCode α v (Fintype.card ρ)⟩⟩

/-- For any systematic GRS code, every `3 × 3` minor of `reciprocalMatrix A` vanishes. -/
theorem det_submatrix_reciprocalMatrix_eq_zero_of_generatedBy_eq_grsCode
    [Fintype ρ] [DecidableEq ρ] [Finite τ] {α : ρ ⊕ τ → F} (hα : Function.Injective α)
    (v : ρ ⊕ τ → Fˣ) {A : Matrix ρ τ F}
    (hC : (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy = grsCode α v (Fintype.card ρ))
    (r : Fin 3 → ρ) (c : Fin 3 → τ) : ((reciprocalMatrix A).submatrix r c).det = 0 :=
  (exists_grsCode_eq_generatedBy_fromCols_one_iff.mp ⟨α, v, hα, hC⟩)
    |>.det_submatrix_reciprocalMatrix_fin_three_eq_zero r c

private lemma coeff_lagrange_basis_top {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {x : ι → F} (hx : Set.InjOn x s) {i : ι} (hi : i ∈ s) :
    (Lagrange.basis s x i).coeff (s.card - 1) = Lagrange.nodalWeight s x i := by
  rw [Lagrange.coeff_eq_sum hx (by simpa using smul_basis_degree_lt hx hi (1 : F)),
    Finset.sum_eq_single i (fun r hrs hri ↦ by
      rw [Lagrange.eval_basis_of_ne hri.symm hrs, zero_div]) (fun his ↦ False.elim (his hi)),
    Lagrange.eval_basis_self hx hi, one_div, Lagrange.nodalWeight, Finset.prod_inv_distrib]

/-- **Projective Cauchy parity theorem for systematic extended GRS codes**: if `[1 | A]` generates
`extGrsCode α v |ρ|` (`α` injective, `[Nonempty ρ]`), then `IsProjectiveCauchyMatrix A`. -/
theorem isProjectiveCauchyMatrix_of_generatedBy_fromCols_one_eq_extGrsCode
    [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] {α : ρ ⊕ τ → Option F} (hα : Function.Injective α)
    (v : ρ ⊕ τ → Fˣ) {A : Matrix ρ τ F}
    (hC : (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy = extGrsCode α v (Fintype.card ρ)) :
    IsProjectiveCauchyMatrix A := by
  let x : ρ → Option F := α ∘ Sum.inl; let y : τ → Option F := α ∘ Sum.inr
  have hxy_inj : Function.Injective (Sum.elim x y) := by
    rwa [show Sum.elim x y = α by ext p; cases p <;> rfl]
  obtain ⟨hx_inj, _, hdisj⟩ := injective_sumElim_iff.mp hxy_inj
  by_cases hx_none : ∃ i₀ : ρ, x i₀ = none
  · obtain ⟨i₀, hi₀⟩ := hx_none; let s : Finset ρ := Finset.univ.erase i₀
    let x₀ : ρ → F := fun r ↦ (x r).getD 0; let y₀ : τ → F := fun j ↦ (y j).getD 0
    have hy_eq : ∀ j : τ, y j = some (y₀ j) := fun j ↦
      eq_some_getD fun hj ↦ hdisj i₀ j (hi₀.trans hj.symm)
    have hx_eq : ∀ r ∈ s, x r = some (x₀ r) := fun r hr ↦
      eq_some_getD fun hxr ↦ (Finset.mem_erase.mp hr).1 (hx_inj (hxr.trans hi₀.symm))
    have hx₀_inj : Set.InjOn x₀ s := fun r₁ hr₁ r₂ hr₂ h ↦
      hx_inj (by rw [hx_eq r₁ hr₁, hx_eq r₂ hr₂, h])
    have hyx_ne : ∀ (j : τ) (r : ρ), r ∈ s → y₀ j - x₀ r ≠ 0 := fun j r hr h ↦
      hdisj r j (by rw [hx_eq r hr, hy_eq j, sub_eq_zero.mp h])
    have hs_card : s.card = Fintype.card ρ - 1 := by simp [s, Finset.card_erase_of_mem]
    have hnw_ne : ∀ i ∈ s, Lagrange.nodalWeight s x₀ i ≠ 0 := fun i hi ↦
      Finset.prod_ne_zero_iff.mpr fun r hr ↦ inv_ne_zero (sub_ne_zero.mpr fun h ↦
        (Finset.mem_erase.mp hr).1 (hx₀_inj (Finset.erase_subset i s hr) hi h.symm))
    let u : ρ → Fˣ := fun i ↦ if hi : i = i₀ then (v (Sum.inl i₀))⁻¹
      else -((v (Sum.inl i))⁻¹ * Units.mk0 (Lagrange.nodalWeight s x₀ i)
        (hnw_ne i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)))
    let w : τ → Fˣ := fun j ↦ v (Sum.inr j) *
      Units.mk0 (∏ r ∈ s, (y₀ j - x₀ r)) (Finset.prod_ne_zero_iff.mpr fun r hr ↦ hyx_ne j r hr)
    refine ⟨u, w, x, y, hxy_inj, Matrix.ext fun i j ↦ ?_⟩
    rw [projectiveCauchyMatrix_apply]; rcases eq_or_ne i₀ i with rfl | hi'
    · let P : F[X] := (↑(v (Sum.inl i₀))⁻¹ : F) • Lagrange.nodal s x₀
      have hmon : (Lagrange.nodal s x₀).Monic :=
        Polynomial.monic_prod_of_monic s _ fun r _ ↦ Polynomial.monic_X_sub_C (x₀ r)
      have hnd : (Lagrange.nodal s x₀).natDegree = Fintype.card ρ - 1 := by
        rw [Lagrange.natDegree_nodal, hs_card]
      have hP_mem : P ∈ Polynomial.degreeLT F (Fintype.card ρ) := Polynomial.mem_degreeLT.mpr
        ((Polynomial.degree_smul_le _ _).trans_lt (by
          rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hnd]
          exact Nat.cast_lt.mpr (Nat.sub_lt Fintype.card_pos Nat.one_pos)))
      have hinl : ∀ r : ρ, (v (Sum.inl r) : F) *
          extPolyEval (x r) (Fintype.card ρ) P = if r = i₀ then 1 else 0 := fun r ↦ by
        rcases eq_or_ne i₀ r with rfl | hr'
        · rw [hi₀, extPolyEval_none, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
            show (Lagrange.nodal s x₀).coeff (Fintype.card ρ - 1) = 1 from hnd ▸ hmon.leadingCoeff,
            mul_one, Units.mul_inv]; simp
        · have hrs : r ∈ s := Finset.mem_erase.mpr ⟨hr'.symm, Finset.mem_univ r⟩
          simp [hx_eq r hrs, P, Lagrange.eval_nodal_at_node hrs, hr'.symm]
      have hij := fromCols_one_apply_of_extGrsCode hC hP_mem hinl j
      change A i₀ j = (v (Sum.inr j) : F) * extPolyEval (y j) (Fintype.card ρ) P at hij
      rw [hij, hy_eq j, hi₀]; simp [u, w, P, Lagrange.eval_nodal, mul_left_comm, mul_comm]
    · have hi : i ≠ i₀ := hi'.symm; have his : i ∈ s := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      let P : F[X] := (↑(v (Sum.inl i))⁻¹ : F) • Lagrange.basis s x₀ i
      have hdeg_lt : P.degree < ↑(Fintype.card ρ - 1) :=
        hs_card ▸ smul_basis_degree_lt hx₀_inj his (↑(v (Sum.inl i))⁻¹ : F)
      have hP_mem : P ∈ Polynomial.degreeLT F (Fintype.card ρ) :=
        Polynomial.mem_degreeLT.mpr (hdeg_lt.trans_le (Nat.cast_le.mpr (Nat.sub_le _ _)))
      have hinl : ∀ r : ρ, (v (Sum.inl r) : F) *
          extPolyEval (x r) (Fintype.card ρ) P = if r = i then 1 else 0 := fun r ↦ by
        rcases eq_or_ne i₀ r with rfl | hr0
        · simp [hi₀, Polynomial.coeff_eq_zero_of_degree_lt hdeg_lt, hi']
        · have hrs : r ∈ s := Finset.mem_erase.mpr ⟨hr0.symm, Finset.mem_univ r⟩
          rw [hx_eq r hrs, extPolyEval_some]
          exact mul_eval_inv_smul_basis hx₀_inj i r hrs (v ∘ Sum.inl)
      have hij := fromCols_one_apply_of_extGrsCode hC hP_mem hinl j
      change A i j = (v (Sum.inr j) : F) * extPolyEval (y j) (Fintype.card ρ) P at hij
      rw [hij, hy_eq j, hx_eq i his, extPolyEval_some, Polynomial.eval_smul, smul_eq_mul,
        Lagrange.eval_basis_not_at_node his (sub_ne_zero.mp (hyx_ne j i his)), Lagrange.eval_nodal]
      simp only [u, hi, ↓reduceDIte, w, Units.val_neg, Units.val_mul, Units.val_mk0,
        projectiveCross_some_some]
      rw [show (y₀ j - x₀ i)⁻¹ = -(x₀ i - y₀ j)⁻¹ by rw [← neg_sub (x₀ i) (y₀ j), inv_neg]]; ring
  · push Not at hx_none; let x₀ : ρ → F := fun i ↦ (x i).getD 0
    have hx_eq : ∀ i, x i = some (x₀ i) := fun i ↦ eq_some_getD (hx_none i)
    have hx₀_inj : Function.Injective x₀ := fun i₁ i₂ h ↦ hx_inj (by rw [hx_eq, hx_eq, h])
    let u : ρ → Fˣ := fun i ↦ (v (Sum.inl i))⁻¹ * grsNodalUnit hx₀_inj i
    let w : τ → Fˣ := fun j ↦ if hyj : y j = none then -v (Sum.inr j)
      else -(v (Sum.inr j) * Units.mk0 (∏ r : ρ, ((y j).getD 0 - x₀ r))
        (Finset.prod_ne_zero_iff.mpr fun r _ ↦ sub_ne_zero.mpr fun h ↦
          hdisj r j (by rw [hx_eq r, eq_some_getD hyj, h])))
    refine ⟨u, w, x, y, hxy_inj, Matrix.ext fun i j ↦ ?_⟩
    let P : F[X] := (↑(v (Sum.inl i))⁻¹ : F) • Lagrange.basis Finset.univ x₀ i
    have hinl : ∀ r : ρ, (v (Sum.inl r) : F) *
        extPolyEval (x r) (Fintype.card ρ) P = if r = i then 1 else 0 := fun r ↦ by
      rw [hx_eq r, extPolyEval_some]
      exact mul_eval_inv_smul_basis hx₀_inj.injOn i r (Finset.mem_univ r) (v ∘ Sum.inl)
    have hij := fromCols_one_apply_of_extGrsCode hC (smul_basis_mem_degreeLT hx₀_inj i _) hinl j
    change A i j = (v (Sum.inr j) : F) * extPolyEval (y j) (Fintype.card ρ) P at hij
    rw [hij, projectiveCauchyMatrix_apply, hx_eq i]; by_cases hyj : y j = none
    · rw [hyj, extPolyEval_none, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        show (Lagrange.basis Finset.univ x₀ i).coeff (Fintype.card ρ - 1) =
          Lagrange.nodalWeight Finset.univ x₀ i by
            simpa using coeff_lagrange_basis_top hx₀_inj.injOn (Finset.mem_univ i),
        projectiveCross_some_none]
      simp only [u, w, hyj, ↓reduceDIte, Units.val_mul, Units.val_neg,
        coe_grsNodalUnit_eq_nodalWeight]; norm_num; ring
    · have hyj_eq := eq_some_getD hyj
      rw [hyj_eq, extPolyEval_some, Polynomial.eval_smul, smul_eq_mul,
        Lagrange.eval_basis_not_at_node (Finset.mem_univ i)
          (fun h ↦ hdisj i j (by rw [hx_eq i, hyj_eq, h])),
        Lagrange.eval_nodal, projectiveCross_some_some]
      simp only [u, w, hyj, ↓reduceDIte, Units.val_mul, Units.val_neg, Units.val_mk0,
        coe_grsNodalUnit_eq_nodalWeight]
      rw [show ((y j).getD 0 - x₀ i)⁻¹ = -(x₀ i - (y j).getD 0)⁻¹ by
        rw [← neg_sub (x₀ i) ((y j).getD 0), inv_neg]]; ring

end CauchyAndGRS

/-! ### 5. Full `3 × 3` reciprocal-minor converse, Möbius reduction, and non-RS criteria -/

section ReciprocalMinorConverse

variable {F ρ τ : Type*} [Field F]

/-- When `2 ≤ |ρ|` and `2 ≤ |τ|`, nonzero entries, nonzero `2 × 2` minors of `A`, and vanishing
`3 × 3` minors of `reciprocalMatrix A` force `IsProjectiveCauchyMatrix A`. -/
theorem isProjectiveCauchyMatrix_of_two_le_card_and_reciprocal_three_minors
    [Fintype ρ] [Fintype τ] {A : Matrix ρ τ F} (hρ : 2 ≤ Fintype.card ρ) (hτ : 2 ≤ Fintype.card τ)
    (h1 : ∀ i j, A i j ≠ 0) (h2 : ∀ ⦃i₁ i₂ : ρ⦄ ⦃j₁ j₂ : τ⦄, i₁ ≠ i₂ → j₁ ≠ j₂ →
      A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ ≠ 0)
    (h3 : ∀ (r : Fin 3 ↪ ρ) (c : Fin 3 ↪ τ), ((reciprocalMatrix A).submatrix r c).det = 0) :
    IsProjectiveCauchyMatrix A := by
  classical
  obtain ⟨i₀, i₁, hi₀₁⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ρ)
  obtain ⟨j₀, j₁, hj₀₁⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card τ)
  let B : Matrix ρ τ F := reciprocalMatrix A
  have hB_ne : ∀ i j, B i j ≠ 0 := fun i j ↦ inv_ne_zero (h1 i j)
  have h3_all := forall_submatrix_fin_three_det_eq_zero_iff_embedding.mpr h3
  let N : Matrix ρ τ F := Matrix.of fun i j ↦ B i j * B i₀ j₀ * (B i j₀)⁻¹ * (B i₀ j)⁻¹
  have hN_ne : ∀ i j, N i j ≠ 0 := fun i j ↦ mul_ne_zero
    (mul_ne_zero (mul_ne_zero (hB_ne i j) (hB_ne i₀ j₀)) (inv_ne_zero (hB_ne i j₀)))
    (inv_ne_zero (hB_ne i₀ j))
  have hN_row : ∀ j, N i₀ j = 1 := fun j ↦ by
    simp only [N, Matrix.of_apply]; have := hB_ne i₀ j₀; have := hB_ne i₀ j; field_simp
  have hN_col : ∀ i, N i j₀ = 1 := fun i ↦ by
    simp only [N, Matrix.of_apply]; have := hB_ne i₀ j₀; have := hB_ne i j₀; field_simp
  have hN_sub : ∀ {s} (r : Fin s → ρ) (c : Fin s → τ), N.submatrix r c =
      Matrix.diagonal (fun a ↦ B i₀ j₀ * (B (r a) j₀)⁻¹) * B.submatrix r c *
        Matrix.diagonal (fun b ↦ (B i₀ (c b))⁻¹) := fun r c ↦ by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply, N, Matrix.of_apply]
    ring
  have hN_two : ∀ {r₁ r₂ : ρ} {c₁ c₂ : τ}, r₁ ≠ r₂ → c₁ ≠ c₂ →
      N r₁ c₁ * N r₂ c₂ - N r₁ c₂ * N r₂ c₁ ≠ 0 := fun {r₁ r₂ c₁ c₂} hr hc ↦ by
    have hdetN : (N.submatrix ![r₁, r₂] ![c₁, c₂]).det ≠ 0 := by
      rw [hN_sub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      refine mul_ne_zero (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ mul_ne_zero (hB_ne i₀ j₀) (inv_ne_zero (hB_ne _ j₀)))
        ?_) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ inv_ne_zero (hB_ne i₀ _))
      rw [show B = reciprocalMatrix A from rfl, det_submatrix_reciprocalMatrix_fin_two
        ![r₁, r₂] ![c₁, c₂] (h1 r₁ c₁) (h1 r₁ c₂) (h1 r₂ c₁) (h1 r₂ c₂)]
      exact div_ne_zero (neg_ne_zero.mpr (by rw [Matrix.det_fin_two]; exact h2 hr hc))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (h1 r₁ c₁) (h1 r₁ c₂)) (h1 r₂ c₁)) (h1 r₂ c₂))
    rwa [Matrix.det_fin_two] at hdetN
  have hN11 : N i₁ j₁ - 1 ≠ 0 := by
    have h := hN_two hi₀₁ hj₀₁; rwa [hN_row j₀, hN_row j₁, hN_col i₁, one_mul, one_mul] at h
  have hN_three : ∀ (i : ρ) (j : τ),
      (N i j - 1) * (N i₁ j₁ - 1) = (N i j₁ - 1) * (N i₁ j - 1) := fun i j ↦ by
    have hdet0 : (N.submatrix ![i₀, i, i₁] ![j₀, j, j₁]).det = 0 := by
      rw [hN_sub, Matrix.det_mul, Matrix.det_mul, h3_all]; simp
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hN_row, hN_col] at hdet0
    exact sub_eq_zero.mp (Eq.trans (by ring) hdet0)
  let c_vec : ρ → F := fun i ↦ (N i j₁ - 1) * (N i₁ j₁ - 1)⁻¹
  let d_vec : τ → F := fun j ↦ N i₁ j - 1
  have hN_eq : ∀ i j, N i j = 1 + c_vec i * d_vec j := fun i j ↦ by
    simp only [c_vec, d_vec]
    calc N i j = 1 + ((N i j - 1) * (N i₁ j₁ - 1)) * (N i₁ j₁ - 1)⁻¹ := by
          rw [mul_inv_cancel_right₀ hN11]; ring
      _ = 1 + (N i j₁ - 1) * (N i₁ j₁ - 1)⁻¹ * (N i₁ j - 1) := by rw [hN_three i j]; ring
  have hc_inj : Function.Injective c_vec := fun r₁ r₂ hcr ↦ by
    by_contra hr
    exact hN_two hr hj₀₁ (by rw [hN_eq r₁ j₀, hN_eq r₂ j₀, hN_eq r₁ j₁, hN_eq r₂ j₁, hcr]; ring)
  have hd_inj : Function.Injective d_vec := fun c₁ c₂ hdc ↦ by
    by_contra hc
    exact hN_two hi₀₁ hc (by rw [hN_eq i₀ c₁, hN_eq i₀ c₂, hN_eq i₁ c₁, hN_eq i₁ c₂, hdc]; ring)
  let x : ρ → Option F := fun i ↦ some (c_vec i)
  let y : τ → Option F := fun j ↦ if d_vec j = 0 then none else some (-(d_vec j)⁻¹)
  have hxy_inj : Function.Injective (Sum.elim x y) := injective_sumElim_iff.mpr
    ⟨(Option.some_injective F).comp hc_inj, fun c₁ c₂ hyc ↦ by
      by_cases hd₁ : d_vec c₁ = 0 <;> by_cases hd₂ : d_vec c₂ = 0
      · exact hd_inj (hd₁.trans hd₂.symm)
      · simp [y, hd₁, hd₂] at hyc
      · simp [y, hd₁, hd₂] at hyc
      · simp only [y, hd₁, hd₂, ↓reduceIte, Option.some.injEq, neg_inj, _root_.inv_inj] at hyc
        exact hd_inj hyc, fun i j hij ↦ by
      by_cases hdj : d_vec j = 0
      · simp [x, y, hdj] at hij
      · simp only [x, y, hdj, ↓reduceIte, Option.some.injEq] at hij
        exact hN_ne i j (by rw [hN_eq, hij, neg_mul, inv_mul_cancel₀ hdj, add_neg_cancel])⟩
  let u : ρ → Fˣ := fun i ↦ Units.mk0 (B i₀ j₀ * (B i j₀)⁻¹)
    (mul_ne_zero (hB_ne i₀ j₀) (inv_ne_zero (hB_ne i j₀)))
  let w : τ → Fˣ := fun j ↦ if hdj : d_vec j = 0 then
      Units.mk0 (-(B i₀ j)⁻¹) (neg_ne_zero.mpr (inv_ne_zero (hB_ne i₀ j)))
    else Units.mk0 ((B i₀ j)⁻¹ * (d_vec j)⁻¹)
      (mul_ne_zero (inv_ne_zero (hB_ne i₀ j)) (inv_ne_zero hdj))
  refine ⟨u, w, x, y, hxy_inj, Matrix.ext fun i j ↦ ?_⟩; rw [projectiveCauchyMatrix_apply]
  have hA_eq : A i j = B i₀ j₀ * (B i j₀)⁻¹ * (B i₀ j)⁻¹ * (N i j)⁻¹ := by
    have hBij : B i j = (A i j)⁻¹ := rfl
    have := hB_ne i j; have := hB_ne i₀ j₀; have := hB_ne i j₀; have := hB_ne i₀ j
    simp only [N, Matrix.of_apply]
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, inv_inv, hBij, inv_inv]
    field_simp
  rw [hA_eq]; by_cases hdj : d_vec j = 0
  · simp [u, w, x, y, hdj, show N i j = 1 by rw [hN_eq, hdj, mul_zero, add_zero]]
  · have hcr_val : projectiveCross (x i) (y j) = (d_vec j)⁻¹ * N i j := by
      simp only [x, y, hdj, ↓reduceIte, projectiveCross_some_some, hN_eq]; field_simp; ring
    simp only [u, w, hdj, ↓reduceDIte, Units.val_mk0, hcr_val, _root_.mul_inv_rev, inv_inv]
    field_simp

/-- General normalization theorem: if `Nonempty ((ρ ⊕ τ) ↪ Option F)`, `A` has nonzero entries and
`2 × 2` minors, and `reciprocalMatrix A` has vanishing `3 × 3` minors, then
`IsProjectiveCauchyMatrix A`. -/
theorem isProjectiveCauchyMatrix_of_two_minors_and_reciprocal_three_minors
    [Finite ρ] [Finite τ] {A : Matrix ρ τ F} (hemb : Nonempty ((ρ ⊕ τ) ↪ Option F))
    (h1 : ∀ i j, A i j ≠ 0) (h2 : ∀ ⦃i₁ i₂ : ρ⦄ ⦃j₁ j₂ : τ⦄, i₁ ≠ i₂ → j₁ ≠ j₂ →
      A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ ≠ 0)
    (h3 : ∀ (r : Fin 3 ↪ ρ) (c : Fin 3 ↪ τ), ((reciprocalMatrix A).submatrix r c).det = 0) :
    IsProjectiveCauchyMatrix A := by
  classical
  cases nonempty_fintype ρ; cases nonempty_fintype τ; obtain ⟨emb⟩ := hemb
  have hemb_inj : Function.Injective (Sum.elim (emb ∘ Sum.inl) (emb ∘ Sum.inr)) :=
    fun p q hpq ↦ emb.injective (by cases p <;> cases q <;> simp_all)
  by_cases hρ0 : IsEmpty ρ
  · exact ⟨fun i ↦ hρ0.elim i, fun _ ↦ 1, emb ∘ Sum.inl, emb ∘ Sum.inr, hemb_inj,
      Matrix.ext fun i _ ↦ hρ0.elim i⟩
  · by_cases hτ0 : IsEmpty τ
    · exact ⟨fun _ ↦ 1, fun j ↦ hτ0.elim j, emb ∘ Sum.inl, emb ∘ Sum.inr, hemb_inj,
        Matrix.ext fun _ j ↦ hτ0.elim j⟩
    · have ⟨i₀⟩ := not_isEmpty_iff.mp hρ0; have ⟨j₀⟩ := not_isEmpty_iff.mp hτ0
      by_cases hρ1 : Fintype.card ρ ≤ 1
      · have hcr : ∀ j : τ, projectiveCross (emb (Sum.inl i₀)) (emb (Sum.inr j)) ≠ 0 :=
          fun _ ↦ projectiveCross_ne_zero_iff.mpr (emb.injective.ne Sum.inl_ne_inr)
        refine ⟨fun _ ↦ 1, fun j ↦ Units.mk0
            (A i₀ j * projectiveCross (emb (Sum.inl i₀)) (emb (Sum.inr j)))
            (mul_ne_zero (h1 i₀ j) (hcr j)),
          emb ∘ Sum.inl, emb ∘ Sum.inr, hemb_inj, Matrix.ext fun i j ↦ ?_⟩
        rw [Fintype.card_le_one_iff.mp hρ1 i i₀, projectiveCauchyMatrix_apply]; simp [hcr j]
      · by_cases hτ1 : Fintype.card τ ≤ 1
        · have hcr : ∀ i : ρ, projectiveCross (emb (Sum.inl i)) (emb (Sum.inr j₀)) ≠ 0 :=
            fun _ ↦ projectiveCross_ne_zero_iff.mpr (emb.injective.ne Sum.inl_ne_inr)
          refine ⟨fun i ↦ Units.mk0
              (A i j₀ * projectiveCross (emb (Sum.inl i)) (emb (Sum.inr j₀)))
              (mul_ne_zero (h1 i j₀) (hcr i)),
            fun _ ↦ 1, emb ∘ Sum.inl, emb ∘ Sum.inr, hemb_inj, Matrix.ext fun i j ↦ ?_⟩
          rw [Fintype.card_le_one_iff.mp hτ1 j j₀, projectiveCauchyMatrix_apply]; simp [hcr i]
        · exact isProjectiveCauchyMatrix_of_two_le_card_and_reciprocal_three_minors
            (by omega) (by omega) h1 h2 h3

/-- **Projective Cauchy `3 × 3` reciprocal-minor characterization**: `IsProjectiveCauchyMatrix A`
iff `Nonempty ((ρ ⊕ τ) ↪ Option F)`, `IsSuperregularMatrix A`, and vanishing `3 × 3` reciprocal
minors. -/
theorem isProjectiveCauchyMatrix_iff_reciprocal_three_minors
    [Finite ρ] [Finite τ] {A : Matrix ρ τ F} :
    IsProjectiveCauchyMatrix A ↔ Nonempty ((ρ ⊕ τ) ↪ Option F) ∧ IsSuperregularMatrix A ∧
      ∀ (r : Fin 3 ↪ ρ) (c : Fin 3 ↪ τ), ((reciprocalMatrix A).submatrix r c).det = 0 :=
  ⟨fun hP ↦ ⟨by rcases hP with ⟨_, _, x, y, hxy, _⟩; exact ⟨⟨Sum.elim x y, hxy⟩⟩,
    hP.isSuperregularMatrix, fun r c ↦ hP.det_submatrix_reciprocalMatrix_fin_three_eq_zero r c⟩,
    fun ⟨hemb, hsup, h3⟩ ↦ isProjectiveCauchyMatrix_of_two_minors_and_reciprocal_three_minors hemb
      hsup.entry_ne_zero (fun _ _ _ _ hi hj ↦ hsup.two_minor_ne_zero hi hj) h3⟩

/-- **Beelen–Puchinger–Nielsen / Roth–Seroussi Theorem 1** (`2 ≤ |ρ|`, `2 ≤ |τ|`):
`IsProjectiveCauchyMatrix A` iff `IsSuperregularMatrix A` and `3 × 3` reciprocal minors vanish. -/
theorem isProjectiveCauchyMatrix_iff_of_two_le_card [Fintype ρ] [Fintype τ] {A : Matrix ρ τ F}
    (hρ : 2 ≤ Fintype.card ρ) (hτ : 2 ≤ Fintype.card τ) :
    IsProjectiveCauchyMatrix A ↔ IsSuperregularMatrix A ∧
      ∀ (r : Fin 3 ↪ ρ) (c : Fin 3 ↪ τ), ((reciprocalMatrix A).submatrix r c).det = 0 :=
  ⟨fun hA ↦ ⟨hA.isSuperregularMatrix,
    fun r c ↦ hA.det_submatrix_reciprocalMatrix_fin_three_eq_zero r c⟩,
    fun ⟨hsup, h3⟩ ↦ isProjectiveCauchyMatrix_of_two_le_card_and_reciprocal_three_minors hρ hτ
      hsup.entry_ne_zero (fun _ _ _ _ hi hj ↦ hsup.two_minor_ne_zero hi hj) h3⟩

/-- **Möbius reduction from projective to affine Cauchy matrices**: `IsGeneralizedCauchyMatrix A`
iff `IsProjectiveCauchyMatrix A` and `Nonempty ((ρ ⊕ τ) ↪ F)`. -/
theorem isGeneralizedCauchyMatrix_iff_isProjectiveCauchyMatrix_and_nonempty_embedding
    [Finite ρ] [Finite τ] {A : Matrix ρ τ F} :
    IsGeneralizedCauchyMatrix A ↔ IsProjectiveCauchyMatrix A ∧ Nonempty ((ρ ⊕ τ) ↪ F) := by
  classical
  cases nonempty_fintype ρ; cases nonempty_fintype τ; constructor
  · intro hG; refine ⟨hG.isProjectiveCauchyMatrix, ?_⟩
    rcases hG with ⟨_, _, x, y, hx, hy, hxy, _⟩
    exact ⟨⟨Sum.elim x y,
      injective_sumElim_iff.mpr ⟨hx, hy, fun i j h ↦ hxy i j (sub_eq_zero.mpr h)⟩⟩⟩
  · rintro ⟨⟨u, w, x, y, hxy, rfl⟩, ⟨emb⟩⟩; let z : ρ ⊕ τ → Option F := Sum.elim x y
    by_cases hnone : ∃ p₀ : ρ ⊕ τ, z p₀ = none
    · obtain ⟨p₀, hp₀⟩ := hnone
      let used : Finset F := (Finset.univ.erase p₀).image fun p ↦ (z p).getD 0
      have hcard_lt : used.card < (Finset.univ.map emb).card := by
        have hle : used.card ≤ (Finset.univ.erase p₀).card := Finset.card_image_le
        have hpos : 0 < Fintype.card (ρ ⊕ τ) := Fintype.card_pos_iff.mpr ⟨p₀⟩
        simp only [Finset.card_map, Finset.card_univ,
          Finset.card_erase_of_mem (Finset.mem_univ p₀)] at hle ⊢; omega
      obtain ⟨t, _, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hzt : ∀ p : ρ ⊕ τ, z p ≠ some t := fun p hp ↦ by
        rcases eq_or_ne p p₀ with rfl | hp_eq
        · rw [hp₀] at hp; simp at hp
        · exact ht_not (Finset.mem_image.mpr
            ⟨p, Finset.mem_erase.mpr ⟨hp_eq, Finset.mem_univ p⟩, by simp [hp]⟩)
      let mobius : Option F → F | none => 0 | some a => (a - t)⁻¹
      let scale : Option F → F | none => 1 | some a => a - t
      have hscale_ne : ∀ p : ρ ⊕ τ, scale (z p) ≠ 0 := fun p ↦ by
        cases hzp : z p with
        | none => simp [scale]
        | some a => exact sub_ne_zero.mpr fun hat ↦ hzt p (by rw [hzp, hat])
      have hscale_x : ∀ i : ρ, scale (x i) ≠ 0 := fun i ↦ hscale_ne (Sum.inl i)
      have hscale_y : ∀ j : τ, scale (y j) ≠ 0 := fun j ↦ hscale_ne (Sum.inr j)
      have hmob_ident : ∀ p q : Option F, p ≠ some t → q ≠ some t →
          scale p * scale q * (mobius p - mobius q) = -projectiveCross p q := fun p q hp hq ↦ by
        cases p with
        | none => cases q with
          | none => simp [scale, mobius]
          | some b =>
            simp [scale, mobius, mul_inv_cancel₀ (sub_ne_zero.mpr fun h ↦ hq (congrArg some h))]
        | some a =>
          have hat : a - t ≠ 0 := sub_ne_zero.mpr fun h ↦ hp (congrArg some h)
          cases q with
          | none => simp [scale, mobius, mul_inv_cancel₀ hat]
          | some b =>
            have := sub_ne_zero.mpr fun h : b = t ↦ hq (congrArg some h)
            simp only [scale, mobius, projectiveCross_some_some]; field_simp; ring
      have hmob_inj : Function.Injective (mobius ∘ z) := fun p₁ p₂ hm ↦ by
        have h0 := hmob_ident (z p₁) (z p₂) (hzt p₁) (hzt p₂)
        simp only [Function.comp_apply] at hm
        rw [hm, sub_self, mul_zero, eq_comm, neg_eq_zero, projectiveCross_eq_zero_iff] at h0
        exact hxy h0
      obtain ⟨hx', hy', hdisj'⟩ := injective_sumElim_iff.mp
        (show Function.Injective (Sum.elim (mobius ∘ x) (mobius ∘ y)) by
          rwa [show Sum.elim (mobius ∘ x) (mobius ∘ y) = mobius ∘ z by ext p; cases p <;> rfl])
      refine ⟨fun i ↦ -(u i * (Units.mk0 (scale (x i)) (hscale_x i))⁻¹),
        fun j ↦ w j * (Units.mk0 (scale (y j)) (hscale_y j))⁻¹, mobius ∘ x, mobius ∘ y, hx', hy',
        fun i j ↦ sub_ne_zero.mpr (hdisj' i j), Matrix.ext fun i j ↦ ?_⟩
      rw [projectiveCauchyMatrix_apply, generalizedCauchyMatrix_apply]
      have hid := hmob_ident (x i) (y j) (hzt (Sum.inl i)) (hzt (Sum.inr j))
      rw [neg_eq_iff_eq_neg.mp hid.symm, inv_neg, _root_.mul_inv_rev, _root_.mul_inv_rev]
      simp only [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
        Function.comp_apply]; ring
    · push Not at hnone
      let a : ρ → F := fun i ↦ (x i).getD 0; let b : τ → F := fun j ↦ (y j).getD 0
      have hx_eq : x = some ∘ a := funext fun i ↦ eq_some_getD (hnone (Sum.inl i))
      have hy_eq : y = some ∘ b := funext fun j ↦ eq_some_getD (hnone (Sum.inr j))
      rw [hx_eq, hy_eq] at hxy ⊢; obtain ⟨hx', hy', hdisj'⟩ := injective_sumElim_iff.mp hxy
      exact ⟨u, w, a, b, hx'.of_comp, hy'.of_comp,
        fun i j h ↦ hdisj' i j (congrArg some (sub_eq_zero.mp h)),
        projectiveCauchyMatrix_some u w a b⟩

/-- **Affine Cauchy `3 × 3` reciprocal-minor characterization**: `IsGeneralizedCauchyMatrix A` iff
`Nonempty ((ρ ⊕ τ) ↪ F)`, `IsSuperregularMatrix A`, and vanishing `3 × 3` reciprocal minors. -/
theorem isGeneralizedCauchyMatrix_iff_reciprocal_three_minors
    [Finite ρ] [Finite τ] {A : Matrix ρ τ F} :
    IsGeneralizedCauchyMatrix A ↔ Nonempty ((ρ ⊕ τ) ↪ F) ∧ IsSuperregularMatrix A ∧
      ∀ (r : Fin 3 ↪ ρ) (c : Fin 3 ↪ τ), ((reciprocalMatrix A).submatrix r c).det = 0 := by
  rw [isGeneralizedCauchyMatrix_iff_isProjectiveCauchyMatrix_and_nonempty_embedding,
    isProjectiveCauchyMatrix_iff_reciprocal_three_minors]
  exact ⟨fun ⟨⟨_, hsup, h3⟩, hemb⟩ ↦ ⟨hemb, hsup, h3⟩,
    fun ⟨⟨emb⟩, hsup, h3⟩ ↦ ⟨⟨⟨emb.trans ⟨some, Option.some_injective F⟩⟩, hsup, h3⟩, ⟨emb⟩⟩⟩

/-- **Complete `3 × 3` reciprocal-minor characterization of systematic affine GRS codes**. -/
theorem exists_grsCode_eq_generatedBy_fromCols_one_iff_reciprocal_three_minors
    [Fintype ρ] [DecidableEq ρ] [Finite τ] {A : Matrix ρ τ F} :
    (∃ (α : ρ ⊕ τ → F) (v : ρ ⊕ τ → Fˣ), Function.Injective α ∧
      (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy = grsCode α v (Fintype.card ρ)) ↔
      Nonempty ((ρ ⊕ τ) ↪ F) ∧ IsSuperregularMatrix A ∧
        ∀ (r : Fin 3 ↪ ρ) (c : Fin 3 ↪ τ), ((reciprocalMatrix A).submatrix r c).det = 0 :=
  exists_grsCode_eq_generatedBy_fromCols_one_iff.trans
    isGeneralizedCauchyMatrix_iff_reciprocal_three_minors

/-- **Reciprocal `3 × 3` minor criterion for systematic non-Reed–Solomon codes**. -/
theorem isNonReedSolomonCode_generatedBy_fromCols_one_of_det_reciprocalMatrix_ne_zero
    [Fintype ρ] [DecidableEq ρ] [Fintype τ] {A : Matrix ρ τ F} {r : Fin 3 → ρ} {c : Fin 3 → τ}
    (hdet : ((reciprocalMatrix A).submatrix r c).det ≠ 0) :
    IsNonReedSolomonCode (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy := by
  rw [isNonReedSolomonCode_def, isGeneralizedReedSolomonCode_def]; rintro ⟨α, v, k, hα, _, hk, hC⟩
  have hk_eq : k = Fintype.card ρ := by
    have hdim := finrank_generatedBy_fromCols_one A
    rw [hC, finrank_extGrsCode hα v hk] at hdim; exact hdim
  subst hk_eq; have : Nonempty ρ := ⟨r 0⟩
  exact hdet ((isProjectiveCauchyMatrix_of_generatedBy_fromCols_one_eq_extGrsCode hα v hC)
    |>.det_submatrix_reciprocalMatrix_fin_three_eq_zero r c)

/-- **Reciprocal `3 × 3` minor criterion for arbitrary generator matrices** via `e : ρ ⊕ τ ≃ ι`. -/
theorem isNonReedSolomonCode_generatedBy_of_det_reciprocalMatrix_ne_zero {ι : Type*}
    [Fintype ρ] [DecidableEq ρ] [Finite τ] [Fintype ι] {G : Matrix ρ ι F} (e : ρ ⊕ τ ≃ ι)
    {A : Matrix ρ τ F}
    (hG : (G.submatrix id e).generatedBy = (Matrix.fromCols (1 : Matrix ρ ρ F) A).generatedBy)
    {r : Fin 3 → ρ} {c : Fin 3 → τ} (hdet : ((reciprocalMatrix A).submatrix r c).det ≠ 0) :
    IsNonReedSolomonCode G.generatedBy := by
  cases nonempty_fintype τ
  have hperm : IsPermutationEquivalent G.generatedBy (G.submatrix id e).generatedBy :=
    isPermutationEquivalent_iff.mpr
      ⟨e.symm, by simpa using (Matrix.generatedBy_submatrix_equiv G e).symm⟩
  rw [hperm.isMonomialEquivalent.isNonReedSolomonCode_iff, hG]
  exact isNonReedSolomonCode_generatedBy_fromCols_one_of_det_reciprocalMatrix_ne_zero hdet

/-- Non-RS criterion for `G : Matrix ρ ι F` with invertible `(G.submatrix id e).toCols₁`. -/
theorem isNonReedSolomonCode_generatedBy_of_isUnit_toCols₁_of_det_reciprocalMatrix_ne_zero
    {ι : Type*} [Fintype ρ] [DecidableEq ρ] [Finite τ] [Fintype ι] {G : Matrix ρ ι F}
    (e : ρ ⊕ τ ≃ ι) (hunit : IsUnit (G.submatrix id e).toCols₁) {r : Fin 3 → ρ} {c : Fin 3 → τ}
    (hdet : ((reciprocalMatrix ((G.submatrix id e).toCols₁⁻¹ *
      (G.submatrix id e).toCols₂)).submatrix r c).det ≠ 0) :
    IsNonReedSolomonCode G.generatedBy :=
  isNonReedSolomonCode_generatedBy_of_det_reciprocalMatrix_ne_zero e
    (generatedBy_fromCols_one_inv_mul hunit).symm hdet

/-- **Information-set reciprocal `3 × 3` minor criterion** certifying `IsNonReedSolomonCode C`. -/
theorem isNonReedSolomonCode_of_isInformationSet_of_det_reciprocalMatrix_ne_zero
    {ι : Type*} [Fintype ι] {C : LinearCode F ι} {s : Set ι}
    (h : IsInformationSet C s) {r : Fin 3 → s} {c : Fin 3 → ↥(sᶜ)}
    (hdet : ((reciprocalMatrix (h.generatorMatrix.submatrix id
      (Subtype.val : ↥(sᶜ) → ι))).submatrix r c).det ≠ 0) :
    IsNonReedSolomonCode C := by
  classical
  let : Fintype s := Fintype.ofFinite s; rw [← h.generatedBy_generatorMatrix]
  exact isNonReedSolomonCode_generatedBy_of_det_reciprocalMatrix_ne_zero (Equiv.Set.sumCompl s)
    (congrArg Matrix.generatedBy h.generatorMatrix_submatrix_sumCompl) hdet

end ReciprocalMinorConverse

/-! ### 6. Concrete `ZMod 7` and `ZMod 2` witnesses and hypothesis sharpness -/

section ConcreteWitnesses

/-- Local primality witness for `7`, synthesizing `Field (ZMod 7)` without leaking globally. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Local primality witness for `2`, synthesizing `Field (ZMod 2)` without leaking globally. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Concrete `3 × 3` Cauchy parity matrix over `ZMod 7` on nodes `![0, 1, 2]` and `![3, 4, 5]`. -/
def zmodSevenCauchyParity : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  generalizedCauchyMatrix 1 1 ![0, 1, 2] ![3, 4, 5]

/-- `zmodSevenCauchyParity` is generalized Cauchy, generates a `[6, 3, 4]_7` MDS code, and has
vanishing reciprocal determinant. -/
theorem isGeneralizedCauchyMatrix_zmodSevenCauchyParity :
    IsGeneralizedCauchyMatrix zmodSevenCauchyParity ∧
      IsMDS (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 7))
        zmodSevenCauchyParity).generatedBy ∧
      (reciprocalMatrix zmodSevenCauchyParity).det = 0 := by
  have hC : IsGeneralizedCauchyMatrix zmodSevenCauchyParity :=
    ⟨1, 1, ![0, 1, 2], ![3, 4, 5], by decide, by decide, by decide, rfl⟩
  exact ⟨hC, isMDS_generatedBy_fromCols_one_iff_nonempty.mpr hC.isSuperregularMatrix,
    by simpa using hC.det_submatrix_reciprocalMatrix_fin_three_eq_zero id id⟩

/-- Concrete `3 × 3` parity matrix `[[1, 1, 1], [1, 2, 3], [1, 4, 5]]` over `ZMod 7` generating a
non-GRS `[6, 3, 4]_7` MDS code. -/
def zmodSevenNonGrsMdsParity : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  Matrix.of ![![1, 1, 1], ![1, 2, 3], ![1, 4, 5]]

/-- The entrywise reciprocal of `zmodSevenNonGrsMdsParity` over `ZMod 7` has determinant `2 ≠ 0`. -/
theorem det_reciprocalMatrix_zmodSevenNonGrsMdsParity :
    (reciprocalMatrix zmodSevenNonGrsMdsParity).det = 2 := by
  have h1 : (1 : ZMod 7)⁻¹ = 1 := inv_one
  have h2 : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have h3 : (3 : ZMod 7)⁻¹ = 5 := inv_eq_of_mul_eq_one_right (by decide)
  have h4 : (4 : ZMod 7)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  have h5 : (5 : ZMod 7)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
  simp only [Matrix.det_fin_three, reciprocalMatrix_apply, zmodSevenNonGrsMdsParity,
    Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    h1, h2, h3, h4, h5]; decide

/-- `zmodSevenNonGrsMdsParity` is superregular over `ZMod 7`, so its systematic code is MDS. -/
theorem isMDS_zmodSevenNonGrsMdsParity :
    IsSuperregularMatrix zmodSevenNonGrsMdsParity ∧
      IsMDS (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 7))
        zmodSevenNonGrsMdsParity).generatedBy := by
  have h1_all : ∀ i j : Fin 3, zmodSevenNonGrsMdsParity i j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have h2_all : ∀ i₀ i₁ j₀ j₁ : Fin 3, i₀ ≠ i₁ → j₀ ≠ j₁ →
      zmodSevenNonGrsMdsParity i₀ j₀ * zmodSevenNonGrsMdsParity i₁ j₁ -
        zmodSevenNonGrsMdsParity i₀ j₁ * zmodSevenNonGrsMdsParity i₁ j₀ ≠ 0 := fun i₀ i₁ j₀ j₁ ↦ by
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;> decide
  have hsup : IsSuperregularMatrix zmodSevenNonGrsMdsParity := fun s r c ↦ by
    match s with
    | 0 => simp
    | 1 => rw [Matrix.det_fin_one]; exact h1_all (r 0) (c 0)
    | 2 =>
      rw [Matrix.det_fin_two]
      exact h2_all (r 0) (r 1) (c 0) (c 1) (r.injective.ne (by decide)) (c.injective.ne (by decide))
    | 3 =>
      let σr : Equiv.Perm (Fin 3) := Equiv.ofBijective r
        ((Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, rfl⟩)
      let σc : Equiv.Perm (Fin 3) := Equiv.ofBijective c
        ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, rfl⟩)
      change (zmodSevenNonGrsMdsParity.submatrix σr σc).det ≠ 0
      rw [show zmodSevenNonGrsMdsParity.submatrix σr σc =
        (zmodSevenNonGrsMdsParity.submatrix σr id).submatrix id σc from rfl,
        Matrix.det_permute' σc, Matrix.det_permute σr,
        show zmodSevenNonGrsMdsParity.det = 5 by
          simp only [Matrix.det_fin_three, zmodSevenNonGrsMdsParity, Matrix.of_apply, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; decide]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σr) with hsr | hsr <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign σc) with hsc | hsc <;> (rw [hsr, hsc]; decide)
    | n + 4 => have hle : n + 4 ≤ 3 := by simpa using Fintype.card_le_of_injective r r.injective
               omega
  exact ⟨hsup, isMDS_generatedBy_fromCols_one_iff_nonempty.mpr hsup⟩

/-- `zmodSevenNonGrsMdsParity` is neither projective nor generalized Cauchy, and its systematic
`[6, 3, 4]_7` MDS code is not equal to any `grsCode α v 3` with injective `α`. -/
theorem not_isProjectiveCauchyMatrix_zmodSevenNonGrsMdsParity :
    ¬ IsProjectiveCauchyMatrix zmodSevenNonGrsMdsParity ∧
      ¬ IsGeneralizedCauchyMatrix zmodSevenNonGrsMdsParity ∧
      ∀ (α : Fin 3 ⊕ Fin 3 → ZMod 7) (v : Fin 3 ⊕ Fin 3 → (ZMod 7)ˣ), Function.Injective α →
        (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 7))
          zmodSevenNonGrsMdsParity).generatedBy ≠ grsCode α v 3 := by
  have hnotP : ¬ IsProjectiveCauchyMatrix zmodSevenNonGrsMdsParity := fun hP ↦ by
    have h0 := hP.det_submatrix_reciprocalMatrix_fin_three_eq_zero id id
    simp only [Matrix.submatrix_id_id, det_reciprocalMatrix_zmodSevenNonGrsMdsParity] at h0
    exact (by decide : (2 : ZMod 7) ≠ 0) h0
  have hnotG : ¬ IsGeneralizedCauchyMatrix zmodSevenNonGrsMdsParity :=
    fun hG ↦ hnotP hG.isProjectiveCauchyMatrix
  exact ⟨hnotP, hnotG, fun α v hα hC ↦
    hnotG (exists_grsCode_eq_generatedBy_fromCols_one_iff.mp ⟨α, v, hα, by simpa using hC⟩)⟩

/-- `[1 | zmodSevenNonGrsMdsParity]` generates a `[6, 3, 4]_7` MDS `IsNonReedSolomonCode`. -/
theorem isNonReedSolomonCode_zmodSevenNonGrsMdsParity :
    IsNonReedSolomonCode (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 7))
      zmodSevenNonGrsMdsParity).generatedBy :=
  isNonReedSolomonCode_generatedBy_fromCols_one_of_det_reciprocalMatrix_ne_zero (r := id) (c := id)
    (by rw [Matrix.submatrix_id_id, det_reciprocalMatrix_zmodSevenNonGrsMdsParity]; decide)

/-- Sharpness witness for `Nonempty ((ρ ⊕ τ) ↪ Option F)` when `|τ| < 2` over `ZMod 2`. -/
theorem not_isProjectiveCauchyMatrix_zmodTwoAllOnesThreeOne :
    let A : Matrix (Fin 3) (Fin 1) (ZMod 2) := Matrix.of fun _ _ ↦ 1
    IsSuperregularMatrix A ∧
      IsMDS (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) A).generatedBy ∧
      (∀ (r : Fin 3 ↪ Fin 3) (c : Fin 3 ↪ Fin 1), ((reciprocalMatrix A).submatrix r c).det = 0) ∧
      ¬ IsProjectiveCauchyMatrix A := by
  intro A
  have hsup : IsSuperregularMatrix A := fun s _ c ↦ by
    match s with
    | 0 => simp
    | 1 => simp [A]
    | n + 2 => have hle : n + 2 ≤ 1 := by simpa using Fintype.card_le_of_injective c c.injective
               omega
  refine ⟨hsup, isMDS_generatedBy_fromCols_one_iff_nonempty.mpr hsup, fun _ c ↦ ?_, ?_⟩
  · have hle : 3 ≤ 1 := by simpa using Fintype.card_le_of_injective c c.injective
    omega
  · rintro ⟨_, _, x, y, hxy, _⟩
    have hle := Fintype.card_le_of_injective (Sum.elim x y) hxy; simp at hle

/-- Sharpness witness for `2 × 2` minor nonvanishing: the `3 × 3` all-ones matrix over `ZMod 7`. -/
theorem not_isSuperregularMatrix_zmodSevenAllOnesThree :
    let J : Matrix (Fin 3) (Fin 3) (ZMod 7) := Matrix.of fun _ _ ↦ 1
    Nonempty ((Fin 3 ⊕ Fin 3) ↪ ZMod 7) ∧ (∀ i j, J i j ≠ 0) ∧
      (∀ (r : Fin 3 ↪ Fin 3) (c : Fin 3 ↪ Fin 3), ((reciprocalMatrix J).submatrix r c).det = 0) ∧
      ¬ IsSuperregularMatrix J ∧ ¬ IsGeneralizedCauchyMatrix J := by
  intro J
  have hnot_sup : ¬ IsSuperregularMatrix J := fun hJ ↦
    hJ.two_minor_ne_zero (i₁ := 0) (i₂ := 1) (j₁ := 0) (j₂ := 1) (by decide) (by decide)
      (by simp [J])
  refine ⟨⟨⟨Sum.elim ![0, 1, 2] ![3, 4, 5], by decide⟩⟩, fun _ _ ↦ by simp [J], fun _ _ ↦ ?_,
    hnot_sup, fun hG ↦ hnot_sup hG.isSuperregularMatrix⟩
  exact Matrix.det_zero_of_row_eq (i := (0 : Fin 3)) (j := 1) (by decide)
    (funext fun _ ↦ by simp [J])

end ConcreteWitnesses

end CodingTheory
