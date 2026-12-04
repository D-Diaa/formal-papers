module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Simultaneous Diagonalization via Congruence and Matrix Pencil Positivity Sets

This module develops simultaneous diagonalization via congruence
(`Matrix.IsSimultaneouslyDiagCongruent`) for square matrices over commutative rings, together with
the positive semidefinite and positive definite parameter sets (`Matrix.pencilPosSemidefSet`,
`Matrix.pencilPosDefSet`) of a real symmetric matrix pencil `A + μ • B`.

## Main declarations

* `Matrix.IsSimultaneouslyDiagCongruent`, `Matrix.isSimultaneouslyDiagCongruent_def`,
  `Matrix.isSimultaneouslyDiagCongruent_iff`, `Matrix.IsSimultaneouslyDiagCongruent.symm`,
  `Matrix.IsSimultaneouslyDiagCongruent.congr`,
  `Matrix.IsSimultaneouslyDiagCongruent.submatrix_equiv`,
  `Matrix.IsSimultaneouslyDiagCongruent.add_smul`,
  `Matrix.IsSimultaneouslyDiagCongruent.fromBlocks`: simultaneous diagonalization via congruence
  and its algebraic closure properties.
* `Matrix.pencilPosSemidefSet`, `Matrix.pencilPosSemidefSet_def`,
  `Matrix.mem_pencilPosSemidefSet_iff`, `Matrix.pencilPosDefSet`, `Matrix.pencilPosDefSet_def`,
  `Matrix.mem_pencilPosDefSet_iff`, `Matrix.pencilPosDefSet_subset_pencilPosSemidefSet`:
  positive semidefinite and positive definite pencil intervals.
* `Matrix.IsUnit.pencilPosSemidefSet_transpose_conjugate`,
  `Matrix.IsUnit.pencilPosDefSet_transpose_conjugate`,
  `Matrix.pencilPosSemidefSet_fromBlocks`, `Matrix.pencilPosDefSet_fromBlocks`: congruence and
  block-diagonal invariance of pencil positivity sets.
* `Matrix.convex_pencilPosSemidefSet`, `Matrix.convex_pencilPosDefSet`,
  `Matrix.isClosed_pencilPosSemidefSet`, `Matrix.isOpen_pencilPosDefSet`: topological and
  convexity properties of real matrix pencil positivity sets.
* `Matrix.PosSemidef.isSimultaneouslyDiagCongruent`,
  `Matrix.subsingleton_pencilPosSemidefSet_of_not_isSimultaneouslyDiagCongruent`: any pair of real
  positive semidefinite matrices is simultaneously diagonalizable via congruence, and consequently
  any non-SDC pair admits at most one positive semidefinite pencil parameter.
* `Matrix.exists_isSimultaneouslyDiagCongruent_fin_two`,
  `Matrix.exists_not_isSimultaneouslyDiagCongruent_fin_two`: concrete `Fin 2` non-vacuity and
  sharpness witnesses.
-/

public section

open Filter Set
open scoped Matrix Topology

namespace Matrix

/-! ### Simultaneous Diagonalization via Congruence -/

section SimultaneousDiagCongruence

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- Two square matrices `A, B : Matrix n n R` are **simultaneously diagonalizable via congruence**
(SDC) if there exists an invertible matrix `P : Matrix n n R` such that both `Pᵀ * A * P` and
`Pᵀ * B * P` are diagonal matrices. -/
@[expose] def IsSimultaneouslyDiagCongruent (A B : Matrix n n R) : Prop :=
  ∃ P : Matrix n n R, IsUnit P ∧ ∃ dA dB : n → R,
    Pᵀ * A * P = diagonal dA ∧ Pᵀ * B * P = diagonal dB

/-- Definitional expansion of `Matrix.IsSimultaneouslyDiagCongruent`. -/
theorem isSimultaneouslyDiagCongruent_def (A B : Matrix n n R) :
    IsSimultaneouslyDiagCongruent A B =
      ∃ P : Matrix n n R, IsUnit P ∧ ∃ dA dB : n → R,
        Pᵀ * A * P = diagonal dA ∧ Pᵀ * B * P = diagonal dB := rfl

/-- Characterization of `Matrix.IsSimultaneouslyDiagCongruent`. -/
@[simp, grind =]
theorem isSimultaneouslyDiagCongruent_iff {A B : Matrix n n R} :
    IsSimultaneouslyDiagCongruent A B ↔
      ∃ P : Matrix n n R, IsUnit P ∧ ∃ dA dB : n → R,
        Pᵀ * A * P = diagonal dA ∧ Pᵀ * B * P = diagonal dB := Iff.rfl

/-- Simultaneous diagonalizability via congruence is symmetric in `(A, B)`. -/
theorem IsSimultaneouslyDiagCongruent.symm {A B : Matrix n n R}
    (h : IsSimultaneouslyDiagCongruent A B) : IsSimultaneouslyDiagCongruent B A := by
  obtain ⟨P, hP, dA, dB, hPA, hPB⟩ := h
  exact ⟨P, hP, dB, dA, hPB, hPA⟩

/-- Simultaneous diagonalizability via congruence is preserved under congruence by an invertible
matrix `U`. -/
theorem IsSimultaneouslyDiagCongruent.congr {A B U : Matrix n n R}
    (h : IsSimultaneouslyDiagCongruent A B) (hU : IsUnit U) :
    IsSimultaneouslyDiagCongruent (Uᵀ * A * U) (Uᵀ * B * U) := by
  obtain ⟨P, hP, dA, dB, hPA, hPB⟩ := h
  obtain ⟨u, rfl⟩ := hU
  let uM : Matrix n n R := u
  let uInv : Matrix n n R := (u⁻¹ : (Matrix n n R)ˣ)
  have hu_mul : uM * uInv = 1 := Units.mul_inv u
  have hu_t_mul : uInvᵀ * uMᵀ = 1 := by
    rw [← transpose_mul, hu_mul, transpose_one]
  refine ⟨uInv * P, (Units.isUnit u⁻¹).mul hP, dA, dB, ?_, ?_⟩
  · have h1 : (uInv * P)ᵀ * (uMᵀ * A * uM) * (uInv * P) = Pᵀ * A * P := by
      calc (uInv * P)ᵀ * (uMᵀ * A * uM) * (uInv * P)
          = Pᵀ * (uInvᵀ * uMᵀ) * A * (uM * uInv) * P := by simp only [transpose_mul, mul_assoc]
        _ = Pᵀ * A * P := by rw [hu_t_mul, mul_one, hu_mul, mul_one]
    exact h1.trans hPA
  · have h2 : (uInv * P)ᵀ * (uMᵀ * B * uM) * (uInv * P) = Pᵀ * B * P := by
      calc (uInv * P)ᵀ * (uMᵀ * B * uM) * (uInv * P)
          = Pᵀ * (uInvᵀ * uMᵀ) * B * (uM * uInv) * P := by simp only [transpose_mul, mul_assoc]
        _ = Pᵀ * B * P := by rw [hu_t_mul, mul_one, hu_mul, mul_one]
    exact h2.trans hPB

/-- Simultaneous diagonalizability via congruence is invariant under simultaneous index
permutation. -/
theorem IsSimultaneouslyDiagCongruent.submatrix_equiv {A B : Matrix n n R}
    (h : IsSimultaneouslyDiagCongruent A B) (e : m ≃ n) :
    IsSimultaneouslyDiagCongruent (A.submatrix e e) (B.submatrix e e) := by
  obtain ⟨P, hP, dA, dB, hPA, hPB⟩ := h
  have hsub_mul : ∀ X Y : Matrix n n R,
      (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e := by
    intro X Y
    ext r c
    simp only [submatrix_apply]
    exact (Equiv.sum_comp e fun k ↦ X (e r) k * Y k (e c)).symm
  refine ⟨P.submatrix e e, ?_, dA ∘ e, dB ∘ e, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hP
    let uInv : Matrix n n R := (u⁻¹ : (Matrix n n R)ˣ)
    refine ⟨⟨P.submatrix e e, uInv.submatrix e e, ?_, ?_⟩, rfl⟩
    · rw [← hsub_mul, ← hu]
      have hmul : (u : Matrix n n R) * uInv = 1 := Units.mul_inv u
      rw [hmul]
      ext r c; by_cases hrc : r = c <;> simp [hrc, e.injective.eq_iff, Matrix.one_apply]
    · rw [← hsub_mul, ← hu]
      have hmul : uInv * (u : Matrix n n R) = 1 := Units.inv_mul u
      rw [hmul]
      ext r c; by_cases hrc : r = c <;> simp [hrc, e.injective.eq_iff, Matrix.one_apply]
  · have h1 : ((P.submatrix e e)ᵀ * A.submatrix e e * P.submatrix e e) =
        (Pᵀ * A * P).submatrix e e := by
      rw [hsub_mul, hsub_mul]; rfl
    rw [h1, hPA]
    ext r c; by_cases hrc : r = c <;> simp [hrc, e.injective.eq_iff]
  · have h2 : ((P.submatrix e e)ᵀ * B.submatrix e e * P.submatrix e e) =
        (Pᵀ * B * P).submatrix e e := by
      rw [hsub_mul, hsub_mul]; rfl
    rw [h2, hPB]
    ext r c; by_cases hrc : r = c <;> simp [hrc, e.injective.eq_iff]

/-- Linear combinations of an SDC pair remain SDC with the same congruence matrix. -/
theorem IsSimultaneouslyDiagCongruent.add_smul {A B : Matrix n n R}
    (h : IsSimultaneouslyDiagCongruent A B) (c₁ c₂ : R) :
    IsSimultaneouslyDiagCongruent (A + c₁ • B) (A + c₂ • B) := by
  obtain ⟨P, hP, dA, dB, hPA, hPB⟩ := h
  refine ⟨P, hP, dA + c₁ • dB, dA + c₂ • dB, ?_, ?_⟩
  · calc Pᵀ * (A + c₁ • B) * P = Pᵀ * A * P + c₁ • (Pᵀ * B * P) := by
          simp [mul_add, add_mul]
      _ = diagonal (dA + c₁ • dB) := by
          rw [hPA, hPB]
          ext i j; by_cases hij : i = j <;> simp [hij]
  · calc Pᵀ * (A + c₂ • B) * P = Pᵀ * A * P + c₂ • (Pᵀ * B * P) := by
          simp [mul_add, add_mul]
      _ = diagonal (dA + c₂ • dB) := by
          rw [hPA, hPB]
          ext i j; by_cases hij : i = j <;> simp [hij]

/-- Block-diagonal pairs of SDC matrices are simultaneously diagonalizable via congruence. -/
theorem IsSimultaneouslyDiagCongruent.fromBlocks {A₁ B₁ : Matrix m m R} {A₂ B₂ : Matrix n n R}
    (h₁ : IsSimultaneouslyDiagCongruent A₁ B₁) (h₂ : IsSimultaneouslyDiagCongruent A₂ B₂) :
    IsSimultaneouslyDiagCongruent (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromBlocks B₁ 0 0 B₂) := by
  obtain ⟨P₁, hP₁, dA₁, dB₁, hPA₁, hPB₁⟩ := h₁
  obtain ⟨P₂, hP₂, dA₂, dB₂, hPA₂, hPB₂⟩ := h₂
  refine ⟨Matrix.fromBlocks P₁ 0 0 P₂, ?_, Sum.elim dA₁ dA₂, Sum.elim dB₁ dB₂, ?_, ?_⟩
  · obtain ⟨u₁, hu₁⟩ := hP₁
    obtain ⟨u₂, hu₂⟩ := hP₂
    refine ⟨⟨Matrix.fromBlocks P₁ 0 0 P₂,
      Matrix.fromBlocks (u₁⁻¹ : (Matrix m m R)ˣ) 0 0 (u₂⁻¹ : (Matrix n n R)ˣ), ?_, ?_⟩, rfl⟩
    · rw [← hu₁, ← hu₂, fromBlocks_multiply]
      simp [fromBlocks_one]
    · rw [← hu₁, ← hu₂, fromBlocks_multiply]
      simp [fromBlocks_one]
  · simp [fromBlocks_transpose, fromBlocks_multiply, hPA₁, hPA₂, fromBlocks_diagonal]
  · simp [fromBlocks_transpose, fromBlocks_multiply, hPB₁, hPB₂, fromBlocks_diagonal]

end SimultaneousDiagCongruence

/-! ### Matrix Pencil Positivity Sets -/

section PencilPositivity

variable {m n : Type*}

/-- The **positive semidefinite pencil set** `I_⪰(A, B) = {μ ∈ ℝ | (A + μ • B).PosSemidef}` of a
pair of real square matrices `(A, B)`. -/
@[expose] def pencilPosSemidefSet (A B : Matrix n n ℝ) : Set ℝ :=
  {μ : ℝ | (A + μ • B).PosSemidef}

/-- Definitional expansion of `Matrix.pencilPosSemidefSet`. -/
theorem pencilPosSemidefSet_def (A B : Matrix n n ℝ) :
    pencilPosSemidefSet A B = {μ : ℝ | (A + μ • B).PosSemidef} := rfl

/-- Membership characterization for `Matrix.pencilPosSemidefSet`. -/
@[simp, grind =]
theorem mem_pencilPosSemidefSet_iff {A B : Matrix n n ℝ} {μ : ℝ} :
    μ ∈ pencilPosSemidefSet A B ↔ (A + μ • B).PosSemidef := Iff.rfl

/-- The **positive definite pencil set** `I_≻(A, B) = {μ ∈ ℝ | (A + μ • B).PosDef}` of a pair of
real square matrices `(A, B)`. -/
@[expose] def pencilPosDefSet (A B : Matrix n n ℝ) : Set ℝ :=
  {μ : ℝ | (A + μ • B).PosDef}

/-- Definitional expansion of `Matrix.pencilPosDefSet`. -/
theorem pencilPosDefSet_def (A B : Matrix n n ℝ) :
    pencilPosDefSet A B = {μ : ℝ | (A + μ • B).PosDef} := rfl

/-- Membership characterization for `Matrix.pencilPosDefSet`. -/
@[simp, grind =]
theorem mem_pencilPosDefSet_iff {A B : Matrix n n ℝ} {μ : ℝ} :
    μ ∈ pencilPosDefSet A B ↔ (A + μ • B).PosDef := Iff.rfl

/-- Every positive definite pencil parameter is positive semidefinite. -/
theorem pencilPosDefSet_subset_pencilPosSemidefSet (A B : Matrix n n ℝ) :
    pencilPosDefSet A B ⊆ pencilPosSemidefSet A B :=
  fun _ h ↦ h.posSemidef

/-- Congruence by an invertible real matrix preserves `Matrix.pencilPosSemidefSet`. -/
theorem IsUnit.pencilPosSemidefSet_transpose_conjugate [Fintype n] [DecidableEq n]
    {A B U : Matrix n n ℝ} (hU : IsUnit U) :
    pencilPosSemidefSet (Uᵀ * A * U) (Uᵀ * B * U) = pencilPosSemidefSet A B := by
  ext μ
  simp only [mem_pencilPosSemidefSet_iff]
  have hlin : Uᵀ * A * U + μ • (Uᵀ * B * U) = star U * (A + μ • B) * U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [mul_add, add_mul]
  rw [hlin]
  exact IsUnit.posSemidef_star_left_conjugate_iff hU

/-- Congruence by an invertible real matrix preserves `Matrix.pencilPosDefSet`. -/
theorem IsUnit.pencilPosDefSet_transpose_conjugate [Fintype n] [DecidableEq n]
    {A B U : Matrix n n ℝ} (hU : IsUnit U) :
    pencilPosDefSet (Uᵀ * A * U) (Uᵀ * B * U) = pencilPosDefSet A B := by
  ext μ
  simp only [mem_pencilPosDefSet_iff]
  have hlin : Uᵀ * A * U + μ • (Uᵀ * B * U) = star U * (A + μ • B) * U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [mul_add, add_mul]
  rw [hlin]
  exact IsUnit.posDef_star_left_conjugate_iff hU

private lemma isHermitian_fromBlocks_diag {A₁ : Matrix m m ℝ} {A₂ : Matrix n n ℝ} :
    (Matrix.fromBlocks A₁ 0 0 A₂).IsHermitian ↔ A₁.IsHermitian ∧ A₂.IsHermitian := by
  simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · ext i j; simpa using congr_fun₂ h (Sum.inl i) (Sum.inl j)
  · ext i j; simpa using congr_fun₂ h (Sum.inr i) (Sum.inr j)
  · ext (i | i) (j | j)
    · exact congr_fun₂ h1 i j
    · simp
    · simp
    · exact congr_fun₂ h2 i j

/-- The positive semidefinite set of a block-diagonal pencil is the intersection of the block
positive semidefinite sets. -/
theorem pencilPosSemidefSet_fromBlocks [Finite m] [Finite n]
    (A₁ B₁ : Matrix m m ℝ) (A₂ B₂ : Matrix n n ℝ) :
    pencilPosSemidefSet (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromBlocks B₁ 0 0 B₂) =
      pencilPosSemidefSet A₁ B₁ ∩ pencilPosSemidefSet A₂ B₂ := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  ext μ
  simp only [mem_pencilPosSemidefSet_iff, mem_inter_iff, fromBlocks_smul, smul_zero,
    fromBlocks_add, add_zero, posSemidef_iff_dotProduct_mulVec, isHermitian_fromBlocks_diag,
    star_trivial]
  refine ⟨fun ⟨⟨h1, h2⟩, hq⟩ ↦ ⟨⟨h1, fun x ↦ ?_⟩, ⟨h2, fun y ↦ ?_⟩⟩,
    fun ⟨⟨h1, hq1⟩, ⟨h2, hq2⟩⟩ ↦ ⟨⟨h1, h2⟩, fun z ↦ ?_⟩⟩
  · have h := hq (Sum.elim x 0)
    simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at h
    simpa [dotProduct, Fintype.sum_sum_type] using h
  · have h := hq (Sum.elim 0 y)
    simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at h
    simpa [dotProduct, Fintype.sum_sum_type] using h
  · have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hz]
    simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact add_nonneg (hq1 (z ∘ Sum.inl)) (hq2 (z ∘ Sum.inr))

/-- The positive definite set of a block-diagonal pencil is the intersection of the block positive
definite sets. -/
theorem pencilPosDefSet_fromBlocks [Finite m] [Finite n]
    (A₁ B₁ : Matrix m m ℝ) (A₂ B₂ : Matrix n n ℝ) :
    pencilPosDefSet (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromBlocks B₁ 0 0 B₂) =
      pencilPosDefSet A₁ B₁ ∩ pencilPosDefSet A₂ B₂ := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  ext μ
  simp only [mem_pencilPosDefSet_iff, mem_inter_iff, fromBlocks_smul, smul_zero,
    fromBlocks_add, add_zero, posDef_iff_dotProduct_mulVec, isHermitian_fromBlocks_diag,
    star_trivial]
  refine ⟨fun ⟨⟨h1, h2⟩, hq⟩ ↦ ⟨⟨h1, fun x hx ↦ ?_⟩, ⟨h2, fun y hy ↦ ?_⟩⟩,
    fun ⟨⟨h1, hq1⟩, ⟨h2, hq2⟩⟩ ↦ ⟨⟨h1, h2⟩, fun z hz ↦ ?_⟩⟩
  · have hne : (Sum.elim x (0 : n → ℝ)) ≠ 0 :=
      fun h ↦ hx (by ext i; exact congr_fun h (Sum.inl i))
    have h := hq hne
    simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at h
    simpa [dotProduct, Fintype.sum_sum_type] using h
  · have hne : (Sum.elim (0 : m → ℝ) y) ≠ 0 :=
      fun h ↦ hy (by ext j; exact congr_fun h (Sum.inr j))
    have h := hq hne
    simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at h
    simpa [dotProduct, Fintype.sum_sum_type] using h
  · have hz' : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hz']
    simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
    by_cases h1z : z ∘ Sum.inl = 0
    · have h2z : z ∘ Sum.inr ≠ 0 := fun h2z ↦ hz (by rw [hz', h1z, h2z]; ext (i | j) <;> rfl)
      rw [h1z]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      exact hq2 h2z
    · by_cases h2z : z ∘ Sum.inr = 0
      · rw [h2z]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        exact hq1 h1z
      · exact add_pos (hq1 h1z) (hq2 h2z)

/-- `Matrix.pencilPosSemidefSet A B` is a convex subset of `ℝ`. -/
theorem convex_pencilPosSemidefSet (A B : Matrix n n ℝ) :
    Convex ℝ (pencilPosSemidefSet A B) := by
  intro μ₁ h₁ μ₂ h₂ a b ha hb hab
  simp only [mem_pencilPosSemidefSet_iff, smul_eq_mul] at h₁ h₂ ⊢
  have hcomb : A + (a * μ₁ + b * μ₂) • B = a • (A + μ₁ • B) + b • (A + μ₂ • B) := by
    calc A + (a * μ₁ + b * μ₂) • B
        = (a + b) • A + (a * μ₁ + b * μ₂) • B := by rw [hab, one_smul]
      _ = a • (A + μ₁ • B) + b • (A + μ₂ • B) := by
          simp only [add_smul, smul_add, mul_smul]
          abel
  rw [hcomb]
  exact (h₁.smul ha).add (h₂.smul hb)

/-- `Matrix.pencilPosDefSet A B` is a convex subset of `ℝ`. -/
theorem convex_pencilPosDefSet (A B : Matrix n n ℝ) :
    Convex ℝ (pencilPosDefSet A B) := by
  intro μ₁ h₁ μ₂ h₂ a b ha hb hab
  simp only [mem_pencilPosDefSet_iff, smul_eq_mul] at h₁ h₂ ⊢
  have hcomb : A + (a * μ₁ + b * μ₂) • B = a • (A + μ₁ • B) + b • (A + μ₂ • B) := by
    calc A + (a * μ₁ + b * μ₂) • B
        = (a + b) • A + (a * μ₁ + b * μ₂) • B := by rw [hab, one_smul]
      _ = a • (A + μ₁ • B) + b • (A + μ₂ • B) := by
          simp only [add_smul, smul_add, mul_smul]
          abel
  rw [hcomb]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    rw [hab, zero_smul, zero_add, one_smul]
    exact h₂
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab
      rw [hab, zero_smul, add_zero, one_smul]
      exact h₁
    · exact (h₁.smul ha').add (h₂.smul hb')

/-- `Matrix.pencilPosSemidefSet A B` is a closed subset of `ℝ`. -/
theorem isClosed_pencilPosSemidefSet [Finite n] (A B : Matrix n n ℝ) :
    IsClosed (pencilPosSemidefSet A B) := by
  let _ := Fintype.ofFinite n
  have heq : pencilPosSemidefSet A B =
      {μ : ℝ | (A + μ • B).IsHermitian} ∩
        ⋂ x : n → ℝ, {μ : ℝ | 0 ≤ star x ⬝ᵥ ((A + μ • B) *ᵥ x)} := by
    ext μ
    simp [posSemidef_iff_dotProduct_mulVec]
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_iInter fun x ↦ ?_)
  · have hHerm : {μ : ℝ | (A + μ • B).IsHermitian} =
        ⋂ i : n, ⋂ j : n, {μ : ℝ | (A + μ • B) j i = (A + μ • B) i j} := by
      ext μ
      simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j ↦ congr_fun₂ h i j, fun h ↦ Matrix.ext fun i j ↦ h i j⟩
    rw [hHerm]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
    · change Continuous fun μ : ℝ ↦ A j i + μ * B j i
      fun_prop
    · change Continuous fun μ : ℝ ↦ A i j + μ * B i j
      fun_prop
  · refine isClosed_le continuous_const ?_
    simp only [star_trivial, dotProduct, mulVec]
    fun_prop

private lemma abs_dotProduct_mulVec_le_two_mul_entry_sum [Fintype n]
    (B : Matrix n n ℝ) (x : n → ℝ) :
    |x ⬝ᵥ B *ᵥ x| ≤ (2 * ∑ i : n, ∑ j : n, |B i j|) * ∑ i : n, x i ^ 2 := by
  have hterm : ∀ i j : n, |x i * (B i j * x j)| ≤ |B i j| * (x i ^ 2 + x j ^ 2) := by
    intro i j
    rw [abs_mul, abs_mul, mul_comm |B i j|, ← mul_assoc]
    have hxy : |x i| * |x j| ≤ x i ^ 2 + x j ^ 2 := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), abs_nonneg (x i),
        abs_nonneg (x j)]
    calc |x i| * |x j| * |B i j| = |B i j| * (|x i| * |x j|) := mul_comm _ _
      _ ≤ |B i j| * (x i ^ 2 + x j ^ 2) := mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
  calc |x ⬝ᵥ B *ᵥ x|
      = |∑ i : n, ∑ j : n, x i * (B i j * x j)| := by
          simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i : n, ∑ j : n, |x i * (B i j * x j)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : n, ∑ j : n, |B i j| * (2 * ∑ k : n, x k ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          refine (hterm i j).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          have h1 := Finset.single_le_sum (f := fun k : n ↦ x k ^ 2) (fun k _ ↦ sq_nonneg (x k))
            (Finset.mem_univ i)
          have h2 := Finset.single_le_sum (f := fun k : n ↦ x k ^ 2) (fun k _ ↦ sq_nonneg (x k))
            (Finset.mem_univ j)
          linarith
    _ = (2 * ∑ i : n, ∑ j : n, |B i j|) * ∑ k : n, x k ^ 2 := by
          simp_rw [← Finset.sum_mul]
          ring

private lemma exists_pos_mul_sum_sq_le_of_posDef [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * ∑ i : n, x i ^ 2 ≤ x ⬝ᵥ M *ᵥ x := by
  classical
  by_cases hEmpty : IsEmpty n
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    simp
  · have : Nonempty n := not_isEmpty_iff.mp hEmpty
    let c : ℝ := ⨅ i : n, hM.1.eigenvalues i
    have hc_pos : 0 < c := by
      rw [Finite.lt_ciInf_iff]
      exact fun i ↦ hM.eigenvalues_pos i
    refine ⟨c, hc_pos, fun x ↦ ?_⟩
    let U : Matrix n n ℝ := hM.1.eigenvectorUnitary
    have hUU : U * Uᵀ = 1 := by
      have h1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    let y : n → ℝ := Uᵀ *ᵥ x
    have hy_sq : ∑ i : n, y i ^ 2 = ∑ i : n, x i ^ 2 := by
      have hdot : y ⬝ᵥ y = x ⬝ᵥ x := by
        calc y ⬝ᵥ y = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := rfl
          _ = (x ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ x) := by rw [mulVec_transpose]
          _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) := (dotProduct_mulVec x U (Uᵀ *ᵥ x)).symm
          _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [mulVec_mulVec]
          _ = x ⬝ᵥ x := by rw [hUU, one_mulVec]
      simpa [dotProduct, sq] using hdot
    have hspec : x ⬝ᵥ M *ᵥ x = ∑ i : n, hM.1.eigenvalues i * y i ^ 2 := by
      have hM_eq : M = U * diagonal hM.1.eigenvalues * Uᵀ := by
        have hsp := hM.1.spectral_theorem
        simpa [U, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hsp
      calc x ⬝ᵥ M *ᵥ x
          = x ⬝ᵥ ((U * diagonal hM.1.eigenvalues * Uᵀ) *ᵥ x) := by
              rw [show M *ᵥ x = (U * diagonal hM.1.eigenvalues * Uᵀ) *ᵥ x from
                congrArg (· *ᵥ x) hM_eq]
        _ = (x ᵥ* U) ⬝ᵥ (diagonal hM.1.eigenvalues *ᵥ (Uᵀ *ᵥ x)) := by
              rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
        _ = y ⬝ᵥ (diagonal hM.1.eigenvalues *ᵥ y) := by
              rw [← mulVec_transpose U x]
        _ = ∑ i : n, hM.1.eigenvalues i * y i ^ 2 := by
              simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
    rw [hspec, ← hy_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) i) (sq_nonneg _)

/-- `Matrix.pencilPosDefSet A B` is an open subset of `ℝ` whenever `B` is Hermitian. -/
theorem isOpen_pencilPosDefSet [Finite n] {A B : Matrix n n ℝ}
    (hB : B.IsHermitian) :
    IsOpen (pencilPosDefSet A B) := by
  let _ := Fintype.ofFinite n
  rw [isOpen_iff_mem_nhds]
  intro μ₀ hμ₀
  simp only [mem_pencilPosDefSet_iff] at hμ₀
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_sum_sq_le_of_posDef hμ₀
  let C : ℝ := 2 * ∑ i : n, ∑ j : n, |B i j|
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let δ : ℝ := c / (C + 1)
  have hδ_pos : 0 < δ := div_pos hc_pos (by linarith)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds μ₀ hδ_pos) fun μ hμ ↦ ?_
  rw [Metric.mem_ball, Real.dist_eq] at hμ
  simp only [mem_pencilPosDefSet_iff, posDef_iff_dotProduct_mulVec]
  have hdecomp : A + μ • B = (A + μ₀ • B) + (μ - μ₀) • B := by
    rw [sub_smul]
    abel
  have hB_smul : ((μ - μ₀) • B).IsHermitian := by
    simpa [IsHermitian, conjTranspose_smul] using congrArg ((μ - μ₀) • ·) hB.eq
  refine ⟨hdecomp ▸ hμ₀.1.add hB_smul, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [hdecomp, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hsum_pos : 0 < ∑ i : n, x i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hB_abs : |(μ - μ₀) * (x ⬝ᵥ B *ᵥ x)| ≤ |μ - μ₀| * (C * ∑ i : n, x i ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le_two_mul_entry_sum B x) (abs_nonneg _)
  have hdelta_mul : |μ - μ₀| * C < c := by
    have hlt : |μ - μ₀| * C ≤ δ * C := mul_le_mul_of_nonneg_right hμ.le hC_nonneg
    have hδC : δ * C < c := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have h1 := hc_bound x
  have h2 := neg_abs_le ((μ - μ₀) * (x ⬝ᵥ B *ᵥ x))
  nlinarith

end PencilPositivity

/-! ### Positive Semidefinite Pairs Are Simultaneously Diagonalizable via Congruence -/

section PosSemidefSDC

private lemma eq_zero_of_fromBlocks_posSemidef_zero {p q : Type*} [Finite p] [Finite q]
    {A₁ : Matrix p p ℝ} {E : Matrix p q ℝ}
    (h : (Matrix.fromBlocks A₁ E Eᵀ (0 : Matrix q q ℝ)).PosSemidef) : E = 0 := by
  classical
  let _ := Fintype.ofFinite p
  let _ := Fintype.ofFinite q
  ext i j
  by_contra hij
  let t : ℝ := -(|A₁ i i| + 1) / (2 * E i j)
  let x : p ⊕ q → ℝ := Sum.elim (Pi.single i (1 : ℝ) : p → ℝ) (Pi.single j t : q → ℝ)
  have hq := h.dotProduct_mulVec_nonneg x
  simp only [star_trivial, x, fromBlocks_mulVec, zero_mulVec, add_zero, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Pi.add_apply, mul_add, Finset.sum_add_distrib] at hq
  have h11 : (∑ a : p, (Pi.single i (1 : ℝ) : p → ℝ) a *
      (A₁ *ᵥ (Pi.single i (1 : ℝ) : p → ℝ)) a) = A₁ i i := by
    simp only [mulVec, dotProduct, Pi.single_apply, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
      _root_.mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h12 : (∑ a : p, (Pi.single i (1 : ℝ) : p → ℝ) a *
      (E *ᵥ (Pi.single j t : q → ℝ)) a) = E i j * t := by
    simp only [mulVec, dotProduct, Pi.single_apply, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h21 : (∑ b : q, (Pi.single j t : q → ℝ) b *
      (Eᵀ *ᵥ (Pi.single i (1 : ℝ) : p → ℝ)) b) = t * E i j := by
    simp only [mulVec, dotProduct, transpose_apply, Pi.single_apply, ite_mul, zero_mul, mul_ite,
      mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h11, h12, h21] at hq
  have ht_val : 2 * E i j * t = -(|A₁ i i| + 1) := by
    dsimp [t]
    exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hij)
  have habs := le_abs_self (A₁ i i)
  linarith

private lemma exists_equiv_posSemidef_diag_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosSemidef) :
    ∃ (p r : ℕ) (e : Fin p ⊕ Fin r ≃ Fin k) (U : Matrix (Fin k) (Fin k) ℝ) (d : Fin p → ℝ),
      IsUnit U ∧ (∀ i, 0 < d i) ∧
      (Uᵀ * M * U).submatrix e e =
        Matrix.fromBlocks (diagonal d) 0 0 (0 : Matrix (Fin r) (Fin r) ℝ) := by
  classical
  let U0 : Matrix (Fin k) (Fin k) ℝ := hM.1.eigenvectorUnitary
  have hU0_orth : U0ᵀ * U0 = 1 := by
    have h1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
    simpa [U0, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hU0_unit : IsUnit U0 := ⟨⟨U0, U0ᵀ, by
    have h1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
    simpa [U0, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1,
    hU0_orth⟩, rfl⟩
  have hU0_diag : U0ᵀ * M * U0 = diagonal hM.1.eigenvalues := by
    have hspec : M = U0 * diagonal hM.1.eigenvalues * U0ᵀ := by
      have hsp := hM.1.spectral_theorem
      simpa [U0, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hsp
    calc U0ᵀ * M * U0 = (U0ᵀ * U0) * diagonal hM.1.eigenvalues * (U0ᵀ * U0) := by
          rw [show U0ᵀ * M * U0 = U0ᵀ * (U0 * diagonal hM.1.eigenvalues * U0ᵀ) * U0 from
            congrArg (fun X ↦ U0ᵀ * X * U0) hspec]
          simp only [mul_assoc]
      _ = diagonal hM.1.eigenvalues := by rw [hU0_orth, one_mul, mul_one]
  let P : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < hM.1.eigenvalues i
  let ePos : Fin P.card ≃ {i : Fin k // i ∈ P} := P.equivFin.symm
  let eZero : Fin Pᶜ.card ≃ {i : Fin k // i ∉ P} :=
    Pᶜ.equivFin.symm.trans (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  let e : Fin P.card ⊕ Fin Pᶜ.card ≃ Fin k :=
    (ePos.sumCongr eZero).trans (Equiv.sumCompl (· ∈ P))
  refine ⟨P.card, Pᶜ.card, e, U0, fun i ↦ hM.1.eigenvalues (ePos i).1, hU0_unit, ?_, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (ePos i).2).2
  · rw [hU0_diag]
    ext (i | i) (j | j)
    · dsimp only [submatrix_apply, fromBlocks_apply₁₁]
      change diagonal hM.1.eigenvalues (ePos i).1 (ePos j).1 = diagonal _ i j
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (ePos i).1 ≠ (ePos j).1 := Subtype.val_injective.ne (ePos.injective.ne hij)
        simp [hij, hne]
    · have hne : e (Sum.inl i) ≠ e (Sum.inr j) := e.injective.ne (by simp)
      simp [hne]
    · have hne : e (Sum.inr i) ≠ e (Sum.inl j) := e.injective.ne (by simp)
      simp [hne]
    · have he_inr : ∀ a : Fin Pᶜ.card, e (Sum.inr a) = (eZero a).1 := fun _ ↦ rfl
      by_cases hij : i = j
      · subst hij
        have hnotpos : ¬ 0 < hM.1.eigenvalues (eZero i).1 :=
          fun hlt ↦ (eZero i).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have hnonneg := hM.eigenvalues_nonneg (eZero i).1
        have hzero : hM.1.eigenvalues (eZero i).1 = 0 := le_antisymm (not_lt.mp hnotpos) hnonneg
        simp [he_inr, hzero]
      · have hne : e (Sum.inr i) ≠ e (Sum.inr j) := e.injective.ne (Sum.inr_injective.ne hij)
        simp [hne]

private lemma isSimultaneouslyDiagCongruent_fin_of_posSemidef {k : ℕ}
    {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsSimultaneouslyDiagCongruent A B := by
  classical
  obtain ⟨p, r, e₁, U₁, d₁, hU₁, hd₁_pos, hB₁⟩ := exists_equiv_posSemidef_diag_zero hB
  let B₁ : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ :=
    Matrix.fromBlocks (diagonal d₁) 0 0 (0 : Matrix (Fin r) (Fin r) ℝ)
  let A₁ : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ := (U₁ᵀ * A * U₁).submatrix e₁ e₁
  have hA₁_psd : A₁.PosSemidef := by
    have hconj : (U₁ᵀ * A * U₁).PosSemidef := by
      have h1 := (IsUnit.posSemidef_star_left_conjugate_iff hU₁).mpr hA
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    exact hconj.submatrix e₁
  let S₁ : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ :=
    diagonal (Sum.elim (fun i : Fin p ↦ (Real.sqrt (d₁ i))⁻¹) (fun _ : Fin r ↦ 1))
  have hS₁_unit : IsUnit S₁ := by
    rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun x _ ↦ ?_
    rcases x with i | j
    · exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (hd₁_pos i))
    · exact one_ne_zero
  let B₂ : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ := S₁ᵀ * B₁ * S₁
  have hB₂_eq : B₂ = Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0 := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij
        suffices h : (Real.sqrt (d₁ i))⁻¹ * d₁ i * (Real.sqrt (d₁ i))⁻¹ = 1 by
          simpa [B₂, B₁, S₁] using h
        calc (Real.sqrt (d₁ i))⁻¹ * d₁ i * (Real.sqrt (d₁ i))⁻¹
            = d₁ i * ((Real.sqrt (d₁ i))⁻¹ * (Real.sqrt (d₁ i))⁻¹) := by ring
          _ = d₁ i * (d₁ i)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (hd₁_pos i).le]
          _ = 1 := mul_inv_cancel₀ (hd₁_pos i).ne'
      · simp [B₂, B₁, S₁, hij]
    · simp [B₂, B₁, S₁]
    · simp [B₂, B₁, S₁]
    · simp [B₂, B₁, S₁]
  let A₂ : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ := S₁ᵀ * A₁ * S₁
  have hA₂_psd : A₂.PosSemidef := by
    have h1 := (IsUnit.posSemidef_star_left_conjugate_iff hS₁_unit).mpr hA₁_psd
    simpa [A₂, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  let M₁ : Matrix (Fin p) (Fin p) ℝ := A₂.submatrix Sum.inl Sum.inl
  let M₂ : Matrix (Fin p) (Fin r) ℝ := A₂.submatrix Sum.inl Sum.inr
  let M₃ : Matrix (Fin r) (Fin r) ℝ := A₂.submatrix Sum.inr Sum.inr
  have hA₂_blocks : A₂ = Matrix.fromBlocks M₁ M₂ M₂ᵀ M₃ := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simpa [M₂] using congr_fun₂ hA₂_psd.1.eq (Sum.inl j) (Sum.inr i)
    · rfl
  have hM₃_psd : M₃.PosSemidef := hA₂_psd.submatrix Sum.inr
  obtain ⟨s, t, e₂, U₂, d₂, hU₂, hd₂_pos, hM₃_diag⟩ := exists_equiv_posSemidef_diag_zero hM₃_psd
  let W₂ : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ := Matrix.fromBlocks 1 0 0 U₂
  have hW₂_unit : IsUnit W₂ := by
    obtain ⟨u₂, hu₂⟩ := hU₂
    refine ⟨⟨W₂, Matrix.fromBlocks 1 0 0 (u₂⁻¹ : (Matrix (Fin r) (Fin r) ℝ)ˣ), ?_, ?_⟩, rfl⟩
    · dsimp [W₂]; rw [← hu₂, fromBlocks_multiply]; simp [fromBlocks_one]
    · dsimp [W₂]; rw [← hu₂, fromBlocks_multiply]; simp [fromBlocks_one]
  let e_assoc : (Fin p ⊕ Fin s) ⊕ Fin t ≃ Fin p ⊕ Fin r :=
    (Equiv.sumAssoc (Fin p) (Fin s) (Fin t)).trans ((Equiv.refl (Fin p)).sumCongr e₂)
  let B₃ : Matrix ((Fin p ⊕ Fin s) ⊕ Fin t) ((Fin p ⊕ Fin s) ⊕ Fin t) ℝ :=
    (W₂ᵀ * B₂ * W₂).submatrix e_assoc e_assoc
  let A₃ : Matrix ((Fin p ⊕ Fin s) ⊕ Fin t) ((Fin p ⊕ Fin s) ⊕ Fin t) ℝ :=
    (W₂ᵀ * A₂ * W₂).submatrix e_assoc e_assoc
  have hA₃_psd : A₃.PosSemidef := by
    have h1 := (IsUnit.posSemidef_star_left_conjugate_iff hW₂_unit).mpr hA₂_psd
    have h2 : (W₂ᵀ * A₂ * W₂).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    exact h2.submatrix e_assoc
  let E₁ : Matrix (Fin p) (Fin s) ℝ := (M₂ * U₂).submatrix id (e₂ ∘ Sum.inl)
  let E₂ : Matrix (Fin p) (Fin t) ℝ := (M₂ * U₂).submatrix id (e₂ ∘ Sum.inr)
  let Off : Matrix (Fin p ⊕ Fin s) (Fin t) ℝ :=
    Matrix.of (Sum.elim E₂ (0 : Matrix (Fin s) (Fin t) ℝ))
  have hB₃_eq : B₃ = Matrix.fromBlocks
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0) 0 0 0 := by
    dsimp [B₃, W₂]
    rw [hB₂_eq, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    ext ((i | i) | i) ((j | j) | j) <;> simp [e_assoc]
  have hA₃_eq : A₃ = Matrix.fromBlocks (Matrix.fromBlocks M₁ E₁ E₁ᵀ (diagonal d₂))
      Off Offᵀ (0 : Matrix (Fin t) (Fin t) ℝ) := by
    have hconj : W₂ᵀ * A₂ * W₂ =
        Matrix.fromBlocks M₁ (M₂ * U₂) (U₂ᵀ * M₂ᵀ) (U₂ᵀ * M₃ * U₂) := by
      dsimp [W₂]
      rw [hA₂_blocks, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp [mul_assoc]
    dsimp [A₃]
    rw [hconj]
    ext ((i | i) | i) ((j | j) | j)
    · rfl
    · simp [e_assoc, E₁]
    · rfl
    · simp [e_assoc, E₁]
    · have h0 := congr_fun₂ hM₃_diag (Sum.inl i) (Sum.inl j)
      simpa [e_assoc] using h0
    · have h0 := congr_fun₂ hM₃_diag (Sum.inl i) (Sum.inr j)
      simp only [submatrix_apply, fromBlocks_apply₁₂] at h0
      exact h0
    · have htr : (U₂ᵀ * M₂ᵀ) (e₂ (Sum.inr i)) j = (M₂ * U₂) j (e₂ (Sum.inr i)) := by
        rw [← transpose_mul]; rfl
      exact htr
    · have h0 := congr_fun₂ hM₃_diag (Sum.inr i) (Sum.inl j)
      simp only [submatrix_apply, fromBlocks_apply₂₁] at h0
      exact h0
    · have h0 := congr_fun₂ hM₃_diag (Sum.inr i) (Sum.inr j)
      simpa [e_assoc] using h0
  have hOff_zero : Off = 0 := by
    have hA₃_psd' := hA₃_psd
    rw [hA₃_eq] at hA₃_psd'
    exact eq_zero_of_fromBlocks_posSemidef_zero hA₃_psd'
  let Λinv : Matrix (Fin s) (Fin s) ℝ := diagonal fun j : Fin s ↦ (d₂ j)⁻¹
  let G : Matrix (Fin p ⊕ Fin s) (Fin p ⊕ Fin s) ℝ :=
    Matrix.fromBlocks 1 0 (-(Λinv * E₁ᵀ)) 1
  have hG_unit : IsUnit G := by
    refine ⟨⟨G, Matrix.fromBlocks 1 0 (Λinv * E₁ᵀ) 1, ?_, ?_⟩, rfl⟩
    · simp [G, fromBlocks_multiply, fromBlocks_one]
    · simp [G, fromBlocks_multiply, fromBlocks_one]
  let S_schur : Matrix (Fin p) (Fin p) ℝ := M₁ - E₁ * Λinv * E₁ᵀ
  have hS_symm : S_schur.IsSymm := by
    have hM₁_symm : M₁.IsSymm := hA₂_psd.1.submatrix Sum.inl
    have hΛ_symm : Λinv.IsSymm := isSymm_diagonal _
    dsimp [S_schur]
    rw [IsSymm, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hM₁_symm.eq,
      hΛ_symm.eq, Matrix.mul_assoc]
  have hS_herm : S_schur.IsHermitian := by
    rw [IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS_symm
  let R : Matrix (Fin p) (Fin p) ℝ := hS_herm.eigenvectorUnitary
  have hR_orth : Rᵀ * R = 1 := by
    have h1 := Unitary.coe_star_mul_self hS_herm.eigenvectorUnitary
    simpa [R, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hR_unit : IsUnit R := ⟨⟨R, Rᵀ, by
    have h1 := Unitary.coe_mul_star_self hS_herm.eigenvectorUnitary
    simpa [R, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1,
    hR_orth⟩, rfl⟩
  have hR_diag : Rᵀ * S_schur * R = diagonal hS_herm.eigenvalues := by
    have hspec : S_schur = R * diagonal hS_herm.eigenvalues * Rᵀ := by
      have hsp := hS_herm.spectral_theorem
      simpa [R, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hsp
    calc Rᵀ * S_schur * R = (Rᵀ * R) * diagonal hS_herm.eigenvalues * (Rᵀ * R) := by
          rw [show Rᵀ * S_schur * R = Rᵀ * (R * diagonal hS_herm.eigenvalues * Rᵀ) * R from
            congrArg (fun X ↦ Rᵀ * X * R) hspec]
          simp only [mul_assoc]
      _ = diagonal hS_herm.eigenvalues := by rw [hR_orth, one_mul, mul_one]
  have hsdc_ps : IsSimultaneouslyDiagCongruent
      (Matrix.fromBlocks M₁ E₁ E₁ᵀ (diagonal d₂))
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0) := by
    have hsdc_schur : IsSimultaneouslyDiagCongruent
        (Matrix.fromBlocks S_schur 0 0 (diagonal d₂))
        (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0) := by
      refine ⟨Matrix.fromBlocks R 0 0 1, ?_, Sum.elim hS_herm.eigenvalues d₂,
        Sum.elim (fun _ ↦ 1) (fun _ ↦ 0), ?_, ?_⟩
      · obtain ⟨uR, huR⟩ := hR_unit
        refine ⟨⟨Matrix.fromBlocks R 0 0 1,
          Matrix.fromBlocks (uR⁻¹ : (Matrix (Fin p) (Fin p) ℝ)ˣ) 0 0 1, ?_, ?_⟩, rfl⟩
        · rw [← huR]; simp [fromBlocks_multiply, fromBlocks_one]
        · rw [← huR]; simp [fromBlocks_multiply, fromBlocks_one]
      · simp [fromBlocks_transpose, fromBlocks_multiply, hR_diag, fromBlocks_diagonal]
      · rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
        simp only [transpose_zero, transpose_one, one_mul, mul_one, Matrix.mul_zero,
          Matrix.zero_mul, add_zero]
        rw [hR_orth]
        ext (i | i) (j | j)
        · by_cases hij : i = j <;> simp [hij]
        · simp
        · simp
        · by_cases hij : i = j <;> simp [hij]
    have hG_A : Gᵀ * Matrix.fromBlocks M₁ E₁ E₁ᵀ (diagonal d₂) * G =
        Matrix.fromBlocks S_schur 0 0 (diagonal d₂) := by
      have hΛ_symm : Λinv.IsSymm := isSymm_diagonal _
      have htr : (-(Λinv * E₁ᵀ))ᵀ = -(E₁ * Λinv) := by
        rw [transpose_neg, transpose_mul, transpose_transpose, hΛ_symm.eq]
      have hΛd : diagonal d₂ * Λinv = 1 := by
        dsimp [Λinv]
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1; ext j
        exact mul_inv_cancel₀ (hd₂_pos j).ne'
      have hΛd' : Λinv * diagonal d₂ = 1 := by
        dsimp [Λinv]
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1; ext j
        exact inv_mul_cancel₀ (hd₂_pos j).ne'
      dsimp [G, S_schur]
      rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp only [transpose_zero, transpose_one, htr, one_mul, mul_one, Matrix.one_mul,
        Matrix.mul_one]
      congr 1
      · have hzero : E₁ + -(E₁ * Λinv) * diagonal d₂ = 0 := by
          rw [Matrix.neg_mul, Matrix.mul_assoc E₁, hΛd', Matrix.mul_one, add_neg_cancel]
        rw [hzero, Matrix.zero_mul, add_zero, sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_assoc]
      · simp only [Matrix.mul_zero, zero_add]
        rw [Matrix.neg_mul, Matrix.mul_assoc E₁, hΛd', Matrix.mul_one, add_neg_cancel]
      · simp only [Matrix.zero_mul, zero_add, Matrix.mul_neg]
        rw [← Matrix.mul_assoc (diagonal d₂), hΛd, Matrix.one_mul, add_neg_cancel]
      · simp
    have hG_B : Gᵀ * Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0 * G =
        Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0 := by
      dsimp [G]
      rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
      simp
    rw [← hG_A, ← hG_B] at hsdc_schur
    obtain ⟨uG, huG⟩ := hG_unit
    let uGInv : Matrix (Fin p ⊕ Fin s) (Fin p ⊕ Fin s) ℝ := (uG⁻¹ : (Matrix _ _ ℝ)ˣ)
    have hsdc_back := hsdc_schur.congr (Units.isUnit uG⁻¹)
    have hbackA : uGInvᵀ * (Gᵀ * Matrix.fromBlocks M₁ E₁ E₁ᵀ (diagonal d₂) * G) * uGInv =
        Matrix.fromBlocks M₁ E₁ E₁ᵀ (diagonal d₂) := by
      rw [← huG]
      calc uGInvᵀ * ((uG : Matrix _ _ ℝ)ᵀ *
              Matrix.fromBlocks M₁ E₁ E₁ᵀ (diagonal d₂) * (uG : Matrix _ _ ℝ)) * uGInv
          = (uGInvᵀ * (uG : Matrix _ _ ℝ)ᵀ) *
              Matrix.fromBlocks M₁ E₁ E₁ᵀ (diagonal d₂) *
              ((uG : Matrix _ _ ℝ) * uGInv) := by simp only [mul_assoc]
        _ = Matrix.fromBlocks M₁ E₁ E₁ᵀ (diagonal d₂) := by
              have hL : uGInvᵀ * (uG : Matrix _ _ ℝ)ᵀ = 1 := by
                rw [← transpose_mul]; change ((uG : Matrix _ _ ℝ) * uGInv)ᵀ = 1
                rw [Units.mul_inv, transpose_one]
              have hR : (uG : Matrix _ _ ℝ) * uGInv = 1 := Units.mul_inv uG
              rw [hL, one_mul, hR, mul_one]
    have hbackB :
        uGInvᵀ * (Gᵀ * Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0 * G) * uGInv =
        Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0 := by
      rw [← huG]
      calc uGInvᵀ * ((uG : Matrix _ _ ℝ)ᵀ *
              Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0 * (uG : Matrix _ _ ℝ)) * uGInv
          = (uGInvᵀ * (uG : Matrix _ _ ℝ)ᵀ) *
              Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0 *
              ((uG : Matrix _ _ ℝ) * uGInv) := by simp only [mul_assoc]
        _ = Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 0 := by
              have hL : uGInvᵀ * (uG : Matrix _ _ ℝ)ᵀ = 1 := by
                rw [← transpose_mul]; change ((uG : Matrix _ _ ℝ) * uGInv)ᵀ = 1
                rw [Units.mul_inv, transpose_one]
              have hR : (uG : Matrix _ _ ℝ) * uGInv = 1 := Units.mul_inv uG
              rw [hL, one_mul, hR, mul_one]
    rwa [hbackA, hbackB] at hsdc_back
  have hsdc_zero_t : IsSimultaneouslyDiagCongruent (0 : Matrix (Fin t) (Fin t) ℝ) 0 :=
    ⟨1, isUnit_one, 0, 0, by simp, by simp⟩
  have hsdc_A₃B₃ : IsSimultaneouslyDiagCongruent A₃ B₃ := by
    rw [hA₃_eq, hB₃_eq, hOff_zero, transpose_zero]
    exact hsdc_ps.fromBlocks hsdc_zero_t
  have hsdc_A₂B₂ : IsSimultaneouslyDiagCongruent A₂ B₂ := by
    have h1 := hsdc_A₃B₃.submatrix_equiv e_assoc.symm
    have hA₂' : A₃.submatrix e_assoc.symm e_assoc.symm = W₂ᵀ * A₂ * W₂ := by
      ext x y; simp [A₃]
    have hB₂' : B₃.submatrix e_assoc.symm e_assoc.symm = W₂ᵀ * B₂ * W₂ := by
      ext x y; simp [B₃]
    rw [hA₂', hB₂'] at h1
    obtain ⟨u₂, hu₂⟩ := hW₂_unit
    let u₂Inv : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ := (u₂⁻¹ : (Matrix _ _ ℝ)ˣ)
    have h2 := h1.congr (Units.isUnit u₂⁻¹)
    have hA_un : u₂Invᵀ * (W₂ᵀ * A₂ * W₂) * u₂Inv = A₂ := by
      rw [← hu₂]
      calc u₂Invᵀ * ((u₂ : Matrix _ _ ℝ)ᵀ * A₂ * (u₂ : Matrix _ _ ℝ)) * u₂Inv
          = (u₂Invᵀ * (u₂ : Matrix _ _ ℝ)ᵀ) * A₂ * ((u₂ : Matrix _ _ ℝ) * u₂Inv) := by
              simp only [mul_assoc]
        _ = A₂ := by
              have hL : u₂Invᵀ * (u₂ : Matrix _ _ ℝ)ᵀ = 1 := by
                rw [← transpose_mul]; change ((u₂ : Matrix _ _ ℝ) * u₂Inv)ᵀ = 1
                rw [Units.mul_inv, transpose_one]
              have hR : (u₂ : Matrix _ _ ℝ) * u₂Inv = 1 := Units.mul_inv u₂
              rw [hL, one_mul, hR, mul_one]
    have hB_un : u₂Invᵀ * (W₂ᵀ * B₂ * W₂) * u₂Inv = B₂ := by
      rw [← hu₂]
      calc u₂Invᵀ * ((u₂ : Matrix _ _ ℝ)ᵀ * B₂ * (u₂ : Matrix _ _ ℝ)) * u₂Inv
          = (u₂Invᵀ * (u₂ : Matrix _ _ ℝ)ᵀ) * B₂ * ((u₂ : Matrix _ _ ℝ) * u₂Inv) := by
              simp only [mul_assoc]
        _ = B₂ := by
              have hL : u₂Invᵀ * (u₂ : Matrix _ _ ℝ)ᵀ = 1 := by
                rw [← transpose_mul]; change ((u₂ : Matrix _ _ ℝ) * u₂Inv)ᵀ = 1
                rw [Units.mul_inv, transpose_one]
              have hR : (u₂ : Matrix _ _ ℝ) * u₂Inv = 1 := Units.mul_inv u₂
              rw [hL, one_mul, hR, mul_one]
    rwa [hA_un, hB_un] at h2
  have hsdc_A₁B₁ : IsSimultaneouslyDiagCongruent A₁ B₁ := by
    obtain ⟨uS, huS⟩ := hS₁_unit
    let uSInv : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ := (uS⁻¹ : (Matrix _ _ ℝ)ˣ)
    have h2 := hsdc_A₂B₂.congr (Units.isUnit uS⁻¹)
    have hA_un : uSInvᵀ * A₂ * uSInv = A₁ := by
      dsimp [A₂]; rw [← huS]
      calc uSInvᵀ * ((uS : Matrix _ _ ℝ)ᵀ * A₁ * (uS : Matrix _ _ ℝ)) * uSInv
          = (uSInvᵀ * (uS : Matrix _ _ ℝ)ᵀ) * A₁ * ((uS : Matrix _ _ ℝ) * uSInv) := by
              simp only [mul_assoc]
        _ = A₁ := by
              have hL : uSInvᵀ * (uS : Matrix _ _ ℝ)ᵀ = 1 := by
                rw [← transpose_mul]; change ((uS : Matrix _ _ ℝ) * uSInv)ᵀ = 1
                rw [Units.mul_inv, transpose_one]
              have hR : (uS : Matrix _ _ ℝ) * uSInv = 1 := Units.mul_inv uS
              rw [hL, one_mul, hR, mul_one]
    have hB_un : uSInvᵀ * B₂ * uSInv = B₁ := by
      dsimp [B₂]; rw [← huS]
      calc uSInvᵀ * ((uS : Matrix _ _ ℝ)ᵀ * B₁ * (uS : Matrix _ _ ℝ)) * uSInv
          = (uSInvᵀ * (uS : Matrix _ _ ℝ)ᵀ) * B₁ * ((uS : Matrix _ _ ℝ) * uSInv) := by
              simp only [mul_assoc]
        _ = B₁ := by
              have hL : uSInvᵀ * (uS : Matrix _ _ ℝ)ᵀ = 1 := by
                rw [← transpose_mul]; change ((uS : Matrix _ _ ℝ) * uSInv)ᵀ = 1
                rw [Units.mul_inv, transpose_one]
              have hR : (uS : Matrix _ _ ℝ) * uSInv = 1 := Units.mul_inv uS
              rw [hL, one_mul, hR, mul_one]
    rwa [hA_un, hB_un] at h2
  have hsdc_conj : IsSimultaneouslyDiagCongruent (U₁ᵀ * A * U₁) (U₁ᵀ * B * U₁) := by
    have h1 := hsdc_A₁B₁.submatrix_equiv e₁.symm
    have hA_un : A₁.submatrix e₁.symm e₁.symm = U₁ᵀ * A * U₁ := by ext x y; simp [A₁]
    have hB_un : B₁.submatrix e₁.symm e₁.symm = U₁ᵀ * B * U₁ := by
      have hB₁' : B₁ = (U₁ᵀ * B * U₁).submatrix e₁ e₁ := hB₁.symm
      rw [hB₁']
      ext x y; simp
    rwa [hA_un, hB_un] at h1
  obtain ⟨u₁, hu₁⟩ := hU₁
  let u₁Inv : Matrix (Fin k) (Fin k) ℝ := (u₁⁻¹ : (Matrix (Fin k) (Fin k) ℝ)ˣ)
  have hfinal := hsdc_conj.congr (Units.isUnit u₁⁻¹)
  have hA_final : u₁Invᵀ * (U₁ᵀ * A * U₁) * u₁Inv = A := by
    rw [← hu₁]
    calc u₁Invᵀ * ((u₁ : Matrix _ _ ℝ)ᵀ * A * (u₁ : Matrix _ _ ℝ)) * u₁Inv
        = (u₁Invᵀ * (u₁ : Matrix _ _ ℝ)ᵀ) * A * ((u₁ : Matrix _ _ ℝ) * u₁Inv) := by
            simp only [mul_assoc]
      _ = A := by
            have hL : u₁Invᵀ * (u₁ : Matrix _ _ ℝ)ᵀ = 1 := by
              rw [← transpose_mul]; change ((u₁ : Matrix _ _ ℝ) * u₁Inv)ᵀ = 1
              rw [Units.mul_inv, transpose_one]
            have hR : (u₁ : Matrix _ _ ℝ) * u₁Inv = 1 := Units.mul_inv u₁
            rw [hL, one_mul, hR, mul_one]
  have hB_final : u₁Invᵀ * (U₁ᵀ * B * U₁) * u₁Inv = B := by
    rw [← hu₁]
    calc u₁Invᵀ * ((u₁ : Matrix _ _ ℝ)ᵀ * B * (u₁ : Matrix _ _ ℝ)) * u₁Inv
        = (u₁Invᵀ * (u₁ : Matrix _ _ ℝ)ᵀ) * B * ((u₁ : Matrix _ _ ℝ) * u₁Inv) := by
            simp only [mul_assoc]
      _ = B := by
            have hL : u₁Invᵀ * (u₁ : Matrix _ _ ℝ)ᵀ = 1 := by
              rw [← transpose_mul]; change ((u₁ : Matrix _ _ ℝ) * u₁Inv)ᵀ = 1
              rw [Units.mul_inv, transpose_one]
            have hR : (u₁ : Matrix _ _ ℝ) * u₁Inv = 1 := Units.mul_inv u₁
            rw [hL, one_mul, hR, mul_one]
  rwa [hA_final, hB_final] at hfinal

/-- Any two real positive semidefinite matrices `A, B : Matrix n n ℝ` are simultaneously
diagonalizable via congruence. -/
theorem PosSemidef.isSimultaneouslyDiagCongruent {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsSimultaneouslyDiagCongruent A B := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have h1 := isSimultaneouslyDiagCongruent_fin_of_posSemidef (hA.submatrix e) (hB.submatrix e)
  have h2 := h1.submatrix_equiv e.symm
  have hA_un : (A.submatrix e e).submatrix e.symm e.symm = A := by ext x y; simp
  have hB_un : (B.submatrix e e).submatrix e.symm e.symm = B := by ext x y; simp
  rwa [hA_un, hB_un] at h2

/-- If `A, B : Matrix n n ℝ` are not simultaneously diagonalizable via congruence, then the
positive semidefinite pencil set `Matrix.pencilPosSemidefSet A B` contains at most one parameter. -/
theorem subsingleton_pencilPosSemidefSet_of_not_isSimultaneouslyDiagCongruent
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hnot : ¬ IsSimultaneouslyDiagCongruent A B) :
    (pencilPosSemidefSet A B).Subsingleton := by
  intro μ₁ hμ₁ μ₂ hμ₂
  by_contra hne
  simp only [mem_pencilPosSemidefSet_iff] at hμ₁ hμ₂
  obtain ⟨P, hP, dC, dD, hPC, hPD⟩ := hμ₁.isSimultaneouslyDiagCongruent hμ₂
  have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hne
  let c : ℝ := (μ₁ - μ₂)⁻¹
  have hB_eq : B = c • ((A + μ₁ • B) - (A + μ₂ • B)) := by
    have hdiff : (A + μ₁ • B) - (A + μ₂ • B) = (μ₁ - μ₂) • B := by
      rw [sub_smul]
      abel
    rw [hdiff, smul_smul, inv_mul_cancel₀ hsub, one_smul]
  have hA_eq : A = (A + μ₁ • B) - μ₁ • B := by abel
  have hPB_diag : Pᵀ * B * P = diagonal (c • (dC - dD)) := by
    calc Pᵀ * B * P = Pᵀ * (c • ((A + μ₁ • B) - (A + μ₂ • B))) * P := by
          conv_lhs => rw [hB_eq]
      _ = c • (Pᵀ * (A + μ₁ • B) * P - Pᵀ * (A + μ₂ • B) * P) := by
            rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
      _ = c • (diagonal dC - diagonal dD) := by rw [hPC, hPD]
      _ = diagonal (c • (dC - dD)) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
  refine hnot ⟨P, hP, dC - μ₁ • (c • (dC - dD)), c • (dC - dD), ?_, hPB_diag⟩
  calc Pᵀ * A * P = Pᵀ * ((A + μ₁ • B) - μ₁ • B) * P := by
        conv_lhs => rw [hA_eq]
    _ = Pᵀ * (A + μ₁ • B) * P - μ₁ • (Pᵀ * B * P) := by
          rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    _ = diagonal dC - μ₁ • diagonal (c • (dC - dD)) := by rw [hPC, hPB_diag]
    _ = diagonal (dC - μ₁ • (c • (dC - dD))) := by
          ext i j; by_cases hij : i = j <;> simp [hij]

end PosSemidefSDC

/-! ### Concrete Two-Dimensional Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial `Fin 2` witness of simultaneous diagonalization via congruence and a nontrivial
positive semidefinite pencil interval `[-1, 2]`. -/
theorem exists_isSimultaneouslyDiagCongruent_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      IsSimultaneouslyDiagCongruent A B ∧
      pencilPosSemidefSet A B = Set.Icc (-1) 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  refine ⟨A, B, ⟨1, isUnit_one, ![1, 2], ![1, -1], by simp [A], by simp [B]⟩, ?_⟩
  ext μ
  have hsum : A + μ • B = diagonal ![1 + μ, 2 - μ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, sub_eq_add_neg]
  simp only [mem_pencilPosSemidefSet_iff, hsum, Set.mem_Icc]
  rw [posSemidef_diagonal_iff, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor <;> intro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Nontrivial `Fin 2` witness of a real symmetric matrix pair that is not simultaneously
diagonalizable via congruence (`A = !![0, 1; 1, 0]`, `B = !![1, 0; 0, -1]`), with empty positive
semidefinite pencil set. -/
theorem exists_not_isSimultaneouslyDiagCongruent_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ B.IsSymm ∧
      ¬ IsSimultaneouslyDiagCongruent A B ∧
      pencilPosSemidefSet A B = ∅ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ if i = j then 0 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  have hA : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsSymm := isSymm_diagonal _
  have hempty : pencilPosSemidefSet A B = ∅ := by
    ext μ
    simp only [mem_pencilPosSemidefSet_iff, mem_empty_iff_false, iff_false]
    intro hpsd
    have hd0 : 0 ≤ (A + μ • B) 0 0 := hpsd.diag_nonneg
    have hd1 : 0 ≤ (A + μ • B) 1 1 := hpsd.diag_nonneg
    have h0_eq : (A + μ • B) 0 0 = μ := by
      change A 0 0 + μ * B 0 0 = μ
      simp [A, B]
    have h1_eq : (A + μ • B) 1 1 = -μ := by
      change A 1 1 + μ * B 1 1 = -μ
      simp [A, B]
    rw [h0_eq] at hd0
    rw [h1_eq] at hd1
    have hμ0 : μ = 0 := by linarith
    have hdet : 0 ≤ (A + μ • B).det := hpsd.det_nonneg
    rw [hμ0, zero_smul, add_zero, det_fin_two] at hdet
    simp [A] at hdet
    linarith
  have hnot : ¬ IsSimultaneouslyDiagCongruent A B := by
    rintro ⟨P, hP, dA, dB, hPA, hPB⟩
    have hdetP : P.det ≠ 0 := (isUnit_iff_isUnit_det P).mp hP |>.ne_zero
    have hdetB : (Pᵀ * B * P).det < 0 := by
      rw [det_mul, det_mul, det_transpose]
      have hBdet : B.det = -1 := by
        simp [B, det_diagonal, Fin.prod_univ_two]
      rw [hBdet]
      nlinarith [sq_pos_of_ne_zero hdetP]
    rw [hPB, det_diagonal, Fin.prod_univ_two] at hdetB
    have horth : (Pᵀ * A * P) 0 1 = 0 := by
      have h0 := congr_fun₂ hPA 0 1
      simpa [diagonal_apply] using h0
    have hdiagB0 : (Pᵀ * B * P) 0 0 = dB 0 := by simpa using congr_fun₂ hPB 0 0
    have hdiagB1 : (Pᵀ * B * P) 1 1 = dB 1 := by simpa using congr_fun₂ hPB 1 1
    have horth' : P 1 0 * P 0 1 + P 0 0 * P 1 1 = 0 := by
      have h := horth
      simp [Matrix.mul_apply, Fin.sum_univ_two, A] at h
      linarith
    have hd0 : dB 0 = P 0 0 ^ 2 - P 1 0 ^ 2 := by
      have h := hdiagB0
      simp [Matrix.mul_apply, Fin.sum_univ_two, B] at h
      linarith
    have hd1 : dB 1 = P 0 1 ^ 2 - P 1 1 ^ 2 := by
      have h := hdiagB1
      simp [Matrix.mul_apply, Fin.sum_univ_two, B] at h
      linarith
    have hprod : (P 0 0 ^ 2 - P 1 0 ^ 2) * (P 0 1 ^ 2 - P 1 1 ^ 2) < 0 := by
      rw [← hd0, ← hd1]
      exact hdetB
    have hid : (P 0 0 ^ 2 - P 1 0 ^ 2) * (P 0 1 ^ 2 - P 1 1 ^ 2) +
        (P 1 0 * P 0 1 + P 0 0 * P 1 1) ^ 2 = (P 0 0 * P 0 1 + P 1 0 * P 1 1) ^ 2 := by ring
    nlinarith [sq_nonneg (P 0 0 * P 0 1 + P 1 0 * P 1 1)]
  exact ⟨A, B, hA, hB, hnot, hempty⟩

end Witnesses

end Matrix
