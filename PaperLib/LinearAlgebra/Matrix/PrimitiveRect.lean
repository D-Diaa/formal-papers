module

public import PaperLib.LinearAlgebra.Matrix.BinaryRank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Primitive Rectangle Matrices and Rank-One `{0, 1}`-Matrices

This module develops primitive combinatorial rectangle matrices (`Matrix.IsPrimitiveRect`) —
indicators `Matrix.rectMatrix A B` of nonempty product rectangles `A ×ˢ B` — together with
transposition, submatrix, empty-factor, and rank-`0` / rank-`1` characterizations over fields,
plus positive and negative finite witnesses.

## Main declarations

- `Matrix.rectMatrix_transpose`, `Matrix.rectMatrix_submatrix`, `Matrix.rectMatrix_empty_left`,
  `Matrix.rectMatrix_empty_right`: combinatorial rectangle indicator matrix identities.
- `Matrix.IsPrimitiveRect`, `Matrix.isPrimitiveRect_def`, `Matrix.isPrimitiveRect_iff`,
  `Matrix.isPrimitiveRect_rectMatrix`, `Matrix.IsPrimitiveRect.isZeroOne`,
  `Matrix.IsPrimitiveRect.ne_zero`, `Matrix.IsPrimitiveRect.transpose`,
  `Matrix.isPrimitiveRect_transpose`, `Matrix.IsPrimitiveRect.submatrix_equiv`,
  `Matrix.isPrimitiveRect_submatrix_equiv`: primitive rectangle matrix API.
- `Matrix.eq_zero_of_rank_eq_zero`, `Matrix.rectMatrix_rank_le_one`,
  `Matrix.IsPrimitiveRect.rank_eq_one`, `Matrix.IsZeroOne.isPrimitiveRect_of_rank_eq_one`:
  exact characterization of rank-`1` `{0, 1}`-matrices over fields as primitive matrices.
- `Matrix.isPrimitiveRect_allOnes`, `Matrix.not_isPrimitiveRect_one_fin_two`: positive and
  negative witnesses.
-/

public section

namespace Matrix

section PrimitiveMatrices

variable {m n m' n' R K : Type*}

/-- Transposing the rectangle indicator matrix `rectMatrix A B` swaps the row and column factors. -/
@[simp]
theorem rectMatrix_transpose [Zero R] [One R] (A : Set m) (B : Set n) :
    (rectMatrix (R := R) A B)ᵀ = rectMatrix B A := by
  classical
  ext j i
  by_cases hj : j ∈ B <;> by_cases hi : i ∈ A
  · rw [transpose_apply, rectMatrix_apply_of_mem hi hj, rectMatrix_apply_of_mem hj hi]
  · rw [transpose_apply, rectMatrix_apply_of_not_mem (fun h ↦ hi h.1),
      rectMatrix_apply_of_not_mem (fun h ↦ hi h.2)]
  · rw [transpose_apply, rectMatrix_apply_of_not_mem (fun h ↦ hj h.2),
      rectMatrix_apply_of_not_mem (fun h ↦ hj h.1)]
  · rw [transpose_apply, rectMatrix_apply_of_not_mem (fun h ↦ hi h.1),
      rectMatrix_apply_of_not_mem (fun h ↦ hj h.1)]

/-- Pulling back `rectMatrix A B` along `(f, g)` pulls back both rectangle factors. -/
@[simp]
theorem rectMatrix_submatrix [Zero R] [One R] (A : Set m) (B : Set n) (f : m' → m) (g : n' → n) :
    (rectMatrix (R := R) A B).submatrix f g = rectMatrix (f ⁻¹' A) (g ⁻¹' B) := by
  classical
  ext i j
  rw [Matrix.submatrix_apply]
  by_cases hi : f i ∈ A <;> by_cases hj : g j ∈ B
  · rw [rectMatrix_apply_of_mem hi hj,
      rectMatrix_apply_of_mem (Set.mem_preimage.mpr hi) (Set.mem_preimage.mpr hj)]
  · rw [rectMatrix_apply_of_not_mem (fun h ↦ hj h.2),
      rectMatrix_apply_of_not_mem (fun h ↦ hj (Set.mem_preimage.mp h.2))]
  · rw [rectMatrix_apply_of_not_mem (fun h ↦ hi h.1),
      rectMatrix_apply_of_not_mem (fun h ↦ hi (Set.mem_preimage.mp h.1))]
  · rw [rectMatrix_apply_of_not_mem (fun h ↦ hi h.1),
      rectMatrix_apply_of_not_mem (fun h ↦ hi (Set.mem_preimage.mp h.1))]

/-- A rectangle indicator matrix with empty row set vanishes identically. -/
@[simp]
theorem rectMatrix_empty_left [Zero R] [One R] (B : Set n) :
    (rectMatrix (R := R) (∅ : Set m) B) = 0 := by
  ext i j
  rw [Matrix.zero_apply, rectMatrix_apply_of_not_mem (fun h ↦ h.1)]

/-- A rectangle indicator matrix with empty column set vanishes identically. -/
@[simp]
theorem rectMatrix_empty_right [Zero R] [One R] (A : Set m) :
    (rectMatrix (R := R) A (∅ : Set n)) = 0 := by
  ext i j
  rw [Matrix.zero_apply, rectMatrix_apply_of_not_mem (fun h ↦ h.2)]

/-- A matrix `P : Matrix m n R` is primitive (a nonempty combinatorial rectangle matrix) if it is
the indicator matrix `rectMatrix A B` of a nonempty combinatorial rectangle `A ×ˢ B`. -/
def IsPrimitiveRect [Zero R] [One R] (P : Matrix m n R) : Prop :=
  ∃ (A : Set m) (B : Set n), A.Nonempty ∧ B.Nonempty ∧ P = rectMatrix A B

/-- Definitional unfolding of `Matrix.IsPrimitiveRect`. -/
theorem isPrimitiveRect_def [Zero R] [One R] (P : Matrix m n R) :
    P.IsPrimitiveRect =
      (∃ (A : Set m) (B : Set n), A.Nonempty ∧ B.Nonempty ∧ P = rectMatrix A B) := by
  rfl

/-- Logical equivalence unfolding `Matrix.IsPrimitiveRect`. -/
@[simp, grind =]
theorem isPrimitiveRect_iff [Zero R] [One R] {P : Matrix m n R} :
    P.IsPrimitiveRect ↔
      ∃ (A : Set m) (B : Set n), A.Nonempty ∧ B.Nonempty ∧ P = rectMatrix A B :=
  Iff.rfl

/-- Every rectangle indicator matrix on nonempty factors `A` and `B` is primitive. -/
theorem isPrimitiveRect_rectMatrix [Zero R] [One R] {A : Set m} {B : Set n}
    (hA : A.Nonempty) (hB : Set.Nonempty B) :
    (rectMatrix (R := R) A B).IsPrimitiveRect :=
  ⟨A, B, hA, hB, rfl⟩

/-- Every primitive rectangle matrix is a `{0, 1}`-matrix. -/
theorem IsPrimitiveRect.isZeroOne [Zero R] [One R] {P : Matrix m n R} (hP : P.IsPrimitiveRect) :
    P.IsZeroOne := by
  obtain ⟨A, B, _, _, rfl⟩ := hP
  exact isZeroOne_rectMatrix A B

/-- When `1 ≠ 0` in `R`, every primitive rectangle matrix is nonzero. -/
theorem IsPrimitiveRect.ne_zero [Zero R] [One R] [NeZero (1 : R)] {P : Matrix m n R}
    (hP : P.IsPrimitiveRect) : P ≠ 0 := by
  obtain ⟨A, B, ⟨i, hi⟩, ⟨j, hj⟩, rfl⟩ := hP
  intro h0
  have h1 : rectMatrix (R := R) A B i j = 1 := rectMatrix_apply_of_mem hi hj
  rw [h0, Matrix.zero_apply] at h1
  exact zero_ne_one h1

/-- Transposition preserves rectangular primitivity. -/
theorem IsPrimitiveRect.transpose [Zero R] [One R] {P : Matrix m n R} (hP : P.IsPrimitiveRect) :
    Pᵀ.IsPrimitiveRect := by
  obtain ⟨A, B, hA, hB, rfl⟩ := hP
  exact ⟨B, A, hB, hA, rectMatrix_transpose A B⟩

/-- Transposition preserves and reflects rectangular primitivity. -/
theorem isPrimitiveRect_transpose [Zero R] [One R] (P : Matrix m n R) :
    Pᵀ.IsPrimitiveRect ↔ P.IsPrimitiveRect :=
  ⟨fun h ↦ by simpa using h.transpose, IsPrimitiveRect.transpose⟩

/-- Reindexing along row and column bijections preserves rectangular primitivity. -/
theorem IsPrimitiveRect.submatrix_equiv [Zero R] [One R] {P : Matrix m n R}
    (hP : P.IsPrimitiveRect) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (P.submatrix e₁ e₂).IsPrimitiveRect := by
  obtain ⟨A, B, ⟨i, hi⟩, ⟨j, hj⟩, rfl⟩ := hP
  exact ⟨e₁ ⁻¹' A, e₂ ⁻¹' B, ⟨e₁.symm i, by simpa using hi⟩,
    ⟨e₂.symm j, by simpa using hj⟩, rectMatrix_submatrix A B e₁ e₂⟩

/-- Reindexing along row and column bijections preserves and reflects rectangular primitivity. -/
theorem isPrimitiveRect_submatrix_equiv [Zero R] [One R] (P : Matrix m n R)
    (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (P.submatrix e₁ e₂).IsPrimitiveRect ↔ P.IsPrimitiveRect := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix_equiv e₁ e₂⟩
  have h' := h.submatrix_equiv e₁.symm e₂.symm
  simpa [submatrix_submatrix] using h'

/-- Over a field, a finite-column matrix of linear rank `0` vanishes identically. -/
theorem eq_zero_of_rank_eq_zero [Fintype n] [Field K] {M : Matrix m n K} (hr : M.rank = 0) :
    M = 0 := by
  classical
  have : Module.Finite K (LinearMap.range M.mulVecLin) := Module.Finite.range M.mulVecLin
  have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  ext i j
  have hmul : M *ᵥ Pi.single j (1 : K) = 0 := by
    have hmem : M *ᵥ Pi.single j (1 : K) ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rwa [hbot, Submodule.mem_bot] at hmem
  simpa [mulVec_single] using congrFun hmul i

/-- Every rectangle indicator matrix over a field has linear rank at most `1`. -/
theorem rectMatrix_rank_le_one [Fintype n] [Field K] (A : Set m) (B : Set n) :
    (rectMatrix (R := K) A B).rank ≤ 1 := by
  classical
  let w : m → K := fun i ↦ if i ∈ A then 1 else 0
  let v : n → K := fun j ↦ if j ∈ B then 1 else 0
  have heq : rectMatrix (R := K) A B = vecMulVec w v := by
    ext i j
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ B
    · simp [w, v, hi, hj, vecMulVec_apply]
    · rw [rectMatrix_apply_of_not_mem (fun h ↦ hj h.2)]
      simp [w, v, hi, hj, vecMulVec_apply]
    · rw [rectMatrix_apply_of_not_mem (fun h ↦ hi h.1)]
      simp [w, v, hi, hj, vecMulVec_apply]
    · rw [rectMatrix_apply_of_not_mem (fun h ↦ hi h.1)]
      simp [w, v, hi, hj, vecMulVec_apply]
  rw [heq]
  exact rank_vecMulVec_le w v

/-- Every primitive rectangle matrix over a field has linear rank `1`. -/
theorem IsPrimitiveRect.rank_eq_one [Fintype n] [Field K] {P : Matrix m n K}
    (hP : P.IsPrimitiveRect) : P.rank = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, B, _, _, rfl⟩ := hP
    exact rectMatrix_rank_le_one A B
  · by_contra hlt
    exact hP.ne_zero (eq_zero_of_rank_eq_zero (by omega))

/-- Over a field, every finite-column `{0, 1}`-matrix of linear rank `1` is primitive. -/
theorem IsZeroOne.isPrimitiveRect_of_rank_eq_one [Fintype n] [Field K]
    {M : Matrix m n K} (hM : M.IsZeroOne) (hr : M.rank = 1) : M.IsPrimitiveRect := by
  have hne0 : M ≠ 0 := fun h ↦ by simp [h] at hr
  have hex : ∃ i₀ j₀, M i₀ j₀ = 1 := by
    by_contra! hall
    apply hne0
    ext i j
    exact (hM.eq_zero_iff_ne_one i j).mpr (hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  let v₀ : m → K := M.col j₀
  have hv₀ : v₀ ≠ 0 := fun h ↦ one_ne_zero (hij.symm.trans (congrFun h i₀))
  have hspan_le : Submodule.span K {v₀} ≤ Submodule.span K (Set.range M.col) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨j₀, rfl⟩))
  have : Module.Finite K (Submodule.span K (Set.range M.col)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have hfin_eq : Module.finrank K (Submodule.span K {v₀}) =
      Module.finrank K (Submodule.span K (Set.range M.col)) := by
    rw [finrank_span_singleton hv₀, ← rank_eq_finrank_span_cols, hr]
  have hspan_eq : Submodule.span K {v₀} = Submodule.span K (Set.range M.col) :=
    Submodule.eq_of_le_of_finrank_eq hspan_le hfin_eq
  have hcol_eq : ∀ j : n, M.col j = M i₀ j • v₀ := fun j ↦ by
    have hmem : M.col j ∈ Submodule.span K {v₀} :=
      hspan_eq ▸ Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hci : c = M i₀ j := by
      have hi₀ := congrFun hc i₀
      simpa [v₀, hij] using hi₀
    rw [← hc, hci]
  refine ⟨{i : m | M i j₀ = 1}, {j : n | M i₀ j = 1}, ⟨i₀, hij⟩, ⟨j₀, hij⟩, ?_⟩
  ext i j
  have hval : M i j = M i₀ j * M i j₀ := by
    have h := congrFun (hcol_eq j) i
    simpa [v₀, smul_eq_mul] using h
  by_cases hi : M i j₀ = 1 <;> by_cases hj : M i₀ j = 1
  · rw [rectMatrix_apply_of_mem hi hj, hval, hi, hj, mul_one]
  · rw [rectMatrix_apply_of_not_mem (fun h ↦ hj h.2), hval,
      (hM.eq_zero_iff_ne_one i₀ j).mpr hj, zero_mul]
  · rw [rectMatrix_apply_of_not_mem (fun h ↦ hi h.1), hval,
      (hM.eq_zero_iff_ne_one i j₀).mpr hi, mul_zero]
  · rw [rectMatrix_apply_of_not_mem (fun h ↦ hi h.1), hval,
      (hM.eq_zero_iff_ne_one i j₀).mpr hi, mul_zero]

/-- On nonempty row and column index sets, the all-ones matrix is primitive. -/
theorem isPrimitiveRect_allOnes [Nonempty m] [Nonempty n] [Zero R] [One R] :
    (Matrix.of fun (_ : m) (_ : n) ↦ (1 : R)).IsPrimitiveRect :=
  ⟨Set.univ, Set.univ, Set.univ_nonempty, Set.univ_nonempty, by ext; simp⟩

/-- Negative witness: the `2 × 2` identity `{0, 1}`-matrix over `ℚ` has rank `2` and is not a
primitive rectangle matrix. -/
theorem not_isPrimitiveRect_one_fin_two : ¬ (1 : Matrix (Fin 2) (Fin 2) ℚ).IsPrimitiveRect := by
  intro hP
  have h1 := hP.rank_eq_one
  have h2 : (1 : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by simp
  omega

end PrimitiveMatrices

end Matrix
