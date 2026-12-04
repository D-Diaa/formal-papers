module

public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Tactic.Linarith

/-!
# Blocky Matrices and Block Complexity

A `{0, 1}`-valued matrix `B : Matrix m n R` is *blocky* (`Matrix.IsBlocky`) if whenever three
entries `(i₁, j₁)`, `(i₁, j₂)`, and `(i₂, j₁)` equal `1`, the fourth corner `(i₂, j₂)` also equals
`1`. Equivalently, on finite index sets when `(1 : R) ≠ 0`, `B` is the indicator of a finite union
of combinatorially disjoint rectangles `R_set a × C_set a` (with pairwise disjoint row supports
`R_set a` and pairwise disjoint column supports `C_set a`), or a sum of disjoint rectangle
indicator matrices.

For an integer matrix `A : Matrix m n ℤ`, its *block complexity* (`Matrix.blockComplexity`) is the
minimum `L : ℕ` such that `A = ∑ k : Fin L, σ k • B k` for blocky matrices `B k` and signs
`σ k ∈ {1, -1}`. This module develops the structural and subadditive API for `Matrix.IsBlocky` and
`Matrix.blockComplexity`, proves the row-`ℓ¹` upper bounds (`block(A) ≤ ‖A‖_{row,1}` for
entrywise nonnegative integer matrices and `block(A) ≤ 2 ‖A‖_{row,1}` in general), and provides
`[Nontrivial]` and `Fin 2` attainment and separation witnesses.

## Main declarations

- **Blocky matrices**: `Matrix.IsBlocky`, `Matrix.isBlocky_def`, `Matrix.IsBlocky.zero_or_one`,
  `Matrix.IsBlocky.corner`, `Matrix.IsBlocky.of_eq_zero_or_one`, `Matrix.isBlocky_zero`,
  `Matrix.isBlocky_one`, `Matrix.isBlocky_of_const_one`, `Matrix.IsBlocky.transpose`,
  `Matrix.isBlocky_transpose_iff`, `Matrix.IsBlocky.submatrix`, `Matrix.IsBlocky.map`,
  `Matrix.isBlocky_of_row_subsingleton`.
- **Characterizations**: `Matrix.isBlocky_iff_not_exists_corner`,
  `Matrix.isBlocky_iff_exists_disjoint_rectangles`, `Matrix.isBlocky_iff_exists_sum_rect`.
- **Block complexity**: `Matrix.blockComplexity`, `Matrix.blockComplexity_def`,
  `Matrix.exists_signed_sum_isBlocky`, `Matrix.exists_signed_sum_isBlocky_eq_blockComplexity`,
  `Matrix.blockComplexity_le_of_eq_sum`, `Matrix.blockComplexity_zero`,
  `Matrix.blockComplexity_eq_zero_iff`, `Matrix.blockComplexity_neg`,
  `Matrix.blockComplexity_add_le`, `Matrix.blockComplexity_sub_le`,
  `Matrix.blockComplexity_sum_le`, `Matrix.blockComplexity_transpose`,
  `Matrix.blockComplexity_submatrix_le`, `Matrix.blockComplexity_submatrix_of_surjective`,
  `Matrix.blockComplexity_of_isBlocky_le_one`, `Matrix.blockComplexity_of_isBlocky_ne_zero`.
- **Row `ℓ¹` bounds**: `Matrix.blockComplexity_le_maxRowL1Norm_of_nonneg`,
  `Matrix.blockComplexity_le_two_mul_maxRowL1Norm`.
- **Witnesses**: `Matrix.exists_isBlocky_and_not_isBlocky`, `Matrix.not_isBlocky_corner_finTwo`,
  `Matrix.blockComplexity_corner_finTwo`, `Matrix.isBlocky_one_finTwo`,
  `Matrix.blockComplexity_one_finTwo`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Blocky Matrices and Structural Closure -/

section IsBlocky

attribute [local instance] Classical.propDecidable

/-- A matrix `B : Matrix m n R` is *blocky* if every entry equals `0` or `1`, and whenever
`B i₁ j₁ = 1`, `B i₁ j₂ = 1`, and `B i₂ j₁ = 1`, then `B i₂ j₂ = 1`. -/
def IsBlocky {m n R : Type*} [Zero R] [One R] (B : Matrix m n R) : Prop :=
  (∀ i j, B i j = 0 ∨ B i j = 1) ∧
    ∀ i₁ i₂ j₁ j₂, B i₁ j₁ = 1 → B i₁ j₂ = 1 → B i₂ j₁ = 1 → B i₂ j₂ = 1

/-- Definitional characterization of `Matrix.IsBlocky`. -/
theorem isBlocky_def {m n R : Type*} [Zero R] [One R] (B : Matrix m n R) :
    B.IsBlocky ↔
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
        ∀ i₁ i₂ j₁ j₂, B i₁ j₁ = 1 → B i₁ j₂ = 1 → B i₂ j₁ = 1 → B i₂ j₂ = 1 :=
  Iff.rfl

/-- Every entry of a blocky matrix equals `0` or `1`. -/
theorem IsBlocky.zero_or_one {m n R : Type*} [Zero R] [One R] {B : Matrix m n R}
    (hB : B.IsBlocky) (i : m) (j : n) : B i j = 0 ∨ B i j = 1 :=
  hB.1 i j

/-- Rectangle-closure property of a blocky matrix: three `1`-entries at `(i₁, j₁)`, `(i₁, j₂)`,
and `(i₂, j₁)` force a `1` at `(i₂, j₂)`. -/
theorem IsBlocky.corner {m n R : Type*} [Zero R] [One R] {B : Matrix m n R}
    (hB : B.IsBlocky) {i₁ i₂ : m} {j₁ j₂ : n}
    (h₁₁ : B i₁ j₁ = 1) (h₁₂ : B i₁ j₂ = 1) (h₂₁ : B i₂ j₁ = 1) : B i₂ j₂ = 1 :=
  hB.2 i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁

/-- Constructor for `Matrix.IsBlocky` from entrywise `{0, 1}` membership and the corner
closure condition. -/
theorem IsBlocky.of_eq_zero_or_one {m n R : Type*} [Zero R] [One R] {B : Matrix m n R}
    (h01 : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hcorner : ∀ i₁ i₂ j₁ j₂, B i₁ j₁ = 1 → B i₁ j₂ = 1 → B i₂ j₁ = 1 → B i₂ j₂ = 1) :
    B.IsBlocky :=
  ⟨h01, hcorner⟩

/-- The zero matrix is blocky. -/
@[simp] theorem isBlocky_zero {m n R : Type*} [Zero R] [One R] :
    (0 : Matrix m n R).IsBlocky :=
  ⟨fun _ _ ↦ Or.inl rfl, fun _ _ _ _ h _ _ ↦ h⟩

/-- The identity matrix is blocky. -/
@[simp] theorem isBlocky_one {n R : Type*} [DecidableEq n] [Zero R] [One R] :
    (1 : Matrix n n R).IsBlocky := by
  refine ⟨fun i j ↦ ?_, fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; exact Or.inr (one_apply_eq i)
    · exact Or.inl (one_apply_ne hij)
  · by_cases h11 : i₁ = j₁
    · by_cases h12 : i₁ = j₂
      · by_cases h21 : i₂ = j₁
        · have h22 : i₂ = j₂ := h21.trans (h11.symm.trans h12)
          subst h22; exact one_apply_eq i₂
        · rw [one_apply_ne h21] at h₂₁
          by_cases h22 : i₂ = j₂
          · subst h22; exact one_apply_eq i₂
          · rw [one_apply_ne h22, h₂₁]
      · rw [one_apply_ne h12] at h₁₂
        by_cases h22 : i₂ = j₂
        · subst h22; exact one_apply_eq i₂
        · rw [one_apply_ne h22, h₁₂]
    · rw [one_apply_ne h11] at h₁₁
      by_cases h22 : i₂ = j₂
      · subst h22; exact one_apply_eq i₂
      · rw [one_apply_ne h22, h₁₁]

/-- The all-ones matrix is blocky. -/
theorem isBlocky_of_const_one {m n R : Type*} [Zero R] [One R] :
    (Matrix.of fun (_ : m) (_ : n) ↦ (1 : R)).IsBlocky :=
  ⟨fun _ _ ↦ Or.inr rfl, fun _ _ _ _ _ _ _ ↦ rfl⟩

/-- The transpose of a blocky matrix is blocky. -/
theorem IsBlocky.transpose {m n R : Type*} [Zero R] [One R] {B : Matrix m n R}
    (hB : B.IsBlocky) : Bᵀ.IsBlocky :=
  ⟨fun i j ↦ hB.1 j i, fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ hB.2 j₁ j₂ i₁ i₂ h₁₁ h₂₁ h₁₂⟩

/-- A matrix is blocky if and only if its transpose is blocky. -/
@[simp] theorem isBlocky_transpose_iff {m n R : Type*} [Zero R] [One R] {B : Matrix m n R} :
    Bᵀ.IsBlocky ↔ B.IsBlocky :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Any submatrix (row/column reindexing) of a blocky matrix is blocky. -/
theorem IsBlocky.submatrix {m n m' n' R : Type*} [Zero R] [One R] {B : Matrix m n R}
    (hB : B.IsBlocky) (f : m' → m) (g : n' → n) : (B.submatrix f g).IsBlocky :=
  ⟨fun i j ↦ hB.1 (f i) (g j),
    fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ hB.2 (f i₁) (f i₂) (g j₁) (g j₂) h₁₁ h₁₂ h₂₁⟩

/-- Entrywise image of a blocky matrix under any map preserving `0` and `1` is blocky. -/
theorem IsBlocky.map {m n R S : Type*} [Zero R] [One R] [Zero S] [One S]
    {B : Matrix m n R} (hB : B.IsBlocky) (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (B.map f).IsBlocky := by
  refine ⟨fun i j ↦ ?_, fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ ?_⟩
  · rcases hB.1 i j with h | h
    · exact Or.inl (by simp [h, hf0])
    · exact Or.inr (by simp [h, hf1])
  · rcases hB.1 i₁ j₁ with h11 | h11
    · simp only [map_apply, h11, hf0] at h₁₁
      rcases hB.1 i₂ j₂ with h22 | h22 <;> simp [h22, hf0, hf1, h₁₁]
    · rcases hB.1 i₁ j₂ with h12 | h12
      · simp only [map_apply, h12, hf0] at h₁₂
        rcases hB.1 i₂ j₂ with h22 | h22 <;> simp [h22, hf0, hf1, h₁₂]
      · rcases hB.1 i₂ j₁ with h21 | h21
        · simp only [map_apply, h21, hf0] at h₂₁
          rcases hB.1 i₂ j₂ with h22 | h22 <;> simp [h22, hf0, hf1, h₂₁]
        · simp [hB.2 i₁ i₂ j₁ j₂ h11 h12 h21, hf1]

/-- A `{0, 1}`-valued matrix having at most one `1`-entry in every row is blocky. -/
theorem isBlocky_of_row_subsingleton {m n R : Type*} [Zero R] [One R] {B : Matrix m n R}
    (h01 : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hrow : ∀ i j₁ j₂, B i j₁ = 1 → B i j₂ = 1 → j₁ = j₂) :
    B.IsBlocky := by
  refine ⟨h01, fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ ?_⟩
  rcases hrow i₁ j₁ j₂ h₁₁ h₁₂ with rfl
  exact h₂₁

/-! ### 2. Forbidden-Corner and Disjoint-Rectangle Characterizations -/

/-- When `1 ≠ 0`, a `{0, 1}`-valued matrix is blocky if and only if it contains no `2 × 2` corner
pattern with three `1`s and one `0`. -/
theorem isBlocky_iff_not_exists_corner {m n R : Type*} [Zero R] [One R]
    (h10 : (1 : R) ≠ 0) (B : Matrix m n R) :
    B.IsBlocky ↔
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
        ¬ ∃ i₁ i₂ j₁ j₂, B i₁ j₁ = 1 ∧ B i₁ j₂ = 1 ∧ B i₂ j₁ = 1 ∧ B i₂ j₂ = 0 := by
  constructor
  · intro hB
    refine ⟨hB.1, ?_⟩
    rintro ⟨i₁, i₂, j₁, j₂, h₁₁, h₁₂, h₂₁, h₂₂⟩
    exact h10 ((hB.2 i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁).symm.trans h₂₂)
  · rintro ⟨h01, hno⟩
    refine ⟨h01, fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ ?_⟩
    rcases h01 i₂ j₂ with h0 | h1
    · exact False.elim (hno ⟨i₁, i₂, j₁, j₂, h₁₁, h₁₂, h₂₁, h0⟩)
    · exact h1

/-- On finite index sets when `1 ≠ 0`, a matrix is blocky if and only if its `1`-entries are the
union of a finite family of rectangles `R_set a × C_set a` with pairwise disjoint row sets and
pairwise disjoint column sets. -/
theorem isBlocky_iff_exists_disjoint_rectangles {m n R : Type*} [Finite m] [Finite n]
    [Zero R] [One R] (h10 : (1 : R) ≠ 0) (B : Matrix m n R) :
    B.IsBlocky ↔
      ∃ (k : ℕ) (R_set : Fin k → Finset m) (C_set : Fin k → Finset n),
        Pairwise (fun a b ↦ Disjoint (R_set a) (R_set b)) ∧
        Pairwise (fun a b ↦ Disjoint (C_set a) (C_set b)) ∧
        ∀ i j, B i j = if ∃ a, i ∈ R_set a ∧ j ∈ C_set a then 1 else 0 := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  constructor
  · intro hB
    let rowSupp : m → Finset n := fun i ↦ Finset.univ.filter fun j ↦ B i j = 1
    have hrow_eq : ∀ {i₁ i₂ : m} {j : n}, B i₁ j = 1 → B i₂ j = 1 → rowSupp i₁ = rowSupp i₂ := by
      intro i₁ i₂ j h1 h2
      ext j'
      simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1' ↦ hB.2 i₁ i₂ j j' h1 h1' h2, fun h2' ↦ hB.2 i₂ i₁ j j' h2 h2' h1⟩
    let S : Finset (Finset n) := (Finset.univ.image rowSupp).filter Finset.Nonempty
    let k : ℕ := S.card
    let e : Fin k ≃ S := S.equivFin.symm
    let C_set : Fin k → Finset n := fun a ↦ (e a).1
    let R_set : Fin k → Finset m := fun a ↦ Finset.univ.filter fun i ↦ rowSupp i = C_set a
    refine ⟨k, R_set, C_set, ?_, ?_, ?_⟩
    · intro a b hab
      rw [Finset.disjoint_left]
      intro i ha hb
      simp only [R_set, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      apply hab
      exact e.injective (Subtype.ext (ha.symm.trans hb))
    · intro a b hab
      rw [Finset.disjoint_left]
      intro j ha hb
      have hCa : C_set a ∈ S := (e a).2
      have hCb : C_set b ∈ S := (e b).2
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hCa hCb
      obtain ⟨⟨i₁, hi₁⟩, _⟩ := hCa
      obtain ⟨⟨i₂, hi₂⟩, _⟩ := hCb
      have hj₁ : B i₁ j = 1 := by
        have : j ∈ rowSupp i₁ := hi₁.symm ▸ ha
        simpa [rowSupp] using this
      have hj₂ : B i₂ j = 1 := by
        have : j ∈ rowSupp i₂ := hi₂.symm ▸ hb
        simpa [rowSupp] using this
      apply hab
      exact e.injective (Subtype.ext (hi₁.symm.trans ((hrow_eq hj₁ hj₂).trans hi₂)))
    · intro i j
      by_cases hij : B i j = 1
      · have hne : (rowSupp i).Nonempty := ⟨j, by simp [rowSupp, hij]⟩
        have hmem : rowSupp i ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨i, rfl⟩, hne⟩
        let a : Fin k := e.symm ⟨rowSupp i, hmem⟩
        have hCa : C_set a = rowSupp i :=
          congrArg Subtype.val (e.apply_symm_apply ⟨rowSupp i, hmem⟩)
        have hcond : ∃ a', i ∈ R_set a' ∧ j ∈ C_set a' := by
          refine ⟨a, ?_, ?_⟩
          · simp [R_set, hCa]
          · rw [hCa]
            simp [rowSupp, hij]
        rw [hij]
        simp [hcond]
      · have h0 : B i j = 0 := Or.resolve_right (hB.1 i j) hij
        have hcond : ¬ ∃ a, i ∈ R_set a ∧ j ∈ C_set a := by
          rintro ⟨a, haR, haC⟩
          simp only [R_set, Finset.mem_filter, Finset.mem_univ, true_and] at haR
          have : j ∈ rowSupp i := haR.symm ▸ haC
          simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact hij this
        rw [h0]
        simp [hcond]
  · rintro ⟨k, R_set, C_set, hR, hC, hB⟩
    refine ⟨fun i j ↦ ?_, fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ ?_⟩
    · rw [hB i j]
      by_cases h : ∃ a, i ∈ R_set a ∧ j ∈ C_set a
      · exact Or.inr (by simp [h])
      · exact Or.inl (by simp [h])
    · rw [hB i₁ j₁] at h₁₁
      rw [hB i₁ j₂] at h₁₂
      rw [hB i₂ j₁] at h₂₁
      have hc₁₁ : ∃ a, i₁ ∈ R_set a ∧ j₁ ∈ C_set a := by
        by_contra h
        simp only [h, ↓reduceIte] at h₁₁
        exact h10 h₁₁.symm
      have hc₁₂ : ∃ a, i₁ ∈ R_set a ∧ j₂ ∈ C_set a := by
        by_contra h
        simp only [h, ↓reduceIte] at h₁₂
        exact h10 h₁₂.symm
      have hc₂₁ : ∃ a, i₂ ∈ R_set a ∧ j₁ ∈ C_set a := by
        by_contra h
        simp only [h, ↓reduceIte] at h₂₁
        exact h10 h₂₁.symm
      obtain ⟨a₁, ha₁R, ha₁C⟩ := hc₁₁
      obtain ⟨a₂, ha₂R, ha₂C⟩ := hc₁₂
      obtain ⟨a₃, ha₃R, ha₃C⟩ := hc₂₁
      have ha₁₂ : a₁ = a₂ := by
        by_contra hne
        exact (Finset.disjoint_left.mp (hR hne) ha₁R ha₂R).elim
      have ha₁₃ : a₁ = a₃ := by
        by_contra hne
        exact (Finset.disjoint_left.mp (hC hne) ha₁C ha₃C).elim
      subst ha₁₂ ha₁₃
      rw [hB i₂ j₂]
      have hcond : ∃ a, i₂ ∈ R_set a ∧ j₂ ∈ C_set a := ⟨a₁, ha₃R, ha₂C⟩
      simp [hcond]

/-- On finite index sets over an additive commutative monoid with `1 ≠ 0`, a matrix is blocky
if and only if it is a finite sum of indicator matrices of pairwise disjoint rectangles. -/
theorem isBlocky_iff_exists_sum_rect {m n R : Type*} [Finite m] [Finite n]
    [AddCommMonoid R] [One R] (h10 : (1 : R) ≠ 0) (B : Matrix m n R) :
    B.IsBlocky ↔
      ∃ (k : ℕ) (R_set : Fin k → Finset m) (C_set : Fin k → Finset n),
        Pairwise (fun a b ↦ Disjoint (R_set a) (R_set b)) ∧
        Pairwise (fun a b ↦ Disjoint (C_set a) (C_set b)) ∧
        B = ∑ a : Fin k, Matrix.of fun i j ↦ if i ∈ R_set a ∧ j ∈ C_set a then (1 : R) else 0 := by
  classical
  rw [isBlocky_iff_exists_disjoint_rectangles h10 B]
  refine exists_congr fun k ↦ exists_congr fun R_set ↦ exists_congr fun C_set ↦ ?_
  refine and_congr_right fun hR ↦ and_congr_right fun _ ↦ ?_
  have hsum_entry (i : m) (j : n) :
      (∑ a : Fin k, Matrix.of fun i' j' ↦ if i' ∈ R_set a ∧ j' ∈ C_set a then (1 : R) else 0) i j =
        if ∃ a, i ∈ R_set a ∧ j ∈ C_set a then 1 else 0 := by
    rw [Matrix.sum_apply]
    by_cases hex : ∃ a, i ∈ R_set a ∧ j ∈ C_set a
    · obtain ⟨a₀, ha₀⟩ := hex
      have hcond : ∃ a, i ∈ R_set a ∧ j ∈ C_set a := ⟨a₀, ha₀⟩
      simp only [hcond, ↓reduceIte]
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀]
      · intro b _ hb
        have hni : i ∉ R_set b := fun hib ↦ Finset.disjoint_left.mp (hR hb.symm) ha₀.1 hib
        simp [hni]
      · intro hmem
        exact (hmem (Finset.mem_univ a₀)).elim
    · simp only [hex, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hna : ¬ (i ∈ R_set a ∧ j ∈ C_set a) := fun ha ↦ hex ⟨a, ha⟩
      simp [hna]
  constructor
  · intro hB
    ext i j
    rw [hB i j]
    exact (hsum_entry i j).symm
  · rintro rfl i j
    exact hsum_entry i j

end IsBlocky

/-! ### 3. Block Complexity and Algebraic / Structural Properties -/

section BlockComplexity

/-- The *block complexity* of an integer matrix `A : Matrix m n ℤ` is the minimum number `L : ℕ`
of blocky matrices `B : Fin L → Matrix m n ℤ` and signs `σ : Fin L → ℤ` (`±1`) needed to
express `A = ∑ k : Fin L, σ k • B k`. -/
noncomputable def blockComplexity {m n : Type*} (A : Matrix m n ℤ) : ℕ :=
  sInf { L : ℕ | ∃ (B : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ),
    (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ A = ∑ k : Fin L, σ k • B k }

/-- Definitional expansion of `Matrix.blockComplexity`. -/
theorem blockComplexity_def {m n : Type*} (A : Matrix m n ℤ) :
    A.blockComplexity =
      sInf { L : ℕ | ∃ (B : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ),
        (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ A = ∑ k : Fin L, σ k • B k } :=
  rfl

private theorem isBlocky_single {m n R : Type*} [Zero R] [One R] (i₀ : m) (j₀ : n) :
    (Matrix.of fun i j ↦
      @ite _ (i = i₀ ∧ j = j₀) (Classical.propDecidable _) (1 : R) 0).IsBlocky := by
  classical
  refine ⟨fun i j ↦ ?_, fun i₁ i₂ j₁ j₂ h₁₁ h₁₂ h₂₁ ↦ ?_⟩
  · by_cases h : i = i₀ ∧ j = j₀ <;> simp [h]
  · by_cases h11 : i₁ = i₀ ∧ j₁ = j₀
    · by_cases h12 : i₁ = i₀ ∧ j₂ = j₀
      · by_cases h21 : i₂ = i₀ ∧ j₁ = j₀
        · simp [h21.1, h12.2]
        · simp only [of_apply] at h₂₁
          split_ifs at h₂₁
          by_cases h22 : i₂ = i₀ ∧ j₂ = j₀ <;> simp [h22, h₂₁]
      · simp only [of_apply] at h₁₂
        split_ifs at h₁₂
        by_cases h22 : i₂ = i₀ ∧ j₂ = j₀ <;> simp [h22, h₁₂]
    · simp only [of_apply] at h₁₁
      split_ifs at h₁₁
      by_cases h22 : i₂ = i₀ ∧ j₂ = j₀ <;> simp [h22, h₁₁]

/-- Upper bound on `Matrix.blockComplexity` from an explicit signed sum of blocky matrices. -/
theorem blockComplexity_le_of_eq_sum {m n : Type*} {A : Matrix m n ℤ} {L : ℕ}
    (B : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ)
    (hB : ∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) (hA : A = ∑ k : Fin L, σ k • B k) :
    A.blockComplexity ≤ L :=
  Nat.sInf_le ⟨B, σ, hB, hA⟩

/-- Every finite integer matrix is a finite signed sum of blocky matrices. -/
theorem exists_signed_sum_isBlocky {m n : Type*} [Finite m] [Finite n] (A : Matrix m n ℤ) :
    ∃ (L : ℕ) (B : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ),
      (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ A = ∑ k : Fin L, σ k • B k := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  have hrec : ∀ S : ℕ, ∀ A : Matrix m n ℤ,
      (∑ i : m, ∑ j : n, (A i j).natAbs) = S →
      ∃ (L : ℕ) (B : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ),
        (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ A = ∑ k : Fin L, σ k • B k := by
    intro S
    induction S with
    | zero =>
      intro A hS
      have hA0 : A = 0 := by
        ext i j
        have hi : (∑ j' : n, (A i j').natAbs) = 0 :=
          Finset.sum_eq_zero_iff.mp hS i (Finset.mem_univ i)
        have hij : (A i j).natAbs = 0 :=
          Finset.sum_eq_zero_iff.mp hi j (Finset.mem_univ j)
        exact Int.natAbs_eq_zero.mp hij
      exact ⟨0, Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k, by simp [hA0]⟩
    | succ k ih =>
      intro A hS
      have hne0 : ∃ i₀ : m, ∃ j₀ : n, A i₀ j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hz : (∑ i : m, ∑ j : n, (A i j).natAbs) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          simp [hall i j]
        omega
      obtain ⟨i₀, j₀, hij₀⟩ := hne0
      let s : ℤ := if 0 < A i₀ j₀ then 1 else -1
      let E : Matrix m n ℤ :=
        Matrix.of fun i j ↦ @ite _ (i = i₀ ∧ j = j₀) (Classical.propDecidable _) 1 0
      have hE : E.IsBlocky := isBlocky_single i₀ j₀
      have hs : s = 1 ∨ s = -1 := by
        by_cases hpos : 0 < A i₀ j₀
        · left; simp [s, hpos]
        · right; simp [s, hpos]
      let A' : Matrix m n ℤ := A - s • E
      have hdrop : (A' i₀ j₀).natAbs + 1 = (A i₀ j₀).natAbs := by
        have hE₀ : E i₀ j₀ = 1 := by simp [E]
        have hA'₀ : A' i₀ j₀ = A i₀ j₀ - s := by simp [A', hE₀]
        rw [hA'₀]
        by_cases hpos : 0 < A i₀ j₀
        · have hs1 : s = 1 := by simp [s, hpos]
          rw [hs1]
          omega
        · have hneg : A i₀ j₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hij₀
          have hsneg : s = -1 := by simp [s, hpos]
          rw [hsneg]
          omega
      have hsum' : (∑ i : m, ∑ j : n, (A' i j).natAbs) + 1 = k + 1 := by
        rw [← hS]
        have hrow_eq : ∀ i : m, i ≠ i₀ →
            (∑ j : n, (A' i j).natAbs) = ∑ j : n, (A i j).natAbs := by
          intro i hi
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hEij : E i j = 0 := by simp [E, hi]
          simp [A', hEij]
        have hrow_i₀ :
            (∑ j : n, (A' i₀ j).natAbs) + 1 = ∑ j : n, (A i₀ j).natAbs := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (A' i₀ j).natAbs) (Finset.mem_univ j₀),
              ← Finset.add_sum_erase Finset.univ (fun j ↦ (A i₀ j).natAbs) (Finset.mem_univ j₀)]
          have herase :
              (∑ j ∈ Finset.univ.erase j₀, (A' i₀ j).natAbs) =
                ∑ j ∈ Finset.univ.erase j₀, (A i₀ j).natAbs := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            have hEij : E i₀ j = 0 := by simp [E, hne]
            simp [A', hEij]
          rw [herase]
          omega
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : n, (A' i j).natAbs)
              (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : n, (A i j).natAbs)
              (Finset.mem_univ i₀)]
        have herase :
            (∑ i ∈ Finset.univ.erase i₀, ∑ j : n, (A' i j).natAbs) =
              ∑ i ∈ Finset.univ.erase i₀, ∑ j : n, (A i j).natAbs :=
          Finset.sum_congr rfl fun i hi ↦ hrow_eq i (Finset.mem_erase.mp hi).1
        rw [herase]
        omega
      have hS' : (∑ i : m, ∑ j : n, (A' i j).natAbs) = k := Nat.succ.inj hsum'
      obtain ⟨L', B', σ', hB', hA'⟩ := ih A' hS'
      let B : Fin (L' + 1) → Matrix m n ℤ := Fin.snoc B' E
      let σ : Fin (L' + 1) → ℤ := Fin.snoc σ' s
      refine ⟨L' + 1, B, σ, fun r ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · exact ⟨by simpa [B] using hE, by simpa [σ] using hs⟩
        · exact ⟨by simpa [B] using (hB' r').1, by simpa [σ] using (hB' r').2⟩
      · rw [Fin.sum_univ_castSucc]
        have hhead : (∑ r' : Fin L', σ r'.castSucc • B r'.castSucc) =
            ∑ r' : Fin L', σ' r' • B' r' :=
          Finset.sum_congr rfl fun r' _ ↦ by simp [B, σ]
        rw [hhead, ← hA']
        simp [B, σ, A']
  exact hrec (∑ i : m, ∑ j : n, (A i j).natAbs) A rfl

/-- Attainment of the minimum decomposition length `Matrix.blockComplexity` for finite integer
matrices. -/
theorem exists_signed_sum_isBlocky_eq_blockComplexity {m n : Type*} [Finite m] [Finite n]
    (A : Matrix m n ℤ) :
    ∃ (B : Fin A.blockComplexity → Matrix m n ℤ) (σ : Fin A.blockComplexity → ℤ),
      (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧
        A = ∑ k : Fin A.blockComplexity, σ k • B k := by
  obtain ⟨L, hL⟩ := exists_signed_sum_isBlocky A
  exact Nat.sInf_mem (s := { L : ℕ | ∃ (B : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ),
    (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ A = ∑ k : Fin L, σ k • B k }) ⟨L, hL⟩

/-- The zero matrix has block complexity `0`. -/
@[simp] theorem blockComplexity_zero {m n : Type*} :
    (0 : Matrix m n ℤ).blockComplexity = 0 :=
  Nat.eq_zero_of_le_zero <|
    blockComplexity_le_of_eq_sum Fin.elim0 Fin.elim0 (fun k ↦ Fin.elim0 k) (by simp)

/-- A finite integer matrix has block complexity `0` if and only if it is the zero matrix. -/
@[simp] theorem blockComplexity_eq_zero_iff {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m n ℤ} : A.blockComplexity = 0 ↔ A = 0 := by
  constructor
  · intro h
    obtain ⟨B, σ, _, hA⟩ := exists_signed_sum_isBlocky_eq_blockComplexity A
    rw [hA]
    exact Finset.sum_eq_zero fun k _ ↦ by have := k.isLt; omega
  · rintro rfl
    exact blockComplexity_zero

/-- Negating an integer matrix preserves its block complexity. -/
@[simp] theorem blockComplexity_neg {m n : Type*} (A : Matrix m n ℤ) :
    (-A).blockComplexity = A.blockComplexity := by
  have hset :
      { L : ℕ | ∃ (B : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ),
        (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ -A = ∑ k : Fin L, σ k • B k } =
      { L : ℕ | ∃ (B : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ),
        (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ A = ∑ k : Fin L, σ k • B k } := by
    ext L
    constructor
    · rintro ⟨B, σ, hB, hA⟩
      refine ⟨B, fun k ↦ -σ k, fun k ↦ ⟨(hB k).1, ?_⟩, ?_⟩
      · rcases (hB k).2 with h | h <;> simp [h]
      · rw [← neg_neg A, hA, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [neg_smul]
    · rintro ⟨B, σ, hB, hA⟩
      refine ⟨B, fun k ↦ -σ k, fun k ↦ ⟨(hB k).1, ?_⟩, ?_⟩
      · rcases (hB k).2 with h | h <;> simp [h]
      · rw [hA, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [neg_smul]
  simp only [blockComplexity_def, hset]

/-- Subadditivity of `Matrix.blockComplexity` under matrix addition. -/
theorem blockComplexity_add_le {m n : Type*} [Finite m] [Finite n]
    (A₁ A₂ : Matrix m n ℤ) :
    (A₁ + A₂).blockComplexity ≤ A₁.blockComplexity + A₂.blockComplexity := by
  obtain ⟨B₁, σ₁, hB₁, hA₁⟩ := exists_signed_sum_isBlocky_eq_blockComplexity A₁
  obtain ⟨B₂, σ₂, hB₂, hA₂⟩ := exists_signed_sum_isBlocky_eq_blockComplexity A₂
  let B : Fin (A₁.blockComplexity + A₂.blockComplexity) → Matrix m n ℤ := Fin.append B₁ B₂
  let σ : Fin (A₁.blockComplexity + A₂.blockComplexity) → ℤ := Fin.append σ₁ σ₂
  refine blockComplexity_le_of_eq_sum B σ (fun k ↦ ?_) ?_
  · refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
    · exact ⟨by simpa [B] using (hB₁ k₁).1, by simpa [σ] using (hB₁ k₁).2⟩
    · exact ⟨by simpa [B] using (hB₂ k₂).1, by simpa [σ] using (hB₂ k₂).2⟩
  · rw [Fin.sum_univ_add]
    calc
      A₁ + A₂ = (∑ k₁ : Fin A₁.blockComplexity, σ₁ k₁ • B₁ k₁) +
          (∑ k₂ : Fin A₂.blockComplexity, σ₂ k₂ • B₂ k₂) := by rw [← hA₁, ← hA₂]
      _ = (∑ k₁ : Fin A₁.blockComplexity,
              σ (Fin.castAdd A₂.blockComplexity k₁) • B (Fin.castAdd A₂.blockComplexity k₁)) +
          (∑ k₂ : Fin A₂.blockComplexity,
              σ (Fin.natAdd A₁.blockComplexity k₂) • B (Fin.natAdd A₁.blockComplexity k₂)) := by
          congr 1
          · refine Finset.sum_congr rfl fun k₁ _ ↦ by simp [B, σ]
          · refine Finset.sum_congr rfl fun k₂ _ ↦ by simp [B, σ]

/-- Subadditivity of `Matrix.blockComplexity` under matrix subtraction. -/
theorem blockComplexity_sub_le {m n : Type*} [Finite m] [Finite n]
    (A₁ A₂ : Matrix m n ℤ) :
    (A₁ - A₂).blockComplexity ≤ A₁.blockComplexity + A₂.blockComplexity := by
  rw [sub_eq_add_neg]
  exact (blockComplexity_add_le A₁ (-A₂)).trans_eq (by rw [blockComplexity_neg])

/-- Subadditivity of `Matrix.blockComplexity` over finite sums. -/
theorem blockComplexity_sum_le {m n ι : Type*} [Finite m] [Finite n]
    (s : Finset ι) (f : ι → Matrix m n ℤ) :
    (∑ i ∈ s, f i).blockComplexity ≤ ∑ i ∈ s, (f i).blockComplexity := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (blockComplexity_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- Transposing an integer matrix preserves its block complexity. -/
@[simp] theorem blockComplexity_transpose {m n : Type*} (A : Matrix m n ℤ) :
    Aᵀ.blockComplexity = A.blockComplexity := by
  have hset :
      { L : ℕ | ∃ (B : Fin L → Matrix n m ℤ) (σ : Fin L → ℤ),
        (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ Aᵀ = ∑ k : Fin L, σ k • B k } =
      { L : ℕ | ∃ (B : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ),
        (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ A = ∑ k : Fin L, σ k • B k } := by
    ext L
    constructor
    · rintro ⟨B, σ, hB, hA⟩
      refine ⟨fun k ↦ (B k)ᵀ, σ, fun k ↦ ⟨(hB k).1.transpose, (hB k).2⟩, ?_⟩
      have := congrArg Matrix.transpose hA
      simpa [transpose_transpose, transpose_sum, transpose_smul] using this
    · rintro ⟨B, σ, hB, hA⟩
      refine ⟨fun k ↦ (B k)ᵀ, σ, fun k ↦ ⟨(hB k).1.transpose, (hB k).2⟩, ?_⟩
      have := congrArg Matrix.transpose hA
      simpa [transpose_sum, transpose_smul] using this
  simp only [blockComplexity_def, hset]

/-- Taking any submatrix cannot increase `Matrix.blockComplexity`. -/
theorem blockComplexity_submatrix_le {m n m' n' : Type*} [Finite m] [Finite n]
    (A : Matrix m n ℤ) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).blockComplexity ≤ A.blockComplexity := by
  obtain ⟨B, σ, hB, hA⟩ := exists_signed_sum_isBlocky_eq_blockComplexity A
  refine blockComplexity_le_of_eq_sum (fun k ↦ (B k).submatrix f g) σ
    (fun k ↦ ⟨(hB k).1.submatrix f g, (hB k).2⟩) ?_
  ext i j
  have hij := congrFun (congrFun hA (f i)) (g j)
  rw [submatrix_apply, hij, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ rfl

/-- Reindexing along surjective row and column maps preserves `Matrix.blockComplexity`
(duplicating or permuting rows and columns leaves block complexity unchanged). -/
theorem blockComplexity_submatrix_of_surjective {m n m' n' : Type*}
    (A : Matrix m n ℤ) {f : m' → m} {g : n' → n}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (A.submatrix f g).blockComplexity = A.blockComplexity := by
  let fInv : m → m' := Function.surjInv hf
  let gInv : n → n' := Function.surjInv hg
  have hset :
      { L : ℕ | ∃ (B : Fin L → Matrix m' n' ℤ) (σ : Fin L → ℤ),
        (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧
          A.submatrix f g = ∑ k : Fin L, σ k • B k } =
      { L : ℕ | ∃ (B : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ),
        (∀ k, (B k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ A = ∑ k : Fin L, σ k • B k } := by
    ext L
    constructor
    · rintro ⟨B, σ, hB, hA⟩
      refine ⟨fun k ↦ (B k).submatrix fInv gInv, σ,
        fun k ↦ ⟨(hB k).1.submatrix fInv gInv, (hB k).2⟩, ?_⟩
      ext i j
      have hij := congrFun (congrFun hA (fInv i)) (gInv j)
      rw [submatrix_apply, Function.surjInv_eq hf, Function.surjInv_eq hg] at hij
      rw [hij, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ rfl
    · rintro ⟨B, σ, hB, hA⟩
      refine ⟨fun k ↦ (B k).submatrix f g, σ,
        fun k ↦ ⟨(hB k).1.submatrix f g, (hB k).2⟩, ?_⟩
      ext i j
      have hij := congrFun (congrFun hA (f i)) (g j)
      rw [submatrix_apply, hij, Matrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ rfl
  simp only [blockComplexity_def, hset]

/-- Every blocky integer matrix has block complexity at most `1`. -/
theorem blockComplexity_of_isBlocky_le_one {m n : Type*} {B : Matrix m n ℤ} (hB : B.IsBlocky) :
    B.blockComplexity ≤ 1 :=
  blockComplexity_le_of_eq_sum (fun _ ↦ B) (fun _ ↦ 1) (fun _ ↦ ⟨hB, Or.inl rfl⟩) (by simp)

/-- Every nonzero blocky integer matrix has block complexity equal to `1`. -/
theorem blockComplexity_of_isBlocky_ne_zero {m n : Type*} {B : Matrix m n ℤ}
    (hB : B.IsBlocky) (hne : B ≠ 0) : B.blockComplexity = 1 := by
  refine le_antisymm (blockComplexity_of_isBlocky_le_one hB) ?_
  by_contra hlt
  have h0 : B.blockComplexity = 0 := by omega
  have hmem :
      B.blockComplexity ∈
        { L : ℕ | ∃ (B' : Fin L → Matrix m n ℤ) (σ : Fin L → ℤ),
          (∀ k, (B' k).IsBlocky ∧ (σ k = 1 ∨ σ k = -1)) ∧ B = ∑ k : Fin L, σ k • B' k } :=
    Nat.sInf_mem ⟨1, fun _ ↦ B, fun _ ↦ 1, fun _ ↦ ⟨hB, Or.inl rfl⟩, by simp⟩
  rw [h0] at hmem
  obtain ⟨_, _, _, hB0⟩ := hmem
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hB0
  exact hne hB0

end BlockComplexity

/-! ### 4. Row `ℓ¹` Bounds -/

section RowL1Bounds

attribute [local instance] Classical.propDecidable

/-- An entrywise nonnegative finite integer matrix has block complexity bounded by its maximum
row `ℓ¹` norm. -/
theorem blockComplexity_le_maxRowL1Norm_of_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (hnn : ∀ x y, 0 ≤ A x y) :
    A.blockComplexity ≤ Finset.univ.sup fun x : m ↦ ∑ y : n, (A x y).natAbs := by
  classical
  have hind : ∀ k : ℕ, ∀ A : Matrix m n ℤ, (∀ x y, 0 ≤ A x y) →
      (Finset.univ.sup fun x : m ↦ ∑ y : n, (A x y).natAbs) ≤ k → A.blockComplexity ≤ k := by
    intro k
    induction k with
    | zero =>
      intro A hnn hsup
      have hA0 : A = 0 := by
        ext x y
        have hrow : (∑ y' : n, (A x y').natAbs) ≤ 0 :=
          (Finset.le_sup (f := fun x' : m ↦ ∑ y' : n, (A x' y').natAbs) (Finset.mem_univ x)).trans
            hsup
        have hy : (A x y).natAbs = 0 :=
          Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hrow) y (Finset.mem_univ y)
        exact Int.natAbs_eq_zero.mp hy
      simp [hA0]
    | succ k ih =>
      intro A hnn hsup
      by_cases hle : (Finset.univ.sup fun x : m ↦ ∑ y : n, (A x y).natAbs) ≤ k
      · exact (ih A hnn hle).trans (Nat.le_succ k)
      · let yChoice : m → Option n := fun x ↦
          if h : ∃ y : n, A x y ≠ 0 then some h.choose else none
        let B : Matrix m n ℤ :=
          Matrix.of fun x y ↦ if yChoice x = some y then 1 else 0
        have hB : B.IsBlocky := by
          refine isBlocky_of_row_subsingleton (fun x y ↦ ?_) (fun x y₁ y₂ h1 h2 ↦ ?_)
          · by_cases hy : yChoice x = some y <;> simp [B, hy]
          · have hy₁ : yChoice x = some y₁ := by
              by_contra hne
              simp [B, hne] at h1
            have hy₂ : yChoice x = some y₂ := by
              by_contra hne
              simp [B, hne] at h2
            exact Option.some.inj (hy₁.symm.trans hy₂)
        let A' : Matrix m n ℤ := A - B
        have hnn' : ∀ x y, 0 ≤ A' x y := by
          intro x y
          by_cases hy : yChoice x = some y
          · have hex : ∃ y' : n, A x y' ≠ 0 := by
              by_contra hno
              simp [yChoice, hno] at hy
            have hy_eq : hex.choose = y := by
              have hsome : some hex.choose = some y := by simpa [yChoice, hex] using hy
              exact Option.some.inj hsome
            have hne0 : A x y ≠ 0 := hy_eq ▸ hex.choose_spec
            have hge1 : 1 ≤ A x y := lt_of_le_of_ne (hnn x y) (Ne.symm hne0)
            have hBxy : B x y = 1 := by simp [B, hy]
            simp [A', hBxy, hge1]
          · have hBxy : B x y = 0 := by simp [B, hy]
            simp [A', hBxy, hnn x y]
        have hsup' : (Finset.univ.sup fun x : m ↦ ∑ y : n, (A' x y).natAbs) ≤ k := by
          refine Finset.sup_le fun x _ ↦ ?_
          by_cases hex : ∃ y : n, A x y ≠ 0
          · let y₀ : n := hex.choose
            have hy₀ : yChoice x = some y₀ := by simp [yChoice, hex, y₀]
            have hne0 : A x y₀ ≠ 0 := hex.choose_spec
            have hge1 : 1 ≤ A x y₀ := lt_of_le_of_ne (hnn x y₀) (Ne.symm hne0)
            have hB₀ : B x y₀ = 1 := by simp [B, hy₀]
            have hA'₀ : A' x y₀ = A x y₀ - 1 := by
              dsimp only [A']
              rw [Matrix.sub_apply, hB₀]
            have hdrop : (A' x y₀).natAbs + 1 = (A x y₀).natAbs := by
              rw [hA'₀]
              omega
            have herase :
                (∑ y ∈ Finset.univ.erase y₀, (A' x y).natAbs) =
                  ∑ y ∈ Finset.univ.erase y₀, (A x y).natAbs := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
              have hny : yChoice x ≠ some y := by
                rw [hy₀]
                exact fun hs ↦ hne (Option.some.inj hs).symm
              have hBxy : B x y = 0 := by simp [B, hny]
              simp [A', hBxy]
            have hrow_sum :
                (∑ y : n, (A' x y).natAbs) + 1 = ∑ y : n, (A x y).natAbs := by
              rw [← Finset.add_sum_erase Finset.univ (fun y ↦ (A' x y).natAbs)
                    (Finset.mem_univ y₀),
                  ← Finset.add_sum_erase Finset.univ (fun y ↦ (A x y).natAbs)
                    (Finset.mem_univ y₀),
                  herase]
              omega
            have hrow_le : (∑ y : n, (A x y).natAbs) ≤ k + 1 :=
              (Finset.le_sup (f := fun x' : m ↦ ∑ y : n, (A x' y).natAbs)
                (Finset.mem_univ x)).trans hsup
            omega
          · have hy_none : yChoice x = none := by simp [yChoice, hex]
            have hz : ∑ y : n, (A' x y).natAbs = 0 := by
              refine Finset.sum_eq_zero fun y _ ↦ ?_
              have hA0 : A x y = 0 := by
                by_contra hne
                exact hex ⟨y, hne⟩
              have hB0 : B x y = 0 := by simp [B, hy_none]
              simp [A', hA0, hB0]
            omega
        have hA_eq : A = A' + B := by simp [A']
        rw [hA_eq]
        exact (blockComplexity_add_le A' B).trans
          (Nat.add_le_add (ih A' hnn' hsup') (blockComplexity_of_isBlocky_le_one hB))
  exact hind _ A hnn le_rfl

/-- Every finite integer matrix has block complexity at most twice its maximum row `ℓ¹` norm. -/
theorem blockComplexity_le_two_mul_maxRowL1Norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) :
    A.blockComplexity ≤ 2 * (Finset.univ.sup fun x : m ↦ ∑ y : n, (A x y).natAbs) := by
  let Apos : Matrix m n ℤ := Matrix.of fun x y ↦ max (A x y) 0
  let Aneg : Matrix m n ℤ := Matrix.of fun x y ↦ max (-A x y) 0
  have hsplit : A = Apos - Aneg := by
    ext x y
    dsimp only [Apos, Aneg]
    rw [Matrix.sub_apply, of_apply, of_apply]
    omega
  have hnn_pos : ∀ x y, 0 ≤ Apos x y := fun x y ↦ le_max_right _ _
  have hnn_neg : ∀ x y, 0 ≤ Aneg x y := fun x y ↦ le_max_right _ _
  have hsup_pos :
      (Finset.univ.sup fun x : m ↦ ∑ y : n, (Apos x y).natAbs) ≤
        Finset.univ.sup fun x : m ↦ ∑ y : n, (A x y).natAbs := by
    refine Finset.sup_le fun x _ ↦ ?_
    refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_)
      (Finset.le_sup (f := fun x' : m ↦ ∑ y : n, (A x' y).natAbs) (Finset.mem_univ x))
    simp only [Apos, of_apply]
    omega
  have hsup_neg :
      (Finset.univ.sup fun x : m ↦ ∑ y : n, (Aneg x y).natAbs) ≤
        Finset.univ.sup fun x : m ↦ ∑ y : n, (A x y).natAbs := by
    refine Finset.sup_le fun x _ ↦ ?_
    refine le_trans (Finset.sum_le_sum fun y _ ↦ ?_)
      (Finset.le_sup (f := fun x' : m ↦ ∑ y : n, (A x' y).natAbs) (Finset.mem_univ x))
    simp only [Aneg, of_apply]
    omega
  have h1 := blockComplexity_le_maxRowL1Norm_of_nonneg Apos hnn_pos
  have h2 := blockComplexity_le_maxRowL1Norm_of_nonneg Aneg hnn_neg
  calc
    A.blockComplexity = (Apos - Aneg).blockComplexity := by rw [hsplit]
    _ ≤ Apos.blockComplexity + Aneg.blockComplexity :=
      blockComplexity_sub_le Apos Aneg
    _ ≤ (Finset.univ.sup fun x : m ↦ ∑ y : n, (A x y).natAbs) +
          (Finset.univ.sup fun x : m ↦ ∑ y : n, (A x y).natAbs) :=
        Nat.add_le_add (h1.trans hsup_pos) (h2.trans hsup_neg)
    _ = 2 * (Finset.univ.sup fun x : m ↦ ∑ y : n, (A x y).natAbs) := (two_mul _).symm

end RowL1Bounds

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

attribute [local instance] Classical.propDecidable

/-- Non-vacuity and non-tautology witness for `Matrix.IsBlocky`: on any nontrivial index types
`m` and `n` over a ring/semiring with `1 ≠ 0`, there exist both a blocky matrix (`0`) and a
`{0, 1}`-valued non-blocky matrix (missing a single corner of a `2 × 2` submatrix). -/
theorem exists_isBlocky_and_not_isBlocky {m n R : Type*} [Nontrivial m] [Nontrivial n]
    [Zero R] [One R] (h10 : (1 : R) ≠ 0) :
    (∃ B : Matrix m n R, B.IsBlocky) ∧ ∃ C : Matrix m n R, ¬ C.IsBlocky := by
  refine ⟨⟨0, isBlocky_zero⟩, ?_⟩
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne m
  obtain ⟨j₁, j₂, hj⟩ := exists_pair_ne n
  let C : Matrix m n R :=
    Matrix.of fun i j ↦
      if (i = i₁ ∧ j = j₁) ∨ (i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁) then 1 else 0
  refine ⟨C, fun hC ↦ ?_⟩
  have h11 : C i₁ j₁ = 1 := by simp [C]
  have h12 : C i₁ j₂ = 1 := by simp [C]
  have h21 : C i₂ j₁ = 1 := by simp [C]
  have h22 : C i₂ j₂ = 1 := hC.corner h11 h12 h21
  have hnot : ¬ ((i₂ = i₁ ∧ j₂ = j₁) ∨ (i₂ = i₁ ∧ j₂ = j₂) ∨ (i₂ = i₂ ∧ j₂ = j₁)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
    · exact hi h.symm
    · exact hi h.symm
    · exact hj h.symm
  have h22_zero : C i₂ j₂ = 0 := by
    dsimp only [C]
    rw [of_apply]
    split_ifs
    rfl
  exact h10 (h22.symm.trans h22_zero)

/-- The `2 × 2` corner matrix `!![(1 : ℤ), 0; 1, 1]` is not blocky. -/
theorem not_isBlocky_corner_finTwo :
    ¬ (!![(1 : ℤ), 0; 1, 1]).IsBlocky := by
  intro h
  have h10 : (!![(1 : ℤ), 0; 1, 1]) 1 0 = 1 := rfl
  have h11 : (!![(1 : ℤ), 0; 1, 1]) 1 1 = 1 := rfl
  have h00 : (!![(1 : ℤ), 0; 1, 1]) 0 0 = 1 := rfl
  have h01 : (!![(1 : ℤ), 0; 1, 1]) 0 1 = 1 := h.corner h10 h11 h00
  norm_num at h01

/-- The `2 × 2` corner matrix `!![(1 : ℤ), 0; 1, 1]` has block complexity equal to `2`,
separating block complexity `2` from blocky matrices (`≤ 1`) and attaining the nonnegative row
`ℓ¹` bound of `blockComplexity_le_maxRowL1Norm_of_nonneg` (`maxRowL1Norm = 2`). -/
theorem blockComplexity_corner_finTwo :
    (!![(1 : ℤ), 0; 1, 1]).blockComplexity = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![(1 : ℤ), 0; 1, 1]
  let E : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hE : E.IsBlocky := by
    refine isBlocky_of_row_subsingleton (fun i j ↦ ?_) (fun i j₁ j₂ h1 h2 ↦ ?_)
    · by_cases h : i = 1 ∧ j = 0 <;> simp [E, h]
    · fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all [E]
  have hA_eq : A = (1 : Matrix (Fin 2) (Fin 2) ℤ) + E := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, E]
  have hle : A.blockComplexity ≤ 2 := by
    rw [hA_eq]
    exact (blockComplexity_add_le 1 E).trans
      (Nat.add_le_add (blockComplexity_of_isBlocky_le_one isBlocky_one)
        (blockComplexity_of_isBlocky_le_one hE))
  have hge : 2 ≤ A.blockComplexity := by
    by_contra hlt
    have hlt' : A.blockComplexity = 0 ∨ A.blockComplexity = 1 := by omega
    rcases hlt' with h0 | h1
    · have hA0 : A = 0 := blockComplexity_eq_zero_iff.mp h0
      have h00 : A 0 0 = 0 := congrFun (congrFun hA0 0) 0
      norm_num [A] at h00
    · obtain ⟨B, σ, hB, hA_sum⟩ := exists_signed_sum_isBlocky_eq_blockComplexity A
      let k₀ : Fin A.blockComplexity := ⟨0, by omega⟩
      have hsum1 : ∑ k : Fin A.blockComplexity, σ k • B k = σ k₀ • B k₀ :=
        Finset.sum_eq_single k₀
          (fun k _ hk ↦ absurd (Fin.ext (by have := k.isLt; omega)) hk)
          (fun hmem ↦ absurd (Finset.mem_univ k₀) hmem)
      rw [hsum1] at hA_sum
      have hB0 : (B k₀).IsBlocky := (hB k₀).1
      have hσ0 : σ k₀ = 1 ∨ σ k₀ = -1 := (hB k₀).2
      rcases hσ0 with hs1 | hsneg
      · rw [hs1, one_smul] at hA_sum
        exact not_isBlocky_corner_finTwo (show A.IsBlocky from hA_sum ▸ hB0)
      · have h00 : A 0 0 = -(B k₀ 0 0) := by
          have := congrFun (congrFun hA_sum 0) 0
          simpa [hsneg] using this
        have hB00 : B k₀ 0 0 = 0 ∨ B k₀ 0 0 = 1 := hB0.zero_or_one 0 0
        have hA00 : A 0 0 = 1 := rfl
        omega
  exact le_antisymm hle hge

/-- The `2 × 2` identity matrix `1 : Matrix (Fin 2) (Fin 2) ℤ` is blocky. -/
theorem isBlocky_one_finTwo : (1 : Matrix (Fin 2) (Fin 2) ℤ).IsBlocky :=
  isBlocky_one

/-- The `2 × 2` identity matrix `1 : Matrix (Fin 2) (Fin 2) ℤ` has block complexity `1`. -/
theorem blockComplexity_one_finTwo : (1 : Matrix (Fin 2) (Fin 2) ℤ).blockComplexity = 1 :=
  blockComplexity_of_isBlocky_ne_zero isBlocky_one fun h ↦ by
    have h00 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := congrFun (congrFun h 0) 0
    simp at h00

end Witnesses

end Matrix
