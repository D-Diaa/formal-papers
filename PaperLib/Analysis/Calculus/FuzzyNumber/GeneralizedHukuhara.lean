module

public import PaperLib.Analysis.Calculus.FuzzyNumber.Hukuhara

/-!
# Generalized Hukuhara Difference and Differentiability of Fuzzy-Number-Valued Functions

This module develops the generalized Hukuhara (gH) difference on `PaperLib.FuzzyNumber` and
two-sided generalized Hukuhara differentiability for fuzzy-number-valued functions
`ℝ → PaperLib.FuzzyNumber`, proved under standard Lean axioms:

1. **Generalized Hukuhara difference** (`PaperLib.FuzzyNumber.IsGHDiff`,
   `PaperLib.FuzzyNumber.HasGHDiff`, `PaperLib.FuzzyNumber.ghDiff`): defines `IsGHDiff X Y Z` by
   `X = Y + Z ∨ Y = X + (-1 : ℝ) • Z`, establishes uniqueness even in the overlap between the two
   cases, proves the metric norm identity `dist Z 0 = dist X Y` and global `1`-Lipschitz stability
   `dist Z₁ Z₂ ≤ dist X₁ X₂ + dist Y₁ Y₂`, gives closed-form formulas for crisp and triangular
   fuzzy numbers in both spread-domination regimes, and provides positive and negative witnesses.
2. **Metric continuity of `ghDiff`** (`PaperLib.FuzzyNumber.tendsto_ghDiff_filter`,
   `PaperLib.FuzzyNumber.tendsto_ghDiff_nhdsWithin`, `PaperLib.FuzzyNumber.tendsto_ghDiff`):
   proves that `ghDiff` is jointly continuous in the supremum Hausdorff metric whenever the
   gH-difference exists along the filter and at the limit.
3. **Two-sided generalized Hukuhara differentiability**
   (`PaperLib.FuzzyNumber.HasFuzzyGHDerivAt`): defines two-sided gH-differentiability in
   `(PaperLib.FuzzyNumber, dist)`, proves uniqueness of the gH-derivative, deduces continuity at
   the point of differentiability, and gives non-crisp and negative witnesses.

## Main definitions

- `PaperLib.FuzzyNumber.IsGHDiff`, `PaperLib.FuzzyNumber.HasGHDiff`,
  `PaperLib.FuzzyNumber.ghDiff`: generalized Hukuhara difference relation, existence predicate, and
  totalized operator `X ⊖_{gH} Y`.
- `PaperLib.FuzzyNumber.HasFuzzyGHDerivAt`: two-sided generalized Hukuhara differentiability.

## Main results

- `PaperLib.FuzzyNumber.HasHukuharaDiff.isGHDiff`,
  `PaperLib.FuzzyNumber.HasHukuharaDiff.isGHDiff_symm`, `PaperLib.FuzzyNumber.IsGHDiff.unique`,
  `PaperLib.FuzzyNumber.IsGHDiff.dist_zero_eq`, `PaperLib.FuzzyNumber.IsGHDiff.dist_le`,
  `PaperLib.FuzzyNumber.isGHDiff_crisp`, `PaperLib.FuzzyNumber.isGHDiff_triangular_of_left`,
  `PaperLib.FuzzyNumber.isGHDiff_triangular_of_right`,
  `PaperLib.FuzzyNumber.exists_isGHDiff_non_hukuhara`,
  `PaperLib.FuzzyNumber.not_exists_isGHDiff_triangular`,
  `PaperLib.FuzzyNumber.HasGHDiff.ghDiff_spec`,
  `PaperLib.FuzzyNumber.IsGHDiff.ghDiff_eq`, `PaperLib.FuzzyNumber.HasGHDiff.dist_zero_eq`.
- `PaperLib.FuzzyNumber.tendsto_ghDiff_filter`,
  `PaperLib.FuzzyNumber.tendsto_ghDiff_nhdsWithin`, `PaperLib.FuzzyNumber.tendsto_ghDiff`.
- `PaperLib.FuzzyNumber.HasFuzzyGHDerivAt.unique`,
  `PaperLib.FuzzyNumber.HasFuzzyGHDerivAt.continuousAt`,
  `PaperLib.FuzzyNumber.hasFuzzyGHDerivAt_smul_of_pos`,
  `PaperLib.FuzzyNumber.exists_hasFuzzyGHDerivAt`,
  `PaperLib.FuzzyNumber.not_hasFuzzyGHDerivAt_const_of_ne`.

## References

- P. Diamond and P. Kloeden, *Metric Spaces of Fuzzy Sets: Theory and Applications*, World
  Scientific, 1994, doi:10.1142/2326.
- L. Stefanini and B. Bede, *Generalized Hukuhara differentiability of interval-valued functions
  and interval differential equations*, Nonlinear Anal. 71 (2009), 1311–1328,
  doi:10.1016/j.na.2008.12.005.
-/

public section

open Filter
open scoped Topology

namespace PaperLib

namespace FuzzyNumber

section GeneralizedHukuharaDifference

/-- `IsGHDiff X Y Z` states that `Z` is the generalized Hukuhara (gH) difference `X ⊖_{gH} Y`,
i.e., either `X = Y + Z` or `Y = X + (-1 : ℝ) • Z` in `FuzzyNumber`. -/
@[expose] def IsGHDiff (X Y Z : FuzzyNumber) : Prop :=
  X = Y + Z ∨ Y = X + (-1 : ℝ) • Z

/-- Definitional unfolding of `FuzzyNumber.IsGHDiff`. -/
lemma isGHDiff_def (X Y Z : FuzzyNumber) :
    IsGHDiff X Y Z = (X = Y + Z ∨ Y = X + (-1 : ℝ) • Z) := rfl

/-- Characterization of `FuzzyNumber.IsGHDiff`. -/
@[grind =]
lemma isGHDiff_iff {X Y Z : FuzzyNumber} :
    IsGHDiff X Y Z ↔ X = Y + Z ∨ Y = X + (-1 : ℝ) • Z := Iff.rfl

/-- Every classical Hukuhara difference `X ⊖ Y = Z` is a generalized Hukuhara difference. -/
theorem HasHukuharaDiff.isGHDiff {X Y Z : FuzzyNumber} (h : HasHukuharaDiff X Y Z) :
    IsGHDiff X Y Z :=
  Or.inl h

/-- If `Y ⊖ X = Z` exists in the classical Hukuhara sense, then `(-1 : ℝ) • Z` is the generalized
Hukuhara difference `X ⊖_{gH} Y`. -/
theorem HasHukuharaDiff.isGHDiff_symm {X Y Z : FuzzyNumber} (h : HasHukuharaDiff Y X Z) :
    IsGHDiff X Y ((-1 : ℝ) • Z) := by
  refine Or.inr ?_
  rw [smul_smul]
  norm_num
  exact h

private lemma isGHDiff_unique_mixed {X Y Z₁ Z₂ : FuzzyNumber}
    (h₁ : X = Y + Z₁) (h₂ : Y = X + (-1 : ℝ) • Z₂) : Z₁ = Z₂ := by
  have hzero : HasHukuharaDiff X X ((-1 : ℝ) • Z₂ + Z₁) := by
    rw [hasHukuharaDiff_iff, ← add_assoc, ← h₂, ← h₁]
  have heq0 : (-1 : ℝ) • Z₂ + Z₁ = 0 := hzero.unique (hasHukuharaDiff_self X)
  refine ext_bounds fun α hα ↦ ?_
  have hlow := congrArg (fun W : FuzzyNumber ↦ W.lower α) heq0
  have hup := congrArg (fun W : FuzzyNumber ↦ W.upper α) heq0
  rw [lower_add _ _ hα, lower_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) Z₂ hα,
    lower_zero hα] at hlow
  rw [upper_add _ _ hα, upper_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) Z₂ hα,
    upper_zero hα] at hup
  have hZ₁ := Z₁.lower_le_upper hα.2
  have hZ₂ := Z₂.lower_le_upper hα.2
  exact ⟨by linarith, by linarith⟩

/-- Uniqueness of the generalized Hukuhara difference whenever it exists. -/
theorem IsGHDiff.unique {X Y Z₁ Z₂ : FuzzyNumber}
    (h₁ : IsGHDiff X Y Z₁) (h₂ : IsGHDiff X Y Z₂) : Z₁ = Z₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact HasHukuharaDiff.unique (X := X) (Y := Y) h₁ h₂
  · exact isGHDiff_unique_mixed h₁ h₂
  · exact (isGHDiff_unique_mixed h₂ h₁).symm
  · have hneg : (-1 : ℝ) • Z₁ = (-1 : ℝ) • Z₂ :=
      HasHukuharaDiff.unique (X := Y) (Y := X) h₁ h₂
    have hmul := congrArg (fun W : FuzzyNumber ↦ (-1 : ℝ) • W) hneg
    simpa only [smul_smul, neg_mul, one_mul, neg_neg, one_smul] using hmul

/-- The supremum Hausdorff distance from `Z = X ⊖_{gH} Y` to `0` equals `dist X Y`. -/
theorem IsGHDiff.dist_zero_eq {X Y Z : FuzzyNumber} (h : IsGHDiff X Y Z) :
    dist Z 0 = dist X Y := by
  rcases h with h | h
  · exact HasHukuharaDiff.dist_eq (X := X) (Y := Y) h
  · have hd := HasHukuharaDiff.dist_eq (X := Y) (Y := X) h
    have h0 : ((-1 : ℝ) • (0 : FuzzyNumber)) = 0 := smul_zero (-1 : ℝ)
    rw [← h0, dist_smul, abs_neg, abs_one, one_mul, dist_comm Y X] at hd
    exact hd

/-- Global `1`-Lipschitz stability of the generalized Hukuhara difference in the supremum
Hausdorff metric: if `IsGHDiff X₁ Y₁ Z₁` and `IsGHDiff X₂ Y₂ Z₂`, then
`dist Z₁ Z₂ ≤ dist X₁ X₂ + dist Y₁ Y₂`. -/
theorem IsGHDiff.dist_le {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FuzzyNumber}
    (h₁ : IsGHDiff X₁ Y₁ Z₁) (h₂ : IsGHDiff X₂ Y₂ Z₂) :
    dist Z₁ Z₂ ≤ dist X₁ X₂ + dist Y₁ Y₂ := by
  refine dist_le_iff.mpr fun α hα ↦ ?_
  have hxL : |X₁.lower α - X₂.lower α| ≤ dist X₁ X₂ := abs_lower_sub_le_dist X₁ X₂ hα
  have hxU : |X₁.upper α - X₂.upper α| ≤ dist X₁ X₂ := abs_upper_sub_le_dist X₁ X₂ hα
  have hyL : |Y₁.lower α - Y₂.lower α| ≤ dist Y₁ Y₂ := abs_lower_sub_le_dist Y₁ Y₂ hα
  have hyU : |Y₁.upper α - Y₂.upper α| ≤ dist Y₁ Y₂ := abs_upper_sub_le_dist Y₁ Y₂ hα
  rw [abs_le] at hxL hxU hyL hyU
  have hZ₁ := Z₁.lower_le_upper hα.2
  have hZ₂ := Z₂.lower_le_upper hα.2
  rw [levelDist_def, max_le_iff, abs_le, abs_le]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · have h1L := congrArg (fun W : FuzzyNumber ↦ W.lower α) h₁
    have h1U := congrArg (fun W : FuzzyNumber ↦ W.upper α) h₁
    have h2L := congrArg (fun W : FuzzyNumber ↦ W.lower α) h₂
    have h2U := congrArg (fun W : FuzzyNumber ↦ W.upper α) h₂
    simp only [lower_add, upper_add, hα] at h1L h1U h2L h2U
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have h1L := congrArg (fun W : FuzzyNumber ↦ W.lower α) h₁
    have h1U := congrArg (fun W : FuzzyNumber ↦ W.upper α) h₁
    have h2L := congrArg (fun W : FuzzyNumber ↦ W.lower α) h₂
    have h2U := congrArg (fun W : FuzzyNumber ↦ W.upper α) h₂
    rw [lower_add _ _ hα, lower_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) Z₂ hα] at h2L
    rw [upper_add _ _ hα, upper_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) Z₂ hα] at h2U
    simp only [lower_add, upper_add, hα] at h1L h1U
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have h1L := congrArg (fun W : FuzzyNumber ↦ W.lower α) h₁
    have h1U := congrArg (fun W : FuzzyNumber ↦ W.upper α) h₁
    have h2L := congrArg (fun W : FuzzyNumber ↦ W.lower α) h₂
    have h2U := congrArg (fun W : FuzzyNumber ↦ W.upper α) h₂
    rw [lower_add _ _ hα, lower_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) Z₁ hα] at h1L
    rw [upper_add _ _ hα, upper_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) Z₁ hα] at h1U
    simp only [lower_add, upper_add, hα] at h2L h2U
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have h1L := congrArg (fun W : FuzzyNumber ↦ W.lower α) h₁
    have h1U := congrArg (fun W : FuzzyNumber ↦ W.upper α) h₁
    have h2L := congrArg (fun W : FuzzyNumber ↦ W.lower α) h₂
    have h2U := congrArg (fun W : FuzzyNumber ↦ W.upper α) h₂
    rw [lower_add _ _ hα, lower_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) Z₁ hα] at h1L
    rw [upper_add _ _ hα, upper_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) Z₁ hα] at h1U
    rw [lower_add _ _ hα, lower_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) Z₂ hα] at h2L
    rw [upper_add _ _ hα, upper_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) Z₂ hα] at h2U
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every fuzzy number has generalized Hukuhara difference `0` with itself. -/
theorem isGHDiff_self (X : FuzzyNumber) : IsGHDiff X X 0 :=
  (hasHukuharaDiff_self X).isGHDiff

/-- Subtracting `0` in the generalized Hukuhara sense returns `X`. -/
theorem isGHDiff_zero (X : FuzzyNumber) : IsGHDiff X 0 X :=
  (hasHukuharaDiff_zero X).isGHDiff

/-- Subtracting `X` from `0` in the generalized Hukuhara sense yields `(-1 : ℝ) • X`. -/
theorem zero_isGHDiff (X : FuzzyNumber) : IsGHDiff 0 X ((-1 : ℝ) • X) :=
  (hasHukuharaDiff_zero X).isGHDiff_symm

/-- For crisp fuzzy numbers, `crisp (r - s)` is the generalized Hukuhara difference
`crisp r ⊖_{gH} crisp s`. -/
theorem isGHDiff_crisp (r s : ℝ) : IsGHDiff (crisp r) (crisp s) (crisp (r - s)) :=
  (hasHukuharaDiff_crisp r s).isGHDiff

/-- Case `(i)` formula for the generalized Hukuhara difference of two triangular fuzzy numbers
when the spreads increase (`a₂ - a₁ ≤ b₂ - b₁ ≤ c₂ - c₁`). -/
theorem isGHDiff_triangular_of_left (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : b₁ ≤ c₁)
    (h₃ : a₂ ≤ b₂) (h₄ : b₂ ≤ c₂) (ha : a₂ - a₁ ≤ b₂ - b₁) (hc : b₂ - b₁ ≤ c₂ - c₁) :
    IsGHDiff (triangular a₂ b₂ c₂ h₃ h₄) (triangular a₁ b₁ c₁ h₁ h₂)
      (triangular (a₂ - a₁) (b₂ - b₁) (c₂ - c₁) ha hc) :=
  (hasHukuharaDiff_triangular a₁ b₁ c₁ a₂ b₂ c₂ h₁ h₂ h₃ h₄ ha hc).isGHDiff

/-- Case `(ii)` formula for the generalized Hukuhara difference of two triangular fuzzy numbers
when the spreads decrease (`a₁ - a₂ ≤ b₁ - b₂ ≤ c₁ - c₂`), yielding the reversed triangular
fuzzy number `triangular (c₂ - c₁) (b₂ - b₁) (a₂ - a₁)`. -/
theorem isGHDiff_triangular_of_right (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (h₁ : a₁ ≤ b₁) (h₂ : b₁ ≤ c₁)
    (h₃ : a₂ ≤ b₂) (h₄ : b₂ ≤ c₂) (ha : a₁ - a₂ ≤ b₁ - b₂) (hc : b₁ - b₂ ≤ c₁ - c₂) :
    IsGHDiff (triangular a₂ b₂ c₂ h₃ h₄) (triangular a₁ b₁ c₁ h₁ h₂)
      (triangular (c₂ - c₁) (b₂ - b₁) (a₂ - a₁) (by linarith) (by linarith)) := by
  have hsymm :=
    (hasHukuharaDiff_triangular a₂ b₂ c₂ a₁ b₁ c₁ h₃ h₄ h₁ h₂ ha hc).isGHDiff_symm
  have hneg :
      (-1 : ℝ) • triangular (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) ha hc =
        triangular (c₂ - c₁) (b₂ - b₁) (a₂ - a₁) (by linarith) (by linarith) := by
    rw [triangular_smul_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
    congr 1 <;> ring
  rwa [hneg] at hsymm

/-- Positive witness separating generalized and classical Hukuhara differences:
`crisp 0 ⊖_{gH} triangular 0 1 2` exists in `FuzzyNumber` (and equals `triangular (-2) (-1) 0`),
even though the classical Hukuhara difference `crisp 0 ⊖ triangular 0 1 2` does not exist. -/
theorem exists_isGHDiff_non_hukuhara :
    ∃ X Y Z : FuzzyNumber, IsGHDiff X Y Z ∧ ∀ W : FuzzyNumber, ¬ HasHukuharaDiff X Y W := by
  refine ⟨crisp 0, triangular 0 1 2 (by norm_num) (by norm_num),
    triangular (-2) (-1) 0 (by norm_num) (by norm_num), ?_, ?_⟩
  · have h := isGHDiff_triangular_of_right 0 1 2 0 0 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcrisp : triangular (0 : ℝ) 0 0 (by norm_num) (by norm_num) = crisp 0 :=
      ext_bounds fun α hα ↦ by simp [hα]
    rw [hcrisp] at h
    convert h using 2 <;> norm_num
  · intro W hW
    exact not_hasHukuharaDiff_crisp_triangular ⟨W, hW⟩

/-- Negative witness: `triangular 0 0 2 ⊖_{gH} triangular 0 1 1` does not exist in `FuzzyNumber`,
as neither operand dominates the other in spread across all levels. -/
theorem not_exists_isGHDiff_triangular :
    ¬ ∃ Z : FuzzyNumber,
      IsGHDiff (triangular 0 0 2 (by norm_num) (by norm_num))
        (triangular 0 1 1 (by norm_num) (by norm_num)) Z := by
  rintro ⟨Z, hZ | hZ⟩
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hmono := Z.lower_zero_le_lower (α := 1) le_rfl
    have hL0 := congrArg (fun W : FuzzyNumber ↦ W.lower 0) hZ
    have hL1 := congrArg (fun W : FuzzyNumber ↦ W.lower 1) hZ
    rw [lower_add _ _ h0, lower_triangular _ _ _ _ _ h0, lower_triangular _ _ _ _ _ h0] at hL0
    rw [lower_add _ _ h1, lower_triangular _ _ _ _ _ h1, lower_triangular _ _ _ _ _ h1] at hL1
    linarith
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hlu := ((-1 : ℝ) • Z).lower_le_upper zero_le_one
    have hL0 := congrArg (fun W : FuzzyNumber ↦ W.lower 0) hZ
    have hU0 := congrArg (fun W : FuzzyNumber ↦ W.upper 0) hZ
    rw [lower_add _ _ h0, lower_triangular _ _ _ _ _ h0, lower_triangular _ _ _ _ _ h0] at hL0
    rw [upper_add _ _ h0, upper_triangular _ _ _ _ _ h0, upper_triangular _ _ _ _ _ h0] at hU0
    linarith

/-- `HasGHDiff X Y` holds when there exists a generalized Hukuhara difference `Z` with
`IsGHDiff X Y Z`. -/
@[expose] def HasGHDiff (X Y : FuzzyNumber) : Prop :=
  ∃ Z, IsGHDiff X Y Z

/-- Definitional unfolding of `FuzzyNumber.HasGHDiff`. -/
lemma hasGHDiff_def (X Y : FuzzyNumber) :
    HasGHDiff X Y = (∃ Z, IsGHDiff X Y Z) := rfl

/-- Characterization of `FuzzyNumber.HasGHDiff`. -/
@[grind =]
lemma hasGHDiff_iff {X Y : FuzzyNumber} :
    HasGHDiff X Y ↔ ∃ Z, IsGHDiff X Y Z := Iff.rfl

/-- The generalized Hukuhara difference `X ⊖_{gH} Y` in `FuzzyNumber`, returning the unique `Z`
with `IsGHDiff X Y Z` when it exists and `0` otherwise. -/
noncomputable def ghDiff (X Y : FuzzyNumber) : FuzzyNumber := by
  classical
  exact if h : HasGHDiff X Y then Classical.choose h else 0

/-- Definitional unfolding of `FuzzyNumber.ghDiff`. -/
lemma ghDiff_def (X Y : FuzzyNumber) :
    ghDiff X Y =
      @dite FuzzyNumber (HasGHDiff X Y) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by
  classical
  rfl

/-- Whenever `HasGHDiff X Y` holds, `ghDiff X Y` satisfies `IsGHDiff X Y (ghDiff X Y)`. -/
theorem HasGHDiff.ghDiff_spec {X Y : FuzzyNumber} (h : HasGHDiff X Y) :
    IsGHDiff X Y (ghDiff X Y) := by
  classical
  rw [ghDiff_def]
  change IsGHDiff X Y (if h' : HasGHDiff X Y then Classical.choose h' else 0)
  split_ifs
  exact Classical.choose_spec h

/-- Whenever `IsGHDiff X Y Z` holds, `ghDiff X Y = Z`. -/
theorem IsGHDiff.ghDiff_eq {X Y Z : FuzzyNumber} (h : IsGHDiff X Y Z) :
    ghDiff X Y = Z :=
  (HasGHDiff.ghDiff_spec ⟨Z, h⟩).unique h

/-- Every fuzzy number has generalized Hukuhara difference `0` with itself. -/
@[simp]
theorem ghDiff_self (X : FuzzyNumber) : ghDiff X X = 0 :=
  (isGHDiff_self X).ghDiff_eq

/-- Subtracting `0` via `ghDiff` returns `X`. -/
@[simp]
theorem ghDiff_zero (X : FuzzyNumber) : ghDiff X 0 = X :=
  (isGHDiff_zero X).ghDiff_eq

/-- Subtracting `X` from `0` via `ghDiff` returns `(-1 : ℝ) • X`. -/
theorem zero_ghDiff (X : FuzzyNumber) : ghDiff 0 X = (-1 : ℝ) • X :=
  (zero_isGHDiff X).ghDiff_eq

/-- For crisp fuzzy numbers, `ghDiff (crisp r) (crisp s) = crisp (r - s)`. -/
@[simp]
theorem ghDiff_crisp (r s : ℝ) : ghDiff (crisp r) (crisp s) = crisp (r - s) :=
  (isGHDiff_crisp r s).ghDiff_eq

/-- Whenever `HasGHDiff X Y` holds, `dist (ghDiff X Y) 0 = dist X Y`. -/
theorem HasGHDiff.dist_zero_eq {X Y : FuzzyNumber} (h : HasGHDiff X Y) :
    dist (ghDiff X Y) 0 = dist X Y :=
  h.ghDiff_spec.dist_zero_eq

end GeneralizedHukuharaDifference

section GeneralizedHukuharaContinuity

/-- Continuity of `ghDiff` along an arbitrary filter `l`: if `f t → L₁` and `g t → L₂` in the
supremum Hausdorff metric, `HasGHDiff (f t) (g t)` holds eventually along `l`, and
`HasGHDiff L₁ L₂` holds, then `ghDiff (f t) (g t) → ghDiff L₁ L₂`. -/
theorem tendsto_ghDiff_filter {α : Type*} {l : Filter α} {f g : α → FuzzyNumber}
    {L₁ L₂ : FuzzyNumber} (hf : Tendsto f l (𝓝 L₁)) (hg : Tendsto g l (𝓝 L₂))
    (hdiff : ∀ᶠ t in l, HasGHDiff (f t) (g t)) (hL : HasGHDiff L₁ L₂) :
    Tendsto (fun t ↦ ghDiff (f t) (g t)) l (𝓝 (ghDiff L₁ L₂)) := by
  rw [_root_.Metric.tendsto_nhds] at hf hg ⊢
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε), hdiff] with t hft hgt ht
  have hle := ht.ghDiff_spec.dist_le hL.ghDiff_spec
  linarith

/-- Continuity of `ghDiff` within a subset `s` at `c`. -/
theorem tendsto_ghDiff_nhdsWithin {α : Type*} [TopologicalSpace α] {s : Set α} {c : α}
    {f g : α → FuzzyNumber} (hf : ContinuousWithinAt f s c) (hg : ContinuousWithinAt g s c)
    (hdiff : ∀ᶠ t in 𝓝[s] c, HasGHDiff (f t) (g t)) (hL : HasGHDiff (f c) (g c)) :
    Tendsto (fun t ↦ ghDiff (f t) (g t)) (𝓝[s] c) (𝓝 (ghDiff (f c) (g c))) :=
  tendsto_ghDiff_filter hf hg hdiff hL

/-- Continuity of `ghDiff` at a point `c`. -/
theorem tendsto_ghDiff {α : Type*} [TopologicalSpace α] {c : α}
    {f g : α → FuzzyNumber} (hf : ContinuousAt f c) (hg : ContinuousAt g c)
    (hdiff : ∀ᶠ t in 𝓝 c, HasGHDiff (f t) (g t)) (hL : HasGHDiff (f c) (g c)) :
    Tendsto (fun t ↦ ghDiff (f t) (g t)) (𝓝 c) (𝓝 (ghDiff (f c) (g c))) :=
  tendsto_ghDiff_filter hf hg hdiff hL

end GeneralizedHukuharaContinuity

section GeneralizedHukuharaDerivative

/-- `HasFuzzyGHDerivAt f d x` states that `f : ℝ → FuzzyNumber` is two-sided generalized Hukuhara
(gH) differentiable at `x` with gH-derivative `d`: for `h ≠ 0` sufficiently close to `0`,
`f (x + h) ⊖_{gH} f x` exists and `h⁻¹ • (f (x + h) ⊖_{gH} f x) → d` as `h → 0` (`h ≠ 0`). -/
@[expose] def HasFuzzyGHDerivAt (f : ℝ → FuzzyNumber) (d : FuzzyNumber) (x : ℝ) : Prop :=
  (∀ᶠ h in 𝓝[≠] 0, HasGHDiff (f (x + h)) (f x)) ∧
    Tendsto (fun h : ℝ ↦ h⁻¹ • ghDiff (f (x + h)) (f x)) (𝓝[≠] 0) (𝓝 d)

/-- Definitional unfolding of `FuzzyNumber.HasFuzzyGHDerivAt`. -/
lemma hasFuzzyGHDerivAt_def (f : ℝ → FuzzyNumber) (d : FuzzyNumber) (x : ℝ) :
    HasFuzzyGHDerivAt f d x =
      ((∀ᶠ h in 𝓝[≠] 0, HasGHDiff (f (x + h)) (f x)) ∧
        Tendsto (fun h : ℝ ↦ h⁻¹ • ghDiff (f (x + h)) (f x)) (𝓝[≠] 0) (𝓝 d)) := rfl

/-- Uniqueness of the generalized Hukuhara derivative whenever it exists. -/
theorem HasFuzzyGHDerivAt.unique {f : ℝ → FuzzyNumber} {d₁ d₂ : FuzzyNumber} {x : ℝ}
    (h₁ : HasFuzzyGHDerivAt f d₁ x) (h₂ : HasFuzzyGHDerivAt f d₂ x) : d₁ = d₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- Every function `f : ℝ → FuzzyNumber` that is generalized Hukuhara differentiable at `x` is
continuous at `x` in the supremum Hausdorff metric. -/
theorem HasFuzzyGHDerivAt.continuousAt {f : ℝ → FuzzyNumber} {d : FuzzyNumber} {x : ℝ}
    (hf : HasFuzzyGHDerivAt f d x) : ContinuousAt f x := by
  have hdist_nhdsWithin :
      Tendsto (fun h : ℝ ↦ dist (f (x + h)) (f x)) (𝓝[≠] 0) (𝓝 0) := by
    have hprod :
        Tendsto (fun h : ℝ ↦ |h| * dist (h⁻¹ • ghDiff (f (x + h)) (f x)) 0)
          (𝓝[≠] 0) (𝓝 (|0| * dist d 0)) :=
      (continuous_abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        (hf.2.dist tendsto_const_nhds)
    rw [abs_zero, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hf.1, self_mem_nhdsWithin] with h hh hh0
    have hne : h ≠ 0 := hh0
    have hsmul : h • (h⁻¹ • ghDiff (f (x + h)) (f x)) = ghDiff (f (x + h)) (f x) := by
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    have h0 : h • (0 : FuzzyNumber) = 0 := smul_zero h
    calc
      |h| * dist (h⁻¹ • ghDiff (f (x + h)) (f x)) 0
          = dist (h • (h⁻¹ • ghDiff (f (x + h)) (f x))) (h • 0) := (dist_smul _ _ _).symm
      _ = dist (ghDiff (f (x + h)) (f x)) 0 := by rw [hsmul, h0]
      _ = dist (f (x + h)) (f x) := hh.dist_zero_eq
  have hdist_nhds : Tendsto (fun h : ℝ ↦ dist (f (x + h)) (f x)) (𝓝 0) (𝓝 0) := by
    rw [_root_.Metric.tendsto_nhds] at hdist_nhdsWithin ⊢
    intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp (hdist_nhdsWithin ε hε)] with h hh
    by_cases h0 : h = 0
    · subst h0
      simpa only [add_zero, dist_self, Real.dist_eq, sub_self, abs_zero] using hε
    · exact hh h0
  have hshift : Tendsto (fun h : ℝ ↦ f (x + h)) (𝓝 0) (𝓝 (f x)) :=
    tendsto_iff_dist_tendsto_zero.mpr hdist_nhds
  have hsub : Tendsto (fun y : ℝ ↦ y - x) (𝓝 x) (𝓝 0) := by
    have hcont : Tendsto (fun y : ℝ ↦ y - x) (𝓝 x) (𝓝 (x - x)) :=
      (continuous_sub_right x).continuousAt.tendsto
    simpa only [sub_self] using hcont
  change Tendsto f (𝓝 x) (𝓝 (f x))
  simpa only [Function.comp_def, add_sub_cancel] using hshift.comp hsub

/-- For any `A : FuzzyNumber` and `x > 0`, the curve `t ↦ t • A` is two-sided generalized
Hukuhara differentiable at `x` with derivative `A`. -/
theorem hasFuzzyGHDerivAt_smul_of_pos (A : FuzzyNumber) {x : ℝ} (hx : 0 < x) :
    HasFuzzyGHDerivAt (fun t : ℝ ↦ t • A) A x := by
  have hIoo : Set.Ioo (-x) x ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hx) hx
  have hdiff_nhds : ∀ᶠ h in 𝓝[≠] 0, HasGHDiff ((x + h) • A) (x • A) := by
    filter_upwards [nhdsWithin_le_nhds hIoo] with h hh
    rcases le_total 0 h with hh0 | hh0
    · exact ⟨h • A, Or.inl (add_smul_of_nonneg hx.le hh0 A)⟩
    · refine ⟨h • A, Or.inr ?_⟩
      have hneg : (-1 : ℝ) • (h • A) = (-h) • A := by
        rw [smul_smul, neg_one_mul]
      have hxsum : (x + h) + (-h) = x := by ring
      rw [hneg, ← add_smul_of_nonneg (by linarith [hh.1]) (neg_nonneg.mpr hh0) A, hxsum]
  refine ⟨hdiff_nhds, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with h hh hh0
  have hne : h ≠ 0 := hh0
  have hgh : ghDiff ((x + h) • A) (x • A) = h • A := by
    rcases le_total 0 h with hh0' | hh0'
    · exact IsGHDiff.ghDiff_eq (Or.inl (add_smul_of_nonneg hx.le hh0' A))
    · refine IsGHDiff.ghDiff_eq (Or.inr ?_)
      have hneg : (-1 : ℝ) • (h • A) = (-h) • A := by
        rw [smul_smul, neg_one_mul]
      have hxsum : (x + h) + (-h) = x := by ring
      rw [hneg, ← add_smul_of_nonneg (by linarith [hh.1]) (neg_nonneg.mpr hh0') A, hxsum]
  rw [hgh, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Positive non-vacuity witness for `HasFuzzyGHDerivAt`: the crisp identity map `crisp` is
two-sided generalized Hukuhara differentiable at every `x : ℝ` with derivative `1`. -/
theorem exists_hasFuzzyGHDerivAt (x : ℝ) :
    ∃ (f : ℝ → FuzzyNumber) (d : FuzzyNumber), HasFuzzyGHDerivAt f d x := by
  refine ⟨crisp, 1, Eventually.of_forall fun h ↦ ⟨crisp h, ?_⟩, ?_⟩
  · simpa only [add_sub_cancel_left] using isGHDiff_crisp (x + h) x
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh0
    have hne : h ≠ 0 := hh0
    rw [ghDiff_crisp, add_sub_cancel_left, ← crisp_smul, inv_mul_cancel₀ hne, crisp_one]

/-- Negative witness: a constant function `t ↦ c` cannot have a nonzero two-sided generalized
Hukuhara derivative. -/
theorem not_hasFuzzyGHDerivAt_const_of_ne {c d : FuzzyNumber} (hd : d ≠ 0) (x : ℝ) :
    ¬ HasFuzzyGHDerivAt (fun _ ↦ c) d x := by
  rintro ⟨_, hlim⟩
  have hzero : Tendsto (fun h : ℝ ↦ h⁻¹ • ghDiff c c) (𝓝[≠] 0) (𝓝 0) := by
    simp only [ghDiff_self, smul_zero]
    exact tendsto_const_nhds
  exact hd (tendsto_nhds_unique hlim hzero)

end GeneralizedHukuharaDerivative

end FuzzyNumber

end PaperLib
