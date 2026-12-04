module

public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# $\mathrm{SL}_2$-Tilings, Dodgson Condensation, and Tame Rank Bounds

Algebraic and linear-algebraic foundations of bi-infinite $\mathrm{SL}_2$-tilings
`M : Matrix ℤ ℤ R` over arbitrary commutative rings, integral domains, and fields, following
Assem–Reutenauer–Smith and Bergeron–Reutenauer: local `2 × 2`, `3 × 3`, and `m × n` blocks and
rank deficiency; tame and wild entries and tilings with dihedral, sign, and ring-homomorphism
symmetries; the canonical anti-periodic identity tiling; division-free `3 × 3` Dodgson condensation,
corner-sum determinants, and zero neighborhoods; three-term linear recurrences, two-row span, and
the universal `rank ≤ 2` bound for tame submatrices over fields; and the single-defect wild integer
separation witness of rank `3` over `ℚ`.

## Main declarations

- `PaperLib.Matrix.sl2Block2x2`, `PaperLib.Matrix.centeredBlock3x3`,
  `PaperLib.Matrix.contiguousBlock`, `PaperLib.Matrix.rankDeficiency`
- `PaperLib.Matrix.IsSl2Tiling`, `PaperLib.Matrix.IsTameEntry`, `PaperLib.Matrix.IsWildEntry`,
  `PaperLib.Matrix.IsTameSl2Tiling`, `PaperLib.Matrix.IsWildSl2Tiling`,
  `PaperLib.Matrix.antiPeriodicIdTiling`
- `PaperLib.Matrix.IsSl2Tiling.mul_det_centeredBlock3x3_eq_zero`,
  `PaperLib.Matrix.IsSl2Tiling.det_centeredBlock3x3_eq`,
  `PaperLib.Matrix.IsSl2Tiling.orthogonal_mul_of_eq_zero`,
  `PaperLib.Matrix.IsSl2Tiling.int_orthogonal_of_eq_zero`,
  `PaperLib.Matrix.IsSl2Tiling.eq_zero_of_isWildEntry`,
  `PaperLib.Matrix.IsSl2Tiling.exists_diag_ne_zero_of_isWildEntry`
- `PaperLib.Matrix.IsTameSl2Tiling.exists_row_recurrence`,
  `PaperLib.Matrix.IsTameSl2Tiling.row_mem_span_pair`,
  `PaperLib.Matrix.IsTameSl2Tiling.rank_submatrix_le_two`,
  `PaperLib.Matrix.IsTameSl2Tiling.rank_contiguousBlock_map_le_two`
- `PaperLib.Matrix.singleDefectSl2Tiling`, `PaperLib.Matrix.isSl2Tiling_singleDefectSl2Tiling`,
  `PaperLib.Matrix.isWildSl2Tiling_singleDefectSl2Tiling`,
  `PaperLib.Matrix.rank_contiguousBlock_singleDefectSl2Tiling_eq_three`
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Local `2 × 2`, `3 × 3`, and `m × n` Contiguous Blocks -/

section Blocks

variable {R S : Type*}

/-- The `2 × 2` adjacent block of a bi-infinite matrix `M : Matrix ℤ ℤ R` with top-left corner
`(i, j)`, indexed by `![i, i + 1]` and `![j, j + 1]`. -/
@[expose] def sl2Block2x2 (M : Matrix ℤ ℤ R) (i j : ℤ) : Matrix (Fin 2) (Fin 2) R :=
  M.submatrix ![i, i + 1] ![j, j + 1]

theorem sl2Block2x2_def (M : Matrix ℤ ℤ R) (i j : ℤ) :
    sl2Block2x2 M i j = M.submatrix ![i, i + 1] ![j, j + 1] := rfl

@[simp, grind =] theorem sl2Block2x2_apply (M : Matrix ℤ ℤ R) (i j : ℤ) (a b : Fin 2) :
    sl2Block2x2 M i j a b = M (![i, i + 1] a) (![j, j + 1] b) := rfl

@[simp, grind =] theorem sl2Block2x2_transpose (M : Matrix ℤ ℤ R) (i j : ℤ) :
    sl2Block2x2 Mᵀ i j = (sl2Block2x2 M j i)ᵀ := rfl

@[simp, grind =] theorem map_sl2Block2x2 (f : R → S) (M : Matrix ℤ ℤ R) (i j : ℤ) :
    (sl2Block2x2 M i j).map f = sl2Block2x2 (M.map f) i j := rfl

@[simp, grind =] theorem sl2Block2x2_neg [Neg R] (M : Matrix ℤ ℤ R) (i j : ℤ) :
    sl2Block2x2 (-M) i j = -sl2Block2x2 M i j := rfl

/-- Explicit determinant formula for `PaperLib.Matrix.sl2Block2x2`. -/
theorem det_sl2Block2x2 [CommRing R] (M : Matrix ℤ ℤ R) (i j : ℤ) :
    (sl2Block2x2 M i j).det = M i j * M (i + 1) (j + 1) - M i (j + 1) * M (i + 1) j := by
  simp [det_fin_two]

/-- Lattice translation commutes with `PaperLib.Matrix.sl2Block2x2`. -/
theorem sl2Block2x2_translate (M : Matrix ℤ ℤ R) (di dj i j : ℤ) :
    sl2Block2x2 (of fun r c ↦ M (r + di) (c + dj)) i j = sl2Block2x2 M (i + di) (j + dj) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [show i + 1 + di = i + di + 1 by ring, show j + 1 + dj = j + dj + 1 by ring]

/-- The `3 × 3` block of a bi-infinite matrix `M : Matrix ℤ ℤ R` centered at `(i, j)`, indexed by
`![i - 1, i, i + 1]` and `![j - 1, j, j + 1]`. -/
@[expose] def centeredBlock3x3 (M : Matrix ℤ ℤ R) (i j : ℤ) : Matrix (Fin 3) (Fin 3) R :=
  M.submatrix ![i - 1, i, i + 1] ![j - 1, j, j + 1]

theorem centeredBlock3x3_def (M : Matrix ℤ ℤ R) (i j : ℤ) :
    centeredBlock3x3 M i j = M.submatrix ![i - 1, i, i + 1] ![j - 1, j, j + 1] := rfl

@[simp, grind =] theorem centeredBlock3x3_apply (M : Matrix ℤ ℤ R) (i j : ℤ) (a b : Fin 3) :
    centeredBlock3x3 M i j a b = M (![i - 1, i, i + 1] a) (![j - 1, j, j + 1] b) := rfl

@[simp, grind =] theorem centeredBlock3x3_transpose (M : Matrix ℤ ℤ R) (i j : ℤ) :
    centeredBlock3x3 Mᵀ i j = (centeredBlock3x3 M j i)ᵀ := rfl

@[simp, grind =] theorem map_centeredBlock3x3 (f : R → S) (M : Matrix ℤ ℤ R) (i j : ℤ) :
    (centeredBlock3x3 M i j).map f = centeredBlock3x3 (M.map f) i j := rfl

@[simp, grind =] theorem centeredBlock3x3_neg [Neg R] (M : Matrix ℤ ℤ R) (i j : ℤ) :
    centeredBlock3x3 (-M) i j = -centeredBlock3x3 M i j := rfl

/-- Lattice translation commutes with `PaperLib.Matrix.centeredBlock3x3`. -/
theorem centeredBlock3x3_translate (M : Matrix ℤ ℤ R) (di dj i j : ℤ) :
    centeredBlock3x3 (of fun r c ↦ M (r + di) (c + dj)) i j =
      centeredBlock3x3 M (i + di) (j + dj) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [show i - 1 + di = i + di - 1 by ring, show i + 1 + di = i + di + 1 by ring,
      show j - 1 + dj = j + dj - 1 by ring, show j + 1 + dj = j + dj + 1 by ring]

/-- The `m × n` contiguous rectangular block of `M : Matrix ℤ ℤ R` with top-left corner `(i₀, j₀)`,
whose `(a, b)`-entry is `M (i₀ + a) (j₀ + b)`. -/
@[expose] def contiguousBlock (M : Matrix ℤ ℤ R) (i₀ j₀ : ℤ) (m n : ℕ) : Matrix (Fin m) (Fin n) R :=
  M.submatrix (fun a : Fin m ↦ i₀ + (a : ℤ)) (fun b : Fin n ↦ j₀ + (b : ℤ))

theorem contiguousBlock_def (M : Matrix ℤ ℤ R) (i₀ j₀ : ℤ) (m n : ℕ) :
    contiguousBlock M i₀ j₀ m n =
      M.submatrix (fun a : Fin m ↦ i₀ + (a : ℤ)) (fun b : Fin n ↦ j₀ + (b : ℤ)) := rfl

@[simp, grind =]
theorem contiguousBlock_apply (M : Matrix ℤ ℤ R) (i₀ j₀ : ℤ) (m n : ℕ) (a : Fin m) (b : Fin n) :
    contiguousBlock M i₀ j₀ m n a b = M (i₀ + (a : ℤ)) (j₀ + (b : ℤ)) := rfl

@[simp, grind =] theorem contiguousBlock_transpose (M : Matrix ℤ ℤ R) (i₀ j₀ : ℤ) (m n : ℕ) :
    contiguousBlock Mᵀ i₀ j₀ m n = (contiguousBlock M j₀ i₀ n m)ᵀ := rfl

@[simp, grind =]
theorem map_contiguousBlock (f : R → S) (M : Matrix ℤ ℤ R) (i₀ j₀ : ℤ) (m n : ℕ) :
    (contiguousBlock M i₀ j₀ m n).map f = contiguousBlock (M.map f) i₀ j₀ m n := rfl

/-- The `2 × 2` contiguous block at `(i, j)` coincides with `sl2Block2x2 M i j`. -/
theorem contiguousBlock_two_two (M : Matrix ℤ ℤ R) (i j : ℤ) :
    contiguousBlock M i j 2 2 = sl2Block2x2 M i j := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- The `3 × 3` contiguous block with top-left corner `(i - 1, j - 1)` coincides with
`centeredBlock3x3 M i j`. -/
theorem contiguousBlock_three_three (M : Matrix ℤ ℤ R) (i j : ℤ) :
    contiguousBlock M (i - 1) (j - 1) 3 3 = centeredBlock3x3 M i j := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [show (i - 1) + (2 : ℤ) = i + 1 by ring, show (j - 1) + (2 : ℤ) = j + 1 by ring]

private lemma translate_neg_cancel (M : Matrix ℤ ℤ R) (di dj : ℤ) :
    (of fun i j ↦ (of fun r c ↦ M (r + di) (c + dj)) (i + -di) (j + -dj)) = M := by
  ext i j; simp

private lemma rotate180_involutive (M : Matrix ℤ ℤ R) :
    (of fun i j ↦ (of fun r c ↦ M (-r) (-c)) (-i) (-j)) = M := by
  ext i j; simp

end Blocks

/-! ### 2. Finite-Matrix Rank Deficiency -/

section RankDeficiency

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- The rank deficiency `min (Fintype.card m) (Fintype.card n) - A.rank` of a finite `m × n`
matrix `A` over a commutative semiring `R`. -/
@[expose] noncomputable def rankDeficiency [CommSemiring R] (A : Matrix m n R) : ℕ :=
  min (Fintype.card m) (Fintype.card n) - A.rank

theorem rankDeficiency_def [CommSemiring R] (A : Matrix m n R) :
    rankDeficiency A = min (Fintype.card m) (Fintype.card n) - A.rank := rfl

/-- Over a commutative semiring satisfying `StrongRankCondition`, the rank of a finite `m × n`
matrix is at most `min (Fintype.card m) (Fintype.card n)`. -/
theorem rank_le_min_card [CommSemiring R] [StrongRankCondition R] (A : Matrix m n R) :
    A.rank ≤ min (Fintype.card m) (Fintype.card n) :=
  le_min A.rank_le_card_height A.rank_le_card_width

/-- Over a commutative semiring satisfying `StrongRankCondition`, rank and rank deficiency sum to
`min (Fintype.card m) (Fintype.card n)`. -/
theorem rank_add_rankDeficiency [CommSemiring R] [StrongRankCondition R] (A : Matrix m n R) :
    A.rank + rankDeficiency A = min (Fintype.card m) (Fintype.card n) :=
  Nat.add_sub_of_le (rank_le_min_card A)

/-- Upper-bound characterization of `PaperLib.Matrix.rankDeficiency` in terms of `Matrix.rank`. -/
theorem rankDeficiency_le_iff [CommSemiring R] (A : Matrix m n R) {k : ℕ} :
    rankDeficiency A ≤ k ↔ min (Fintype.card m) (Fintype.card n) ≤ A.rank + k := by
  rw [rankDeficiency_def]; omega

/-- Over a commutative semiring satisfying `StrongRankCondition`, a finite matrix has zero rank
deficiency if and only if it has full rank `min (Fintype.card m) (Fintype.card n)`. -/
theorem rankDeficiency_eq_zero_iff [CommSemiring R] [StrongRankCondition R] (A : Matrix m n R) :
    rankDeficiency A = 0 ↔ A.rank = min (Fintype.card m) (Fintype.card n) := by
  have hle := rank_le_min_card A; rw [rankDeficiency_def]; omega

/-- Simp evaluation of `PaperLib.Matrix.rankDeficiency` on `Fin p × Fin q` matrices. -/
@[simp] theorem rankDeficiency_fin {p q : ℕ} [CommSemiring R] (A : Matrix (Fin p) (Fin q) R) :
    rankDeficiency A = min p q - A.rank := by simp [rankDeficiency_def]

/-- Over a field, matrix transposition preserves `PaperLib.Matrix.rankDeficiency`. -/
@[simp] theorem rankDeficiency_transpose {K : Type*} [Field K] (A : Matrix m n K) :
    rankDeficiency Aᵀ = rankDeficiency A := by
  rw [rankDeficiency_def, rankDeficiency_def, rank_transpose, min_comm]

/-- Applying a homomorphism of fields entrywise preserves `PaperLib.Matrix.rankDeficiency`. -/
@[simp] theorem rankDeficiency_map {K L : Type*} [Field K] [Field L] (A : Matrix m n K)
    (φ : K →+* L) : rankDeficiency (A.map φ) = rankDeficiency A := by
  rw [rankDeficiency_def, rankDeficiency_def, rank_map]

end RankDeficiency

/-! ### 3. $\mathrm{SL}_2$-Tilings, Tame Versus Wild Entries, and Symmetries -/

section DefsAndSymmetries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A bi-infinite matrix `M : Matrix ℤ ℤ R` over a commutative ring `R` is an $\mathrm{SL}_2$-tiling
if every `2 × 2` adjacent block `sl2Block2x2 M i j` has determinant `1`. -/
@[expose] def IsSl2Tiling (M : Matrix ℤ ℤ R) : Prop := ∀ i j : ℤ, (sl2Block2x2 M i j).det = 1

theorem isSl2Tiling_def (M : Matrix ℤ ℤ R) :
    IsSl2Tiling M = ∀ i j : ℤ, (sl2Block2x2 M i j).det = 1 := rfl

theorem IsSl2Tiling.det_sl2Block2x2 {M : Matrix ℤ ℤ R} (hM : IsSl2Tiling M) (i j : ℤ) :
    (sl2Block2x2 M i j).det = 1 := hM i j

/-- Entrywise characterization of `PaperLib.Matrix.IsSl2Tiling` via `2 × 2` determinants. -/
theorem isSl2Tiling_iff {M : Matrix ℤ ℤ R} :
    IsSl2Tiling M ↔
      ∀ i j : ℤ, M i j * M (i + 1) (j + 1) - M i (j + 1) * M (i + 1) j = 1 := by
  simp_rw [isSl2Tiling_def, det_sl2Block2x2]

/-- A lattice entry `(i, j)` of `M : Matrix ℤ ℤ R` is *tame* if the centered `3 × 3` block
`centeredBlock3x3 M i j` has determinant `0`. -/
@[expose] def IsTameEntry (M : Matrix ℤ ℤ R) (i j : ℤ) : Prop := (centeredBlock3x3 M i j).det = 0

theorem isTameEntry_def (M : Matrix ℤ ℤ R) (i j : ℤ) :
    IsTameEntry M i j = ((centeredBlock3x3 M i j).det = 0) := rfl

theorem isTameEntry_iff {M : Matrix ℤ ℤ R} {i j : ℤ} :
    IsTameEntry M i j ↔ (centeredBlock3x3 M i j).det = 0 := Iff.rfl

/-- A lattice entry `(i, j)` of `M : Matrix ℤ ℤ R` is *wild* if the centered `3 × 3` block
`centeredBlock3x3 M i j` has nonzero determinant. -/
@[expose] def IsWildEntry (M : Matrix ℤ ℤ R) (i j : ℤ) : Prop := (centeredBlock3x3 M i j).det ≠ 0

theorem isWildEntry_def (M : Matrix ℤ ℤ R) (i j : ℤ) :
    IsWildEntry M i j = ((centeredBlock3x3 M i j).det ≠ 0) := rfl

theorem isWildEntry_iff {M : Matrix ℤ ℤ R} {i j : ℤ} :
    IsWildEntry M i j ↔ (centeredBlock3x3 M i j).det ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isWildEntry_iff_not_isTameEntry {M : Matrix ℤ ℤ R} {i j : ℤ} :
    IsWildEntry M i j ↔ ¬IsTameEntry M i j := Iff.rfl

theorem not_isWildEntry_iff {M : Matrix ℤ ℤ R} {i j : ℤ} :
    ¬IsWildEntry M i j ↔ IsTameEntry M i j := not_not

/-- A bi-infinite matrix `M : Matrix ℤ ℤ R` is a *tame $\mathrm{SL}_2$-tiling* if it is an
$\mathrm{SL}_2$-tiling and every entry `(i, j)` is tame. -/
@[expose] def IsTameSl2Tiling (M : Matrix ℤ ℤ R) : Prop :=
  IsSl2Tiling M ∧ ∀ i j : ℤ, IsTameEntry M i j

theorem isTameSl2Tiling_def (M : Matrix ℤ ℤ R) :
    IsTameSl2Tiling M = (IsSl2Tiling M ∧ ∀ i j : ℤ, IsTameEntry M i j) := rfl

theorem IsTameSl2Tiling.isSl2Tiling {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) : IsSl2Tiling M :=
  hM.1

theorem IsTameSl2Tiling.isTameEntry {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) (i j : ℤ) :
    IsTameEntry M i j := hM.2 i j

theorem IsTameSl2Tiling.det_centeredBlock3x3_eq_zero {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M)
    (i j : ℤ) : (centeredBlock3x3 M i j).det = 0 := hM.2 i j

theorem IsTameSl2Tiling.not_isWildEntry {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) (i j : ℤ) :
    ¬IsWildEntry M i j := not_isWildEntry_iff.mpr (hM.2 i j)

/-- A bi-infinite matrix `M : Matrix ℤ ℤ R` is a *wild $\mathrm{SL}_2$-tiling* if it is an
$\mathrm{SL}_2$-tiling and admits at least one wild entry `(i, j)`. -/
@[expose] def IsWildSl2Tiling (M : Matrix ℤ ℤ R) : Prop :=
  IsSl2Tiling M ∧ ∃ i j : ℤ, IsWildEntry M i j

theorem isWildSl2Tiling_def (M : Matrix ℤ ℤ R) :
    IsWildSl2Tiling M = (IsSl2Tiling M ∧ ∃ i j : ℤ, IsWildEntry M i j) := rfl

theorem IsWildSl2Tiling.isSl2Tiling {M : Matrix ℤ ℤ R} (hM : IsWildSl2Tiling M) : IsSl2Tiling M :=
  hM.1

/-- An $\mathrm{SL}_2$-tiling is wild if and only if it is not tame. -/
theorem IsSl2Tiling.isWildSl2Tiling_iff_not_isTameSl2Tiling {M : Matrix ℤ ℤ R}
    (hM : IsSl2Tiling M) : IsWildSl2Tiling M ↔ ¬IsTameSl2Tiling M := by
  simp [isWildSl2Tiling_def, isTameSl2Tiling_def, hM]

theorem IsSl2Tiling.isTameSl2Tiling_iff_not_isWildSl2Tiling {M : Matrix ℤ ℤ R}
    (hM : IsSl2Tiling M) : IsTameSl2Tiling M ↔ ¬IsWildSl2Tiling M := by
  rw [hM.isWildSl2Tiling_iff_not_isTameSl2Tiling, not_not]

theorem IsSl2Tiling.translate {M : Matrix ℤ ℤ R} (hM : IsSl2Tiling M) (di dj : ℤ) :
    IsSl2Tiling (of fun i j ↦ M (i + di) (j + dj)) := fun i j ↦ by
  rw [sl2Block2x2_translate, hM (i + di) (j + dj)]

/-- Lattice translation preserves and reflects `PaperLib.Matrix.IsSl2Tiling`. -/
theorem isSl2Tiling_translate_iff {M : Matrix ℤ ℤ R} (di dj : ℤ) :
    IsSl2Tiling (of fun i j ↦ M (i + di) (j + dj)) ↔ IsSl2Tiling M :=
  ⟨fun h ↦ translate_neg_cancel M di dj ▸ h.translate (-di) (-dj), fun h ↦ h.translate di dj⟩

theorem isTameEntry_translate_iff {M : Matrix ℤ ℤ R} (di dj i j : ℤ) :
    IsTameEntry (of fun r c ↦ M (r + di) (c + dj)) i j ↔ IsTameEntry M (i + di) (j + dj) := by
  rw [isTameEntry_iff, isTameEntry_iff, centeredBlock3x3_translate]

theorem isWildEntry_translate_iff {M : Matrix ℤ ℤ R} (di dj i j : ℤ) :
    IsWildEntry (of fun r c ↦ M (r + di) (c + dj)) i j ↔ IsWildEntry M (i + di) (j + dj) := by
  simp [isTameEntry_translate_iff]

theorem IsTameSl2Tiling.translate {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) (di dj : ℤ) :
    IsTameSl2Tiling (of fun i j ↦ M (i + di) (j + dj)) :=
  ⟨hM.1.translate di dj, fun i j ↦ (isTameEntry_translate_iff di dj i j).mpr (hM.2 _ _)⟩

/-- Lattice translation preserves and reflects `PaperLib.Matrix.IsTameSl2Tiling`. -/
theorem isTameSl2Tiling_translate_iff {M : Matrix ℤ ℤ R} (di dj : ℤ) :
    IsTameSl2Tiling (of fun i j ↦ M (i + di) (j + dj)) ↔ IsTameSl2Tiling M :=
  ⟨fun h ↦ translate_neg_cancel M di dj ▸ h.translate (-di) (-dj), fun h ↦ h.translate di dj⟩

/-- Lattice translation preserves and reflects `PaperLib.Matrix.IsWildSl2Tiling`. -/
theorem isWildSl2Tiling_translate_iff {M : Matrix ℤ ℤ R} (di dj : ℤ) :
    IsWildSl2Tiling (of fun i j ↦ M (i + di) (j + dj)) ↔ IsWildSl2Tiling M := by
  refine ⟨fun ⟨hSl, i, j, hw⟩ ↦ ⟨(isSl2Tiling_translate_iff di dj).mp hSl, i + di, j + dj,
    (isWildEntry_translate_iff di dj i j).mp hw⟩, fun ⟨hSl, i, j, hw⟩ ↦
      ⟨hSl.translate di dj, i - di, j - dj, ?_⟩⟩
  rw [isWildEntry_translate_iff]; simpa using hw

theorem IsSl2Tiling.transpose {M : Matrix ℤ ℤ R} (hM : IsSl2Tiling M) : IsSl2Tiling Mᵀ :=
  fun i j ↦ by rw [sl2Block2x2_transpose, det_transpose, hM j i]

/-- Matrix transposition preserves and reflects `PaperLib.Matrix.IsSl2Tiling`. -/
@[simp] theorem isSl2Tiling_transpose {M : Matrix ℤ ℤ R} : IsSl2Tiling Mᵀ ↔ IsSl2Tiling M :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

@[simp] theorem isTameEntry_transpose {M : Matrix ℤ ℤ R} {i j : ℤ} :
    IsTameEntry Mᵀ i j ↔ IsTameEntry M j i := by
  rw [isTameEntry_iff, isTameEntry_iff, centeredBlock3x3_transpose, det_transpose]

theorem isWildEntry_transpose {M : Matrix ℤ ℤ R} {i j : ℤ} :
    IsWildEntry Mᵀ i j ↔ IsWildEntry M j i := by simp

theorem IsTameSl2Tiling.transpose {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) :
    IsTameSl2Tiling Mᵀ :=
  ⟨hM.1.transpose, fun i j ↦ isTameEntry_transpose.mpr (hM.2 j i)⟩

/-- Matrix transposition preserves and reflects `PaperLib.Matrix.IsTameSl2Tiling`. -/
@[simp] theorem isTameSl2Tiling_transpose {M : Matrix ℤ ℤ R} :
    IsTameSl2Tiling Mᵀ ↔ IsTameSl2Tiling M := ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Matrix transposition preserves and reflects `PaperLib.Matrix.IsWildSl2Tiling`. -/
@[simp] theorem isWildSl2Tiling_transpose {M : Matrix ℤ ℤ R} :
    IsWildSl2Tiling Mᵀ ↔ IsWildSl2Tiling M := by
  constructor <;> (rintro ⟨hSl, i, j, hw⟩; exact ⟨hSl.transpose, j, i, by simpa using hw⟩)

/-- Simultaneous row-and-column negation (`180`-degree rotation) sends the `2 × 2` determinant at
`(i, j)` to that at `(-i - 1, -j - 1)`. -/
theorem det_sl2Block2x2_rotate180 (M : Matrix ℤ ℤ R) (i j : ℤ) :
    (sl2Block2x2 (of fun r c ↦ M (-r) (-c)) i j).det = (sl2Block2x2 M (-i - 1) (-j - 1)).det := by
  simp only [det_sl2Block2x2, of_apply,
    show -(i + 1) = -i - 1 by ring, show -(j + 1) = -j - 1 by ring,
    show -i - 1 + 1 = -i by ring, show -j - 1 + 1 = -j by ring]
  ring

/-- Simultaneous row-and-column negation (`180`-degree rotation) sends the centered `3 × 3`
determinant at `(i, j)` to that at `(-i, -j)`. -/
theorem det_centeredBlock3x3_rotate180 (M : Matrix ℤ ℤ R) (i j : ℤ) :
    (centeredBlock3x3 (of fun r c ↦ M (-r) (-c)) i j).det =
      (centeredBlock3x3 M (-i) (-j)).det := by
  simp only [det_fin_three, centeredBlock3x3_apply, cons_val_zero, cons_val_one,
    cons_val, of_apply,
    show -(i - 1) = -i + 1 by ring, show -(i + 1) = -i - 1 by ring,
    show -(j - 1) = -j + 1 by ring, show -(j + 1) = -j - 1 by ring]
  ring

theorem IsSl2Tiling.rotate180 {M : Matrix ℤ ℤ R} (hM : IsSl2Tiling M) :
    IsSl2Tiling (of fun i j ↦ M (-i) (-j)) := fun i j ↦ by
  rw [det_sl2Block2x2_rotate180, hM (-i - 1) (-j - 1)]

/-- `180`-degree rotation preserves and reflects `PaperLib.Matrix.IsSl2Tiling`. -/
theorem isSl2Tiling_rotate180_iff {M : Matrix ℤ ℤ R} :
    IsSl2Tiling (of fun i j ↦ M (-i) (-j)) ↔ IsSl2Tiling M :=
  ⟨fun h ↦ rotate180_involutive M ▸ h.rotate180, fun h ↦ h.rotate180⟩

theorem isTameEntry_rotate180_iff {M : Matrix ℤ ℤ R} (i j : ℤ) :
    IsTameEntry (of fun r c ↦ M (-r) (-c)) i j ↔ IsTameEntry M (-i) (-j) := by
  rw [isTameEntry_iff, isTameEntry_iff, det_centeredBlock3x3_rotate180]

theorem isWildEntry_rotate180_iff {M : Matrix ℤ ℤ R} (i j : ℤ) :
    IsWildEntry (of fun r c ↦ M (-r) (-c)) i j ↔ IsWildEntry M (-i) (-j) := by
  simp [isTameEntry_rotate180_iff]

theorem IsTameSl2Tiling.rotate180 {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) :
    IsTameSl2Tiling (of fun i j ↦ M (-i) (-j)) :=
  ⟨hM.1.rotate180, fun i j ↦ (isTameEntry_rotate180_iff i j).mpr (hM.2 (-i) (-j))⟩

/-- `180`-degree rotation preserves and reflects `PaperLib.Matrix.IsTameSl2Tiling`. -/
theorem isTameSl2Tiling_rotate180_iff {M : Matrix ℤ ℤ R} :
    IsTameSl2Tiling (of fun i j ↦ M (-i) (-j)) ↔ IsTameSl2Tiling M :=
  ⟨fun h ↦ rotate180_involutive M ▸ h.rotate180, fun h ↦ h.rotate180⟩

/-- `180`-degree rotation preserves and reflects `PaperLib.Matrix.IsWildSl2Tiling`. -/
theorem isWildSl2Tiling_rotate180_iff {M : Matrix ℤ ℤ R} :
    IsWildSl2Tiling (of fun i j ↦ M (-i) (-j)) ↔ IsWildSl2Tiling M :=
  ⟨fun ⟨hSl, i, j, hw⟩ ↦
    ⟨isSl2Tiling_rotate180_iff.mp hSl, -i, -j, (isWildEntry_rotate180_iff i j).mp hw⟩,
    fun ⟨hSl, i, j, hw⟩ ↦
      ⟨hSl.rotate180, -i, -j, (isWildEntry_rotate180_iff (-i) (-j)).mpr (by simpa using hw)⟩⟩

theorem IsSl2Tiling.neg {M : Matrix ℤ ℤ R} (hM : IsSl2Tiling M) : IsSl2Tiling (-M) := fun i j ↦ by
  rw [sl2Block2x2_neg, det_neg, Fintype.card_fin, even_two.neg_one_pow, one_mul, hM i j]

/-- Overall negation preserves and reflects `PaperLib.Matrix.IsSl2Tiling`. -/
@[simp] theorem isSl2Tiling_neg {M : Matrix ℤ ℤ R} : IsSl2Tiling (-M) ↔ IsSl2Tiling M :=
  ⟨fun h ↦ neg_neg M ▸ h.neg, fun h ↦ h.neg⟩

@[simp] theorem isTameEntry_neg {M : Matrix ℤ ℤ R} {i j : ℤ} :
    IsTameEntry (-M) i j ↔ IsTameEntry M i j := by
  rw [isTameEntry_iff, isTameEntry_iff, centeredBlock3x3_neg, det_neg, Fintype.card_fin]; norm_num

theorem isWildEntry_neg {M : Matrix ℤ ℤ R} {i j : ℤ} :
    IsWildEntry (-M) i j ↔ IsWildEntry M i j := by simp

theorem IsTameSl2Tiling.neg {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) : IsTameSl2Tiling (-M) :=
  ⟨hM.1.neg, fun i j ↦ isTameEntry_neg.mpr (hM.2 i j)⟩

/-- Overall negation preserves and reflects `PaperLib.Matrix.IsTameSl2Tiling`. -/
@[simp] theorem isTameSl2Tiling_neg {M : Matrix ℤ ℤ R} :
    IsTameSl2Tiling (-M) ↔ IsTameSl2Tiling M := ⟨fun h ↦ neg_neg M ▸ h.neg, fun h ↦ h.neg⟩

/-- Overall negation preserves and reflects `PaperLib.Matrix.IsWildSl2Tiling`. -/
@[simp] theorem isWildSl2Tiling_neg {M : Matrix ℤ ℤ R} :
    IsWildSl2Tiling (-M) ↔ IsWildSl2Tiling M := by simp [isWildSl2Tiling_def]

/-- Ring homomorphisms preserve `PaperLib.Matrix.IsSl2Tiling`. -/
theorem IsSl2Tiling.map {M : Matrix ℤ ℤ R} (hM : IsSl2Tiling M) (φ : R →+* S) :
    IsSl2Tiling (M.map φ) := fun i j ↦ by
  rw [← map_sl2Block2x2, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hM i j, map_one]

/-- An injective ring homomorphism preserves and reflects `PaperLib.Matrix.IsSl2Tiling`. -/
theorem isSl2Tiling_map_iff {M : Matrix ℤ ℤ R} {φ : R →+* S} (hφ : Function.Injective φ) :
    IsSl2Tiling (M.map φ) ↔ IsSl2Tiling M := by
  refine ⟨fun h i j ↦ hφ ?_, fun h ↦ h.map φ⟩
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_sl2Block2x2, h i j, map_one]

/-- Ring homomorphisms preserve tame entries. -/
theorem IsTameEntry.map {M : Matrix ℤ ℤ R} {i j : ℤ} (h : IsTameEntry M i j) (φ : R →+* S) :
    IsTameEntry (M.map φ) i j := by
  rw [isTameEntry_iff, ← map_centeredBlock3x3, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    h, map_zero]

theorem isTameEntry_map_iff {M : Matrix ℤ ℤ R} {φ : R →+* S} (hφ : Function.Injective φ)
    (i j : ℤ) : IsTameEntry (M.map φ) i j ↔ IsTameEntry M i j := by
  rw [isTameEntry_iff, isTameEntry_iff, ← map_centeredBlock3x3, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, map_eq_zero_iff φ hφ]

/-- Injective ring homomorphisms preserve wild entries. -/
theorem IsWildEntry.map {M : Matrix ℤ ℤ R} {i j : ℤ} (h : IsWildEntry M i j) {φ : R →+* S}
    (hφ : Function.Injective φ) : IsWildEntry (M.map φ) i j := by
  rw [isWildEntry_iff_not_isTameEntry, isTameEntry_map_iff hφ]; exact h

theorem isWildEntry_map_iff {M : Matrix ℤ ℤ R} {φ : R →+* S} (hφ : Function.Injective φ)
    (i j : ℤ) : IsWildEntry (M.map φ) i j ↔ IsWildEntry M i j := by
  simp [isTameEntry_map_iff hφ]

/-- Ring homomorphisms preserve `PaperLib.Matrix.IsTameSl2Tiling`. -/
theorem IsTameSl2Tiling.map {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) (φ : R →+* S) :
    IsTameSl2Tiling (M.map φ) := ⟨hM.1.map φ, fun i j ↦ (hM.2 i j).map φ⟩

theorem isTameSl2Tiling_map_iff {M : Matrix ℤ ℤ R} {φ : R →+* S} (hφ : Function.Injective φ) :
    IsTameSl2Tiling (M.map φ) ↔ IsTameSl2Tiling M := by
  simp [isTameSl2Tiling_def, isSl2Tiling_map_iff hφ, isTameEntry_map_iff hφ]

/-- Injective ring homomorphisms preserve `PaperLib.Matrix.IsWildSl2Tiling`. -/
theorem IsWildSl2Tiling.map {M : Matrix ℤ ℤ R} (hM : IsWildSl2Tiling M) {φ : R →+* S}
    (hφ : Function.Injective φ) : IsWildSl2Tiling (M.map φ) := by
  rcases hM with ⟨hSl, i, j, hw⟩; exact ⟨hSl.map φ, i, j, hw.map hφ⟩

theorem isWildSl2Tiling_map_iff {M : Matrix ℤ ℤ R} {φ : R →+* S} (hφ : Function.Injective φ) :
    IsWildSl2Tiling (M.map φ) ↔ IsWildSl2Tiling M := by
  simp [isWildSl2Tiling_def, isSl2Tiling_map_iff hφ, isTameEntry_map_iff hφ]

end DefsAndSymmetries

/-! ### 4. Canonical Anti-Periodic Identity $\mathrm{SL}_2$-Tiling -/

section AntiPeriodicId

/-- The canonical anti-periodic identity $\mathrm{SL}_2$-tiling over a commutative ring `R`,
equal to `0` when `i - j` is even, `1` when `(i - j) % 4 = 1`, and `-1` when `(i - j) % 4 = 3`. -/
@[expose] def antiPeriodicIdTiling (R : Type*) [CommRing R] : Matrix ℤ ℤ R :=
  of fun i j ↦ if (i - j) % 2 = 0 then 0 else if (i - j) % 4 = 1 then 1 else -1

theorem antiPeriodicIdTiling_def (R : Type*) [CommRing R] :
    antiPeriodicIdTiling R =
      of fun i j ↦ if (i - j) % 2 = 0 then 0 else if (i - j) % 4 = 1 then 1 else -1 := rfl

@[simp, grind =] theorem antiPeriodicIdTiling_apply (R : Type*) [CommRing R] (i j : ℤ) :
    antiPeriodicIdTiling R i j =
      if (i - j) % 2 = 0 then 0 else if (i - j) % 4 = 1 then 1 else -1 := rfl

/-- `PaperLib.Matrix.antiPeriodicIdTiling` vanishes whenever `i - j` is even. -/
theorem antiPeriodicIdTiling_eq_zero_of_even {R : Type*} [CommRing R] {i j : ℤ}
    (h : (i - j) % 2 = 0) : antiPeriodicIdTiling R i j = 0 := by simp [h]

/-- Anti-periodicity of `PaperLib.Matrix.antiPeriodicIdTiling` under `i ↦ i + 2`. -/
theorem antiPeriodicIdTiling_add_two_left (R : Type*) [CommRing R] (i j : ℤ) :
    antiPeriodicIdTiling R (i + 2) j = -antiPeriodicIdTiling R i j := by
  rcases (by omega : (i - j) % 4 = 0 ∨ (i - j) % 4 = 1 ∨ (i - j) % 4 = 2 ∨ (i - j) % 4 = 3) with
    h | h | h | h
  · simp [show (i - j) % 2 = 0 by omega, show (i + 2 - j) % 2 = 0 by omega]
  · simp [h, show (i - j) % 2 ≠ 0 by omega, show (i + 2 - j) % 2 ≠ 0 by omega,
      show (i + 2 - j) % 4 = 3 by omega]
  · simp [show (i - j) % 2 = 0 by omega, show (i + 2 - j) % 2 = 0 by omega]
  · simp [h, show (i - j) % 2 ≠ 0 by omega, show (i + 2 - j) % 2 ≠ 0 by omega,
      show (i + 2 - j) % 4 = 1 by omega]

/-- Anti-periodicity of `PaperLib.Matrix.antiPeriodicIdTiling` under `j ↦ j + 2`. -/
theorem antiPeriodicIdTiling_add_two_right (R : Type*) [CommRing R] (i j : ℤ) :
    antiPeriodicIdTiling R i (j + 2) = -antiPeriodicIdTiling R i j := by
  have heq : antiPeriodicIdTiling R i (j + 2) = antiPeriodicIdTiling R (i - 2) j := by
    simp [show i - (j + 2) = i - 2 - j by ring]
  have hsh := antiPeriodicIdTiling_add_two_left R (i - 2) j
  rw [show i - 2 + 2 = i by ring] at hsh; rw [heq, ← neg_eq_iff_eq_neg.mp hsh.symm]

/-- At `(1, 0)`, the `2 × 2` adjacent block of `PaperLib.Matrix.antiPeriodicIdTiling` is the
`2 × 2` identity matrix. -/
@[simp] theorem sl2Block2x2_antiPeriodicIdTiling_one_zero (R : Type*) [CommRing R] :
    sl2Block2x2 (antiPeriodicIdTiling R) 1 0 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Ring homomorphisms send `antiPeriodicIdTiling R` to `antiPeriodicIdTiling S`. -/
@[simp] theorem map_antiPeriodicIdTiling {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (antiPeriodicIdTiling R).map φ = antiPeriodicIdTiling S := by
  ext i j; simp only [map_apply, antiPeriodicIdTiling_apply]; split_ifs <;> simp

/-- `PaperLib.Matrix.antiPeriodicIdTiling` is an $\mathrm{SL}_2$-tiling over every commutative
ring `R`. -/
theorem isSl2Tiling_antiPeriodicIdTiling (R : Type*) [CommRing R] :
    IsSl2Tiling (antiPeriodicIdTiling R) := by
  rw [isSl2Tiling_iff]; intro i j
  have hsame : i + 1 - (j + 1) = i - j := by ring
  rcases (by omega : (i - j) % 4 = 0 ∨ (i - j) % 4 = 1 ∨ (i - j) % 4 = 2 ∨ (i - j) % 4 = 3) with
    h | h | h | h
  · simp [hsame, show (i - j) % 2 = 0 by omega, show (i - (j + 1)) % 2 ≠ 0 by omega,
      show (i - (j + 1)) % 4 = 3 by omega, show (i + 1 - j) % 2 ≠ 0 by omega,
      show (i + 1 - j) % 4 = 1 by omega]
  · simp [hsame, h, show (i - j) % 2 ≠ 0 by omega, show (i - (j + 1)) % 2 = 0 by omega,
      show (i + 1 - j) % 2 = 0 by omega]
  · simp [hsame, show (i - j) % 2 = 0 by omega, show (i - (j + 1)) % 2 ≠ 0 by omega,
      show (i - (j + 1)) % 4 = 1 by omega, show (i + 1 - j) % 2 ≠ 0 by omega,
      show (i + 1 - j) % 4 = 3 by omega]
  · simp [hsame, h, show (i - j) % 2 ≠ 0 by omega, show (i - (j + 1)) % 2 = 0 by omega,
      show (i + 1 - j) % 2 = 0 by omega]

/-- `PaperLib.Matrix.antiPeriodicIdTiling` is a tame $\mathrm{SL}_2$-tiling over every commutative
ring `R`. -/
theorem isTameSl2Tiling_antiPeriodicIdTiling (R : Type*) [CommRing R] :
    IsTameSl2Tiling (antiPeriodicIdTiling R) := by
  refine ⟨isSl2Tiling_antiPeriodicIdTiling R, fun i j ↦ ?_⟩; rw [isTameEntry_iff]
  have hrow : ∀ q : ℤ, antiPeriodicIdTiling R (i + 1) q = -antiPeriodicIdTiling R (i - 1) q :=
    fun q ↦ by
      rw [← antiPeriodicIdTiling_add_two_left R (i - 1) q, show i - 1 + 2 = i + 1 by ring]
  simp only [det_fin_three, centeredBlock3x3_apply, cons_val_zero, cons_val_one,
    cons_val, hrow]; ring

end AntiPeriodicId

/-! ### 5. Dodgson Condensation, Corner-Sum Determinants, and Local Zero Structure -/

section CondensationAndZeros

variable {R : Type*} [CommRing R] {M : Matrix ℤ ℤ R}

/-- **Dodgson condensation annihilation**: in any $\mathrm{SL}_2$-tiling `M` over a commutative
ring `R`, the product of any entry `M i j` with the centered `3 × 3` determinant around `(i, j)`
vanishes. -/
theorem IsSl2Tiling.mul_det_centeredBlock3x3_eq_zero (hM : IsSl2Tiling M) (i j : ℤ) :
    M i j * (centeredBlock3x3 M i j).det = 0 := by
  have hTL := isSl2Tiling_iff.mp hM (i - 1) (j - 1)
  have hTR := isSl2Tiling_iff.mp hM (i - 1) j
  have hBL := isSl2Tiling_iff.mp hM i (j - 1)
  have hBR := isSl2Tiling_iff.mp hM i j
  simp only [show i - 1 + 1 = i by ring, show j - 1 + 1 = j by ring] at hTL hTR hBL
  simp only [det_fin_three, centeredBlock3x3_apply, cons_val_zero, cons_val_one, cons_val]
  linear_combination
    (M i j * M (i + 1) (j + 1) - M i (j + 1) * M (i + 1) j) * hTL + hBR -
    (M i (j - 1) * M (i + 1) j - M i j * M (i + 1) (j - 1)) * hTR - hBL

/-- **Corner-sum determinant formula**: in any $\mathrm{SL}_2$-tiling `M` over a commutative ring
`R`, the centered `3 × 3` determinant at `(i, j)` equals the sum of the four corners plus
`(c * g - a * k) * e`. -/
theorem IsSl2Tiling.det_centeredBlock3x3_eq (hM : IsSl2Tiling M) (i j : ℤ) :
    (centeredBlock3x3 M i j).det =
      (M (i - 1) (j - 1) + M (i - 1) (j + 1) + M (i + 1) (j - 1) + M (i + 1) (j + 1)) +
        (M (i - 1) (j + 1) * M (i + 1) (j - 1) - M (i - 1) (j - 1) * M (i + 1) (j + 1)) *
          M i j := by
  have hTL := isSl2Tiling_iff.mp hM (i - 1) (j - 1)
  have hTR := isSl2Tiling_iff.mp hM (i - 1) j
  have hBL := isSl2Tiling_iff.mp hM i (j - 1)
  have hBR := isSl2Tiling_iff.mp hM i j
  simp only [show i - 1 + 1 = i by ring, show j - 1 + 1 = j by ring] at hTL hTR hBL
  simp only [det_fin_three, centeredBlock3x3_apply, cons_val_zero, cons_val_one, cons_val]
  linear_combination
    M (i + 1) (j + 1) * hTL + M (i + 1) (j - 1) * hTR +
    M (i - 1) (j + 1) * hBL + M (i - 1) (j - 1) * hBR

/-- Around any zero entry `M i j = 0` of an $\mathrm{SL}_2$-tiling, the centered `3 × 3`
determinant equals the sum of the four corner entries. -/
theorem IsSl2Tiling.det_centeredBlock3x3_of_eq_zero (hM : IsSl2Tiling M) {i j : ℤ}
    (h0 : M i j = 0) :
    (centeredBlock3x3 M i j).det =
      M (i - 1) (j - 1) + M (i - 1) (j + 1) + M (i + 1) (j - 1) + M (i + 1) (j + 1) := by
  rw [hM.det_centeredBlock3x3_eq i j, h0, mul_zero, add_zero]

/-- Product identities for the four orthogonal neighbors around a zero entry `M i j = 0` of an
$\mathrm{SL}_2$-tiling. -/
theorem IsSl2Tiling.orthogonal_mul_of_eq_zero (hM : IsSl2Tiling M) {i j : ℤ} (h0 : M i j = 0) :
    M (i - 1) j * M i (j - 1) = -1 ∧
      M (i - 1) j * M i (j + 1) = 1 ∧
      M i (j - 1) * M (i + 1) j = 1 ∧
      M i (j + 1) * M (i + 1) j = -1 := by
  have hTL := isSl2Tiling_iff.mp hM (i - 1) (j - 1)
  have hTR := isSl2Tiling_iff.mp hM (i - 1) j
  have hBL := isSl2Tiling_iff.mp hM i (j - 1)
  have hBR := isSl2Tiling_iff.mp hM i j
  simp only [show i - 1 + 1 = i by ring, show j - 1 + 1 = j by ring, h0, mul_zero, zero_mul,
    zero_sub, sub_zero] at hTL hTR hBL hBR
  exact ⟨by linear_combination -hTL, hTR, hBL, by linear_combination -hBR⟩

/-- Opposite orthogonal neighbors around a zero entry `M i j = 0` of an $\mathrm{SL}_2$-tiling are
negatives of each other. -/
theorem IsSl2Tiling.orthogonal_neg_of_eq_zero (hM : IsSl2Tiling M) {i j : ℤ} (h0 : M i j = 0) :
    M i (j + 1) = -M i (j - 1) ∧ M (i + 1) j = -M (i - 1) j := by
  rcases hM.orthogonal_mul_of_eq_zero h0 with ⟨h1, h2, _, h4⟩
  exact ⟨by linear_combination M i (j + 1) * h1 - M i (j - 1) * h2,
    by linear_combination M (i - 1) j * h4 - M (i + 1) j * h2⟩

/-- All four orthogonal neighbors around a zero entry `M i j = 0` of an $\mathrm{SL}_2$-tiling are
units in `R`. -/
theorem IsSl2Tiling.isUnit_orthogonal_of_eq_zero (hM : IsSl2Tiling M) {i j : ℤ} (h0 : M i j = 0) :
    IsUnit (M (i - 1) j) ∧ IsUnit (M i (j - 1)) ∧
      IsUnit (M i (j + 1)) ∧ IsUnit (M (i + 1) j) := by
  rcases hM.orthogonal_mul_of_eq_zero h0 with ⟨_, h2, h3, _⟩
  exact ⟨.of_mul_eq_one _ h2, .of_mul_eq_one _ h3,
    .of_mul_eq_one_right _ h2, .of_mul_eq_one_right _ h3⟩

/-- Over a nontrivial commutative ring, vertically adjacent entries of an $\mathrm{SL}_2$-tiling
cannot both vanish. -/
theorem IsSl2Tiling.not_adj_row_eq_zero [Nontrivial R] (hM : IsSl2Tiling M) (i j : ℤ) :
    ¬(M i j = 0 ∧ M (i + 1) j = 0) :=
  fun ⟨h0, h1⟩ ↦ (hM.isUnit_orthogonal_of_eq_zero h0).2.2.2.ne_zero h1

/-- Over a nontrivial commutative ring, horizontally adjacent entries of an $\mathrm{SL}_2$-tiling
cannot both vanish. -/
theorem IsSl2Tiling.not_adj_col_eq_zero [Nontrivial R] (hM : IsSl2Tiling M) (i j : ℤ) :
    ¬(M i j = 0 ∧ M i (j + 1) = 0) :=
  fun ⟨h0, h1⟩ ↦ (hM.isUnit_orthogonal_of_eq_zero h0).2.2.1.ne_zero h1

/-- Over `ℤ`, the four orthogonal neighbors `(top, left, right, bottom)` around any zero entry
`M i j = 0` of an $\mathrm{SL}_2$-tiling equal either `(1, -1, 1, -1)` or `(-1, 1, -1, 1)`. -/
theorem IsSl2Tiling.int_orthogonal_of_eq_zero {M : Matrix ℤ ℤ ℤ} (hM : IsSl2Tiling M) {i j : ℤ}
    (h0 : M i j = 0) :
    (M (i - 1) j = 1 ∧ M i (j - 1) = -1 ∧ M i (j + 1) = 1 ∧ M (i + 1) j = -1) ∨
      (M (i - 1) j = -1 ∧ M i (j - 1) = 1 ∧ M i (j + 1) = -1 ∧ M (i + 1) j = 1) := by
  rcases hM.orthogonal_mul_of_eq_zero h0 with ⟨h1, h2, _, _⟩
  rcases hM.orthogonal_neg_of_eq_zero h0 with ⟨_, hrow⟩
  rcases Int.isUnit_iff.mp (hM.isUnit_orthogonal_of_eq_zero h0).1 with htop | htop
  · left; rw [htop] at h1 h2 hrow; refine ⟨htop, ?_, ?_, ?_⟩ <;> omega
  · right; rw [htop] at h1 h2 hrow; refine ⟨htop, ?_, ?_, ?_⟩ <;> omega

/-- Over an integral domain `R`, every wild entry `(i, j)` of an $\mathrm{SL}_2$-tiling satisfies
`M i j = 0`. -/
theorem IsSl2Tiling.eq_zero_of_isWildEntry [IsDomain R] (hM : IsSl2Tiling M) {i j : ℤ}
    (hw : IsWildEntry M i j) : M i j = 0 :=
  (mul_eq_zero.mp (hM.mul_det_centeredBlock3x3_eq_zero i j)).resolve_right hw

/-- Over an integral domain `R`, every wild entry `(i, j)` of an $\mathrm{SL}_2$-tiling has at
least one nonzero diagonal neighbor among `M (i ± 1) (j ± 1)`. -/
theorem IsSl2Tiling.exists_diag_ne_zero_of_isWildEntry [IsDomain R] (hM : IsSl2Tiling M) {i j : ℤ}
    (hw : IsWildEntry M i j) :
    ∃ u v : ℤ, (u = -1 ∨ u = 1) ∧ (v = -1 ∨ v = 1) ∧ M (i + u) (j + v) ≠ 0 := by
  have h0 : M i j = 0 := hM.eq_zero_of_isWildEntry hw
  have hsum : M (i - 1) (j - 1) + M (i - 1) (j + 1) + M (i + 1) (j - 1) + M (i + 1) (j + 1) ≠ 0 :=
    hM.det_centeredBlock3x3_of_eq_zero h0 ▸ hw
  by_contra! hall
  have h1 : M (i - 1) (j - 1) = 0 := by
    simpa [show i + -1 = i - 1 by ring, show j + -1 = j - 1 by ring] using
      hall (-1) (-1) (.inl rfl) (.inl rfl)
  have h2 : M (i - 1) (j + 1) = 0 := by
    simpa [show i + -1 = i - 1 by ring] using hall (-1) 1 (.inl rfl) (.inr rfl)
  have h3 : M (i + 1) (j - 1) = 0 := by
    simpa [show j + -1 = j - 1 by ring] using hall 1 (-1) (.inr rfl) (.inl rfl)
  simp [h1, h2, h3, hall 1 1 (.inr rfl) (.inr rfl)] at hsum

end CondensationAndZeros

/-! ### 6. Three-Term Linear Recurrences, Two-Row Span, and Tame Rank Bounds -/

section TameRecurrenceAndRank

/-- **Global three-term row recurrence**: in any tame $\mathrm{SL}_2$-tiling `M` over a commutative
ring `R`, for every row index `i : ℤ` there exists a scalar `c : R` such that
`M (i + 1) j = c * M i j - M (i - 1) j` for all `j : ℤ`. -/
theorem IsTameSl2Tiling.exists_row_recurrence {R : Type*} [CommRing R] {M : Matrix ℤ ℤ R}
    (hM : IsTameSl2Tiling M) (i : ℤ) :
    ∃ c : R, ∀ j : ℤ, M (i + 1) j = c * M i j - M (i - 1) j := by
  let c : R := M (i - 1) 0 * M (i + 1) 1 - M (i - 1) 1 * M (i + 1) 0
  refine ⟨c, ?_⟩
  let δ : ℤ → R := fun q ↦ M (i + 1) q - c * M i q + M (i - 1) q
  have h2top := isSl2Tiling_iff.mp hM.1 (i - 1) 0
  have h2bot := isSl2Tiling_iff.mp hM.1 i 0
  simp only [show i - 1 + 1 = i by ring, zero_add] at h2top h2bot
  have hδ0 : δ 0 = 0 := by
    dsimp [δ, c]; linear_combination -M (i + 1) 0 * h2top - M (i - 1) 0 * h2bot
  have hδ1 : δ 1 = 0 := by
    dsimp [δ, c]; linear_combination -M (i + 1) 1 * h2top - M (i - 1) 1 * h2bot
  have hstep : ∀ q : ℤ,
      δ (q - 1) - δ q * (M (i - 1) (q - 1) * M i (q + 1) - M (i - 1) (q + 1) * M i (q - 1)) +
        δ (q + 1) = 0 := by
    intro q
    have hdet3 := hM.det_centeredBlock3x3_eq_zero i q
    have hL := isSl2Tiling_iff.mp hM.1 (i - 1) (q - 1)
    have hR := isSl2Tiling_iff.mp hM.1 (i - 1) q
    simp only [show i - 1 + 1 = i by ring, show q - 1 + 1 = q by ring] at hL hR
    simp only [det_fin_three, centeredBlock3x3_apply, cons_val_zero, cons_val_one,
      cons_val] at hdet3
    dsimp [δ]; linear_combination hdet3 - δ (q - 1) * hR - δ (q + 1) * hL
  have hfwd : ∀ n : ℕ, δ n = 0 ∧ δ ((n : ℤ) + 1) = 0 := fun n ↦ by
    induction n with
    | zero => simpa using ⟨hδ0, hδ1⟩
    | succ n ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have hs := hstep ((n : ℤ) + 1)
      have hprev : δ ((n : ℤ) + 1 - 1) = 0 := by
        rw [show (n : ℤ) + 1 - 1 = n by ring]; exact ih.1
      rw [hprev, ih.2] at hs
      simpa [Nat.cast_add, Nat.cast_one] using (show δ ((n : ℤ) + 1 + 1) = 0 by
        linear_combination hs)
  have hbwd : ∀ n : ℕ, δ (-↑n) = 0 ∧ δ (-↑n + 1) = 0 := fun n ↦ by
    induction n with
    | zero => simpa using ⟨hδ0, hδ1⟩
    | succ n ih =>
      refine ⟨?_, by rw [show (-↑(n + 1) : ℤ) + 1 = -↑n by push_cast; ring]; exact ih.1⟩
      have hs := hstep (-↑n)
      rw [ih.1, ih.2] at hs
      have hprev : δ ((-↑n : ℤ) - 1) = 0 := by linear_combination hs
      rwa [show (-↑n : ℤ) - 1 = -↑(n + 1) by push_cast; ring] at hprev
  intro j
  have hδj : δ j = 0 := by
    by_cases hj : 0 ≤ j
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj; exact (hfwd n).1
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
      exact (show j = -↑n by omega) ▸ (hbwd n).1
  dsimp [δ] at hδj; linear_combination hδj

/-- Uniqueness of the three-term row recurrence coefficient in any $\mathrm{SL}_2$-tiling over a
commutative ring `R`. -/
theorem IsSl2Tiling.row_recurrence_unique {R : Type*} [CommRing R] {M : Matrix ℤ ℤ R}
    (hM : IsSl2Tiling M) {i : ℤ} {c c' : R}
    (hc : ∀ j : ℤ, M (i + 1) j = c * M i j - M (i - 1) j)
    (hc' : ∀ j : ℤ, M (i + 1) j = c' * M i j - M (i - 1) j) : c = c' := by
  have h2 := isSl2Tiling_iff.mp hM (i - 1) 0
  simp only [show i - 1 + 1 = i by ring, zero_add] at h2
  linear_combination (c' - c) * h2 + M (i - 1) 0 * (hc' 1 - hc 1) - M (i - 1) 1 * (hc' 0 - hc 0)

/-- Uniqueness wrapper for `PaperLib.Matrix.IsTameSl2Tiling` row recurrence coefficients. -/
theorem IsTameSl2Tiling.row_recurrence_unique {R : Type*} [CommRing R] {M : Matrix ℤ ℤ R}
    (hM : IsTameSl2Tiling M) {i : ℤ} {c c' : R}
    (hc : ∀ j : ℤ, M (i + 1) j = c * M i j - M (i - 1) j)
    (hc' : ∀ j : ℤ, M (i + 1) j = c' * M i j - M (i - 1) j) : c = c' :=
  hM.1.row_recurrence_unique hc hc'

/-- **Global three-term column recurrence**: in any tame $\mathrm{SL}_2$-tiling `M` over a
commutative ring `R`, for every column index `j : ℤ` there exists `d : R` such that
`M i (j + 1) = d * M i j - M i (j - 1)` for all `i : ℤ`. -/
theorem IsTameSl2Tiling.exists_col_recurrence {R : Type*} [CommRing R] {M : Matrix ℤ ℤ R}
    (hM : IsTameSl2Tiling M) (j : ℤ) :
    ∃ d : R, ∀ i : ℤ, M i (j + 1) = d * M i j - M i (j - 1) :=
  hM.transpose.exists_row_recurrence j

/-- Every row `M i` of a tame $\mathrm{SL}_2$-tiling over a commutative ring `R` lies in the
`R`-submodule of `ℤ → R` spanned by any two consecutive rows `M i₀` and `M (i₀ + 1)`. -/
theorem IsTameSl2Tiling.row_mem_span_pair {R : Type*} [CommRing R] {M : Matrix ℤ ℤ R}
    (hM : IsTameSl2Tiling M) (i₀ i : ℤ) :
    M i ∈ Submodule.span R ({M i₀, M (i₀ + 1)} : Set (ℤ → R)) := by
  let W : Submodule R (ℤ → R) := Submodule.span R {M i₀, M (i₀ + 1)}
  have hmem0 : M i₀ ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hmem1 : M (i₀ + 1) ∈ W :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hup : ∀ k : ℤ, M (k - 1) ∈ W → M k ∈ W → M (k + 1) ∈ W := by
    intro k hk1 hk
    obtain ⟨c, hc⟩ := hM.exists_row_recurrence k
    have heq : M (k + 1) = c • M k - M (k - 1) := funext fun j ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; exact hc j
    exact heq ▸ W.sub_mem (W.smul_mem c hk) hk1
  have hdown : ∀ k : ℤ, M k ∈ W → M (k + 1) ∈ W → M (k - 1) ∈ W := by
    intro k hk hk1
    obtain ⟨c, hc⟩ := hM.exists_row_recurrence k
    have heq : M (k - 1) = c • M k - M (k + 1) := funext fun j ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hc j
    exact heq ▸ W.sub_mem (W.smul_mem c hk) hk1
  have hfwd : ∀ n : ℕ, M (i₀ + n) ∈ W ∧ M (i₀ + n + 1) ∈ W := fun n ↦ by
    induction n with
    | zero => simpa using ⟨hmem0, hmem1⟩
    | succ n ih =>
      have hcur : M (i₀ + ↑(n + 1)) ∈ W := by convert ih.2 using 2; push_cast; ring
      have hprev : M (i₀ + ↑(n + 1) - 1) ∈ W := by convert ih.1 using 2; push_cast; ring
      exact ⟨hcur, hup (i₀ + ↑(n + 1)) hprev hcur⟩
  have hbwd : ∀ n : ℕ, M (i₀ - n) ∈ W ∧ M (i₀ - n + 1) ∈ W := fun n ↦ by
    induction n with
    | zero => simpa using ⟨hmem0, hmem1⟩
    | succ n ih =>
      refine ⟨by convert hdown (i₀ - n) ih.1 ih.2 using 2; push_cast; ring, ?_⟩
      convert ih.1 using 2; push_cast; ring
  by_cases hi : i₀ ≤ i
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hi)
    exact (show i = i₀ + n by omega) ▸ (hfwd n).1
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i₀ - i by omega)
    exact (show i = i₀ - n by omega) ▸ (hbwd n).1

/-- Every row `M i` of a tame $\mathrm{SL}_2$-tiling belongs to the submodule spanned by rows `0`
and `1`. -/
theorem IsTameSl2Tiling.row_mem_span_zero_one {R : Type*} [CommRing R] {M : Matrix ℤ ℤ R}
    (hM : IsTameSl2Tiling M) (i : ℤ) :
    M i ∈ Submodule.span R ({M 0, M 1} : Set (ℤ → R)) := by
  simpa using hM.row_mem_span_pair 0 i

/-- **Universal tame submatrix rank bound**: over any field `K`, every finite-column submatrix
`M.submatrix r c` of a tame $\mathrm{SL}_2$-tiling `M : Matrix ℤ ℤ K` has rank at most `2`. -/
theorem IsTameSl2Tiling.rank_submatrix_le_two {K α β : Type*} [Field K] [Fintype β]
    {M : Matrix ℤ ℤ K} (hM : IsTameSl2Tiling M) (r : α → ℤ) (c : β → ℤ) :
    (M.submatrix r c).rank ≤ 2 := by
  have hpair : ∀ k : ℤ, ∃ a b : K, a • M 0 + b • M 1 = M k := fun k ↦
    Submodule.mem_span_pair.mp (hM.row_mem_span_zero_one k)
  choose a b hab using hpair
  let L : Matrix α (Fin 2) K := of fun x u ↦ ![a (r x), b (r x)] u
  let C : Matrix (Fin 2) β K := of fun u y ↦ ![M 0 (c y), M 1 (c y)] u
  have hfac : M.submatrix r c = L * C := by
    ext x y
    have hx := congr_fun (hab (r x)) (c y)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
    simp [L, C, _root_.Matrix.mul_apply, Fin.sum_univ_two, hx.symm]
  calc
    (M.submatrix r c).rank = (L * C).rank := by rw [hfac]
    _ ≤ L.rank := rank_mul_le_left L C
    _ ≤ Fintype.card (Fin 2) := L.rank_le_card_width
    _ = 2 := Fintype.card_fin 2

/-- Mapping a tame $\mathrm{SL}_2$-tiling over any commutative ring `R` into a field `K` yields
submatrices of rank at most `2`. -/
theorem IsTameSl2Tiling.rank_submatrix_map_le_two {R K α β : Type*} [CommRing R] [Field K]
    [Fintype β] {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) (φ : R →+* K) (r : α → ℤ)
    (c : β → ℤ) : ((M.map φ).submatrix r c).rank ≤ 2 :=
  (hM.map φ).rank_submatrix_le_two r c

/-- Mapping a tame $\mathrm{SL}_2$-tiling over any commutative ring `R` into a field `K` yields
contiguous `m × n` blocks of rank at most `2`. -/
theorem IsTameSl2Tiling.rank_contiguousBlock_map_le_two {R K : Type*} [CommRing R] [Field K]
    {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) (φ : R →+* K) (i₀ j₀ : ℤ) (m n : ℕ) :
    (contiguousBlock (M.map φ) i₀ j₀ m n).rank ≤ 2 :=
  (hM.map φ).rank_submatrix_le_two _ _

/-- Every contiguous `m × n` block of a tame $\mathrm{SL}_2$-tiling mapped into a field `K` has
rank deficiency at least `min m n - 2`. -/
theorem IsTameSl2Tiling.sub_two_le_rankDeficiency_contiguousBlock_map {R K : Type*} [CommRing R]
    [Field K] {M : Matrix ℤ ℤ R} (hM : IsTameSl2Tiling M) (φ : R →+* K) (i₀ j₀ : ℤ) (m n : ℕ) :
    min m n - 2 ≤ rankDeficiency (contiguousBlock (M.map φ) i₀ j₀ m n) := by
  have hle := hM.rank_contiguousBlock_map_le_two φ i₀ j₀ m n
  rw [rankDeficiency_fin]; omega

end TameRecurrenceAndRank

/-! ### 7. Single-Defect Wild Separation Witness over `ℤ` and `ℚ` -/

section SeparationWitness

/-- The integer bi-infinite array obtained from `antiPeriodicIdTiling ℤ` by changing the single
entry `(0, 0)` from `0` to `1`. -/
@[expose] def singleDefectSl2Tiling : Matrix ℤ ℤ ℤ :=
  of fun i j ↦ if i = 0 ∧ j = 0 then 1 else antiPeriodicIdTiling ℤ i j

theorem singleDefectSl2Tiling_def :
    singleDefectSl2Tiling =
      of fun i j ↦ if i = 0 ∧ j = 0 then 1 else antiPeriodicIdTiling ℤ i j := rfl

@[simp, grind =] theorem singleDefectSl2Tiling_apply (i j : ℤ) :
    singleDefectSl2Tiling i j =
      if i = 0 ∧ j = 0 then 1 else antiPeriodicIdTiling ℤ i j := rfl

/-- `PaperLib.Matrix.singleDefectSl2Tiling` is a genuine $\mathrm{SL}_2$-tiling over `ℤ`. -/
theorem isSl2Tiling_singleDefectSl2Tiling : IsSl2Tiling singleDefectSl2Tiling := by
  rw [isSl2Tiling_iff]; intro i j
  by_cases hi : i = -1 ∨ i = 0
  · by_cases hj : j = -1 ∨ j = 0
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
    · simpa [singleDefectSl2Tiling_apply, show j ≠ 0 from fun h ↦ hj (.inr h),
        show j + 1 ≠ 0 from fun h ↦ hj (.inl (by omega))] using
        isSl2Tiling_iff.mp (isSl2Tiling_antiPeriodicIdTiling ℤ) i j
  · simpa [singleDefectSl2Tiling_apply, show i ≠ 0 from fun h ↦ hi (.inr h),
      show i + 1 ≠ 0 from fun h ↦ hi (.inl (by omega))] using
      isSl2Tiling_iff.mp (isSl2Tiling_antiPeriodicIdTiling ℤ) i j

/-- The modified origin `(0, 0)` of `PaperLib.Matrix.singleDefectSl2Tiling` remains a tame
entry. -/
theorem isTameEntry_singleDefectSl2Tiling_zero_zero :
    IsTameEntry singleDefectSl2Tiling 0 0 := by rw [isTameEntry_iff]; decide

/-- Each of the four diagonal neighbors `(±1, ±1)` of `(0, 0)` in
`PaperLib.Matrix.singleDefectSl2Tiling` has centered `3 × 3` determinant equal to `1`. -/
theorem det_centeredBlock3x3_singleDefectSl2Tiling_diag {u v : ℤ} (hu : u = -1 ∨ u = 1)
    (hv : v = -1 ∨ v = 1) : (centeredBlock3x3 singleDefectSl2Tiling u v).det = 1 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

/-- Each of the four diagonal neighbors `(±1, ±1)` of `(0, 0)` in
`PaperLib.Matrix.singleDefectSl2Tiling` is a wild entry. -/
theorem isWildEntry_singleDefectSl2Tiling_diag {u v : ℤ} (hu : u = -1 ∨ u = 1)
    (hv : v = -1 ∨ v = 1) : IsWildEntry singleDefectSl2Tiling u v := by
  rw [isWildEntry_iff, det_centeredBlock3x3_singleDefectSl2Tiling_diag hu hv]; exact one_ne_zero

/-- `PaperLib.Matrix.singleDefectSl2Tiling` is a wild $\mathrm{SL}_2$-tiling over `ℤ`. -/
theorem isWildSl2Tiling_singleDefectSl2Tiling : IsWildSl2Tiling singleDefectSl2Tiling :=
  ⟨isSl2Tiling_singleDefectSl2Tiling, 1, 1,
    isWildEntry_singleDefectSl2Tiling_diag (.inr rfl) (.inr rfl)⟩

/-- Extending `PaperLib.Matrix.singleDefectSl2Tiling` from `ℤ` to `ℚ`, its `3 × 3` contiguous
block with top-left corner `(0, 0)` (centered at `(1, 1)`) has full rank `3`, separating wild from
tame $\mathrm{SL}_2$-tilings. -/
theorem rank_contiguousBlock_singleDefectSl2Tiling_eq_three :
    (contiguousBlock (singleDefectSl2Tiling.map (Int.castRingHom ℚ)) 0 0 3 3).rank = 3 := by
  have hblock :
      contiguousBlock (singleDefectSl2Tiling.map (Int.castRingHom ℚ)) 0 0 3 3 =
        (centeredBlock3x3 singleDefectSl2Tiling 1 1).map (Int.castRingHom ℚ) := by
    rw [map_centeredBlock3x3, ← contiguousBlock_three_three]; norm_num
  have hdet : ((centeredBlock3x3 singleDefectSl2Tiling 1 1).map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
      det_centeredBlock3x3_singleDefectSl2Tiling_diag (.inr rfl) (.inr rfl), map_one]
    exact one_ne_zero
  rw [hblock, rank_of_det_ne_zero hdet, Fintype.card_fin]

/-- The `3 × 3` contiguous block at `(0, 0)` of `singleDefectSl2Tiling` over `ℚ` has rank
deficiency `0`. -/
theorem rankDeficiency_contiguousBlock_singleDefectSl2Tiling_eq_zero :
    rankDeficiency (contiguousBlock (singleDefectSl2Tiling.map (Int.castRingHom ℚ)) 0 0 3 3) =
      0 := by
  rw [rankDeficiency_fin, rank_contiguousBlock_singleDefectSl2Tiling_eq_three]; rfl

end SeparationWitness

end PaperLib.Matrix
