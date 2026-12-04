module

public import PaperLib.Computability.CommunicationComplexity.InteractiveProtocol
public import PaperLib.LinearAlgebra.Matrix.PrimitiveRect
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.LinearAlgebra.Matrix.AffineRank
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monochromatic Rectangles, Deduplication, Rank Splitting, and Log-Rank Conjectures

Foundational matrix-theoretic tools for deterministic communication complexity and the
log-rank conjecture:

1. **Monochromatic subrectangles (`Matrix.IsMonochromaticRect`)**: bridge to
   `CommunicationComplexity.IsMonochromatic`, monotonicity, transposition, submatrices,
   all-ones complement invariance, and constant-entry characterization.
2. **Deduplication and rank-splitting**: `Matrix.dedupCols`, `Matrix.dedupRows`, invariance of
   `IsZeroOne`, `rank`, and `binaryRank`, the `2 ^ M.rank` distinct row/column bound, and
   rank/binary-rank submatrix splitting lemmas.
3. **Low-rank bounds, open conjectures, and basic protocol bridge**: unconditional `rank ≤ 1`
   bounds, `Matrix.LogRankConjecture` (`_def`, `_iff`, `_iff_logb`, `_iff_fintype`),
   `Matrix.NisanWigdersonConjecture` (`_def`, `_iff`, `_iff_fintype`),
   `Matrix.binaryRank_le_two_pow_of_computes`, `Matrix.rank_and_binaryRank_le_two_pow_of_computes`.
-/

public section

open scoped BigOperators

namespace Matrix

section MonochromaticRectangles

variable {m n m' n' R : Type*}

/-- A combinatorial subrectangle `A ×ˢ B` is monochromatic for a matrix `M : Matrix m n R` if all
entries of `M` on `A ×ˢ B` agree. -/
def IsMonochromaticRect (M : Matrix m n R) (A : Set m) (B : Set n) : Prop :=
  ∀ ⦃i₁ i₂ : m⦄, i₁ ∈ A → i₂ ∈ A → ∀ ⦃j₁ j₂ : n⦄, j₁ ∈ B → j₂ ∈ B → M i₁ j₁ = M i₂ j₂

/-- Definitional unfolding of `Matrix.IsMonochromaticRect`. -/
theorem isMonochromaticRect_def (M : Matrix m n R) (A : Set m) (B : Set n) :
    M.IsMonochromaticRect A B =
      (∀ ⦃i₁ i₂ : m⦄, i₁ ∈ A → i₂ ∈ A → ∀ ⦃j₁ j₂ : n⦄, j₁ ∈ B → j₂ ∈ B → M i₁ j₁ = M i₂ j₂) := by
  rfl

/-- Characterization of `Matrix.IsMonochromaticRect` by pairwise equality of entries on `A ×ˢ B`. -/
@[simp, grind =]
theorem isMonochromaticRect_iff {M : Matrix m n R} {A : Set m} {B : Set n} :
    M.IsMonochromaticRect A B ↔
      ∀ ⦃i₁ i₂ : m⦄, i₁ ∈ A → i₂ ∈ A → ∀ ⦃j₁ j₂ : n⦄, j₁ ∈ B → j₂ ∈ B → M i₁ j₁ = M i₂ j₂ :=
  Iff.rfl

/-- Bridge identifying `M.IsMonochromaticRect A B` with `CommunicationComplexity.IsMonochromatic`
of `Function.uncurry M` on `A ×ˢ B`. -/
theorem isMonochromaticRect_iff_isMonochromatic (M : Matrix m n R) (A : Set m) (B : Set n) :
    M.IsMonochromaticRect A B ↔
      CommunicationComplexity.IsMonochromatic (Function.uncurry M) (A ×ˢ B) := by
  constructor
  · rintro h ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi₁, hj₁⟩ ⟨hi₂, hj₂⟩
    exact h hi₁ hi₂ hj₁ hj₂
  · intro h i₁ i₂ hi₁ hi₂ j₁ j₂ hj₁ hj₂
    exact h (Set.mk_mem_prod hi₁ hj₁) (Set.mk_mem_prod hi₂ hj₂)

/-- Monochromaticity of subrectangles is downward closed under inclusion in both factors. -/
theorem IsMonochromaticRect.mono {M : Matrix m n R} {A₁ A₂ : Set m} {B₁ B₂ : Set n}
    (h : M.IsMonochromaticRect A₂ B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    M.IsMonochromaticRect A₁ B₁ :=
  fun _ _ hi₁ hi₂ _ _ hj₁ hj₂ ↦ h (hA hi₁) (hA hi₂) (hB hj₁) (hB hj₂)

/-- An empty row factor yields a vacuously monochromatic subrectangle. -/
theorem isMonochromaticRect_empty_left (M : Matrix m n R) (B : Set n) :
    M.IsMonochromaticRect ∅ B :=
  fun _ _ h ↦ False.elim h

/-- An empty column factor yields a vacuously monochromatic subrectangle. -/
theorem isMonochromaticRect_empty_right (M : Matrix m n R) (A : Set m) :
    M.IsMonochromaticRect A ∅ :=
  fun _ _ _ _ _ _ h ↦ False.elim h

/-- Transposition swaps the row and column factors of a monochromatic subrectangle. -/
theorem IsMonochromaticRect.transpose {M : Matrix m n R} {A : Set m} {B : Set n}
    (h : M.IsMonochromaticRect A B) : Mᵀ.IsMonochromaticRect B A :=
  fun _ _ hj₁ hj₂ _ _ hi₁ hi₂ ↦ h hi₁ hi₂ hj₁ hj₂

theorem isMonochromaticRect_transpose (M : Matrix m n R) (A : Set m) (B : Set n) :
    Mᵀ.IsMonochromaticRect B A ↔ M.IsMonochromaticRect A B :=
  ⟨fun h ↦ h.transpose, IsMonochromaticRect.transpose⟩

/-- Pulling back a monochromatic subrectangle along maps `(f, g)` preserves monochromaticity. -/
theorem IsMonochromaticRect.submatrix {M : Matrix m n R} {A : Set m} {B : Set n}
    (h : M.IsMonochromaticRect A B) (f : m' → m) (g : n' → n) :
    (M.submatrix f g).IsMonochromaticRect (f ⁻¹' A) (g ⁻¹' B) :=
  fun _ _ hi₁ hi₂ _ _ hj₁ hj₂ ↦ h hi₁ hi₂ hj₁ hj₂

/-- A constant subrectangle is monochromatic. -/
theorem isMonochromaticRect_of_forall_eq {M : Matrix m n R} {A : Set m} {B : Set n} {c : R}
    (h : ∀ i ∈ A, ∀ j ∈ B, M i j = c) : M.IsMonochromaticRect A B :=
  fun _ _ hi₁ hi₂ _ _ hj₁ hj₂ ↦ (h _ hi₁ _ hj₁).trans (h _ hi₂ _ hj₂).symm

/-- On nonempty factors `A` and `B`, `M.IsMonochromaticRect A B` holds iff `M` is constant on
`A ×ˢ B`. -/
theorem isMonochromaticRect_iff_exists_eq_const {M : Matrix m n R} {A : Set m} {B : Set n}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    M.IsMonochromaticRect A B ↔ ∃ c : R, ∀ i ∈ A, ∀ j ∈ B, M i j = c := by
  constructor
  · intro h
    obtain ⟨i₀, hi₀⟩ := hA
    obtain ⟨j₀, hj₀⟩ := hB
    exact ⟨M i₀ j₀, fun i hi j hj ↦ h hi hi₀ hj hj₀⟩
  · rintro ⟨c, hc⟩
    exact isMonochromaticRect_of_forall_eq hc

/-- A subrectangle is monochromatic for `M.zoComplement` whenever it is monochromatic for `M`. -/
theorem IsMonochromaticRect.zoComplement [One R] [Sub R] {M : Matrix m n R} {A : Set m} {B : Set n}
    (h : M.IsMonochromaticRect A B) : M.zoComplement.IsMonochromaticRect A B :=
  fun _ _ hi₁ hi₂ _ _ hj₁ hj₂ ↦ by simp [zoComplement_apply, h hi₁ hi₂ hj₁ hj₂]

/-- Monochromaticity of `M.zoComplement` implies monochromaticity of `M` over any additive
commutative group with `1`. -/
theorem isMonochromaticRect_of_zoComplement [AddCommGroup R] [One R] {M : Matrix m n R}
    {A : Set m} {B : Set n} (h : M.zoComplement.IsMonochromaticRect A B) :
    M.IsMonochromaticRect A B := by
  simpa [zoComplement_zoComplement] using h.zoComplement

theorem isMonochromaticRect_zoComplement_iff [AddCommGroup R] [One R] (M : Matrix m n R)
    (A : Set m) (B : Set n) :
    M.zoComplement.IsMonochromaticRect A B ↔ M.IsMonochromaticRect A B :=
  ⟨isMonochromaticRect_of_zoComplement, IsMonochromaticRect.zoComplement⟩

end MonochromaticRectangles

/-! ### 2. Row and Column Deduplication and Rank-Splitting Lemmas -/

section Deduplication

variable {m n R K : Type*}

/-- Column-deduplicated matrix obtained by retaining one copy of each distinct column of `M`. -/
def dedupCols [Fintype n] [DecidableEq (m → R)] (M : Matrix m n R) :
    Matrix m (Finset.univ.image Mᵀ : Finset (m → R)) R :=
  Matrix.of fun i v ↦ v.1 i

/-- Definitional unfolding of `Matrix.dedupCols`. -/
theorem dedupCols_def [Fintype n] [DecidableEq (m → R)] (M : Matrix m n R) :
    M.dedupCols = Matrix.of fun i (v : (Finset.univ.image Mᵀ : Finset (m → R))) ↦ v.1 i := by
  rfl

/-- Entrywise evaluation of `Matrix.dedupCols`. -/
@[simp, grind =]
theorem dedupCols_apply [Fintype n] [DecidableEq (m → R)] (M : Matrix m n R)
    (i : m) (v : (Finset.univ.image Mᵀ : Finset (m → R))) :
    M.dedupCols i v = v.1 i := by rfl

/-- Row-deduplicated matrix obtained by retaining one copy of each distinct row of `M`. -/
def dedupRows [Fintype m] [DecidableEq (n → R)] (M : Matrix m n R) :
    Matrix (Finset.univ.image M.row : Finset (n → R)) n R :=
  Matrix.of fun r j ↦ r.1 j

/-- Definitional unfolding of `Matrix.dedupRows`. -/
theorem dedupRows_def [Fintype m] [DecidableEq (n → R)] (M : Matrix m n R) :
    M.dedupRows = Matrix.of fun (r : (Finset.univ.image M.row : Finset (n → R))) j ↦ r.1 j := by
  rfl

/-- Entrywise evaluation of `Matrix.dedupRows`. -/
@[simp, grind =]
theorem dedupRows_apply [Fintype m] [DecidableEq (n → R)] (M : Matrix m n R)
    (r : (Finset.univ.image M.row : Finset (n → R))) (j : n) :
    M.dedupRows r j = r.1 j := by rfl

/-- Transposition relates `dedupRows` directly to `dedupCols`. -/
theorem dedupRows_transpose [Fintype m] [DecidableEq (n → R)] (M : Matrix m n R) :
    M.dedupRowsᵀ = Mᵀ.dedupCols := by rfl

/-- `dedupCols M` is a `{0, 1}`-matrix if and only if `M` is a `{0, 1}`-matrix. -/
theorem dedupCols_isZeroOne_iff [Fintype n] [DecidableEq (m → R)] [Zero R] [One R]
    (M : Matrix m n R) : M.dedupCols.IsZeroOne ↔ M.IsZeroOne := by
  constructor
  · intro h i j
    exact h i ⟨Mᵀ j, Finset.mem_image_of_mem Mᵀ (Finset.mem_univ j)⟩
  · intro h i v
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp v.2
    simpa [← hj] using h i j

/-- `dedupRows M` is a `{0, 1}`-matrix if and only if `M` is a `{0, 1}`-matrix. -/
theorem dedupRows_isZeroOne_iff [Fintype m] [DecidableEq (n → R)] [Zero R] [One R]
    (M : Matrix m n R) : M.dedupRows.IsZeroOne ↔ M.IsZeroOne := by
  constructor
  · intro h i j
    exact h ⟨M.row i, Finset.mem_image_of_mem M.row (Finset.mem_univ i)⟩ j
  · intro h r j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp r.2
    simpa [← hi] using h i j

/-- Over a field, column deduplication preserves linear matrix rank. -/
@[simp]
theorem dedupCols_rank [Fintype n] [DecidableEq (m → K)] [Field K] (M : Matrix m n K) :
    M.dedupCols.rank = M.rank := by
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  have hrange : Set.range M.dedupCols.col = Set.range M.col := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp v.2
      exact ⟨j, by ext i; exact congrFun hj i⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨Mᵀ j, Finset.mem_image_of_mem Mᵀ (Finset.mem_univ j)⟩, by ext i; rfl⟩
  rw [hrange]

/-- Over a field, row deduplication preserves linear matrix rank. -/
@[simp]
theorem dedupRows_rank [Fintype m] [Fintype n] [DecidableEq (n → K)] [Field K] (M : Matrix m n K) :
    M.dedupRows.rank = M.rank := by
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  have hrange : Set.range M.dedupRows.row = Set.range M.row := by
    ext w
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp r.2
      exact ⟨i, by ext j; exact congrFun hi j⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨M.row i, Finset.mem_image_of_mem M.row (Finset.mem_univ i)⟩, by ext j; rfl⟩
  rw [hrange]

/-- Column deduplication preserves binary rank. -/
@[simp]
theorem dedupCols_binaryRank [Fintype m] [Fintype n] [DecidableEq (m → R)] [One R]
    (M : Matrix m n R) : M.dedupCols.binaryRank = M.binaryRank := by
  classical
  let colRep : (Finset.univ.image Mᵀ : Finset (m → R)) → n :=
    fun v ↦ (Finset.mem_image.mp v.2).choose
  have hcolRep : ∀ v, Mᵀ (colRep v) = v.1 := fun v ↦ (Finset.mem_image.mp v.2).choose_spec.2
  have hinj : Function.Injective colRep := fun v₁ v₂ h ↦ by
    apply Subtype.ext
    rw [← hcolRep v₁, ← hcolRep v₂, h]
  have hsub : M.submatrix id colRep = M.dedupCols := by
    ext i v
    exact congrFun (hcolRep v) i
  refine le_antisymm ?_ ?_
  · rw [← hsub]
    exact binaryRank_submatrix_embedding_le M (Function.Embedding.refl m) ⟨colRep, hinj⟩
  · obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M.dedupCols
    refine IsOnesRectPartition.binaryRank_le (A := A)
      (B := fun l ↦ {j : n | (⟨Mᵀ j, Finset.mem_image_of_mem Mᵀ (Finset.mem_univ j)⟩ :
        (Finset.univ.image Mᵀ : Finset (m → R))) ∈ B l})
      ((isOnesRectPartition_def _ _ _ _).mpr ⟨?_, ?_, ?_⟩)
    · intro l i j hi hj
      exact hP.apply_eq_one hi hj
    · intro l₁ l₂ i j hi₁ hj₁ hi₂ hj₂
      exact hP.eq_of_mem hi₁ hj₁ hi₂ hj₂
    · intro i j hij
      exact hP.exists_mem hij

/-- Row deduplication preserves binary rank. -/
@[simp]
theorem dedupRows_binaryRank [Fintype m] [Fintype n] [DecidableEq (n → R)] [One R]
    (M : Matrix m n R) : M.dedupRows.binaryRank = M.binaryRank := by
  classical
  let rowRep : ↥(Finset.univ.image M.row) → m :=
    fun r ↦ (Finset.mem_image.mp r.2).choose
  have hrowRep : ∀ r, M.row (rowRep r) = r.1 := fun r ↦ (Finset.mem_image.mp r.2).choose_spec.2
  have hinj : Function.Injective rowRep := fun r₁ r₂ h ↦ by
    apply Subtype.ext
    rw [← hrowRep r₁, ← hrowRep r₂, h]
  have hsub : M.submatrix rowRep id = M.dedupRows := by
    ext r j
    exact congrFun (hrowRep r) j
  refine le_antisymm ?_ ?_
  · rw [← hsub]
    exact binaryRank_submatrix_embedding_le M ⟨rowRep, hinj⟩ (Function.Embedding.refl n)
  · obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M.dedupRows
    refine IsOnesRectPartition.binaryRank_le
      (A := fun l ↦ {i : m | (⟨M.row i, Finset.mem_image_of_mem M.row (Finset.mem_univ i)⟩ :
        ↥(Finset.univ.image M.row)) ∈ A l})
      (B := B) ((isOnesRectPartition_def _ _ _ _).mpr ⟨?_, ?_, ?_⟩)
    · intro l i j hi hj
      exact hP.apply_eq_one hi hj
    · intro l₁ l₂ i j hi₁ hj₁ hi₂ hj₂
      exact hP.eq_of_mem hi₁ hj₁ hi₂ hj₂
    · intro i j hij
      exact hP.exists_mem hij

/-- Every `{0, 1}`-matrix over a field has at most `2 ^ M.rank` distinct columns. -/
theorem IsZeroOne.card_image_col_le_two_pow_rank [Finite m] [Fintype n] [DecidableEq (m → K)]
    [Field K] {M : Matrix m n K} (hM : M.IsZeroOne) :
    (Finset.univ.image Mᵀ).card ≤ 2 ^ M.rank := by
  classical
  let I : Finset m := M.rowBasisFinset
  let φ : (Finset.univ.image Mᵀ : Finset (m → K)) → (I → Bool) :=
    fun v i ↦ decide (v.1 i.1 = 1)
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ h
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp v₁.2
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp v₂.2
    apply Subtype.ext
    rw [← hj₁, ← hj₂]
    refine M.eq_of_col_restrict_eq M.span_rowBasisFinset fun i ↦ ?_
    have hi : decide (v₁.1 i.1 = 1) = decide (v₂.1 i.1 = 1) := congrFun h i
    have hi_iff : M i.1 j₁ = 1 ↔ M i.1 j₂ = 1 := by
      simpa [← hj₁, ← hj₂, decide_eq_decide] using hi
    by_cases h1 : M i.1 j₁ = 1
    · rw [h1, hi_iff.mp h1]
    · have h2 : M i.1 j₂ ≠ 1 := fun h2 ↦ h1 (hi_iff.mpr h2)
      rw [(hM i.1 j₁).resolve_right h1, (hM i.1 j₂).resolve_right h2]
  have hle := Fintype.card_le_of_injective φ hφ_inj
  simpa [I, M.card_rowBasisFinset] using hle

/-- Every `{0, 1}`-matrix over a field has at most `2 ^ M.rank` distinct rows. -/
theorem IsZeroOne.card_image_row_le_two_pow_rank [Fintype m] [Fintype n] [DecidableEq (n → K)]
    [Field K] {M : Matrix m n K} (hM : M.IsZeroOne) :
    (Finset.univ.image M.row).card ≤ 2 ^ M.rank := by
  have hT : (Finset.univ.image Mᵀᵀ).card ≤ 2 ^ Mᵀ.rank :=
    hM.transpose.card_image_col_le_two_pow_rank
  have heq : (Finset.univ.image M.row : Finset (n → K)) = Finset.univ.image Mᵀᵀ := rfl
  rw [heq]
  simpa [rank_transpose] using hT

end Deduplication

section Splitting

variable {m n R K : Type*}

/-- **Zero-rectangle rank splitting**: if `M` vanishes identically on `A ×ˢ B`, then the sum of
the ranks of the off-diagonal submatrices `M|_{A × Bᶜ}` and `M|_{Aᶜ × B}` is at most `M.rank`. -/
theorem rank_submatrix_add_le_of_zero [Finite m] [Fintype n] [Field K]
    {M : Matrix m n K} {A : Set m} {B : Set n} [Fintype B] [Fintype (Bᶜ : Set n)]
    (hzero : ∀ i ∈ A, ∀ j ∈ B, M i j = 0) :
    (M.submatrix ((↑) : A → m) ((↑) : (Bᶜ : Set n) → n)).rank +
      (M.submatrix ((↑) : (Aᶜ : Set m) → m) ((↑) : B → n)).rank ≤ M.rank := by
  classical
  let M₁ : Matrix A (Bᶜ : Set n) K := M.submatrix (↑) (↑)
  let M₂ : Matrix (Aᶜ : Set m) B K := M.submatrix (↑) (↑)
  let I₁ : Finset A := M₁.rowBasisFinset
  let I₂ : Finset (Aᶜ : Set m) := M₂.rowBasisFinset
  let idx : I₁ ⊕ I₂ → m := Sum.elim (fun i ↦ i.1.1) (fun i ↦ i.1.1)
  have hli : LinearIndependent K (fun p : I₁ ⊕ I₂ ↦ M.row (idx p)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsumB : ∑ i : I₂, c (Sum.inr i) • M₂.row i.1 = 0 := by
      ext j
      have hj := congrFun hc j.1
      simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, row_apply, idx, Sum.elim_inl, Sum.elim_inr] at hj ⊢
      have hvan : ∑ a₁ : I₁, c (Sum.inl a₁) * M a₁.1.1 j.1 = 0 :=
        Finset.sum_eq_zero fun a₁ _ ↦ by rw [hzero a₁.1.1 a₁.1.2 j.1 j.2, mul_zero]
      rw [hvan, zero_add] at hj
      simpa [M₂] using hj
    have hc₂ : ∀ i : I₂, c (Sum.inr i) = 0 :=
      Fintype.linearIndependent_iff.mp M₂.linearIndependent_rowBasisFinset _ hsumB
    have hsumBc : ∑ i : I₁, c (Sum.inl i) • M₁.row i.1 = 0 := by
      ext j
      have hj := congrFun hc j.1
      simp only [Finset.sum_apply, Fintype.sum_sum_type, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, row_apply, idx, Sum.elim_inl, Sum.elim_inr] at hj ⊢
      have hvan : ∑ a₂ : I₂, c (Sum.inr a₂) * M a₂.1.1 j.1 = 0 :=
        Finset.sum_eq_zero fun a₂ _ ↦ by rw [hc₂ a₂, zero_mul]
      rw [hvan, add_zero] at hj
      simpa [M₁] using hj
    have hc₁ : ∀ i : I₁, c (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.mp M₁.linearIndependent_rowBasisFinset _ hsumBc
    rintro (i | i)
    · exact hc₁ i
    · exact hc₂ i
  have hinj : Function.Injective idx := by
    rintro (i₁ | i₁) (i₂ | i₂) h
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
    · have h' : i₁.1.1 = i₂.1.1 := h
      exact False.elim (i₂.1.2 (h' ▸ i₁.1.2))
    · have h' : i₁.1.1 = i₂.1.1 := h
      exact False.elim (i₁.1.2 (h'.symm ▸ i₂.1.2))
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext h))
  have hle : Fintype.card (I₁ ⊕ I₂) ≤ Module.finrank K (Submodule.span K (Set.range M.row)) := by
    have hspan_le : Submodule.span K (Set.range (fun p : I₁ ⊕ I₂ ↦ M.row (idx p))) ≤
        Submodule.span K (Set.range M.row) :=
      Submodule.span_le.mpr fun _ ⟨p, hp⟩ ↦ hp ▸ Submodule.subset_span ⟨idx p, rfl⟩
    have hcard_eq : Fintype.card (I₁ ⊕ I₂) =
        Module.finrank K (Submodule.span K (Set.range (fun p : I₁ ⊕ I₂ ↦ M.row (idx p)))) :=
      linearIndependent_iff_card_eq_finrank_span.mp hli
    have : Module.Finite K (Submodule.span K (Set.range M.row)) :=
      Module.Finite.span_of_finite K (Set.finite_range _)
    rw [hcard_eq]
    exact Submodule.finrank_mono hspan_le
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, M₁.card_rowBasisFinset,
    M₂.card_rowBasisFinset, ← M.rank_eq_finrank_span_row] at hle
  exact hle

/-- **Monochromatic-rectangle rank splitting**: if `M.IsMonochromaticRect A B`, then the sum of
the ranks of `M|_{A × Bᶜ}` and `M|_{Aᶜ × B}` is at most `M.rank + 1`. -/
theorem rank_submatrix_add_le_of_isMonochromaticRect [Finite m] [Fintype n] [Field K]
    {M : Matrix m n K} {A : Set m} {B : Set n} [Fintype B] [Fintype (Bᶜ : Set n)]
    (hmono : M.IsMonochromaticRect A B) :
    (M.submatrix ((↑) : A → m) ((↑) : (Bᶜ : Set n) → n)).rank +
      (M.submatrix ((↑) : (Aᶜ : Set m) → m) ((↑) : B → n)).rank ≤ M.rank + 1 := by
  classical
  have : Fintype m := Fintype.ofFinite m
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · obtain ⟨z, hz⟩ := (isMonochromaticRect_iff_exists_eq_const hA hB).mp hmono
      let M' : Matrix m n K := M + (-z) • rectMatrix A B
      have hzero' : ∀ i ∈ A, ∀ j ∈ B, M' i j = 0 := fun i hi j hj ↦ by
        simp [M', hz i hi j hj, rectMatrix_apply_of_mem hi hj]
      have hM₁ : M'.submatrix ((↑) : A → m) ((↑) : (Bᶜ : Set n) → n) =
          M.submatrix ((↑) : A → m) ((↑) : (Bᶜ : Set n) → n) := by
        ext i j
        simp [M', rectMatrix_apply_of_not_mem (fun h ↦ j.2 h.2)]
      have hM₂ : M'.submatrix ((↑) : (Aᶜ : Set m) → m) ((↑) : B → n) =
          M.submatrix ((↑) : (Aᶜ : Set m) → m) ((↑) : B → n) := by
        ext i j
        simp [M', rectMatrix_apply_of_not_mem (fun h ↦ i.2 h.1)]
      have hsplit := rank_submatrix_add_le_of_zero hzero'
      rw [hM₁, hM₂] at hsplit
      have hrM' : M'.rank ≤ M.rank + 1 := by
        refine (rank_add_le M ((-z) • rectMatrix A B)).trans (Nat.add_le_add_left ?_ M.rank)
        by_cases hz0 : z = 0
        · simp [hz0]
        · rw [rank_smul_of_mem_nonZeroDivisors _
              (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr hz0))]
          exact rectMatrix_rank_le_one A B
      exact hsplit.trans hrM'
    · rw [Set.not_nonempty_iff_eq_empty] at hB
      have : IsEmpty B := by simp [hB]
      have hr₂ : (M.submatrix ((↑) : (Aᶜ : Set m) → m) ((↑) : B → n)).rank = 0 := by
        simpa using (M.submatrix ((↑) : (Aᶜ : Set m) → m) ((↑) : B → n)).rank_le_card_width
      have hr₁ : (M.submatrix ((↑) : A → m) ((↑) : (Bᶜ : Set n) → n)).rank ≤ M.rank :=
        rank_submatrix_le M ((↑) : A → m) ((↑) : (Bᶜ : Set n) → n)
      omega
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    have : IsEmpty A := by simp [hA]
    have hr₁ : (M.submatrix ((↑) : A → m) ((↑) : (Bᶜ : Set n) → n)).rank = 0 := by
      simpa using (M.submatrix ((↑) : A → m) ((↑) : (Bᶜ : Set n) → n)).rank_le_card_height
    have hr₂ : (M.submatrix ((↑) : (Aᶜ : Set m) → m) ((↑) : B → n)).rank ≤ M.rank :=
      rank_submatrix_le M ((↑) : (Aᶜ : Set m) → m) ((↑) : B → n)
    omega

/-- **Row-partition binary rank splitting**: for a `{0, 1}`-matrix `M` and a monochromatic
subrectangle `A ×ˢ B`, `M.binaryRank ≤ 1 + (M|_{A × Bᶜ}).binaryRank + (M|_{Aᶜ × univ}).binaryRank`.
-/
theorem binaryRank_le_one_add_of_isMonochromaticRect_rows
    [Fintype m] [Fintype n] [Zero R] [One R] [NeZero (1 : R)]
    {M : Matrix m n R} (hM : M.IsZeroOne) {A : Set m} {B : Set n}
    [Fintype A] [Fintype (Aᶜ : Set m)] [Fintype (Bᶜ : Set n)]
    (hmono : M.IsMonochromaticRect A B) :
    M.binaryRank ≤ 1 +
      (M.submatrix ((↑) : A → m) ((↑) : (Bᶜ : Set n) → n)).binaryRank +
      (M.submatrix ((↑) : (Aᶜ : Set m) → m) (id : n → n)).binaryRank := by
  classical
  let M₁ := M.submatrix ((↑) : A → m) ((↑) : (Bᶜ : Set n) → n)
  let M₂ := M.submatrix ((↑) : (Aᶜ : Set m) → m) (id : n → n)
  set d₁ := M₁.binaryRank
  set d₂ := M₂.binaryRank
  obtain ⟨R₁, C₁, hP₁⟩ := exists_isOnesRectPartition_binaryRank M₁
  obtain ⟨R₂, C₂, hP₂⟩ := exists_isOnesRectPartition_binaryRank M₂
  have hzero_or_one : (∀ i ∈ A, ∀ j ∈ B, M i j = 0) ∨ (∀ i ∈ A, ∀ j ∈ B, M i j = 1) := by
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hA
        obtain ⟨j₀, hj₀⟩ := hB
        rcases hM i₀ j₀ with h0 | h1
        · exact Or.inl fun i hi j hj ↦ (hmono hi hi₀ hj hj₀).trans h0
        · exact Or.inr fun i hi j hj ↦ (hmono hi hi₀ hj hj₀).trans h1
      · rw [Set.not_nonempty_iff_eq_empty] at hB
        exact Or.inl fun i _ j hj ↦ False.elim (by rw [hB] at hj; exact hj)
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      exact Or.inl fun i hi _ _ ↦ False.elim (by rw [hA] at hi; exact hi)
  let h1 : Bool := decide (∀ i ∈ A, ∀ j ∈ B, M i j = 1)
  let e : Fin (1 + d₁ + d₂) ≃ Unit ⊕ (Fin d₁ ⊕ Fin d₂) :=
    (finCongr (by omega : 1 + d₁ + d₂ = 1 + (d₁ + d₂))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv finSumFinEquiv.symm))
  let R' : Fin (1 + d₁ + d₂) → Set m := fun l ↦ match e l with
    | Sum.inl () => if h1 then A else ∅
    | Sum.inr (Sum.inl k) => Subtype.val '' R₁ k
    | Sum.inr (Sum.inr k) => Subtype.val '' R₂ k
  let C' : Fin (1 + d₁ + d₂) → Set n := fun l ↦ match e l with
    | Sum.inl () => if h1 then B else ∅
    | Sum.inr (Sum.inl k) => Subtype.val '' C₁ k
    | Sum.inr (Sum.inr k) => C₂ k
  refine IsOnesRectPartition.binaryRank_le (A := R') (B := C')
    ((isOnesRectPartition_def _ _ _ _).mpr ⟨?_, ?_, ?_⟩)
  · intro l i j hi hj
    dsimp only [R', C'] at hi hj
    cases hl : e l with
    | inl u =>
      rw [hl] at hi hj
      by_cases h1t : h1 = true
      · simp only [h1t, ↓reduceIte] at hi hj
        exact (decide_eq_true_iff.mp h1t) i hi j hj
      · simp only [h1t, Bool.false_eq_true, ↓reduceIte, Set.mem_empty_iff_false] at hi
    | inr s =>
      rw [hl] at hi hj
      cases s with
      | inl k =>
        rcases hi with ⟨i', hi', rfl⟩
        rcases hj with ⟨j', hj', rfl⟩
        exact hP₁.apply_eq_one hi' hj'
      | inr k =>
        rcases hi with ⟨i', hi', rfl⟩
        exact hP₂.apply_eq_one hi' hj
  · intro l₁ l₂ i j hi₁ hj₁ hi₂ hj₂
    apply e.injective
    dsimp only [R', C'] at hi₁ hj₁ hi₂ hj₂
    have hinl_sub : ∀ {s}, e s = Sum.inl () → i ∈ (if h1 then A else ∅) ∧
        j ∈ (if h1 then B else ∅) → i ∈ A ∧ j ∈ B := fun _ hs ↦ by
      by_cases h1t : h1 = true
      · simpa [h1t] using hs
      · simp [h1t] at hs
    cases hl₁ : e l₁ with
    | inl u₁ =>
      rw [hl₁] at hi₁ hj₁
      obtain ⟨hiA, hjB⟩ := hinl_sub hl₁ ⟨hi₁, hj₁⟩
      cases hl₂ : e l₂ with
      | inl u₂ => rfl
      | inr s₂ =>
        rw [hl₂] at hi₂ hj₂
        cases s₂ with
        | inl k₂ => rcases hj₂ with ⟨j₂', _, rfl⟩; exact False.elim (j₂'.2 hjB)
        | inr k₂ => rcases hi₂ with ⟨i₂', _, rfl⟩; exact False.elim (i₂'.2 hiA)
    | inr s₁ =>
      rw [hl₁] at hi₁ hj₁
      cases hl₂ : e l₂ with
      | inl u₂ =>
        rw [hl₂] at hi₂ hj₂
        obtain ⟨hiA, hjB⟩ := hinl_sub hl₂ ⟨hi₂, hj₂⟩
        cases s₁ with
        | inl k₁ => rcases hj₁ with ⟨j₁', _, rfl⟩; exact False.elim (j₁'.2 hjB)
        | inr k₁ => rcases hi₁ with ⟨i₁', _, rfl⟩; exact False.elim (i₁'.2 hiA)
      | inr s₂ =>
        rw [hl₂] at hi₂ hj₂
        cases s₁ <;> cases s₂
        · rcases hi₁ with ⟨i₁', hi₁', rfl⟩; rcases hj₁ with ⟨j₁', hj₁', rfl⟩
          rcases hi₂ with ⟨i₂', hi₂', hi_eq⟩; rcases hj₂ with ⟨j₂', hj₂', hj_eq⟩
          obtain rfl : i₂' = i₁' := Subtype.ext hi_eq
          obtain rfl : j₂' = j₁' := Subtype.ext hj_eq
          exact congrArg (Sum.inr ∘ Sum.inl) (hP₁.eq_of_mem hi₁' hj₁' hi₂' hj₂')
        · rcases hi₁ with ⟨i₁', _, rfl⟩; rcases hi₂ with ⟨i₂', _, hi_eq⟩
          exact False.elim (i₂'.2 (hi_eq ▸ i₁'.2))
        · rcases hi₁ with ⟨i₁', _, rfl⟩; rcases hi₂ with ⟨i₂', _, hi_eq⟩
          exact False.elim (i₁'.2 (hi_eq.symm ▸ i₂'.2))
        · rcases hi₁ with ⟨i₁', hi₁', rfl⟩; rcases hi₂ with ⟨i₂', hi₂', hi_eq⟩
          obtain rfl : i₂' = i₁' := Subtype.ext hi_eq
          exact congrArg (Sum.inr ∘ Sum.inr) (hP₂.eq_of_mem hi₁' hj₁ hi₂' hj₂)
  · intro i j hij
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ B
      · have h1t : h1 = true := by
          refine decide_eq_true (hzero_or_one.resolve_left fun hz ↦ ?_)
          exact zero_ne_one ((hz i hi j hj).symm.trans hij)
        refine ⟨e.symm (Sum.inl ()), ?_, ?_⟩ <;> simp [R', C', h1t, hi, hj]
      · obtain ⟨k, hk₁, hk₂⟩ := hP₁.exists_mem (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) hij
        refine ⟨e.symm (Sum.inr (Sum.inl k)), ?_, ?_⟩
        · simp only [R', Equiv.apply_symm_apply]; exact ⟨⟨i, hi⟩, hk₁, rfl⟩
        · simp only [C', Equiv.apply_symm_apply]; exact ⟨⟨j, hj⟩, hk₂, rfl⟩
    · obtain ⟨k, hk₁, hk₂⟩ := hP₂.exists_mem (i := ⟨i, hi⟩) (j := j) hij
      refine ⟨e.symm (Sum.inr (Sum.inr k)), ?_, ?_⟩
      · simp only [R', Equiv.apply_symm_apply]; exact ⟨⟨i, hi⟩, hk₁, rfl⟩
      · simp only [C', Equiv.apply_symm_apply]; exact hk₂

/-- **Column-partition binary rank splitting**: symmetric column version of
`binaryRank_le_one_add_of_isMonochromaticRect_rows`. -/
theorem binaryRank_le_one_add_of_isMonochromaticRect_cols
    [Fintype m] [Fintype n] [Zero R] [One R] [NeZero (1 : R)]
    {M : Matrix m n R} (hM : M.IsZeroOne) {A : Set m} {B : Set n}
    [Fintype B] [Fintype (Aᶜ : Set m)] [Fintype (Bᶜ : Set n)]
    (hmono : M.IsMonochromaticRect A B) :
    M.binaryRank ≤ 1 +
      (M.submatrix ((↑) : (Aᶜ : Set m) → m) ((↑) : B → n)).binaryRank +
      (M.submatrix (id : m → m) ((↑) : (Bᶜ : Set n) → n)).binaryRank := by
  have hT := binaryRank_le_one_add_of_isMonochromaticRect_rows hM.transpose hmono.transpose
  rw [binaryRank_transpose] at hT
  have h1 : (Mᵀ.submatrix ((↑) : B → n) ((↑) : (Aᶜ : Set m) → m)).binaryRank =
      (M.submatrix ((↑) : (Aᶜ : Set m) → m) ((↑) : B → n)).binaryRank := by
    rw [← binaryRank_transpose]
    rfl
  have h2 : (Mᵀ.submatrix ((↑) : (Bᶜ : Set n) → n) (id : m → m)).binaryRank =
      (M.submatrix (id : m → m) ((↑) : (Bᶜ : Set n) → n)).binaryRank := by
    rw [← binaryRank_transpose]
    rfl
  rwa [h1, h2] at hT

end Splitting

/-! ### 3. Unconditional Low-Rank Bounds, Open Conjectures, and Protocol Bridge -/

section LowRankBounds

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K]

/-- Every `{0, 1}`-matrix of linear rank `0` over a field has binary rank `0`. -/
theorem IsZeroOne.binaryRank_eq_zero_of_rank_eq_zero {M : Matrix m n K}
    (_hM : M.IsZeroOne) (hr : M.rank = 0) : M.binaryRank = 0 := by
  rw [Matrix.eq_zero_of_rank_eq_zero hr, binaryRank_zero]

/-- Every `{0, 1}`-matrix of linear rank `1` over a field has binary rank `1`. -/
theorem IsZeroOne.binaryRank_eq_one_of_rank_eq_one {M : Matrix m n K}
    (hM : M.IsZeroOne) (hr : M.rank = 1) : M.binaryRank = 1 := by
  have hlb : 1 ≤ M.binaryRank := hr ▸ hM.rank_le_binaryRank
  obtain ⟨A, B, _, _, hP⟩ := isPrimitiveRect_iff.mp (hM.isPrimitiveRect_of_rank_eq_one hr)
  have hub : M.binaryRank ≤ 1 := (binaryRank_le_iff_exists_isOnesRectPartition M 1).mpr
    ⟨fun _ ↦ A, fun _ ↦ B, (isOnesRectPartition_def _ _ _ _).mpr
      ⟨fun _ i j hi hj ↦ by rw [hP, rectMatrix_apply_of_mem hi hj],
       fun l₁ l₂ _ _ _ _ _ _ ↦ Subsingleton.elim l₁ l₂,
       fun i j hij ↦ by
        rw [hP] at hij
        by_contra hnot
        have h0 : rectMatrix (R := K) A B i j = 0 :=
          rectMatrix_apply_of_not_mem fun h ↦ hnot ⟨0, h.1, h.2⟩
        exact one_ne_zero (hij.symm.trans h0)⟩⟩
  omega

/-- Every `{0, 1}`-matrix of linear rank at most `1` over a field contains a monochromatic
subrectangle of density at least `1 / 4` (in fact at least `1 / 3`). -/
theorem IsZeroOne.exists_isMonochromaticRect_of_rank_le_one {M : Matrix m n K}
    (hM : M.IsZeroOne) (hr : M.rank ≤ 1) :
    ∃ (A : Finset m) (B : Finset n), M.IsMonochromaticRect (A : Set m) (B : Set n) ∧
      (Fintype.card m : ℝ) * (Fintype.card n : ℝ) / 4 ≤ (A.card : ℝ) * (B.card : ℝ) := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with hr0 | hr1
  · have hM0 : M = 0 := Matrix.eq_zero_of_rank_eq_zero hr0
    refine ⟨Finset.univ, Finset.univ, fun _ _ _ _ _ _ _ _ ↦ by simp [hM0], ?_⟩
    simp only [Finset.card_univ]
    have hm0 : (0 : ℝ) ≤ (Fintype.card m : ℝ) := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
    nlinarith
  · obtain ⟨A₀, B₀, _, _, hP⟩ := isPrimitiveRect_iff.mp (hM.isPrimitiveRect_of_rank_eq_one hr1)
    let A : Finset m := Finset.univ.filter fun i ↦ i ∈ A₀
    let B : Finset n := Finset.univ.filter fun j ↦ j ∈ B₀
    have hA_coe : (A : Set m) = A₀ := by ext i; simp [A]
    have hB_coe : (B : Set n) = B₀ := by ext j; simp [B]
    have hmono₁ : M.IsMonochromaticRect (A : Set m) (B : Set n) := by
      rw [hA_coe, hB_coe, hP]
      exact isMonochromaticRect_of_forall_eq (c := 1) fun i hi j hj ↦ rectMatrix_apply_of_mem hi hj
    have hmono₂ : M.IsMonochromaticRect (A : Set m) ((Bᶜ : Finset n) : Set n) := by
      rw [hA_coe, hP]
      refine isMonochromaticRect_of_forall_eq (c := 0) fun i _ j hj ↦ ?_
      have hjB : j ∉ B₀ := fun h ↦ by simp [B, h] at hj
      exact rectMatrix_apply_of_not_mem fun h ↦ hjB h.2
    have hmono₃ : M.IsMonochromaticRect ((Aᶜ : Finset m) : Set m) (Set.univ : Set n) := by
      rw [hP]
      refine isMonochromaticRect_of_forall_eq (c := 0) fun i hi j _ ↦ ?_
      have hiA : i ∉ A₀ := fun h ↦ by simp [A, h] at hi
      exact rectMatrix_apply_of_not_mem fun h ↦ hiA h.1
    have hsum : A.card * B.card + A.card * Bᶜ.card + Aᶜ.card * Fintype.card n =
        Fintype.card m * Fintype.card n := by
      have hB : B.card + Bᶜ.card = Fintype.card n := Finset.card_add_card_compl B
      have hA : A.card + Aᶜ.card = Fintype.card m := Finset.card_add_card_compl A
      nlinarith
    have hsum_real : (A.card : ℝ) * B.card + A.card * Bᶜ.card + Aᶜ.card * Fintype.card n =
        Fintype.card m * Fintype.card n := by exact_mod_cast hsum
    have hcase : (Fintype.card m : ℝ) * Fintype.card n / 4 ≤ (A.card : ℝ) * B.card ∨
        (Fintype.card m : ℝ) * Fintype.card n / 4 ≤ (A.card : ℝ) * Bᶜ.card ∨
        (Fintype.card m : ℝ) * Fintype.card n / 4 ≤ (Aᶜ.card : ℝ) * Fintype.card n := by
      have hmn0 : 0 ≤ (Fintype.card m : ℝ) * Fintype.card n := by positivity
      by_contra! hlt
      linarith
    rcases hcase with h1 | h2 | h3
    · exact ⟨A, B, hmono₁, h1⟩
    · exact ⟨A, Bᶜ, hmono₂, h2⟩
    · exact ⟨Aᶜ, Finset.univ, by simpa only [Finset.coe_univ] using hmono₃, by simpa using h3⟩

end LowRankBounds

section Conjectures

/-- **Lovász--Saks Log-Rank Conjecture** (matrix-partition formulation): there exist absolute
constants `C, c > 0` such that every `{0, 1}`-matrix `M : Matrix (Fin m) (Fin n) ℝ` satisfies
`M.binaryRank ≤ 2 ^ (C * (log₂ max(rank M, 2)) ^ c)`. -/
def LogRankConjecture : Prop :=
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
    M.IsZeroOne →
      (M.binaryRank : ℝ) ≤ (2 : ℝ) ^ (C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c)

/-- Definitional unfolding of `Matrix.LogRankConjecture`. -/
theorem logRankConjecture_def :
    LogRankConjecture =
      (∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        M.IsZeroOne →
          (M.binaryRank : ℝ) ≤ (2 : ℝ) ^ (C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c)) := by rfl

/-- Logical equivalence unfolding `Matrix.LogRankConjecture`. -/
@[simp]
theorem logRankConjecture_iff :
    LogRankConjecture ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        M.IsZeroOne →
          (M.binaryRank : ℝ) ≤ (2 : ℝ) ^ (C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) := Iff.rfl

private lemma one_le_logb_two_max_two (k : ℕ) : (1 : ℝ) ≤ Real.logb 2 (max k 2 : ℝ) := by
  have h2 : (2 : ℝ) ≤ (max k 2 : ℝ) := by exact_mod_cast le_max_right k 2
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (max k 2 : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

/-- Logarithmic formulation of `Matrix.LogRankConjecture`. -/
theorem logRankConjecture_iff_logb :
    LogRankConjecture ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        M.IsZeroOne →
          Real.logb 2 (max M.binaryRank 1 : ℝ) ≤ C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c := by
  constructor
  · rintro ⟨C, hC, c, hc, hmain⟩
    refine ⟨C, hC, c, hc, fun m n M hM ↦ ?_⟩
    have hpow := hmain m n M hM
    have hexp_nonneg : 0 ≤ C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c :=
      mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans (one_le_logb_two_max_two M.rank)) c)
    have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ (C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) :=
      Real.one_le_rpow (by norm_num) hexp_nonneg
    have hmax_le : (max M.binaryRank 1 : ℝ) ≤
        (2 : ℝ) ^ (C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) :=
      max_le hpow hone_le
    have hmax_pos : (0 : ℝ) < (max M.binaryRank 1 : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right M.binaryRank 1)
    calc Real.logb 2 (max M.binaryRank 1 : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c)) :=
          Real.logb_le_logb_of_le (by norm_num) hmax_pos hmax_le
      _ = C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
  · rintro ⟨C, hC, c, hc, hmain⟩
    refine ⟨C, hC, c, hc, fun m n M hM ↦ ?_⟩
    have hlog := hmain m n M hM
    have hmax_pos : (0 : ℝ) < (max M.binaryRank 1 : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right M.binaryRank 1)
    have hle_max : (M.binaryRank : ℝ) ≤ (max M.binaryRank 1 : ℝ) := by
      exact_mod_cast le_max_left M.binaryRank 1
    calc (M.binaryRank : ℝ)
        ≤ (max M.binaryRank 1 : ℝ) := hle_max
      _ = (2 : ℝ) ^ Real.logb 2 (max M.binaryRank 1 : ℝ) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hmax_pos).symm
      _ ≤ (2 : ℝ) ^ (C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog

private lemma rank_submatrix_equiv {m n m' n' K : Type*} [Fintype n] [Fintype n'] [Field K]
    (M : Matrix m n K) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (M.submatrix e₁ e₂).rank = M.rank := by
  change (Matrix.reindex e₁.symm e₂.symm M).rank = M.rank
  exact Matrix.rank_reindex e₁.symm e₂.symm M

/-- Arbitrary finite-index-type characterization of `Matrix.LogRankConjecture` across universes
`u` and `v`. -/
theorem logRankConjecture_iff_fintype.{u, v} :
    LogRankConjecture ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] (M : Matrix α β ℝ),
          M.IsZeroOne →
            (M.binaryRank : ℝ) ≤ (2 : ℝ) ^ (C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) := by
  constructor
  · rintro ⟨C, hC, c, hc, hmain⟩
    refine ⟨C, hC, c, hc, fun {α β} _ _ M hM ↦ ?_⟩
    let e₁ : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    let e₂ : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
    have hM' := hmain (Fintype.card α) (Fintype.card β) (M.submatrix e₁ e₂) (hM.submatrix e₁ e₂)
    simpa [binaryRank_submatrix_equiv, rank_submatrix_equiv] using hM'
  · rintro ⟨C, hC, c, hc, hmain⟩
    refine ⟨C, hC, c, hc, fun m n M hM ↦ ?_⟩
    let e₁ : ULift.{u} (Fin m) ≃ Fin m := Equiv.ulift
    let e₂ : ULift.{v} (Fin n) ≃ Fin n := Equiv.ulift
    have hM' := hmain (M.submatrix e₁ e₂) (hM.submatrix e₁ e₂)
    simpa [binaryRank_submatrix_equiv, rank_submatrix_equiv] using hM'

/-- **Nisan--Wigderson Monochromatic Subrectangle Conjecture**: every `{0, 1}`-matrix `M` contains
a monochromatic subrectangle `A ×ˢ B` of density at least `2 ^ (-C * (log₂ max(rank M, 2)) ^ c)`.
-/
def NisanWigdersonConjecture : Prop :=
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
    M.IsZeroOne →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
        M.IsMonochromaticRect (A : Set (Fin m)) (B : Set (Fin n)) ∧
        (2 : ℝ) ^ (-C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) * ((m : ℝ) * (n : ℝ)) ≤
          (A.card : ℝ) * (B.card : ℝ)

/-- Definitional unfolding of `Matrix.NisanWigdersonConjecture`. -/
theorem nisanWigdersonConjecture_def :
    NisanWigdersonConjecture =
      (∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        M.IsZeroOne →
          ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
            M.IsMonochromaticRect (A : Set (Fin m)) (B : Set (Fin n)) ∧
            (2 : ℝ) ^ (-C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) * ((m : ℝ) * (n : ℝ)) ≤
              (A.card : ℝ) * (B.card : ℝ)) := by rfl

/-- Logical equivalence unfolding `Matrix.NisanWigdersonConjecture`. -/
@[simp]
theorem nisanWigdersonConjecture_iff :
    NisanWigdersonConjecture ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
        M.IsZeroOne →
          ∃ (A : Finset (Fin m)) (B : Finset (Fin n)),
            M.IsMonochromaticRect (A : Set (Fin m)) (B : Set (Fin n)) ∧
            (2 : ℝ) ^ (-C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) * ((m : ℝ) * (n : ℝ)) ≤
              (A.card : ℝ) * (B.card : ℝ) := Iff.rfl

/-- Arbitrary finite-index-type characterization of `Matrix.NisanWigdersonConjecture`. -/
theorem nisanWigdersonConjecture_iff_fintype.{u, v} :
    NisanWigdersonConjecture ↔
      ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
        ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] (M : Matrix α β ℝ),
          M.IsZeroOne →
            ∃ (A : Finset α) (B : Finset β),
              M.IsMonochromaticRect (A : Set α) (B : Set β) ∧
              (2 : ℝ) ^ (-C * (Real.logb 2 (max M.rank 2 : ℝ)) ^ c) *
                ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) ≤
                  (A.card : ℝ) * (B.card : ℝ) := by
  classical
  constructor
  · rintro ⟨C, hC, c, hc, hmain⟩
    refine ⟨C, hC, c, hc, fun {α β} _ _ M hM ↦ ?_⟩
    let e₁ : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    let e₂ : Fin (Fintype.card β) ≃ β := (Fintype.equivFin β).symm
    obtain ⟨A', B', hmono', hcard'⟩ :=
      hmain (Fintype.card α) (Fintype.card β) (M.submatrix e₁ e₂) (hM.submatrix e₁ e₂)
    refine ⟨A'.image e₁, B'.image e₂, ?_, ?_⟩
    · intro i₁ i₂ hi₁ hi₂ j₁ j₂ hj₁ hj₂
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi₁ hi₂ hj₁ hj₂
      obtain ⟨u₁, hu₁, rfl⟩ := hi₁; obtain ⟨u₂, hu₂, rfl⟩ := hi₂
      obtain ⟨v₁, hv₁, rfl⟩ := hj₁; obtain ⟨v₂, hv₂, rfl⟩ := hj₂
      exact hmono' hu₁ hu₂ hv₁ hv₂
    · rw [Finset.card_image_of_injective _ e₁.injective,
        Finset.card_image_of_injective _ e₂.injective]
      simpa [rank_submatrix_equiv] using hcard'
  · rintro ⟨C, hC, c, hc, hmain⟩
    refine ⟨C, hC, c, hc, fun m n M hM ↦ ?_⟩
    let e₁ : ULift.{u} (Fin m) ≃ Fin m := Equiv.ulift
    let e₂ : ULift.{v} (Fin n) ≃ Fin n := Equiv.ulift
    obtain ⟨A', B', hmono', hcard'⟩ := hmain (M.submatrix e₁ e₂) (hM.submatrix e₁ e₂)
    refine ⟨A'.image e₁, B'.image e₂, ?_, ?_⟩
    · intro i₁ i₂ hi₁ hi₂ j₁ j₂ hj₁ hj₂
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi₁ hi₂ hj₁ hj₂
      obtain ⟨u₁, hu₁, rfl⟩ := hi₁; obtain ⟨u₂, hu₂, rfl⟩ := hi₂
      obtain ⟨v₁, hv₁, rfl⟩ := hj₁; obtain ⟨v₂, hv₂, rfl⟩ := hj₂
      exact hmono' hu₁ hu₂ hv₁ hv₂
    · rw [Finset.card_image_of_injective _ e₁.injective,
        Finset.card_image_of_injective _ e₂.injective]
      simpa [rank_submatrix_equiv] using hcard'

end Conjectures

section ProtocolBridge

open CommunicationComplexity

/-- Any `c`-bit deterministic interactive protocol computing the `{0, 1}`-indicator of a matrix
`M` forces `M.binaryRank ≤ 2 ^ c`. -/
theorem binaryRank_le_two_pow_of_computes {X Y : Type*} [Fintype X] [Fintype Y] {c : ℕ}
    {P : InteractiveProtocol X Y Bool c} {M : Matrix X Y ℝ}
    (hP : P.Computes fun p : X × Y ↦ decide (M p.1 p.2 = 1)) :
    M.binaryRank ≤ 2 ^ c := by
  classical
  let e : Fin (2 ^ c) ≃ (Fin c → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine (binaryRank_le_iff_exists_isOnesRectPartition M (2 ^ c)).mpr
    ⟨fun l ↦ if P.out (e l) = true then Prod.fst '' P.transcriptFiber (e l) else ∅,
      fun l ↦ if P.out (e l) = true then Prod.snd '' P.transcriptFiber (e l) else ∅,
      (isOnesRectPartition_def _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro l i j hi hj
    split_ifs at hi hj with hout
    · have hmem : (i, j) ∈ P.transcriptFiber (e l) := by
        rw [(P.isCrossClosed_transcriptFiber (e l)).eq_prod_image]
        exact ⟨hi, hj⟩
      have hrun := P.run_eq_out_of_mem_transcriptFiber hmem
      rw [hP i j, hout, decide_eq_true_iff] at hrun
      exact hrun
    · exact False.elim hi
  · intro l₁ l₂ i j hi₁ hj₁ hi₂ hj₂
    split_ifs at hi₁ hj₁ with h₁
    · split_ifs at hi₂ hj₂ with h₂
      · have hm₁ : (i, j) ∈ P.transcriptFiber (e l₁) := by
          rw [(P.isCrossClosed_transcriptFiber (e l₁)).eq_prod_image]
          exact ⟨hi₁, hj₁⟩
        have hm₂ : (i, j) ∈ P.transcriptFiber (e l₂) := by
          rw [(P.isCrossClosed_transcriptFiber (e l₂)).eq_prod_image]
          exact ⟨hi₂, hj₂⟩
        exact e.injective ((InteractiveProtocol.mem_transcriptFiber.mp hm₁).symm.trans
          (InteractiveProtocol.mem_transcriptFiber.mp hm₂))
      · exact False.elim hi₂
    · exact False.elim hi₁
  · intro i j hij
    let τ := P.transcript i j
    have hout : P.out τ = true := by
      have hrun : P.run i j = P.out τ := rfl
      rw [hP i j] at hrun
      simpa [hij] using hrun.symm
    have hm : (i, j) ∈ P.transcriptFiber τ := rfl
    rw [(P.isCrossClosed_transcriptFiber τ).eq_prod_image] at hm
    refine ⟨e.symm τ, ?_, ?_⟩ <;> simp [hout, hm.1, hm.2]

/-- Real-valued interactive protocol bridge combining `binaryRank_le_two_pow_of_computes` with
the Mehlhorn--Schmidt protocol rank bound `InteractiveProtocol.rank_le_two_pow_of_computes`. -/
theorem rank_and_binaryRank_le_two_pow_of_computes {X Y : Type*} [Fintype X] [Fintype Y] {c : ℕ}
    {P : InteractiveProtocol X Y ℝ c} {M : Matrix X Y ℝ}
    (hP : P.Computes (Function.uncurry M)) :
    M.rank ≤ 2 ^ c ∧ M.binaryRank ≤ 2 ^ c := by
  classical
  refine ⟨?_, ?_⟩
  · have hr := P.rank_le_two_pow_of_computes hP
    exact hr
  · let P' : InteractiveProtocol X Y Bool c :=
      { P with out := fun τ ↦ decide (P.out τ = 1) }
    refine binaryRank_le_two_pow_of_computes (P := P') fun x y ↦ ?_
    have hpt : ∀ m (hm : m ≤ c), P'.partialTranscript x y m hm = P.partialTranscript x y m hm := by
      intro m hm
      induction m with
      | zero => ext i; exact Fin.elim0 i
      | succ m ih =>
        ext i
        by_cases hi : i.1 < m
        · rw [P'.partialTranscript_succ_lt x y m hm hi, P.partialTranscript_succ_lt x y m hm hi,
            ih (Nat.le_of_lt hm)]
        · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.2 hi)
          rw [hi_eq, P'.partialTranscript_succ_self x y m hm,
            P.partialTranscript_succ_self x y m hm, ih (Nat.le_of_lt hm)]
          rfl
    have hrun : P'.run x y = decide (P.run x y = 1) := by
      change P'.out (P'.transcript x y) = decide (P.out (P.transcript x y) = 1)
      rw [P'.transcript_eq, P.transcript_eq, hpt c le_rfl]
    rw [hrun, hP x y]
    rfl


end ProtocolBridge

end Matrix
