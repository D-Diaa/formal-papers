module

public import PaperLib.LinearAlgebra.Matrix.CoreEP.CoreNilpotentMatrix
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.RingTheory.GeneralizedInverse.WeightedInverse
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rectangular Matrix Inverses Along $G$ and Ordered Unitary SVD

This module develops the theory of the rectangular matrix inverse along a prescribed matrix `G`
(Mary's inverse along an element extended to rectangular matrices) together with ordered
rectangular unitary singular value decompositions, inside `namespace Matrix`:

1. **Ordered rectangular unitary SVD**: lifts
   `LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp` from
   `TauCeti.Analysis.InnerProductSpace.SingularValues` to rectangular matrices
   `A : Matrix (Fin m) (Fin n) 𝕜` over `[RCLike 𝕜]` (`Matrix.exists_rect_unitary_svd`), together
   with the rank-partitioned block form `Matrix.exists_rect_unitary_svd_blocks` decomposing `A` at
   `r = A.rank` via `fromBlocks S₁ 0 0 0` with `S₁` diagonal, positive, and invertible.
2. **Rectangular matrix inverse along `G`**: defines `Matrix.IsInverseAlong`,
   `Matrix.IsInvertibleAlong`, and the chosen witness `Matrix.inverseAlong` (defaulting to `0`
   when non-invertible) over arbitrary semirings, establishing outer-inverse absorption,
   unconditional uniqueness, conjugate-transpose range equivalence, coincidence with the
   unit-weight $(G, G)$-inverse `IsWeightedBCInverse A 1 1 G G X` in the square case, zero
   guards, and compatibility with `transpose`, `conjTranspose`, and `Matrix.reindex`.
3. **Algebraic and analytic characterizations**:
   - Full-rank factorization (`Matrix.isInvertibleAlong_iff_of_full_rank`,
     `Matrix.inverseAlong_eq_of_full_rank`): when `G = M * N` is a full-rank factorization over a
     field `K`, `A` is invertible along `G` iff `N * A * M` is invertible, in which case
     `inverseAlong A G = M * (N * A * M)⁻¹ * N`.
   - Moore–Penrose formula (`Matrix.inverseAlong_eq_mul_pinv_mul`): over any star-ordered field,
     if `IsInvertibleAlong A G`, then `inverseAlong A G = G * (G * A * G).pinv * G`.
   - Block unitary / SVD characterization (`Matrix.isInvertibleAlong_iff_of_svd_blocks`,
     `Matrix.inverseAlong_eq_of_svd_blocks`): when
     `G = U * (fromBlocks S₁ 0 0 0).reindex eₙ eₘ * Vᴴ` with unitary `U, V` and invertible `S₁`,
     invertibility along `G` reduces to invertibility of the leading `r × r` block `X₁` of
     `(Vᴴ * A * U).reindex eₘ.symm eₙ.symm`, with inverse along `G` given by
     `U * (fromBlocks X₁⁻¹ 0 0 0).reindex eₙ eₘ * Vᴴ`.
4. **Concrete `Fin 2 × Fin 3` witnesses**: non-vacuity and sharpness examples over `ℝ` exhibiting
   both an invertible-along rectangular pair (distinguishing `inverseAlong A G` from `A.pinv` and
   from inner inverses) and a non-invertible-along pair with `A ≠ 0`, `G ≠ 0`, `A * G ≠ 0`, and
   `G * A ≠ 0`.

## Main declarations

- `Matrix.exists_rect_unitary_svd`, `Matrix.exists_rect_unitary_svd_blocks`.
- `Matrix.IsInverseAlong`, `Matrix.isInverseAlong_def`, `Matrix.isInverseAlong_iff`,
  `Matrix.isInverseAlong_iff_conjTranspose`, `Matrix.isInverseAlong_iff_isWeightedBCInverse`.
- `Matrix.IsInvertibleAlong`, `Matrix.isInvertibleAlong_def`, `Matrix.isInvertibleAlong_iff`,
  `Matrix.inverseAlong`, `Matrix.inverseAlong_def`,
  `Matrix.IsInvertibleAlong.isInverseAlong_inverseAlong`, `Matrix.IsInverseAlong.unique`,
  `Matrix.IsInverseAlong.eq_inverseAlong`.
- `Matrix.IsInverseAlong.transpose`, `Matrix.IsInverseAlong.conjTranspose`,
  `Matrix.IsInverseAlong.reindex`, `Matrix.inverseAlong_transpose`,
  `Matrix.inverseAlong_conjTranspose`, `Matrix.inverseAlong_reindex`.
- `Matrix.isInvertibleAlong_iff_of_full_rank`, `Matrix.isInverseAlong_of_full_rank`,
  `Matrix.inverseAlong_eq_of_full_rank`, `Matrix.isInvertibleAlong_iff_rank_mul_mul_eq`,
  `Matrix.inverseAlong_eq_mul_pinv_mul`, `Matrix.isInvertibleAlong_iff_of_svd_blocks`,
  `Matrix.isInverseAlong_of_svd_blocks`, `Matrix.inverseAlong_eq_of_svd_blocks`.
- `Matrix.exists_isInverseAlong_fin_two_three`, `Matrix.exists_not_isInvertibleAlong_fin_two_three`.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### 1. Ordered Rectangular Unitary SVD -/

section OrderedRectSVD

/-- **Ordered rectangular unitary singular value decomposition**: every matrix
`A : Matrix (Fin m) (Fin n) 𝕜` over `[RCLike 𝕜]` admits unitary matrices
`U ∈ unitaryGroup (Fin m) 𝕜` and `V ∈ unitaryGroup (Fin n) 𝕜` and a nonincreasing nonnegative
sequence `σ : ℕ → ℝ` whose nonzero indices are precisely `{i | i < A.rank}` such that
`A = U * Matrix.of (fun i j ↦ if (i : ℕ) = (j : ℕ) then (σ i : 𝕜) else 0) * Vᴴ`. -/
theorem exists_rect_unitary_svd {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ U ∈ unitaryGroup (Fin m) 𝕜, ∃ V ∈ unitaryGroup (Fin n) 𝕜, ∃ σ : ℕ → ℝ,
      Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧ (∀ i, σ i ≠ 0 ↔ i < A.rank) ∧
      A = U * Matrix.of (fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) = (j : ℕ) then (σ i : 𝕜) else 0) * Vᴴ := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let f := EuclideanSpace.basisFun (Fin m) 𝕜
  let T := toEuclideanLin A
  obtain ⟨U₀, V₀, hT⟩ := T.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  have hcU : (U₀ : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) =
      U₀.toLinearEquiv.toLinearMap := by
    ext x; rfl
  have hcV : (V₀ : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      V₀.toLinearEquiv.toLinearMap := by
    ext x; rfl
  rw [hcU, hcV] at hT
  let U : Matrix (Fin m) (Fin m) 𝕜 := U₀.toMatrix f.toBasis f.toBasis
  let W : Matrix (Fin n) (Fin n) 𝕜 := V₀.toMatrix e.toBasis e.toBasis
  have hU : U ∈ unitaryGroup (Fin m) 𝕜 := U₀.toMatrix_mem_unitaryGroup f f
  have hW : W ∈ unitaryGroup (Fin n) 𝕜 := V₀.toMatrix_mem_unitaryGroup e e
  refine ⟨U, hU, Wᴴ, Unitary.star_mem hW, fun i ↦ T.singularValues i,
    T.singularValues_antitone, T.singularValues_nonneg, fun i ↦ ?_, ?_⟩
  · rw [ne_eq, T.singularValues_eq_zero_iff_le_finrank_range, not_le,
      ← rank_eq_finrank_range_toEuclideanLin]
  · have hD : (Matrix.of fun (j : Fin m) (i : Fin n) ↦
        if (j : ℕ) = (i : ℕ) then (T.singularValues i : 𝕜) else 0) =
        Matrix.of fun (j : Fin m) (i : Fin n) ↦
          if (j : ℕ) = (i : ℕ) then (T.singularValues j : 𝕜) else 0 := by
      ext j i
      simp only [of_apply]
      split_ifs with hji
      · rw [hji]
      · rfl
    have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hT
    rw [hD] at hmat
    simpa only [T, e, f, U, W, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_toLin, conjTranspose_conjTranspose, Matrix.mul_assoc] using hmat

/-- **Block-diagonal ordered rectangular unitary SVD**: every matrix `A : Matrix (Fin m) (Fin n) 𝕜`
over `[RCLike 𝕜]` with `r = A.rank` factors as `A = U * (fromBlocks S₁ 0 0 0).reindex eₘ eₙ * Vᴴ`
where `U ∈ unitaryGroup (Fin m) 𝕜`, `V ∈ unitaryGroup (Fin n) 𝕜`,
`eₘ : Fin r ⊕ Fin (m - r) ≃ Fin m`, `eₙ : Fin r ⊕ Fin (n - r) ≃ Fin n`, and
`S₁ : Matrix (Fin r) (Fin r) 𝕜` is diagonal, invertible (`IsUnit S₁`), and has strictly positive
real diagonal entries. -/
theorem exists_rect_unitary_svd_blocks {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    let r := A.rank
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜)
      (eₘ : Fin r ⊕ Fin (m - r) ≃ Fin m) (eₙ : Fin r ⊕ Fin (n - r) ≃ Fin n)
      (S₁ : Matrix (Fin r) (Fin r) 𝕜),
      U ∈ unitaryGroup (Fin m) 𝕜 ∧ V ∈ unitaryGroup (Fin n) 𝕜 ∧
      S₁.IsDiag ∧ IsUnit S₁ ∧ (∀ i : Fin r, 0 < S₁ i i) ∧
      A = U * (fromBlocks S₁ 0 0 0).reindex eₘ eₙ * Vᴴ := by
  intro r
  obtain ⟨U, hU, V, hV, σ, _, hσ_nonneg, hσ_nz, hA⟩ := exists_rect_unitary_svd A
  have hrm : r ≤ m := by simpa only [Fintype.card_fin] using A.rank_le_card_height
  have hrn : r ≤ n := by simpa only [Fintype.card_fin] using A.rank_le_card_width
  let eₘ : Fin r ⊕ Fin (m - r) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrm))
  let eₙ : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrn))
  let S₁ : Matrix (Fin r) (Fin r) 𝕜 := diagonal fun i : Fin r ↦ (σ i : 𝕜)
  have hS₁_pos_real : ∀ i : Fin r, 0 < σ i := fun i ↦
    lt_of_le_of_ne (hσ_nonneg i) ((hσ_nz i).mpr i.isLt).symm
  have hS₁_diag : S₁.IsDiag := isDiag_diagonal _
  have hS₁_pos : ∀ i : Fin r, 0 < S₁ i i := fun i ↦ by
    have hpos : (0 : 𝕜) < (σ i : 𝕜) := RCLike.ofReal_pos.mpr (hS₁_pos_real i)
    simpa [S₁] using hpos
  have hS₁_unit : IsUnit S₁ :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ isUnit_iff_ne_zero.mpr (by
      simpa [S₁] using (hS₁_pos i).ne'))
  have hSig : Matrix.of (fun (i : Fin m) (j : Fin n) ↦
      if (i : ℕ) = (j : ℕ) then (σ i : 𝕜) else 0) =
      (fromBlocks S₁ 0 0 0).reindex eₘ eₙ := by
    have heₘ_inl : ∀ i : Fin r, (eₘ (Sum.inl i) : ℕ) = i := fun i ↦ by simp [eₘ]
    have heₘ_inr : ∀ i : Fin (m - r), (eₘ (Sum.inr i) : ℕ) = r + i := fun i ↦ by simp [eₘ]
    have heₙ_inl : ∀ j : Fin r, (eₙ (Sum.inl j) : ℕ) = j := fun j ↦ by simp [eₙ]
    have heₙ_inr : ∀ j : Fin (n - r), (eₙ (Sum.inr j) : ℕ) = r + j := fun j ↦ by simp [eₙ]
    ext a b
    rw [of_apply, reindex_apply, submatrix_apply]
    obtain ⟨p, rfl⟩ := eₘ.surjective a
    obtain ⟨q, rfl⟩ := eₙ.surjective b
    simp only [Equiv.symm_apply_apply]
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        simp only [fromBlocks_apply₁₁, S₁, diagonal_apply, heₘ_inl, heₙ_inl]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (Fin.ext h1) h2
        · exact absurd (congrArg Fin.val h2) h1
        · rfl
      | inr j =>
        simp only [fromBlocks_apply₁₂, heₘ_inl, heₙ_inr]
        change _ = (0 : 𝕜)
        rw [ite_eq_right_iff]
        exact fun h ↦ absurd h (by omega)
    | inr i =>
      cases q with
      | inl j =>
        simp only [fromBlocks_apply₂₁, heₘ_inr, heₙ_inl]
        change _ = (0 : 𝕜)
        rw [ite_eq_right_iff]
        exact fun h ↦ absurd h (by omega)
      | inr j =>
        simp only [fromBlocks_apply₂₂, heₘ_inr, heₙ_inr]
        change _ = (0 : 𝕜)
        rw [ite_eq_right_iff]
        intro _
        have h0 : σ (r + i) = 0 := not_not.mp (mt (hσ_nz (r + i)).mp (by omega))
        simp [h0]
  exact ⟨U, V, eₘ, eₙ, S₁, hU, hV, hS₁_diag, hS₁_unit, hS₁_pos, hSig ▸ hA⟩

end OrderedRectSVD

/-! ### 2. Rectangular Matrix Inverse Along `G` -/

section InverseAlongDefs

variable {m n R : Type*} [Fintype m] [Fintype n] [Semiring R]

/-- Over a semiring `R`, a matrix `X : Matrix n m R` is an *inverse of `A : Matrix m n R` along
`G : Matrix n m R`* if `X * A * G = G`, `G * A * X = G`, `X = G * U` for some `U : Matrix m m R`,
and `X = V * G` for some `V : Matrix n n R`. -/
def IsInverseAlong (A : Matrix m n R) (G X : Matrix n m R) : Prop :=
  X * A * G = G ∧ G * A * X = G ∧ (∃ U : Matrix m m R, X = G * U) ∧
    (∃ V : Matrix n n R, X = V * G)

/-- Definitional unfolding of `Matrix.IsInverseAlong`. -/
theorem isInverseAlong_def (A : Matrix m n R) (G X : Matrix n m R) :
    IsInverseAlong A G X ↔
      X * A * G = G ∧ G * A * X = G ∧ (∃ U : Matrix m m R, X = G * U) ∧
        (∃ V : Matrix n n R, X = V * G) :=
  Iff.rfl

/-- Characterization of `Matrix.IsInverseAlong A G X` by its four defining equations. -/
theorem isInverseAlong_iff {A : Matrix m n R} {G X : Matrix n m R} :
    IsInverseAlong A G X ↔
      X * A * G = G ∧ G * A * X = G ∧ (∃ U : Matrix m m R, X = G * U) ∧
        (∃ V : Matrix n n R, X = V * G) :=
  Iff.rfl

/-- Left absorption equation `X * A * G = G` for `Matrix.IsInverseAlong`. -/
theorem IsInverseAlong.mul_mul_left {A : Matrix m n R} {G X : Matrix n m R}
    (h : IsInverseAlong A G X) : X * A * G = G :=
  h.1

/-- Right absorption equation `G * A * X = G` for `Matrix.IsInverseAlong`. -/
theorem IsInverseAlong.mul_mul_right {A : Matrix m n R} {G X : Matrix n m R}
    (h : IsInverseAlong A G X) : G * A * X = G :=
  h.2.1

/-- Column-space inclusion witness `∃ U : Matrix m m R, X = G * U` for `Matrix.IsInverseAlong`. -/
theorem IsInverseAlong.exists_eq_mul {A : Matrix m n R} {G X : Matrix n m R}
    (h : IsInverseAlong A G X) : ∃ U : Matrix m m R, X = G * U :=
  h.2.2.1

/-- Row-space inclusion witness `∃ V : Matrix n n R, X = V * G` for `Matrix.IsInverseAlong`. -/
theorem IsInverseAlong.exists_mul_eq {A : Matrix m n R} {G X : Matrix n m R}
    (h : IsInverseAlong A G X) : ∃ V : Matrix n n R, X = V * G :=
  h.2.2.2

/-- Every inverse `X` of `A` along `G` satisfies the outer-inverse identity `X * A * X = X`. -/
theorem IsInverseAlong.mul_self {A : Matrix m n R} {G X : Matrix n m R}
    (h : IsInverseAlong A G X) : X * A * X = X := by
  rcases h.exists_eq_mul with ⟨U, hU⟩
  calc X * A * X = X * A * (G * U) := by rw [hU]
    _ = (X * A * G) * U := by simp only [Matrix.mul_assoc]
    _ = G * U := by rw [h.mul_mul_left]
    _ = X := hU.symm

/-- Conjugate-transpose formulation of `Matrix.IsInverseAlong` over a star-semiring: the row-space
condition `∃ V, X = V * G` is equivalent to `∃ V, Xᴴ = Gᴴ * V`. -/
theorem isInverseAlong_iff_conjTranspose [StarRing R] {A : Matrix m n R} {G X : Matrix n m R} :
    IsInverseAlong A G X ↔
      X * A * G = G ∧ G * A * X = G ∧ (∃ U : Matrix m m R, X = G * U) ∧
        (∃ V : Matrix n n R, Xᴴ = Gᴴ * V) := by
  rw [isInverseAlong_iff]
  refine and_congr_right' (and_congr_right' (and_congr_right' ⟨?_, ?_⟩))
  · rintro ⟨V, rfl⟩
    exact ⟨Vᴴ, by rw [conjTranspose_mul]⟩
  · rintro ⟨V, hV⟩
    refine ⟨Vᴴ, ?_⟩
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose hV

/-- For square matrices, `Matrix.IsInverseAlong A G X` coincides with the unit-weight
`(G, G)`-inverse `IsWeightedBCInverse A 1 1 G G X`. -/
theorem isInverseAlong_iff_isWeightedBCInverse [DecidableEq n] {A G X : Matrix n n R} :
    IsInverseAlong A G X ↔ IsWeightedBCInverse A 1 1 G G X := by
  rw [isWeightedBCInverse_one_one_iff]
  constructor
  · intro h
    rcases h.exists_eq_mul with ⟨U, hU⟩
    rcases h.exists_mul_eq with ⟨V, hV⟩
    refine ⟨⟨U * A, ?_⟩, ⟨A * V, ?_⟩, h.mul_mul_left, h.mul_mul_right⟩
    · calc X = X * A * X := h.mul_self.symm
        _ = (G * U) * A * X := by rw [← hU]
        _ = G * (U * A) * X := by simp only [Matrix.mul_assoc]
    · calc X = X * A * X := h.mul_self.symm
        _ = X * A * (V * G) := by rw [← hV]
        _ = X * (A * V) * G := by simp only [Matrix.mul_assoc]
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩, hXAG, hGAX⟩
    rw [isInverseAlong_iff]
    exact ⟨hXAG, hGAX, ⟨s * X, by simpa only [Matrix.mul_assoc] using hs⟩, ⟨X * t, ht⟩⟩

/-- Existence predicate for an inverse of `A : Matrix m n R` along `G : Matrix n m R`. -/
def IsInvertibleAlong (A : Matrix m n R) (G : Matrix n m R) : Prop :=
  ∃ X : Matrix n m R, IsInverseAlong A G X

/-- Definitional unfolding of `Matrix.IsInvertibleAlong`. -/
theorem isInvertibleAlong_def (A : Matrix m n R) (G : Matrix n m R) :
    IsInvertibleAlong A G ↔ ∃ X : Matrix n m R, IsInverseAlong A G X :=
  Iff.rfl

/-- Characterization of `Matrix.IsInvertibleAlong A G` as `∃ X, IsInverseAlong A G X`. -/
theorem isInvertibleAlong_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsInvertibleAlong A G ↔ ∃ X : Matrix n m R, IsInverseAlong A G X :=
  Iff.rfl

/-- Any witness for `IsInverseAlong A G X` establishes `IsInvertibleAlong A G`. -/
theorem IsInverseAlong.isInvertibleAlong {A : Matrix m n R} {G X : Matrix n m R}
    (h : IsInverseAlong A G X) : IsInvertibleAlong A G :=
  ⟨X, h⟩

/-- For square matrices, `Matrix.IsInvertibleAlong A G` coincides with
`HasWeightedBCInverse A 1 1 G G`. -/
theorem isInvertibleAlong_iff_hasWeightedBCInverse [DecidableEq n] {A G : Matrix n n R} :
    IsInvertibleAlong A G ↔ HasWeightedBCInverse A 1 1 G G := by
  simp only [isInvertibleAlong_iff, hasWeightedBCInverse_iff,
    isInverseAlong_iff_isWeightedBCInverse]

/-- The classically chosen *inverse of `A : Matrix m n R` along `G : Matrix n m R`* when
`IsInvertibleAlong A G` holds, and `0` otherwise. -/
noncomputable def inverseAlong (A : Matrix m n R) (G : Matrix n m R) : Matrix n m R := by
  classical exact
    if h : IsInvertibleAlong A G then Classical.choose (isInvertibleAlong_iff.mp h) else 0

/-- Definitional unfolding of `Matrix.inverseAlong`. -/
theorem inverseAlong_def (A : Matrix m n R) (G : Matrix n m R) :
    inverseAlong A G =
      (by classical exact
        if h : IsInvertibleAlong A G then Classical.choose (isInvertibleAlong_iff.mp h) else 0) :=
  by rfl

/-- When `IsInvertibleAlong A G` holds, `inverseAlong A G` satisfies `IsInverseAlong A G`. -/
theorem IsInvertibleAlong.isInverseAlong_inverseAlong {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInvertibleAlong A G) : IsInverseAlong A G (inverseAlong A G) := by
  classical
  rw [inverseAlong_def]
  split_ifs
  exact Classical.choose_spec (isInvertibleAlong_iff.mp h)

/-- When `¬ IsInvertibleAlong A G`, `inverseAlong A G` evaluates to the totalized default `0`. -/
theorem inverseAlong_eq_zero_of_not_isInvertibleAlong {A : Matrix m n R} {G : Matrix n m R}
    (h : ¬ IsInvertibleAlong A G) : inverseAlong A G = 0 := by
  classical
  rw [inverseAlong_def]
  split_ifs
  rfl

/-- Uniqueness of the rectangular matrix inverse along `G` over any semiring `R`. -/
theorem IsInverseAlong.unique {A : Matrix m n R} {G X₁ X₂ : Matrix n m R}
    (h₁ : IsInverseAlong A G X₁) (h₂ : IsInverseAlong A G X₂) : X₁ = X₂ := by
  rcases h₁.exists_mul_eq with ⟨V₁, hV₁⟩
  rcases h₂.exists_eq_mul with ⟨U₂, hU₂⟩
  calc X₁ = V₁ * G := hV₁
    _ = V₁ * (G * A * X₂) := by rw [h₂.mul_mul_right]
    _ = (V₁ * G) * A * X₂ := by simp only [Matrix.mul_assoc]
    _ = X₁ * A * X₂ := by rw [← hV₁]
    _ = X₁ * A * (G * U₂) := by rw [hU₂]
    _ = (X₁ * A * G) * U₂ := by simp only [Matrix.mul_assoc]
    _ = G * U₂ := by rw [h₁.mul_mul_left]
    _ = X₂ := hU₂.symm

/-- Any matrix satisfying `IsInverseAlong A G X` equals `inverseAlong A G`. -/
theorem IsInverseAlong.eq_inverseAlong {A : Matrix m n R} {G X : Matrix n m R}
    (h : IsInverseAlong A G X) : X = inverseAlong A G :=
  h.unique h.isInvertibleAlong.isInverseAlong_inverseAlong

/-- When `IsInvertibleAlong A G` holds, the witness is unique. -/
theorem IsInvertibleAlong.existsUnique {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInvertibleAlong A G) : ∃! X : Matrix n m R, IsInverseAlong A G X :=
  let ⟨X, hX⟩ := h
  ⟨X, hX, fun _ hX' ↦ hX'.unique hX⟩

/-- For square matrices, `inverseAlong A G` coincides unconditionally with
`weightedBCInverse A 1 1 G G`. -/
theorem inverseAlong_eq_weightedBCInverse [DecidableEq n] (A G : Matrix n n R) :
    inverseAlong A G = weightedBCInverse A 1 1 G G := by
  by_cases h : IsInvertibleAlong A G
  · exact (isInverseAlong_iff_isWeightedBCInverse.mp
      h.isInverseAlong_inverseAlong).eq_weightedBCInverse
  · have h' : ¬ HasWeightedBCInverse A 1 1 G G :=
      mt isInvertibleAlong_iff_hasWeightedBCInverse.mpr h
    rw [inverseAlong_eq_zero_of_not_isInvertibleAlong h,
      weightedBCInverse_eq_zero_of_not_hasWeightedBCInverse h']

end InverseAlongDefs

/-! ### Zero Guards and Structural Symmetries -/

section ZeroAndSymmetries

section ZeroGuards

variable {m n R : Type*} [Fintype m] [Fintype n] [Semiring R]

/-- `X` is an inverse of `A` along `0` if and only if `X = 0`. -/
@[grind =]
theorem isInverseAlong_zero_right {A : Matrix m n R} {X : Matrix n m R} :
    IsInverseAlong A 0 X ↔ X = 0 := by
  rw [isInverseAlong_iff]
  refine ⟨fun ⟨_, _, ⟨U, hU⟩, _⟩ ↦ ?_, ?_⟩
  · simpa only [Matrix.zero_mul] using hU
  · rintro rfl
    exact ⟨by simp, by simp, ⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- Every matrix `A : Matrix m n R` is invertible along `0`. -/
theorem isInvertibleAlong_zero_right (A : Matrix m n R) :
    IsInvertibleAlong A (0 : Matrix n m R) :=
  ⟨0, isInverseAlong_zero_right.mpr rfl⟩

/-- The inverse of any matrix `A` along `0` is `0`. -/
@[simp, grind =]
theorem inverseAlong_zero_right (A : Matrix m n R) :
    inverseAlong A (0 : Matrix n m R) = 0 :=
  (isInverseAlong_zero_right.mpr rfl).eq_inverseAlong.symm

/-- `X` is an inverse of `0` along `G` if and only if `G = 0 ∧ X = 0`. -/
@[grind =]
theorem isInverseAlong_zero_left {G X : Matrix n m R} :
    IsInverseAlong (0 : Matrix m n R) G X ↔ G = 0 ∧ X = 0 := by
  rw [isInverseAlong_iff]
  refine ⟨fun ⟨hX0G, _, ⟨U, hU⟩, _⟩ ↦ ?_, ?_⟩
  · have hG : G = 0 := by simpa only [Matrix.mul_zero, Matrix.zero_mul] using hX0G.symm
    exact ⟨hG, by simpa only [hG, Matrix.zero_mul] using hU⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by simp, by simp, ⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-- `0 : Matrix m n R` is invertible along `G` if and only if `G = 0`. -/
theorem isInvertibleAlong_zero_left {G : Matrix n m R} :
    IsInvertibleAlong (0 : Matrix m n R) G ↔ G = 0 := by
  refine ⟨fun ⟨_, h⟩ ↦ (isInverseAlong_zero_left.mp h).1, fun h ↦ ⟨0, ?_⟩⟩
  rw [isInverseAlong_zero_left]
  exact ⟨h, rfl⟩

/-- The inverse of `0 : Matrix m n R` along any `G` is `0`. -/
@[simp, grind =]
theorem inverseAlong_zero_left (G : Matrix n m R) :
    inverseAlong (0 : Matrix m n R) G = 0 := by
  by_cases hG : G = 0
  · subst hG; exact inverseAlong_zero_right 0
  · exact inverseAlong_eq_zero_of_not_isInvertibleAlong (mt isInvertibleAlong_zero_left.mp hG)

/-- If `G ≠ 0` and `G * A * G = 0`, then `A` is not invertible along `G`. -/
theorem not_isInvertibleAlong_of_mul_mul_eq_zero {A : Matrix m n R} {G : Matrix n m R}
    (hG : G ≠ 0) (hGAG : G * A * G = 0) : ¬ IsInvertibleAlong A G := by
  rintro ⟨X, hX⟩
  rcases hX.exists_eq_mul with ⟨U, rfl⟩
  apply hG
  calc G = G * A * (G * U) := hX.mul_mul_right.symm
    _ = (G * A * G) * U := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hGAG, Matrix.zero_mul]

end ZeroGuards

section TransposeSymmetry

variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]

/-- Over a commutative semiring `R`, transposition preserves `Matrix.IsInverseAlong`. -/
theorem IsInverseAlong.transpose {A : Matrix m n R} {G X : Matrix n m R}
    (h : IsInverseAlong A G X) : IsInverseAlong Aᵀ Gᵀ Xᵀ := by
  rw [isInverseAlong_iff]
  rcases h.exists_eq_mul with ⟨U, hU⟩
  rcases h.exists_mul_eq with ⟨V, hV⟩
  refine ⟨?_, ?_, ⟨Vᵀ, ?_⟩, ⟨Uᵀ, ?_⟩⟩
  · rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, h.mul_mul_right]
  · rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, h.mul_mul_left]
  · rw [← transpose_mul, ← hV]
  · rw [← transpose_mul, ← hU]

/-- Over a commutative semiring `R`, `Xᵀ` is an inverse of `Aᵀ` along `Gᵀ` if and only if `X`
is an inverse of `A` along `G`. -/
theorem isInverseAlong_transpose_iff {A : Matrix m n R} {G X : Matrix n m R} :
    IsInverseAlong Aᵀ Gᵀ Xᵀ ↔ IsInverseAlong A G X :=
  ⟨fun h ↦ by simpa only [transpose_transpose] using h.transpose, IsInverseAlong.transpose⟩

/-- Over a commutative semiring `R`, `Aᵀ` is invertible along `Gᵀ` if and only if `A` is
invertible along `G`. -/
theorem isInvertibleAlong_transpose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsInvertibleAlong Aᵀ Gᵀ ↔ IsInvertibleAlong A G := by
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨Xᵀ, isInverseAlong_transpose_iff.mp ?_⟩,
    fun ⟨X, hX⟩ ↦ ⟨Xᵀ, hX.transpose⟩⟩
  simpa only [transpose_transpose] using hX

/-- Over a commutative semiring `R`, transposition commutes with `Matrix.inverseAlong`. -/
@[simp, grind =]
theorem inverseAlong_transpose (A : Matrix m n R) (G : Matrix n m R) :
    inverseAlong Aᵀ Gᵀ = (inverseAlong A G)ᵀ := by
  by_cases h : IsInvertibleAlong A G
  · exact h.isInverseAlong_inverseAlong.transpose.eq_inverseAlong.symm
  · have h' : ¬ IsInvertibleAlong Aᵀ Gᵀ := mt isInvertibleAlong_transpose_iff.mp h
    rw [inverseAlong_eq_zero_of_not_isInvertibleAlong h',
      inverseAlong_eq_zero_of_not_isInvertibleAlong h, transpose_zero]

end TransposeSymmetry

section ConjTransposeSymmetry

variable {m n R : Type*} [Fintype m] [Fintype n] [Semiring R] [StarRing R]

/-- Over a star-semiring `R`, conjugate transposition preserves `Matrix.IsInverseAlong`. -/
theorem IsInverseAlong.conjTranspose {A : Matrix m n R} {G X : Matrix n m R}
    (h : IsInverseAlong A G X) : IsInverseAlong Aᴴ Gᴴ Xᴴ := by
  rw [isInverseAlong_iff]
  rcases h.exists_eq_mul with ⟨U, hU⟩
  rcases h.exists_mul_eq with ⟨V, hV⟩
  refine ⟨?_, ?_, ⟨Vᴴ, ?_⟩, ⟨Uᴴ, ?_⟩⟩
  · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc, h.mul_mul_right]
  · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc, h.mul_mul_left]
  · rw [← conjTranspose_mul, ← hV]
  · rw [← conjTranspose_mul, ← hU]

/-- Over a star-semiring `R`, `Xᴴ` is an inverse of `Aᴴ` along `Gᴴ` if and only if `X` is an
inverse of `A` along `G`. -/
theorem isInverseAlong_conjTranspose_iff {A : Matrix m n R} {G X : Matrix n m R} :
    IsInverseAlong Aᴴ Gᴴ Xᴴ ↔ IsInverseAlong A G X :=
  ⟨fun h ↦ by simpa only [conjTranspose_conjTranspose] using h.conjTranspose,
    IsInverseAlong.conjTranspose⟩

/-- Over a star-semiring `R`, `Aᴴ` is invertible along `Gᴴ` if and only if `A` is invertible
along `G`. -/
theorem isInvertibleAlong_conjTranspose_iff {A : Matrix m n R} {G : Matrix n m R} :
    IsInvertibleAlong Aᴴ Gᴴ ↔ IsInvertibleAlong A G := by
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨Xᴴ, isInverseAlong_conjTranspose_iff.mp ?_⟩,
    fun ⟨X, hX⟩ ↦ ⟨Xᴴ, hX.conjTranspose⟩⟩
  simpa only [conjTranspose_conjTranspose] using hX

/-- Over a star-semiring `R`, conjugate transposition commutes with `Matrix.inverseAlong`. -/
@[simp, grind =]
theorem inverseAlong_conjTranspose (A : Matrix m n R) (G : Matrix n m R) :
    inverseAlong Aᴴ Gᴴ = (inverseAlong A G)ᴴ := by
  by_cases h : IsInvertibleAlong A G
  · exact h.isInverseAlong_inverseAlong.conjTranspose.eq_inverseAlong.symm
  · have h' : ¬ IsInvertibleAlong Aᴴ Gᴴ := mt isInvertibleAlong_conjTranspose_iff.mp h
    rw [inverseAlong_eq_zero_of_not_isInvertibleAlong h',
      inverseAlong_eq_zero_of_not_isInvertibleAlong h, conjTranspose_zero]

end ConjTransposeSymmetry

section ReindexSymmetry

variable {m n m' n' R : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [Semiring R]

private lemma reindex_reindex_symm {α a b c d : Type*} (e₁ : a ≃ c) (e₂ : b ≃ d)
    (M : Matrix a b α) : (M.reindex e₁ e₂).reindex e₁.symm e₂.symm = M := by
  ext i j
  simp [reindex_apply]

private lemma reindex_mul_reindex {a b c a' b' c' : Type*} [Fintype b] [Fintype b']
    (ea : a ≃ a') (eb : b ≃ b') (ec : c ≃ c') (M : Matrix a b R) (N : Matrix b c R) :
    M.reindex ea eb * N.reindex eb ec = (M * N).reindex ea ec := by
  simpa only [reindex_apply] using submatrix_mul_equiv M N ea.symm eb.symm ec.symm

/-- Reindexing along equivalences `eₘ : m ≃ m'` and `eₙ : n ≃ n'` preserves
`Matrix.IsInverseAlong`. -/
theorem IsInverseAlong.reindex (eₘ : m ≃ m') (eₙ : n ≃ n')
    {A : Matrix m n R} {G X : Matrix n m R} (h : IsInverseAlong A G X) :
    IsInverseAlong (A.reindex eₘ eₙ) (G.reindex eₙ eₘ) (X.reindex eₙ eₘ) := by
  rw [isInverseAlong_iff]
  rcases h.exists_eq_mul with ⟨U, hU⟩
  rcases h.exists_mul_eq with ⟨V, hV⟩
  refine ⟨?_, ?_, ⟨U.reindex eₘ eₘ, ?_⟩, ⟨V.reindex eₙ eₙ, ?_⟩⟩
  · rw [reindex_mul_reindex, reindex_mul_reindex, h.mul_mul_left]
  · rw [reindex_mul_reindex, reindex_mul_reindex, h.mul_mul_right]
  · rw [reindex_mul_reindex, hU]
  · rw [reindex_mul_reindex, hV]

/-- Reindexing along `eₘ : m ≃ m'` and `eₙ : n ≃ n'` preserves and reflects
`Matrix.IsInverseAlong`. -/
theorem isInverseAlong_reindex_iff (eₘ : m ≃ m') (eₙ : n ≃ n')
    {A : Matrix m n R} {G X : Matrix n m R} :
    IsInverseAlong (A.reindex eₘ eₙ) (G.reindex eₙ eₘ) (X.reindex eₙ eₘ) ↔
      IsInverseAlong A G X := by
  refine ⟨fun h ↦ ?_, IsInverseAlong.reindex eₘ eₙ⟩
  have h' := h.reindex eₘ.symm eₙ.symm
  simpa only [reindex_reindex_symm] using h'

/-- Reindexing preserves and reflects `Matrix.IsInvertibleAlong`. -/
theorem isInvertibleAlong_reindex_iff (eₘ : m ≃ m') (eₙ : n ≃ n')
    {A : Matrix m n R} {G : Matrix n m R} :
    IsInvertibleAlong (A.reindex eₘ eₙ) (G.reindex eₙ eₘ) ↔ IsInvertibleAlong A G := by
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨X.reindex eₙ.symm eₘ.symm, ?_⟩,
    fun ⟨X, hX⟩ ↦ ⟨X.reindex eₙ eₘ, hX.reindex eₘ eₙ⟩⟩
  have h' := hX.reindex eₘ.symm eₙ.symm
  simpa only [reindex_reindex_symm] using h'

/-- Reindexing commutes with `Matrix.inverseAlong`. -/
theorem inverseAlong_reindex (eₘ : m ≃ m') (eₙ : n ≃ n') (A : Matrix m n R) (G : Matrix n m R) :
    inverseAlong (A.reindex eₘ eₙ) (G.reindex eₙ eₘ) = (inverseAlong A G).reindex eₙ eₘ := by
  by_cases h : IsInvertibleAlong A G
  · exact (h.isInverseAlong_inverseAlong.reindex eₘ eₙ).eq_inverseAlong.symm
  · have h' : ¬ IsInvertibleAlong (A.reindex eₘ eₙ) (G.reindex eₙ eₘ) :=
      mt (isInvertibleAlong_reindex_iff eₘ eₙ).mp h
    rw [inverseAlong_eq_zero_of_not_isInvertibleAlong h',
      inverseAlong_eq_zero_of_not_isInvertibleAlong h]
    ext i j
    simp [reindex_apply]

end ReindexSymmetry

end ZeroAndSymmetries

/-! ### 3. Full-Rank Factorization, Moore–Penrose, and SVD Characterizations -/

section Characterizations

section FullRankFactorization

private lemma exists_mul_eq_one_of_rank_eq_card {K k m : Type*} [Field K]
    [Fintype k] [DecidableEq k] [Fintype m] {N : Matrix k m K}
    (hN : N.rank = Fintype.card k) : ∃ R : Matrix m k K, N * R = 1 := by
  have htop : LinearMap.range N.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← Matrix.rank, hN, Module.finrank_fintype_fun_eq_card])
  have hcol : ∀ j : k, ∃ r : m → K, N *ᵥ r = Pi.single j (1 : K) := by
    intro j
    have hj : Pi.single j (1 : K) ∈ LinearMap.range N.mulVecLin := by
      rw [htop]; exact Submodule.mem_top
    simpa only [LinearMap.mem_range, mulVecLin_apply] using hj
  refine ⟨Matrix.of fun i j ↦ (hcol j).choose i, ?_⟩
  ext i j
  have h := congrFun (hcol j).choose_spec i
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [mulVec, dotProduct, Pi.single_apply] at h
  simpa only [of_apply, eq_comm] using h.symm

private lemma exists_eq_mul_one_of_rank_eq_card {K n k : Type*} [Field K]
    [Fintype n] [Fintype k] [DecidableEq k] {M : Matrix n k K}
    (hM : M.rank = Fintype.card k) : ∃ L : Matrix k n K, L * M = 1 := by
  have hMt : Mᵀ.rank = Fintype.card k := by rwa [rank_transpose]
  obtain ⟨R, hR⟩ := exists_mul_eq_one_of_rank_eq_card hMt
  refine ⟨Rᵀ, ?_⟩
  simpa only [transpose_mul, transpose_transpose, transpose_one] using congrArg transpose hR

/-- **Full-rank characterization of invertibility along `G`**: over a field `K`, if `G = M * N`
is a full-rank factorization (`M.rank = Fintype.card k` and `N.rank = Fintype.card k`), then `A` is
invertible along `G` if and only if `N * A * M` is invertible. -/
theorem isInvertibleAlong_iff_of_full_rank {K m n k : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n K} {G : Matrix n m K} {M : Matrix n k K} {N : Matrix k m K}
    (hG : G = M * N) (hM : M.rank = Fintype.card k) (hN : N.rank = Fintype.card k) :
    IsInvertibleAlong A G ↔ IsUnit (N * A * M) := by
  obtain ⟨L, hLM⟩ := exists_eq_mul_one_of_rank_eq_card hM
  obtain ⟨R, hNR⟩ := exists_mul_eq_one_of_rank_eq_card hN
  constructor
  · rintro ⟨X, hX⟩
    rcases hX.exists_eq_mul with ⟨U, rfl⟩
    have hGN : G * A * (G * U) = G := hX.mul_mul_right
    refine IsUnit.of_mul_eq_one (N * U * R) ?_
    calc (N * A * M) * (N * U * R)
        = (L * M) * (N * A * M) * (N * U * R) := by rw [hLM, Matrix.one_mul]
      _ = L * ((M * N) * A * ((M * N) * U)) * R := by simp only [Matrix.mul_assoc]
      _ = L * (M * N) * R := by rw [← hG, hGN, hG, Matrix.mul_assoc]
      _ = (L * M) * (N * R) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLM, hNR, Matrix.mul_one]
  · intro hU
    have hdet : IsUnit (N * A * M).det := (isUnit_iff_isUnit_det _).mp hU
    refine ⟨M * (N * A * M)⁻¹ * N, ?_⟩
    rw [isInverseAlong_iff]
    refine ⟨?_, ?_, ⟨R * (N * A * M)⁻¹ * N, ?_⟩, ⟨M * (N * A * M)⁻¹ * L, ?_⟩⟩
    · calc (M * (N * A * M)⁻¹ * N) * A * G
          = M * ((N * A * M)⁻¹ * (N * A * M)) * N := by rw [hG]; simp only [Matrix.mul_assoc]
        _ = G := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one, hG]
    · calc G * A * (M * (N * A * M)⁻¹ * N)
          = M * ((N * A * M) * (N * A * M)⁻¹) * N := by rw [hG]; simp only [Matrix.mul_assoc]
        _ = G := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one, hG]
    · calc M * (N * A * M)⁻¹ * N
          = M * (N * R) * (N * A * M)⁻¹ * N := by rw [hNR, Matrix.mul_one]
        _ = G * (R * (N * A * M)⁻¹ * N) := by rw [hG]; simp only [Matrix.mul_assoc]
    · calc M * (N * A * M)⁻¹ * N
          = M * (N * A * M)⁻¹ * (L * M) * N := by rw [hLM, Matrix.mul_one]
        _ = (M * (N * A * M)⁻¹ * L) * G := by rw [hG]; simp only [Matrix.mul_assoc]

/-- Under a full-rank factorization `G = M * N`, if `N * A * M` is invertible, then
`M * (N * A * M)⁻¹ * N` is the inverse of `A` along `G`. -/
theorem isInverseAlong_of_full_rank {K m n k : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n K} {G : Matrix n m K} {M : Matrix n k K} {N : Matrix k m K}
    (hG : G = M * N) (hM : M.rank = Fintype.card k) (hN : N.rank = Fintype.card k)
    (hU : IsUnit (N * A * M)) :
    IsInverseAlong A G (M * (N * A * M)⁻¹ * N) := by
  obtain ⟨L, hLM⟩ := exists_eq_mul_one_of_rank_eq_card hM
  obtain ⟨R, hNR⟩ := exists_mul_eq_one_of_rank_eq_card hN
  have hdet : IsUnit (N * A * M).det := (isUnit_iff_isUnit_det _).mp hU
  rw [isInverseAlong_iff]
  refine ⟨?_, ?_, ⟨R * (N * A * M)⁻¹ * N, ?_⟩, ⟨M * (N * A * M)⁻¹ * L, ?_⟩⟩
  · calc (M * (N * A * M)⁻¹ * N) * A * G
        = M * ((N * A * M)⁻¹ * (N * A * M)) * N := by rw [hG]; simp only [Matrix.mul_assoc]
      _ = G := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one, hG]
  · calc G * A * (M * (N * A * M)⁻¹ * N)
        = M * ((N * A * M) * (N * A * M)⁻¹) * N := by rw [hG]; simp only [Matrix.mul_assoc]
      _ = G := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one, hG]
  · calc M * (N * A * M)⁻¹ * N
        = M * (N * R) * (N * A * M)⁻¹ * N := by rw [hNR, Matrix.mul_one]
      _ = G * (R * (N * A * M)⁻¹ * N) := by rw [hG]; simp only [Matrix.mul_assoc]
  · calc M * (N * A * M)⁻¹ * N
        = M * (N * A * M)⁻¹ * (L * M) * N := by rw [hLM, Matrix.mul_one]
      _ = (M * (N * A * M)⁻¹ * L) * G := by rw [hG]; simp only [Matrix.mul_assoc]

/-- **Full-rank formula for `Matrix.inverseAlong`**: over a field `K`, if `G = M * N` is a
full-rank factorization and `IsUnit (N * A * M)`, then
`inverseAlong A G = M * (N * A * M)⁻¹ * N`. -/
theorem inverseAlong_eq_of_full_rank {K m n k : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n K} {G : Matrix n m K} {M : Matrix n k K} {N : Matrix k m K}
    (hG : G = M * N) (hM : M.rank = Fintype.card k) (hN : N.rank = Fintype.card k)
    (hU : IsUnit (N * A * M)) :
    inverseAlong A G = M * (N * A * M)⁻¹ * N :=
  (isInverseAlong_of_full_rank hG hM hN hU).eq_inverseAlong.symm

/-- **Rank criterion for invertibility along `G`**: over any field `K`, `A` is invertible along `G`
if and only if `(G * A * G).rank = G.rank`. -/
theorem isInvertibleAlong_iff_rank_mul_mul_eq {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] (A : Matrix m n K) (G : Matrix n m K) :
    IsInvertibleAlong A G ↔ (G * A * G).rank = G.rank := by
  obtain ⟨M, N, hG⟩ := G.exists_eq_mul_fin_rank
  have hcard : G.rank = Fintype.card (Fin G.rank) := (Fintype.card_fin G.rank).symm
  have hM : M.rank = Fintype.card (Fin G.rank) := rank_left_factor_eq hcard hG
  have hN : N.rank = Fintype.card (Fin G.rank) := by
    refine le_antisymm N.rank_le_card_height ?_
    calc Fintype.card (Fin G.rank) = (M * N).rank := by rw [← hG, Fintype.card_fin]
      _ ≤ N.rank := rank_mul_le_right M N
  have hN_T : Nᵀ.rank = Fintype.card (Fin G.rank) := by rwa [rank_transpose]
  have hGAG : G * A * G = M * ((N * A * M) * N) := by
    calc G * A * G = (M * N) * A * (M * N) := by rw [← hG]
      _ = M * ((N * A * M) * N) := by simp only [Matrix.mul_assoc]
  have hrank : (G * A * G).rank = (N * A * M).rank := by
    calc (G * A * G).rank
        = (M * ((N * A * M) * N)).rank := by rw [hGAG]
      _ = ((N * A * M) * N).rank := rank_mul_eq_right_of_rank_eq_card M _ hM
      _ = (((N * A * M) * N)ᵀ).rank := (rank_transpose _).symm
      _ = (Nᵀ * (N * A * M)ᵀ).rank := by rw [transpose_mul]
      _ = (N * A * M)ᵀ.rank := rank_mul_eq_right_of_rank_eq_card Nᵀ _ hN_T
      _ = (N * A * M).rank := rank_transpose _
  rw [isInvertibleAlong_iff_of_full_rank hG hM hN, hrank, ← mulVec_injective_iff_isUnit,
    ← rank_eq_card_iff_mulVec_injective, Fintype.card_fin]

end FullRankFactorization

section MoorePenroseFormula

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- Over a star-ordered field `R`, whenever `IsInvertibleAlong A G` holds,
`G * (G * A * G).pinv * G` satisfies `IsInverseAlong A G`. -/
theorem IsInvertibleAlong.isInverseAlong_mul_pinv_mul {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInvertibleAlong A G) :
    IsInverseAlong A G (G * (G * A * G).pinv * G) := by
  obtain ⟨M, N, hG⟩ := G.exists_eq_mul_fin_rank
  have hcard : G.rank = Fintype.card (Fin G.rank) := (Fintype.card_fin G.rank).symm
  have hM : M.rank = Fintype.card (Fin G.rank) := rank_left_factor_eq hcard hG
  have hN : N.rank = Fintype.card (Fin G.rank) := by
    refine le_antisymm N.rank_le_card_height ?_
    calc Fintype.card (Fin G.rank) = (M * N).rank := by rw [← hG, Fintype.card_fin]
      _ ≤ N.rank := rank_mul_le_right M N
  have hU : IsUnit (N * A * M) := (isInvertibleAlong_iff_of_full_rank hG hM hN).mp h
  have hM_inj : Function.Injective M.mulVec := M.rank_eq_card_iff_mulVec_injective.mp hM
  have hN_inj : Function.Injective N.vecMul := N.rank_eq_card_iff_vecMul_injective.mp hN
  have hpinv : (G * A * G).pinv = N.pinv * (N * A * M)⁻¹ * M.pinv := by
    have hGAG : G * A * G = M * (N * A * M) * N := by
      calc G * A * G = (M * N) * A * (M * N) := by rw [← hG]
        _ = M * (N * A * M) * N := by simp only [Matrix.mul_assoc]
    rw [hGAG]
    exact pinv_mul_mul_of_full_rank hM_inj hU hN_inj
  have heq : G * (G * A * G).pinv * G = M * (N * A * M)⁻¹ * N := by
    symm
    calc M * (N * A * M)⁻¹ * N
        = M * ((N * N.pinv) * (N * A * M)⁻¹ * (M.pinv * M)) * N := by
          rw [self_mul_pinv_eq_one_of_vecMul_injective hN_inj,
            pinv_mul_self_eq_one_of_mulVec_injective hM_inj, Matrix.one_mul, Matrix.mul_one]
      _ = (M * N) * (N.pinv * (N * A * M)⁻¹ * M.pinv) * (M * N) := by
          simp only [Matrix.mul_assoc]
      _ = G * (G * A * G).pinv * G := by rw [← hG, ← hpinv]
  rw [heq]
  exact isInverseAlong_of_full_rank hG hM hN hU

/-- **Moore–Penrose formula for `Matrix.inverseAlong`**: over any star-ordered field `R`, if
`IsInvertibleAlong A G`, then `inverseAlong A G = G * (G * A * G).pinv * G`. -/
theorem inverseAlong_eq_mul_pinv_mul {A : Matrix m n R} {G : Matrix n m R}
    (h : IsInvertibleAlong A G) :
    inverseAlong A G = G * (G * A * G).pinv * G :=
  h.isInverseAlong_mul_pinv_mul.eq_inverseAlong.symm

end MoorePenroseFormula

section SVDBlockCharacterization

private lemma isInverseAlong_unitary_conj_iff
    {𝕜 m n : Type*} [CommRing 𝕜] [StarRing 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} {G X : Matrix n m 𝕜}
    {U : Matrix n n 𝕜} {V : Matrix m m 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hV : V ∈ unitaryGroup m 𝕜) :
    IsInverseAlong A (U * G * Vᴴ) (U * X * Vᴴ) ↔ IsInverseAlong (Vᴴ * A * U) G X := by
  have hUhU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hUUh : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hVhV : Vᴴ * V = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV
  have hVVh : V * Vᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  have hcancel (M₁ M₂ : Matrix n m 𝕜) :
      U * M₁ * Vᴴ = U * M₂ * Vᴴ ↔ M₁ = M₂ := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    calc M₁ = (Uᴴ * U) * M₁ * (Vᴴ * V) := by rw [hUhU, hVhV, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * M₁ * Vᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U * M₂ * Vᴴ) * V := by rw [h]
      _ = (Uᴴ * U) * M₂ * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = M₂ := by rw [hUhU, hVhV, Matrix.one_mul, Matrix.mul_one]
  rw [isInverseAlong_iff, isInverseAlong_iff]
  have hXAG : (U * X * Vᴴ) * A * (U * G * Vᴴ) = U * (X * (Vᴴ * A * U) * G) * Vᴴ := by
    simp only [Matrix.mul_assoc]
  have hGAX : (U * G * Vᴴ) * A * (U * X * Vᴴ) = U * (G * (Vᴴ * A * U) * X) * Vᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hXAG, hGAX, hcancel, hcancel]
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · rintro ⟨⟨W, hW⟩, ⟨Z, hZ⟩⟩
    refine ⟨⟨Vᴴ * W * V, ?_⟩, ⟨Uᴴ * Z * U, ?_⟩⟩
    · rw [← hcancel X (G * (Vᴴ * W * V))]
      calc U * X * Vᴴ = (U * G * Vᴴ) * W := hW
        _ = (U * G * Vᴴ) * W * (V * Vᴴ) := by rw [hVVh, Matrix.mul_one]
        _ = U * (G * (Vᴴ * W * V)) * Vᴴ := by simp only [Matrix.mul_assoc]
    · rw [← hcancel X (Uᴴ * Z * U * G)]
      calc U * X * Vᴴ = Z * (U * G * Vᴴ) := hZ
        _ = (U * Uᴴ) * Z * (U * G * Vᴴ) := by rw [hUUh, Matrix.one_mul]
        _ = U * (Uᴴ * Z * U * G) * Vᴴ := by simp only [Matrix.mul_assoc]
  · rintro ⟨⟨W, hW⟩, ⟨Z, hZ⟩⟩
    refine ⟨⟨V * W * Vᴴ, ?_⟩, ⟨U * Z * Uᴴ, ?_⟩⟩
    · calc U * X * Vᴴ = U * (G * W) * Vᴴ := by rw [hW]
        _ = U * G * (Vᴴ * V) * W * Vᴴ := by rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * G * Vᴴ) * (V * W * Vᴴ) := by simp only [Matrix.mul_assoc]
    · calc U * X * Vᴴ = U * (Z * G) * Vᴴ := by rw [hZ]
        _ = U * Z * (Uᴴ * U) * G * Vᴴ := by rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * Z * Uᴴ) * (U * G * Vᴴ) := by simp only [Matrix.mul_assoc]

private lemma isInvertibleAlong_unitary_conj_iff
    {𝕜 m n : Type*} [CommRing 𝕜] [StarRing 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} {G : Matrix n m 𝕜}
    {U : Matrix n n 𝕜} {V : Matrix m m 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hV : V ∈ unitaryGroup m 𝕜) :
    IsInvertibleAlong A (U * G * Vᴴ) ↔ IsInvertibleAlong (Vᴴ * A * U) G := by
  have hUUh : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hVVh : V * Vᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨Uᴴ * X * V, (isInverseAlong_unitary_conj_iff hU hV).mp ?_⟩
    have hX' : U * (Uᴴ * X * V) * Vᴴ = X := by
      calc U * (Uᴴ * X * V) * Vᴴ = (U * Uᴴ) * X * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hUUh, hVVh, Matrix.one_mul, Matrix.mul_one]
    rwa [hX']
  · rintro ⟨X, hX⟩
    exact ⟨U * X * Vᴴ, (isInverseAlong_unitary_conj_iff hU hV).mpr hX⟩

private lemma isInverseAlong_fromBlocks_zero_iff
    {𝕜 r s t : Type*} [CommRing 𝕜] [Fintype r] [DecidableEq r] [Fintype s] [Fintype t]
    {A : Matrix (r ⊕ t) (r ⊕ s) 𝕜} {S₁ : Matrix r r 𝕜} (hS₁ : IsUnit S₁)
    {Y : Matrix (r ⊕ s) (r ⊕ t) 𝕜} :
    IsInverseAlong A (fromBlocks S₁ 0 0 0) Y ↔
      Y = fromBlocks Y.toBlocks₁₁ 0 0 0 ∧
        Y.toBlocks₁₁ * A.toBlocks₁₁ = 1 ∧ A.toBlocks₁₁ * Y.toBlocks₁₁ = 1 := by
  have hdet : IsUnit S₁.det := (isUnit_iff_isUnit_det S₁).mp hS₁
  have hSSinv : S₁ * S₁⁻¹ = 1 := mul_nonsing_inv S₁ hdet
  have hSinvS : S₁⁻¹ * S₁ = 1 := nonsing_inv_mul S₁ hdet
  rw [isInverseAlong_iff]
  constructor
  · rintro ⟨hYAG, hGAY, ⟨W, hW⟩, ⟨Z, hZ⟩⟩
    have hY_blocks : Y = fromBlocks Y.toBlocks₁₁ 0 0 0 := by
      rw [← fromBlocks_toBlocks Y]
      congr 1
      · have hZ' := congrArg toBlocks₁₂ hZ
        rw [← fromBlocks_toBlocks Z, fromBlocks_multiply] at hZ'
        simpa [toBlocks_fromBlocks₁₂] using hZ'
      · have hW' := congrArg toBlocks₂₁ hW
        rw [← fromBlocks_toBlocks W, fromBlocks_multiply] at hW'
        simpa [toBlocks_fromBlocks₂₁] using hW'
      · have hW' := congrArg toBlocks₂₂ hW
        rw [← fromBlocks_toBlocks W, fromBlocks_multiply] at hW'
        simpa [toBlocks_fromBlocks₂₂] using hW'
    have hYAG' := hYAG
    have hGAY' := hGAY
    conv_lhs at hYAG' =>
      rw [hY_blocks, ← fromBlocks_toBlocks A, fromBlocks_multiply, fromBlocks_multiply]
    conv_lhs at hGAY' =>
      rw [hY_blocks, ← fromBlocks_toBlocks A, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj,
      and_true] at hYAG' hGAY'
    refine ⟨hY_blocks, ?_, ?_⟩
    · calc Y.toBlocks₁₁ * A.toBlocks₁₁
          = (Y.toBlocks₁₁ * A.toBlocks₁₁ * S₁) * S₁⁻¹ := by
              rw [Matrix.mul_assoc _ S₁, hSSinv, Matrix.mul_one]
        _ = S₁ * S₁⁻¹ := by rw [hYAG']
        _ = 1 := hSSinv
    · calc A.toBlocks₁₁ * Y.toBlocks₁₁
          = S₁⁻¹ * (S₁ * (A.toBlocks₁₁ * Y.toBlocks₁₁)) := by
              simp only [← Matrix.mul_assoc, hSinvS, Matrix.one_mul]
        _ = S₁⁻¹ * S₁ := by rw [← Matrix.mul_assoc S₁, hGAY']
        _ = 1 := hSinvS
  · rintro ⟨hY_blocks, hYX, hXY⟩
    refine ⟨?_, ?_, ⟨fromBlocks (S₁⁻¹ * Y.toBlocks₁₁) 0 0 0, ?_⟩,
      ⟨fromBlocks (Y.toBlocks₁₁ * S₁⁻¹) 0 0 0, ?_⟩⟩
    · conv_lhs => rw [hY_blocks, ← fromBlocks_toBlocks A, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hYX, Matrix.one_mul]
    · conv_lhs => rw [hY_blocks, ← fromBlocks_toBlocks A, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc, hXY, Matrix.mul_one]
    · rw [hY_blocks, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc, hSSinv,
        Matrix.one_mul, toBlocks_fromBlocks₁₁]
    · rw [hY_blocks, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc, hSinvS,
        Matrix.mul_one, toBlocks_fromBlocks₁₁]

/-- **SVD block characterization of invertibility along `G`**: over any `[CommRing 𝕜]` with
`[StarRing 𝕜]` (in particular `[RCLike 𝕜]` or any star-ordered field), if
`G = U * (fromBlocks S₁ 0 0 0).reindex eₙ eₘ * Vᴴ` with `U ∈ unitaryGroup n 𝕜`,
`V ∈ unitaryGroup m 𝕜`, `IsUnit S₁`, `eₙ : r ⊕ s ≃ n`, and `eₘ : r ⊕ t ≃ m`, then
`IsInvertibleAlong A G` holds if and only if the leading `r × r` block
`((Vᴴ * A * U).reindex eₘ.symm eₙ.symm).toBlocks₁₁` is invertible. -/
theorem isInvertibleAlong_iff_of_svd_blocks
    {𝕜 m n r s t : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {G : Matrix n m 𝕜}
    {U : Matrix n n 𝕜} {V : Matrix m m 𝕜}
    {eₙ : r ⊕ s ≃ n} {eₘ : r ⊕ t ≃ m} {S₁ : Matrix r r 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hV : V ∈ unitaryGroup m 𝕜) (hS₁ : IsUnit S₁)
    (hG : G = U * (fromBlocks S₁ 0 0 0).reindex eₙ eₘ * Vᴴ) :
    IsInvertibleAlong A G ↔
      IsUnit ((Vᴴ * A * U).reindex eₘ.symm eₙ.symm).toBlocks₁₁ := by
  have : Finite s := Finite.of_injective _ (eₙ.injective.comp Sum.inr_injective)
  have : Finite t := Finite.of_injective _ (eₘ.injective.comp Sum.inr_injective)
  have := Fintype.ofFinite s
  have := Fintype.ofFinite t
  rw [hG, isInvertibleAlong_unitary_conj_iff hU hV,
    ← isInvertibleAlong_reindex_iff eₘ.symm eₙ.symm,
    reindex_reindex_symm eₙ eₘ (fromBlocks S₁ (0 : Matrix r t 𝕜) (0 : Matrix s r 𝕜) 0)]
  let A₀ := (Vᴴ * A * U).reindex eₘ.symm eₙ.symm
  change IsInvertibleAlong A₀ (fromBlocks S₁ 0 0 0) ↔ IsUnit A₀.toBlocks₁₁
  constructor
  · rintro ⟨Y, hY⟩
    obtain ⟨_, hYX, _⟩ := (isInverseAlong_fromBlocks_zero_iff hS₁).mp hY
    exact IsUnit.of_mul_eq_one Y.toBlocks₁₁ (by simpa only [mul_eq_one_comm] using hYX)
  · intro hX₁
    have hdet : IsUnit A₀.toBlocks₁₁.det := (isUnit_iff_isUnit_det _).mp hX₁
    refine ⟨fromBlocks A₀.toBlocks₁₁⁻¹ 0 0 0, (isInverseAlong_fromBlocks_zero_iff hS₁).mpr ?_⟩
    exact ⟨rfl, nonsing_inv_mul _ hdet, mul_nonsing_inv _ hdet⟩

/-- Under a block unitary SVD `G = U * (fromBlocks S₁ 0 0 0).reindex eₙ eₘ * Vᴴ` with `IsUnit S₁`,
if the leading `r × r` block `X₁ = ((Vᴴ * A * U).reindex eₘ.symm eₙ.symm).toBlocks₁₁` is
invertible, then `U * (fromBlocks X₁⁻¹ 0 0 0).reindex eₙ eₘ * Vᴴ` is the inverse of `A` along `G`.
-/
theorem isInverseAlong_of_svd_blocks
    {𝕜 m n r s t : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {G : Matrix n m 𝕜}
    {U : Matrix n n 𝕜} {V : Matrix m m 𝕜}
    {eₙ : r ⊕ s ≃ n} {eₘ : r ⊕ t ≃ m} {S₁ : Matrix r r 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hV : V ∈ unitaryGroup m 𝕜) (hS₁ : IsUnit S₁)
    (hG : G = U * (fromBlocks S₁ 0 0 0).reindex eₙ eₘ * Vᴴ)
    (hX₁ : IsUnit ((Vᴴ * A * U).reindex eₘ.symm eₙ.symm).toBlocks₁₁) :
    IsInverseAlong A G
      (U * (fromBlocks ((Vᴴ * A * U).reindex eₘ.symm eₙ.symm).toBlocks₁₁⁻¹
        (0 : Matrix r t 𝕜) (0 : Matrix s r 𝕜) (0 : Matrix s t 𝕜)).reindex eₙ eₘ * Vᴴ) := by
  have : Finite s := Finite.of_injective _ (eₙ.injective.comp Sum.inr_injective)
  have : Finite t := Finite.of_injective _ (eₘ.injective.comp Sum.inr_injective)
  have := Fintype.ofFinite s
  have := Fintype.ofFinite t
  rw [hG]
  refine (isInverseAlong_unitary_conj_iff hU hV).mpr ?_
  refine (isInverseAlong_reindex_iff eₘ.symm eₙ.symm).mp ?_
  rw [reindex_reindex_symm eₙ eₘ (fromBlocks S₁ (0 : Matrix r t 𝕜) (0 : Matrix s r 𝕜) 0),
    reindex_reindex_symm eₙ eₘ
      (fromBlocks ((Vᴴ * A * U).reindex eₘ.symm eₙ.symm).toBlocks₁₁⁻¹
        (0 : Matrix r t 𝕜) (0 : Matrix s r 𝕜) (0 : Matrix s t 𝕜))]
  have hdet : IsUnit ((Vᴴ * A * U).reindex eₘ.symm eₙ.symm).toBlocks₁₁.det :=
    (isUnit_iff_isUnit_det _).mp hX₁
  refine (isInverseAlong_fromBlocks_zero_iff hS₁).mpr ?_
  exact ⟨rfl, nonsing_inv_mul _ hdet, mul_nonsing_inv _ hdet⟩

/-- **SVD block formula for `Matrix.inverseAlong`**: under a block unitary SVD
`G = U * (fromBlocks S₁ 0 0 0).reindex eₙ eₘ * Vᴴ` with `IsUnit S₁`, whenever
`X₁ = ((Vᴴ * A * U).reindex eₘ.symm eₙ.symm).toBlocks₁₁` is invertible,
`inverseAlong A G = U * (fromBlocks X₁⁻¹ 0 0 0).reindex eₙ eₘ * Vᴴ`. -/
theorem inverseAlong_eq_of_svd_blocks
    {𝕜 m n r s t : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {G : Matrix n m 𝕜}
    {U : Matrix n n 𝕜} {V : Matrix m m 𝕜}
    {eₙ : r ⊕ s ≃ n} {eₘ : r ⊕ t ≃ m} {S₁ : Matrix r r 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (hV : V ∈ unitaryGroup m 𝕜) (hS₁ : IsUnit S₁)
    (hG : G = U * (fromBlocks S₁ 0 0 0).reindex eₙ eₘ * Vᴴ)
    (hX₁ : IsUnit ((Vᴴ * A * U).reindex eₘ.symm eₙ.symm).toBlocks₁₁) :
    inverseAlong A G =
      U * (fromBlocks ((Vᴴ * A * U).reindex eₘ.symm eₙ.symm).toBlocks₁₁⁻¹
        (0 : Matrix r t 𝕜) (0 : Matrix s r 𝕜) (0 : Matrix s t 𝕜)).reindex eₙ eₘ * Vᴴ :=
  (isInverseAlong_of_svd_blocks hU hV hS₁ hG hX₁).eq_inverseAlong.symm

end SVDBlockCharacterization

end Characterizations

/-! ### 4. Concrete `Fin 2 × Fin 3` Rectangular Witnesses -/

section Witnesses

/-- Concrete `Fin 2 × Fin 3` invertible-along witness over `ℝ`:
`A = !![1, 1, 0; 1, 0, 1]` and `G = !![1, 2; 1, 2; 0, 0]` satisfy `A ≠ 0`, `G ≠ 0`,
`IsInverseAlong A G X` for `X = !![1/4, 1/2; 1/4, 1/2; 0, 0]`, `inverseAlong A G = X`,
`¬ IsInnerInverse A X`, and `X ≠ A.pinv`. -/
theorem exists_isInverseAlong_fin_two_three :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (G X : Matrix (Fin 3) (Fin 2) ℝ),
      A ≠ 0 ∧ G ≠ 0 ∧ IsInverseAlong A G X ∧ inverseAlong A G = X ∧
      ¬ IsInnerInverse A X ∧ X ≠ A.pinv := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 1, 0, 1]
  let G : Matrix (Fin 3) (Fin 2) ℝ := !![1, 2; 1, 2; 0, 0]
  let X : Matrix (Fin 3) (Fin 2) ℝ := !![1 / 4, 1 / 2; 1 / 4, 1 / 2; 0, 0]
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 0; 0, 1 / 4]
  let V : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 4, 0, 0; 0, 1 / 4, 0; 0, 0, 0]
  have hA0 : A ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have hG0 : G ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [G] at h00
  have hinv : IsInverseAlong A G X := by
    rw [isInverseAlong_iff]
    refine ⟨?_, ?_, ⟨U, ?_⟩, ⟨V, ?_⟩⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, G, X, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, G, X, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, X, U, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, X, V, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hnot_in : ¬ IsInnerInverse A X := by
    intro h
    have h00 := congrFun (congrFun h.mul_mul_eq_self 0) 0
    simp [A, X, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  have hne_pinv : X ≠ A.pinv := fun h ↦ hnot_in (h ▸ (isMoorePenroseInverse_pinv A).isInnerInverse)
  exact ⟨A, G, X, hA0, hG0, hinv, hinv.eq_inverseAlong.symm, hnot_in, hne_pinv⟩

/-- Concrete `Fin 2 × Fin 3` non-invertible-along witness over `ℝ`:
`A = !![0, 1, 0; 1, 0, 1]` and `G = !![1, 0; 0, 0; 0, 0]` satisfy `A ≠ 0`, `G ≠ 0`, `A * G ≠ 0`,
`G * A ≠ 0`, `¬ IsInvertibleAlong A G`, and `inverseAlong A G = 0`. -/
theorem exists_not_isInvertibleAlong_fin_two_three :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (G : Matrix (Fin 3) (Fin 2) ℝ),
      A ≠ 0 ∧ G ≠ 0 ∧ A * G ≠ 0 ∧ G * A ≠ 0 ∧
      ¬ IsInvertibleAlong A G ∧ inverseAlong A G = 0 := by
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1]
  let G : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 0; 0, 0]
  have hA0 : A ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A] at h01
  have hG0 : G ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [G] at h00
  have hAG0 : A * G ≠ 0 := fun h ↦ by
    have h10 := congrFun (congrFun h 1) 0
    simp [A, G, Matrix.mul_apply, Fin.sum_univ_three] at h10
  have hGA0 : G * A ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, G, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hGAG : G * A * G = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, G, Matrix.mul_apply, Fin.sum_univ_three]
  have hnot : ¬ IsInvertibleAlong A G :=
    not_isInvertibleAlong_of_mul_mul_eq_zero hG0 hGAG
  exact ⟨A, G, hA0, hG0, hAG0, hGA0, hnot, inverseAlong_eq_zero_of_not_isInvertibleAlong hnot⟩

end Witnesses

end Matrix
