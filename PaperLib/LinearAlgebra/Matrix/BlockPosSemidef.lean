module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Douglas Range-Inclusion Factorization and Šmul'jan's Block PSD Extension Theorem

This module develops Douglas's matrix range-inclusion factorization, Šmul'jan's (1959) block
positive-semidefinite extension criterion, generalized Schur-complement rank additivity, and
Šmul'jan's flat-extension rank characterization theorem on rectangular and partitioned matrices:

1. **Douglas range-inclusion factorization and Hermitian invariance**:
   `Matrix.exists_mul_eq_iff_range_le` characterizes `∃ W, A * W = B` by column-space inclusion
   `LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin` (together with its column-wise and
   row-space dual variants), and `Matrix.IsHermitian.conjTranspose_mul_mul_eq_of_mul_eq` establishes
   solution-independence of the Hermitian pullback `Wᴴ * A * W` (and its identification with
   `Bᴴ * G * B` for any inner `{1}`-inverse `G` of `A`, in particular `Bᴴ * A.pinv * B`).
2. **Šmul'jan's block positive-semidefinite extension theorem**:
   `Matrix.PosSemidef.fromBlocks_of_mul_eq`, `Matrix.PosSemidef.fromBlocks_iff_exists_mul_eq`, and
   `Matrix.PosSemidef.fromBlocks_iff_exists_mul_eq'` (plus the Moore–Penrose form
   `Matrix.PosSemidef.fromBlocks_iff_pinv`, and `Matrix.PosSemidef.fromBlocks_iff_exists_mul_eq₂₂`
   characterize `(fromBlocks A B B' C).PosSemidef` over any star-ordered field by `B' = Bᴴ`,
   `A.PosSemidef`, solvability of `A * W = B`, and positive semidefiniteness of the residual Schur
   complement `C - Wᴴ * A * W`.
3. **Rank additivity and flat-extension characterization**:
   for Hermitian `A` over a star-field satisfying `A * W = B`,
   `Matrix.IsHermitian.rank_fromBlocks_eq_add_of_mul_eq` yields
   `(fromBlocks A B Bᴴ C).rank = A.rank + (C - Wᴴ * A * W).rank`,
   `Matrix.IsHermitian.rank_fromBlocks_eq_rank_iff_exists_mul_eq` characterizes rank-preserving
   Hermitian extensions `(fromBlocks A B Bᴴ C).rank = A.rank` by
   `∃ W, A * W = B ∧ C = Wᴴ * A * W`, and
   `Matrix.PosSemidef.fromBlocks_of_rank_eq_exists_mul_eq` (with its equivalence
   `Matrix.PosSemidef.fromBlocks_and_rank_eq_iff_exists_mul_eq`) establishes Šmul'jan's flat
   positive-semidefinite extension theorem.
4. **Nontrivial and sharpness witnesses**:
   concrete `Fin 2 ⊕ Fin 1` witnesses over `ℝ` exhibiting a singular rank-1 PSD flat extension,
   range-inclusion failure, negative Schur-complement obstruction, and non-Hermitian sharpness of
   the rank-equality characterization.

## Main declarations

* `Matrix.exists_mul_eq_iff_range_le`, `Matrix.exists_mul_eq_iff_forall_col_mem_range`,
  `Matrix.exists_mul_eq_iff_range_le_of_isHermitian`.
* `Matrix.IsHermitian.conjTranspose_mul_mul_eq_of_mul_eq`,
  `Matrix.IsHermitian.conjTranspose_mul_mul_eq_of_isInnerInverse`,
  `Matrix.IsHermitian.conjTranspose_mul_mul_eq_conjTranspose_mul_pinv_mul`.
* `Matrix.PosSemidef.fromBlocks_of_mul_eq`, `Matrix.PosSemidef.fromBlocks_iff_exists_mul_eq`,
  `Matrix.PosSemidef.fromBlocks_iff_exists_mul_eq'`, `Matrix.PosSemidef.fromBlocks_iff_pinv`,
  `Matrix.PosSemidef.fromBlocks_iff_exists_mul_eq₂₂`.
* `Matrix.IsHermitian.rank_fromBlocks_eq_add_of_mul_eq`,
  `Matrix.IsHermitian.rank_fromBlocks_eq_rank_iff_exists_mul_eq`,
  `Matrix.PosSemidef.fromBlocks_of_rank_eq_exists_mul_eq`,
  `Matrix.PosSemidef.fromBlocks_and_rank_eq_iff_exists_mul_eq`.
* `Matrix.smuljan_rank_one_flat_extension_witness`,
  `Matrix.smuljan_not_posSemidef_witnesses`,
  `Matrix.smuljan_nonHermitian_rank_sharpness_witness`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Douglas range-inclusion factorization and Hermitian invariance -/

section DouglasFactorization

/-- **Douglas matrix range-inclusion factorization** (column-wise formulation): over any
commutative semiring `R`, `A * W = B` has a matrix solution `W : Matrix n p R` if and only if
every column of `B` lies in the column space `LinearMap.range A.mulVecLin`. -/
theorem exists_mul_eq_iff_forall_col_mem_range {R m n p : Type*} [CommSemiring R] [Fintype n]
    (A : Matrix m n R) (B : Matrix m p R) :
    (∃ W : Matrix n p R, A * W = B) ↔ ∀ j : p, B.col j ∈ LinearMap.range A.mulVecLin := by
  refine ⟨?_, exists_mul_eq_of_range_le⟩
  rintro ⟨W, rfl⟩ j
  refine ⟨W.col j, ?_⟩
  rw [mulVecLin_apply, ← col_mul_eq_mulVec_col]

/-- **Douglas matrix range-inclusion factorization**: over any commutative semiring `R` (in
particular over any field), there exists `W : Matrix n p R` with `A * W = B` if and only if
`LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin`. -/
theorem exists_mul_eq_iff_range_le {K m n p : Type*} [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    (∃ W : Matrix n p K, A * W = B) ↔
      LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  refine ⟨?_, fun hle ↦ (exists_mul_eq_iff_forall_col_mem_range A B).mpr fun j ↦
    hle (B.col_mem_range_mulVecLin j)⟩
  rintro ⟨W, rfl⟩
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_le_range W.mulVecLin A.mulVecLin

/-- Left-multiplier variant of Douglas's range-inclusion factorization for a Hermitian pivot `A`:
over any commutative star-semiring `R`, there exists `V : Matrix p m R` with `V * A = C` if and
only if `LinearMap.range Cᴴ.mulVecLin ≤ LinearMap.range A.mulVecLin`. -/
theorem exists_mul_eq_iff_range_le_of_isHermitian {R m p : Type*} [CommSemiring R] [StarRing R]
    [Fintype m] [Fintype p] {A : Matrix m m R} (hA : A.IsHermitian) (C : Matrix p m R) :
    (∃ V : Matrix p m R, V * A = C) ↔
      LinearMap.range Cᴴ.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  rw [← exists_mul_eq_iff_range_le A Cᴴ]
  refine ⟨fun ⟨V, hV⟩ ↦ ⟨Vᴴ, ?_⟩, fun ⟨W, hW⟩ ↦ ⟨Wᴴ, ?_⟩⟩
  · simpa only [conjTranspose_mul, hA.eq] using congrArg Matrix.conjTranspose hV
  · simpa only [conjTranspose_mul, hA.eq, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hW

end DouglasFactorization

section HermitianPullback

/-- **Solution-invariance of Hermitian pullbacks**: if `A : Matrix m m R` is Hermitian and
`A * W₁ = B` and `A * W₂ = B`, then `W₁ᴴ * A * W₁ = W₂ᴴ * A * W₂`. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_of_mul_eq {R m p : Type*} [NonUnitalSemiring R]
    [StarRing R] [Fintype m] {A : Matrix m m R} (hA : A.IsHermitian)
    {W₁ W₂ : Matrix m p R} {B : Matrix m p R} (h₁ : A * W₁ = B) (h₂ : A * W₂ = B) :
    W₁ᴴ * A * W₁ = W₂ᴴ * A * W₂ := by
  calc
    W₁ᴴ * A * W₁ = W₁ᴴ * (A * W₁) := Matrix.mul_assoc W₁ᴴ A W₁
    _ = W₁ᴴ * (A * W₂) := by rw [h₁, h₂]
    _ = (W₁ᴴ * Aᴴ) * W₂ := by rw [hA.eq, Matrix.mul_assoc]
    _ = (A * W₁)ᴴ * W₂ := by rw [conjTranspose_mul]
    _ = (A * W₂)ᴴ * W₂ := by rw [h₁, h₂]
    _ = W₂ᴴ * A * W₂ := by rw [conjTranspose_mul, hA.eq, Matrix.mul_assoc]

/-- **Generalized-inverse formula for Hermitian pullbacks**: if `A` is Hermitian, `G` is any inner
`{1}`-inverse of `A` (`A * G * A = A`), and `A * W = B`, then `Wᴴ * A * W = Bᴴ * G * B`. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_of_isInnerInverse {R m p : Type*} [Semiring R]
    [StarRing R] [Fintype m] {A G : Matrix m m R} (hA : A.IsHermitian)
    (hG : IsInnerInverse A G) {W B : Matrix m p R} (hAW : A * W = B) :
    Wᴴ * A * W = Bᴴ * G * B := by
  calc
    Wᴴ * A * W = Wᴴ * (A * G * A) * W := by rw [hG.mul_mul_eq_self]
    _ = (Wᴴ * Aᴴ) * G * (A * W) := by simp only [hA.eq, Matrix.mul_assoc]
    _ = (A * W)ᴴ * G * (A * W) := by rw [conjTranspose_mul]
    _ = Bᴴ * G * B := by rw [hAW]

private theorem isHermitian_pinv {𝕜 m : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] [Fintype m] {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    A.pinv.IsHermitian := by
  rw [IsHermitian, ← pinv_conjTranspose, hA.eq]

/-- **Moore–Penrose pullback identity**: if `A` is Hermitian over a star-ordered field and
`A * W = B`, then `Wᴴ * A * W = Bᴴ * A.pinv * B`. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_conjTranspose_mul_pinv_mul {𝕜 m p : Type*} [Field 𝕜]
    [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype m] {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) {W B : Matrix m p 𝕜} (hAW : A * W = B) :
    Wᴴ * A * W = Bᴴ * A.pinv * B :=
  hA.conjTranspose_mul_mul_eq_of_isInnerInverse (isMoorePenroseInverse_pinv A).isInnerInverse hAW

end HermitianPullback

/-! ### 2. Šmul'jan's block positive-semidefinite extension theorem -/

namespace PosSemidef

private theorem fromBlocks_zero_psd {𝕜 n p : Type*} [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [AddLeftMono 𝕜] [Finite n] [Finite p] {A : Matrix n n 𝕜} {D : Matrix p p 𝕜}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A (0 : Matrix n p 𝕜) (0 : Matrix p n 𝕜) D).PosSemidef := by
  let _ := Fintype.ofFinite n
  let _ := Fintype.ofFinite p
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, conjTranspose_zero, conjTranspose_zero,
      hD.isHermitian⟩) fun x ↦ ?_
  rw [← Sum.elim_comp_inl_inr x, Function.star_sumElim, fromBlocks_mulVec, dotProduct_block]
  simp only [zero_mulVec, add_zero, zero_add]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

/-- **Šmul'jan's block PSD extension theorem (sufficiency)**: if `A` is positive semidefinite,
`A * W = B`, and the residual Schur complement `C - Wᴴ * A * W` is positive semidefinite, then
`fromBlocks A B Bᴴ C` is positive semidefinite. -/
theorem fromBlocks_of_mul_eq {𝕜 n p : Type*} [Ring 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [AddLeftMono 𝕜] [Fintype n] [Finite p] {A : Matrix n n 𝕜} {B : Matrix n p 𝕜}
    {C : Matrix p p 𝕜} {W : Matrix n p 𝕜} (hA : A.PosSemidef) (hAW : A * W = B)
    (hS : (C - Wᴴ * A * W).PosSemidef) :
    (fromBlocks A B Bᴴ C).PosSemidef := by
  classical
  let _ := Fintype.ofFinite p
  have hB' : Wᴴ * A = Bᴴ := by
    simpa only [conjTranspose_mul, hA.isHermitian.eq] using congrArg Matrix.conjTranspose hAW
  let L : Matrix (n ⊕ p) (n ⊕ p) 𝕜 := fromBlocks 1 0 Wᴴ 1
  have hfact : L * fromBlocks A 0 0 (C - Wᴴ * A * W) * Lᴴ = fromBlocks A B Bᴴ C := by
    simp only [L, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_conjTranspose, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hAW, hB', add_sub_cancel]
  rw [← hfact]
  exact (fromBlocks_zero_psd hA hS).mul_mul_conjTranspose_same L

/-- **Šmul'jan's block PSD extension theorem (1959)**: over a star-ordered field, a block matrix
`fromBlocks A B Bᴴ C` is positive semidefinite if and only if `A` is positive semidefinite and
there exists `W : Matrix n p 𝕜` such that `A * W = B` and `(C - Wᴴ * A * W).PosSemidef`. -/
theorem fromBlocks_iff_exists_mul_eq {𝕜 n p : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] [Fintype n] [Finite p] {A : Matrix n n 𝕜} {B : Matrix n p 𝕜}
    {C : Matrix p p 𝕜} :
    (fromBlocks A B Bᴴ C).PosSemidef ↔
      A.PosSemidef ∧ ∃ W : Matrix n p 𝕜, A * W = B ∧ (C - Wᴴ * A * W).PosSemidef := by
  let _ := Fintype.ofFinite p
  refine ⟨fun h ↦ ?_, fun ⟨hA, W, hAW, hS⟩ ↦ hA.fromBlocks_of_mul_eq hAW hS⟩
  have hA : A.PosSemidef := by simpa only [toBlocks_fromBlocks₁₁] using h.toBlocks₁₁
  have hAW : A * (A.pinv * B) = B := by
    rw [← Matrix.mul_assoc]
    exact h.mul_eq_of_mul_eq (isHermitian_pinv hA.isHermitian) (mul_pinv_mul_self A)
  have hS : (C - Bᴴ * A.pinv * B).PosSemidef :=
    h.schur_complement₁₁ (isHermitian_pinv hA.isHermitian) (pinv_mul_self_mul_pinv A)
  rw [← hA.isHermitian.conjTranspose_mul_mul_eq_conjTranspose_mul_pinv_mul hAW] at hS
  exact ⟨hA, A.pinv * B, hAW, hS⟩

/-- **Šmul'jan's block PSD extension theorem** for an arbitrary lower-left block `B'`:
`(fromBlocks A B B' C).PosSemidef` holds if and only if `B' = Bᴴ`, `A.PosSemidef`, and there
exists `W` with `A * W = B` and `(C - Wᴴ * A * W).PosSemidef`. -/
theorem fromBlocks_iff_exists_mul_eq' {𝕜 n p : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] [Fintype n] [Finite p] {A : Matrix n n 𝕜} {B : Matrix n p 𝕜}
    {B' : Matrix p n 𝕜} {C : Matrix p p 𝕜} :
    (fromBlocks A B B' C).PosSemidef ↔
      B' = Bᴴ ∧ A.PosSemidef ∧ ∃ W : Matrix n p 𝕜, A * W = B ∧ (C - Wᴴ * A * W).PosSemidef := by
  refine ⟨fun h ↦ ?_, fun ⟨hB', hrest⟩ ↦ hB' ▸ fromBlocks_iff_exists_mul_eq.mpr hrest⟩
  have hB' : B' = Bᴴ := (isHermitian_fromBlocks_iff.mp h.isHermitian).2.1.symm
  subst hB'
  exact ⟨rfl, fromBlocks_iff_exists_mul_eq.mp h⟩

/-- Moore–Penrose form of Šmul'jan's block PSD extension theorem over a star-ordered field:
`(fromBlocks A B Bᴴ C).PosSemidef` holds if and only if `A.PosSemidef`, `A * A.pinv * B = B`, and
`(C - Bᴴ * A.pinv * B).PosSemidef`. -/
theorem fromBlocks_iff_pinv {𝕜 n p : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] [Fintype n] [Finite p] {A : Matrix n n 𝕜} {B : Matrix n p 𝕜}
    {C : Matrix p p 𝕜} :
    (fromBlocks A B Bᴴ C).PosSemidef ↔
      A.PosSemidef ∧ A * A.pinv * B = B ∧ (C - Bᴴ * A.pinv * B).PosSemidef := by
  let _ := Fintype.ofFinite p
  rw [fromBlocks_iff_exists_mul_eq]
  refine and_congr_right fun hA ↦ ⟨?_, fun ⟨hAB, hS⟩ ↦ ⟨A.pinv * B, by
    simpa only [Matrix.mul_assoc] using hAB, by
    rwa [hA.isHermitian.conjTranspose_mul_mul_eq_conjTranspose_mul_pinv_mul
      (by simpa only [Matrix.mul_assoc] using hAB)]⟩⟩
  rintro ⟨W, hAW, hS⟩
  have hAB : A * A.pinv * B = B := by
    calc
      A * A.pinv * B = A * A.pinv * (A * W) := by rw [hAW]
      _ = (A * A.pinv * A) * W := by simp only [Matrix.mul_assoc]
      _ = A * W := by rw [mul_pinv_mul_self]
      _ = B := hAW
  rw [hA.isHermitian.conjTranspose_mul_mul_eq_conjTranspose_mul_pinv_mul hAW] at hS
  exact ⟨hAB, hS⟩

/-- Dual `(2,2)` pivot form of Šmul'jan's block PSD extension theorem: over a star-ordered field,
`(fromBlocks A B Bᴴ C).PosSemidef` holds if and only if `C.PosSemidef` and there exists
`V : Matrix p n 𝕜` such that `C * V = Bᴴ` and `(A - Vᴴ * C * V).PosSemidef`. -/
theorem fromBlocks_iff_exists_mul_eq₂₂ {𝕜 n p : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] [Finite n] [Fintype p] {A : Matrix n n 𝕜} {B : Matrix n p 𝕜}
    {C : Matrix p p 𝕜} :
    (fromBlocks A B Bᴴ C).PosSemidef ↔
      C.PosSemidef ∧ ∃ V : Matrix p n 𝕜, C * V = Bᴴ ∧ (A - Vᴴ * C * V).PosSemidef := by
  let _ := Fintype.ofFinite n
  rw [← posSemidef_submatrix_equiv (Equiv.sumComm p n), Equiv.sumComm_apply,
    fromBlocks_submatrix_sum_swap_sum_swap]
  have h11 := fromBlocks_iff_exists_mul_eq (A := C) (B := Bᴴ) (C := A)
  simpa only [conjTranspose_conjTranspose] using h11

end PosSemidef

/-! ### 3. Rank additivity and Šmul'jan's flat-extension theorem -/

section RankAndFlatExtension

private theorem rank_eq_zero_iff_of_field' {𝕜 m n : Type*} [Field 𝕜] [Fintype n]
    {A : Matrix m n 𝕜} : A.rank = 0 ↔ A = 0 := by
  rw [← Nat.le_zero, A.rank_le_iff_exists_eq_mul 0]
  refine ⟨?_, fun h ↦ ⟨0, 0, by simp [h]⟩⟩
  rintro ⟨L, R, rfl⟩
  ext i j
  simp [Matrix.mul_apply]

/-- **Hermitian Schur-complement rank additivity** via a range-inclusion solution: over any
star-field, if `A` is Hermitian and `A * W = B`, then
`(fromBlocks A B Bᴴ C).rank = A.rank + (C - Wᴴ * A * W).rank`. -/
theorem IsHermitian.rank_fromBlocks_eq_add_of_mul_eq {𝕜 n p : Type*} [Field 𝕜] [StarRing 𝕜]
    [Fintype n] [Fintype p] {A : Matrix n n 𝕜} (hA : A.IsHermitian) {B : Matrix n p 𝕜}
    (C : Matrix p p 𝕜) {W : Matrix n p 𝕜} (hAW : A * W = B) :
    (Matrix.fromBlocks A B Bᴴ C).rank = A.rank + (C - Wᴴ * A * W).rank := by
  classical
  have hB' : Wᴴ * A = Bᴴ := by
    simpa only [conjTranspose_mul, hA.eq] using congrArg Matrix.conjTranspose hAW
  have hdiag :
      blockLowerShear (-Wᴴ) * Matrix.fromBlocks A B Bᴴ C * blockUpperShear (-W) =
        Matrix.fromBlocks A 0 0 (C - Wᴴ * A * W) := by
    rw [blockLowerShear_def, blockUpperShear_def, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, Matrix.neg_mul, Matrix.mul_neg]
    congr 1
    · rw [hAW, neg_add_cancel]
    · rw [hB', neg_add_cancel]
    · rw [hB', neg_add_cancel, Matrix.zero_mul, _root_.neg_zero, zero_add]
      rw [← hAW, ← Matrix.mul_assoc, sub_eq_add_neg, add_comm C, conjTranspose_mul, hA.eq,
        Matrix.mul_assoc]
  have hL : IsUnit (blockLowerShear (-Wᴴ)).det := by
    rw [det_blockLowerShear]
    exact isUnit_one
  have hU : IsUnit (blockUpperShear (-W)).det := by
    rw [det_blockUpperShear]
    exact isUnit_one
  have hr := congrArg Matrix.rank hdiag
  rwa [rank_mul_eq_left_of_isUnit_det _ _ hU, rank_mul_eq_right_of_isUnit_det _ _ hL,
    rank_fromBlocks_zero] at hr

private theorem rank_fromCols_ge_left {𝕜 m n p : Type*} [Field 𝕜] [Fintype n] [Fintype p]
    (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) :
    A.rank ≤ (fromCols A B).rank := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨Sum.elim v 0, by simp⟩

private theorem rank_fromCols_le_fromBlocks {𝕜 m n p q : Type*} [Field 𝕜] [Fintype n]
    [Fintype p] (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (C : Matrix q n 𝕜) (D : Matrix q p 𝕜) :
    (fromCols A B).rank ≤ (Matrix.fromBlocks A B C D).rank := by
  have hsub : fromCols A B = (Matrix.fromBlocks A B C D).submatrix Sum.inl id := by
    ext i (j | j) <;> rfl
  rw [hsub]
  exact rank_submatrix_le _ _ _

/-- **Šmul'jan's rank-preserving Hermitian extension characterization**: over any star-field, if
`A` is Hermitian, then `(fromBlocks A B Bᴴ C).rank = A.rank` if and only if there exists
`W : Matrix n p 𝕜` such that `A * W = B` and `C = Wᴴ * A * W`. -/
theorem IsHermitian.rank_fromBlocks_eq_rank_iff_exists_mul_eq {𝕜 n p : Type*} [Field 𝕜]
    [StarRing 𝕜] [Fintype n] [Fintype p] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {B : Matrix n p 𝕜} {C : Matrix p p 𝕜} :
    (Matrix.fromBlocks A B Bᴴ C).rank = A.rank ↔
      ∃ W : Matrix n p 𝕜, A * W = B ∧ C = Wᴴ * A * W := by
  refine ⟨fun hrank ↦ ?_, fun ⟨W, hAW, hC⟩ ↦ ?_⟩
  · have hle_col : (fromCols A B).rank ≤ A.rank :=
      (rank_fromCols_le_fromBlocks A B Bᴴ C).trans_eq hrank
    have hge_col : A.rank ≤ (fromCols A B).rank := rank_fromCols_ge_left A B
    have hrange_le : LinearMap.range A.mulVecLin ≤ LinearMap.range (fromCols A B).mulVecLin := by
      rintro _ ⟨v, rfl⟩
      exact ⟨Sum.elim v 0, by simp⟩
    have hrange_eq : LinearMap.range A.mulVecLin = LinearMap.range (fromCols A B).mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hrange_le (le_antisymm hge_col hle_col)
    have hB_le : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
      rw [hrange_eq]
      rintro _ ⟨w, rfl⟩
      exact ⟨Sum.elim 0 w, by simp⟩
    obtain ⟨W, hAW⟩ := (exists_mul_eq_iff_range_le A B).mpr hB_le
    have hadd := hA.rank_fromBlocks_eq_add_of_mul_eq C hAW
    rw [hrank] at hadd
    have hS0 : (C - Wᴴ * A * W).rank = 0 := by omega
    exact ⟨W, hAW, sub_eq_zero.mp (rank_eq_zero_iff_of_field'.mp hS0)⟩
  · rw [hA.rank_fromBlocks_eq_add_of_mul_eq C hAW, hC, sub_self, rank_zero, add_zero]

/-- **Šmul'jan's flat positive-semidefinite extension theorem (sufficiency)**: if `A` is positive
semidefinite, `A * W = B`, and `C = Wᴴ * A * W`, then `fromBlocks A B Bᴴ C` is positive
semidefinite and has the same rank as `A`. -/
theorem PosSemidef.fromBlocks_of_rank_eq_exists_mul_eq {𝕜 n p : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [AddLeftMono 𝕜] [Fintype n] [Fintype p] {A : Matrix n n 𝕜} {B : Matrix n p 𝕜}
    {C : Matrix p p 𝕜} {W : Matrix n p 𝕜} (hA : A.PosSemidef) (hAW : A * W = B)
    (hC : C = Wᴴ * A * W) :
    (Matrix.fromBlocks A B Bᴴ C).PosSemidef ∧ (Matrix.fromBlocks A B Bᴴ C).rank = A.rank :=
  ⟨hA.fromBlocks_of_mul_eq hAW (by rw [hC, sub_self]; exact PosSemidef.zero),
    (hA.isHermitian.rank_fromBlocks_eq_rank_iff_exists_mul_eq).mpr ⟨W, hAW, hC⟩⟩

/-- **Šmul'jan's flat positive-semidefinite extension characterization**: if `A` is positive
semidefinite, then `fromBlocks A B Bᴴ C` is a flat positive-semidefinite extension of `A`
(positive semidefinite with `(fromBlocks A B Bᴴ C).rank = A.rank`) if and only if there exists
`W : Matrix n p 𝕜` such that `A * W = B` and `C = Wᴴ * A * W`. -/
theorem PosSemidef.fromBlocks_and_rank_eq_iff_exists_mul_eq {𝕜 n p : Type*} [Field 𝕜]
    [PartialOrder 𝕜] [StarRing 𝕜] [AddLeftMono 𝕜] [Fintype n] [Fintype p] {A : Matrix n n 𝕜}
    {B : Matrix n p 𝕜} {C : Matrix p p 𝕜} (hA : A.PosSemidef) :
    ((Matrix.fromBlocks A B Bᴴ C).PosSemidef ∧ (Matrix.fromBlocks A B Bᴴ C).rank = A.rank) ↔
      ∃ W : Matrix n p 𝕜, A * W = B ∧ C = Wᴴ * A * W :=
  ⟨fun ⟨_, hr⟩ ↦ hA.isHermitian.rank_fromBlocks_eq_rank_iff_exists_mul_eq.mp hr,
    fun ⟨_, hAW, hC⟩ ↦ hA.fromBlocks_of_rank_eq_exists_mul_eq hAW hC⟩

end RankAndFlatExtension

/-! ### 4. Nontrivial and sharpness witnesses -/

section Witnesses

private theorem isHermitian_finTwoDiagOneZero :
    (Matrix.of ![![(1 : ℝ), 0], ![0, 0]]).IsHermitian := by
  refine IsHermitian.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private theorem posSemidef_finTwoDiagOneZero :
    (Matrix.of ![![(1 : ℝ), 0], ![0, 0]]).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_finTwoDiagOneZero fun x ↦ ?_
  have hval : star x ⬝ᵥ Matrix.of ![![(1 : ℝ), 0], ![0, 0]] *ᵥ x = x 0 * x 0 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  rw [hval]
  exact mul_self_nonneg (x 0)

private theorem rank_finTwoDiagOneZero :
    (Matrix.of ![![(1 : ℝ), 0], ![0, 0]]).rank = 1 := by
  classical
  have hdiag : Matrix.of ![![(1 : ℝ), 0], ![0, 0]] = diagonal ![(1 : ℝ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, rank_diagonal]
  have heq : {i : Fin 2 // (![(1 : ℝ), 0] i) ≠ 0} ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨0, by norm_num⟩, fun ⟨i, hi⟩ ↦ by
      fin_cases i
      · rfl
      · exact False.elim (hi (by simp)),
      fun _ ↦ rfl⟩
  rw [Fintype.card_congr heq, Fintype.card_unit]

/-- **Nontrivial singular rank-1 PSD flat extension witness on `Fin 2 ⊕ Fin 1` over `ℝ`**:
for `A = !![1, 0; 0, 0]`, `B = !![1; 0]`, `C = !![1]`, and `W = !![1; 0]`, we have
`A.PosSemidef`, `A * W = B`, `C = Wᴴ * A * W`, `(fromBlocks A B Bᴴ C).PosSemidef`,
`A.rank = 1`, and `(fromBlocks A B Bᴴ C).rank = 1 = A.rank`. -/
theorem smuljan_rank_one_flat_extension_witness :
    Nontrivial (Fin 2 ⊕ Fin 1) ∧
      let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
      let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
      let C : Matrix (Fin 1) (Fin 1) ℝ := !![1]
      let W : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
      A.PosSemidef ∧
        A * W = B ∧
        C = Wᴴ * A * W ∧
        (fromBlocks A B Bᴴ C).PosSemidef ∧
        A.rank = 1 ∧
        (fromBlocks A B Bᴴ C).rank = A.rank := by
  refine ⟨⟨Sum.inl 0, Sum.inr 0, by decide⟩, ?_⟩
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let C : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let W : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  have hAW : A * W = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, W, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hC : C = Wᴴ * A * W := by
    ext i j
    fin_cases i; fin_cases j
    simp [A, W, C, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hpsd, hrank⟩ :=
    posSemidef_finTwoDiagOneZero.fromBlocks_of_rank_eq_exists_mul_eq hAW hC
  exact ⟨posSemidef_finTwoDiagOneZero, hAW, hC, hpsd, rank_finTwoDiagOneZero, hrank⟩

/-- **Failure-mode witnesses for Šmul'jan's block PSD extension theorem** on `Fin 2 ⊕ Fin 1`:
1. If `B' = !![0; 1]` lies outside the column space of `A = !![1, 0; 0, 0]`, then `A * W ≠ B'`
   for every `W` and `fromBlocks A B' B'ᴴ !![1]` is not positive semidefinite.
2. If `B = !![1; 0]` and `C₀ = !![0]`, then `A * !![1; 0] = B` holds yet the Schur complement
   `C₀ - !![1; 0]ᴴ * A * !![1; 0] = !![-1]` fails to be positive semidefinite, so
   `fromBlocks A B Bᴴ C₀` is not positive semidefinite. -/
theorem smuljan_not_posSemidef_witnesses :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let B' : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let C₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let C₀ : Matrix (Fin 1) (Fin 1) ℝ := !![0]
    (∀ W : Matrix (Fin 2) (Fin 1) ℝ, A * W ≠ B') ∧
      ¬ (fromBlocks A B' B'ᴴ C₁).PosSemidef ∧
      ¬ (fromBlocks A B Bᴴ C₀).PosSemidef := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let B' : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let C₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let C₀ : Matrix (Fin 1) (Fin 1) ℝ := !![0]
  refine ⟨fun W hW ↦ ?_, fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · have h10 := congrFun₂ hW 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h10
  · obtain ⟨_, W, hW, _⟩ := PosSemidef.fromBlocks_iff_exists_mul_eq.mp h1
    have h10 := congrFun₂ hW 1 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h10
  · obtain ⟨_, W, hW, hS⟩ := PosSemidef.fromBlocks_iff_exists_mul_eq.mp h0
    have hW0 : W 0 0 = 1 := by
      have h00 := congrFun₂ hW 0 0
      simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two] using h00
    have hdiag : (0 : ℝ) ≤ (C₀ - Wᴴ * A * W) 0 0 := hS.diag_nonneg
    have hcalc : (C₀ - Wᴴ * A * W) 0 0 = -1 := by
      simp [A, C₀, Matrix.mul_apply, Fin.sum_univ_two, hW0]
    linarith

/-- **Non-Hermitian sharpness witness on `Fin 2 ⊕ Fin 1` over `ℝ`**:
for `A = !![0, 1; 0, 0]`, `B = !![1; 0]`, `C = !![0]`, and `W = !![0; 1]`, one has
`¬ A.IsHermitian`, `A * W = B`, and `C = Wᴴ * A * W`, yet `A.rank = 1` and
`(fromBlocks A B Bᴴ C).rank = 2 ≠ A.rank`. -/
theorem smuljan_nonHermitian_rank_sharpness_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let C : Matrix (Fin 1) (Fin 1) ℝ := !![0]
    let W : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    ¬ A.IsHermitian ∧
      A * W = B ∧
      C = Wᴴ * A * W ∧
      A.rank = 1 ∧
      (fromBlocks A B Bᴴ C).rank = 2 ∧
      (fromBlocks A B Bᴴ C).rank ≠ A.rank := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let C : Matrix (Fin 1) (Fin 1) ℝ := !![0]
  let W : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  have hnotHerm : ¬ A.IsHermitian := by
    intro h
    have h01 := h.apply 0 1
    simp [A] at h01
  have hAW : A * W = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, W, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hC : C = Wᴴ * A * W := by
    ext i j
    fin_cases i; fin_cases j; simp [A, W, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hArank : A.rank = 1 := by
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    have hPdet : P.det = -1 := by simp [P, det_fin_two]
    have hPA : A * P = !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, P, Matrix.mul_apply, Fin.sum_univ_two]
    have hPunit : IsUnit P.det := by rw [hPdet]; exact isUnit_one.neg
    rw [← rank_mul_eq_left_of_isUnit_det P A hPunit, hPA, rank_finTwoDiagOneZero]
  have hMle : (fromBlocks A B Bᴴ C).rank ≤ 2 := by
    let s : Finset (Fin 2 ⊕ Fin 1) := {Sum.inl 0, Sum.inr 0}
    refine (rank_le_card_of_support_subset (fromBlocks A B Bᴴ C) s fun i hi ↦ ?_).trans
      (by simp [s])
    rcases i with i | i
    · fin_cases i
      · simp [s]
      · exfalso
        apply hi
        ext j
        rcases j with j | j <;> [fin_cases j; fin_cases j] <;> simp [A, B]
    · fin_cases i
      simp [s]
  have hMge : 2 ≤ (fromBlocks A B Bᴴ C).rank := by
    let r : Fin 2 ↪ Fin 2 ⊕ Fin 1 :=
      ⟨![Sum.inl 0, Sum.inr 0], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    let c : Fin 2 ↪ Fin 2 ⊕ Fin 1 :=
      ⟨![Sum.inl 0, Sum.inl 1], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
    refine le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, ?_⟩
    have hsub : (fromBlocks A B Bᴴ C).submatrix r c = !![0, 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j
      · change fromBlocks A B Bᴴ C (Sum.inl 0) (Sum.inl 0) = 0; simp [A]
      · change fromBlocks A B Bᴴ C (Sum.inl 0) (Sum.inl 1) = 1; simp [A]
      · change fromBlocks A B Bᴴ C (Sum.inr 0) (Sum.inl 0) = 1; simp [B]
      · change fromBlocks A B Bᴴ C (Sum.inr 0) (Sum.inl 1) = 0; simp [B]
    rw [hsub, det_fin_two]
    norm_num
  have hMrank : (fromBlocks A B Bᴴ C).rank = 2 := le_antisymm hMle hMge
  refine ⟨hnotHerm, hAW, hC, hArank, hMrank, by rw [hMrank, hArank]; decide⟩

end Witnesses

end Matrix
