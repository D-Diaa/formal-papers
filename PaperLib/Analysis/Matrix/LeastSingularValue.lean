module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Least Singular Value of Real and Complex Matrices

This module defines the least singular value `Matrix.leastSingularValue` of a finite real
rectangular matrix `M : Matrix n m ℝ` as `√(λ_min(M * Mᵀ))` when `n` is nonempty and `0` when
`n` is empty (together with its complex counterpart `Matrix.leastSingularValueC`), and develops its
variational, rank, operator-norm, and Moore–Penrose pseudoinverse perturbation theory.

## Main declarations

- `Matrix.posSemidef_mul_transpose_self`: `M * Mᵀ` is positive semidefinite for any
  `M : Matrix n m ℝ`.
- `Matrix.leastSingularValue`, `Matrix.leastSingularValue_def`,
  `Matrix.leastSingularValue_of_nonempty`, `Matrix.leastSingularValue_of_isEmpty`,
  `Matrix.leastSingularValue_nonneg`, `Matrix.leastSingularValue_sq`,
  `Matrix.leastSingularValue_zero`, `Matrix.leastSingularValue_neg`: real least singular value and
  basic API.
- `Matrix.leastSingularValue_mul_norm_le_norm_transpose_mulVec`,
  `Matrix.exists_unit_norm_transpose_mulVec_eq_leastSingularValue`,
  `Matrix.le_leastSingularValue_of_forall_mul_norm_le`,
  `Matrix.le_leastSingularValue_iff_forall_mul_norm_le`: Euclidean row-action lower bound, unit
  eigenvector attainment, and converse variational characterization.
- `Matrix.leastSingularValue_pos_iff_posDef_mul_transpose`,
  `Matrix.leastSingularValue_pos_iff_rank_eq_card`,
  `Matrix.leastSingularValue_eq_zero_iff_rank_lt`: equivalences between positivity (or vanishing)
  of `leastSingularValue M`, positive definiteness of `M * Mᵀ`, and full row rank.
- `Matrix.leastSingularValue_le_l2OpNorm`, `Matrix.abs_leastSingularValue_sub_le_l2OpNorm`,
  `Matrix.l2OpNorm_pinv_le_inv_leastSingularValue`,
  `Matrix.l2OpNorm_pinv_sub_pinv_le_of_pos`,
  `Matrix.leastSingularValue_le_leastSingularValue_fromCols_left`,
  `Matrix.leastSingularValue_le_leastSingularValue_fromCols_right`,
  `Matrix.leastSingularValue_le_l2OpNorm_mul_leastSingularValue_inv_mul`: `ℓ²` operator-norm
  upper bound, Weyl 1-Lipschitz perturbation bound, full-row-rank pseudoinverse norm and Lipschitz
  bounds, column-augmentation monotonicity, and left invertible scaling inequality.
- `Matrix.leastSingularValueC`, `Matrix.leastSingularValueC_def`,
  `Matrix.leastSingularValueC_of_nonempty`, `Matrix.leastSingularValueC_of_isEmpty`,
  `Matrix.leastSingularValueC_nonneg`, `Matrix.leastSingularValueC_sq`,
  `Matrix.leastSingularValueC_mul_norm_le_norm_conjTranspose_mulVec`,
  `Matrix.exists_unit_norm_conjTranspose_mulVec_eq_leastSingularValueC`,
  `Matrix.le_leastSingularValueC_of_forall_mul_norm_le`,
  `Matrix.leastSingularValueC_map_ofReal`: complex counterpart and real-embedding compatibility.
- `Matrix.exists_leastSingularValue_pos_fin_two`,
  `Matrix.exists_leastSingularValue_zero_fin_two`: concrete `Fin 2` non-vacuity and singularity
  witnesses.
-/

@[expose] public section

noncomputable section

open Module
open scoped BigOperators ComplexOrder InnerProductSpace

namespace Matrix

/-! ### 1. Definition and Basic API -/

section DefinitionAndBasic

/-- For any real rectangular matrix `M : Matrix n m ℝ`, `M * Mᵀ` is positive semidefinite. -/
theorem posSemidef_mul_transpose_self {n m : Type*} [Finite n] [Fintype m] (M : Matrix n m ℝ) :
    (M * Mᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M

/-- The least singular value `σ_min(M)` of a real `n × m` matrix `M`, defined as
`√(λ_min(M * Mᵀ))` when `n` is nonempty and `0` when `n` is empty. -/
def leastSingularValue {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℝ) : ℝ :=
  if h : 0 < Fintype.card n then
    Real.sqrt ((posSemidef_mul_transpose_self M).isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt h Nat.one_pos⟩)
  else 0

/-- Definitional expansion of `Matrix.leastSingularValue`. -/
theorem leastSingularValue_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℝ) :
    leastSingularValue M =
      if h : 0 < Fintype.card n then
        Real.sqrt ((posSemidef_mul_transpose_self M).isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt h Nat.one_pos⟩)
      else 0 := rfl

/-- Evaluation of `Matrix.leastSingularValue` when the row index type `n` is nonempty. -/
@[simp]
theorem leastSingularValue_of_nonempty {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Nonempty n] (M : Matrix n m ℝ) :
    leastSingularValue M =
      Real.sqrt ((posSemidef_mul_transpose_self M).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
  dite_eq_left Fintype.card_pos

/-- `Matrix.leastSingularValue` vanishes when the row index type `n` is empty. -/
@[simp, grind =]
theorem leastSingularValue_of_isEmpty {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [IsEmpty n] (M : Matrix n m ℝ) :
    leastSingularValue M = 0 :=
  dite_eq_right (by simp)

/-- `Matrix.leastSingularValue` is always nonnegative. -/
theorem leastSingularValue_nonneg {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℝ) : 0 ≤ leastSingularValue M := by
  by_cases hn : Nonempty n
  · rw [leastSingularValue_of_nonempty]
    exact Real.sqrt_nonneg _
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [leastSingularValue_of_isEmpty]

/-- When `n` is nonempty, the square of `leastSingularValue M` equals the smallest eigenvalue of
`M * Mᵀ`. -/
theorem leastSingularValue_sq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Nonempty n] (M : Matrix n m ℝ) :
    leastSingularValue M ^ 2 =
      (posSemidef_mul_transpose_self M).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [leastSingularValue_of_nonempty,
    Real.sq_sqrt ((posSemidef_mul_transpose_self M).eigenvalues₀_nonneg _)]

/-- The least singular value of the zero matrix is `0`. -/
@[simp, grind =]
theorem leastSingularValue_zero {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] :
    leastSingularValue (0 : Matrix n m ℝ) = 0 := by
  by_cases hn : Nonempty n
  · have hsq : leastSingularValue (0 : Matrix n m ℝ) ^ 2 = 0 := by
      rw [leastSingularValue_sq]
      set hH := (posSemidef_mul_transpose_self (0 : Matrix n m ℝ)).isHermitian
      have h0 : ((0 : Matrix n m ℝ) * (0 : Matrix n m ℝ)ᵀ) = 0 := by simp
      have heig : hH.eigenvalues = 0 := hH.eigenvalues_eq_zero_iff.mpr h0
      let idx : Fin (Fintype.card n) :=
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
      rw [← hH.eigenvalues_apply_equivOfCardEq idx, heig]
      rfl
    exact sq_eq_zero_iff.mp hsq
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact leastSingularValue_of_isEmpty 0

/-- Negating a matrix preserves its least singular value. -/
@[simp, grind =]
theorem leastSingularValue_neg {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℝ) :
    leastSingularValue (-M) = leastSingularValue M := by
  by_cases hn : Nonempty n
  · simp only [leastSingularValue_of_nonempty]
    congr 2
    simp
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp

end DefinitionAndBasic

/-! ### 2. Unified `RCLike` Gram Helpers and Row-Action Characterization -/

section Variational

private lemma inner_mul_conjTranspose_self_eq_norm_sq
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m 𝕜) (q : n → 𝕜) :
    ⟪(M * Mᴴ).toEuclideanLin (WithLp.toLp 2 q), WithLp.toLp 2 q⟫_𝕜 =
      ((‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [toLpLin_apply, EuclideanSpace.inner_toLp_toLp, dotProduct, Pi.star_apply, mulVec,
    Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul, RCLike.star_def,
    Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (t := (Finset.univ : Finset m))]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← RCLike.mul_conj]
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sqrt_eigenvalues₀_last_mul_norm_le_norm_conjTranspose_mulVec
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m 𝕜) (q : n → 𝕜) :
    Real.sqrt ((posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
      ‖WithLp.toLp 2 q‖ ≤ ‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖ := by
  set hPSD := posSemidef_self_mul_conjTranspose M
  set hH := hPSD.isHermitian
  set hT := isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set idx : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set u : EuclideanSpace 𝕜 n := WithLp.toLp 2 q
  have hinner :
      RCLike.re ⟪(M * Mᴴ).toEuclideanLin u, u⟫_𝕜 = ‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖ ^ 2 := by
    rw [inner_mul_conjTranspose_self_eq_norm_sq, RCLike.ofReal_re]
  have hdiag :
      hH.eigenvalues₀ idx * ‖u‖ ^ 2 ≤ ‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖ ^ 2 := by
    rw [← hinner, hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace u,
      ← b.sum_sq_norm_inner_right u, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [b.repr_apply_apply]
    have hle : hH.eigenvalues₀ idx ≤ hH.eigenvalues₀ k :=
      hH.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.isLt)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hsq :
      (Real.sqrt (hH.eigenvalues₀ idx) * ‖u‖) ^ 2 ≤ ‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖ ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (hPSD.eigenvalues₀_nonneg idx)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private lemma exists_unit_norm_conjTranspose_mulVec_eq_sqrt_eigenvalues₀_last
    {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m 𝕜) :
    ∃ q : n → 𝕜, ‖WithLp.toLp 2 q‖ = 1 ∧
      ‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖ =
        Real.sqrt ((posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  set hPSD := posSemidef_self_mul_conjTranspose M
  set hH := hPSD.isHermitian
  set hT := isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set idx : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨(b idx).ofLp, b.orthonormal.1 idx, ?_⟩
  have heig : (M * Mᴴ).toEuclideanLin (b idx) = ((hH.eigenvalues₀ idx : ℝ) : 𝕜) • b idx :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace idx
  have hsq :
      ‖WithLp.toLp 2 (Mᴴ *ᵥ (b idx).ofLp)‖ ^ 2 = hH.eigenvalues₀ idx := by
    have h1 := congrArg RCLike.re (inner_mul_conjTranspose_self_eq_norm_sq M (b idx).ofLp)
    rw [RCLike.ofReal_re, WithLp.toLp_ofLp, heig, inner_smul_left,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 idx] at h1
    simpa only [one_pow, RCLike.ofReal_one, mul_one, one_mul, RCLike.conj_ofReal,
      RCLike.ofReal_re] using h1.symm
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- **Euclidean row-action lower bound**: for any `M : Matrix n m ℝ` and `q : n → ℝ`,
`leastSingularValue M * ‖WithLp.toLp 2 q‖ ≤ ‖WithLp.toLp 2 (Mᵀ *ᵥ q)‖`. -/
theorem leastSingularValue_mul_norm_le_norm_transpose_mulVec
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℝ) (q : n → ℝ) :
    leastSingularValue M * ‖WithLp.toLp 2 q‖ ≤ ‖WithLp.toLp 2 (Mᵀ *ᵥ q)‖ := by
  by_cases hn : Nonempty n
  · rw [leastSingularValue_of_nonempty]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      sqrt_eigenvalues₀_last_mul_norm_le_norm_conjTranspose_mulVec M q
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [leastSingularValue_of_isEmpty, zero_mul]
    exact norm_nonneg _

/-- **Unit-eigenvector attainment**: when `n` is nonempty, there exists `q : n → ℝ` with
`‖WithLp.toLp 2 q‖ = 1` and `‖WithLp.toLp 2 (Mᵀ *ᵥ q)‖ = leastSingularValue M`. -/
theorem exists_unit_norm_transpose_mulVec_eq_leastSingularValue
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m ℝ) :
    ∃ q : n → ℝ, ‖WithLp.toLp 2 q‖ = 1 ∧
      ‖WithLp.toLp 2 (Mᵀ *ᵥ q)‖ = leastSingularValue M := by
  rw [leastSingularValue_of_nonempty]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    exists_unit_norm_conjTranspose_mulVec_eq_sqrt_eigenvalues₀_last M

/-- **Converse variational characterization**: if
`c * ‖WithLp.toLp 2 q‖ ≤ ‖WithLp.toLp 2 (Mᵀ *ᵥ q)‖` for all `q : n → ℝ` (with `n` nonempty), then
`c ≤ leastSingularValue M`. -/
theorem le_leastSingularValue_of_forall_mul_norm_le
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m ℝ) {c : ℝ}
    (h : ∀ q : n → ℝ, c * ‖WithLp.toLp 2 q‖ ≤ ‖WithLp.toLp 2 (Mᵀ *ᵥ q)‖) :
    c ≤ leastSingularValue M := by
  obtain ⟨q, hq_norm, hq_eq⟩ := exists_unit_norm_transpose_mulVec_eq_leastSingularValue M
  have hq := h q
  rwa [hq_norm, mul_one, hq_eq] at hq

/-- Variational characterization of `c ≤ leastSingularValue M` on nonempty row index types. -/
theorem le_leastSingularValue_iff_forall_mul_norm_le
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m ℝ) {c : ℝ} :
    c ≤ leastSingularValue M ↔
      ∀ q : n → ℝ, c * ‖WithLp.toLp 2 q‖ ≤ ‖WithLp.toLp 2 (Mᵀ *ᵥ q)‖ :=
  ⟨fun hc q ↦ (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
      (leastSingularValue_mul_norm_le_norm_transpose_mulVec M q),
    le_leastSingularValue_of_forall_mul_norm_le M⟩

end Variational

/-! ### 3. Full-Row-Rank and Gram Positive-Definiteness Equivalences -/

section RankAndPosDef

private lemma nonempty_of_leastSingularValue_pos
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {M : Matrix n m ℝ} (hM : 0 < leastSingularValue M) : Nonempty n := by
  by_contra hn
  have : IsEmpty n := not_nonempty_iff.mp hn
  rw [leastSingularValue_of_isEmpty] at hM
  exact absurd hM (lt_irrefl 0)

/-- When `n` is nonempty, `0 < leastSingularValue M` if and only if `M * Mᵀ` is positive
definite. -/
theorem leastSingularValue_pos_iff_posDef_mul_transpose
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m ℝ) :
    0 < leastSingularValue M ↔ (M * Mᵀ).PosDef := by
  set hPSD := posSemidef_mul_transpose_self M
  set hH := hPSD.isHermitian
  set idx : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  constructor
  · intro hpos
    rw [leastSingularValue_of_nonempty, Real.sqrt_pos] at hpos
    exact hPSD.posDef_of_eigenvalues₀_last_pos hpos
  · intro hpd
    rw [leastSingularValue_of_nonempty, Real.sqrt_pos]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    rw [← hH.eigenvalues_apply_equivOfCardEq idx]
    exact hpd.eigenvalues_pos (e idx)

/-- When `n` is nonempty, `0 < leastSingularValue M` if and only if `M` has full row rank
`M.rank = Fintype.card n`. -/
theorem leastSingularValue_pos_iff_rank_eq_card
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m ℝ) :
    0 < leastSingularValue M ↔ M.rank = Fintype.card n := by
  rw [leastSingularValue_pos_iff_posDef_mul_transpose]
  constructor
  · intro hpd
    have hunit : IsUnit (M * Mᴴ) := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hpd.isUnit
    exact (isUnit_self_mul_conjTranspose_iff_rank_eq_card M).mp hunit
  · intro hrank
    have hinj : Function.Injective M.vecMul := M.rank_eq_card_iff_vecMul_injective.mp hrank
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.mul_conjTranspose_self M hinj

/-- When `n` is nonempty, `leastSingularValue M = 0` if and only if `M` is row-rank deficient
(`M.rank < Fintype.card n`). -/
theorem leastSingularValue_eq_zero_iff_rank_lt
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m ℝ) :
    leastSingularValue M = 0 ↔ M.rank < Fintype.card n := by
  have hle : leastSingularValue M = 0 ↔ ¬ (0 < leastSingularValue M) :=
    ⟨fun h ↦ by rw [h]; exact lt_irrefl 0,
      fun h ↦ le_antisymm (not_lt.mp h) (leastSingularValue_nonneg M)⟩
  rw [hle, leastSingularValue_pos_iff_rank_eq_card]
  have hcard := M.rank_le_card_height
  omega

end RankAndPosDef

/-! ### 4. Euclidean `ℓ²` Operator-Norm, Perturbation, and Pseudoinverse Bounds -/

section L2OpNorm

open scoped Matrix.Norms.L2Operator

/-- On nonempty row index types, `leastSingularValue M ≤ ‖M‖` in the `ℓ²` operator norm. -/
theorem leastSingularValue_le_l2OpNorm
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Nonempty n]
    (M : Matrix n m ℝ) :
    leastSingularValue M ≤ ‖M‖ := by
  obtain ⟨q, hq_norm, hq_eq⟩ := exists_unit_norm_transpose_mulVec_eq_leastSingularValue M
  calc leastSingularValue M
      = ‖WithLp.toLp 2 (Mᵀ *ᵥ q)‖ := hq_eq.symm
    _ ≤ ‖Mᵀ‖ * ‖WithLp.toLp 2 q‖ := Mᵀ.l2_opNorm_mulVec (WithLp.toLp 2 q)
    _ = ‖M‖ := by
        rw [hq_norm, mul_one, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private lemma leastSingularValue_sub_l2OpNorm_le
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Nonempty n]
    (A B : Matrix n m ℝ) :
    leastSingularValue A - ‖B‖ ≤ leastSingularValue (A + B) := by
  refine le_leastSingularValue_of_forall_mul_norm_le (A + B) fun q ↦ ?_
  set u : EuclideanSpace ℝ m := WithLp.toLp 2 (Aᵀ *ᵥ q)
  set v : EuclideanSpace ℝ m := WithLp.toLp 2 (Bᵀ *ᵥ q)
  have huv : WithLp.toLp 2 ((A + B)ᵀ *ᵥ q) = u + v := by
    rw [transpose_add, add_mulVec]; rfl
  have htri : ‖u‖ - ‖v‖ ≤ ‖u + v‖ := by
    have h1 : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (u + v) v
    linarith
  have hu : leastSingularValue A * ‖WithLp.toLp 2 q‖ ≤ ‖u‖ :=
    leastSingularValue_mul_norm_le_norm_transpose_mulVec A q
  have hv : ‖v‖ ≤ ‖B‖ * ‖WithLp.toLp 2 q‖ := by
    calc ‖v‖ ≤ ‖Bᵀ‖ * ‖WithLp.toLp 2 q‖ := Bᵀ.l2_opNorm_mulVec (WithLp.toLp 2 q)
      _ = ‖B‖ * ‖WithLp.toLp 2 q‖ := by
          rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  rw [huv]
  calc (leastSingularValue A - ‖B‖) * ‖WithLp.toLp 2 q‖
      = leastSingularValue A * ‖WithLp.toLp 2 q‖ - ‖B‖ * ‖WithLp.toLp 2 q‖ := by ring
    _ ≤ ‖u‖ - ‖v‖ := sub_le_sub hu hv
    _ ≤ ‖u + v‖ := htri

/-- **Weyl 1-Lipschitz perturbation bound** for the least singular value:
`|leastSingularValue (M + E) - leastSingularValue M| ≤ ‖E‖`. -/
theorem abs_leastSingularValue_sub_le_l2OpNorm
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M E : Matrix n m ℝ) :
    |leastSingularValue (M + E) - leastSingularValue M| ≤ ‖E‖ := by
  by_cases hn : Nonempty n
  · have h1 : leastSingularValue M - ‖E‖ ≤ leastSingularValue (M + E) :=
      leastSingularValue_sub_l2OpNorm_le M E
    have h2 : leastSingularValue (M + E) - ‖E‖ ≤ leastSingularValue M := by
      have h' := leastSingularValue_sub_l2OpNorm_le (M + E) (-E)
      rwa [add_neg_cancel_right, norm_neg] at h'
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp [norm_nonneg E]

private lemma pinv_eq_transpose_mul_inv_of_pos
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {M : Matrix n m ℝ} (hM : 0 < leastSingularValue M) :
    M.pinv = Mᵀ * (M * Mᵀ)⁻¹ := by
  have hn : Nonempty n := nonempty_of_leastSingularValue_pos hM
  have hrank : M.rank = Fintype.card n := (leastSingularValue_pos_iff_rank_eq_card M).mp hM
  have hinj : Function.Injective M.vecMul := M.rank_eq_card_iff_vecMul_injective.mp hrank
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hinj

private lemma mul_pinv_eq_one_of_pos
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {M : Matrix n m ℝ} (hM : 0 < leastSingularValue M) :
    M * M.pinv = 1 := by
  have hn : Nonempty n := nonempty_of_leastSingularValue_pos hM
  have hpd : (M * Mᵀ).PosDef := (leastSingularValue_pos_iff_posDef_mul_transpose M).mp hM
  have hdet : IsUnit (M * Mᵀ).det := (isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [pinv_eq_transpose_mul_inv_of_pos hM, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet]

/-- **Full-row-rank pseudoinverse norm bound**: if `0 < leastSingularValue M`, then
`‖M.pinv‖ ≤ (leastSingularValue M)⁻¹`. -/
theorem l2OpNorm_pinv_le_inv_leastSingularValue
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {M : Matrix n m ℝ} (hM : 0 < leastSingularValue M) :
    ‖M.pinv‖ ≤ (leastSingularValue M)⁻¹ := by
  have hn : Nonempty n := nonempty_of_leastSingularValue_pos hM
  have hpd : (M * Mᵀ).PosDef := (leastSingularValue_pos_iff_posDef_mul_transpose M).mp hM
  have hdet : IsUnit (M * Mᵀ).det := (isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hpinv_gram : M.pinvᴴ * M.pinv = (M * Mᵀ)⁻¹ := by
    rw [pinv_eq_transpose_mul_inv_of_pos hM, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose, transpose_nonsing_inv, hpd.isHermitian.isSymm.eq]
    calc ((M * Mᵀ)⁻¹ * M) * (Mᵀ * (M * Mᵀ)⁻¹)
        = ((M * Mᵀ)⁻¹ * (M * Mᵀ)) * (M * Mᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (M * Mᵀ)⁻¹ := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hinv_norm : ‖(M * Mᵀ)⁻¹‖ ≤ (leastSingularValue M)⁻¹ ^ 2 := by
    rw [cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun x ↦ ?_
    set y : EuclideanSpace ℝ n := (M * Mᵀ)⁻¹.toEuclideanLin x
    have hSy : (M * Mᵀ).toEuclideanLin y = x := by
      apply WithLp.ofLp_injective 2
      simp only [y, toLpLin_apply, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    have hlow := hpd.posSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin y
    rw [← leastSingularValue_sq M, hSy] at hlow
    have hpos_sq : 0 < leastSingularValue M ^ 2 := sq_pos_of_pos hM
    have hle : ‖y‖ ≤ (leastSingularValue M ^ 2)⁻¹ * ‖x‖ :=
      (le_inv_mul_iff₀ hpos_sq).mpr (by simpa only [mul_comm] using hlow)
    simpa only [toEuclideanCLM_apply, inv_pow] using hle
  have hsq : ‖M.pinv‖ ^ 2 ≤ (leastSingularValue M)⁻¹ ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hpinv_gram]
    exact hinv_norm
  exact le_of_pow_le_pow_left₀ two_ne_zero (inv_nonneg.mpr hM.le) hsq

private lemma toEuclideanCLM_pinv_mul_self
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M : Matrix n m ℝ) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) (M.pinv * M) =
      (LinearMap.range M.pinv.toEuclideanLin).starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [toEuclideanCLM_apply]
  have hx_mem : (M.pinv * M).toEuclideanLin x ∈ LinearMap.range M.pinv.toEuclideanLin :=
    ⟨M.toEuclideanLin x, by
      apply WithLp.ofLp_injective 2
      simp only [toLpLin_apply, mulVec_mulVec]⟩
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hx_mem ?_).symm
  rintro _ ⟨z, rfl⟩
  have hidem : (M.pinv * M).toEuclideanLin (M.pinv.toEuclideanLin z) = M.pinv.toEuclideanLin z := by
    apply WithLp.ofLp_injective 2
    simp only [toLpLin_apply, mulVec_mulVec, pinv_mul_self_mul_pinv]
  have hsymm : ((M.pinv * M).toEuclideanLin).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (isHermitian_pinv_mul M)
  calc ⟪x - (M.pinv * M).toEuclideanLin x, M.pinv.toEuclideanLin z⟫_ℝ
      = ⟪x - (M.pinv * M).toEuclideanLin x,
          (M.pinv * M).toEuclideanLin (M.pinv.toEuclideanLin z)⟫_ℝ := by rw [hidem]
    _ = ⟪(M.pinv * M).toEuclideanLin (x - (M.pinv * M).toEuclideanLin x),
          M.pinv.toEuclideanLin z⟫_ℝ := (hsymm _ _).symm
    _ = 0 := by
        have hzero : (M.pinv * M).toEuclideanLin (x - (M.pinv * M).toEuclideanLin x) = 0 := by
          rw [map_sub, sub_eq_zero]
          apply WithLp.ofLp_injective 2
          have hmul : (M.pinv * M) * (M.pinv * M) = M.pinv * M := by
            rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
          simp only [toLpLin_apply, mulVec_mulVec, hmul]
        rw [hzero, inner_zero_left]

private lemma finrank_range_pinv_toEuclideanLin_of_pos
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {M : Matrix n m ℝ} (hM : 0 < leastSingularValue M) :
    Module.finrank ℝ (LinearMap.range M.pinv.toEuclideanLin) = Fintype.card n := by
  have hn : Nonempty n := nonempty_of_leastSingularValue_pos hM
  rw [← rank_eq_finrank_range_toEuclideanLin M.pinv, rank_pinv]
  exact (leastSingularValue_pos_iff_rank_eq_card M).mp hM

private lemma l2OpNorm_one_sub_pinv_mul_mul_pinv_mul
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A B : Matrix n m ℝ} (hA : 0 < leastSingularValue A) (hB : 0 < leastSingularValue B) :
    ‖(1 - B.pinv * B) * (A.pinv * A)‖ ≤ (leastSingularValue B)⁻¹ * ‖B - A‖ := by
  set U : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range A.pinv.toEuclideanLin
  set V : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range B.pinv.toEuclideanLin
  have hdim : Module.finrank ℝ U = Module.finrank ℝ V :=
    (finrank_range_pinv_toEuclideanLin_of_pos hA).trans
      (finrank_range_pinv_toEuclideanLin_of_pos hB).symm
  have hproj_swap :
      ‖(1 - B.pinv * B) * (A.pinv * A)‖ = ‖(1 - A.pinv * A) * (B.pinv * B)‖ := by
    have h1 : toEuclideanCLM (n := m) (𝕜 := ℝ) ((1 - B.pinv * B) * (A.pinv * A)) =
        Vᗮ.starProjection ∘L U.starProjection := by
      rw [map_mul, map_sub, map_one, toEuclideanCLM_pinv_mul_self B,
        toEuclideanCLM_pinv_mul_self A, ContinuousLinearMap.mul_def,
        Submodule.starProjection_orthogonal']
    have h2 : toEuclideanCLM (n := m) (𝕜 := ℝ) ((1 - A.pinv * A) * (B.pinv * B)) =
        Uᗮ.starProjection ∘L V.starProjection := by
      rw [map_mul, map_sub, map_one, toEuclideanCLM_pinv_mul_self A,
        toEuclideanCLM_pinv_mul_self B, ContinuousLinearMap.mul_def,
        Submodule.starProjection_orthogonal']
    rw [cstar_norm_def, h1, cstar_norm_def, h2]
    simpa only [Submodule.directedProjectionGap_def] using
      Submodule.directedProjectionGap_comm_of_finrank_eq U V hdim
  have hBB : B.pinv * B = Bᵀ * B.pinvᵀ := by
    have hsymm : (B.pinv * B)ᵀ = B.pinv * B := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul B).eq
    rw [← hsymm, transpose_mul]
  have hAA : (1 - A.pinv * A) * Aᵀ = 0 := by
    have hsymm : (A.pinv * A)ᵀ = A.pinv * A := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul A).eq
    rw [Matrix.sub_mul, Matrix.one_mul, ← hsymm, ← transpose_mul, ← Matrix.mul_assoc,
      mul_pinv_mul_self, sub_self]
  have hfactor : (1 - A.pinv * A) * (B.pinv * B) = (1 - A.pinv * A) * (Bᵀ - Aᵀ) * B.pinvᵀ := by
    calc (1 - A.pinv * A) * (B.pinv * B)
        = (1 - A.pinv * A) * Bᵀ * B.pinvᵀ := by rw [hBB, Matrix.mul_assoc]
      _ = ((1 - A.pinv * A) * Bᵀ - (1 - A.pinv * A) * Aᵀ) * B.pinvᵀ := by rw [hAA, sub_zero]
      _ = (1 - A.pinv * A) * (Bᵀ - Aᵀ) * B.pinvᵀ := by rw [← Matrix.mul_sub]
  have hproj_le : ‖1 - A.pinv * A‖ ≤ 1 := by
    rw [cstar_norm_def, map_sub, map_one, toEuclideanCLM_pinv_mul_self A,
      ← Submodule.starProjection_orthogonal']
    exact Submodule.starProjection_norm_le Uᗮ
  rw [hproj_swap, hfactor]
  calc ‖(1 - A.pinv * A) * (Bᵀ - Aᵀ) * B.pinvᵀ‖
      ≤ ‖(1 - A.pinv * A) * (Bᵀ - Aᵀ)‖ * ‖B.pinvᵀ‖ := l2_opNorm_mul _ _
    _ ≤ (‖1 - A.pinv * A‖ * ‖Bᵀ - Aᵀ‖) * ‖B.pinvᵀ‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖Bᵀ - Aᵀ‖) * ‖B.pinvᵀ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hproj_le (norm_nonneg _)) (norm_nonneg _)
    _ = ‖B - A‖ * ‖B.pinv‖ := by
        rw [one_mul, ← transpose_sub, ← conjTranspose_eq_transpose_of_trivial,
          l2_opNorm_conjTranspose, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    _ ≤ ‖B - A‖ * (leastSingularValue B)⁻¹ :=
        mul_le_mul_of_nonneg_left (l2OpNorm_pinv_le_inv_leastSingularValue hB) (norm_nonneg _)
    _ = (leastSingularValue B)⁻¹ * ‖B - A‖ := mul_comm _ _

/-- **Full-row-rank pseudoinverse Lipschitz bound**: if `0 < leastSingularValue A` and
`0 < leastSingularValue B`, then
`‖B.pinv - A.pinv‖ ≤ 2 * (leastSingularValue A)⁻¹ * (leastSingularValue B)⁻¹ * ‖B - A‖`. -/
theorem l2OpNorm_pinv_sub_pinv_le_of_pos
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A B : Matrix n m ℝ} (hA : 0 < leastSingularValue A) (hB : 0 < leastSingularValue B) :
    ‖B.pinv - A.pinv‖ ≤
      2 * (leastSingularValue A)⁻¹ * (leastSingularValue B)⁻¹ * ‖B - A‖ := by
  have hAA : A * A.pinv = 1 := mul_pinv_eq_one_of_pos hA
  have hdecomp :
      B.pinv - A.pinv = B.pinv * (A - B) * A.pinv - (1 - B.pinv * B) * (A.pinv * A) * A.pinv := by
    have h1 : B.pinv * (A - B) * A.pinv = B.pinv - B.pinv * B * A.pinv := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc B.pinv A A.pinv, hAA, Matrix.mul_one]
    have h2 : (1 - B.pinv * B) * (A.pinv * A) * A.pinv = A.pinv - B.pinv * B * A.pinv := by
      rw [Matrix.mul_assoc (1 - B.pinv * B) (A.pinv * A) A.pinv, pinv_mul_self_mul_pinv,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [h1, h2]
    abel
  have hterm1 :
      ‖B.pinv * (A - B) * A.pinv‖ ≤
        (leastSingularValue A)⁻¹ * (leastSingularValue B)⁻¹ * ‖B - A‖ := by
    calc ‖B.pinv * (A - B) * A.pinv‖
        ≤ ‖B.pinv * (A - B)‖ * ‖A.pinv‖ := l2_opNorm_mul _ _
      _ ≤ (‖B.pinv‖ * ‖A - B‖) * ‖A.pinv‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((leastSingularValue B)⁻¹ * ‖B - A‖) * (leastSingularValue A)⁻¹ := by
          rw [norm_sub_rev]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (l2OpNorm_pinv_le_inv_leastSingularValue hB)
              (norm_nonneg _))
            (l2OpNorm_pinv_le_inv_leastSingularValue hA) (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hB.le) (norm_nonneg _))
      _ = (leastSingularValue A)⁻¹ * (leastSingularValue B)⁻¹ * ‖B - A‖ := by ring
  have hterm2 :
      ‖(1 - B.pinv * B) * (A.pinv * A) * A.pinv‖ ≤
        (leastSingularValue A)⁻¹ * (leastSingularValue B)⁻¹ * ‖B - A‖ := by
    calc ‖(1 - B.pinv * B) * (A.pinv * A) * A.pinv‖
        ≤ ‖(1 - B.pinv * B) * (A.pinv * A)‖ * ‖A.pinv‖ := l2_opNorm_mul _ _
      _ ≤ ((leastSingularValue B)⁻¹ * ‖B - A‖) * (leastSingularValue A)⁻¹ :=
          mul_le_mul (l2OpNorm_one_sub_pinv_mul_mul_pinv_mul hA hB)
            (l2OpNorm_pinv_le_inv_leastSingularValue hA) (norm_nonneg _)
            (mul_nonneg (inv_nonneg.mpr hB.le) (norm_nonneg _))
      _ = (leastSingularValue A)⁻¹ * (leastSingularValue B)⁻¹ * ‖B - A‖ := by ring
  rw [hdecomp]
  calc ‖B.pinv * (A - B) * A.pinv - (1 - B.pinv * B) * (A.pinv * A) * A.pinv‖
      ≤ ‖B.pinv * (A - B) * A.pinv‖ + ‖(1 - B.pinv * B) * (A.pinv * A) * A.pinv‖ :=
        norm_sub_le _ _
    _ ≤ (leastSingularValue A)⁻¹ * (leastSingularValue B)⁻¹ * ‖B - A‖ +
          (leastSingularValue A)⁻¹ * (leastSingularValue B)⁻¹ * ‖B - A‖ :=
        add_le_add hterm1 hterm2
    _ = 2 * (leastSingularValue A)⁻¹ * (leastSingularValue B)⁻¹ * ‖B - A‖ := by ring

private lemma norm_sq_transpose_mulVec_fromCols
    {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]
    (M₁ : Matrix n m₁ ℝ) (M₂ : Matrix n m₂ ℝ) (q : n → ℝ) :
    ‖WithLp.toLp 2 ((fromCols M₁ M₂)ᵀ *ᵥ q)‖ ^ 2 =
      ‖WithLp.toLp 2 (M₁ᵀ *ᵥ q)‖ ^ 2 + ‖WithLp.toLp 2 (M₂ᵀ *ᵥ q)‖ ^ 2 := by
  rw [transpose_fromCols, fromRows_mulVec, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fintype.sum_sum_type]

/-- **Column-augmentation monotonicity (left)**: appending columns on the right cannot decrease the
least singular value, `leastSingularValue M₁ ≤ leastSingularValue (fromCols M₁ M₂)`. -/
theorem leastSingularValue_le_leastSingularValue_fromCols_left
    {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n] [Fintype m₁] [Fintype m₂]
    (M₁ : Matrix n m₁ ℝ) (M₂ : Matrix n m₂ ℝ) :
    leastSingularValue M₁ ≤ leastSingularValue (fromCols M₁ M₂) := by
  by_cases hn : Nonempty n
  · refine le_leastSingularValue_of_forall_mul_norm_le (fromCols M₁ M₂) fun q ↦ ?_
    have hnorm : ‖WithLp.toLp 2 (M₁ᵀ *ᵥ q)‖ ≤ ‖WithLp.toLp 2 ((fromCols M₁ M₂)ᵀ *ᵥ q)‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [norm_sq_transpose_mulVec_fromCols]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (leastSingularValue_mul_norm_le_norm_transpose_mulVec M₁ q).trans hnorm
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp

/-- **Column-augmentation monotonicity (right)**: prepending columns on the left cannot decrease the
least singular value, `leastSingularValue M₂ ≤ leastSingularValue (fromCols M₁ M₂)`. -/
theorem leastSingularValue_le_leastSingularValue_fromCols_right
    {n m₁ m₂ : Type*} [Fintype n] [DecidableEq n] [Fintype m₁] [Fintype m₂]
    (M₁ : Matrix n m₁ ℝ) (M₂ : Matrix n m₂ ℝ) :
    leastSingularValue M₂ ≤ leastSingularValue (fromCols M₁ M₂) := by
  by_cases hn : Nonempty n
  · refine le_leastSingularValue_of_forall_mul_norm_le (fromCols M₁ M₂) fun q ↦ ?_
    have hnorm : ‖WithLp.toLp 2 (M₂ᵀ *ᵥ q)‖ ≤ ‖WithLp.toLp 2 ((fromCols M₁ M₂)ᵀ *ᵥ q)‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [norm_sq_transpose_mulVec_fromCols]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (leastSingularValue_mul_norm_le_norm_transpose_mulVec M₂ q).trans hnorm
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp

/-- **Left invertible scaling bound**: if `R : Matrix n n ℝ` is a unit, then
`leastSingularValue M ≤ ‖R‖ * leastSingularValue (R⁻¹ * M)`. -/
theorem leastSingularValue_le_l2OpNorm_mul_leastSingularValue_inv_mul
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {R : Matrix n n ℝ} (hR : IsUnit R) (M : Matrix n m ℝ) :
    leastSingularValue M ≤ ‖R‖ * leastSingularValue (R⁻¹ * M) := by
  by_cases hn : Nonempty n
  · obtain ⟨q, hq_norm, hq_eq⟩ := exists_unit_norm_transpose_mulVec_eq_leastSingularValue (R⁻¹ * M)
    set p : n → ℝ := (Rᵀ)⁻¹ *ᵥ q
    have hRt_det : IsUnit Rᵀ.det := by
      simpa only [det_transpose] using (isUnit_iff_isUnit_det R).mp hR
    have hMp : Mᵀ *ᵥ p = (R⁻¹ * M)ᵀ *ᵥ q := by
      rw [transpose_mul, transpose_nonsing_inv, ← mulVec_mulVec]
    have hRp : Rᵀ *ᵥ p = q := by
      rw [mulVec_mulVec, mul_nonsing_inv Rᵀ hRt_det, one_mulVec]
    have hp_norm : 1 ≤ ‖R‖ * ‖WithLp.toLp 2 p‖ := by
      calc 1 = ‖WithLp.toLp 2 q‖ := hq_norm.symm
        _ = ‖WithLp.toLp 2 (Rᵀ *ᵥ p)‖ := by rw [hRp]
        _ ≤ ‖Rᵀ‖ * ‖WithLp.toLp 2 p‖ := Rᵀ.l2_opNorm_mulVec (WithLp.toLp 2 p)
        _ = ‖R‖ * ‖WithLp.toLp 2 p‖ := by
            rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    have hlow : leastSingularValue M * ‖WithLp.toLp 2 p‖ ≤ leastSingularValue (R⁻¹ * M) := by
      calc leastSingularValue M * ‖WithLp.toLp 2 p‖
          ≤ ‖WithLp.toLp 2 (Mᵀ *ᵥ p)‖ := leastSingularValue_mul_norm_le_norm_transpose_mulVec M p
        _ = ‖WithLp.toLp 2 ((R⁻¹ * M)ᵀ *ᵥ q)‖ := by rw [hMp]
        _ = leastSingularValue (R⁻¹ * M) := hq_eq
    calc leastSingularValue M
        = leastSingularValue M * 1 := (mul_one _).symm
      _ ≤ leastSingularValue M * (‖R‖ * ‖WithLp.toLp 2 p‖) :=
          mul_le_mul_of_nonneg_left hp_norm (leastSingularValue_nonneg M)
      _ = ‖R‖ * (leastSingularValue M * ‖WithLp.toLp 2 p‖) := by ring
      _ ≤ ‖R‖ * leastSingularValue (R⁻¹ * M) :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg R)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp

end L2OpNorm

/-! ### 5. Complex Counterpart `leastSingularValueC` -/

section ComplexLeastSingularValue

/-- The least singular value `σ_min(M)` of a complex `n × m` matrix `M`, defined as
`√(λ_min(M * Mᴴ))` when `n` is nonempty and `0` when `n` is empty. -/
def leastSingularValueC {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℂ) : ℝ :=
  if h : 0 < Fintype.card n then
    Real.sqrt ((posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt h Nat.one_pos⟩)
  else 0

/-- Definitional expansion of `Matrix.leastSingularValueC`. -/
theorem leastSingularValueC_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℂ) :
    leastSingularValueC M =
      if h : 0 < Fintype.card n then
        Real.sqrt ((posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt h Nat.one_pos⟩)
      else 0 := rfl

/-- Evaluation of `Matrix.leastSingularValueC` when the row index type `n` is nonempty. -/
@[simp]
theorem leastSingularValueC_of_nonempty {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Nonempty n] (M : Matrix n m ℂ) :
    leastSingularValueC M =
      Real.sqrt ((posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
  dite_eq_left Fintype.card_pos

/-- `Matrix.leastSingularValueC` vanishes when the row index type `n` is empty. -/
@[simp, grind =]
theorem leastSingularValueC_of_isEmpty {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [IsEmpty n] (M : Matrix n m ℂ) :
    leastSingularValueC M = 0 :=
  dite_eq_right (by simp)

/-- `Matrix.leastSingularValueC` is always nonnegative. -/
theorem leastSingularValueC_nonneg {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℂ) : 0 ≤ leastSingularValueC M := by
  by_cases hn : Nonempty n
  · rw [leastSingularValueC_of_nonempty]
    exact Real.sqrt_nonneg _
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [leastSingularValueC_of_isEmpty]

/-- When `n` is nonempty, the square of `leastSingularValueC M` equals the smallest eigenvalue of
`M * Mᴴ`. -/
theorem leastSingularValueC_sq {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Nonempty n] (M : Matrix n m ℂ) :
    leastSingularValueC M ^ 2 =
      (posSemidef_self_mul_conjTranspose M).isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [leastSingularValueC_of_nonempty,
    Real.sq_sqrt ((posSemidef_self_mul_conjTranspose M).eigenvalues₀_nonneg _)]

/-- **Complex Euclidean row-action lower bound**: for any `M : Matrix n m ℂ` and `q : n → ℂ`,
`leastSingularValueC M * ‖WithLp.toLp 2 q‖ ≤ ‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖`. -/
theorem leastSingularValueC_mul_norm_le_norm_conjTranspose_mulVec
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℂ) (q : n → ℂ) :
    leastSingularValueC M * ‖WithLp.toLp 2 q‖ ≤ ‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖ := by
  by_cases hn : Nonempty n
  · rw [leastSingularValueC_of_nonempty]
    exact sqrt_eigenvalues₀_last_mul_norm_le_norm_conjTranspose_mulVec M q
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [leastSingularValueC_of_isEmpty, zero_mul]
    exact norm_nonneg _

/-- **Complex unit-eigenvector attainment**: when `n` is nonempty, there exists `q : n → ℂ` with
`‖WithLp.toLp 2 q‖ = 1` and `‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖ = leastSingularValueC M`. -/
theorem exists_unit_norm_conjTranspose_mulVec_eq_leastSingularValueC
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m ℂ) :
    ∃ q : n → ℂ, ‖WithLp.toLp 2 q‖ = 1 ∧
      ‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖ = leastSingularValueC M := by
  rw [leastSingularValueC_of_nonempty]
  exact exists_unit_norm_conjTranspose_mulVec_eq_sqrt_eigenvalues₀_last M

/-- **Complex converse variational characterization**: if
`c * ‖WithLp.toLp 2 q‖ ≤ ‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖` for all `q : n → ℂ` (with `n` nonempty), then
`c ≤ leastSingularValueC M`. -/
theorem le_leastSingularValueC_of_forall_mul_norm_le
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Nonempty n]
    (M : Matrix n m ℂ) {c : ℝ}
    (h : ∀ q : n → ℂ, c * ‖WithLp.toLp 2 q‖ ≤ ‖WithLp.toLp 2 (Mᴴ *ᵥ q)‖) :
    c ≤ leastSingularValueC M := by
  obtain ⟨q, hq_norm, hq_eq⟩ := exists_unit_norm_conjTranspose_mulVec_eq_leastSingularValueC M
  have hq := h q
  rwa [hq_norm, mul_one, hq_eq] at hq

private lemma norm_sq_complex_eq_re_add_im {k : Type*} [Fintype k] (v : k → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 =
      ‖WithLp.toLp 2 (Complex.re ∘ v)‖ ^ 2 + ‖WithLp.toLp 2 (Complex.im ∘ v)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Embedding a real matrix `M : Matrix n m ℝ` into `Matrix n m ℂ` preserves its least singular
value: `leastSingularValueC (M.map Complex.ofRealHom) = leastSingularValue M`. -/
@[simp, grind =]
theorem leastSingularValueC_map_ofReal
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (M : Matrix n m ℝ) :
    leastSingularValueC (M.map Complex.ofRealHom) = leastSingularValue M := by
  by_cases hn : Nonempty n
  · set Mc : Matrix n m ℂ := M.map Complex.ofRealHom
    have hle1 : leastSingularValueC Mc ≤ leastSingularValue M := by
      refine le_leastSingularValue_of_forall_mul_norm_le M fun q ↦ ?_
      set qc : n → ℂ := fun i ↦ (q i : ℂ)
      have hq_norm : ‖WithLp.toLp 2 qc‖ = ‖WithLp.toLp 2 q‖ := by
        refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
          (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_) <;>
          simp [EuclideanSpace.norm_sq_eq, qc]
      have hMq_norm : ‖WithLp.toLp 2 (Mcᴴ *ᵥ qc)‖ = ‖WithLp.toLp 2 (Mᵀ *ᵥ q)‖ := by
        have hvec : Mcᴴ *ᵥ qc = fun j ↦ ((Mᵀ *ᵥ q) j : ℂ) := by
          ext j
          simp [Mc, qc, mulVec, dotProduct, conjTranspose_apply]
        rw [hvec]
        refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
          (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_) <;>
          simp [EuclideanSpace.norm_sq_eq]
      have h := leastSingularValueC_mul_norm_le_norm_conjTranspose_mulVec Mc qc
      rwa [hq_norm, hMq_norm] at h
    have hle2 : leastSingularValue M ≤ leastSingularValueC Mc := by
      refine le_leastSingularValueC_of_forall_mul_norm_le Mc fun qc ↦ ?_
      have hre_vec : Complex.re ∘ (Mcᴴ *ᵥ qc) = Mᵀ *ᵥ (Complex.re ∘ qc) := by
        ext j
        simp [Mc, mulVec, dotProduct, conjTranspose_apply]
      have him_vec : Complex.im ∘ (Mcᴴ *ᵥ qc) = Mᵀ *ᵥ (Complex.im ∘ qc) := by
        ext j
        simp [Mc, mulVec, dotProduct, conjTranspose_apply]
      have hsq1 :
          leastSingularValue M ^ 2 * ‖WithLp.toLp 2 (Complex.re ∘ qc)‖ ^ 2 ≤
            ‖WithLp.toLp 2 (Mᵀ *ᵥ (Complex.re ∘ qc))‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀
          (mul_nonneg (leastSingularValue_nonneg M) (norm_nonneg _))
          (leastSingularValue_mul_norm_le_norm_transpose_mulVec M (Complex.re ∘ qc)) 2
      have hsq2 :
          leastSingularValue M ^ 2 * ‖WithLp.toLp 2 (Complex.im ∘ qc)‖ ^ 2 ≤
            ‖WithLp.toLp 2 (Mᵀ *ᵥ (Complex.im ∘ qc))‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀
          (mul_nonneg (leastSingularValue_nonneg M) (norm_nonneg _))
          (leastSingularValue_mul_norm_le_norm_transpose_mulVec M (Complex.im ∘ qc)) 2
      have hsq :
          (leastSingularValue M * ‖WithLp.toLp 2 qc‖) ^ 2 ≤
            ‖WithLp.toLp 2 (Mcᴴ *ᵥ qc)‖ ^ 2 := by
        rw [mul_pow, norm_sq_complex_eq_re_add_im qc, mul_add,
          norm_sq_complex_eq_re_add_im (Mcᴴ *ᵥ qc), hre_vec, him_vec]
        exact add_le_add hsq1 hsq2
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    exact le_antisymm hle1 hle2
  · have : IsEmpty n := not_nonempty_iff.mp hn
    simp

end ComplexLeastSingularValue

/-! ### 6. Concrete `Fin 2` Non-Vacuity and Singularity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` full-row-rank witness `M = diagonal ![2, 5]`, with `leastSingularValue M = 2`,
positive definite `M * Mᵀ`, and full rank `M.rank = 2`. -/
theorem exists_leastSingularValue_pos_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      0 < leastSingularValue M ∧ leastSingularValue M = 2 ∧
        (M * Mᵀ).PosDef ∧ M.rank = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(2 : ℝ), 5]
  have hge : 2 ≤ leastSingularValue M := by
    refine le_leastSingularValue_of_forall_mul_norm_le M fun q ↦ ?_
    have hsq : (2 * ‖WithLp.toLp 2 q‖) ^ 2 ≤ ‖WithLp.toLp 2 (Mᵀ *ᵥ q)‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [M, mulVec, dotProduct, Fin.sum_univ_two, mul_pow, sq_abs]
      nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hle : leastSingularValue M ≤ 2 := by
    have hq := leastSingularValue_mul_norm_le_norm_transpose_mulVec M ![(1 : ℝ), 0]
    have hnorm1 : ‖WithLp.toLp 2 ![(1 : ℝ), 0]‖ = 1 := by
      refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_)
        (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_) <;>
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hnorm2 : ‖WithLp.toLp 2 (Mᵀ *ᵥ ![(1 : ℝ), 0])‖ = 2 := by
      refine le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)
        (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_) <;>
        simp [M, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mulVec, dotProduct]
    rwa [hnorm1, mul_one, hnorm2] at hq
  have heq : leastSingularValue M = 2 := le_antisymm hle hge
  have hpos : 0 < leastSingularValue M := by rw [heq]; norm_num
  exact ⟨M, hpos, heq, (leastSingularValue_pos_iff_posDef_mul_transpose M).mp hpos,
    by simpa only [Fintype.card_fin] using (leastSingularValue_pos_iff_rank_eq_card M).mp hpos⟩

/-- Concrete `Fin 2` nonzero rank-deficient witness `M = Matrix.of ![![1, 2], ![2, 4]]`, with
`M ≠ 0`, `leastSingularValue M = 0`, `¬ (M * Mᵀ).PosDef`, and `M.rank < 2`. -/
theorem exists_leastSingularValue_zero_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M ≠ 0 ∧ leastSingularValue M = 0 ∧ ¬ (M * Mᵀ).PosDef ∧ M.rank < 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, 4]]
  have hne : M ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
    simp [M] at h00
  have hzero : leastSingularValue M = 0 := by
    have hq := leastSingularValue_mul_norm_le_norm_transpose_mulVec M ![(-2 : ℝ), 1]
    have hker : Mᵀ *ᵥ ![(-2 : ℝ), 1] = 0 := by
      ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have hnorm_pos : 0 < ‖WithLp.toLp 2 ![(-2 : ℝ), 1]‖ := by
      rw [norm_pos_iff]
      intro h0
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp at h00
    rw [hker, WithLp.toLp_zero, norm_zero] at hq
    exact le_antisymm (nonpos_of_mul_nonpos_left hq hnorm_pos) (leastSingularValue_nonneg M)
  refine ⟨M, hne, hzero, ?_, ?_⟩
  · rw [← leastSingularValue_pos_iff_posDef_mul_transpose, hzero]
    exact lt_irrefl 0
  · simpa only [Fintype.card_fin] using (leastSingularValue_eq_zero_iff_rank_lt M).mp hzero

end Witnesses

end Matrix
