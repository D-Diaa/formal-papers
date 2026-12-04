module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Optimization.Conic.SymmFrobenius

/-!
# Loewner Monotonicity of the Frobenius Norm and Top-`t` Spectral Truncation

This module establishes Loewner-order monotonicity of the squared trace and Frobenius norm on the
real positive semidefinite cone, outer-product parallelogram and convex-mixture Loewner
inequalities, the Frobenius pinching inequality for positive semidefinite matrices, and top-`t`
spectral truncation of Hermitian and real positive semidefinite matrices together with Euclidean
`Fin t` encoding-decoding factorizations and tail Frobenius norm bounds.

## Main declarations

- **Loewner monotonicity of squared trace and Frobenius norm**:
  `Matrix.PosSemidef.trace_sq_le_of_sub_posSemidef`,
  `Matrix.PosSemidef.frobenius_norm_le_of_sub_posSemidef`,
  `Matrix.frobenius_norm_le_of_nonneg_of_le`.
- **Outer-product Loewner inequalities**: `Matrix.two_smul_vecMulVec_add_sub`,
  `Matrix.posSemidef_two_smul_vecMulVec_add_sub`,
  `Matrix.posSemidef_sum_smul_vecMulVec_sub_vecMulVec_sum_of_sum_le_one`,
  `Matrix.posSemidef_sum_smul_vecMulVec_sub_vecMulVec_sum`.
- **Frobenius pinching inequality**: `Matrix.PosSemidef.frobenius_norm_le_add_pinch`.
- **Top-`t` spectral projection, Euclidean factorization, and tail Frobenius bound**:
  `Matrix.IsHermitian.topEigenProj`, `Matrix.IsHermitian.topEigenProj_def`,
  `Matrix.IsHermitian.topEigenProj_eq_sum_fin`, `Matrix.IsHermitian.topEigenProj_eq_conj_diagonal`,
  `Matrix.IsHermitian.isStarProjection_topEigenProj`, `Matrix.IsHermitian.topEigenProj_zero`,
  `Matrix.IsHermitian.topEigenProj_of_card_le`, `Matrix.IsHermitian.topEigenProj_card`,
  `Matrix.IsHermitian.topEigenProj_mul_comm`, `Matrix.IsHermitian.topEigenProj_mul_self`,
  `Matrix.IsHermitian.one_sub_topEigenProj_mul_self`, `Matrix.IsHermitian.rank_topEigenProj`,
  `Matrix.IsHermitian.rank_topEigenProj_le`, `Matrix.IsHermitian.topEigenEncode`,
  `Matrix.IsHermitian.topEigenEncode_def`, `Matrix.IsHermitian.topEigenEncode_apply`,
  `Matrix.IsHermitian.topEigenEncode_apply_of_lt`, `Matrix.IsHermitian.topEigenEncode_apply_of_le`,
  `Matrix.IsHermitian.topEigenDecode`, `Matrix.IsHermitian.topEigenDecode_def`,
  `Matrix.IsHermitian.topEigenDecode_apply`, `Matrix.IsHermitian.topEigenDecode_topEigenEncode`,
  `Matrix.IsHermitian.topEigenEncode_toEuclideanLin_topEigenProj`,
  `Matrix.IsHermitian.norm_topEigenEncode`, `Matrix.IsHermitian.norm_topEigenEncode_le`,
  `Matrix.IsHermitian.norm_topEigenDecode_le`, `Matrix.IsHermitian.opNorm_topEigenEncode_le`,
  `Matrix.IsHermitian.opNorm_topEigenDecode_le`,
  `Matrix.PosSemidef.frobenius_norm_one_sub_topEigenProj_mul_le`,
  `Matrix.PosSemidef.frobenius_norm_one_sub_topEigenProj_mul_le_of_trace_le_one`.
- **Two-dimensional sharpness and spectral truncation witnesses**:
  `Matrix.exists_sub_posSemidef_frobenius_norm_lt_fin_two`,
  `Matrix.exists_posSemidef_topEigenProj_fin_two`.
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Loewner Monotonicity of Squared Trace and Frobenius Norm on Real PSD Matrices -/

section LoewnerFrobeniusMonotonicity

variable {n : Type*} [Fintype n]

/-- If `A` and `B - A` are positive semidefinite `n × n` real matrices, then
`(A * A).trace ≤ (B * B).trace`. -/
theorem PosSemidef.trace_sq_le_of_sub_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    (A * A).trace ≤ (B * B).trace := by
  have hB : B.PosSemidef := by
    simpa only [add_sub_cancel] using hA.add hBA
  have hdiff : B * B - A * A = (B - A) * B + A * (B - A) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have h1 : 0 ≤ ((B - A) * B).trace := hBA.trace_mul_nonneg hB
  have h2 : 0 ≤ (A * (B - A)).trace := hA.trace_mul_nonneg hBA
  have htr : 0 ≤ (B * B - A * A).trace := by
    rw [hdiff, trace_add]
    linarith
  rw [trace_sub] at htr
  linarith

open scoped Matrix.Norms.Frobenius in
/-- If `A` and `B - A` are positive semidefinite `n × n` real matrices, then `‖A‖ ≤ ‖B‖` in the
Frobenius norm (`open scoped Matrix.Norms.Frobenius`). -/
theorem PosSemidef.frobenius_norm_le_of_sub_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    ‖A‖ ≤ ‖B‖ := by
  have hB : B.PosSemidef := by
    simpa only [add_sub_cancel] using hA.add hBA
  have hA_sq : ‖A‖ ^ 2 = (A * A).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      hA.isHermitian.eq]
  have hB_sq : ‖B‖ ^ 2 = (B * B).trace := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      hB.isHermitian.eq]
  refine (sq_le_sq₀ (norm_nonneg A) (norm_nonneg B)).mp ?_
  rw [hA_sq, hB_sq]
  exact hA.trace_sq_le_of_sub_posSemidef hBA

open scoped MatrixOrder Matrix.Norms.Frobenius in
/-- Loewner-order monotonicity of the Frobenius norm on the real positive semidefinite cone:
if `0 ≤ A` and `A ≤ B` (`open scoped MatrixOrder Matrix.Norms.Frobenius`), then `‖A‖ ≤ ‖B‖`. -/
theorem frobenius_norm_le_of_nonneg_of_le {A B : Matrix n n ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) :
    ‖A‖ ≤ ‖B‖ :=
  (nonneg_iff_posSemidef.mp hA).frobenius_norm_le_of_sub_posSemidef (le_iff.mp hAB)

end LoewnerFrobeniusMonotonicity

/-! ### 2. Outer-Product Loewner Inequalities -/

section OuterProductLoewner

/-- Outer-product parallelogram identity over any commutative ring `R`:
`(2 : R) • (vecMulVec x x + vecMulVec y y) - vecMulVec (x + y) (x + y) =
vecMulVec (x - y) (x - y)`. -/
theorem two_smul_vecMulVec_add_sub {R n : Type*} [CommRing R] (x y : n → R) :
    (2 : R) • (vecMulVec x x + vecMulVec y y) - vecMulVec (x + y) (x + y) =
      vecMulVec (x - y) (x - y) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Outer-product parallelogram Loewner inequality: for `x y : n → ℝ` on a finite index type `n`,
`(2 : ℝ) • (vecMulVec x x + vecMulVec y y) - vecMulVec (x + y) (x + y)` is positive
semidefinite. -/
theorem posSemidef_two_smul_vecMulVec_add_sub {n : Type*} [Finite n] (x y : n → ℝ) :
    ((2 : ℝ) • (vecMulVec x x + vecMulVec y y) - vecMulVec (x + y) (x + y)).PosSemidef := by
  rw [two_smul_vecMulVec_add_sub]
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star (x - y)

/-- Sub-convex mixture Loewner inequality for real rank-one outer products: if `0 ≤ p i` on `s`
and `∑ i ∈ s, p i ≤ 1`, then
`∑ i ∈ s, p i • vecMulVec (v i) (v i) - vecMulVec (∑ i ∈ s, p i • v i) (∑ i ∈ s, p i • v i)`
is positive semidefinite. -/
theorem posSemidef_sum_smul_vecMulVec_sub_vecMulVec_sum_of_sum_le_one {ι n : Type*} [Finite n]
    {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i ≤ 1)
    (v : ι → n → ℝ) :
    (∑ i ∈ s, p i • vecMulVec (v i) (v i) -
      vecMulVec (∑ i ∈ s, p i • v i) (∑ i ∈ s, p i • v i)).PosSemidef := by
  have := Fintype.ofFinite n
  have hsymm_outer : ∀ w : n → ℝ, (vecMulVec w w).IsHermitian := fun w ↦ by
    ext a b
    simp [vecMulVec_apply, mul_comm]
  have hherm :
      (∑ i ∈ s, p i • vecMulVec (v i) (v i) -
        vecMulVec (∑ i ∈ s, p i • v i) (∑ i ∈ s, p i • v i)).IsHermitian := by
    refine IsHermitian.sub ?_ (hsymm_outer _)
    ext a b
    simp [Matrix.sum_apply, vecMulVec_apply, mul_comm]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun u ↦ ?_
  have hquad : ∀ w : n → ℝ, u ⬝ᵥ (vecMulVec w w *ᵥ u) = (u ⬝ᵥ w) ^ 2 := fun w ↦ by
    rw [vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul, dotProduct_comm w u, sq]
  have hlhs :
      u ⬝ᵥ ((∑ i ∈ s, p i • vecMulVec (v i) (v i)) *ᵥ u) =
        ∑ i ∈ s, p i * (u ⬝ᵥ v i) ^ 2 := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad]
  have hrhs :
      u ⬝ᵥ (vecMulVec (∑ i ∈ s, p i • v i) (∑ i ∈ s, p i • v i) *ᵥ u) =
        (∑ i ∈ s, p i * (u ⬝ᵥ v i)) ^ 2 := by
    rw [hquad, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
  have hcs :
      (∑ i ∈ s, p i * (u ⬝ᵥ v i)) ^ 2 ≤
        (∑ i ∈ s, p i) * ∑ i ∈ s, p i * (u ⬝ᵥ v i) ^ 2 := by
    have h1 :
        ∑ i ∈ s, p i * (u ⬝ᵥ v i) =
          ∑ i ∈ s, Real.sqrt (p i) * (Real.sqrt (p i) * (u ⬝ᵥ v i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp i hi)]
    have h2 : ∑ i ∈ s, Real.sqrt (p i) ^ 2 = ∑ i ∈ s, p i :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hp i hi)
    have h3 :
        ∑ i ∈ s, (Real.sqrt (p i) * (u ⬝ᵥ v i)) ^ 2 =
          ∑ i ∈ s, p i * (u ⬝ᵥ v i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hp i hi)]
    rw [h1, ← h2, ← h3]
    exact Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (p i)) (fun i ↦ Real.sqrt (p i) * (u ⬝ᵥ v i))
  have hnn : 0 ≤ ∑ i ∈ s, p i * (u ⬝ᵥ v i) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp i hi) (sq_nonneg _)
  have hle : (∑ i ∈ s, p i * (u ⬝ᵥ v i)) ^ 2 ≤ ∑ i ∈ s, p i * (u ⬝ᵥ v i) ^ 2 :=
    hcs.trans (mul_le_of_le_one_left hnn hsum)
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hlhs, hrhs, sub_nonneg]
  exact hle

/-- Convex-mixture Loewner (Jensen) inequality for real rank-one outer products: if `0 ≤ p i` on
`s` and `∑ i ∈ s, p i = 1`, then
`∑ i ∈ s, p i • vecMulVec (v i) (v i) - vecMulVec (∑ i ∈ s, p i • v i) (∑ i ∈ s, p i • v i)`
is positive semidefinite. -/
theorem posSemidef_sum_smul_vecMulVec_sub_vecMulVec_sum {ι n : Type*} [Finite n]
    {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (v : ι → n → ℝ) :
    (∑ i ∈ s, p i • vecMulVec (v i) (v i) -
      vecMulVec (∑ i ∈ s, p i • v i) (∑ i ∈ s, p i • v i)).PosSemidef :=
  posSemidef_sum_smul_vecMulVec_sub_vecMulVec_sum_of_sum_le_one hp hsum.le v

end OuterProductLoewner

/-! ### 3. Block Positive Semidefinite Frobenius Pinching Inequality -/

section SpectralUnitaryHelpers

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma spectral_eq_conj_diagonal_local {S : Matrix n n 𝕜} (hS : S.IsHermitian) :
    S = (hS.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ (hS.eigenvalues i : 𝕜)) *
      (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hS.spectral_theorem

private lemma unitary_conjTranspose_mul_self_local {S : Matrix n n 𝕜} (hS : S.IsHermitian) :
    (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hS.eigenvectorUnitary : Matrix n n 𝕜) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hS.eigenvectorUnitary

private lemma unitary_self_mul_conjTranspose_local {S : Matrix n n 𝕜} (hS : S.IsHermitian) :
    (hS.eigenvectorUnitary : Matrix n n 𝕜) * (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hS.eigenvectorUnitary

private lemma conj_eigenvectorUnitary_diagonal_mul {S : Matrix n n 𝕜} (hS : S.IsHermitian)
    (p q : n → 𝕜) :
    ((hS.eigenvectorUnitary : Matrix n n 𝕜) * diagonal p *
        (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) *
      ((hS.eigenvectorUnitary : Matrix n n 𝕜) * diagonal q *
        (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) =
    (hS.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (fun i ↦ p i * q i) *
      (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  have hU := unitary_conjTranspose_mul_self_local hS
  calc ((hS.eigenvectorUnitary : Matrix n n 𝕜) * diagonal p *
          (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ) *
        ((hS.eigenvectorUnitary : Matrix n n 𝕜) * diagonal q *
          (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ)
      = (hS.eigenvectorUnitary : Matrix n n 𝕜) * diagonal p *
          ((hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hS.eigenvectorUnitary : Matrix n n 𝕜)) *
          diagonal q * (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (hS.eigenvectorUnitary : Matrix n n 𝕜) * (diagonal p * diagonal q) *
          (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
        simp only [hU, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [diagonal_mul_diagonal]

end SpectralUnitaryHelpers

section FrobeniusPinching

open scoped Matrix.Norms.Frobenius

/-- **Frobenius pinching inequality** for positive semidefinite real matrices: for `A` positive
semidefinite and `P` an orthogonal projection (`IsStarProjection P`),
`‖A‖ ≤ ‖P * A * P‖ + ‖(1 - P) * A * (1 - P)‖` in the Frobenius norm. -/
theorem PosSemidef.frobenius_norm_le_add_pinch {n : Type*} [Fintype n] [DecidableEq n]
    {A P : Matrix n n ℝ} (hA : A.PosSemidef) (hP : IsStarProjection P) :
    ‖A‖ ≤ ‖P * A * P‖ + ‖(1 - P) * A * (1 - P)‖ := by
  let U : Matrix n n ℝ := hA.isHermitian.eigenvectorUnitary
  let d : n → ℝ := fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)
  let B : Matrix n n ℝ := U * diagonal d * Uᴴ
  have hB_herm : B.IsHermitian :=
    isHermitian_mul_mul_conjTranspose U (isHermitian_diagonal d)
  have hB_sq : B * B = A := by
    change (U * diagonal d * Uᴴ) * (U * diagonal d * Uᴴ) = A
    rw [conj_eigenvectorUnitary_diagonal_mul hA.isHermitian d d]
    conv_rhs => rw [spectral_eq_conj_diagonal_local hA.isHermitian]
    congr 3
    ext i
    exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  have hnorm_eq : ∀ {R : Matrix n n ℝ}, IsStarProjection R → ‖R * A * R‖ = ‖B * R * B‖ := by
    intro R hR
    have hRAR_herm : (R * A * R).IsHermitian := by
      simpa only [hR.isHermitian.eq] using isHermitian_conjTranspose_mul_mul R hA.isHermitian
    have hBRB_herm : (B * R * B).IsHermitian := by
      simpa only [hB_herm.eq] using isHermitian_conjTranspose_mul_mul B hR.isHermitian
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
      hRAR_herm.eq, hBRB_herm.eq]
    calc ((R * A * R) * (R * A * R)).trace
        = (R * A * (R * R) * A * R).trace := by simp only [Matrix.mul_assoc]
      _ = (R * (A * R * A * R)).trace := by
          rw [hR.isIdempotentElem.eq]; simp only [Matrix.mul_assoc]
      _ = ((A * R * A * R) * R).trace := trace_mul_comm R _
      _ = (A * R * A * (R * R)).trace := by simp only [Matrix.mul_assoc]
      _ = (A * (R * A * R)).trace := by
          rw [hR.isIdempotentElem.eq]; simp only [Matrix.mul_assoc]
      _ = ((R * A * R) * A).trace := trace_mul_comm A _
      _ = ((R * A * R) * (B * B)).trace := by rw [hB_sq]
      _ = ((R * A * R * B) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (R * A * R * B)).trace := trace_mul_comm _ B
      _ = (B * R * (B * B) * R * B).trace := by rw [← hB_sq]; simp only [Matrix.mul_assoc]
      _ = ((B * R * B) * (B * R * B)).trace := by simp only [Matrix.mul_assoc]
  let Q : Matrix n n ℝ := 1 - P
  have hQ : IsStarProjection Q := hP.one_sub
  have hsum : B * P * B + B * Q * B = A := by
    calc B * P * B + B * Q * B
        = B * (P + Q) * B := by simp only [Matrix.mul_add, Matrix.add_mul]
      _ = B * 1 * B := by simp [Q]
      _ = A := by rw [Matrix.mul_one, hB_sq]
  calc ‖A‖
      = ‖B * P * B + B * Q * B‖ := by rw [hsum]
    _ ≤ ‖B * P * B‖ + ‖B * Q * B‖ := norm_add_le _ _
    _ = ‖P * A * P‖ + ‖(1 - P) * A * (1 - P)‖ := by rw [hnorm_eq hP, hnorm_eq hQ]

end FrobeniusPinching

/-! ### 4. Top-`t` Spectral Projection, Euclidean Factorization, and Tail Frobenius Bound -/

section TopEigenProj

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Orthogonal projection onto the subspace spanned by the top `min t (Fintype.card n)`
eigenvectors of a Hermitian matrix `S` (ordered nonincreasingly by `hS.eigenvalues₀`), defined as
the sum of rank-one outer products `vecMulVec vᵢ (star vᵢ)` over indices corresponding under
`Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))` to `{k : Fin (Fintype.card n) | k < t}`.
-/
noncomputable def IsHermitian.topEigenProj {S : Matrix n n 𝕜} (hS : S.IsHermitian) (t : ℕ) :
    Matrix n n 𝕜 :=
  ∑ i ∈ Finset.univ.filter
      (fun i : n ↦ ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < t),
    vecMulVec (hS.eigenvectorBasis i).ofLp (star (hS.eigenvectorBasis i).ofLp)

/-- Definitional formula for `Matrix.IsHermitian.topEigenProj`. -/
theorem IsHermitian.topEigenProj_def {S : Matrix n n 𝕜} (hS : S.IsHermitian) (t : ℕ) :
    hS.topEigenProj t =
      ∑ i ∈ Finset.univ.filter
          (fun i : n ↦
            ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < t),
        vecMulVec (hS.eigenvectorBasis i).ofLp (star (hS.eigenvectorBasis i).ofLp) :=
  rfl

/-- Reindexed formula for `Matrix.IsHermitian.topEigenProj` summing directly over sorted indices
`k : Fin (Fintype.card n)` with `(k : ℕ) < t`. -/
theorem IsHermitian.topEigenProj_eq_sum_fin {S : Matrix n n 𝕜} (hS : S.IsHermitian) (t : ℕ) :
    hS.topEigenProj t =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card n) ↦ (k : ℕ) < t),
        vecMulVec
          (hS.eigenvectorBasis
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) k)).ofLp
          (star (hS.eigenvectorBasis
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) k)).ofLp) := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [topEigenProj_def]
  refine Finset.sum_bij (fun i _ ↦ e.symm i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
    (fun k hk ↦ ⟨e k, ?_, e.symm_apply_apply k⟩) (fun i _ ↦ ?_)
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, e] using hi
  · exact e.symm.injective h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa only [e, Equiv.symm_apply_apply] using hk
  · simp only [e, Equiv.apply_symm_apply]

/-- Unitary diagonalization of `hS.topEigenProj t` in the eigenbasis `hS.eigenvectorUnitary`. -/
theorem IsHermitian.topEigenProj_eq_conj_diagonal {S : Matrix n n 𝕜} (hS : S.IsHermitian)
    (t : ℕ) :
    hS.topEigenProj t =
      (hS.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i : n ↦
          if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < t then
            (1 : 𝕜)
          else 0) *
        (hS.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  rw [topEigenProj_def]
  ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, IsHermitian.eigenvectorUnitary_apply,
    vecMulVec_apply, Pi.star_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_filter]

/-- `hS.topEigenProj t` is an orthogonal projection (`IsStarProjection`). -/
theorem IsHermitian.isStarProjection_topEigenProj {S : Matrix n n 𝕜} (hS : S.IsHermitian)
    (t : ℕ) :
    IsStarProjection (hS.topEigenProj t) := by
  rw [topEigenProj_def]
  let s := Finset.univ.filter
    (fun i : n ↦ ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < t)
  have hsum :
      ∑ i ∈ s, vecMulVec (hS.eigenvectorBasis i).ofLp (star (hS.eigenvectorBasis i).ofLp) =
        ∑ k : s, vecMulVec (hS.eigenvectorBasis k.1).ofLp (star (hS.eigenvectorBasis k.1).ofLp) :=
    (Finset.sum_coe_sort s _).symm
  rw [hsum]
  exact isStarProjection_sum_vecMulVec
    (hS.eigenvectorBasis.orthonormal.comp (fun k : s ↦ k.1) Subtype.val_injective)

/-- At truncation rank `0`, `hS.topEigenProj 0 = 0`. -/
@[simp, grind =]
theorem IsHermitian.topEigenProj_zero {S : Matrix n n 𝕜} (hS : S.IsHermitian) :
    hS.topEigenProj 0 = 0 := by
  simp [topEigenProj_def]

/-- When `Fintype.card n ≤ t`, `hS.topEigenProj t` is the identity matrix `1`. -/
theorem IsHermitian.topEigenProj_of_card_le {S : Matrix n n 𝕜} (hS : S.IsHermitian) {t : ℕ}
    (ht : Fintype.card n ≤ t) :
    hS.topEigenProj t = 1 := by
  rw [hS.topEigenProj_eq_conj_diagonal t]
  have hdiag :
      diagonal (fun i : n ↦
        if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < t then
          (1 : 𝕜)
        else 0) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hlt :
          ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < t :=
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i).isLt.trans_le ht
      simp [hlt]
    · simp [hij]
  rw [hdiag, Matrix.mul_one, unitary_self_mul_conjTranspose_local hS]

/-- At `t = Fintype.card n`, `hS.topEigenProj (Fintype.card n) = 1`. -/
@[simp, grind =]
theorem IsHermitian.topEigenProj_card {S : Matrix n n 𝕜} (hS : S.IsHermitian) :
    hS.topEigenProj (Fintype.card n) = 1 :=
  hS.topEigenProj_of_card_le le_rfl

/-- Every top-`t` spectral projection `hS.topEigenProj t` commutes with `S`. -/
theorem IsHermitian.topEigenProj_mul_comm {S : Matrix n n 𝕜} (hS : S.IsHermitian) (t : ℕ) :
    hS.topEigenProj t * S = S * hS.topEigenProj t := by
  rw [hS.topEigenProj_eq_conj_diagonal t]
  conv_lhs => rhs; rw [spectral_eq_conj_diagonal_local hS]
  conv_rhs => lhs; rw [spectral_eq_conj_diagonal_local hS]
  rw [conj_eigenvectorUnitary_diagonal_mul, conj_eigenvectorUnitary_diagonal_mul]
  congr 3
  ext i
  exact mul_comm _ _

/-- Compressing `S` on both sides by `hS.topEigenProj t` equals `hS.topEigenProj t * S`. -/
@[simp, grind =]
theorem IsHermitian.topEigenProj_mul_self {S : Matrix n n 𝕜} (hS : S.IsHermitian) (t : ℕ) :
    hS.topEigenProj t * S * hS.topEigenProj t = hS.topEigenProj t * S := by
  rw [Matrix.mul_assoc, ← hS.topEigenProj_mul_comm t, ← Matrix.mul_assoc,
    (hS.isStarProjection_topEigenProj t).isIdempotentElem.eq]

/-- Compressing `S` on both sides by the complementary tail projection `1 - hS.topEigenProj t`
equals `(1 - hS.topEigenProj t) * S`. -/
@[simp, grind =]
theorem IsHermitian.one_sub_topEigenProj_mul_self {S : Matrix n n 𝕜} (hS : S.IsHermitian)
    (t : ℕ) :
    (1 - hS.topEigenProj t) * S * (1 - hS.topEigenProj t) = (1 - hS.topEigenProj t) * S := by
  have hcomm : S * (1 - hS.topEigenProj t) = (1 - hS.topEigenProj t) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      hS.topEigenProj_mul_comm t]
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc,
    (hS.isStarProjection_topEigenProj t).one_sub.isIdempotentElem.eq]

private lemma card_fin_filter_lt (m t : ℕ) :
    #{k : Fin m | (k : ℕ) < t} = min t m := by
  by_cases htm : t ≤ m
  · have hbij : (Finset.univ : Finset (Fin t)).card = #{k : Fin m | (k : ℕ) < t} := by
      refine Finset.card_bij (fun (j : Fin t) _ ↦ Fin.castLE htm j)
        (fun j _ ↦ by simp)
        (fun _ _ _ _ h ↦ Fin.castLE_injective htm h)
        (fun k hk ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, rfl⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin, Nat.min_eq_left htm]
  · have hmt : m ≤ t := Nat.le_of_not_ge htm
    rw [Finset.filter_true_of_mem (fun k _ ↦ k.isLt.trans_le hmt), Finset.card_univ,
      Fintype.card_fin, Nat.min_eq_right hmt]

/-- The rank of `hS.topEigenProj t` equals `min t (Fintype.card n)`. -/
@[simp, grind =]
theorem IsHermitian.rank_topEigenProj {S : Matrix n n 𝕜} (hS : S.IsHermitian) (t : ℕ) :
    (hS.topEigenProj t).rank = min t (Fintype.card n) := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have htr_rk := isStarProjection_trace_eq_rank (hS.isStarProjection_topEigenProj t)
  have hcard :
      #{i : n | (e.symm i : ℕ) < t} = min t (Fintype.card n) := by
    rw [← card_fin_filter_lt (Fintype.card n) t]
    refine Finset.card_bij (fun i _ ↦ e.symm i)
      (fun i hi ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi)
      (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun k hk ↦ ⟨e k, ?_, e.symm_apply_apply k⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa only [Equiv.symm_apply_apply] using hk
  have htr : (hS.topEigenProj t).trace = ((min t (Fintype.card n) : ℕ) : 𝕜) := by
    rw [hS.topEigenProj_eq_conj_diagonal t, trace_mul_comm, ← Matrix.mul_assoc,
      unitary_conjTranspose_mul_self_local hS, Matrix.one_mul, trace_diagonal, ← hcard,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (e.symm i : ℕ) < t <;> simp [e, hi]
  rw [htr] at htr_rk
  exact Nat.cast_injective htr_rk.symm

/-- The rank of `hS.topEigenProj t` is at most `t`. -/
theorem IsHermitian.rank_topEigenProj_le {S : Matrix n n 𝕜} (hS : S.IsHermitian) (t : ℕ) :
    (hS.topEigenProj t).rank ≤ t := by
  rw [hS.rank_topEigenProj t]
  exact Nat.min_le_left t (Fintype.card n)

end TopEigenProj

/-! ### 5. Euclidean `Fin t` Encoding and Decoding Factorization -/

private lemma sum_fin_dite_lt_card_eq_sum_filter {n M : Type*} [Fintype n] [AddCommMonoid M]
    (t : ℕ)
    (F : (j : Fin t) → (j : ℕ) < Fintype.card n → M)
    (G : n → M)
    (hFG : ∀ (j : Fin t) (hj : (j : ℕ) < Fintype.card n),
      F j hj =
        G (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩)) :
    (∑ j : Fin t, if hj : (j : ℕ) < Fintype.card n then F j hj else 0) =
      ∑ i ∈ Finset.univ.filter
          (fun i : n ↦
            ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < t),
        G i := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hdite :
      (∑ j : Fin t, if hj : (j : ℕ) < Fintype.card n then F j hj else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ (j : ℕ) < Fintype.card n),
          if hj : (j : ℕ) < Fintype.card n then F j hj else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj <;> rfl
  rw [hdite]
  refine Finset.sum_bij
    (fun j hj ↦ e ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun j _ ↦ by
      simp only [e, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact j.isLt)
    (fun j₁ _ j₂ _ hEq ↦ by
      have hfin : (⟨j₁.1, _⟩ : Fin (Fintype.card n)) = ⟨j₂.1, _⟩ := e.injective hEq
      exact Fin.ext (congrArg (fun k : Fin (Fintype.card n) ↦ k.1) hfin))
    (fun i hi ↦ by
      have hi' : (e.symm i : ℕ) < t := (Finset.mem_filter.mp hi).2
      exact ⟨⟨(e.symm i).1, hi'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm i).isLt⟩,
        by simp only [e, Fin.eta, Equiv.apply_symm_apply]⟩)
    (fun j hj ↦ by
      have hj' : (j : ℕ) < Fintype.card n := (Finset.mem_filter.mp hj).2
      simp only [hj', ↓reduceDIte, hFG j hj', e])

section TopEigenEncodeDecode

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous `ℝ`-linear encoding map `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ (Fin t)`
associated with a real symmetric matrix `S`, extracting the `< min t (Fintype.card n)` sorted
eigenvector inner-product coordinates and padding with `0` for `j ≥ Fintype.card n`. -/
noncomputable def IsHermitian.topEigenEncode {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ (Fin t) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin t ↦
        if hj : (j : ℕ) < Fintype.card n then
          ⟪hS.eigenvectorBasis
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩), x⟫_ℝ
        else 0
      map_add' := fun x₁ x₂ ↦ by
        ext j
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs with hj
        · exact inner_add_right _ x₁ x₂
        · simp
      map_smul' := fun c x ↦ by
        ext j
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs with hj
        · exact real_inner_smul_right _ x c
        · simp }

/-- Definitional formula for `Matrix.IsHermitian.topEigenEncode` on vectors. -/
theorem IsHermitian.topEigenEncode_def {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ)
    (x : EuclideanSpace ℝ n) :
    hS.topEigenEncode t x =
      WithLp.toLp 2 fun j : Fin t ↦
        if hj : (j : ℕ) < Fintype.card n then
          ⟪hS.eigenvectorBasis
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩), x⟫_ℝ
        else 0 :=
  rfl

/-- Coordinate evaluation of `hS.topEigenEncode t x` at `j : Fin t`. -/
@[simp, grind =]
theorem IsHermitian.topEigenEncode_apply {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ)
    (x : EuclideanSpace ℝ n) (j : Fin t) :
    (hS.topEigenEncode t x).ofLp j =
      if hj : (j : ℕ) < Fintype.card n then
        ⟪hS.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩), x⟫_ℝ
      else 0 :=
  rfl

/-- Active coordinate `(j : ℕ) < Fintype.card n` of `hS.topEigenEncode t x`. -/
theorem IsHermitian.topEigenEncode_apply_of_lt {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ)
    (x : EuclideanSpace ℝ n) {j : Fin t} (hj : (j : ℕ) < Fintype.card n) :
    (hS.topEigenEncode t x).ofLp j =
      ⟪hS.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩), x⟫_ℝ := by
  simp [hj]

/-- Zero-padded coordinate `Fintype.card n ≤ (j : ℕ)` of `hS.topEigenEncode t x`. -/
theorem IsHermitian.topEigenEncode_apply_of_le {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ)
    (x : EuclideanSpace ℝ n) {j : Fin t} (hj : Fintype.card n ≤ (j : ℕ)) :
    (hS.topEigenEncode t x).ofLp j = 0 := by
  have hnot : ¬ (j : ℕ) < Fintype.card n := not_lt.mpr hj
  simp [hnot]

/-- Continuous `ℝ`-linear decoding map `EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ n`
reconstructing the linear combination of the top `min t (Fintype.card n)` sorted eigenvectors of
`S`. -/
noncomputable def IsHermitian.topEigenDecode {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ) :
    EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦
        ∑ j : Fin t,
          if hj : (j : ℕ) < Fintype.card n then
            y.ofLp j • hS.eigenvectorBasis
              (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩)
          else 0
      map_add' := fun y₁ y₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · exact add_smul (y₁.ofLp j) (y₂.ofLp j) _
        · simp
      map_smul' := fun c y ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · simp [mul_smul]
        · simp }

/-- Definitional formula for `Matrix.IsHermitian.topEigenDecode`. -/
theorem IsHermitian.topEigenDecode_def {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ) :
    (hS.topEigenDecode t : EuclideanSpace ℝ (Fin t) → EuclideanSpace ℝ n) =
      fun y ↦
        ∑ j : Fin t,
          if hj : (j : ℕ) < Fintype.card n then
            y.ofLp j • hS.eigenvectorBasis
              (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩)
          else 0 :=
  rfl

/-- Explicit expansion formula for `hS.topEigenDecode t y`. -/
theorem IsHermitian.topEigenDecode_apply {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ)
    (y : EuclideanSpace ℝ (Fin t)) :
    hS.topEigenDecode t y =
      ∑ j : Fin t,
        if hj : (j : ℕ) < Fintype.card n then
          y.ofLp j • hS.eigenvectorBasis
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩)
        else 0 :=
  rfl

private lemma toEuclideanLin_topEigenProj_eq_sum {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ)
    (x : EuclideanSpace ℝ n) :
    (hS.topEigenProj t).toEuclideanLin x =
      ∑ i ∈ Finset.univ.filter
          (fun i : n ↦
            ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i : ℕ) < t),
        ⟪hS.eigenvectorBasis i, x⟫_ℝ • hS.eigenvectorBasis i := by
  have hsingle : ∀ u : EuclideanSpace ℝ n,
      (vecMulVec u.ofLp (star u.ofLp)).toEuclideanLin x = ⟪u, x⟫_ℝ • u := fun u ↦ by
    ext a
    simp only [toLpLin_apply, WithLp.ofLp_toLp, star_trivial, vecMulVec_mulVec, Pi.smul_apply,
      op_smul_eq_mul, smul_eq_mul, WithLp.ofLp_smul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]
    rw [mul_comm (u.ofLp a)]
    congr 1
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm (u.ofLp b) (x.ofLp b)
  rw [hS.topEigenProj_def, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hsingle (hS.eigenvectorBasis i)

/-- **Dimension-reduction factorization** of `hS.topEigenProj t`: decoding after encoding on
`EuclideanSpace ℝ n` equals the Euclidean action of `hS.topEigenProj t`. -/
@[simp, grind =]
theorem IsHermitian.topEigenDecode_topEigenEncode {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ)
    (x : EuclideanSpace ℝ n) :
    hS.topEigenDecode t (hS.topEigenEncode t x) = (hS.topEigenProj t).toEuclideanLin x := by
  rw [hS.topEigenDecode_apply, toEuclideanLin_topEigenProj_eq_sum]
  exact sum_fin_dite_lt_card_eq_sum_filter t
    (fun j hj ↦ (hS.topEigenEncode t x).ofLp j •
      hS.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩))
    (fun i ↦ ⟪hS.eigenvectorBasis i, x⟫_ℝ • hS.eigenvectorBasis i)
    (fun j hj ↦ by simp [hj])

/-- Encoding is invariant under pre-applying the top-`t` spectral projection:
`hS.topEigenEncode t ((hS.topEigenProj t).toEuclideanLin x) = hS.topEigenEncode t x`. -/
@[simp, grind =]
theorem IsHermitian.topEigenEncode_toEuclideanLin_topEigenProj {S : Matrix n n ℝ}
    (hS : S.IsHermitian) (t : ℕ) (x : EuclideanSpace ℝ n) :
    hS.topEigenEncode t ((hS.topEigenProj t).toEuclideanLin x) = hS.topEigenEncode t x := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  ext j
  simp only [topEigenEncode_apply]
  split_ifs with hj
  · rw [toEuclideanLin_topEigenProj_eq_sum, inner_sum]
    let i₀ : n := e ⟨j.1, hj⟩
    have hi₀ : i₀ ∈ Finset.univ.filter (fun i : n ↦ (e.symm i : ℕ) < t) := by
      simp only [i₀, e, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact j.isLt
    rw [Finset.sum_eq_single i₀]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        hS.eigenvectorBasis.orthonormal.1 i₀, one_pow, mul_one]
    · intro i _ hne
      rw [real_inner_smul_right, hS.eigenvectorBasis.orthonormal.2 hne.symm, mul_zero]
    · intro hmem
      exact (hmem hi₀).elim
  · rfl

private lemma norm_sq_sum_filter_eigenvectorBasis {S : Matrix n n ℝ} (hS : S.IsHermitian)
    (s : Finset n) (c : n → ℝ) :
    ‖∑ i ∈ s, c i • hS.eigenvectorBasis i‖ ^ 2 = ∑ i ∈ s, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hS.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one, sq]
  · intro i' _ hne
    rw [real_inner_smul_left, real_inner_smul_right,
      hS.eigenvectorBasis.orthonormal.2 hne.symm, mul_zero, mul_zero]
  · intro hmem
    exact (hmem hi).elim

/-- The Euclidean norm of `hS.topEigenEncode t x` equals `‖(hS.topEigenProj t).toEuclideanLin x‖`.
-/
theorem IsHermitian.norm_topEigenEncode {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ)
    (x : EuclideanSpace ℝ n) :
    ‖hS.topEigenEncode t x‖ = ‖(hS.topEigenProj t).toEuclideanLin x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, toEuclideanLin_topEigenProj_eq_sum,
    norm_sq_sum_filter_eigenvectorBasis]
  have hlhs :
      (∑ j : Fin t, ‖(hS.topEigenEncode t x).ofLp j‖ ^ 2) =
        ∑ j : Fin t,
          if hj : (j : ℕ) < Fintype.card n then
            ⟪hS.eigenvectorBasis
              (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩), x⟫_ℝ ^ 2
          else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [topEigenEncode_apply, Real.norm_eq_abs, sq_abs]
    split_ifs with hj <;> simp
  rw [hlhs]
  exact sum_fin_dite_lt_card_eq_sum_filter t
    (fun j hj ↦ ⟪hS.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨j.1, hj⟩), x⟫_ℝ ^ 2)
    (fun i ↦ ⟪hS.eigenvectorBasis i, x⟫_ℝ ^ 2)
    (fun _ _ ↦ rfl)

/-- `hS.topEigenEncode t` is nonexpansive: `‖hS.topEigenEncode t x‖ ≤ ‖x‖`. -/
theorem IsHermitian.norm_topEigenEncode_le {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ)
    (x : EuclideanSpace ℝ n) :
    ‖hS.topEigenEncode t x‖ ≤ ‖x‖ := by
  rw [hS.norm_topEigenEncode t x]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [toEuclideanLin_topEigenProj_eq_sum, norm_sq_sum_filter_eigenvectorBasis,
    ← hS.eigenvectorBasis.sum_sq_inner_right x]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _

/-- `hS.topEigenDecode t` is nonexpansive: `‖hS.topEigenDecode t y‖ ≤ ‖y‖`. -/
theorem IsHermitian.norm_topEigenDecode_le {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ)
    (y : EuclideanSpace ℝ (Fin t)) :
    ‖hS.topEigenDecode t y‖ ≤ ‖y‖ := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hdec :
      hS.topEigenDecode t y =
        ∑ i ∈ Finset.univ.filter (fun i : n ↦ (e.symm i : ℕ) < t),
          (if hi : (e.symm i : ℕ) < t then y.ofLp ⟨(e.symm i).1, hi⟩ else 0) •
            hS.eigenvectorBasis i := by
    rw [hS.topEigenDecode_apply]
    exact sum_fin_dite_lt_card_eq_sum_filter t
      (fun j hj ↦ y.ofLp j • hS.eigenvectorBasis (e ⟨j.1, hj⟩))
      (fun i ↦ (if hi : (e.symm i : ℕ) < t then y.ofLp ⟨(e.symm i).1, hi⟩ else 0) •
        hS.eigenvectorBasis i)
      (fun j hj ↦ by
        have hjt : (j : ℕ) < t := j.isLt
        simp only [e, Equiv.symm_apply_apply, hjt, ↓reduceDIte, Fin.eta])
  have hsq :
      (∑ j : Fin t, if _hj : (j : ℕ) < Fintype.card n then ‖y.ofLp j‖ ^ 2 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : n ↦ (e.symm i : ℕ) < t),
          (if hi : (e.symm i : ℕ) < t then y.ofLp ⟨(e.symm i).1, hi⟩ else 0) ^ 2 :=
    sum_fin_dite_lt_card_eq_sum_filter t
      (fun j _ ↦ ‖y.ofLp j‖ ^ 2)
      (fun i ↦ (if hi : (e.symm i : ℕ) < t then y.ofLp ⟨(e.symm i).1, hi⟩ else 0) ^ 2)
      (fun j _ ↦ by
        have hjt : (j : ℕ) < t := j.isLt
        simp only [e, Equiv.symm_apply_apply, hjt, ↓reduceDIte, Fin.eta, Real.norm_eq_abs, sq_abs])
  rw [hdec, norm_sq_sum_filter_eigenvectorBasis, ← hsq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with hj
  · exact le_rfl
  · exact sq_nonneg _

/-- The operator norm of `hS.topEigenEncode t` is at most `1`. -/
theorem IsHermitian.opNorm_topEigenEncode_le {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ) :
    ‖hS.topEigenEncode t‖ ≤ 1 :=
  (hS.topEigenEncode t).opNorm_le_bound zero_le_one fun x ↦ by
    simpa only [one_mul] using hS.norm_topEigenEncode_le t x

/-- The operator norm of `hS.topEigenDecode t` is at most `1`. -/
theorem IsHermitian.opNorm_topEigenDecode_le {S : Matrix n n ℝ} (hS : S.IsHermitian) (t : ℕ) :
    ‖hS.topEigenDecode t‖ ≤ 1 :=
  (hS.topEigenDecode t).opNorm_le_bound zero_le_one fun y ↦ by
    simpa only [one_mul] using hS.norm_topEigenDecode_le t y

end TopEigenEncodeDecode

/-! ### 6. Tail Frobenius Norm Bound under Top-`t` Spectral Truncation -/

section TailFrobeniusBound

open scoped Matrix.Norms.Frobenius

/-- **Tail Frobenius norm bound** under top-`t` spectral truncation: for any positive semidefinite
real matrix `S : Matrix n n ℝ` and `t : ℕ` with `1 ≤ t`,
`‖(1 - hS.isHermitian.topEigenProj t) * S * (1 - hS.isHermitian.topEigenProj t)‖ ≤
S.trace / Real.sqrt t`. -/
theorem PosSemidef.frobenius_norm_one_sub_topEigenProj_mul_le
    {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖(1 - hS.isHermitian.topEigenProj t) * S * (1 - hS.isHermitian.topEigenProj t)‖ ≤
      S.trace / Real.sqrt t := by
  let hSH := hS.isHermitian
  let m := Fintype.card n
  let e : Fin m ≃ n := Fintype.equivOfCardEq (Fintype.card_fin m)
  let U : Matrix n n ℝ := hSH.eigenvectorUnitary
  let P : Matrix n n ℝ := hSH.topEigenProj t
  let Q : Matrix n n ℝ := 1 - P
  have hQ : IsStarProjection Q := (hSH.isStarProjection_topEigenProj t).one_sub
  have hQSQ_herm : (Q * S * Q).IsHermitian := by
    simpa only [hQ.isHermitian.eq] using isHermitian_conjTranspose_mul_mul Q hSH
  have hU_left : Uᴴ * U = 1 := unitary_conjTranspose_mul_self_local hSH
  have hU_right : U * Uᴴ = 1 := unitary_self_mul_conjTranspose_local hSH
  have hQ_diag :
      Q = U * diagonal (fun i : n ↦ if (e.symm i : ℕ) < t then (0 : ℝ) else 1) * Uᴴ := by
    have h1 : (1 : Matrix n n ℝ) = U * 1 * Uᴴ := by rw [Matrix.mul_one, hU_right]
    change 1 - hSH.topEigenProj t = _
    rw [hSH.topEigenProj_eq_conj_diagonal t]
    conv_lhs => lhs; rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : (e.symm i : ℕ) < t <;> simp [e, hi]
    · simp [hij]
  have hQS :
      Q * S =
        U * diagonal (fun i : n ↦ if (e.symm i : ℕ) < t then 0 else hSH.eigenvalues i) * Uᴴ := by
    rw [hQ_diag]
    conv_lhs => rhs; rw [spectral_eq_conj_diagonal_local hSH]
    rw [conj_eigenvectorUnitary_diagonal_mul]
    congr 3
    ext i
    split_ifs <;> simp
  have hQSQ_eq : Q * S * Q = Q * S := hSH.one_sub_topEigenProj_mul_self t
  have hQS_herm : (Q * S).IsHermitian := hQSQ_eq ▸ hQSQ_herm
  have hnorm_sq :
      ‖Q * S * Q‖ ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ t ≤ (k : ℕ)), (hSH.eigenvalues₀ k) ^ 2 := by
    rw [hQSQ_eq, ← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      hQS_herm.eq, hQS, conj_eigenvectorUnitary_diagonal_mul]
    have hsq :
        (fun i : n ↦
          (if (e.symm i : ℕ) < t then 0 else hSH.eigenvalues i) *
            (if (e.symm i : ℕ) < t then 0 else hSH.eigenvalues i)) =
          fun i : n ↦ (if (e.symm i : ℕ) < t then 0 else hSH.eigenvalues i) ^ 2 := by
      ext i
      rw [sq]
    rw [hsq, trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul, trace_diagonal]
    have hbij :
        (∑ i : n, (if (e.symm i : ℕ) < t then 0 else hSH.eigenvalues i) ^ 2) =
          ∑ k : Fin m, (if (k : ℕ) < t then 0 else hSH.eigenvalues₀ k) ^ 2 := by
      refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
      simp [IsHermitian.eigenvalues, e]
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : (k : ℕ) < t
    · have hnot : ¬ t ≤ (k : ℕ) := not_le.mpr hk
      simp [hk, hnot]
    · have hle : t ≤ (k : ℕ) := not_lt.mp hk
      simp [hk, hle]
  have hμ_nn : ∀ k : Fin m, 0 ≤ hSH.eigenvalues₀ k := fun k ↦ by
    have h := hS.eigenvalues_nonneg (e k)
    simpa [IsHermitian.eigenvalues, e] using h
  have htr_eq : S.trace = ∑ k : Fin m, hSH.eigenvalues₀ k := by
    have h := hSH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    rw [h]
    exact Fintype.sum_equiv e.symm _ _ fun i ↦ by simp [IsHermitian.eigenvalues, e]
  have htr_nn : 0 ≤ S.trace := hS.trace_nonneg
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  refine (sq_le_sq₀ (norm_nonneg _) (div_nonneg htr_nn hsqrt_pos.le)).mp ?_
  rw [hnorm_sq, div_pow, Real.sq_sqrt ht_pos.le, le_div_iff₀ ht_pos]
  by_cases htm : m ≤ t
  · have hemp : Finset.univ.filter (fun k : Fin m ↦ t ≤ (k : ℕ)) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      exact k.isLt.trans_le htm
    rw [hemp, Finset.sum_empty, zero_mul]
    exact sq_nonneg _
  · have hlt_m : t < m := not_le.mp htm
    let topSet := Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < t)
    let tailSet := Finset.univ.filter (fun k : Fin m ↦ t ≤ (k : ℕ))
    have hcard_top : topSet.card = t := by
      simpa only [topSet, Nat.min_eq_left hlt_m.le] using card_fin_filter_lt m t
    have htop_le : ∑ j ∈ topSet, hSH.eigenvalues₀ j ≤ S.trace := by
      rw [htr_eq]
      exact Finset.sum_le_univ_sum_of_nonneg hμ_nn
    have htail_le : ∑ k ∈ tailSet, hSH.eigenvalues₀ k ≤ S.trace := by
      rw [htr_eq]
      exact Finset.sum_le_univ_sum_of_nonneg hμ_nn
    have hk_bound : ∀ k ∈ tailSet, (t : ℝ) * hSH.eigenvalues₀ k ≤ S.trace := by
      intro k hk
      have htk : t ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
      have hsum_const : (t : ℝ) * hSH.eigenvalues₀ k = ∑ _j ∈ topSet, hSH.eigenvalues₀ k := by
        rw [Finset.sum_const, hcard_top, nsmul_eq_mul]
      rw [hsum_const]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans htop_le
      have hjt : (j : ℕ) < t := (Finset.mem_filter.mp hj).2
      exact hSH.eigenvalues₀_antitone (Fin.le_def.mpr (hjt.le.trans htk))
    calc (∑ k ∈ tailSet, (hSH.eigenvalues₀ k) ^ 2) * (t : ℝ)
        = ∑ k ∈ tailSet, ((t : ℝ) * hSH.eigenvalues₀ k) * hSH.eigenvalues₀ k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ tailSet, S.trace * hSH.eigenvalues₀ k :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hk_bound k hk) (hμ_nn k)
      _ = S.trace * ∑ k ∈ tailSet, hSH.eigenvalues₀ k := (Finset.mul_sum ..).symm
      _ ≤ S.trace * S.trace := mul_le_mul_of_nonneg_left htail_le htr_nn
      _ = S.trace ^ 2 := (sq _).symm

/-- Unit-trace specialization of `PosSemidef.frobenius_norm_one_sub_topEigenProj_mul_le`: if
`S` is positive semidefinite with `S.trace ≤ 1` and `1 ≤ t`, then
`‖(1 - hS.isHermitian.topEigenProj t) * S * (1 - hS.isHermitian.topEigenProj t)‖ ≤
1 / Real.sqrt t`. -/
theorem PosSemidef.frobenius_norm_one_sub_topEigenProj_mul_le_of_trace_le_one
    {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : S.PosSemidef)
    (htr : S.trace ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    ‖(1 - hS.isHermitian.topEigenProj t) * S * (1 - hS.isHermitian.topEigenProj t)‖ ≤
      1 / Real.sqrt t :=
  (hS.frobenius_norm_one_sub_topEigenProj_mul_le ht).trans
    (div_le_div_of_nonneg_right htr (Real.sqrt_nonneg t))

end TailFrobeniusBound

/-! ### 7. standard Lean axioms Sharpness and Nontrivial Evaluation Witnesses on `Fin 2` -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Sharpness of the `A.PosSemidef` hypothesis in `PosSemidef.frobenius_norm_le_of_sub_posSemidef`:
on `Matrix (Fin 2) (Fin 2) ℝ`, `A = -1` and `B = 0` are symmetric with `B` and `B - A` positive
semidefinite, yet `¬ A.PosSemidef` and `‖B‖ < ‖A‖`. -/
theorem exists_sub_posSemidef_frobenius_norm_lt_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHermitian ∧ B.PosSemidef ∧ (B - A).PosSemidef ∧ ¬ A.PosSemidef ∧ ‖B‖ < ‖A‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := -1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hA_herm : A.IsHermitian := isHermitian_one.neg
  have hB_psd : B.PosSemidef := PosSemidef.zero
  have hBA_psd : (B - A).PosSemidef := by
    simpa [A, B] using (PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
  have hnotA : ¬ A.PosSemidef := by
    intro hpsd
    have htr := hpsd.trace_nonneg
    have htrA : A.trace = -2 := by
      simp [A]
    linarith
  have hnormB : ‖B‖ = 0 := norm_zero
  have hnormA_pos : 0 < ‖A‖ := by
    rw [norm_pos_iff]
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [A] at h00
  exact ⟨A, B, hA_herm, hB_psd, hBA_psd, hnotA, hnormB ▸ hnormA_pos⟩

/-- Nontrivial `Fin 2` evaluation of top-`1` spectral truncation on the unit-trace isotropic
positive semidefinite matrix `S = (2⁻¹ : ℝ) • 1`: `S.PosSemidef`, `S.trace = 1`,
`(hS.isHermitian.topEigenProj 1).rank = 1`, and
`‖(1 - hS.isHermitian.topEigenProj 1) * S * (1 - hS.isHermitian.topEigenProj 1)‖ = 2⁻¹`. -/
theorem exists_posSemidef_topEigenProj_fin_two :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef),
      S = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        S.trace = 1 ∧
        (hS.isHermitian.topEigenProj 1).rank = 1 ∧
        ‖(1 - hS.isHermitian.topEigenProj 1) * S * (1 - hS.isHermitian.topEigenProj 1)‖ = 2⁻¹ := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • 1
  have hS : S.PosSemidef := PosSemidef.one.smul (by norm_num)
  have htr : S.trace = 1 := by
    simp [S]
  have hrk : (hS.isHermitian.topEigenProj 1).rank = 1 := by
    rw [hS.isHermitian.rank_topEigenProj 1, Fintype.card_fin]
    norm_num
  let P : Matrix (Fin 2) (Fin 2) ℝ := hS.isHermitian.topEigenProj 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1 - P
  have hP : IsStarProjection P := hS.isHermitian.isStarProjection_topEigenProj 1
  have hQ : IsStarProjection Q := hP.one_sub
  have hQ_tr : Q.trace = 1 := by
    have hP_tr : P.trace = 1 := by
      have h := isStarProjection_trace_eq_rank hP
      rw [hrk, Nat.cast_one] at h
      exact h
    simp only [Q, trace_sub, trace_one, Fintype.card_fin, Nat.cast_ofNat, hP_tr]
    norm_num
  have hQ_norm : ‖Q‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      hQ.isHermitian.eq, hQ.isIdempotentElem.eq, hQ_tr, one_pow]
  have hQSQ : Q * S * Q = (2⁻¹ : ℝ) • Q := by
    simp only [S, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ.isIdempotentElem.eq]
  have hnorm : ‖Q * S * Q‖ = 2⁻¹ := by
    rw [hQSQ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hQ_norm, mul_one]
  exact ⟨S, hS, rfl, htr, hrk, hnorm⟩

end Witnesses

end Matrix


