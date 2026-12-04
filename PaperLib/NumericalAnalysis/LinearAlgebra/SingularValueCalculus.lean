module

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Kronecker Square Roots, Singular-Value Perturbations, and Sparse Triangular Norms

Reusable matrix-analytic calculus over `ℝ` and `RCLike 𝕜` for preconditioned Kronecker and
saddle-point operators:

1. **Kronecker Loewner monotonicity and square roots**: Loewner order preservation
   `A₁ ⊗ₖ B₁ ≤ A₂ ⊗ₖ B₂` for PSD matrices, `CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B`,
   and `(hA.kronecker hB).invSqrt = hA.invSqrt ⊗ₖ hB.invSqrt`.
2. **Minimum singular-value perturbation and Kronecker multiplicativity**: rectangular Weyl bound
   `σ_min(A + B) ≥ σ_min(B) - ‖A‖`, transpose invariance `σ_min(Aᵀ) = σ_min(A)`, left-factor
   inequality `σ_min(S * A) ≥ σ_min(S) * σ_min(A)`, rectangular Kronecker identity
   `σ_min(A ⊗ₖ B) = σ_min(A) * σ_min(B)`, SPD square-root spectrum and `κ₂(M^{1/2}) = √κ₂(M)`,
   and the congruence identity `λ_min(Z * W * Zᵀ) = σ_min(Z * W^{1/2}) ^ 2`.
3. **1-sparse disjoint-support norm bound**: if `L` has at most one nonzero entry per row and per
   column and `L` has disjoint support from `Lᵀ`, then `‖L‖ ≤ ‖L + Lᵀ‖`.

## Main declarations

- `Matrix.kronecker_le_kronecker_of_nonneg`, `Matrix.PosSemidef.cfcSqrt_kronecker`,
  `Matrix.PosDef.invSqrt_kronecker`.
- `Matrix.minSingularValue_le_add_add_opNorm`, `Matrix.minSingularValue_sub_opNorm_le_add`,
  `Matrix.minSingularValue_conjTranspose`, `Matrix.minSingularValue_transpose`,
  `Matrix.minSingularValue_mul_ge`, `Matrix.minSingularValue_kronecker`.
- `Matrix.PosDef.posDef_sqrt`, `Matrix.PosDef.sq_minSingularValue_sqrt`,
  `Matrix.PosDef.minSingularValue_sqrt`, `Matrix.PosDef.opNorm_sqrt`,
  `Matrix.PosDef.minEigenvalue_eq_minSingularValue`, `Matrix.PosDef.spectralCond_sqrt`,
  `Matrix.minSingularValue_posDef_sqrt_mul_ge`,
  `Matrix.PosDef.minEigenvalue_mul_mul_transpose_eq_sq_minSingularValue_right`,
  `Matrix.PosDef.minEigenvalue_mul_mul_transpose_eq_sq_minSingularValue`.
- `Matrix.l2_opNorm_le_add_transpose_of_sparse`.
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Kronecker Loewner Monotonicity and Square Roots -/

section KroneckerPosDefSqrt

/-- Loewner monotonicity of Kronecker products on positive semidefinite matrices: if `0 ≤ A₁ ≤ A₂`
and `0 ≤ B₁ ≤ B₂`, then `A₁ ⊗ₖ B₁ ≤ A₂ ⊗ₖ B₂`. -/
theorem kronecker_le_kronecker_of_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {A₁ A₂ : Matrix m m 𝕜} {B₁ B₂ : Matrix n n 𝕜}
    (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    A₁ ⊗ₖ B₁ ≤ A₂ ⊗ₖ B₂ := by
  have hB₂ : B₂.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hB₁.trans hB)
  have hA₁' : A₁.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hA₁
  rw [Matrix.le_iff] at hA hB ⊢
  have hdiff : A₂ ⊗ₖ B₂ - A₁ ⊗ₖ B₁ = (A₂ - A₁) ⊗ₖ B₂ + A₁ ⊗ₖ (B₂ - B₁) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply]
    ring
  rw [hdiff]
  exact (hA.kronecker hB₂).add (hA₁'.kronecker hB)

/-- Continuous-functional-calculus square root commutes with Kronecker products of positive
semidefinite matrices: `CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B`. -/
theorem PosSemidef.cfcSqrt_kronecker {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let _decm : DecidableEq m := Classical.decEq m
    let _decn : DecidableEq n := Classical.decEq n
    CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B := by
  classical
  have hSA : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hSB : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hSAB_nn : 0 ≤ CFC.sqrt A ⊗ₖ CFC.sqrt B :=
    Matrix.nonneg_iff_posSemidef.mpr (hSA.kronecker hSB)
  have hAB_nn : 0 ≤ A ⊗ₖ B := Matrix.nonneg_iff_posSemidef.mpr (hA.kronecker hB)
  refine (CFC.sqrt_eq_iff (A ⊗ₖ B) (CFC.sqrt A ⊗ₖ CFC.sqrt B) hAB_nn hSAB_nn).mpr ?_
  rw [← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA),
    CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB)]

/-- Kronecker multiplicativity of `Matrix.PosDef.invSqrt`:
`(hA.kronecker hB).invSqrt = hA.invSqrt ⊗ₖ hB.invSqrt`. -/
theorem PosDef.invSqrt_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (hA.kronecker hB).invSqrt = hA.invSqrt ⊗ₖ hB.invSqrt := by
  rw [PosDef.invSqrt_def, PosDef.invSqrt_def, PosDef.invSqrt_def,
    hA.posSemidef.cfcSqrt_kronecker hB.posSemidef, inv_kronecker]

end KroneckerPosDefSqrt

/-! ### 2. Minimum Singular-Value Perturbation, Kronecker Multiplicativity, and Congruences -/

section SingularValueCalculus

/-- **Weyl singular-value triangle inequality**: `σ_min(B) ≤ σ_min(A + B) + ‖A‖` for all
rectangular matrices `A, B : Matrix m n 𝕜` over `RCLike 𝕜`. -/
theorem minSingularValue_le_add_add_opNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n 𝕜) :
    B.minSingularValue ≤ (A + B).minSingularValue + ‖A‖ := by
  by_cases hn : IsEmpty n
  · rw [minSingularValue_of_isEmpty (A := B), minSingularValue_of_isEmpty (A := A + B), zero_add]
    exact norm_nonneg A
  · have : Nonempty n := not_isEmpty_iff.mp hn
    let T := (A + B).toEuclideanLin
    let k : ℕ := Fintype.card n - 1
    have hk : k < Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
      rw [finrank_euclideanSpace]
      exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let x : EuclideanSpace 𝕜 n := T.rightSingularBasis ⟨k, hk⟩
    have hx_norm : ‖x‖ = 1 := T.rightSingularBasis.norm_eq_one _
    have hTx_norm : ‖T x‖ = (A + B).minSingularValue := by
      rw [T.apply_rightSingularBasis, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (T.singularValues_nonneg _), minSingularValue_def]
      by_cases hσ : T.singularValues k = 0
      · rw [hσ, zero_mul]
      · have h1 := T.orthonormal_leftSingularVector.1 ⟨⟨k, hk⟩, hσ⟩
        rw [h1, mul_one]
    have hBx : B.minSingularValue ≤ ‖B.toEuclideanLin x‖ := by
      simpa only [hx_norm, mul_one] using B.minSingularValue_mul_norm_le x
    have hAx : ‖A.toEuclideanLin x‖ ≤ ‖A‖ := by
      change ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ x.ofLp)‖ ≤ ‖A‖
      simpa only [hx_norm, mul_one] using A.l2_opNorm_mulVec x
    have htri : ‖B.toEuclideanLin x‖ ≤ ‖T x‖ + ‖A.toEuclideanLin x‖ := by
      have hsub : B.toEuclideanLin x = T x - A.toEuclideanLin x :=
        WithLp.ofLp_injective 2 <| by
          change B *ᵥ x.ofLp = (A + B) *ᵥ x.ofLp - A *ᵥ x.ofLp
          rw [add_mulVec, add_sub_cancel_left]
      rw [hsub]; exact norm_sub_le _ _
    linarith

/-- **Rectangular singular-value perturbation**:
`σ_min(B) - ‖A‖ ≤ σ_min(A + B)` for all `A, B : Matrix m n 𝕜`. -/
theorem minSingularValue_sub_opNorm_le_add {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n 𝕜) :
    B.minSingularValue - ‖A‖ ≤ (A + B).minSingularValue :=
  sub_le_iff_le_add.mpr (minSingularValue_le_add_add_opNorm A B)

/-- For any square matrix `A : Matrix n n 𝕜` over `RCLike 𝕜`, `σ_min(Aᴴ) = σ_min(A)`. -/
@[simp]
theorem minSingularValue_conjTranspose {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : Aᴴ.minSingularValue = A.minSingularValue := by
  rw [minSingularValue_def, minSingularValue_def, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

/-- For any square real matrix `A : Matrix n n ℝ`, `σ_min(Aᵀ) = σ_min(A)`. -/
@[simp]
theorem minSingularValue_transpose {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Aᵀ.minSingularValue = A.minSingularValue := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using minSingularValue_conjTranspose A

/-- Left multiplication by a matrix `S` multiplies minimum singular values at least by `σ_min(S)`:
`σ_min(S) * σ_min(A) ≤ σ_min(S * A)` whenever `S : Matrix p m 𝕜` and `A : Matrix m n 𝕜`. -/
theorem minSingularValue_mul_ge {p m n 𝕜 : Type*} [RCLike 𝕜] [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (S : Matrix p m 𝕜) (A : Matrix m n 𝕜) :
    S.minSingularValue * A.minSingularValue ≤ (S * A).minSingularValue := by
  by_cases hn : IsEmpty n
  · rw [minSingularValue_of_isEmpty (A := A), mul_zero]
    exact (S * A).minSingularValue_nonneg
  · have : Nonempty n := not_isEmpty_iff.mp hn
    let T := (S * A).toEuclideanLin
    let k : ℕ := Fintype.card n - 1
    have hk : k < Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
      rw [finrank_euclideanSpace]
      exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let x : EuclideanSpace 𝕜 n := T.rightSingularBasis ⟨k, hk⟩
    have hx_norm : ‖x‖ = 1 := T.rightSingularBasis.norm_eq_one _
    have hTx_norm : ‖T x‖ = (S * A).minSingularValue := by
      rw [T.apply_rightSingularBasis, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (T.singularValues_nonneg _), minSingularValue_def]
      by_cases hσ : T.singularValues k = 0
      · rw [hσ, zero_mul]
      · rw [T.orthonormal_leftSingularVector.1 ⟨⟨k, hk⟩, hσ⟩, mul_one]
    have hSAx : T x = S.toEuclideanLin (A.toEuclideanLin x) :=
      WithLp.ofLp_injective 2 (by change (S * A) *ᵥ x.ofLp = S *ᵥ (A *ᵥ x.ofLp); rw [mulVec_mulVec])
    have h1 := S.minSingularValue_mul_norm_le (A.toEuclideanLin x)
    have h2 := A.minSingularValue_mul_norm_le x
    rw [hx_norm, mul_one] at h2
    calc S.minSingularValue * A.minSingularValue
        ≤ S.minSingularValue * ‖A.toEuclideanLin x‖ :=
          mul_le_mul_of_nonneg_left h2 S.minSingularValue_nonneg
      _ ≤ ‖S.toEuclideanLin (A.toEuclideanLin x)‖ := h1
      _ = (S * A).minSingularValue := by rw [← hSAx, hTx_norm]

private lemma minSingularValue_sq_smul_one_le_conjTranspose_mul_self
    {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    (A.minSingularValue ^ 2 : ℝ) • (1 : Matrix n n 𝕜) ≤ Aᴴ * A := by
  classical
  rw [Matrix.le_iff]
  have hherm : (Aᴴ * A - (A.minSingularValue ^ 2 : ℝ) • (1 : Matrix n n 𝕜)).IsHermitian := by
    refine (isHermitian_conjTranspose_mul_self A).sub (IsHermitian.ext fun i j ↦ ?_)
    by_cases hij : i = j
    · subst hij
      simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    · simp [RCLike.real_smul_eq_coe_smul (K := 𝕜), hij, Ne.symm hij]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun c ↦ ?_
  let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 c
  have h1 : dotProduct (star c) ((Aᴴ * A) *ᵥ c) = (‖A.toEuclideanLin x‖ ^ 2 : 𝕜) := by
    have hi := A.inner_toEuclideanLin_toEuclideanLin (1 : Matrix m m 𝕜) x
    rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K,
      EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_one] at hi
    dsimp only [toEuclideanLin]
    rw [hi, dotProduct_comm]
    rfl
  have h2 : dotProduct (star c) (((A.minSingularValue ^ 2 : ℝ) • (1 : Matrix n n 𝕜)) *ᵥ c) =
      ((A.minSingularValue ^ 2 * ‖x‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct (x := x) (y := x),
      inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [sub_mulVec, dotProduct_sub, h1, h2, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub,
    RCLike.nonneg_iff, RCLike.ofReal_re, RCLike.ofReal_im]
  exact ⟨sub_nonneg.mpr (A.sq_minSingularValue_mul_norm_sq_le x), rfl⟩

/-- **Rectangular Kronecker minimum singular value**:
`σ_min(A ⊗ₖ B) = σ_min(A) * σ_min(B)` for all `A : Matrix m n 𝕜`, `B : Matrix p q 𝕜`. -/
theorem minSingularValue_kronecker {m n p q 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] [DecidableEq n] [DecidableEq q]
    (A : Matrix m n 𝕜) (B : Matrix p q 𝕜) :
    (A ⊗ₖ B).minSingularValue = A.minSingularValue * B.minSingularValue := by
  by_cases hn : IsEmpty n
  · rw [minSingularValue_of_isEmpty (A := A ⊗ₖ B), minSingularValue_of_isEmpty (A := A), zero_mul]
  by_cases hq : IsEmpty q
  · rw [minSingularValue_of_isEmpty (A := A ⊗ₖ B), minSingularValue_of_isEmpty (A := B), mul_zero]
  have hn' : Nonempty n := not_isEmpty_iff.mp hn
  have hq' : Nonempty q := not_isEmpty_iff.mp hq
  refine le_antisymm ?_ ?_
  · let TA := A.toEuclideanLin
    let TB := B.toEuclideanLin
    let kA : ℕ := Fintype.card n - 1
    let kB : ℕ := Fintype.card q - 1
    have hkA : kA < Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    have hkB : kB < Module.finrank 𝕜 (EuclideanSpace 𝕜 q) := by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let u := TA.rightSingularBasis ⟨kA, hkA⟩
    let v := TB.rightSingularBasis ⟨kB, hkB⟩
    have hu1 : ‖u‖ = 1 := TA.rightSingularBasis.norm_eq_one _
    have hv1 : ‖v‖ = 1 := TB.rightSingularBasis.norm_eq_one _
    have hAu : ‖TA u‖ = A.minSingularValue := by
      rw [TA.apply_rightSingularBasis, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (TA.singularValues_nonneg _), minSingularValue_def]
      by_cases hσ : TA.singularValues kA = 0
      · rw [hσ, zero_mul]
      · rw [TA.orthonormal_leftSingularVector.1 ⟨⟨kA, hkA⟩, hσ⟩, mul_one]
    have hBv : ‖TB v‖ = B.minSingularValue := by
      rw [TB.apply_rightSingularBasis, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (TB.singularValues_nonneg _), minSingularValue_def]
      by_cases hσ : TB.singularValues kB = 0
      · rw [hσ, zero_mul]
      · rw [TB.orthonormal_leftSingularVector.1 ⟨⟨kB, hkB⟩, hσ⟩, mul_one]
    let w : EuclideanSpace 𝕜 (n × q) := WithLp.toLp 2 fun jq ↦ u.ofLp jq.1 * v.ofLp jq.2
    have hw1 : ‖w‖ = 1 := by
      have hw_sq : ‖w‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
        calc ∑ j : n, ∑ s : q, ‖w.ofLp (j, s)‖ ^ 2
            = ∑ j : n, ∑ s : q, ‖u.ofLp j‖ ^ 2 * ‖v.ofLp s‖ ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by
                change ‖u.ofLp j * v.ofLp s‖ ^ 2 = _; rw [norm_mul, mul_pow]
          _ = (∑ j : n, ‖u.ofLp j‖ ^ 2) * ∑ s : q, ‖v.ofLp s‖ ^ 2 := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = 1 := by
              rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, hu1, hv1]
              norm_num
      exact (sq_eq_one_iff.mp hw_sq).resolve_right (by linarith [norm_nonneg w])
    have hact (ip : m × p) : ((A ⊗ₖ B).toEuclideanLin w).ofLp ip =
        (TA u).ofLp ip.1 * (TB v).ofLp ip.2 := by
      dsimp only [TA, TB]
      simp only [toLpLin_apply, mulVec, dotProduct, kroneckerMap_apply, WithLp.ofLp_toLp, w,
        ← Finset.univ_product_univ, Finset.sum_product]
      calc ∑ x : n, ∑ y : q, A ip.1 x * B ip.2 y * (u.ofLp x * v.ofLp y)
          = ∑ x : n, ∑ y : q, (A ip.1 x * u.ofLp x) * (B ip.2 y * v.ofLp y) :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
        _ = ∑ x : n, (A ip.1 x * u.ofLp x) * ∑ y : q, B ip.2 y * v.ofLp y :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ x : n, A ip.1 x * u.ofLp x) * ∑ y : q, B ip.2 y * v.ofLp y :=
            (Finset.sum_mul _ _ _).symm
    have hABw : ‖(A ⊗ₖ B).toEuclideanLin w‖ = A.minSingularValue * B.minSingularValue := by
      refine (sq_eq_sq₀ (norm_nonneg _)
        (mul_nonneg A.minSingularValue_nonneg B.minSingularValue_nonneg)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product]
      calc ∑ i : m, ∑ r : p, ‖((A ⊗ₖ B).toEuclideanLin w).ofLp (i, r)‖ ^ 2
          = (∑ i : m, ‖(TA u).ofLp i‖ ^ 2) * ∑ r : p, ‖(TB v).ofLp r‖ ^ 2 := by
            simp_rw [hact, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (A.minSingularValue * B.minSingularValue) ^ 2 := by
            rw [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, hAu, hBv, mul_pow]
    simpa only [hABw, hw1, mul_one] using (A ⊗ₖ B).minSingularValue_mul_norm_le w
  · classical
    have hA_lo : (A.minSingularValue ^ 2 : ℝ) • (1 : Matrix n n 𝕜) ≤ Aᴴ * A :=
      minSingularValue_sq_smul_one_le_conjTranspose_mul_self A
    have hB_lo : (B.minSingularValue ^ 2 : ℝ) • (1 : Matrix q q 𝕜) ≤ Bᴴ * B :=
      minSingularValue_sq_smul_one_le_conjTranspose_mul_self B
    have hA_nn : (0 : Matrix n n 𝕜) ≤ (A.minSingularValue ^ 2 : ℝ) • (1 : Matrix n n 𝕜) :=
      Matrix.nonneg_iff_posSemidef.mpr (PosSemidef.one.smul (sq_nonneg _))
    have hB_nn : (0 : Matrix q q 𝕜) ≤ (B.minSingularValue ^ 2 : ℝ) • (1 : Matrix q q 𝕜) :=
      Matrix.nonneg_iff_posSemidef.mpr (PosSemidef.one.smul (sq_nonneg _))
    have hkron_le := kronecker_le_kronecker_of_nonneg hA_nn hA_lo hB_nn hB_lo
    have hlhs : ((A.minSingularValue ^ 2 : ℝ) • (1 : Matrix n n 𝕜)) ⊗ₖ
        ((B.minSingularValue ^ 2 : ℝ) • (1 : Matrix q q 𝕜)) =
        ((A.minSingularValue * B.minSingularValue) ^ 2 : ℝ) • (1 : Matrix (n × q) (n × q) 𝕜) := by
      rw [smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]; ring_nf
    have hrhs : (Aᴴ * A) ⊗ₖ (Bᴴ * B) = (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) := by
      rw [mul_kronecker_mul, conjTranspose_kronecker]
    rw [hlhs, hrhs] at hkron_le
    let TAB := (A ⊗ₖ B).toEuclideanLin
    let kAB : ℕ := Fintype.card (n × q) - 1
    have hkAB : kAB < Module.finrank 𝕜 (EuclideanSpace 𝕜 (n × q)) := by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let w := TAB.rightSingularBasis ⟨kAB, hkAB⟩
    have hw1 : ‖w‖ = 1 := TAB.rightSingularBasis.norm_eq_one _
    have hTABw : ‖TAB w‖ = (A ⊗ₖ B).minSingularValue := by
      rw [TAB.apply_rightSingularBasis, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (TAB.singularValues_nonneg _), minSingularValue_def]
      by_cases hσ : TAB.singularValues kAB = 0
      · rw [hσ, zero_mul]
      · rw [TAB.orthonormal_leftSingularVector.1 ⟨⟨kAB, hkAB⟩, hσ⟩, mul_one]
    have hquad : RCLike.re (dotProduct (star w.ofLp)
        ((((A.minSingularValue * B.minSingularValue) ^ 2 : ℝ) •
          (1 : Matrix (n × q) (n × q) 𝕜)) *ᵥ w.ofLp)) ≤
        RCLike.re (dotProduct (star w.ofLp) (((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) *ᵥ w.ofLp)) := by
      have hpsd := (Matrix.le_iff.mp hkron_le).dotProduct_mulVec_nonneg w.ofLp
      rw [sub_mulVec, dotProduct_sub] at hpsd
      have hsub := (RCLike.nonneg_iff.mp hpsd).1
      rw [map_sub, sub_nonneg] at hsub
      exact hsub
    have hlhs_eval : RCLike.re (dotProduct (star w.ofLp)
        ((((A.minSingularValue * B.minSingularValue) ^ 2 : ℝ) •
          (1 : Matrix (n × q) (n × q) 𝕜)) *ᵥ w.ofLp)) =
        (A.minSingularValue * B.minSingularValue) ^ 2 := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct (x := w) (y := w),
        inner_self_eq_norm_sq_to_K, hw1, RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re]
    have hrhs_eval : RCLike.re (dotProduct (star w.ofLp) (((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) *ᵥ w.ofLp)) =
        (A ⊗ₖ B).minSingularValue ^ 2 := by
      have hi := (A ⊗ₖ B).inner_toEuclideanLin_toEuclideanLin (1 : Matrix (m × p) (m × p) 𝕜) w
      rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K, hTABw] at hi
      have hdot : dotProduct (star w.ofLp) (((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) *ᵥ w.ofLp) =
          ⟪w, ((A ⊗ₖ B)ᴴ * (1 : Matrix (m × p) (m × p) 𝕜) * (A ⊗ₖ B)).toEuclideanLin w⟫_𝕜 := by
        rw [Matrix.mul_one, dotProduct_comm, EuclideanSpace.inner_eq_star_dotProduct]; rfl
      rw [hdot, ← hi, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hlhs_eval, hrhs_eval] at hquad
    exact (sq_le_sq₀ (mul_nonneg A.minSingularValue_nonneg B.minSingularValue_nonneg)
      (A ⊗ₖ B).minSingularValue_nonneg).mp hquad

/-- Positive definiteness of `CFC.sqrt M` when `M : Matrix n n ℝ` is positive definite. -/
theorem PosDef.posDef_sqrt {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosDef) :
    let _dec : DecidableEq n := Classical.decEq n
    (CFC.sqrt M).PosDef := by
  classical
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).posDef_iff_isUnit.mpr
    (hM.isStrictlyPositive.isUnit_cfcSqrt M)

/-- For positive definite `M : Matrix n n ℝ`, `σ_min(CFC.sqrt M) ^ 2 = λ_min(M)`. -/
theorem PosDef.sq_minSingularValue_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).minSingularValue ^ 2 = hM.isHermitian.isSymm.minEigenvalue := by
  by_cases hn : IsEmpty n
  · rw [minSingularValue_of_isEmpty, IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty,
      sq, mul_zero]
  have : Nonempty n := not_isEmpty_iff.mp hn
  let S := CFC.sqrt M
  have hS_pos : S.PosDef := hM.posDef_sqrt
  have hSS : Sᵀ * S = M := by
    rw [hS_pos.isHermitian.isSymm.eq]
    exact CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hS_unit : IsUnit S := hS_pos.isUnit
  have hmin_ge : S.minSingularValue ^ 2 ≤ hM.isHermitian.isSymm.minEigenvalue := by
    obtain ⟨v, hv1, heig⟩ := hM.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have hx1 : ‖x‖ = 1 := (sq_eq_one_iff.mp (by
      rw [EuclideanSpace.real_norm_sq_eq]; simpa [dotProduct, sq] using hv1)).resolve_right
      (by linarith [norm_nonneg x])
    have hnormSx : ‖S.toEuclideanLin x‖ ^ 2 = hM.isHermitian.isSymm.minEigenvalue := by
      have hi : ‖S.toEuclideanLin x‖ ^ 2 = ⟪x, M.toEuclideanLin x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        have hq := S.inner_toEuclideanLin_toEuclideanLin 1 x
        rwa [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
          conjTranspose_eq_transpose_of_trivial, hSS] at hq
      rw [hi, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change dotProduct (M *ᵥ v) v = _
      rw [heig, smul_dotProduct, smul_eq_mul, hv1, mul_one]
    have hle := S.sq_minSingularValue_mul_norm_sq_le x
    rwa [hx1, one_pow, mul_one, hnormSx] at hle
  have hmin_le : hM.isHermitian.isSymm.minEigenvalue ≤ S.minSingularValue ^ 2 := by
    let T := S.toEuclideanLin
    let k : ℕ := Fintype.card n - 1
    have hk : k < Module.finrank ℝ (EuclideanSpace ℝ n) := by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let x : EuclideanSpace ℝ n := T.rightSingularBasis ⟨k, hk⟩
    have hx1 : ‖x‖ = 1 := T.rightSingularBasis.norm_eq_one _
    have hTx : ‖T x‖ = S.minSingularValue := by
      rw [T.apply_rightSingularBasis, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (T.singularValues_nonneg _), minSingularValue_def]
      have hpos : T.singularValues k ≠ 0 := by
        have hinj : Function.Injective S.toEuclideanLin := fun a b hab ↦
          WithLp.ofLp_injective 2
            ((mulVec_injective_iff_isUnit.mpr hS_unit) (congrArg WithLp.ofLp hab))
        change S.toEuclideanLin.singularValues (Fintype.card n - 1) ≠ 0
        rw [← minSingularValue_def S]
        exact (S.minSingularValue_pos_iff.mpr ⟨‹Nonempty n›, hinj⟩).ne'
      rw [T.orthonormal_leftSingularVector.1 ⟨⟨k, hk⟩, hpos⟩, mul_one]
    have hi : ‖T x‖ ^ 2 = dotProduct x.ofLp (M *ᵥ x.ofLp) := by
      rw [← real_inner_self_eq_norm_sq]
      have hq := S.inner_toEuclideanLin_toEuclideanLin 1 x
      rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        conjTranspose_eq_transpose_of_trivial, hSS] at hq
      simpa [T, toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm] using hq
    have hray := hM.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x.ofLp
    have hdot1 : dotProduct x.ofLp x.ofLp = 1 := by
      have hnorm_sq : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hnorm_sq
      simpa [dotProduct, sq] using hnorm_sq
    rw [hdot1, mul_one, ← hi, hTx] at hray
    exact hray
  exact le_antisymm hmin_ge hmin_le

/-- For positive definite `M : Matrix n n ℝ`, `σ_min(M^{1/2}) = √(λ_min(M))`. -/
theorem PosDef.minSingularValue_sqrt {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) :
    (CFC.sqrt M).minSingularValue = Real.sqrt hM.isHermitian.isSymm.minEigenvalue := by
  rw [← hM.sq_minSingularValue_sqrt, Real.sqrt_sq (minSingularValue_nonneg _)]

/-- For positive definite `M : Matrix n n ℝ`, `‖CFC.sqrt M‖ = √(λ_max(M))`. -/
theorem PosDef.opNorm_sqrt {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosDef) :
    ‖CFC.sqrt M‖ = Real.sqrt hM.isHermitian.isSymm.maxEigenvalue := by
  by_cases hn : IsEmpty n
  · have hM0 : M = 0 := Subsingleton.elim M 0
    subst hM0
    rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty, Real.sqrt_zero,
      Subsingleton.elim (CFC.sqrt (0 : Matrix n n ℝ)) 0, norm_zero]
  have : Nonempty n := not_isEmpty_iff.mp hn
  let S := CFC.sqrt M
  have hS_pos : S.PosDef := hM.posDef_sqrt
  have hSS : Sᴴ * S = M := by
    rw [conjTranspose_eq_transpose_of_trivial, hS_pos.isHermitian.isSymm.eq]
    exact CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hsq : ‖S‖ ^ 2 = hM.isHermitian.isSymm.maxEigenvalue := by
    rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, hSS, hM.posSemidef.maxEigenvalue_eq_l2_opNorm]
    rfl
  rw [← hsq, Real.sqrt_sq (norm_nonneg S)]

/-- For any positive definite matrix `S : Matrix n n ℝ`, `λ_min(S) = σ_min(S)`. -/
theorem PosDef.minEigenvalue_eq_minSingularValue {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) :
    hS.isHermitian.isSymm.minEigenvalue = S.minSingularValue := by
  by_cases hn : IsEmpty n
  · rw [minSingularValue_of_isEmpty, IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]
  have : Nonempty n := not_isEmpty_iff.mp hn
  have hS_symm := hS.isHermitian.isSymm
  refine le_antisymm ?_ ?_
  · let T := S.toEuclideanLin
    let k : ℕ := Fintype.card n - 1
    have hk : k < Module.finrank ℝ (EuclideanSpace ℝ n) := by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let x : EuclideanSpace ℝ n := T.rightSingularBasis ⟨k, hk⟩
    have hx1 : ‖x‖ = 1 := T.rightSingularBasis.norm_eq_one _
    have hTx : ‖T x‖ = S.minSingularValue := by
      rw [T.apply_rightSingularBasis, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (T.singularValues_nonneg _), minSingularValue_def]
      by_cases hσ : T.singularValues k = 0
      · rw [hσ, zero_mul]
      · rw [T.orthonormal_leftSingularVector.1 ⟨⟨k, hk⟩, hσ⟩, mul_one]
    have hdot1 : dotProduct x.ofLp x.ofLp = 1 := by
      have hnorm_sq : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hnorm_sq
      simpa [dotProduct, sq] using hnorm_sq
    have hray := hS_symm.minEigenvalue_mul_dotProduct_le x.ofLp
    rw [hdot1, mul_one] at hray
    have hcs : dotProduct x.ofLp (S *ᵥ x.ofLp) ≤ S.minSingularValue := by
      calc dotProduct x.ofLp (S *ᵥ x.ofLp)
          = ⟪x, T x⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
        _ ≤ ‖x‖ * ‖T x‖ := real_inner_le_norm x (T x)
        _ = S.minSingularValue := by rw [hx1, hTx, one_mul]
    exact hray.trans hcs
  · obtain ⟨v, hv1, heig⟩ := hS_symm.exists_unit_eigenvector_minEigenvalue
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have hx1 : ‖x‖ = 1 := (sq_eq_one_iff.mp (by
      rw [EuclideanSpace.real_norm_sq_eq]; simpa [dotProduct, sq] using hv1)).resolve_right
      (by linarith [norm_nonneg x])
    have hTx : S.toEuclideanLin x = hS_symm.minEigenvalue • x :=
      WithLp.ofLp_injective 2 heig
    have hle := S.minSingularValue_mul_norm_le x
    rw [hx1, mul_one, hTx, norm_smul, Real.norm_of_nonneg hS.isSymm_minEigenvalue_pos.le,
      hx1, mul_one] at hle
    exact hle

/-- For positive definite `M : Matrix n n ℝ`, the spectral condition number of `CFC.sqrt M` equals
`√(hM.spectralCond)`. -/
theorem PosDef.spectralCond_sqrt {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosDef) :
    let _dec : DecidableEq n := Classical.decEq n
    hM.posDef_sqrt.spectralCond = Real.sqrt hM.spectralCond := by
  classical
  by_cases hn : IsEmpty n
  · simp only [PosDef.spectralCond_def, IsSymm.maxEigenvalue_def, IsSymm.minEigenvalue_def,
      Set.range_eq_empty, Real.sSup_empty, Real.sInf_empty, div_zero, Real.sqrt_zero]
  have : Nonempty n := not_isEmpty_iff.mp hn
  have hS := hM.posDef_sqrt
  have hS_max : hS.isHermitian.isSymm.maxEigenvalue = ‖CFC.sqrt M‖ := by
    rw [hS.posSemidef.maxEigenvalue_eq_l2_opNorm, l2_opNorm_def, LinearEquiv.trans_apply]
  rw [PosDef.spectralCond_def, PosDef.spectralCond_def, hS_max,
    hS.minEigenvalue_eq_minSingularValue, hM.opNorm_sqrt, hM.minSingularValue_sqrt,
    Real.sqrt_div hM.maxEigenvalue_pos.le]

/-- SPD square-root minimum singular value lower bound:
`√(λ_min(S)) * σ_min(A) ≤ σ_min(CFC.sqrt S * A)` for SPD `S` and rectangular `A`. -/
theorem minSingularValue_posDef_sqrt_mul_ge {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {S : Matrix m m ℝ} (hS : S.PosDef) (A : Matrix m n ℝ) :
    let _dec : DecidableEq m := Classical.decEq m
    Real.sqrt hS.isHermitian.isSymm.minEigenvalue * A.minSingularValue ≤
      (CFC.sqrt S * A).minSingularValue := by
  classical
  rw [← hS.minSingularValue_sqrt]
  exact minSingularValue_mul_ge (CFC.sqrt S) A

/-- Congruence minimum eigenvalue identity for rectangular matrices: for `Z : Matrix m n ℝ` and SPD
`W : Matrix n n ℝ`, `λ_min(Z * W * Zᵀ) = σ_min(CFC.sqrt W * Zᵀ) ^ 2`. -/
theorem PosDef.minEigenvalue_mul_mul_transpose_eq_sq_minSingularValue_right
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (Z : Matrix m n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef) :
    let _dec : DecidableEq n := Classical.decEq n
    let hZ : (Z * W * Zᵀ).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hW.isHermitian.isSymm.eq,
        Matrix.mul_assoc]
    hZ.minEigenvalue = (CFC.sqrt W * Zᵀ).minSingularValue ^ 2 := by
  intro _dec hZ
  classical
  by_cases hm : IsEmpty m
  · rw [minSingularValue_of_isEmpty, IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty,
      sq, mul_zero]
  have : Nonempty m := not_isEmpty_iff.mp hm
  let A := CFC.sqrt W * Zᵀ
  have hAA : Aᵀ * A = Z * W * Zᵀ := by
    have hS_symm : (CFC.sqrt W)ᵀ = CFC.sqrt W :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.isSymm.eq
    calc Aᵀ * A = (Z * (CFC.sqrt W)ᵀ) * (CFC.sqrt W * Zᵀ) := by
          rw [transpose_mul, transpose_transpose]
      _ = Z * (CFC.sqrt W * CFC.sqrt W) * Zᵀ := by rw [hS_symm]; simp only [Matrix.mul_assoc]
      _ = Z * W * Zᵀ := by rw [CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg]
  refine le_antisymm ?_ ?_
  · let T := A.toEuclideanLin
    let k : ℕ := Fintype.card m - 1
    have hk : k < Module.finrank ℝ (EuclideanSpace ℝ m) := by
      rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos
    let x : EuclideanSpace ℝ m := T.rightSingularBasis ⟨k, hk⟩
    have hx1 : ‖x‖ = 1 := T.rightSingularBasis.norm_eq_one _
    have hTx : ‖T x‖ = A.minSingularValue := by
      rw [T.apply_rightSingularBasis, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (T.singularValues_nonneg _), minSingularValue_def]
      by_cases hσ : T.singularValues k = 0
      · rw [hσ, zero_mul]
      · rw [T.orthonormal_leftSingularVector.1 ⟨⟨k, hk⟩, hσ⟩, mul_one]
    have hi : ‖T x‖ ^ 2 = dotProduct x.ofLp ((Z * W * Zᵀ) *ᵥ x.ofLp) := by
      rw [← real_inner_self_eq_norm_sq]
      have hq := A.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℝ) x
      rw [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        conjTranspose_eq_transpose_of_trivial, hAA] at hq
      simpa [T, toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm, Matrix.mul_assoc] using hq
    have hray := hZ.minEigenvalue_mul_dotProduct_le x.ofLp
    have hdot1 : dotProduct x.ofLp x.ofLp = 1 := by
      have hnorm_sq : ‖x‖ ^ 2 = 1 := by rw [hx1, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hnorm_sq
      simpa [dotProduct, sq] using hnorm_sq
    rw [hdot1, mul_one, ← hi, hTx] at hray
    exact hray
  · obtain ⟨v, hv1, heig⟩ := hZ.exists_unit_eigenvector_minEigenvalue
    let x : EuclideanSpace ℝ m := WithLp.toLp 2 v
    have hx1 : ‖x‖ = 1 := (sq_eq_one_iff.mp (by
      rw [EuclideanSpace.real_norm_sq_eq]; simpa [dotProduct, sq] using hv1)).resolve_right
      (by linarith [norm_nonneg x])
    have hnormAx : ‖A.toEuclideanLin x‖ ^ 2 = hZ.minEigenvalue := by
      have hi : ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Z * W * Zᵀ).toEuclideanLin x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        have hq := A.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n ℝ) x
        rwa [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
          conjTranspose_eq_transpose_of_trivial, hAA] at hq
      rw [hi, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change dotProduct ((Z * W * Zᵀ) *ᵥ v) v = _
      rw [heig, smul_dotProduct, smul_eq_mul, hv1, mul_one]
    have hle := A.sq_minSingularValue_mul_norm_sq_le x
    rwa [hx1, one_pow, mul_one, hnormAx] at hle

/-- Square congruence minimum eigenvalue identity: for square `Z : Matrix n n ℝ` and SPD
`W : Matrix n n ℝ`, `λ_min(Z * W * Zᵀ) = σ_min(Z * CFC.sqrt W) ^ 2`. -/
theorem PosDef.minEigenvalue_mul_mul_transpose_eq_sq_minSingularValue
    {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℝ) {W : Matrix n n ℝ} (hW : W.PosDef) :
    let hZ : (Z * W * Zᵀ).IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hW.isHermitian.isSymm.eq,
        Matrix.mul_assoc]
    hZ.minEigenvalue = (Z * CFC.sqrt W).minSingularValue ^ 2 := by
  intro hZ
  have h1 := hW.minEigenvalue_mul_mul_transpose_eq_sq_minSingularValue_right Z
  have hS_symm : (CFC.sqrt W)ᵀ = CFC.sqrt W :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.isSymm.eq
  have htr : (Z * CFC.sqrt W)ᵀ = CFC.sqrt W * Zᵀ := by
    rw [transpose_mul, hS_symm]
  rwa [← minSingularValue_transpose (Z * CFC.sqrt W), htr]

end SingularValueCalculus

/-! ### 3. 1-Sparse Disjoint-Support Operator Norm Bound -/

section SparseNormBound

/-- **1-sparse disjoint-support operator norm bound**: if `L : Matrix n n ℝ` has at most one nonzero
entry per row, at most one nonzero entry per column, and disjoint entry support from `Lᵀ`
(`∀ i j, L i j = 0 ∨ L j i = 0`), then `‖L‖ ≤ ‖L + Lᵀ‖`. -/
theorem l2_opNorm_le_add_transpose_of_sparse {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℝ)
    (hrow : ∀ i j₁ j₂ : n, L i j₁ ≠ 0 → L i j₂ ≠ 0 → j₁ = j₂)
    (hcol : ∀ i₁ i₂ j : n, L i₁ j ≠ 0 → L i₂ j ≠ 0 → i₁ = i₂)
    (hdisj : ∀ i j : n, L i j = 0 ∨ L j i = 0) :
    ‖L‖ ≤ ‖L + Lᵀ‖ := by
  have hentry : ∀ i j : n, |L i j| ≤ ‖L + Lᵀ‖ := fun i j ↦ by
    rcases hdisj i j with hij | hji
    · rw [hij, abs_zero]; exact norm_nonneg _
    · have h := norm_apply_le_l2_opNorm (L + Lᵀ) i j
      simpa only [Matrix.add_apply, transpose_apply, hji, add_zero, Real.norm_eq_abs] using h
  refine l2_opNorm_def L ▸ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hrow_sq : ∀ i : n, (∑ j : n, L i j * x.ofLp j) ^ 2 =
      ∑ j : n, L i j ^ 2 * x.ofLp j ^ 2 := fun i ↦ by
    by_cases hex : ∃ j₀ : n, L i j₀ ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      have huniq : ∀ j : n, j ≠ j₀ → L i j = 0 := fun j hj ↦ by
        by_contra hnz; exact hj (hrow i j j₀ hnz hj₀)
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [huniq j hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [huniq j hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      ring
    · push Not at hex
      simp [hex]
  have hcol_le : ∀ j : n, (∑ i : n, L i j ^ 2) ≤ ‖L + Lᵀ‖ ^ 2 := fun j ↦ by
    by_cases hex : ∃ i₀ : n, L i₀ j ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      have huniq : ∀ i : n, i ≠ i₀ → L i j = 0 := fun i hi ↦ by
        by_contra hnz; exact hi (hcol i i₀ j hnz hi₀)
      rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [huniq i hi])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hentry i₀ j) 2
    · push Not at hex
      simp only [hex, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      exact sq_nonneg _
  calc ∑ i : n, ‖(L.toEuclideanLin x).ofLp i‖ ^ 2
      = ∑ i : n, (∑ j : n, L i j * x.ofLp j) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          change ‖(L *ᵥ x.ofLp) i‖ ^ 2 = _
          rw [Real.norm_eq_abs, sq_abs]; rfl
    _ = ∑ i : n, ∑ j : n, L i j ^ 2 * x.ofLp j ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ hrow_sq i
    _ = ∑ j : n, (∑ i : n, L i j ^ 2) * x.ofLp j ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : n, ‖L + Lᵀ‖ ^ 2 * x.ofLp j ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol_le j) (sq_nonneg _)
    _ = ‖L + Lᵀ‖ ^ 2 * ∑ j : n, ‖x.ofLp j‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

end SparseNormBound

end Matrix
