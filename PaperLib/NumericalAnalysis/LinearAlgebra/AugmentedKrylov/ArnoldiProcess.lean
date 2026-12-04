module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES

/-!
# Constructive Arnoldi Process, Krylov Span Bridges, and FOM/GMRES Hessenberg Reductions

Constructive Gram--Schmidt Arnoldi orthogonalization (`Matrix.arnoldiBasisVec`,
`Matrix.arnoldiRawVec`, `Matrix.arnoldiMatrix`, `Matrix.arnoldiHessenberg`) inside
`namespace Matrix`, together with Krylov column-span and Galerkin bridges for
`Matrix.IsRectArnoldi`, breakdown-free Arnoldi existence up to `Matrix.krylovBreakdownIdx`,
happy-breakdown invariant-subspace termination (`h_sub = 0`, `q_next = 0`), and exact FOM and
GMRES Hessenberg reductions.

## Main declarations

- `Matrix.IsRectArnoldi.conjTranspose_firstCols_mul_mul`,
  `Matrix.IsRectArnoldi.krylovSubspace_le_range_firstCols`,
  `Matrix.IsRectArnoldi.range_firstCols_eq_krylovSubspace_of_le`: Galerkin compression and Krylov
  span bridges for rectangular Arnoldi decompositions.
- `Matrix.arnoldiBasisVec`, `Matrix.arnoldiRawVec`, `Matrix.arnoldiMatrix`,
  `Matrix.arnoldiHessenberg`, `Matrix.arnoldiBasisVec_col_zero`,
  `Matrix.arnoldiBasisVec_orthonormal_of_le_krylovBreakdownIdx`,
  `Matrix.isRectArnoldi_arnoldiMatrix`, `Matrix.range_arnoldiMatrix_firstCols_eq_krylovSubspace`,
  `Matrix.isArnoldiDecomp_arnoldiMatrix_breakdown`: constructive Gram--Schmidt Arnoldi process,
  orthonormal Krylov basis generation, rectangular Arnoldi correctness before breakdown, and
  happy-breakdown termination at `Matrix.krylovBreakdownIdx`.
- `Matrix.IsRectArnoldi.conjTranspose_firstCols_linearResidual_eq`,
  `Matrix.IsRectArnoldi.fom_eq_iff`, `Matrix.IsRectArnoldi.fom_eq_inv_of_isUnit`,
  `Matrix.IsRectArnoldi.gmresIterate_eq_of_range_eq`: FOM Galerkin orthogonality and GMRES
  iterate identification via Hessenberg reductions.
-/

namespace Matrix

open scoped Matrix InnerProductSpace

/-! ### 1. Span and residual bridges for `Matrix.IsRectArnoldi` -/

section RectArnoldiSpanAlgebraic
variable {I R : Type*} [Fintype I] [Semiring R] [StarRing R]

/-- Leading square Galerkin compression for rectangular Arnoldi decompositions:
`V.firstColsᴴ * A * V.firstCols = H.topSquare`. -/
public theorem IsRectArnoldi.conjTranspose_firstCols_mul_mul {A : Matrix I I R} {j : ℕ}
    {V : Matrix I (Fin (j + 1)) R} {H : Matrix (Fin (j + 1)) (Fin j) R}
    (h : A.IsRectArnoldi V H) :
    V.firstColsᴴ * A * V.firstCols = H.topSquare := by
  rcases isRectArnoldi_iff.mp h with ⟨hV, -, hAV⟩
  have hVV := isUnitaryCols_iff.mp hV
  have hfirst : V.firstColsᴴ * V = Matrix.of fun (r : Fin j) (l : Fin (j + 1)) ↦
      (1 : Matrix (Fin (j + 1)) (Fin (j + 1)) R) r.castSucc l := by
    ext r l
    simpa [Matrix.mul_apply, firstCols_apply] using congr_fun (congr_fun hVV r.castSucc) l
  rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, hfirst]
  ext r c
  simp [Matrix.mul_apply, Matrix.one_apply, topSquare_apply]

end RectArnoldiSpanAlgebraic

section RectArnoldiSpanEuclidean
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

omit [Fintype I] [DecidableEq I] in
private lemma toEuclideanLin_single_zero_eq_firstCols {j : ℕ} [NeZero j]
    (V : Matrix I (Fin (j + 1)) 𝕜) :
    V.toEuclideanLin (EuclideanSpace.single 0 1) =
      V.firstCols.toEuclideanLin (EuclideanSpace.single 0 1) := by
  apply WithLp.ofLp_injective 2
  ext i
  have h0 : (0 : Fin (j + 1)) = (0 : Fin j).castSucc := Fin.castSucc_zero.symm
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, firstCols_apply, h0]

private lemma toEuclideanLin_pow_eq (A : Matrix I I 𝕜) (k : ℕ) :
    (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ k = (A ^ k).toEuclideanLin := by
  have h := aeval_toEuclideanLin_eq A (Polynomial.X ^ k)
  simp only [map_pow, Polynomial.aeval_X] at h
  exact h

/-- In any rectangular Arnoldi decomposition `A.IsRectArnoldi V H` starting along `V e₀`,
the order-`j` Krylov subspace $\mathcal{K}_j(A, r_0)$ is contained in `range(V.firstCols)`. -/
public theorem IsRectArnoldi.krylovSubspace_le_range_firstCols {A : Matrix I I 𝕜} {j : ℕ}
    {V : Matrix I (Fin (j + 1)) 𝕜} {H : Matrix (Fin (j + 1)) (Fin j) 𝕜}
    (h : A.IsRectArnoldi V H) {r₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hr₀ : r₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    Module.End.krylovSubspace A.toEuclideanLin r₀ j ≤
      LinearMap.range V.firstCols.toEuclideanLin := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · have : NeZero j := ⟨hj0⟩
    rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    dsimp only
    have hpow : ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ k) r₀ =
        (A ^ k).toEuclideanLin (β • V.firstCols.toEuclideanLin (EuclideanSpace.single 0 1)) := by
      rw [toEuclideanLin_pow_eq A k, hr₀, toEuclideanLin_single_zero_eq_firstCols V]
    have harn : (A ^ k).toEuclideanLin (V.firstCols.toEuclideanLin (EuclideanSpace.single 0 1)) =
        V.firstCols.toEuclideanLin
          ((H.topSquare ^ k).toEuclideanLin (EuclideanSpace.single 0 1)) := by
      apply WithLp.ofLp_injective 2
      have h0 : (⟨0, NeZero.pos j⟩ : Fin j) = 0 := rfl
      have hpm := h.isArnoldiDecomp.pow_mulVec_single_zero hk
      rw [h0] at hpm
      exact hpm
    rw [hpow, map_smul, harn, ← map_smul]
    exact ⟨_, rfl⟩

/-- When `j ≤ A.krylovBreakdownIdx r₀`, `LinearMap.range V.firstCols.toEuclideanLin` coincides
exactly with $\mathcal{K}_j(A, r_0)$ (for `1 ≤ j`, `j ≤ krylovBreakdownIdx r₀` implies `β ≠ 0`). -/
public theorem IsRectArnoldi.range_firstCols_eq_krylovSubspace_of_le {A : Matrix I I 𝕜} {j : ℕ}
    {V : Matrix I (Fin (j + 1)) 𝕜} {H : Matrix (Fin (j + 1)) (Fin j) 𝕜}
    (h : A.IsRectArnoldi V H) {r₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hr₀ : r₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hj : j ≤ A.krylovBreakdownIdx r₀) :
    LinearMap.range V.firstCols.toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin r₀ j := by
  have hle := h.krylovSubspace_le_range_firstCols hr₀
  have hQ : V.firstColsᴴ * V.firstCols = 1 := (isArnoldiDecomp_iff.mp h.isArnoldiDecomp).1
  have hinj : Function.Injective V.firstCols.toEuclideanLin := fun x y hxy ↦ by
    have h' := congr_arg V.firstColsᴴ.toEuclideanLin hxy
    simpa [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hQ, toLpLin_one] using h'
  have hfin_range : Module.finrank 𝕜 (LinearMap.range V.firstCols.toEuclideanLin) = j := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hfin_krylov : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin r₀ j) = j :=
    krylovSubspace_finrank_eq_of_le A r₀ hj
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_krylov, hfin_range])).symm

end RectArnoldiSpanEuclidean

/-! ### 2. Constructive Gram--Schmidt Arnoldi Process -/

section ArnoldiProcessDefs
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The $k$-th Arnoldi basis vector produced by explicit Gram--Schmidt orthogonalization of
$A v_{k-1}$ against $\{v_0, \dots, v_{k-1}\}$, starting from $v_0 = \|r_0\|^{-1} r_0$ (with
$(0 : \mathbb{R})^{-1} = 0$). -/
@[expose]
public noncomputable def arnoldiBasisVec (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) :
    ℕ → EuclideanSpace 𝕜 I
  | 0 => (‖r₀‖⁻¹ : 𝕜) • r₀
  | k + 1 =>
    let raw := A.toEuclideanLin (arnoldiBasisVec A r₀ k) -
      ∑ i : Fin (k + 1),
        ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 •
          arnoldiBasisVec A r₀ i
    (‖raw‖⁻¹ : 𝕜) • raw
termination_by k => k
decreasing_by
  all_goals first | exact Nat.lt_succ_self _ | exact i.isLt

/-- The unnormalized $k$-th Arnoldi residual vector
$w_k = A v_k - \sum_{i=0}^{k} \langle v_i, A v_k \rangle v_i$. -/
noncomputable def arnoldiRawVec (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    EuclideanSpace 𝕜 I :=
  A.toEuclideanLin (arnoldiBasisVec A r₀ k) -
    ∑ i : Fin (k + 1),
      ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 •
        arnoldiBasisVec A r₀ i

/-- Definitional expansion of `Matrix.arnoldiRawVec`. -/
theorem arnoldiRawVec_def (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    arnoldiRawVec A r₀ k = A.toEuclideanLin (arnoldiBasisVec A r₀ k) -
      ∑ i : Fin (k + 1),
        ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 •
          arnoldiBasisVec A r₀ i := by rfl

/-- Base case of `Matrix.arnoldiBasisVec`: `arnoldiBasisVec A r₀ 0 = (‖r₀‖⁻¹ : 𝕜) • r₀`. -/
@[simp, grind =] theorem arnoldiBasisVec_zero (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) :
    arnoldiBasisVec A r₀ 0 = (‖r₀‖⁻¹ : 𝕜) • r₀ := by
  rw [arnoldiBasisVec]

/-- Recursive step of `Matrix.arnoldiBasisVec`:
`arnoldiBasisVec A r₀ (k + 1) = (‖arnoldiRawVec A r₀ k‖⁻¹ : 𝕜) • arnoldiRawVec A r₀ k`. -/
theorem arnoldiBasisVec_succ (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    arnoldiBasisVec A r₀ (k + 1) =
      (‖arnoldiRawVec A r₀ k‖⁻¹ : 𝕜) • arnoldiRawVec A r₀ k := by
  rw [arnoldiBasisVec]
  rfl

/-- For `r₀ = 0`, every Arnoldi vector vanishes. -/
@[simp, grind =] theorem arnoldiBasisVec_zero_right (A : Matrix I I 𝕜) (k : ℕ) :
    arnoldiBasisVec A 0 k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [arnoldiBasisVec_succ, arnoldiRawVec_def, ih k (Nat.lt_succ_self k), map_zero]
      have hsum : ∑ i : Fin (k + 1), ⟪arnoldiBasisVec A 0 i, (0 : EuclideanSpace 𝕜 I)⟫_𝕜 •
          arnoldiBasisVec A 0 i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [ih i.1 i.isLt, smul_zero]
      rw [hsum, sub_zero, smul_zero]

/-- For `r₀ = 0`, every unnormalized Arnoldi residual vector vanishes. -/
@[simp, grind =] theorem arnoldiRawVec_zero_right (A : Matrix I I 𝕜) (k : ℕ) :
    arnoldiRawVec A 0 k = 0 := by
  simp [arnoldiRawVec_def]

/-- The `I × Fin m` matrix whose `k`-th column is `arnoldiBasisVec A r₀ k`. -/
noncomputable def arnoldiMatrix (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    Matrix I (Fin m) 𝕜 :=
  Matrix.of fun (i : I) (k : Fin m) ↦ (arnoldiBasisVec A r₀ k).ofLp i

/-- Definitional expansion of `Matrix.arnoldiMatrix`. -/
theorem arnoldiMatrix_def (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) (m : ℕ) :
    arnoldiMatrix A r₀ m =
      Matrix.of fun (i : I) (k : Fin m) ↦ (arnoldiBasisVec A r₀ k).ofLp i := by rfl

/-- Entrywise formula for `Matrix.arnoldiMatrix`. -/
@[simp, grind =] theorem arnoldiMatrix_apply (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I)
    (m : ℕ) (i : I) (k : Fin m) :
    arnoldiMatrix A r₀ m i k = (arnoldiBasisVec A r₀ k).ofLp i := by rfl

/-- The Arnoldi matrix for `r₀ = 0` is zero. -/
@[simp, grind =] theorem arnoldiMatrix_zero_right (A : Matrix I I 𝕜) (m : ℕ) :
    arnoldiMatrix A 0 m = 0 := by
  ext i k
  simp

/-- Column `k` of `arnoldiMatrix A r₀ m` equals `(arnoldiBasisVec A r₀ k).ofLp`. -/
@[simp, grind =] theorem arnoldiMatrix_col (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I)
    (m : ℕ) (k : Fin m) :
    (arnoldiMatrix A r₀ m).col k = (arnoldiBasisVec A r₀ k).ofLp := by
  rfl

/-- Applying `(arnoldiMatrix A r₀ m).toEuclideanLin` to `e_k` yields `arnoldiBasisVec A r₀ k`. -/
theorem arnoldiMatrix_toEuclideanLin_single (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I)
    (m : ℕ) (k : Fin m) :
    (arnoldiMatrix A r₀ m).toEuclideanLin (EuclideanSpace.single k 1) = arnoldiBasisVec A r₀ k := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [toLpLin_apply, EuclideanSpace.single]

/-- Leading `m` columns of `arnoldiMatrix A r₀ (m + 1)` coincide with `arnoldiMatrix A r₀ m`. -/
@[simp, grind =] theorem arnoldiMatrix_firstCols (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I)
    (m : ℕ) :
    (arnoldiMatrix A r₀ (m + 1)).firstCols = arnoldiMatrix A r₀ m := by
  ext i k
  simp [firstCols_apply]

/-- The `(j + 1) × j` rectangular upper Hessenberg matrix produced by `j` steps of the
constructive Arnoldi process. -/
noncomputable def arnoldiHessenberg (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    Matrix (Fin (j + 1)) (Fin j) 𝕜 :=
  Matrix.of fun (i : Fin (j + 1)) (k : Fin j) ↦
    if (i : ℕ) ≤ k then ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜
    else if (i : ℕ) = k + 1 then (‖arnoldiRawVec A r₀ k‖ : 𝕜) else 0

/-- Definitional expansion of `Matrix.arnoldiHessenberg`. -/
theorem arnoldiHessenberg_def (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    arnoldiHessenberg A r₀ j = Matrix.of fun (i : Fin (j + 1)) (k : Fin j) ↦
      if (i : ℕ) ≤ k then ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜
      else if (i : ℕ) = k + 1 then (‖arnoldiRawVec A r₀ k‖ : 𝕜) else 0 := by rfl

/-- Entrywise formula for `Matrix.arnoldiHessenberg`. -/
@[simp, grind =] theorem arnoldiHessenberg_apply (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I)
    (j : ℕ) (i : Fin (j + 1)) (k : Fin j) :
    arnoldiHessenberg A r₀ j i k =
      if (i : ℕ) ≤ k then ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜
      else if (i : ℕ) = k + 1 then (‖arnoldiRawVec A r₀ k‖ : 𝕜) else 0 := by rfl

/-- The Arnoldi Hessenberg matrix for `r₀ = 0` is zero. -/
@[simp, grind =] theorem arnoldiHessenberg_zero_right (A : Matrix I I 𝕜) (j : ℕ) :
    arnoldiHessenberg A 0 j = 0 := by
  ext i k
  simp [arnoldiHessenberg_apply]

/-- Every `Matrix.arnoldiHessenberg A r₀ j` is unconditionally rectangular upper Hessenberg. -/
theorem isRectUpperHessenberg_arnoldiHessenberg (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I)
    (j : ℕ) : (arnoldiHessenberg A r₀ j).IsRectUpperHessenberg := by
  rw [isRectUpperHessenberg_iff]
  intro i k hik
  have h1 : ¬ (i : ℕ) ≤ k := by omega
  have h2 : (i : ℕ) ≠ k + 1 := by omega
  simp [arnoldiHessenberg_apply, h1, h2]

/-- Initial-vector normalization identity: `r₀ = (‖r₀‖ : 𝕜) • (arnoldiMatrix A r₀ (j + 1) e₀)`. -/
theorem arnoldiBasisVec_col_zero (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) (j : ℕ) :
    r₀ = (‖r₀‖ : 𝕜) • (arnoldiMatrix A r₀ (j + 1)).toEuclideanLin (EuclideanSpace.single 0 1) := by
  rw [arnoldiMatrix_toEuclideanLin_single, Fin.val_zero, arnoldiBasisVec_zero, smul_smul]
  rcases eq_or_ne r₀ 0 with rfl | hr₀
  · simp
  · have hpos : (‖r₀‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr₀)
    rw [mul_inv_cancel₀ hpos, one_smul]

end ArnoldiProcessDefs

section ArnoldiProcessCorrectness
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma inner_arnoldiRawVec_eq_zero {A : Matrix I I 𝕜} {r₀ : EuclideanSpace 𝕜 I} {k : ℕ}
    (horth : Orthonormal 𝕜 (fun i : Fin (k + 1) ↦ arnoldiBasisVec A r₀ i)) (l : Fin (k + 1)) :
    ⟪arnoldiBasisVec A r₀ l, arnoldiRawVec A r₀ k⟫_𝕜 = 0 := by
  rw [arnoldiRawVec_def, inner_sub_right, inner_sum]
  have hsum : ∑ i : Fin (k + 1),
      ⟪arnoldiBasisVec A r₀ l,
        ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 •
          arnoldiBasisVec A r₀ i⟫_𝕜 =
      ⟪arnoldiBasisVec A r₀ l, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 := by
    rw [Finset.sum_eq_single l]
    · rw [inner_smul_right, orthonormal_iff_ite.mp horth l l]; simp
    · intro i _ hil
      rw [inner_smul_right, orthonormal_iff_ite.mp horth l i,
        ite_eq_right (fun h ↦ absurd h.symm hil), mul_zero]
    · exact fun hl ↦ absurd (Finset.mem_univ l) hl
  rw [hsum, sub_self]

private lemma map_krylovSubspace_le_succ (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    (Module.End.krylovSubspace A.toEuclideanLin r₀ k).map A.toEuclideanLin ≤
      Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Module.End.krylovSubspace_def,
    Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  change A.toEuclideanLin (((A.toEuclideanLin : Module.End 𝕜 _) ^ j) r₀) ∈ _
  rw [← mul_apply_eq_comp, ← pow_succ']
  exact Submodule.subset_span ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩

private lemma arnoldiBasisVec_inductive_bundle (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) :
    ∀ k : ℕ, k + 1 ≤ A.krylovBreakdownIdx r₀ →
      (∀ i : Fin (k + 1), ‖arnoldiBasisVec A r₀ i‖ = 1 ∧
        arnoldiBasisVec A r₀ i ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ (i.1 + 1)) ∧
        Orthonormal 𝕜 (fun i : Fin (k + 1) ↦ arnoldiBasisVec A r₀ i) ∧
        Submodule.span 𝕜 (Set.range fun i : Fin (k + 1) ↦ arnoldiBasisVec A r₀ i) =
          Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1)
  | 0, hk => by
    have hr₀ : r₀ ≠ 0 := fun h0 ↦ by
      have hidx : A.krylovBreakdownIdx r₀ = 0 := (krylovBreakdownIdx_eq_zero_iff A r₀).mpr h0
      omega
    have hnorm0 : 0 < ‖r₀‖ := norm_pos_iff.mpr hr₀
    have hv0_norm : ‖arnoldiBasisVec A r₀ 0‖ = 1 := by
      rw [arnoldiBasisVec_zero, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm0,
        inv_mul_cancel₀ hnorm0.ne']
    have hv0_mem : arnoldiBasisVec A r₀ 0 ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ 1 := by
      rw [arnoldiBasisVec_zero, Module.End.krylovSubspace_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton r₀))
    have horth : Orthonormal 𝕜 (fun i : Fin 1 ↦ arnoldiBasisVec A r₀ i) := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i; fin_cases j
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, hv0_norm,
        RCLike.ofReal_one, one_pow]
    have hspan : Submodule.span 𝕜 (Set.range fun i : Fin 1 ↦ arnoldiBasisVec A r₀ i) =
        Module.End.krylovSubspace A.toEuclideanLin r₀ 1 := by
      have hle : Submodule.span 𝕜 (Set.range fun i : Fin 1 ↦ arnoldiBasisVec A r₀ i) ≤
          Module.End.krylovSubspace A.toEuclideanLin r₀ 1 := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        exact hv0_mem
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin,
        krylovSubspace_finrank_eq_of_le A r₀ hk]
    exact ⟨fun i ↦ by fin_cases i; exact ⟨hv0_norm, hv0_mem⟩, horth, hspan⟩
  | k + 1, hk => by
    obtain ⟨hmem_k, horth_k, hspan_k⟩ :=
      arnoldiBasisVec_inductive_bundle A r₀ k (Nat.le_of_succ_le hk)
    have hraw_ne : arnoldiRawVec A r₀ k ≠ 0 := by
      intro hraw0
      have hAvk : A.toEuclideanLin (arnoldiBasisVec A r₀ k) ∈
          Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1) := by
        have heq : A.toEuclideanLin (arnoldiBasisVec A r₀ k) = ∑ i : Fin (k + 1),
            ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 •
              arnoldiBasisVec A r₀ i := by
          rw [← sub_eq_zero, ← arnoldiRawVec_def, hraw0]
        rw [heq, ← hspan_k]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hinv : (Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1)).map A.toEuclideanLin ≤
          Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1) := by
        conv_lhs => rw [← hspan_k]
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hilt | hieq
        · have hi_mem : arnoldiBasisVec A r₀ i ∈
              Module.End.krylovSubspace A.toEuclideanLin r₀ k :=
            Module.End.krylovSubspace_mono A.toEuclideanLin r₀ hilt (hmem_k i).2
          exact map_krylovSubspace_le_succ A r₀ k (Submodule.mem_map_of_mem hi_mem)
        · dsimp only
          rw [hieq]
          exact hAvk
      have hsucc : Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 2) =
          Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1) :=
        (Module.End.krylovSubspace_succ_eq_self_iff (Nat.succ_pos k)).mpr hinv
      have hstab := Module.End.krylovSubspace_eq_of_succ_eq hsucc (Nat.le_of_succ_le hk)
      have hfin := congr_arg (fun S : Submodule 𝕜 (EuclideanSpace 𝕜 I) ↦ Module.finrank 𝕜 S) hstab
      rw [krylovSubspace_finrank_eq_of_le A r₀ le_rfl,
        krylovSubspace_finrank_eq_of_le A r₀ (Nat.le_of_succ_le hk)] at hfin
      omega
    have hnorm_raw : 0 < ‖arnoldiRawVec A r₀ k‖ := norm_pos_iff.mpr hraw_ne
    have hv_norm : ‖arnoldiBasisVec A r₀ (k + 1)‖ = 1 := by
      rw [arnoldiBasisVec_succ, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm_raw,
        inv_mul_cancel₀ hnorm_raw.ne']
    have hv_mem : arnoldiBasisVec A r₀ (k + 1) ∈
        Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 2) := by
      rw [arnoldiBasisVec_succ]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · exact map_krylovSubspace_le_succ A r₀ (k + 1)
          (Submodule.mem_map_of_mem (hmem_k (Fin.last k)).2)
      · refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
        exact Module.End.krylovSubspace_mono A.toEuclideanLin r₀ (by omega) (hmem_k i).2
    have horth_succ : Orthonormal 𝕜 (fun i : Fin (k + 2) ↦ arnoldiBasisVec A r₀ i) := by
      rw [orthonormal_iff_ite]
      intro i j
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last =>
          simp [inner_self_eq_norm_sq_to_K, hv_norm]
        | cast j' =>
          have hjne : Fin.last (k + 1) ≠ j'.castSucc := Fin.ne_of_gt j'.castSucc_lt_last
          rw [ite_eq_right (fun h ↦ absurd h hjne), Fin.val_last, Fin.val_castSucc,
            ← inner_conj_symm, arnoldiBasisVec_succ, inner_smul_right,
            inner_arnoldiRawVec_eq_zero horth_k j', mul_zero, map_zero]
      | cast i' =>
        cases j using Fin.lastCases with
        | last =>
          have hine : i'.castSucc ≠ Fin.last (k + 1) := Fin.ne_of_lt i'.castSucc_lt_last
          rw [ite_eq_right (fun h ↦ absurd h hine), Fin.val_last, Fin.val_castSucc,
            arnoldiBasisVec_succ, inner_smul_right,
            inner_arnoldiRawVec_eq_zero horth_k i', mul_zero]
        | cast j' =>
          simpa [Fin.ext_iff] using orthonormal_iff_ite.mp horth_k i' j'
    have hmem_succ : ∀ i : Fin (k + 2), ‖arnoldiBasisVec A r₀ i‖ = 1 ∧
        arnoldiBasisVec A r₀ i ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ (i.1 + 1) := by
      intro i
      cases i using Fin.lastCases with
      | last => exact ⟨hv_norm, hv_mem⟩
      | cast i' => exact hmem_k i'
    have hspan_succ : Submodule.span 𝕜 (Set.range fun i : Fin (k + 2) ↦ arnoldiBasisVec A r₀ i) =
        Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 2) := by
      have hle : Submodule.span 𝕜 (Set.range fun i : Fin (k + 2) ↦ arnoldiBasisVec A r₀ i) ≤
          Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 2) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact Module.End.krylovSubspace_mono A.toEuclideanLin r₀
          (Nat.succ_le_succ (Nat.lt_succ_iff.mp i.isLt)) (hmem_succ i).2
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      rw [finrank_span_eq_card horth_succ.linearIndependent, Fintype.card_fin,
        krylovSubspace_finrank_eq_of_le A r₀ hk]
    exact ⟨hmem_succ, horth_succ, hspan_succ⟩

private lemma arnoldiRawVec_ne_zero_of_succ_lt {A : Matrix I I 𝕜} {r₀ : EuclideanSpace 𝕜 I}
    {k : ℕ} (hk : k + 1 < A.krylovBreakdownIdx r₀) : arnoldiRawVec A r₀ k ≠ 0 := by
  have hk_norm := ((arnoldiBasisVec_inductive_bundle A r₀ (k + 1) hk).1 (Fin.last (k + 1))).1
  intro hraw0
  rw [Fin.val_last, arnoldiBasisVec_succ, hraw0, smul_zero, norm_zero] at hk_norm
  exact zero_ne_one hk_norm

private lemma arnoldiMatrix_conjTranspose_mul_self {A : Matrix I I 𝕜} {r₀ : EuclideanSpace 𝕜 I}
    {m : ℕ} (horth : Orthonormal 𝕜 (fun i : Fin m ↦ arnoldiBasisVec A r₀ i)) :
    (arnoldiMatrix A r₀ m).IsUnitaryCols := by
  rw [isUnitaryCols_iff]
  ext r s
  have hinner : ⟪arnoldiBasisVec A r₀ r, arnoldiBasisVec A r₀ s⟫_𝕜 = if r = s then 1 else 0 :=
    orthonormal_iff_ite.mp horth r s
  rw [Matrix.mul_apply, Matrix.one_apply, ← hinner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_apply, arnoldiMatrix_apply, arnoldiMatrix_apply, RCLike.inner_apply,
    RCLike.star_def, mul_comm]

/-- Before Krylov breakdown (`k + 1 ≤ A.krylovBreakdownIdx r₀`), the constructive Arnoldi
vectors satisfy `‖arnoldiBasisVec A r₀ k‖ = 1`, `arnoldiBasisVec A r₀ k ∈ K_{k+1}`, pairwise
orthonormality on `Fin (k + 1)`, and `span {v₀, …, v_k} = K_{k+1}`. -/
theorem arnoldiBasisVec_orthonormal_of_le_krylovBreakdownIdx
    (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : k + 1 ≤ A.krylovBreakdownIdx r₀) :
    ‖arnoldiBasisVec A r₀ k‖ = 1 ∧
      arnoldiBasisVec A r₀ k ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1) ∧
      Orthonormal 𝕜 (fun i : Fin (k + 1) ↦ arnoldiBasisVec A r₀ i) ∧
      Submodule.span 𝕜 (Set.range fun i : Fin (k + 1) ↦ arnoldiBasisVec A r₀ i) =
        Module.End.krylovSubspace A.toEuclideanLin r₀ (k + 1) := by
  obtain ⟨hmem, horth, hspan⟩ := arnoldiBasisVec_inductive_bundle A r₀ k hk
  exact ⟨(hmem (Fin.last k)).1, (hmem (Fin.last k)).2, horth, hspan⟩

/-- **Constructive rectangular Arnoldi theorem**: for every `j + 1 ≤ A.krylovBreakdownIdx r₀`,
the constructive Arnoldi basis and Hessenberg matrix form a rectangular Arnoldi decomposition
`A.IsRectArnoldi (arnoldiMatrix A r₀ (j + 1)) (arnoldiHessenberg A r₀ j)`. -/
theorem isRectArnoldi_arnoldiMatrix (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I) {j : ℕ}
    (hj : j + 1 ≤ A.krylovBreakdownIdx r₀) :
    A.IsRectArnoldi (arnoldiMatrix A r₀ (j + 1)) (arnoldiHessenberg A r₀ j) := by
  have horth := (arnoldiBasisVec_orthonormal_of_le_krylovBreakdownIdx A r₀ hj).2.2.1
  refine isRectArnoldi_iff.mpr ⟨arnoldiMatrix_conjTranspose_mul_self horth,
    isRectUpperHessenberg_arnoldiHessenberg A r₀ j, ?_⟩
  ext r k
  have hk_lt : (k : ℕ) + 1 < A.krylovBreakdownIdx r₀ := lt_of_lt_of_le (Nat.succ_lt_succ k.isLt) hj
  have hraw_ne : arnoldiRawVec A r₀ k ≠ 0 := arnoldiRawVec_ne_zero_of_succ_lt hk_lt
  have hnorm_pos : (‖arnoldiRawVec A r₀ k‖ : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hraw_ne)
  have hscaled :
      (‖arnoldiRawVec A r₀ k‖ : 𝕜) • arnoldiBasisVec A r₀ (k + 1) = arnoldiRawVec A r₀ k := by
    rw [arnoldiBasisVec_succ, smul_smul, mul_inv_cancel₀ hnorm_pos, one_smul]
  have hrec : A.toEuclideanLin (arnoldiBasisVec A r₀ k) =
      (∑ i : Fin (k + 1),
        ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 •
          arnoldiBasisVec A r₀ i) +
        (‖arnoldiRawVec A r₀ k‖ : 𝕜) • arnoldiBasisVec A r₀ (k + 1) := by
    rw [hscaled, arnoldiRawVec_def, add_sub_cancel]
  have hlhs : (A * (arnoldiMatrix A r₀ (j + 1)).firstCols) r k =
      (A.toEuclideanLin (arnoldiBasisVec A r₀ k)).ofLp r := by
    simp [Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct]
  have hrhs : (arnoldiMatrix A r₀ (j + 1) * arnoldiHessenberg A r₀ j) r k =
      (∑ i : Fin (k + 1),
        ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 *
          (arnoldiBasisVec A r₀ i).ofLp r) +
        (‖arnoldiRawVec A r₀ k‖ : 𝕜) * (arnoldiBasisVec A r₀ (k + 1)).ofLp r := by
    rw [Matrix.mul_apply]
    have hsplit : ∑ i : Fin (j + 1), arnoldiMatrix A r₀ (j + 1) r i *
        arnoldiHessenberg A r₀ j i k =
        (∑ i : Fin (k + 2), (arnoldiBasisVec A r₀ i).ofLp r *
          arnoldiHessenberg A r₀ j (Fin.castLE (by omega) i) k) := by
      symm
      refine Finset.sum_of_injOn (Fin.castLE (by omega))
        (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
        (fun _ _ ↦ Finset.mem_univ _) (fun i _ hi ↦ ?_) (fun _ _ ↦ rfl)
      have hge : k + 2 ≤ (i : ℕ) := by
        by_contra hlt
        push Not at hlt
        exact hi ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have h1 : ¬ (i : ℕ) ≤ k := by omega
      have h2 : (i : ℕ) ≠ k + 1 := by omega
      simp [arnoldiHessenberg_apply, h1, h2]
    rw [hsplit, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_le : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
      simp [arnoldiHessenberg_apply, hi_le, mul_comm]
    · have h1 : ¬ (k : ℕ) + 1 ≤ k := by omega
      simp [arnoldiHessenberg_apply, h1, mul_comm]
  rw [hlhs, hrhs]
  simpa only [WithLp.ofLp_add, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul]
    using congr_arg (fun v : EuclideanSpace 𝕜 I ↦ v.ofLp r) hrec

/-- Before Krylov breakdown (`j + 1 ≤ A.krylovBreakdownIdx r₀`), the range of
`(arnoldiMatrix A r₀ (j + 1)).firstCols.toEuclideanLin` equals $\mathcal{K}_j(A, r_0)$. -/
theorem range_arnoldiMatrix_firstCols_eq_krylovSubspace (A : Matrix I I 𝕜)
    (r₀ : EuclideanSpace 𝕜 I) {j : ℕ} (hj : j + 1 ≤ A.krylovBreakdownIdx r₀) :
    LinearMap.range (arnoldiMatrix A r₀ (j + 1)).firstCols.toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin r₀ j :=
  (isRectArnoldi_arnoldiMatrix A r₀ hj).range_firstCols_eq_krylovSubspace_of_le
    (arnoldiBasisVec_col_zero A r₀ j) (Nat.le_of_succ_le hj)

/-- **Happy-breakdown Arnoldi theorem**: when `j = A.krylovBreakdownIdx r₀` (`1 ≤ j`),
`arnoldiRawVec A r₀ (j - 1) = 0`, and `arnoldiMatrix A r₀ j` with
`(arnoldiHessenberg A r₀ j).topSquare` forms a complete `j`-step `IsArnoldiDecomp` with
subdiagonal scalar `0` and next vector `0`. -/
theorem isArnoldiDecomp_arnoldiMatrix_breakdown (A : Matrix I I 𝕜) (r₀ : EuclideanSpace 𝕜 I)
    {j : ℕ} (hj_pos : 1 ≤ j) (hj : j = A.krylovBreakdownIdx r₀) :
    arnoldiRawVec A r₀ (j - 1) = 0 ∧
      A.IsArnoldiDecomp (arnoldiMatrix A r₀ j) (arnoldiHessenberg A r₀ j).topSquare 0 0 := by
  have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hj_pos
  have hj_le : (j - 1) + 1 ≤ A.krylovBreakdownIdx r₀ := by omega
  obtain ⟨hmem, horth, hspan⟩ := arnoldiBasisVec_inductive_bundle A r₀ (j - 1) hj_le
  have horth_j : Orthonormal 𝕜 (fun i : Fin j ↦ arnoldiBasisVec A r₀ i) := by
    rw [orthonormal_iff_ite]
    intro a b
    have h := orthonormal_iff_ite.mp horth ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
    simpa [Fin.ext_iff] using h
  have hspan_j : Submodule.span 𝕜 (Set.range fun i : Fin j ↦ arnoldiBasisVec A r₀ i) =
      Module.End.krylovSubspace A.toEuclideanLin r₀ j := by
    have hset : (Set.range fun i : Fin j ↦ arnoldiBasisVec A r₀ i) =
        (Set.range fun i : Fin ((j - 1) + 1) ↦ arnoldiBasisVec A r₀ i) := by
      ext x; simp only [Set.mem_range]; constructor <;> rintro ⟨i, rfl⟩
      · exact ⟨⟨i.1, by omega⟩, rfl⟩
      · exact ⟨⟨i.1, by omega⟩, rfl⟩
    rw [hset, hspan, hj_eq]
  have hKj_inv : (Module.End.krylovSubspace A.toEuclideanLin r₀ j).map A.toEuclideanLin ≤
      Module.End.krylovSubspace A.toEuclideanLin r₀ j := by
    refine (Module.End.krylovSubspace_succ_eq_self_iff hj_pos).mp ?_
    rw [krylovSubspace_eq_krylovSubmodule_of_le A r₀ (by omega : A.krylovBreakdownIdx r₀ ≤ j + 1),
      krylovSubspace_eq_krylovSubmodule_of_le A r₀ (by omega : A.krylovBreakdownIdx r₀ ≤ j)]
  have hAv_mem : A.toEuclideanLin (arnoldiBasisVec A r₀ (j - 1)) ∈
      Submodule.span 𝕜 (Set.range fun i : Fin j ↦ arnoldiBasisVec A r₀ i) := by
    rw [hspan_j]
    have hlast := (hmem (Fin.last (j - 1))).2
    rw [Fin.val_last, hj_eq] at hlast
    exact hKj_inv (Submodule.mem_map_of_mem hlast)
  have hraw_zero : arnoldiRawVec A r₀ (j - 1) = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun 𝕜 |>.mp hAv_mem
    have hcoef : ∀ i : Fin j,
        ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ (j - 1))⟫_𝕜 =
          c i := fun i ↦ by
      rw [← hc, inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, orthonormal_iff_ite.mp horth_j i i]; simp
      · intro l _ hli
        rw [inner_smul_right, orthonormal_iff_ite.mp horth_j i l,
          ite_eq_right (fun h ↦ absurd h.symm hli), mul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    have hsum_eq : ∑ i : Fin j,
        ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ (j - 1))⟫_𝕜 •
          arnoldiBasisVec A r₀ i =
        A.toEuclideanLin (arnoldiBasisVec A r₀ (j - 1)) := by
      simp_rw [hcoef]
      exact hc
    have hraw_eq : arnoldiRawVec A r₀ (j - 1) = A.toEuclideanLin (arnoldiBasisVec A r₀ (j - 1)) -
        ∑ i : Fin j,
          ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ (j - 1))⟫_𝕜 •
            arnoldiBasisVec A r₀ i := by
      rw [arnoldiRawVec_def]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [hraw_eq, hsum_eq, sub_self]
  refine ⟨hraw_zero, ?_⟩
  have hQ_unit : (arnoldiMatrix A r₀ j)ᴴ * arnoldiMatrix A r₀ j = 1 :=
    isUnitaryCols_iff.mp (arnoldiMatrix_conjTranspose_mul_self horth_j)
  have hH_hess : (arnoldiHessenberg A r₀ j).topSquare.IsUpperHessenberg :=
    (isRectUpperHessenberg_arnoldiHessenberg A r₀ j).topSquare_isUpperHessenberg
  refine isArnoldiDecomp_iff.mpr ⟨hQ_unit, map_zero _, Or.inl norm_zero, hH_hess, ?_⟩
  rw [show (Matrix.of fun i (k : Fin j) ↦
      if (k : ℕ) + 1 = j then (0 : 𝕜) * (0 : EuclideanSpace 𝕜 I).ofLp i else 0) = 0 by
    ext; simp, add_zero]
  ext r k
  have hlhs : (A * arnoldiMatrix A r₀ j) r k =
      (A.toEuclideanLin (arnoldiBasisVec A r₀ k)).ofLp r := by
    simp [Matrix.mul_apply, toLpLin_apply, mulVec, dotProduct]
  rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hk_lt | hk_eq
  · have hraw_ne : arnoldiRawVec A r₀ k ≠ 0 :=
      arnoldiRawVec_ne_zero_of_succ_lt (by omega : k + 1 < A.krylovBreakdownIdx r₀)
    have hnorm_pos : (‖arnoldiRawVec A r₀ k‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hraw_ne)
    have hscaled : (‖arnoldiRawVec A r₀ k‖ : 𝕜) • arnoldiBasisVec A r₀ (k + 1) =
        arnoldiRawVec A r₀ k := by
      rw [arnoldiBasisVec_succ, smul_smul, mul_inv_cancel₀ hnorm_pos, one_smul]
    have hrec : A.toEuclideanLin (arnoldiBasisVec A r₀ k) =
        (∑ i : Fin (k + 1),
          ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 •
            arnoldiBasisVec A r₀ i) +
          (‖arnoldiRawVec A r₀ k‖ : 𝕜) • arnoldiBasisVec A r₀ (k + 1) := by
      rw [hscaled, arnoldiRawVec_def, add_sub_cancel]
    have hrhs : (arnoldiMatrix A r₀ j * (arnoldiHessenberg A r₀ j).topSquare) r k =
        (∑ i : Fin (k + 1),
          ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 *
            (arnoldiBasisVec A r₀ i).ofLp r) +
          (‖arnoldiRawVec A r₀ k‖ : 𝕜) * (arnoldiBasisVec A r₀ (k + 1)).ofLp r := by
      rw [Matrix.mul_apply]
      have hsplit : ∑ i : Fin j, arnoldiMatrix A r₀ j r i *
          (arnoldiHessenberg A r₀ j).topSquare i k =
          ∑ i : Fin (k + 2), (arnoldiBasisVec A r₀ i).ofLp r *
            (arnoldiHessenberg A r₀ j).topSquare (Fin.castLE (by omega) i) k := by
        symm
        refine Finset.sum_of_injOn (Fin.castLE (by omega))
          (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
          (fun _ _ ↦ Finset.mem_univ _) (fun i _ hi ↦ ?_) (fun _ _ ↦ rfl)
        have hge : k + 2 ≤ (i : ℕ) := by
          by_contra hlt
          push Not at hlt
          exact hi ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have h1 : ¬ (i : ℕ) ≤ k := by omega
        have h2 : (i : ℕ) ≠ k + 1 := by omega
        simp [topSquare_apply, arnoldiHessenberg_apply, h1, h2]
      rw [hsplit, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_le : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
        simp [topSquare_apply, arnoldiHessenberg_apply, hi_le, mul_comm]
      · have h1 : ¬ (k : ℕ) + 1 ≤ k := by omega
        simp [topSquare_apply, arnoldiHessenberg_apply, h1, mul_comm]
    rw [hlhs, hrhs]
    simpa only [WithLp.ofLp_add, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
      using congr_arg (fun v : EuclideanSpace 𝕜 I ↦ v.ofLp r) hrec
  · have hkeq : (k : ℕ) = j - 1 := by omega
    have hrec : A.toEuclideanLin (arnoldiBasisVec A r₀ k) = ∑ i : Fin j,
        ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 •
          arnoldiBasisVec A r₀ i := by
      have hrawk : arnoldiRawVec A r₀ k = 0 := hkeq ▸ hraw_zero
      rw [← sub_eq_zero]
      have heq : A.toEuclideanLin (arnoldiBasisVec A r₀ k) -
          ∑ i : Fin j, ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 •
            arnoldiBasisVec A r₀ i = arnoldiRawVec A r₀ k := by
        rw [arnoldiRawVec_def]
        congr 1
        refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun i _ ↦ ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
      rw [heq, hrawk]
    have hrhs : (arnoldiMatrix A r₀ j * (arnoldiHessenberg A r₀ j).topSquare) r k =
        ∑ i : Fin j,
          ⟪arnoldiBasisVec A r₀ i, A.toEuclideanLin (arnoldiBasisVec A r₀ k)⟫_𝕜 *
            (arnoldiBasisVec A r₀ i).ofLp r := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_le : (i : ℕ) ≤ k := by omega
      simp [topSquare_apply, arnoldiHessenberg_apply, hi_le, mul_comm]
    rw [hlhs, hrhs]
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using
      congr_arg (fun v : EuclideanSpace 𝕜 I ↦ v.ofLp r) hrec

end ArnoldiProcessCorrectness

/-! ### 3. FOM & GMRES Hessenberg Reductions -/

section FOMAndGMRESReductions
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Projected residual formula for `Matrix.IsRectArnoldi`:
`V.firstColsᴴ (b - A (x₀ + V.firstCols y)) = β e₀ - H.topSquare y`. -/
theorem IsRectArnoldi.conjTranspose_firstCols_linearResidual_eq {A : Matrix I I 𝕜} {j : ℕ}
    [NeZero j] {V : Matrix I (Fin (j + 1)) 𝕜} {H : Matrix (Fin (j + 1)) (Fin j) 𝕜}
    (h : A.IsRectArnoldi V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin j)) :
    V.firstColsᴴ.toEuclideanLin (A.linearResidual b (x₀ + V.firstCols.toEuclideanLin y)) =
      β • EuclideanSpace.single 0 1 - H.topSquare.toEuclideanLin y := by
  have hVV : V.firstColsᴴ * V = Matrix.of fun (r : Fin j) (l : Fin (j + 1)) ↦
      (1 : Matrix (Fin (j + 1)) (Fin (j + 1)) 𝕜) r.castSucc l := by
    ext r l
    simpa [Matrix.mul_apply, firstCols_apply] using
      congr_fun (congr_fun (isUnitaryCols_iff.mp (isRectArnoldi_iff.mp h).1) r.castSucc) l
  have hVVe₀ : (V.firstColsᴴ * V).toEuclideanLin (EuclideanSpace.single (0 : Fin (j + 1)) 1) =
      EuclideanSpace.single (0 : Fin j) 1 := by
    apply WithLp.ofLp_injective 2
    ext i
    have h0 : (0 : Fin (j + 1)) = (0 : Fin j).castSucc := Fin.castSucc_zero.symm
    simp only [toLpLin_apply, mulVec, dotProduct, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hVV, Matrix.of_apply, Matrix.one_apply, h0, Fin.castSucc_inj]
  have hVVH : V.firstColsᴴ * V * H = H.topSquare := by
    rw [hVV]
    ext r c
    simp [Matrix.mul_apply, Matrix.one_apply, topSquare_apply]
  rw [h.linearResidual_eq hres₀ y, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    map_sub, map_smul, ← toEuclideanLin, hVVe₀]
  congr 1
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hVVH]

/-- **FOM Galerkin orthogonality equivalence**: in any rectangular Arnoldi decomposition,
$b - A(x_0 + V_j y) \perp \mathrm{range}(V_j)$ if and only if
$H_{[j]} y = \beta e_0$. -/
theorem IsRectArnoldi.fom_eq_iff {A : Matrix I I 𝕜} {j : ℕ} [NeZero j]
    {V : Matrix I (Fin (j + 1)) 𝕜} {H : Matrix (Fin (j + 1)) (Fin j) 𝕜}
    (h : A.IsRectArnoldi V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin j)) :
    A.linearResidual b (x₀ + V.firstCols.toEuclideanLin y) ∈
        (LinearMap.range V.firstCols.toEuclideanLin)ᗮ ↔
      H.topSquare.toEuclideanLin y = β • EuclideanSpace.single 0 1 := by
  have horth_iff : ∀ w : EuclideanSpace 𝕜 I,
      w ∈ (LinearMap.range V.firstCols.toEuclideanLin)ᗮ ↔ V.firstColsᴴ.toEuclideanLin w = 0 := by
    intro w
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hw
      have h0 : ⟪V.firstColsᴴ.toEuclideanLin w, V.firstColsᴴ.toEuclideanLin w⟫_𝕜 = 0 := by
        calc ⟪V.firstColsᴴ.toEuclideanLin w, V.firstColsᴴ.toEuclideanLin w⟫_𝕜
            = ⟪V.firstCols.toEuclideanLin (V.firstColsᴴ.toEuclideanLin w), w⟫_𝕜 := by
              rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
          _ = 0 := hw _ ⟨V.firstColsᴴ.toEuclideanLin w, rfl⟩
      exact inner_self_eq_zero.mp h0
    · rintro hw _ ⟨z, rfl⟩
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hw,
        inner_zero_right]
  rw [horth_iff, h.conjTranspose_firstCols_linearResidual_eq hres₀ y, sub_eq_zero, eq_comm]

/-- **FOM existence and uniqueness**: when `IsUnit H.topSquare`,
`y = H.topSquare⁻¹.toEuclideanLin (β • EuclideanSpace.single 0 1)` is the unique coefficient
vector satisfying FOM Galerkin orthogonality. -/
theorem IsRectArnoldi.fom_eq_inv_of_isUnit {A : Matrix I I 𝕜} {j : ℕ} [NeZero j]
    {V : Matrix I (Fin (j + 1)) 𝕜} {H : Matrix (Fin (j + 1)) (Fin j) 𝕜}
    (h : A.IsRectArnoldi V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hH : IsUnit H.topSquare) :
    A.linearResidual b (x₀ + V.firstCols.toEuclideanLin
        (H.topSquare⁻¹.toEuclideanLin (β • EuclideanSpace.single 0 1))) ∈
        (LinearMap.range V.firstCols.toEuclideanLin)ᗮ ∧
      ∀ y : EuclideanSpace 𝕜 (Fin j),
        A.linearResidual b (x₀ + V.firstCols.toEuclideanLin y) ∈
            (LinearMap.range V.firstCols.toEuclideanLin)ᗮ →
          y = H.topSquare⁻¹.toEuclideanLin (β • EuclideanSpace.single 0 1) := by
  have hdet : IsUnit H.topSquare.det := H.topSquare.isUnit_iff_isUnit_det.mp hH
  have hLR : ∀ z : EuclideanSpace 𝕜 (Fin j),
      H.topSquare.toEuclideanLin (H.topSquare⁻¹.toEuclideanLin z) = z ∧
        H.topSquare⁻¹.toEuclideanLin (H.topSquare.toEuclideanLin z) = z := fun z ↦
    ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        mul_nonsing_inv H.topSquare hdet, toLpLin_one, LinearMap.id_apply],
      by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        nonsing_inv_mul H.topSquare hdet, toLpLin_one, LinearMap.id_apply]⟩
  refine ⟨(h.fom_eq_iff hres₀ _).mpr (hLR _).1, fun y hy ↦ ?_⟩
  rw [← (hLR y).2, (h.fom_eq_iff hres₀ y).mp hy]

/-- **GMRES iterate identification via rectangular Arnoldi**: if `IsUnit A`,
`LinearMap.range V.firstCols.toEuclideanLin = Module.End.krylovSubspace A.toEuclideanLin r₀ j`,
and `z` solves the `(j + 1) × j` Hessenberg least-squares problem `H.IsLeastSquaresSol (β • e₀) z`,
then `x₀ + V.firstCols.toEuclideanLin z = A.gmresIterate b x₀ j`. -/
theorem IsRectArnoldi.gmresIterate_eq_of_range_eq {A : Matrix I I 𝕜} {j : ℕ}
    {V : Matrix I (Fin (j + 1)) 𝕜} {H : Matrix (Fin (j + 1)) (Fin j) 𝕜}
    (h : A.IsRectArnoldi V H) (hA : IsUnit A) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hrange : LinearMap.range V.firstCols.toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j)
    {z : EuclideanSpace 𝕜 (Fin j)} (hz : H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) z) :
    x₀ + V.firstCols.toEuclideanLin z = A.gmresIterate b x₀ j := by
  let r₀ := b - A.toEuclideanLin x₀
  let W := (Module.End.krylovSubspace A.toEuclideanLin r₀ j).map A.toEuclideanLin
  have hgmres_mem : A.gmresIterate b x₀ j - x₀ ∈ LinearMap.range V.firstCols.toEuclideanLin := by
    rw [hrange]
    exact gmresIterate_sub_mem_krylovSubspace hA b x₀ j
  rcases hgmres_mem with ⟨yg, hyg⟩
  have hyg_eq : x₀ + V.firstCols.toEuclideanLin yg = A.gmresIterate b x₀ j := by
    rw [hyg, add_sub_cancel]
  have hle_norm : ‖b - A.toEuclideanLin (x₀ + V.firstCols.toEuclideanLin z)‖ ≤
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ j)‖ := by
    rw [← hyg_eq, ← linearResidual_def, ← linearResidual_def]
    exact (h.forall_norm_linearResidual_le_iff_isLeastSquaresSol hres₀ z).mpr hz yg
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hAinv : ∀ u : EuclideanSpace 𝕜 I, A.toEuclideanLin (A⁻¹.toEuclideanLin u) = u ∧
      A⁻¹.toEuclideanLin (A.toEuclideanLin u) = u := fun u ↦
    ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        mul_nonsing_inv A hdetA, toLpLin_one, LinearMap.id_apply],
      by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        nonsing_inv_mul A hdetA, toLpLin_one, LinearMap.id_apply]⟩
  have hres_gmres : b - A.toEuclideanLin (A.gmresIterate b x₀ j) = r₀ - W.starProjection r₀ := by
    dsimp only [W, r₀]
    rw [gmresIterate_def, map_add, (hAinv _).1]
    abel
  have hx_mem : V.firstCols.toEuclideanLin z ∈
      Module.End.krylovSubspace A.toEuclideanLin r₀ j := by
    rw [← hrange]
    exact ⟨z, rfl⟩
  have horth : ⟪r₀ - W.starProjection r₀,
      W.starProjection r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin z)⟫_𝕜 = 0 :=
    Submodule.starProjection_inner_eq_zero r₀ _
      (Submodule.sub_mem W (Submodule.starProjection_apply_mem W r₀)
        (Submodule.mem_map_of_mem hx_mem))
  have hsplit : b - A.toEuclideanLin (x₀ + V.firstCols.toEuclideanLin z) =
      (r₀ - W.starProjection r₀) +
        (W.starProjection r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin z)) := by
    rw [map_add]
    simp only [r₀]
    abel
  have hpyth : ‖b - A.toEuclideanLin (x₀ + V.firstCols.toEuclideanLin z)‖ ^ 2 =
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ j)‖ ^ 2 +
        ‖W.starProjection r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin z)‖ ^ 2 := by
    rw [hsplit, hres_gmres, sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  have hsq_le : ‖b - A.toEuclideanLin (x₀ + V.firstCols.toEuclideanLin z)‖ ^ 2 ≤
      ‖b - A.toEuclideanLin (A.gmresIterate b x₀ j)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
  have hnn : 0 ≤ ‖W.starProjection r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin z)‖ ^ 2 :=
    sq_nonneg _
  have hproj_eq : A.toEuclideanLin (V.firstCols.toEuclideanLin z) = W.starProjection r₀ := by
    have hsq0 :
        ‖W.starProjection r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin z)‖ ^ 2 = 0 := by
      linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
  dsimp only [W, r₀] at hproj_eq
  rw [gmresIterate_def, ← hproj_eq, (hAinv _).2]

end FOMAndGMRESReductions

/-! ### 4. Concrete `Fin 2` non-vacuity witness -/

section FinTwoWitness

/-- Concrete non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: a non-symmetric invertible
matrix `A` and nonzero target `b = (3, 4)` with `A.krylovBreakdownIdx b = 2`, non-identity
constructive Arnoldi basis `arnoldiMatrix A b 2 ≠ 1`, explicit `arnoldiHessenberg`, `IsRectArnoldi`
at `j = 1`, FOM Galerkin orthogonality at `j = 1`, happy-breakdown `IsArnoldiDecomp` at `j = 2`,
FOM exactness `A x_fom = b` at `j = 2`, and GMRES exactness at `j = 2`. -/
theorem exists_arnoldiMatrix_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (V₂ : Matrix (Fin 2) (Fin 2) ℝ) (H₁ : Matrix (Fin 2) (Fin 1) ℝ)
      (H₂ : Matrix (Fin 2) (Fin 2) ℝ) (x_fom : EuclideanSpace ℝ (Fin 2)),
      IsUnit A ∧ A ≠ Aᵀ ∧ V₂ ≠ 1 ∧ A.krylovBreakdownIdx b = 2 ∧
        arnoldiMatrix A b 2 = V₂ ∧
        arnoldiHessenberg A b 1 = H₁ ∧
        (arnoldiHessenberg A b 2).topSquare = H₂ ∧
        A.IsRectArnoldi V₂ H₁ ∧
        A.IsArnoldiDecomp V₂ H₂ 0 0 ∧
        IsUnit H₂ ∧
        x_fom = V₂.toEuclideanLin (H₂⁻¹.toEuclideanLin (‖b‖ • EuclideanSpace.single 0 1)) ∧
        A.toEuclideanLin x_fom = b ∧
        A.toEuclideanLin (A.gmresIterate b 0 2) = b ∧
        A.gmresIterate b 0 2 = x_fom := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(-27 / 25 : ℝ), 14 / 25], ![-11 / 25, 52 / 25]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let V₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(3 / 5 : ℝ), -4 / 5], ![4 / 5, 3 / 5]]
  let H₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  let H₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![1, 0]]
  have hdetA : A.det = -2 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hA : IsUnit A :=
    A.isUnit_iff_isUnit_det.mpr (by rw [hdetA]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hnsym : A ≠ Aᵀ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num [A] at h01
  have hV₂_ne : V₂ ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num [V₂] at h00
  have hbnorm : ‖b‖ = 5 := by
    rw [← Real.sqrt_sq (norm_nonneg b), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hsum25 : ‖b.ofLp 0‖ ^ 2 + ‖b.ofLp 1‖ ^ 2 = (5 : ℝ) ^ 2 := by
      norm_num [b]
    rw [hsum25, Real.sqrt_sq (by norm_num)]
  have hv0 : arnoldiBasisVec A b 0 = WithLp.toLp 2 ![3 / 5, 4 / 5] := by
    apply WithLp.ofLp_injective 2
    rw [arnoldiBasisVec_zero, hbnorm]
    ext i
    fin_cases i <;> norm_num [b]
  have hAv0 : A.toEuclideanLin (arnoldiBasisVec A b 0) = WithLp.toLp 2 ![-1 / 5, 7 / 5] := by
    apply WithLp.ofLp_injective 2
    rw [hv0]
    ext i
    fin_cases i <;> simp [A, toLpLin_apply] <;> norm_num
  have hin00 : ⟪arnoldiBasisVec A b 0, A.toEuclideanLin (arnoldiBasisVec A b 0)⟫_ℝ = 1 := by
    rw [hAv0, hv0, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hraw0 : arnoldiRawVec A b 0 = WithLp.toLp 2 ![-4 / 5, 3 / 5] := by
    apply WithLp.ofLp_injective 2
    rw [arnoldiRawVec_def, Fin.sum_univ_one, Fin.val_zero, hin00, one_smul, hAv0, hv0]
    ext i
    fin_cases i <;> norm_num
  have hraw0_norm : ‖arnoldiRawVec A b 0‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hraw0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hv1 : arnoldiBasisVec A b 1 = WithLp.toLp 2 ![-4 / 5, 3 / 5] := by
    rw [arnoldiBasisVec_succ, hraw0_norm, RCLike.ofReal_one, inv_one, one_smul, hraw0]
  have hAv1 : A.toEuclideanLin (arnoldiBasisVec A b 1) = WithLp.toLp 2 ![6 / 5, 8 / 5] := by
    apply WithLp.ofLp_injective 2
    rw [hv1]
    ext i
    fin_cases i <;> simp [A, toLpLin_apply] <;> norm_num
  have hin01 : ⟪arnoldiBasisVec A b 0, A.toEuclideanLin (arnoldiBasisVec A b 1)⟫_ℝ = 2 := by
    rw [hv0, hAv1, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hin11 : ⟪arnoldiBasisVec A b 1, A.toEuclideanLin (arnoldiBasisVec A b 1)⟫_ℝ = 0 := by
    rw [hAv1, hv1, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num
  have hraw1 : arnoldiRawVec A b 1 = 0 := by
    apply WithLp.ofLp_injective 2
    rw [arnoldiRawVec_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hin01, hin11, zero_smul,
      add_zero, hAv1, hv0]
    ext i
    fin_cases i <;> norm_num
  have hkidx : A.krylovBreakdownIdx b = 2 := by
    have hle : A.krylovBreakdownIdx b ≤ 2 := by
      simpa using A.krylovBreakdownIdx_le_card b
    have hge : 2 ≤ A.krylovBreakdownIdx b := by
      have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![-1, 7] := by
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;> simp [A, b, toLpLin_apply] <;> norm_num
      have hli : LinearIndependent ℝ (fun j : Fin 2 ↦ (A.toEuclideanLin ^ (j : ℕ)) b) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hsum : c 0 • b + c 1 • A.toEuclideanLin b = 0 := by
          simpa [Fin.sum_univ_two] using hc
        have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hsum
        have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hsum
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hAb, b,
          Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_zero, Pi.zero_apply] at h0 h1
        fin_cases i <;> dsimp <;> linarith
      have hspan_le : Submodule.span ℝ (Set.range fun j : Fin 2 ↦ (A.toEuclideanLin ^ (j : ℕ)) b) ≤
          Module.End.krylovSubmodule A.toEuclideanLin b := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Module.End.pow_apply_mem_krylovSubmodule A.toEuclideanLin b j
      calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
        _ = Module.finrank ℝ (Submodule.span ℝ
              (Set.range fun j : Fin 2 ↦ (A.toEuclideanLin ^ (j : ℕ)) b)) :=
            (finrank_span_eq_card hli).symm
        _ ≤ A.krylovBreakdownIdx b := by
            rw [krylovBreakdownIdx_def]
            exact Submodule.finrank_mono hspan_le
    omega
  have hmatV₂ : arnoldiMatrix A b 2 = V₂ := by
    ext i k
    fin_cases k
    · fin_cases i <;> simp only [arnoldiMatrix_apply, hv0, V₂] <;> norm_num
    · fin_cases i <;> simp only [arnoldiMatrix_apply, hv1, V₂] <;> norm_num
  have hmatH₁ : arnoldiHessenberg A b 1 = H₁ := by
    ext i k
    fin_cases k
    fin_cases i
    · simp only [arnoldiHessenberg_apply, le_refl, ↓reduceIte, hin00]; rfl
    · simp only [arnoldiHessenberg_apply, ↓reduceIte, zero_add, hraw0_norm]; rfl
  have hmatH₂ : (arnoldiHessenberg A b 2).topSquare = H₂ := by
    ext i k
    fin_cases i <;> fin_cases k
    · simp only [topSquare_apply, arnoldiHessenberg_apply, Fin.val_castSucc, le_refl,
        ↓reduceIte, hin00]; rfl
    · simp only [topSquare_apply, arnoldiHessenberg_apply, Fin.val_castSucc, Nat.zero_le,
        ↓reduceIte, hin01]; rfl
    · simp only [topSquare_apply, arnoldiHessenberg_apply, Fin.val_castSucc, ↓reduceIte,
        zero_add, hraw0_norm]; rfl
    · simp only [topSquare_apply, arnoldiHessenberg_apply, Fin.val_castSucc, le_refl,
        ↓reduceIte, hin11]; rfl
  have hrect1 : A.IsRectArnoldi V₂ H₁ := by
    rw [← hmatV₂, ← hmatH₁]
    exact isRectArnoldi_arnoldiMatrix A b (by omega)
  have hdecomp2 : A.IsArnoldiDecomp V₂ H₂ 0 0 := by
    rw [← hmatV₂, ← hmatH₂]
    exact (isArnoldiDecomp_arnoldiMatrix_breakdown A b (by decide) hkidx.symm).2
  have hdetH₂ : H₂.det = -2 := by
    rw [Matrix.det_fin_two]
    norm_num [H₂]
  have hH₂ : IsUnit H₂ :=
    H₂.isUnit_iff_isUnit_det.mpr (by rw [hdetH₂]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  let x_fom : EuclideanSpace ℝ (Fin 2) :=
    V₂.toEuclideanLin (H₂⁻¹.toEuclideanLin (‖b‖ • EuclideanSpace.single 0 1))
  have hAx_fom : A.toEuclideanLin x_fom = b := by
    have hAV₂ : A * V₂ = V₂ * H₂ := hdecomp2.mul_eq_of_eq_zero rfl
    have hH₂inv : H₂.toEuclideanLin (H₂⁻¹.toEuclideanLin (‖b‖ • EuclideanSpace.single 0 1)) =
        ‖b‖ • EuclideanSpace.single 0 1 := by
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        mul_nonsing_inv H₂ (H₂.isUnit_iff_isUnit_det.mp hH₂), toLpLin_one, LinearMap.id_apply]
    have hb_eq : b = ‖b‖ • V₂.toEuclideanLin (EuclideanSpace.single 0 1) := by
      rw [← hmatV₂]
      exact arnoldiBasisVec_col_zero A b 1
    calc A.toEuclideanLin x_fom
        = (A * V₂).toEuclideanLin (H₂⁻¹.toEuclideanLin (‖b‖ • EuclideanSpace.single 0 1)) := by
            simp [x_fom, toEuclideanLin, toLpLin_mul_same]
      _ = V₂.toEuclideanLin (H₂.toEuclideanLin
            (H₂⁻¹.toEuclideanLin (‖b‖ • EuclideanSpace.single 0 1))) := by
            rw [hAV₂]; simp [toEuclideanLin, toLpLin_mul_same]
      _ = ‖b‖ • V₂.toEuclideanLin (EuclideanSpace.single 0 1) := by rw [hH₂inv, map_smul]
      _ = b := hb_eq.symm
  have hgmres2 : b - A.toEuclideanLin (A.gmresIterate b 0 2) = 0 :=
    sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA b 0 (by simp)
  have hAgmres2 : A.toEuclideanLin (A.gmresIterate b 0 2) = b := (sub_eq_zero.mp hgmres2).symm
  have hgmres_eq : A.gmresIterate b 0 2 = x_fom := by
    have hinj : Function.Injective A.toEuclideanLin := fun u v huv ↦ by
      have h' := congr_arg A⁻¹.toEuclideanLin huv
      simpa [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), toLpLin_one] using h'
    exact hinj (hAgmres2.trans hAx_fom.symm)
  exact ⟨A, b, V₂, H₁, H₂, x_fom, hA, hnsym, hV₂_ne, hkidx, hmatV₂, hmatH₁, hmatH₂, hrect1,
    hdecomp2, hH₂, rfl, hAx_fom, hAgmres2, hgmres_eq⟩

end FinTwoWitness

end Matrix
