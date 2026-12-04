module

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Normed

/-!
# Thompson Singular-Value Interlacing and Ridge-Shrinkage Spectral Identities

This module develops Thompson's singular-value interlacing inequalities for arbitrary rectangular
submatrices over `RCLike` scalars together with exact spectral and Frobenius-norm identities for
real Tikhonov / ridge-regression hat and bias operators.

## Main declarations

* `Matrix.eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues`,
  `Matrix.eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues`,
  `Matrix.PosSemidef.singularValues_euclideanLin_eq_eigenvalues₀`: identification of the sorted
  singular values of a rectangular matrix `A` with the square roots of the sorted eigenvalues of
  `A * Aᴴ` and `Aᴴ * A`, and equality with sorted eigenvalues for positive semidefinite matrices.
* `Matrix.singularValues_submatrix_le_self`, `Matrix.singularValues_le_singularValues_submatrix`,
  `Matrix.singularValues_submatrix_fin_le_and_ge`,
  `Matrix.PosSemidef.singularValues_submatrix_le_eigenvalues₀`: Thompson's two-sided singular-value
  interlacing inequalities for rectangular submatrices `A.submatrix f g`.
* `Matrix.posDef_transpose_mul_self_add_smul_one`, `Matrix.isUnit_transpose_mul_self_add_smul_one`,
  `Matrix.l2_opNorm_ridgeHat_le_one`, `Matrix.l2_opNorm_one_sub_ridgeHat_le_one`,
  `Matrix.l2_opNorm_ridgeBias_mul_le`, `Matrix.sum_sq_entries_ridgeHat_eq`,
  `Matrix.PosSemidef.posDef_add_smul`, `Matrix.PosSemidef.l2_opNorm_ridgeHat_le_one`,
  `Matrix.PosSemidef.sum_sq_entries_ridgeHat_eq`: spectral operator-norm bounds (`≤ 1`,
  `≤ √lam / 2`) and exact singular-value / eigenvalue Frobenius trace formulas for ridge hat and
  bias matrices.
* `Matrix.exists_thompson_interlacing_sharp_witness`: concrete `Fin 3 × Fin 2` witness attaining
  Thompson's lower bound and refuting any smaller index shift.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Gram-Eigenvalue and Singular-Value Bridges -/

section GramSingularBridges

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

private lemma toEuclideanLin_mul_conjTranspose_self [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ 𝕜) :
    (A * Aᴴ).toEuclideanLin =
      A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [toEuclideanLin, toLpLin_mul_same]

private lemma toEuclideanLin_conjTranspose_mul_self [DecidableEq κ] (A : Matrix ι κ 𝕜) :
    (Aᴴ * A).toEuclideanLin =
      LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
  classical
  rw [← toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [toEuclideanLin, toLpLin_mul_same]

/-- The sorted eigenvalues of the target Gram matrix `A * Aᴴ` equal the squared singular values
of `A` at every index `i : Fin (Fintype.card ι)`. -/
theorem eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ 𝕜) (i : Fin (Fintype.card ι)) :
    (isHermitian_mul_conjTranspose_self A).eigenvalues₀ i =
      (toEuclideanLin A).singularValues i ^ 2 := by
  have h1 :
      (isHermitian_mul_conjTranspose_self A).eigenvalues₀ i =
        A.toEuclideanLin.isSymmetric_self_comp_adjoint.eigenvalues
          finrank_euclideanSpace i := by
    simp only [IsHermitian.eigenvalues₀]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr
      (toEuclideanLin_mul_conjTranspose_self A) _ _ finrank_euclideanSpace) i
  rw [h1, LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint
    A.toEuclideanLin finrank_euclideanSpace i.isLt]

/-- The sorted eigenvalues of the source Gram matrix `Aᴴ * A` equal the squared singular values
of `A` at every index `i : Fin (Fintype.card κ)`. -/
theorem eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues [DecidableEq κ]
    (A : Matrix ι κ 𝕜) (i : Fin (Fintype.card κ)) :
    (isHermitian_conjTranspose_mul_self A).eigenvalues₀ i =
      (toEuclideanLin A).singularValues i ^ 2 := by
  have h1 :
      (isHermitian_conjTranspose_mul_self A).eigenvalues₀ i =
        A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues
          finrank_euclideanSpace i := by
    simp only [IsHermitian.eigenvalues₀]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr
      (toEuclideanLin_conjTranspose_mul_self A) _ _ finrank_euclideanSpace) i
  rw [h1, LinearMap.sq_singularValues_fin A.toEuclideanLin finrank_euclideanSpace i]

/-- For a positive semidefinite matrix `A : Matrix ι ι 𝕜`, the sorted singular values of
`A.toEuclideanLin` coincide with the sorted eigenvalues `hA.isHermitian.eigenvalues₀`. -/
theorem PosSemidef.singularValues_euclideanLin_eq_eigenvalues₀ [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) (i : Fin (Fintype.card ι)) :
    (toEuclideanLin A).singularValues i = hA.isHermitian.eigenvalues₀ i := by
  classical
  let hA' := hA.isHermitian
  let e : OrthonormalBasis (Fin (Fintype.card ι)) 𝕜 (EuclideanSpace 𝕜 ι) :=
    hA'.eigenvectorBasis.reindex (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm
  have heig : ∀ k : Fin (Fintype.card ι),
      (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A) (e k) =
        ((hA'.eigenvalues₀ k ^ 2 : ℝ) : 𝕜) • e k := by
    intro k
    have hev : toEuclideanLin A (e k) = (hA'.eigenvalues₀ k : 𝕜) • e k := by
      apply WithLp.ofLp_injective 2
      have hmul := hA'.mulVec_eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k)
      have heval : hA'.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) =
          hA'.eigenvalues₀ k := by
        simp [IsHermitian.eigenvalues]
      simpa only [e, OrthonormalBasis.reindex_apply, Equiv.symm_symm, toLpLin_apply,
        WithLp.ofLp_smul, heval, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hmul
    have hadj : LinearMap.adjoint (toEuclideanLin A) = toEuclideanLin A := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, hA'.eq]
    rw [LinearMap.comp_apply, hadj, hev, map_smul, hev, smul_smul, ← sq]
    norm_cast
  have hanti : Antitone (fun k : Fin (Fintype.card ι) ↦ hA'.eigenvalues₀ k ^ 2) := by
    intro a b hab
    exact pow_le_pow_left₀ (hA.eigenvalues₀_nonneg b) (hA'.eigenvalues₀_antitone hab) 2
  have hsq : (toEuclideanLin A).singularValues i ^ 2 = hA'.eigenvalues₀ i ^ 2 :=
    (toEuclideanLin A).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hanti heig i
  exact (sq_eq_sq₀ ((toEuclideanLin A).singularValues_nonneg i)
    (hA.eigenvalues₀_nonneg i)).mp hsq

end GramSingularBridges

/-! ### 2. Thompson's Singular-Value Interlacing Inequalities -/

section ThompsonInterlacing

variable {𝕜 ι₁ ι₂ κ₁ κ₂ : Type*} [RCLike 𝕜]
  [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]

private lemma inner_toEuclideanLin {r s : Type*} [Fintype r] [Fintype s]
    [DecidableEq s] (M : Matrix r s 𝕜) (u : EuclideanSpace 𝕜 s) (v : EuclideanSpace 𝕜 r) :
    ⟪v, M.toEuclideanLin u⟫_𝕜 = ∑ a : r, ∑ b : s, star (v a) * M a b * u b := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, RCLike.star_def, mulVec,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma toEuclideanLin_submatrix_eq [DecidableEq κ₁] [DecidableEq κ₂]
    (A : Matrix ι₂ κ₂ 𝕜) (f : ι₁ ↪ ι₂) (g : κ₁ ↪ κ₂) :
    (A.submatrix f g).toEuclideanLin =
      (LinearMap.adjoint (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f).toLinearMap) ∘ₗ
        A.toEuclideanLin ∘ₗ (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 g).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  refine ext_inner_left 𝕜 fun y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    inner_toEuclideanLin A]
  have hf_sum : ∀ (z : ι₂ → 𝕜),
      ∑ a : ι₂, star ((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f y) a) * z a =
        ∑ a : ι₁, star (y a) * z (f a) := fun z ↦ by
    have h := LinearIsometry.sum_mul_piLpExtendByZero f y (fun a ↦ starRingEnd 𝕜 (z a))
    have hconj := congr_arg (starRingEnd 𝕜) h
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
    calc
      ∑ a : ι₂, star ((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f y) a) * z a
          = ∑ a : ι₂, z a *
              (starRingEnd 𝕜) (((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f) y).ofLp a) :=
            Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm, RCLike.star_def]
      _ = ∑ a : ι₁, z (f a) * (starRingEnd 𝕜) (y.ofLp a) := hconj
      _ = ∑ a : ι₁, star (y a) * z (f a) :=
            Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm, RCLike.star_def]
  have hleft :
      ⟪y, (A.submatrix f g).toEuclideanLin x⟫_𝕜 =
        ∑ a : ι₁, ∑ b : κ₁, star (y a) * A (f a) (g b) * x b := by
    simpa [submatrix_apply] using inner_toEuclideanLin (A.submatrix f g) x y
  rw [hleft]
  refine Eq.symm ?_
  calc
    ∑ a : ι₂, ∑ b : κ₂,
        star ((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f y) a) * A a b *
          (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 g x) b
        = ∑ a : ι₂, star ((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f y) a) *
            ∑ b : κ₂, A a b * (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 g x) b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ a : ι₁, star (y a) *
          ∑ b : κ₂, A (f a) b * (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 g x) b :=
        hf_sum _
    _ = ∑ a : ι₁, star (y a) * ∑ b : κ₁, A (f a) (g b) * x b := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        have hg := LinearIsometry.sum_mul_piLpExtendByZero g x (fun b ↦ A (f a) b)
        simpa only [mul_comm] using hg
    _ = ∑ a : ι₁, ∑ b : κ₁, star (y a) * A (f a) (g b) * x b := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma singularValues_submatrix_rows_le_and_ge [DecidableEq κ₂]
    (A : Matrix ι₂ κ₂ 𝕜) (f : ι₁ ↪ ι₂)
    {i : ℕ} (hi : i + (Fintype.card ι₂ - Fintype.card ι₁) < Fintype.card ι₂)
    (_hik : i + (Fintype.card ι₂ - Fintype.card ι₁) < Fintype.card κ₂) :
    (toEuclideanLin A).singularValues (i + (Fintype.card ι₂ - Fintype.card ι₁)) ≤
      (toEuclideanLin (A.submatrix f id)).singularValues i := by
  classical
  let hA := isHermitian_mul_conjTranspose_self A
  have hsub_mat : (A.submatrix f id) * (A.submatrix f id)ᴴ = (A * Aᴴ).submatrix f f := by
    ext a b
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  have hcard : Fintype.card ι₁ ≤ Fintype.card ι₂ := Fintype.card_le_of_embedding f
  have hfi : i < Fintype.card ι₁ := by omega
  let idx₁ : Fin (Fintype.card ι₁) := ⟨i, hfi⟩
  have hcauchy := hA.eigenvalues₀_le_eigenvalues₀_submatrix f idx₁
  have hlhs :
      (isHermitian_mul_conjTranspose_self A).eigenvalues₀
          (Fin.cast (Nat.add_sub_of_le hcard)
            (idx₁.addNat (Fintype.card ι₂ - Fintype.card ι₁))) =
        (toEuclideanLin A).singularValues (i + (Fintype.card ι₂ - Fintype.card ι₁)) ^ 2 := by
    simpa [idx₁] using
      eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues A
        ⟨i + (Fintype.card ι₂ - Fintype.card ι₁), hi⟩
  have hrhs :
      (hA.submatrix f).eigenvalues₀ idx₁ =
        (toEuclideanLin (A.submatrix f id)).singularValues i ^ 2 := by
    have hcongr : (hA.submatrix f).eigenvalues₀ idx₁ =
        (isHermitian_mul_conjTranspose_self (A.submatrix f id)).eigenvalues₀ idx₁ := by
      simp only [IsHermitian.eigenvalues₀]
      exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr
        (congrArg toEuclideanLin hsub_mat.symm) _ _ finrank_euclideanSpace) idx₁
    rw [hcongr]
    simpa [idx₁] using
      eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues (A.submatrix f id) idx₁
  rw [hlhs, hrhs] at hcauchy
  exact (sq_le_sq₀ ((toEuclideanLin A).singularValues_nonneg _)
    ((toEuclideanLin (A.submatrix f id)).singularValues_nonneg _)).mp hcauchy

private lemma singularValues_submatrix_cols_le_and_ge [DecidableEq κ₁] [DecidableEq κ₂]
    (A : Matrix ι₂ κ₂ 𝕜) (g : κ₁ ↪ κ₂)
    {i : ℕ} (hi : i + (Fintype.card κ₂ - Fintype.card κ₁) < Fintype.card κ₂) :
    (toEuclideanLin A).singularValues (i + (Fintype.card κ₂ - Fintype.card κ₁)) ≤
      (toEuclideanLin (A.submatrix id g)).singularValues i := by
  classical
  let hA := isHermitian_conjTranspose_mul_self A
  have hsub_mat : (A.submatrix id g)ᴴ * (A.submatrix id g) = (Aᴴ * A).submatrix g g := by
    ext a b
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  have hcard : Fintype.card κ₁ ≤ Fintype.card κ₂ := Fintype.card_le_of_embedding g
  have hgi : i < Fintype.card κ₁ := by omega
  let idx₁ : Fin (Fintype.card κ₁) := ⟨i, hgi⟩
  have hcauchy := hA.eigenvalues₀_le_eigenvalues₀_submatrix g idx₁
  have hlhs :
      (isHermitian_conjTranspose_mul_self A).eigenvalues₀
          (Fin.cast (Nat.add_sub_of_le hcard)
            (idx₁.addNat (Fintype.card κ₂ - Fintype.card κ₁))) =
        (toEuclideanLin A).singularValues (i + (Fintype.card κ₂ - Fintype.card κ₁)) ^ 2 := by
    simpa [idx₁] using
      eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues A
        ⟨i + (Fintype.card κ₂ - Fintype.card κ₁), hi⟩
  have hrhs :
      (hA.submatrix g).eigenvalues₀ idx₁ =
        (toEuclideanLin (A.submatrix id g)).singularValues i ^ 2 := by
    have hcongr : (hA.submatrix g).eigenvalues₀ idx₁ =
        (isHermitian_conjTranspose_mul_self (A.submatrix id g)).eigenvalues₀ idx₁ := by
      simp only [IsHermitian.eigenvalues₀]
      exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr
        (congrArg toEuclideanLin hsub_mat.symm) _ _ finrank_euclideanSpace) idx₁
    rw [hcongr]
    simpa [idx₁] using
      eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues (A.submatrix id g) idx₁
  rw [hlhs, hrhs] at hcauchy
  exact (sq_le_sq₀ ((toEuclideanLin A).singularValues_nonneg _)
    ((toEuclideanLin (A.submatrix id g)).singularValues_nonneg _)).mp hcauchy

/-- **Thompson's singular-value interlacing (upper bound)**: every sorted singular value of any
rectangular submatrix `A.submatrix f g` (`f : ι₁ ↪ ι₂`, `g : κ₁ ↪ κ₂`) is at most the
corresponding singular value of `A`. -/
theorem singularValues_submatrix_le_self [DecidableEq κ₁] [DecidableEq κ₂]
    (A : Matrix ι₂ κ₂ 𝕜) (f : ι₁ ↪ ι₂) (g : κ₁ ↪ κ₂) (i : ℕ) :
    (toEuclideanLin (A.submatrix f g)).singularValues i ≤ (toEuclideanLin A).singularValues i := by
  rw [toEuclideanLin_submatrix_eq]
  let E_g := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 g
  let E_f := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f
  have h1 :
      (LinearMap.adjoint E_f.toLinearMap ∘ₗ A.toEuclideanLin ∘ₗ E_g.toLinearMap).singularValues i ≤
        1 * (A.toEuclideanLin ∘ₗ E_g.toLinearMap).singularValues i := by
    refine LinearMap.singularValues_comp_le _ _ (fun y ↦ ?_) i
    exact LinearMap.norm_adjoint_apply_le zero_le_one
      (fun v ↦ by simp [E_f.norm_map]) y
  have h2 :
      (A.toEuclideanLin ∘ₗ E_g.toLinearMap).singularValues i ≤
        (toEuclideanLin A).singularValues i := by
    rw [← LinearMap.singularValues_adjoint, LinearMap.adjoint_comp]
    have hbound := LinearMap.singularValues_comp_le
      (LinearMap.adjoint E_g.toLinearMap) (LinearMap.adjoint A.toEuclideanLin)
      (fun y ↦ LinearMap.norm_adjoint_apply_le zero_le_one
        (fun v ↦ by simp [E_g.norm_map]) y) i
    simpa only [one_mul, LinearMap.singularValues_adjoint] using hbound
  exact h1.trans (by simpa only [one_mul] using h2)

/-- **Thompson's singular-value interlacing (lower bound)**: for an embedding of rows `f : ι₁ ↪ ι₂`
and columns `g : κ₁ ↪ κ₂`, whenever
`i + (|ι₂| - |ι₁|) + (|κ₂| - |κ₁|) < min |ι₂| |κ₂|`,
the shifted singular value of `A` is bounded above by the `i`-th singular value of
`A.submatrix f g`. -/
theorem singularValues_le_singularValues_submatrix [DecidableEq κ₁] [DecidableEq κ₂]
    (A : Matrix ι₂ κ₂ 𝕜) (f : ι₁ ↪ ι₂) (g : κ₁ ↪ κ₂) {i : ℕ}
    (hi : i + (Fintype.card ι₂ - Fintype.card ι₁) + (Fintype.card κ₂ - Fintype.card κ₁) <
      min (Fintype.card ι₂) (Fintype.card κ₂)) :
    (toEuclideanLin A).singularValues
        (i + (Fintype.card ι₂ - Fintype.card ι₁) + (Fintype.card κ₂ - Fintype.card κ₁)) ≤
      (toEuclideanLin (A.submatrix f g)).singularValues i := by
  have hi_ι : i + (Fintype.card ι₂ - Fintype.card ι₁) + (Fintype.card κ₂ - Fintype.card κ₁) <
      Fintype.card ι₂ := lt_of_lt_of_le hi (min_le_left _ _)
  have hi_κ : i + (Fintype.card ι₂ - Fintype.card ι₁) + (Fintype.card κ₂ - Fintype.card κ₁) <
      Fintype.card κ₂ := lt_of_lt_of_le hi (min_le_right _ _)
  have hcol := singularValues_submatrix_cols_le_and_ge (A.submatrix f id) g
    (i := i) (by omega)
  have hrow := singularValues_submatrix_rows_le_and_ge A f
    (i := i + (Fintype.card κ₂ - Fintype.card κ₁))
    (by omega) (by omega)
  have hsub_eq : (A.submatrix f id).submatrix id g = A.submatrix f g := by
    ext a b; rfl
  rw [hsub_eq] at hcol
  have hidx : i + (Fintype.card κ₂ - Fintype.card κ₁) + (Fintype.card ι₂ - Fintype.card ι₁) =
      i + (Fintype.card ι₂ - Fintype.card ι₁) + (Fintype.card κ₂ - Fintype.card κ₁) := by
    omega
  rw [← hidx]
  exact hrow.trans hcol

/-- **Thompson's singular-value interlacing (`Fin` form)**: for an `m × n` matrix `A` and a
`p × q` submatrix `D = A.submatrix f g`, `σ_i(D) ≤ σ_i(A)` for all `i`, and
`σ_{i + (m - p) + (n - q)}(A) ≤ σ_i(D)` for every `i < min (p + q - m) (p + q - n)` (matching
one-based indexing `1 ≤ j ≤ min(p + q - m, p + q - n)`). -/
theorem singularValues_submatrix_fin_le_and_ge {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜)
    (f : Fin p ↪ Fin m) (g : Fin q ↪ Fin n) (i : ℕ) :
    (toEuclideanLin (A.submatrix f g)).singularValues i ≤
        (toEuclideanLin A).singularValues i ∧
      (i < min (p + q - m) (p + q - n) →
        (toEuclideanLin A).singularValues (i + (m - p) + (n - q)) ≤
          (toEuclideanLin (A.submatrix f g)).singularValues i) := by
  refine ⟨singularValues_submatrix_le_self A f g i, fun hi ↦ ?_⟩
  have hpm : p ≤ m := by simpa using Fintype.card_le_of_embedding f
  have hqn : q ≤ n := by simpa using Fintype.card_le_of_embedding g
  have hbound : i + (Fintype.card (Fin m) - Fintype.card (Fin p)) +
      (Fintype.card (Fin n) - Fintype.card (Fin q)) <
      min (Fintype.card (Fin m)) (Fintype.card (Fin n)) := by
    simp only [Fintype.card_fin]
    omega
  simpa only [Fintype.card_fin] using
    singularValues_le_singularValues_submatrix A f g hbound

/-- For an `n × n` positive semidefinite matrix `B` and an `n × N` submatrix `A = B.submatrix id g`,
the singular values of `A` are bounded above by the sorted eigenvalues of `B`. -/
theorem PosSemidef.singularValues_submatrix_le_eigenvalues₀ {n N : ℕ}
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB : B.PosSemidef) (g : Fin N ↪ Fin n) (i : Fin n) :
    (toEuclideanLin (B.submatrix id g)).singularValues i ≤
      hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  have h1 :
      (toEuclideanLin (B.submatrix id g)).singularValues (i : ℕ) ≤
        (toEuclideanLin B).singularValues (i : ℕ) :=
    singularValues_submatrix_le_self B (Function.Embedding.refl (Fin n)) g (i : ℕ)
  have h2 :
      (toEuclideanLin B).singularValues (Fin.cast (Fintype.card_fin n).symm i : ℕ) =
        hB.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) :=
    hB.singularValues_euclideanLin_eq_eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)
  simpa only [Fin.val_cast] using h1.trans_eq h2

end ThompsonInterlacing

/-! ### 3. Real Ridge-Shrinkage Spectral and Frobenius Identities -/

section RidgeShrinkage

private lemma mem_orthogonalGroup_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  simpa only [Matrix.transpose_transpose] using (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ

private lemma toEuclideanLin_orthogonal_norm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  have hunit : Q ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hisom := Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp hunit x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hisom
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using hisom)

private lemma l2_opNorm_orthogonal_mul_mul_le {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C) (hM : ‖M‖ ≤ C) :
    ‖U * M * Vᵀ‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hmul :
      ((toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap) (U * M * Vᵀ) x =
        U.toEuclideanLin (M.toEuclideanLin (Vᵀ.toEuclideanLin x)) := by
    apply WithLp.ofLp_injective 2
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul, toEuclideanLin_orthogonal_norm hU]
  have hMx :
      ‖M.toEuclideanLin (Vᵀ.toEuclideanLin x)‖ ≤ ‖M‖ * ‖Vᵀ.toEuclideanLin x‖ := by
    simpa [Matrix.l2_opNorm_def] using
      ((toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap M).le_opNorm (Vᵀ.toEuclideanLin x)
  calc
    ‖M.toEuclideanLin (Vᵀ.toEuclideanLin x)‖
        ≤ ‖M‖ * ‖Vᵀ.toEuclideanLin x‖ := hMx
    _ = ‖M‖ * ‖x‖ := by rw [toEuclideanLin_orthogonal_norm (mem_orthogonalGroup_transpose hV)]
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg x)

private lemma l2_opNorm_sigmaWeighted_le {m n : ℕ} (w : Fin (min m n) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ k : Fin (min m n), |w k| ≤ C) :
    ‖Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if h : i.1 = j.1 then w ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦
    if h : i.1 = j.1 then w ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0
  have hcoe :
      ((toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap) M x =
        M.toEuclideanLin x := rfl
  change ‖((toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
    LinearMap.toContinuousLinearMap) M x‖ ≤ C * ‖x‖
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    have hcoord (i : Fin m) :
        ‖(M.toEuclideanLin x) i‖ ^ 2 =
          if hi : i.1 < n then (w ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩) ^ 2 * ‖x ⟨i.1, hi⟩‖ ^ 2
          else 0 := by
      have hmv : M.toEuclideanLin x i = ∑ j : Fin n, M i j * x j := rfl
      rw [hmv, Real.norm_eq_abs, sq_abs]
      split_ifs with hi
      · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp [M, mul_pow, Real.norm_eq_abs, sq_abs]
        · intro j _ hj
          have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
          simp [M, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Finset.sum_eq_zero fun j _ ↦ by
          have hne : i.1 ≠ j.1 := fun h ↦ hi (h ▸ j.2)
          simp [M, hne]]
        simp
    simp_rw [hcoord]
    calc
      ∑ i : Fin m, (if hi : i.1 < n then w ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 *
            ‖x ⟨i.1, hi⟩‖ ^ 2 else 0)
          ≤ ∑ i : Fin m, (if hi : i.1 < n then C ^ 2 * ‖x ⟨i.1, hi⟩‖ ^ 2 else 0) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with hi
            · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw _) 2
            · exact le_rfl
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), C ^ 2 * ‖x j‖ ^ 2 := by
          calc
            ∑ i : Fin m, (if hi : i.1 < n then C ^ 2 * ‖x ⟨i.1, hi⟩‖ ^ 2 else 0)
                = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < n),
                      (if hi : i.1 < n then C ^ 2 * ‖x ⟨i.1, hi⟩‖ ^ 2 else 0) +
                    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < n),
                      (if hi : i.1 < n then C ^ 2 * ‖x ⟨i.1, hi⟩‖ ^ 2 else 0) :=
                  (Finset.sum_filter_add_sum_filter_not _ _ _).symm
            _ = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < n),
                    (if hi : i.1 < n then C ^ 2 * ‖x ⟨i.1, hi⟩‖ ^ 2 else 0) := by
                  have hzero :
                      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.1 < n),
                          (if hi : i.1 < n then C ^ 2 * ‖x ⟨i.1, hi⟩‖ ^ 2 else 0) = 0 :=
                    Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
                  rw [hzero, add_zero]
            _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), C ^ 2 * ‖x j‖ ^ 2 :=
                  Finset.sum_bij'
                    (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
                    (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
                    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
                    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
                    (fun _ _ ↦ Fin.ext rfl)
                    (fun _ _ ↦ Fin.ext rfl)
                    fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      _ ≤ ∑ j : Fin n, C ^ 2 * ‖x j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity
  rw [hcoe]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp hsq

private lemma sigmaMatrix_transpose_mul_self {n N : ℕ} (D : FullSVD n N) :
    D.sigmaMatrixᵀ * D.sigmaMatrix =
      Matrix.diagonal fun j : Fin N ↦
        if hj : j.1 < n then D.s ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩ ^ 2 else 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, Matrix.transpose_apply, FullSVD.sigmaMatrix_apply]
    split_ifs with ha
    · rw [Finset.sum_eq_single ⟨a.1, ha⟩]
      · simp [sq]
      · intro i _ hi
        have hne : i.1 ≠ a.1 := fun h ↦ hi (Fin.ext h)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : i.1 ≠ a.1 := fun h ↦ ha (h ▸ i.2)
        simp [hne]
  · simp only [hab, ↓reduceIte, Matrix.transpose_apply, FullSVD.sigmaMatrix_apply]
    have hba : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hia : i.1 = a.1
      · simp [hia, hba]
      · simp [hia]

private lemma inv_orthogonal_add_smul {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ) (v : Fin N → ℝ) (hv : ∀ j, 0 ≤ v j)
    {lam : ℝ} (hlam : 0 < lam) :
    (Q * Matrix.diagonal v * Qᵀ + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      Q * Matrix.diagonal (fun j ↦ (v j + lam)⁻¹) * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp hQ
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hQ
  have hlam_diag : lam • (1 : Matrix (Fin N) (Fin N) ℝ) =
      Q * Matrix.diagonal (fun _ ↦ lam) * Qᵀ := by
    have h1 : Matrix.diagonal (fun _ : Fin N ↦ lam) = lam • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]
  have hsum : Q * Matrix.diagonal v * Qᵀ + lam • (1 : Matrix (Fin N) (Fin N) ℝ) =
      Q * Matrix.diagonal (fun j ↦ v j + lam) * Qᵀ := by
    rw [hlam_diag, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
  rw [hsum]
  refine Matrix.inv_eq_left_inv ?_
  calc
    (Q * Matrix.diagonal (fun j ↦ (v j + lam)⁻¹) * Qᵀ) *
        (Q * Matrix.diagonal (fun j ↦ v j + lam) * Qᵀ)
        = Q * Matrix.diagonal (fun j ↦ (v j + lam)⁻¹) * (Qᵀ * Q) *
            Matrix.diagonal (fun j ↦ v j + lam) * Qᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal (fun j ↦ (v j + lam)⁻¹) *
          Matrix.diagonal (fun j ↦ v j + lam)) * Qᵀ := by
        rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Q * 1 * Qᵀ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; rw [← Matrix.diagonal_one]; congr 1; ext j
        exact inv_mul_cancel₀ (by linarith [hv j])
    _ = 1 := by rw [Matrix.mul_one, hQQ]

private lemma ridgeInv_eq_of_isFullSVD {n N : ℕ} {A : Matrix (Fin n) (Fin N) ℝ}
    {D : FullSVD n N} (hD : D.IsFullSVD A) {lam : ℝ} (hlam : 0 < lam) :
    (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      D.V * Matrix.diagonal (fun j : Fin N ↦
        ((if hj : j.1 < n then D.s ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩ ^ 2 else 0) + lam)⁻¹) *
        D.Vᵀ := by
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  let d : Fin N → ℝ := fun j ↦
    if hj : j.1 < n then D.s ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩ ^ 2 else 0
  have hAtA : Aᵀ * A = D.V * Matrix.diagonal d * D.Vᵀ := by
    rw [hD.2.2.2.2, FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    calc
      D.V * (D.sigmaMatrixᵀ * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)
          = D.V * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * Matrix.diagonal d * D.Vᵀ := by rw [sigmaMatrix_transpose_mul_self]
  rw [hAtA]
  exact inv_orthogonal_add_smul D.V hD.2.1 d (fun j ↦ by dsimp [d]; split_ifs <;> positivity) hlam

private lemma ridgeHat_eq_svd_of_isFullSVD {n N : ℕ} {A : Matrix (Fin n) (Fin N) ℝ}
    {D : FullSVD n N} (hD : D.IsFullSVD A) {lam : ℝ} (hlam : 0 < lam) :
    A * (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * Aᵀ =
      D.U * Matrix.diagonal (fun i : Fin n ↦
        if hi : i.1 < N then
          D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 /
            (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 + lam)
        else 0) * D.Uᵀ := by
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hD.2.1
  let dinv : Fin N → ℝ := fun j ↦
    ((if hj : j.1 < n then D.s ⟨j.1, Nat.lt_min.2 ⟨hj, j.2⟩⟩ ^ 2 else 0) + lam)⁻¹
  rw [ridgeInv_eq_of_isFullSVD hD hlam]
  nth_rw 1 [hD.2.2.2.2, FullSVD.eval_def]
  nth_rw 1 [hD.2.2.2.2]
  rw [FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hmid :
      (D.U * D.sigmaMatrix * D.Vᵀ) * (D.V * Matrix.diagonal dinv * D.Vᵀ) *
          (D.V * (D.sigmaMatrixᵀ * D.Uᵀ)) =
        D.U * (D.sigmaMatrix * Matrix.diagonal dinv * D.sigmaMatrixᵀ) * D.Uᵀ := by
    calc
      (D.U * D.sigmaMatrix * D.Vᵀ) * (D.V * Matrix.diagonal dinv * D.Vᵀ) *
          (D.V * (D.sigmaMatrixᵀ * D.Uᵀ))
          = D.U * D.sigmaMatrix * (D.Vᵀ * D.V) * Matrix.diagonal dinv * (D.Vᵀ * D.V) *
              D.sigmaMatrixᵀ * D.Uᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * Matrix.diagonal dinv * D.sigmaMatrixᵀ) * D.Uᵀ := by
          rw [hVtV, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmid]
  congr 2
  ext a b
  rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, FullSVD.sigmaMatrix_apply]
    split_ifs with ha
    · rw [Finset.sum_eq_single ⟨a.1, ha⟩]
      · simp [dinv, a.2, div_eq_mul_inv, sq]; ring
      · intro k _ hk
        have hne : a.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun k _ ↦ by
        have hne : a.1 ≠ k.1 := fun h ↦ ha (h ▸ k.2)
        simp [hne]
  · rw [Matrix.diagonal_apply_ne _ hab]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, FullSVD.sigmaMatrix_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hak : a.1 = k.1
      · have hbk : b.1 ≠ k.1 := fun h ↦ hab (Fin.ext (hak.trans h.symm))
        simp [hak, hbk]
      · simp [hak]

/-- For any real matrix `A : Matrix (Fin n) (Fin N) ℝ` and `lam > 0`, `Aᵀ * A + lam • 1` is
positive definite. -/
theorem posDef_transpose_mul_self_add_smul_one {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
  have h1 : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have h2 : (lam • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hlam
  exact h2.posSemidef_add h1

/-- For any real matrix `A : Matrix (Fin n) (Fin N) ℝ` and `lam > 0`, `Aᵀ * A + lam • 1` is
invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self_add_smul_one {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
  (posDef_transpose_mul_self_add_smul_one A hlam).isUnit

/-- The ridge hat matrix `A * (Aᵀ * A + lam • 1)⁻¹ * Aᵀ` is a contraction in Euclidean operator
norm for every `lam > 0`. -/
theorem l2_opNorm_ridgeHat_le_one {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖A * (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * Aᵀ‖ ≤ 1 := by
  obtain ⟨D, hD⟩ := exists_fullSVD A
  rw [ridgeHat_eq_svd_of_isFullSVD hD hlam]
  refine l2_opNorm_orthogonal_mul_mul_le hD.1 hD.1 _ zero_le_one ?_
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  split_ifs with hi
  · have hnn : 0 ≤ D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 /
        (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 + lam) := by positivity
    rw [abs_of_nonneg hnn]
    exact (div_le_one (by linarith [sq_nonneg (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩)])).mpr
      (by linarith)
  · simp

/-- The complementary ridge residual matrix `1 - A * (Aᵀ * A + lam • 1)⁻¹ * Aᵀ` is a contraction
in Euclidean operator norm for every `lam > 0`. -/
theorem l2_opNorm_one_sub_ridgeHat_le_one {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) -
        A * (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * Aᵀ‖ ≤ 1 := by
  obtain ⟨D, hD⟩ := exists_fullSVD A
  have hUU : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.1
  rw [ridgeHat_eq_svd_of_isFullSVD hD hlam]
  have hrew : (1 : Matrix (Fin n) (Fin n) ℝ) -
      D.U * Matrix.diagonal (fun i : Fin n ↦
        if hi : i.1 < N then
          D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 /
            (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 + lam)
        else 0) * D.Uᵀ =
      D.U * Matrix.diagonal (fun i : Fin n ↦
        1 - if hi : i.1 < N then
          D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 /
            (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 + lam)
        else 0) * D.Uᵀ := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.diagonal_one, Matrix.mul_one, hUU]
  rw [hrew]
  refine l2_opNorm_orthogonal_mul_mul_le hD.1 hD.1 _ zero_le_one ?_
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  split_ifs with hi
  · have hpos : 0 < D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 + lam := by positivity
    have hdiv : 1 - D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 /
        (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 + lam) =
        lam / (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 + lam) := by
      field_simp [hpos.ne']; ring
    rw [hdiv, abs_of_nonneg (by positivity)]
    exact (div_le_one hpos).mpr (by linarith [sq_nonneg (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩)])
  · norm_num

/-- **Ridge bias operator-norm bound**: for any real matrix `A : Matrix (Fin n) (Fin N) ℝ` and
`lam > 0`, `‖(A * (Aᵀ * A + lam • 1)⁻¹ * Aᵀ - 1) * A‖ ≤ √lam / 2`. -/
theorem l2_opNorm_ridgeBias_mul_le {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖(A * (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * Aᵀ - 1) * A‖ ≤
      Real.sqrt lam / 2 := by
  obtain ⟨D, hD⟩ := exists_fullSVD A
  have hUU : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hD.1
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hD.1
  let dhat : Fin n → ℝ := fun i ↦
    if hi : i.1 < N then
      D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 /
        (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 + lam) - 1
    else -1
  have hdiff : A * (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * Aᵀ - 1 =
      D.U * Matrix.diagonal dhat * D.Uᵀ := by
    rw [ridgeHat_eq_svd_of_isFullSVD hD hlam]
    have hdiag : Matrix.diagonal dhat =
        Matrix.diagonal (fun i : Fin n ↦
          if hi : i.1 < N then
            D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 /
              (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 + lam)
          else 0) - 1 := by
      ext a b
      rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [dhat]; split_ifs <;> ring
      · simp [hab]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
  have hprod :
      (A * (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * Aᵀ - 1) * A =
        D.U * (Matrix.diagonal dhat * D.sigmaMatrix) * D.Vᵀ := by
    rw [hdiff]
    nth_rw 1 [hD.2.2.2.2]
    rw [FullSVD.eval_def]
    calc
      D.U * Matrix.diagonal dhat * D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ)
          = D.U * Matrix.diagonal dhat * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * (Matrix.diagonal dhat * D.sigmaMatrix) * D.Vᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod]
  refine l2_opNorm_orthogonal_mul_mul_le hD.1 hD.2.1 _ (by positivity) ?_
  have hmat : Matrix.diagonal dhat * D.sigmaMatrix =
      Matrix.of fun (i : Fin n) (j : Fin N) ↦
        if h : i.1 = j.1 then
          (-lam * D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ /
            (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ ^ 2 + lam))
        else 0 := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, FullSVD.sigmaMatrix_apply]
    split_ifs with h
    · have hj : i.1 < N := h ▸ j.2
      simp only [dhat, hj, ↓reduceDIte]
      have hpos : (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hj⟩⟩ ^ 2 + lam) ≠ 0 := by positivity
      field_simp [hpos]; ring
    · simp
  rw [hmat]
  refine l2_opNorm_sigmaWeighted_le
    (fun k ↦ -lam * D.s k / (D.s k ^ 2 + lam)) (by positivity) fun k ↦ ?_
  have hs_nn : 0 ≤ D.s k := hD.2.2.1 k
  have hden_pos : 0 < D.s k ^ 2 + lam := by positivity
  have ham : 2 * (D.s k * Real.sqrt lam) ≤ D.s k ^ 2 + lam := by
    nlinarith [sq_nonneg (D.s k - Real.sqrt lam), Real.sq_sqrt hlam.le]
  rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_neg, abs_of_pos hlam, abs_of_nonneg hs_nn,
    div_le_div_iff₀ hden_pos two_pos]
  calc
    lam * D.s k * 2 = (Real.sqrt lam * Real.sqrt lam) * D.s k * 2 := by
      rw [Real.mul_self_sqrt hlam.le]
    _ = Real.sqrt lam * (2 * (D.s k * Real.sqrt lam)) := by ring
    _ ≤ Real.sqrt lam * (D.s k ^ 2 + lam) :=
        mul_le_mul_of_nonneg_left ham (Real.sqrt_nonneg lam)

private lemma sum_sq_entries_orthogonal_diagonal {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (d : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, ((U * Matrix.diagonal d * Uᵀ) i j) ^ 2 = ∑ i : Fin n, d i ^ 2 := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hsq : ∑ i : Fin n, ∑ j : Fin n, ((U * Matrix.diagonal d * Uᵀ) i j) ^ 2 =
      ((U * Matrix.diagonal d * Uᵀ)ᵀ * (U * Matrix.diagonal d * Uᵀ)).trace := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_comm
  have hgram : (U * Matrix.diagonal d * Uᵀ)ᵀ * (U * Matrix.diagonal d * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]
    calc
      (U * (Matrix.diagonal d * Uᵀ)) * (U * Matrix.diagonal d * Uᵀ)
          = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ d i * d i) = fun i ↦ d i ^ 2 from
            funext fun i ↦ (sq (d i)).symm]
  rw [hsq, hgram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- **Frobenius identity for the ridge hat matrix**:
`∑ i, ∑ j, ((A * (Aᵀ * A + lam • 1)⁻¹ * Aᵀ) i j) ^ 2 =`
`∑ k : Fin N, (σ_k(A)^2 / (σ_k(A)^2 + lam))^2`. -/
theorem sum_sq_entries_ridgeHat_eq {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∑ i : Fin n, ∑ j : Fin n,
        ((A * (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ * Aᵀ) i j) ^ 2 =
      ∑ k : Fin N,
        ((toEuclideanLin A).singularValues k ^ 2 /
          ((toEuclideanLin A).singularValues k ^ 2 + lam)) ^ 2 := by
  obtain ⟨D, hD⟩ := exists_fullSVD A
  let d : Fin n → ℝ := fun i ↦
    if hi : i.1 < N then
      D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 /
        (D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hi⟩⟩ ^ 2 + lam)
    else 0
  rw [ridgeHat_eq_svd_of_isFullSVD hD hlam, sum_sq_entries_orthogonal_diagonal hD.1 d]
  let f : Fin n → ℝ := fun i ↦ d i ^ 2
  let g : Fin N → ℝ := fun k ↦
    ((toEuclideanLin A).singularValues k ^ 2 /
      ((toEuclideanLin A).singularValues k ^ 2 + lam)) ^ 2
  have hbij :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < N), f i =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < n), g k := by
    refine Finset.sum_bij'
      (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ ↦ Fin.ext rfl)
      (fun _ _ ↦ Fin.ext rfl)
      fun i hi ↦ ?_
    have hiN : i.1 < N := (Finset.mem_filter.mp hi).2
    have hsing : D.s ⟨i.1, Nat.lt_min.2 ⟨i.2, hiN⟩⟩ = (toEuclideanLin A).singularValues i.1 :=
      hD.singularValues_eq ⟨i.1, Nat.lt_min.2 ⟨i.2, hiN⟩⟩
    simp [f, g, d, hiN, hsing]
  have hzero_f : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < N), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hnot : ¬ i.1 < N := (Finset.mem_filter.mp hi).2
      simp [f, d, hnot]
  have hzero_g : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 < n), g k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hnot : ¬ k.1 < n := (Finset.mem_filter.mp hk).2
      have hfin_rank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤ k.1 := by
        simpa [finrank_euclideanSpace] using le_of_not_gt hnot
      have hsing0 := (toEuclideanLin A).singularValues_of_finrank_le_right hfin_rank
      simp [g, hsing0]
  calc
    ∑ i : Fin n, f i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < N), f i +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < N), f i :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ = ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < n), g k +
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.1 < n), g k := by
        rw [hbij, hzero_f, hzero_g]
    _ = ∑ k : Fin N, g k := Finset.sum_filter_add_sum_filter_not _ _ _

private lemma posSemidef_ridgeHat_eq_spectral {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    let hH := hB.isHermitian
    let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      B * (B + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        U * Matrix.diagonal (fun i ↦ hH.eigenvalues i / (hH.eigenvalues i + lam)) * Uᵀ := by
  let hH := hB.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  have hBspec : B = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hBinv : (B + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i + lam)⁻¹) * Uᵀ := by
    nth_rw 1 [hBspec]
    exact inv_orthogonal_add_smul U hU hH.eigenvalues hB.eigenvalues_nonneg hlam
  refine ⟨hU, ?_⟩
  rw [hBinv]
  nth_rw 1 [hBspec]
  calc
    (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *
        (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i + lam)⁻¹) * Uᵀ)
        = U * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i + lam)⁻¹) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal hH.eigenvalues *
          Matrix.diagonal (fun i ↦ (hH.eigenvalues i + lam)⁻¹)) * Uᵀ := by
        rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i / (hH.eigenvalues i + lam)) * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]; rfl

/-- For a real positive semidefinite matrix `B : Matrix (Fin n) (Fin n) ℝ` and `lam > 0`,
`B + lam • 1` is positive definite. -/
theorem PosSemidef.posDef_add_smul {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (B + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  (Matrix.PosDef.one.smul hlam).posSemidef_add hB

/-- For a real positive semidefinite matrix `B` and `lam > 0`, `B * (B + lam • 1)⁻¹` has
Euclidean operator norm at most `1`. -/
theorem PosSemidef.l2_opNorm_ridgeHat_le_one {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ‖B * (B + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹‖ ≤ 1 := by
  obtain ⟨hU, hprod⟩ := posSemidef_ridgeHat_eq_spectral hB hlam
  rw [hprod]
  refine l2_opNorm_orthogonal_mul_mul_le hU hU _ zero_le_one ?_
  rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hnn : 0 ≤ hB.isHermitian.eigenvalues i := hB.eigenvalues_nonneg i
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (by linarith))]
  exact (div_le_one (by linarith)).mpr (by linarith)

/-- Exact squared Frobenius norm of the positive-semidefinite ridge hat matrix
`B * (B + lam • 1)⁻¹` in terms of the sorted eigenvalues of `B`. -/
theorem PosSemidef.sum_sq_entries_ridgeHat_eq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ∑ i : Fin n, ∑ j : Fin n,
        ((B * (B + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) i j) ^ 2 =
      ∑ k : Fin (Fintype.card (Fin n)),
        (hB.isHermitian.eigenvalues₀ k / (hB.isHermitian.eigenvalues₀ k + lam)) ^ 2 := by
  obtain ⟨hU, hprod⟩ := posSemidef_ridgeHat_eq_spectral hB hlam
  rw [hprod, sum_sq_entries_orthogonal_diagonal hU]
  refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
    _ _ fun k ↦ ?_).symm
  rw [hB.isHermitian.eigenvalues_apply_equivOfCardEq k]

end RidgeShrinkage

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Thompson shift sharpness witness on `Fin 3 × Fin 2`**: for the rank-2 diagonal matrix
`A = diag(3, 1)` padded with a zero third row and its `2 × 1` submatrix `D = A.submatrix f g`
dropping the first row and second column (`m = 3, n = 2, p = 2, q = 1`), Thompson's shift
`i + (m - p) + (n - q) = 0 + 1 + 1 = 2` hits `σ₂(A) = 0 ≤ 0 = σ₀(D)`, whereas a smaller shift
(`1` instead of `2`) fails because `σ₁(A) = 1 > 0 = σ₀(D)`. -/
theorem exists_thompson_interlacing_sharp_witness :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (f : Fin 2 ↪ Fin 3) (g : Fin 1 ↪ Fin 2),
      (toEuclideanLin A).singularValues 2 ≤ (toEuclideanLin (A.submatrix f g)).singularValues 0 ∧
      (toEuclideanLin (A.submatrix f g)).singularValues 0 <
        (toEuclideanLin A).singularValues 1 := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 1 else 0
  let f : Fin 2 ↪ Fin 3 := ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun a b h ↦ by
    ext; exact Nat.add_right_cancel (congrArg Fin.val h)⟩
  let g : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  have hf_ne (i : Fin 2) : f i ≠ 0 := fun h ↦ by
    have hv : (f i).1 = (0 : Fin 3).1 := congrArg Fin.val h
    change i.1 + 1 = 0 at hv
    omega
  have hg_eq (j : Fin 1) : g j = 0 := rfl
  have hD0 : A.submatrix f g = 0 := by
    ext i j
    simp [A, hf_ne i, hg_eq j]
  refine ⟨A, f, g, ?_, ?_⟩
  · have hA2 : (toEuclideanLin A).singularValues 2 = 0 :=
      (toEuclideanLin A).singularValues_of_finrank_le (by simp [finrank_euclideanSpace])
    simp [hD0, hA2]
  · have hGram : Aᵀ * A = Matrix.diagonal ![9, 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, A, Function.swap]; norm_num
    have hD_zero : (toEuclideanLin (A.submatrix f g)).singularValues 0 = 0 := by simp [hD0]
    rw [hD_zero, LinearMap.singularValues_pos_iff_lt_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin]
    have hcard : (Matrix.diagonal (![9, 1] : Fin 2 → ℝ)).rank = 2 := by
      rw [Matrix.rank_diagonal,
        Fintype.card_congr (Equiv.subtypeUnivEquiv fun i ↦ by fin_cases i <;> norm_num),
        Fintype.card_fin]
    have hsub : (Aᵀ * A).rank ≤ A.rank := Matrix.rank_mul_le_right Aᵀ A
    rw [hGram, hcard] at hsub
    exact lt_of_lt_of_le (by decide) hsub

end Witnesses

end Matrix
