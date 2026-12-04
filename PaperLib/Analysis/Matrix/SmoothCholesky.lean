module

public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Geometry.Riemannian.WeightedStiefel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Full-Column-Rank Real Matrices and Smooth Upper-Triangular Cholesky Factorization

This module develops the open set `Matrix.fullColRankMatrixSet n r` of full-column-rank real
`n × r` matrices and the smooth (`C^∞`) positive-diagonal upper-triangular Cholesky factorization
`Matrix.smoothCholeskyUpper` on positive-definite real `r × r` matrices.

## Main declarations

* `Matrix.fullColRankMatrixSet`, `Matrix.mem_fullColRankMatrixSet_iff_mulVec_injective`,
  `Matrix.mem_fullColRankMatrixSet_iff_rank_eq`, `Matrix.isOpen_fullColRankMatrixSet`,
  `Matrix.stiefelMatrixSet_subset_fullColRankMatrixSet`,
  `Matrix.mul_mem_fullColRankMatrixSet_of_posDef`, `Matrix.mul_mem_fullColRankMatrixSet_of_isUnit`:
  open set `{A | (Aᵀ * A).PosDef}` of full-column-rank real `n × r` matrices.
* `Matrix.exists_isUpperTriangular_transpose_mul_self`, `Matrix.smoothCholeskyUpper`,
  `Matrix.isUpperTriangular_smoothCholeskyUpper`, `Matrix.smoothCholeskyUpper_diag_pos`,
  `Matrix.transpose_smoothCholeskyUpper_mul_self`,
  `Matrix.smoothCholeskyUpper_eq_of_isUpperTriangular`, `Matrix.smoothCholeskyUpper_one`,
  `Matrix.smoothCholeskyUpper_transpose_mul_self`, `Matrix.isUnit_smoothCholeskyUpper`,
  `Matrix.contDiffAt_smoothCholeskyUpper_of_symPart_posDef`,
  `Matrix.contDiffAt_smoothCholeskyUpper`, `Matrix.contDiffOn_smoothCholeskyUpper`: unique
  positive-diagonal upper-triangular Cholesky factor `R` (`Rᵀ * R = S`), extended smoothly via
  `Matrix.symPart S` on an open neighborhood of positive-definite matrices.
* `Matrix.smoothCholeskyUpper_witness_fin2_fin2`: concrete non-diagonal `2 × 2` witness.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius ContDiff

namespace Matrix

/-! ### 1. Open set of real full-column-rank matrices -/

section FullColRank

private lemma posDef_transpose_mul_self_of_mulVec_injective {n r : ℕ}
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : Function.Injective A.mulVec) : (Aᵀ * A).PosDef := by
  have hherm : (Aᵀ * A).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self A
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx (hA (by simpa using h0))
  have hquad : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ i : Fin n, (A *ᵥ x) i ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_trivial, vecMul_transpose, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [hquad]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hAx
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_iff.mpr hi₀⟩

private lemma posDef_one_real (r : ℕ) : (1 : Matrix (Fin r) (Fin r) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos isHermitian_one fun x hx ↦ ?_
  rw [one_mulVec, star_trivial, dotProduct]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  simpa only [sq] using
    Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i)) ⟨i₀, Finset.mem_univ _, mul_self_pos.mpr hi₀⟩

/-- The set of real `n × r` matrices whose Gram matrix `Aᵀ * A` is positive definite,
equivalently the open set of real `n × r` matrices of full column rank `r`. -/
def fullColRankMatrixSet (n r : ℕ) : Set (Matrix (Fin n) (Fin r) ℝ) :=
  {A : Matrix (Fin n) (Fin r) ℝ | (Aᵀ * A).PosDef}

/-- Definitional expansion of `Matrix.fullColRankMatrixSet`. -/
theorem fullColRankMatrixSet_def (n r : ℕ) :
    fullColRankMatrixSet n r = {A : Matrix (Fin n) (Fin r) ℝ | (Aᵀ * A).PosDef} := rfl

/-- Membership criterion for `Matrix.fullColRankMatrixSet`. -/
@[simp, grind =]
theorem mem_fullColRankMatrixSet_iff {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ} :
    A ∈ fullColRankMatrixSet n r ↔ (Aᵀ * A).PosDef := Iff.rfl

/-- A real `n × r` matrix belongs to `Matrix.fullColRankMatrixSet n r` if and only if
`A.mulVec` is injective. -/
theorem mem_fullColRankMatrixSet_iff_mulVec_injective {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ} :
    A ∈ fullColRankMatrixSet n r ↔ Function.Injective A.mulVec := by
  refine ⟨fun hA x y hxy ↦ hA.mulVec_injective ?_, fun hA ↦ ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  · exact posDef_transpose_mul_self_of_mulVec_injective hA

/-- A real `n × r` matrix belongs to `Matrix.fullColRankMatrixSet n r` if and only if it has
rank `r`. -/
theorem mem_fullColRankMatrixSet_iff_rank_eq {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ} :
    A ∈ fullColRankMatrixSet n r ↔ A.rank = r := by
  rw [mem_fullColRankMatrixSet_iff_mulVec_injective]
  change Function.Injective A.mulVecLin ↔ A.rank = r
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hrk := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℝ (Fin r → ℝ) at hrk
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  have hle : A.rank ≤ r := by simpa using A.rank_le_card_width
  omega

/-- Every matrix in `Matrix.fullColRankMatrixSet n r` satisfies `r ≤ n`. -/
theorem le_of_mem_fullColRankMatrixSet {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) : r ≤ n := by
  rw [← mem_fullColRankMatrixSet_iff_rank_eq.mp hA]
  simpa using A.rank_le_card_height

/-- `Matrix.fullColRankMatrixSet n r` is open in `Matrix (Fin n) (Fin r) ℝ`. -/
theorem isOpen_fullColRankMatrixSet (n r : ℕ) : IsOpen (fullColRankMatrixSet n r) := by
  have hpre : fullColRankMatrixSet n r =
      (fun A : Matrix (Fin n) (Fin r) ℝ ↦ Aᵀ * A) ⁻¹'
        {M : Matrix (Fin r) (Fin r) ℝ | ∀ x : Fin r → ℝ, x ≠ 0 →
          0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} := by
    ext A
    rw [mem_fullColRankMatrixSet_iff, Set.mem_preimage]
    refine ⟨fun hA x hx ↦ hA.re_dotProduct_pos hx, fun hpos ↦ ?_⟩
    have hherm : (Aᵀ * A).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self A
    exact PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ by
      simpa only [RCLike.re_to_real] using hpos x hx
  rw [hpre]
  exact (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin r) (𝕜 := ℝ)).preimage
    (continuous_id.matrix_transpose.matrix_mul continuous_id)

/-- Every matrix on the real Stiefel manifold `Matrix.stiefelMatrixSet (Fin n) (Fin r)` has
full column rank. -/
theorem stiefelMatrixSet_subset_fullColRankMatrixSet (n r : ℕ) :
    stiefelMatrixSet (Fin n) (Fin r) ⊆ fullColRankMatrixSet n r := fun _ hQ ↦
  mem_fullColRankMatrixSet_iff_mulVec_injective.mpr
    (mem_stiefelMatrixSet_iff.mp hQ).mulVec_injective

/-- Left multiplication by a positive-definite `n × n` matrix preserves full column rank on
`Matrix.stiefelMatrixSet (Fin n) (Fin r)`. -/
theorem mul_mem_fullColRankMatrixSet_of_posDef {n r : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {Q : Matrix (Fin n) (Fin r) ℝ} (hQ : Q ∈ stiefelMatrixSet (Fin n) (Fin r)) :
    M * Q ∈ fullColRankMatrixSet n r := by
  rw [mem_fullColRankMatrixSet_iff_mulVec_injective]
  have hcomp : (M * Q).mulVec = M.mulVec ∘ Q.mulVec := funext fun x ↦ (mulVec_mulVec x M Q).symm
  rw [hcomp]
  exact hM.mulVec_injective.comp (mem_stiefelMatrixSet_iff.mp hQ).mulVec_injective

/-- Right multiplication by an invertible `r × r` matrix preserves `Matrix.fullColRankMatrixSet`.
-/
theorem mul_mem_fullColRankMatrixSet_of_isUnit {n r : ℕ} {A : Matrix (Fin n) (Fin r) ℝ}
    (hA : A ∈ fullColRankMatrixSet n r) {M : Matrix (Fin r) (Fin r) ℝ} (hM : IsUnit M) :
    A * M ∈ fullColRankMatrixSet n r := by
  rw [mem_fullColRankMatrixSet_iff_mulVec_injective] at hA ⊢
  have hcomp : (A * M).mulVec = A.mulVec ∘ M.mulVec := funext fun x ↦ (mulVec_mulVec x A M).symm
  rw [hcomp]
  exact hA.comp (mulVec_injective_of_isUnit hM)

end FullColRank

/-! ### 2. Smooth upper-triangular Cholesky factor `Matrix.smoothCholeskyUpper` -/

section SmoothCholeskyUpper

/-- Existence of a positive-diagonal upper-triangular Cholesky factor `R` (`Rᵀ * R = S`) for any
real positive-definite matrix `S`. -/
theorem exists_isUpperTriangular_transpose_mul_self {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ,
      R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ Rᵀ * R = S := by
  cases r with
  | zero => exact ⟨1, blockTriangular_one, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  | succ k =>
    obtain ⟨R, hR, hpos, hRR⟩ := hS.exists_isUpperTriangular_conjTranspose_mul_self_eq
    exact ⟨R, hR, hpos, by simpa only [conjTranspose_eq_transpose_of_trivial] using hRR⟩

private lemma isUpperTriangular_eq_of_transpose_mul_self_eq {r : ℕ}
    {R₁ R₂ : Matrix (Fin r) (Fin r) ℝ}
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hpos₁ : ∀ i, 0 < R₁ i i) (hpos₂ : ∀ i, 0 < R₂ i i)
    (hgram : R₁ᵀ * R₁ = R₂ᵀ * R₂) : R₁ = R₂ := by
  have hdet₁ : IsUnit R₁.det := by
    rw [det_of_isUpperTriangular hR₁, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos₁ i).ne'
  let _ : Invertible R₁ := invertibleOfIsUnitDet R₁ hdet₁
  have hR₁_inv_tri : R₁⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hR₁
  let M : Matrix (Fin r) (Fin r) ℝ := R₂ * R₁⁻¹
  have hM_tri : M.IsUpperTriangular := hR₂.mul hR₁_inv_tri
  have hM_unit : M ∈ unitaryGroup (Fin r) ℝ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    have hinv_t : (R₁⁻¹)ᵀ * R₁ᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv R₁ hdet₁, transpose_one]
    calc (R₂ * R₁⁻¹)ᵀ * (R₂ * R₁⁻¹)
        = (R₁⁻¹)ᵀ * (R₂ᵀ * R₂) * R₁⁻¹ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = (R₁⁻¹)ᵀ * (R₁ᵀ * R₁) * R₁⁻¹ := by rw [← hgram]
      _ = ((R₁⁻¹)ᵀ * R₁ᵀ) * (R₁ * R₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_t, mul_nonsing_inv R₁ hdet₁, Matrix.one_mul]
  have hM_pos : ∀ i : Fin r, 0 < M i i := fun i ↦ by
    dsimp only [M]
    rw [mul_apply_diag_of_isUpperTriangular hR₂ hR₁_inv_tri]
    have hinv_diag : R₁⁻¹ i i * R₁ i i = 1 := inv_apply_diag_mul_of_isUpperTriangular hR₁ i
    have hinv_pos : 0 < R₁⁻¹ i i := by nlinarith [hpos₁ i]
    exact mul_pos (hpos₂ i) hinv_pos
  have hM_one : M = 1 := hM_tri.eq_one_of_mem_unitaryGroup hM_unit hM_pos
  calc R₁ = 1 * R₁ := (Matrix.one_mul R₁).symm
    _ = M * R₁ := by rw [hM_one]
    _ = R₂ * (R₁⁻¹ * R₁) := by simp only [M, Matrix.mul_assoc]
    _ = R₂ := by rw [nonsing_inv_mul R₁ hdet₁, Matrix.mul_one]

/-- Canonical positive-diagonal upper-triangular Cholesky factor `R` of a positive-definite real
matrix `S` (`Rᵀ * R = S`), extended smoothly via `Matrix.symPart S = (1 / 2) • (S + Sᵀ)` so that
it is `C^∞` on an open ambient neighborhood of `{S | S.PosDef}` in `Matrix (Fin r) (Fin r) ℝ`.
-/
noncomputable def smoothCholeskyUpper {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ := by
  classical
  exact if h : (symPart S).PosDef then (exists_isUpperTriangular_transpose_mul_self h).choose else 0

/-- Definitional expansion of `Matrix.smoothCholeskyUpper`. -/
theorem smoothCholeskyUpper_def {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    smoothCholeskyUpper S = by
      classical
      exact if h : (symPart S).PosDef then
        (exists_isUpperTriangular_transpose_mul_self h).choose else 0 := rfl

private lemma smoothCholeskyUpper_spec_of_symPart {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : (symPart S).PosDef) :
    (smoothCholeskyUpper S).IsUpperTriangular ∧
      (∀ i, 0 < smoothCholeskyUpper S i i) ∧
      (smoothCholeskyUpper S)ᵀ * smoothCholeskyUpper S = symPart S := by
  classical
  have h_eq :
      smoothCholeskyUpper S = (exists_isUpperTriangular_transpose_mul_self hS).choose := by
    rw [smoothCholeskyUpper_def]
    simp only [hS, ↓reduceDIte]
  rw [h_eq]
  exact (exists_isUpperTriangular_transpose_mul_self hS).choose_spec

private lemma smoothCholeskyUpper_spec {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) :
    (smoothCholeskyUpper S).IsUpperTriangular ∧
      (∀ i, 0 < smoothCholeskyUpper S i i) ∧
      (smoothCholeskyUpper S)ᵀ * smoothCholeskyUpper S = S := by
  have hsym : symPart S = S := (symPart_eq_self_iff S).mpr hS.isHermitian.isSymm
  have hS' : (symPart S).PosDef := by rwa [hsym]
  have hspec := smoothCholeskyUpper_spec_of_symPart hS'
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.trans hsym⟩

/-- For a positive-definite matrix `S`, `Matrix.smoothCholeskyUpper S` is upper triangular. -/
theorem isUpperTriangular_smoothCholeskyUpper {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) : (smoothCholeskyUpper S).IsUpperTriangular :=
  (smoothCholeskyUpper_spec hS).1

/-- For a positive-definite matrix `S`, every diagonal entry of `Matrix.smoothCholeskyUpper S` is
strictly positive. -/
theorem smoothCholeskyUpper_diag_pos {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef)
    (i : Fin r) : 0 < smoothCholeskyUpper S i i :=
  (smoothCholeskyUpper_spec hS).2.1 i

/-- For a positive-definite matrix `S`, `(smoothCholeskyUpper S)ᵀ * smoothCholeskyUpper S = S`. -/
@[simp, grind =]
theorem transpose_smoothCholeskyUpper_mul_self {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) : (smoothCholeskyUpper S)ᵀ * smoothCholeskyUpper S = S :=
  (smoothCholeskyUpper_spec hS).2.2

/-- Uniqueness of `Matrix.smoothCholeskyUpper`: any upper-triangular matrix `R` with positive
diagonal satisfying `Rᵀ * R = S` equals `Matrix.smoothCholeskyUpper S`. -/
theorem smoothCholeskyUpper_eq_of_isUpperTriangular {r : ℕ} {S R : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) (hR : R.IsUpperTriangular) (hpos : ∀ i, 0 < R i i) (hgram : Rᵀ * R = S) :
    smoothCholeskyUpper S = R :=
  isUpperTriangular_eq_of_transpose_mul_self_eq (isUpperTriangular_smoothCholeskyUpper hS) hR
    (smoothCholeskyUpper_diag_pos hS) hpos
    ((transpose_smoothCholeskyUpper_mul_self hS).trans hgram.symm)

/-- The Cholesky factor of the identity matrix is the identity matrix. -/
@[simp]
theorem smoothCholeskyUpper_one {r : ℕ} :
    smoothCholeskyUpper (1 : Matrix (Fin r) (Fin r) ℝ) = 1 :=
  smoothCholeskyUpper_eq_of_isUpperTriangular (posDef_one_real r) blockTriangular_one
    (fun i ↦ by simp) (by simp)

/-- Idempotence of `Matrix.smoothCholeskyUpper` on positive-diagonal upper-triangular matrices:
`smoothCholeskyUpper (Rᵀ * R) = R`. -/
theorem smoothCholeskyUpper_transpose_mul_self {r : ℕ} {R : Matrix (Fin r) (Fin r) ℝ}
    (hR : R.IsUpperTriangular) (hpos : ∀ i, 0 < R i i) :
    smoothCholeskyUpper (Rᵀ * R) = R := by
  have hR_inj : Function.Injective R.mulVec := by
    refine mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det R).mpr ?_)
    rw [det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'
  exact smoothCholeskyUpper_eq_of_isUpperTriangular
    (posDef_transpose_mul_self_of_mulVec_injective hR_inj) hR hpos rfl

/-- For a positive-definite matrix `S`, `Matrix.smoothCholeskyUpper S` is invertible. -/
theorem isUnit_smoothCholeskyUpper {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) :
    IsUnit (smoothCholeskyUpper S) := by
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular (isUpperTriangular_smoothCholeskyUpper hS),
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (smoothCholeskyUpper_diag_pos hS i).ne'

private abbrev TriIdx (r : ℕ) : Type := { p : Fin r × Fin r // p.1 ≤ p.2 }

private abbrev TriSpace (r : ℕ) : Type := EuclideanSpace ℝ (TriIdx r)

private noncomputable def mulCLM {l m p : ℕ} :
    Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin p) ℝ →L[ℝ] Matrix (Fin l) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ A * B
          map_add' := fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
          map_smul' := fun c B ↦ Matrix.mul_smul A c B }
      map_add' := fun A₁ A₂ ↦ by
        ext B i j
        simp [Matrix.add_mul]
      map_smul' := fun c A ↦ by
        ext B i j
        simp [Matrix.smul_mul] }

private lemma mulCLM_apply {l m p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) : mulCLM A B = A * B := by
  change (A * B) = A * B
  rfl

private noncomputable def transposeCLM {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma transposeCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    transposeCLM A = Aᵀ := rfl

private noncomputable def symPartCLM (r : ℕ) :
    Matrix (Fin r) (Fin r) ℝ →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := symPart
      map_add' := fun S₁ S₂ ↦ symPart_add S₁ S₂
      map_smul' := fun c S ↦ symPart_smul S c }

private lemma symPartCLM_apply {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    symPartCLM r S = symPart S := rfl

private noncomputable def upperToMat (r : ℕ) : TriSpace r →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Matrix.of fun i j ↦ if h : i ≤ j then v ⟨(i, j), h⟩ else 0
      map_add' := fun v₁ v₂ ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply, PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> simp }

private lemma upperToMat_apply {r : ℕ} (v : TriSpace r) (i j : Fin r) :
    upperToMat r v i j = if h : i ≤ j then v ⟨(i, j), h⟩ else 0 := rfl

private lemma isUpperTriangular_upperToMat {r : ℕ} (v : TriSpace r) :
    (upperToMat r v).IsUpperTriangular := by
  intro i j hij
  have hnot : ¬ (i ≤ j) := not_le.mpr hij
  simp [upperToMat_apply, hnot]

private lemma upperToMat_eq_zero_iff {r : ℕ} (v : TriSpace r) :
    upperToMat r v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  ext ⟨⟨i, j⟩, hij⟩
  have hij0 := congr_fun (congr_fun h i) j
  simp only [upperToMat_apply, hij, ↓reduceDIte, Matrix.zero_apply] at hij0
  exact hij0

private noncomputable def matToTri (r : ℕ) : Matrix (Fin r) (Fin r) ℝ →L[ℝ] TriSpace r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun S ↦ WithLp.toLp 2 fun p : TriIdx r ↦ symPart S p.1.1 p.1.2
      map_add' := fun S₁ S₂ ↦ by
        ext p
        simp only [PiLp.add_apply, symPart_apply, Matrix.add_apply]
        ring
      map_smul' := fun c S ↦ by
        ext p
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, symPart_apply, Matrix.smul_apply]
        ring }

private lemma matToTri_apply {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (p : TriIdx r) :
    matToTri r S p = symPart S p.1.1 p.1.2 := rfl

private lemma eq_symPart_of_matToTri_eq {r : ℕ} {M S : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.IsSymm) (h : matToTri r M = matToTri r S) : M = symPart S := by
  ext i j
  rcases le_total i j with hij | hji
  · have hp : symPart M i j = symPart S i j := congr_fun (congrArg WithLp.ofLp h) ⟨(i, j), hij⟩
    have hMeq : symPart M = M := (symPart_eq_self_iff M).mpr hM
    rwa [hMeq] at hp
  · have hp : symPart M j i = symPart S j i := congr_fun (congrArg WithLp.ofLp h) ⟨(j, i), hji⟩
    have hMeq : symPart M = M := (symPart_eq_self_iff M).mpr hM
    have hMji : M j i = M i j := by
      simpa only [Matrix.transpose_apply] using congr_fun (congr_fun hM.eq i) j
    have hSji : symPart S j i = symPart S i j := by
      simpa only [Matrix.transpose_apply] using congr_fun (congr_fun (isSymm_symPart S).eq i) j
    rw [hMeq, hMji, hSji] at hp
    exact hp

private noncomputable def gramTri (r : ℕ) (v : TriSpace r) : TriSpace r :=
  matToTri r ((upperToMat r v)ᵀ * upperToMat r v)

private noncomputable def gramTriFDeriv (r : ℕ) (v : TriSpace r) : TriSpace r →L[ℝ] TriSpace r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δv ↦ matToTri r ((upperToMat r Δv)ᵀ * upperToMat r v +
        (upperToMat r v)ᵀ * upperToMat r Δv)
      map_add' := fun Δ₁ Δ₂ ↦ by
        simp only [map_add, transpose_add, Matrix.add_mul, Matrix.mul_add]
        abel
      map_smul' := fun c Δv ↦ by
        rw [map_smul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, map_smul]
        rfl }

private lemma contDiff_gramTri (r : ℕ) : ContDiff ℝ ⊤ (gramTri r) := by
  have hbilin : ContDiff ℝ ⊤ (fun v : TriSpace r ↦
      mulCLM (transposeCLM (upperToMat r v)) (upperToMat r v)) :=
    (mulCLM (l := r) (m := r) (p := r)).isBoundedBilinearMap.contDiff.comp
      ((transposeCLM.contDiff.comp (upperToMat r).contDiff).prodMk (upperToMat r).contDiff)
  have hcomp := (matToTri r).contDiff.comp hbilin
  change ContDiff ℝ ⊤ (gramTri r) at hcomp
  exact hcomp

private lemma hasFDerivAt_gramTri {r : ℕ} (v : TriSpace r) :
    HasFDerivAt (gramTri r) (gramTriFDeriv r v) v := by
  have h1 : HasFDerivAt (fun x : TriSpace r ↦ transposeCLM (upperToMat r x))
      (transposeCLM.comp (upperToMat r)) v :=
    (transposeCLM.comp (upperToMat r)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : TriSpace r ↦ upperToMat r x) (upperToMat r) v :=
    (upperToMat r).hasFDerivAt
  have hhmul := ((mulCLM (l := r) (m := r) (p := r)).isBoundedBilinearMap.hasFDerivAt
    (transposeCLM (upperToMat r v), upperToMat r v)).comp v (h1.prodMk h2)
  have hcomp := (matToTri r).hasFDerivAt.comp v hhmul
  change HasFDerivAt (gramTri r) _ v at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun Δv ↦ ?_)
  change matToTri r ((upperToMat r v)ᵀ * upperToMat r Δv +
      (upperToMat r Δv)ᵀ * upperToMat r v) =
    matToTri r ((upperToMat r Δv)ᵀ * upperToMat r v +
      (upperToMat r v)ᵀ * upperToMat r Δv)
  rw [add_comm ((upperToMat r v)ᵀ * upperToMat r Δv)]

private lemma gramTriFDeriv_injective {r : ℕ} {v : TriSpace r}
    (hpos : ∀ i, 0 < upperToMat r v i i) : Function.Injective (gramTriFDeriv r v) := by
  rw [injective_iff_map_eq_zero]
  intro Δv hzero
  let R := upperToMat r v
  let ΔR := upperToMat r Δv
  have hR_tri : R.IsUpperTriangular := isUpperTriangular_upperToMat v
  have hΔR_tri : ΔR.IsUpperTriangular := isUpperTriangular_upperToMat Δv
  have hsym : (ΔRᵀ * R + Rᵀ * ΔR).IsSymm := by
    change (ΔRᵀ * R + Rᵀ * ΔR)ᵀ = ΔRᵀ * R + Rᵀ * ΔR
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
      add_comm]
  have hzero' : matToTri r (ΔRᵀ * R + Rᵀ * ΔR) = matToTri r 0 :=
    hzero.trans (map_zero (matToTri r)).symm
  have hsum : ΔRᵀ * R + Rᵀ * ΔR = 0 := by
    rw [eq_symPart_of_matToTri_eq hsym hzero', symPart_zero]
  have hdet : IsUnit R.det := by
    rw [det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'
  let _ : Invertible R := invertibleOfIsUnitDet R hdet
  let M : Matrix (Fin r) (Fin r) ℝ := ΔR * R⁻¹
  have hM_tri : M.IsUpperTriangular := hΔR_tri.mul (blockTriangular_inv_of_blockTriangular hR_tri)
  have hM_skew : Mᵀ + M = 0 := by
    have hinv_t : (R⁻¹)ᵀ * Rᵀ = 1 := by
      rw [← transpose_mul, mul_nonsing_inv R hdet, transpose_one]
    calc Mᵀ + M = (R⁻¹)ᵀ * ΔRᵀ * (R * R⁻¹) + ((R⁻¹)ᵀ * Rᵀ) * (ΔR * R⁻¹) := by
          simp only [M, transpose_mul, mul_nonsing_inv R hdet, Matrix.mul_one, hinv_t,
            Matrix.one_mul]
      _ = (R⁻¹)ᵀ * (ΔRᵀ * R + Rᵀ * ΔR) * R⁻¹ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
  have hM_zero : M = 0 := by
    ext i j
    simp only [Matrix.zero_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hji_entry : M j i = 0 := hM_tri hij
      have hij_sum : (Mᵀ + M) i j = (0 : Matrix (Fin r) (Fin r) ℝ) i j :=
        congr_fun (congr_fun hM_skew i) j
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij_sum
      linarith
    · have hii_sum : (Mᵀ + M) i i = (0 : Matrix (Fin r) (Fin r) ℝ) i i :=
        congr_fun (congr_fun hM_skew i) i
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hii_sum
      linarith
    · exact hM_tri hji
  have hΔR_zero : ΔR = 0 := calc
    ΔR = ΔR * (R⁻¹ * R) := by rw [nonsing_inv_mul R hdet, Matrix.mul_one]
    _ = M * R := by simp only [M, Matrix.mul_assoc]
    _ = 0 := by rw [hM_zero, Matrix.zero_mul]
  exact (upperToMat_eq_zero_iff Δv).mp hΔR_zero

private lemma isOpen_symPart_posDef (r : ℕ) :
    IsOpen {S : Matrix (Fin r) (Fin r) ℝ | (symPart S).PosDef} := by
  have hpre : {S : Matrix (Fin r) (Fin r) ℝ | (symPart S).PosDef} =
      (symPartCLM r) ⁻¹' {M : Matrix (Fin r) (Fin r) ℝ | ∀ x : Fin r → ℝ, x ≠ 0 →
        0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, symPartCLM_apply]
    refine ⟨fun hS x hx ↦ hS.re_dotProduct_pos hx, fun hpos ↦ ?_⟩
    have hherm : (symPart S).IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_symPart S)
    exact PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ by
      simpa only [RCLike.re_to_real] using hpos x hx
  rw [hpre]
  exact (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin r) (𝕜 := ℝ)).preimage
    (symPartCLM r).continuous

/-- Smoothness at a point: `Matrix.smoothCholeskyUpper` is `C^∞` at any matrix `S` whose
symmetric part `Matrix.symPart S = (1 / 2) • (S + Sᵀ)` is positive definite. -/
theorem contDiffAt_smoothCholeskyUpper_of_symPart_posDef {r : ℕ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    (hS₀ : (symPart S₀).PosDef) :
    ContDiffAt ℝ ⊤ (smoothCholeskyUpper (r := r)) S₀ := by
  have hspec₀ := smoothCholeskyUpper_spec_of_symPart hS₀
  let R₀ := smoothCholeskyUpper S₀
  let v₀ : TriSpace r := WithLp.toLp 2 fun p : TriIdx r ↦ R₀ p.1.1 p.1.2
  have hv₀_mat : upperToMat r v₀ = R₀ := by
    ext i j
    rw [upperToMat_apply]
    split_ifs with hij
    · rfl
    · exact (hspec₀.1 (lt_of_not_ge hij)).symm
  have hv₀_pos : ∀ i : Fin r, 0 < upperToMat r v₀ i i := fun i ↦ by
    rw [hv₀_mat]
    exact hspec₀.2.1 i
  have hgram₀ : gramTri r v₀ = matToTri r S₀ := by
    ext p
    dsimp only [gramTri]
    rw [hv₀_mat, hspec₀.2.2, matToTri_apply, matToTri_apply, symPart_symPart S₀]
  have hinj : Function.Injective (gramTriFDeriv r v₀) := gramTriFDeriv_injective hv₀_pos
  have hsurj : Function.Surjective (gramTriFDeriv r v₀) :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : TriSpace r ≃L[ℝ] TriSpace r :=
    (LinearEquiv.ofBijective (gramTriFDeriv r v₀).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have he : (e : TriSpace r →L[ℝ] TriSpace r) = gramTriFDeriv r v₀ := by
    ext Δv p
    rfl
  have hcd : ContDiffAt ℝ ⊤ (gramTri r) v₀ := (contDiff_gramTri r).contDiffAt
  have hfd : HasFDerivAt (gramTri r) (e : TriSpace r →L[ℝ] TriSpace r) v₀ :=
    he ▸ hasFDerivAt_gramTri v₀
  have hs := hcd.hasStrictFDerivAt hfd (by simp)
  let g : TriSpace r → TriSpace r := hs.localInverse (gramTri r) e v₀
  have hg_cd : ContDiffAt ℝ ⊤ g (matToTri r S₀) := by
    have hinv := hcd.to_localInverse hfd (by simp)
    rw [hgram₀] at hinv
    exact hinv
  have hright : ∀ᶠ y in nhds (matToTri r S₀), gramTri r (g y) = y := by
    rw [← hgram₀]
    exact hs.eventually_right_inverse
  have htend : Filter.Tendsto g (nhds (matToTri r S₀)) (nhds v₀) := by
    rw [← hgram₀]
    exact hs.localInverse_tendsto
  have hright_S : ∀ᶠ S in nhds S₀, gramTri r (g (matToTri r S)) = matToTri r S :=
    (matToTri r).continuous.continuousAt hright
  have htend_S : Filter.Tendsto (fun S ↦ g (matToTri r S)) (nhds S₀) (nhds v₀) :=
    htend.comp (matToTri r).continuous.continuousAt
  have hpos_ev : ∀ᶠ S in nhds S₀, ∀ i : Fin r, 0 < upperToMat r (g (matToTri r S)) i i := by
    rw [Filter.eventually_all]
    intro i
    let evalii : TriSpace r →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ v ⟨(i, i), le_rfl⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hv₀_diag : 0 < evalii v₀ := by
      have h0 := hv₀_pos i
      simp only [upperToMat_apply, le_rfl, ↓reduceDIte] at h0
      exact h0
    have hev : ∀ᶠ v in nhds v₀, 0 < evalii v :=
      (isOpen_Ioi.preimage evalii.continuous).mem_nhds hv₀_diag
    filter_upwards [htend_S hev] with S hS_pos
    change 0 < evalii (g (matToTri r S)) at hS_pos
    simp only [upperToMat_apply, le_rfl, ↓reduceDIte]
    exact hS_pos
  have hpd_ev : ∀ᶠ S in nhds S₀, (symPart S).PosDef :=
    (isOpen_symPart_posDef r).mem_nhds hS₀
  have heq_ev : smoothCholeskyUpper =ᶠ[nhds S₀] fun S ↦ upperToMat r (g (matToTri r S)) := by
    filter_upwards [hright_S, hpos_ev, hpd_ev] with S hS_gram hS_pos hS_pd
    let R := upperToMat r (g (matToTri r S))
    have hR_tri : R.IsUpperTriangular := isUpperTriangular_upperToMat _
    have hsym_gram : (Rᵀ * R).IsSymm := by
      simpa only [IsSymm, conjTranspose_eq_transpose_of_trivial] using
        (isHermitian_conjTranspose_mul_self R).isSymm
    have hR_gram : Rᵀ * R = symPart S := eq_symPart_of_matToTri_eq hsym_gram hS_gram
    have hspec := smoothCholeskyUpper_spec_of_symPart hS_pd
    exact isUpperTriangular_eq_of_transpose_mul_self_eq hspec.1 hR_tri hspec.2.1 hS_pos
      (hspec.2.2.trans hR_gram.symm)
  have hsmooth : ContDiffAt ℝ ⊤ (fun S ↦ upperToMat r (g (matToTri r S))) S₀ :=
    (upperToMat r).contDiff.contDiffAt.comp S₀
      (hg_cd.comp S₀ (matToTri r).contDiff.contDiffAt)
  exact hsmooth.congr_of_eventuallyEq heq_ev

/-- Smoothness at any positive-definite matrix: `Matrix.smoothCholeskyUpper` is `C^∞` at every `S`
with `S.PosDef`. -/
theorem contDiffAt_smoothCholeskyUpper {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) :
    ContDiffAt ℝ ⊤ (smoothCholeskyUpper (r := r)) S :=
  contDiffAt_smoothCholeskyUpper_of_symPart_posDef
    (by rwa [(symPart_eq_self_iff S).mpr hS.isHermitian.isSymm])

/-- `Matrix.smoothCholeskyUpper` is `C^∞` on `{S : Matrix (Fin r) (Fin r) ℝ | S.PosDef}`. -/
theorem contDiffOn_smoothCholeskyUpper (r : ℕ) :
    ContDiffOn ℝ ⊤ (smoothCholeskyUpper (r := r))
      {S : Matrix (Fin r) (Fin r) ℝ | S.PosDef} :=
  fun _ hS ↦ (contDiffAt_smoothCholeskyUpper hS).contDiffWithinAt

end SmoothCholeskyUpper

/-! ### 3. Concrete `[Nontrivial]` witness -/

section Witnesses

/-- Positive non-diagonal witness for `Matrix.smoothCholeskyUpper` on `Matrix (Fin 2) (Fin 2) ℝ`:
for `R₀ = [[2, 3], [0, 4]]` and `S₀ = R₀ᵀ * R₀ = [[4, 6], [6, 25]]`, `S₀.PosDef` holds,
`smoothCholeskyUpper S₀ = R₀`, and `smoothCholeskyUpper S₀ 0 1 = 3 ≠ 0`. -/
theorem smoothCholeskyUpper_witness_fin2_fin2 :
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else 3) else (if j = 0 then 0 else 4)
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := R₀ᵀ * R₀
    S₀.PosDef ∧ smoothCholeskyUpper S₀ = R₀ ∧ smoothCholeskyUpper S₀ 0 1 ≠ 0 := by
  intro R₀ S₀
  have hR₀_tri : R₀.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    simp [R₀]
  have hR₀_pos : ∀ i : Fin 2, 0 < R₀ i i := fun i ↦ by
    fin_cases i <;> simp [R₀]
  have hR₀_inj : Function.Injective R₀.mulVec := by
    refine mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det R₀).mpr ?_)
    rw [det_of_isUpperTriangular hR₀_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hR₀_pos i).ne'
  have hS₀ : S₀.PosDef := posDef_transpose_mul_self_of_mulVec_injective hR₀_inj
  have hchol : smoothCholeskyUpper S₀ = R₀ :=
    smoothCholeskyUpper_transpose_mul_self hR₀_tri hR₀_pos
  have h01 : smoothCholeskyUpper S₀ 0 1 ≠ 0 := by
    rw [hchol]
    simp [R₀]
  exact ⟨hS₀, hchol, h01⟩

end Witnesses

end Matrix
