/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.DavisKahan
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SubmatrixSingularValues
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.Matrix.FrobeniusOperatorNorm
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Magnitude-Ordered Orthogonal Eigendecomposition and Davis–Kahan Subspace Bounds

Magnitude-ordered orthogonal eigendecompositions over ordered commutative rings (and real
symmetric matrices), canonical unitary magnitude-ordered decompositions over `RCLike` fields,
rectangular top-`r` and orthogonal-complement column slicers, truncated square-root spectral
factors, rectangular spectral condition numbers, Eckart–Young–Mirsky spectral lower bounds, and
magnitude-ordered Davis–Kahan `sin Θ` subspace perturbation theorems in Frobenius and spectral norms
inside `namespace Matrix`.

## Main declarations

* `Matrix.IsAbsSortedEigendecomp`, `Matrix.absEigenvectorMatrix`, `Matrix.absEigenvalues`,
  `Matrix.exists_isAbsSortedEigendecomp`, `Matrix.isAbsSortedEigendecomp_absEigendecomp`,
  `Matrix.IsAbsSortedEigendecomp.abs_eigenvalue_eq_singularValue_orderIso`,
  `Matrix.IsAbsSortedEigendecomp.abs_eigenvalue_eq_singularValue`,
  `Matrix.IsAbsSortedEigendecomp.abs_sub_abs_le_spectralNorm`.
* `Matrix.topCols`, `Matrix.complCols`, `Matrix.topCols_mul_transpose_add_complCols`,
  `Matrix.spectralNorm_complCols_transpose_mul_topCols_comm`, `Matrix.absTruncatedFactor`,
  `Matrix.singularValue_le_spectralNorm_sub_of_rank_le`, `Matrix.spectralCondNumber`.
* `Matrix.magnitudeDavisKahan_frobenius`, `Matrix.magnitudeDavisKahan_spectral`,
  `Matrix.absEigenvalues_diag_one_neg_two_witness`,
  `Matrix.magnitudeDavisKahan_finTwo_rankOne_witness`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private lemma toEuclideanLin_coord {m n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma columnBasis_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ orthogonalGroup ι ℝ) :
    ∃ b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι), ∀ k i, (b k).ofLp i = U i k := by
  let e := UnitaryGroup.toLinearIsometryEquiv ⟨U, (hU : U ∈ unitaryGroup ι ℝ)⟩
  refine ⟨(EuclideanSpace.basisFun ι ℝ).map e, fun k i ↦ ?_⟩
  rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply]
  change (e (EuclideanSpace.single k 1)).ofLp i = U i k
  rw [UnitaryGroup.toLinearIsometryEquiv_single]; rfl

private lemma spectralNorm_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    (g : n → ℝ) {c : ℝ} (hc : 0 ≤ c) (hg : ∀ i, |g i| ≤ c) :
    spectralNorm (diagonal g) ≤ c := by
  refine (spectralNorm_le_iff hc).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hg2 : g i ^ 2 ≤ c ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
  simpa [toEuclideanLin_coord, mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow] using
    mul_le_mul_of_nonneg_right hg2 (sq_nonneg (x.ofLp i))

private lemma transpose_mul_submatrix_id {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] {R : Type*} [CommRing R] {U : Matrix ι ι R}
    (hU : U ∈ orthogonalGroup ι R) {f : κ → ι} (hf : Function.Injective f) :
    (U.submatrix id f)ᵀ * (U.submatrix id f) = 1 := by
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' ι R).mp hU
  ext j k
  simpa [Matrix.mul_apply, Matrix.one_apply, hf.eq_iff] using
    congrFun (congrFun hUtU (f j)) (f k)

private lemma mul_diag_eq_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {R : Type*} [CommRing R] {U : Matrix ι ι R}
    (hU : U ∈ orthogonalGroup ι R) (f : κ → ι)
    {Z : Matrix ι ι R} {lam : ι → R} (hdecomp : Z = U * diagonal lam * Uᵀ) :
    Z * U.submatrix id f = U.submatrix id f * diagonal (fun i ↦ lam (f i)) := by
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' ι R).mp hU
  have h1 : Uᵀ * U.submatrix id f = (1 : Matrix ι ι R).submatrix id f := by
    ext k j
    have hk := congrFun (congrFun hUtU k) (f j)
    simp only [Matrix.mul_apply, transpose_apply] at hk
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply]; exact hk
  have h2 : diagonal lam * (1 : Matrix ι ι R).submatrix id f =
      (1 : Matrix ι ι R).submatrix id f * diagonal (fun i ↦ lam (f i)) := by
    ext k j; simp only [diagonal_mul, mul_diagonal, submatrix_apply, id_eq, Matrix.one_apply]
    by_cases hk : k = f j <;> simp [hk]
  have h3 : U * (1 : Matrix ι ι R).submatrix id f = U.submatrix id f := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  rw [hdecomp, Matrix.mul_assoc, Matrix.mul_assoc, h1, h2, ← Matrix.mul_assoc, h3]

private lemma mulVec_col_of_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] {Z U : Matrix ι ι R} {lam : ι → R}
    (hU : U ∈ orthogonalGroup ι R) (hdecomp : Z = U * diagonal lam * Uᵀ) (k : ι) :
    Z *ᵥ U.col k = lam k • U.col k := by
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' ι R).mp hU
  rw [hdecomp, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hUt_col : Uᵀ *ᵥ U.col k = Pi.single k 1 := by
    ext r
    simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, col,
      eq_comm] using congrFun (congrFun hUtU r) k
  rw [hUt_col, diagonal_mulVec_single, mul_one, mulVec_single]
  ext r; simp [col, mul_comm]

end PrivateHelpers

/-! ### 1. Magnitude-Ordered Orthogonal Eigendecomposition -/

section AbsSortedEigendecomp

/-- A square matrix `Z : Matrix ι ι R` over a linearly ordered commutative ring admits a
**magnitude-ordered orthogonal eigendecomposition** `(U, lam)` if `U ∈ orthogonalGroup ι R`,
`Z = U * diagonal lam * Uᵀ`, and `k ↦ |lam k|` is nonincreasing (`Antitone`). -/
def IsAbsSortedEigendecomp {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {R : Type*} [CommRing R] [LinearOrder R]
    (Z U : Matrix ι ι R) (lam : ι → R) : Prop :=
  U ∈ orthogonalGroup ι R ∧ Z = U * diagonal lam * Uᵀ ∧ Antitone (fun k ↦ |lam k|)

/-- Definitional expansion of `Matrix.IsAbsSortedEigendecomp`. -/
theorem isAbsSortedEigendecomp_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {R : Type*} [CommRing R] [LinearOrder R]
    (Z U : Matrix ι ι R) (lam : ι → R) :
    IsAbsSortedEigendecomp Z U lam ↔
      U ∈ orthogonalGroup ι R ∧ Z = U * diagonal lam * Uᵀ ∧
        Antitone (fun k ↦ |lam k|) := Iff.rfl

/-- Simplification equivalence for `Matrix.IsAbsSortedEigendecomp`. -/
@[simp]
theorem isAbsSortedEigendecomp_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix ι ι R} {lam : ι → R} :
    IsAbsSortedEigendecomp Z U lam ↔
      U ∈ orthogonalGroup ι R ∧ Z = U * diagonal lam * Uᵀ ∧
        Antitone (fun k ↦ |lam k|) := Iff.rfl

/-- Orthogonality of `U` in a magnitude-ordered eigendecomposition. -/
theorem IsAbsSortedEigendecomp.mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Preorder ι] {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix ι ι R} {lam : ι → R} (h : IsAbsSortedEigendecomp Z U lam) :
    U ∈ orthogonalGroup ι R := h.1

/-- Spectral factorization `Z = U * diagonal lam * Uᵀ` in `IsAbsSortedEigendecomp`. -/
theorem IsAbsSortedEigendecomp.decomp {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix ι ι R} {lam : ι → R} (h : IsAbsSortedEigendecomp Z U lam) :
    Z = U * diagonal lam * Uᵀ := h.2.1

/-- Nonincreasing magnitude ordering `Antitone (|lam ·|)` in `IsAbsSortedEigendecomp`. -/
theorem IsAbsSortedEigendecomp.antitone_abs {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix ι ι R} {lam : ι → R} (h : IsAbsSortedEigendecomp Z U lam) :
    Antitone (fun k ↦ |lam k|) := h.2.2

/-- Orthonormal columns of `U` in `IsAbsSortedEigendecomp`. -/
theorem IsAbsSortedEigendecomp.isOrthonormalCols {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Preorder ι] {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix ι ι R} {lam : ι → R} (h : IsAbsSortedEigendecomp Z U lam) :
    U.IsOrthonormalCols :=
  isOrthonormalCols_iff.mpr ((mem_orthogonalGroup_iff' ι R).mp h.mem_orthogonalGroup)

/-- Right orthogonality identity `U * Uᵀ = 1` in `IsAbsSortedEigendecomp`. -/
theorem IsAbsSortedEigendecomp.mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix ι ι R} {lam : ι → R} (h : IsAbsSortedEigendecomp Z U lam) : U * Uᵀ = 1 :=
  (mem_orthogonalGroup_iff ι R).mp h.mem_orthogonalGroup

/-- Left orthogonality identity `Uᵀ * U = 1` in `IsAbsSortedEigendecomp`. -/
theorem IsAbsSortedEigendecomp.transpose_mul {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix ι ι R} {lam : ι → R} (h : IsAbsSortedEigendecomp Z U lam) : Uᵀ * U = 1 :=
  (mem_orthogonalGroup_iff' ι R).mp h.mem_orthogonalGroup

/-- Any matrix admitting a magnitude-ordered orthogonal eigendecomposition is symmetric. -/
theorem IsAbsSortedEigendecomp.isSymm {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix ι ι R} {lam : ι → R} (h : IsAbsSortedEigendecomp Z U lam) : Z.IsSymm := by
  rw [IsSymm, h.decomp]
  simp only [_root_.Matrix.transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- Any matrix admitting a magnitude-ordered orthogonal eigendecomposition over a ring with
trivial star is Hermitian. -/
theorem IsAbsSortedEigendecomp.isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    {R : Type*} [CommRing R] [LinearOrder R] [StarRing R] [TrivialStar R]
    {Z U : Matrix ι ι R} {lam : ι → R} (h : IsAbsSortedEigendecomp Z U lam) : Z.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact h.isSymm

/-- Canonical unitary eigenvector matrix with columns sorted by nonincreasing `|lam k|`. -/
noncomputable def absEigenvectorMatrix {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Z : Matrix (Fin d) (Fin d) 𝕜} (hZ : Z.IsHermitian) : Matrix (Fin d) (Fin d) 𝕜 :=
  (hZ.eigenvectorUnitary : Matrix (Fin d) (Fin d) 𝕜).submatrix id
    (Tuple.sortDesc fun i ↦ |hZ.eigenvalues i|)

/-- Definitional expansion of `Matrix.absEigenvectorMatrix`. -/
theorem absEigenvectorMatrix_def {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Z : Matrix (Fin d) (Fin d) 𝕜} (hZ : Z.IsHermitian) :
    absEigenvectorMatrix hZ = (hZ.eigenvectorUnitary : Matrix (Fin d) (Fin d) 𝕜).submatrix id
      (Tuple.sortDesc fun i ↦ |hZ.eigenvalues i|) := by rfl

/-- Entrywise evaluation of `Matrix.absEigenvectorMatrix`. -/
@[simp]
theorem absEigenvectorMatrix_apply {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Z : Matrix (Fin d) (Fin d) 𝕜} (hZ : Z.IsHermitian) (i j : Fin d) :
    absEigenvectorMatrix hZ i j =
      ⇑(hZ.eigenvectorBasis (Tuple.sortDesc (fun k ↦ |hZ.eigenvalues k|) j)) i := by
  simp [absEigenvectorMatrix_def]

/-- Canonical eigenvalues sorted by nonincreasing magnitude `|lam k|`. -/
noncomputable def absEigenvalues {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Z : Matrix (Fin d) (Fin d) 𝕜} (hZ : Z.IsHermitian) : Fin d → ℝ :=
  hZ.eigenvalues ∘ Tuple.sortDesc fun i ↦ |hZ.eigenvalues i|

/-- Definitional expansion of `Matrix.absEigenvalues`. -/
theorem absEigenvalues_def {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Z : Matrix (Fin d) (Fin d) 𝕜} (hZ : Z.IsHermitian) :
    absEigenvalues hZ = hZ.eigenvalues ∘ Tuple.sortDesc fun i ↦ |hZ.eigenvalues i| := by rfl

/-- Entrywise evaluation of `Matrix.absEigenvalues`. -/
@[simp]
theorem absEigenvalues_apply {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Z : Matrix (Fin d) (Fin d) 𝕜} (hZ : Z.IsHermitian) (k : Fin d) :
    absEigenvalues hZ k = hZ.eigenvalues (Tuple.sortDesc (fun i ↦ |hZ.eigenvalues i|) k) := by rfl

/-- The canonical `absEigenvectorMatrix hZ` and `absEigenvalues hZ` form a magnitude-ordered
orthogonal eigendecomposition of `Z`. -/
theorem isAbsSortedEigendecomp_absEigendecomp {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsHermitian) :
    IsAbsSortedEigendecomp Z (absEigenvectorMatrix hZ) (absEigenvalues hZ) := by
  let σ : Equiv.Perm (Fin d) := Tuple.sortDesc fun i ↦ |hZ.eigenvalues i|
  let U₀ : Matrix (Fin d) (Fin d) ℝ := (hZ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU₀t : U₀ * U₀ᵀ = 1 := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hZ.eigenvectorUnitary.2
  have hU : absEigenvectorMatrix hZ ∈ orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j
    have h := congrFun (congrFun hU₀t i) j
    rw [Matrix.mul_apply] at h
    simp only [absEigenvectorMatrix_def, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
    rw [← Equiv.sum_comp σ] at h; exact h
  have hdecomp : Z = absEigenvectorMatrix hZ * diagonal (absEigenvalues hZ) *
      (absEigenvectorMatrix hZ)ᵀ := by
    have hspec : Z = U₀ * diagonal hZ.eigenvalues * U₀ᵀ := by
      simpa [U₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hZ.spectral_theorem
    conv_lhs => rw [hspec]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, absEigenvectorMatrix_def,
      absEigenvalues_def, submatrix_apply, id_eq, Function.comp_apply, U₀]
    exact (Equiv.sum_comp σ (fun k ↦ U₀ i k * hZ.eigenvalues k * U₀ j k)).symm
  exact ⟨hU, hdecomp, Tuple.antitone_sortDesc fun i ↦ |hZ.eigenvalues i|⟩

/-- Existence of a magnitude-ordered orthogonal eigendecomposition for any real symmetric matrix. -/
theorem exists_isAbsSortedEigendecomp {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsHermitian) : ∃ U lam, IsAbsSortedEigendecomp Z U lam :=
  ⟨absEigenvectorMatrix hZ, absEigenvalues hZ, isAbsSortedEigendecomp_absEigendecomp hZ⟩

/-- **Singular-value coincidence**: in any magnitude-ordered orthogonal eigendecomposition
`(U, lam)` of `Z : Matrix ι ι ℝ` over a finite linearly ordered index type `ι`,
`|lam k| = Z.singularValue ((Fintype.orderIsoFinOfCardEq ι rfl).symm k)` for every `k : ι`. -/
theorem IsAbsSortedEigendecomp.abs_eigenvalue_eq_singularValue_orderIso
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {Z U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (h : IsAbsSortedEigendecomp Z U lam) (k : ι) :
    |lam k| = Z.singularValue ((Fintype.orderIsoFinOfCardEq ι rfl).symm k) := by
  obtain ⟨e, he⟩ := columnBasis_of_orthogonal h.mem_orthogonalGroup
  have hZe : ∀ i : ι, Z.toEuclideanLin (e i) = lam i • e i := fun i ↦ by
    ext a
    have hcol : (e i).ofLp = U.col i := funext fun r ↦ he i r
    simpa only [toEuclideanLin_coord, hcol, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (mulVec_col_of_decomp h.mem_orthogonalGroup h.decomp i) a
  have hadj : Z.toEuclideanLin.adjoint = Z.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      h.isSymm.eq]
  let σ : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  let e' : OrthonormalBasis (Fin (Fintype.card ι)) ℝ (EuclideanSpace ℝ ι) :=
    e.reindex σ.symm.toEquiv
  have he' : ∀ i, e' i = e (σ i) := fun i ↦ by rw [OrthonormalBasis.reindex_apply]; rfl
  have hgram : ∀ i : Fin (Fintype.card ι),
      (Z.toEuclideanLin.adjoint ∘ₗ Z.toEuclideanLin) (e' i) =
        (|lam (σ i)| ^ 2 : ℝ) • e' i := fun i ↦ by
    rw [LinearMap.comp_apply, hadj, he', hZe (σ i), map_smul, hZe (σ i), smul_smul, ← sq, sq_abs]
  have hanti : Antitone (fun i : Fin (Fintype.card ι) ↦ |lam (σ i)| ^ 2) := fun i j hij ↦
    pow_le_pow_left₀ (abs_nonneg _) (h.antitone_abs (σ.monotone hij)) 2
  have hsq := Z.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    e' hanti hgram (σ.symm k)
  rw [σ.apply_symm_apply] at hsq
  exact ((sq_eq_sq₀ (Z.singularValue_nonneg _) (abs_nonneg (lam k))).mp hsq).symm

/-- **Singular-value coincidence**: in any magnitude-ordered orthogonal eigendecomposition
`(U, lam)` of `Z`, `|lam k| = Z.singularValue k` for every `k : Fin d`. -/
theorem IsAbsSortedEigendecomp.abs_eigenvalue_eq_singularValue {d : ℕ}
    {Z U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsAbsSortedEigendecomp Z U lam) (k : Fin d) : |lam k| = Z.singularValue k := by
  rw [h.abs_eigenvalue_eq_singularValue_orderIso k]
  congr 1
  let e : Fin d ≃o Fin d :=
    (Fintype.orderIsoFinOfCardEq (Fin d) rfl).symm.trans (Fin.castOrderIso (Fintype.card_fin d))
  have he : e k = k := le_antisymm
    ((e.symm.strictMono.id_le (e k)).trans_eq (e.symm_apply_apply k))
    (e.strictMono.id_le k)
  exact congrArg Fin.val he

/-- For `absEigenvalues hZ`, `|absEigenvalues hZ k| = Z.singularValue k`. -/
theorem absEigenvalues_abs_eq_singularValue {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsHermitian) (k : Fin d) : |absEigenvalues hZ k| = Z.singularValue k :=
  (isAbsSortedEigendecomp_absEigendecomp hZ).abs_eigenvalue_eq_singularValue k

/-- **Magnitude Weyl perturbation inequality**: for any magnitude-ordered orthogonal
eigendecompositions of `Z₁` and `Z₂`, `|(|lam₁ k| - |lam₂ k|)| ≤ spectralNorm (Z₁ - Z₂)`. -/
theorem IsAbsSortedEigendecomp.abs_sub_abs_le_spectralNorm {d : ℕ}
    {Z₁ Z₂ U₁ U₂ : Matrix (Fin d) (Fin d) ℝ} {lam₁ lam₂ : Fin d → ℝ}
    (h₁ : IsAbsSortedEigendecomp Z₁ U₁ lam₁) (h₂ : IsAbsSortedEigendecomp Z₂ U₂ lam₂)
    (k : Fin d) : |(|lam₁ k| - |lam₂ k|)| ≤ spectralNorm (Z₁ - Z₂) := by
  rw [h₁.abs_eigenvalue_eq_singularValue k, h₂.abs_eigenvalue_eq_singularValue k]
  exact abs_singularValue_sub_le Z₁ Z₂ k

/-- For a positive-semidefinite matrix `Z`, every eigenvalue in a magnitude-ordered orthogonal
eigendecomposition is nonnegative and equals `Z.singularValue k`. -/
theorem IsAbsSortedEigendecomp.posSemidef_eq_singularValue {d : ℕ}
    {Z U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsAbsSortedEigendecomp Z U lam) (hZ : Z.PosSemidef) (k : Fin d) :
    0 ≤ lam k ∧ lam k = Z.singularValue k := by
  have hcol := mulVec_col_of_decomp h.mem_orthogonalGroup h.decomp k
  have hdot : 0 ≤ U.col k ⬝ᵥ (Z *ᵥ U.col k) := by
    simpa only [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp hZ).2 (U.col k)
  have hkk : U.col k ⬝ᵥ U.col k = 1 := by
    simpa [dotProduct, Matrix.mul_apply, col] using congrFun (congrFun h.transpose_mul k) k
  have hnonneg : 0 ≤ lam k := by rwa [hcol, dotProduct_smul, smul_eq_mul, hkk, mul_one] at hdot
  exact ⟨hnonneg, by rw [← abs_of_nonneg hnonneg, h.abs_eigenvalue_eq_singularValue k]⟩

end AbsSortedEigendecomp

/-! ### 2. Column Slicers, Eigenblock Actions, Spectral Truncation, and Condition Number -/

section SlicersAndTruncation

/-- Leading `r` columns of an `m × d` matrix `U`. -/
def topCols {m : Type*} {d : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ d) (U : Matrix m (Fin d) α) :
    Matrix m (Fin r) α :=
  U.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `Matrix.topCols`. -/
theorem topCols_def {m : Type*} {d : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ d)
    (U : Matrix m (Fin d) α) :
    topCols r hr U = U.submatrix id (Fin.castLE hr) := by rfl

/-- Entrywise evaluation of `Matrix.topCols`. -/
@[simp]
theorem topCols_apply {m : Type*} {d : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ d)
    (U : Matrix m (Fin d) α) (i : m) (j : Fin r) :
    topCols r hr U i j = U i (Fin.castLE hr j) := by rfl

/-- Trailing `d - r` columns of an `m × d` matrix `U`. -/
def complCols {m : Type*} {d : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ d) (U : Matrix m (Fin d) α) :
    Matrix m (Fin (d - r)) α :=
  U.submatrix id (fun j ↦ ⟨r + j.1, by omega⟩)

/-- Definitional expansion of `Matrix.complCols`. -/
theorem complCols_def {m : Type*} {d : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ d)
    (U : Matrix m (Fin d) α) :
    complCols r hr U = U.submatrix id (fun j ↦ ⟨r + j.1, by omega⟩) := by rfl

/-- Entrywise evaluation of `Matrix.complCols`. -/
@[simp]
theorem complCols_apply {m : Type*} {d : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ d)
    (U : Matrix m (Fin d) α) (i : m) (j : Fin (d - r)) :
    complCols r hr U i j = U i ⟨r + j.1, by omega⟩ := by rfl

/-- The leading `r` columns of an orthogonal matrix are orthonormal. -/
theorem topCols_isOrthonormalCols {d : ℕ} {R : Type*} [CommRing R] (r : ℕ) (hr : r ≤ d)
    {U : Matrix (Fin d) (Fin d) R} (hU : U ∈ orthogonalGroup (Fin d) R) :
    (topCols r hr U).IsOrthonormalCols := by
  rw [topCols_def, isOrthonormalCols_iff]
  exact transpose_mul_submatrix_id hU (Fin.castLE_injective hr)

/-- The trailing `d - r` columns of an orthogonal matrix are orthonormal. -/
theorem complCols_isOrthonormalCols {d : ℕ} {R : Type*} [CommRing R] (r : ℕ) (hr : r ≤ d)
    {U : Matrix (Fin d) (Fin d) R} (hU : U ∈ orthogonalGroup (Fin d) R) :
    (complCols r hr U).IsOrthonormalCols := by
  rw [complCols_def, isOrthonormalCols_iff]
  exact transpose_mul_submatrix_id hU fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Orthogonality `(topCols r hr U)ᵀ * complCols r hr U = 0`. -/
theorem topCols_transpose_mul_complCols {d : ℕ} {R : Type*} [CommRing R] (r : ℕ) (hr : r ≤ d)
    {U : Matrix (Fin d) (Fin d) R} (hU : U ∈ orthogonalGroup (Fin d) R) :
    (topCols r hr U)ᵀ * complCols r hr U = 0 := by
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin d) R).mp hU
  ext j k
  have h := congrFun (congrFun hUtU (Fin.castLE hr j)) ⟨r + k.1, by omega⟩
  have hne : Fin.castLE hr j ≠ ⟨r + k.1, by omega⟩ := by
    intro heq; have hj := j.isLt; have := congrArg Fin.val heq; dsimp at this; omega
  simpa [Matrix.mul_apply, Matrix.one_apply, hne] using h

/-- Orthogonality `(complCols r hr U)ᵀ * topCols r hr U = 0`. -/
theorem complCols_transpose_mul_topCols {d : ℕ} {R : Type*} [CommRing R] (r : ℕ) (hr : r ≤ d)
    {U : Matrix (Fin d) (Fin d) R} (hU : U ∈ orthogonalGroup (Fin d) R) :
    (complCols r hr U)ᵀ * topCols r hr U = 0 := by
  simpa only [transpose_mul, transpose_transpose, transpose_zero] using
    congrArg transpose (topCols_transpose_mul_complCols r hr hU)

/-- Complementary projector identity `topCols * topColsᵀ + complCols * complColsᵀ = 1`. -/
theorem topCols_mul_transpose_add_complCols {d : ℕ} {R : Type*} [CommRing R] (r : ℕ) (hr : r ≤ d)
    {U : Matrix (Fin d) (Fin d) R} (hU : U ∈ orthogonalGroup (Fin d) R) :
    topCols r hr U * (topCols r hr U)ᵀ + complCols r hr U * (complCols r hr U)ᵀ = 1 := by
  have hUUt : U * Uᵀ = 1 := (mem_orthogonalGroup_iff (Fin d) R).mp hU
  ext i l
  have h := congrFun (congrFun hUUt i) l
  rw [Matrix.mul_apply] at h
  have hsplit : (∑ k : Fin d, U i k * U l k) =
      (∑ j : Fin r, U i (Fin.castLE hr j) * U l (Fin.castLE hr j)) +
        ∑ j : Fin (d - r), U i ⟨r + j.1, by omega⟩ * U l ⟨r + j.1, by omega⟩ := by
    let e : Fin (r + (d - r)) ≃ Fin d := finCongr (Nat.add_sub_of_le hr)
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    rfl
  simpa only [Matrix.add_apply, Matrix.mul_apply, topCols_apply, complCols_apply,
    transpose_apply, hsplit] using h

/-- Symmetry of the `sin Θ` spectral norm between top-`r` subspaces of orthogonal matrices. -/
theorem spectralNorm_complCols_transpose_mul_topCols_comm {d r : ℕ} (hr : r ≤ d)
    {U₁ U₂ : Matrix (Fin d) (Fin d) ℝ}
    (hU₁ : U₁ ∈ orthogonalGroup (Fin d) ℝ) (hU₂ : U₂ ∈ orthogonalGroup (Fin d) ℝ) :
    spectralNorm ((complCols r hr U₂)ᵀ * topCols r hr U₁) =
      spectralNorm ((complCols r hr U₁)ᵀ * topCols r hr U₂) := by
  have h1 := spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul
    (topCols_isOrthonormalCols r hr hU₁) (topCols_isOrthonormalCols r hr hU₂)
    (complCols_isOrthonormalCols r hr hU₂) (topCols_mul_transpose_add_complCols r hr hU₂)
  have h2 := spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul
    (topCols_isOrthonormalCols r hr hU₂) (topCols_isOrthonormalCols r hr hU₁)
    (complCols_isOrthonormalCols r hr hU₁) (topCols_mul_transpose_add_complCols r hr hU₁)
  rw [← h1, ← h2, spectralNorm_sub_rev]

/-- Eigenblock action on the leading `r` columns:
`Z * topCols r hr U = topCols r hr U * diagonal (fun i ↦ lam (Fin.castLE hr i))`. -/
theorem IsAbsSortedEigendecomp.mul_topCols {d r : ℕ} (hr : r ≤ d)
    {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix (Fin d) (Fin d) R} {lam : Fin d → R} (h : IsAbsSortedEigendecomp Z U lam) :
    Z * topCols r hr U = topCols r hr U * diagonal (fun i ↦ lam (Fin.castLE hr i)) := by
  rw [topCols_def]
  exact mul_diag_eq_submatrix h.mem_orthogonalGroup (Fin.castLE hr) h.decomp

/-- Eigenblock action on the trailing `d - r` columns:
`Z * complCols r hr U = complCols r hr U * diagonal (fun j ↦ lam ⟨r + j.1, _⟩)`. -/
theorem IsAbsSortedEigendecomp.mul_complCols {d r : ℕ} (hr : r ≤ d)
    {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix (Fin d) (Fin d) R} {lam : Fin d → R} (h : IsAbsSortedEigendecomp Z U lam) :
    Z * complCols r hr U =
      complCols r hr U * diagonal (fun j : Fin (d - r) ↦ lam ⟨r + j.1, by omega⟩) := by
  rw [complCols_def]
  exact mul_diag_eq_submatrix h.mem_orthogonalGroup
    (fun j : Fin (d - r) ↦ ⟨r + j.1, by omega⟩) h.decomp

/-- Left eigenblock action of `(complCols r hr U)ᵀ` on `Z`. -/
theorem IsAbsSortedEigendecomp.complCols_transpose_mul {d r : ℕ} (hr : r ≤ d)
    {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix (Fin d) (Fin d) R} {lam : Fin d → R} (h : IsAbsSortedEigendecomp Z U lam) :
    (complCols r hr U)ᵀ * Z =
      diagonal (fun j : Fin (d - r) ↦ lam ⟨r + j.1, by omega⟩) * (complCols r hr U)ᵀ := by
  have ht := congrArg transpose (h.mul_complCols hr)
  rwa [_root_.Matrix.transpose_mul, h.isSymm.eq, _root_.Matrix.transpose_mul,
    diagonal_transpose] at ht

private lemma split_topCols_complCols {d r : ℕ} (hr : r ≤ d)
    {R : Type*} [CommRing R] [LinearOrder R]
    {Z U : Matrix (Fin d) (Fin d) R} {lam : Fin d → R} (h : IsAbsSortedEigendecomp Z U lam) :
    Z = topCols r hr U * diagonal (fun i ↦ lam (Fin.castLE hr i)) * (topCols r hr U)ᵀ +
      complCols r hr U * diagonal (fun j : Fin (d - r) ↦ lam ⟨r + j.1, by omega⟩) *
        (complCols r hr U)ᵀ := by
  calc Z = Z * 1 := (Matrix.mul_one Z).symm
    _ = Z * (topCols r hr U * (topCols r hr U)ᵀ + complCols r hr U * (complCols r hr U)ᵀ) := by
        rw [topCols_mul_transpose_add_complCols r hr h.mem_orthogonalGroup]
    _ = _ := by rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_topCols hr,
        h.mul_complCols hr]

/-- Truncated square-root spectral factor `U_r * diagonal (fun i ↦ √|lam_i|)`. -/
noncomputable def absTruncatedFactor {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsHermitian) (r : ℕ) (hr : r ≤ d) : Matrix (Fin d) (Fin r) ℝ :=
  topCols r hr (absEigenvectorMatrix hZ) *
    diagonal (fun i ↦ Real.sqrt |absEigenvalues hZ (Fin.castLE hr i)|)

/-- Definitional expansion of `Matrix.absTruncatedFactor`. -/
theorem absTruncatedFactor_def {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsHermitian) (r : ℕ) (hr : r ≤ d) :
    absTruncatedFactor hZ r hr = topCols r hr (absEigenvectorMatrix hZ) *
      diagonal (fun i ↦ Real.sqrt |absEigenvalues hZ (Fin.castLE hr i)|) := by rfl

/-- Entrywise evaluation of `Matrix.absTruncatedFactor`. -/
@[simp]
theorem absTruncatedFactor_apply {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsHermitian) (r : ℕ) (hr : r ≤ d) (i : Fin d) (j : Fin r) :
    absTruncatedFactor hZ r hr i j =
      ⇑(hZ.eigenvectorBasis (Tuple.sortDesc (fun k ↦ |hZ.eigenvalues k|) (Fin.castLE hr j))) i *
        Real.sqrt
          |hZ.eigenvalues (Tuple.sortDesc (fun k ↦ |hZ.eigenvalues k|) (Fin.castLE hr j))| := by
  simp [absTruncatedFactor_def, Matrix.mul_diagonal]

/-- Outer-product expansion `F * Fᵀ = U_r * diagonal (|absEigenvalues hZ ·|) * U_rᵀ`. -/
theorem absTruncatedFactor_mul_transpose {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsHermitian) (r : ℕ) (hr : r ≤ d) :
    absTruncatedFactor hZ r hr * (absTruncatedFactor hZ r hr)ᵀ =
      topCols r hr (absEigenvectorMatrix hZ) *
        diagonal (fun i ↦ |absEigenvalues hZ (Fin.castLE hr i)|) *
        (topCols r hr (absEigenvectorMatrix hZ))ᵀ := by
  rw [absTruncatedFactor_def, transpose_mul, diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal, ← Matrix.mul_assoc]
  congr 2; exact congrArg diagonal (funext fun i ↦ Real.mul_self_sqrt (abs_nonneg _))

/-- Exact factorization `F * Fᵀ = Z` for PSD matrices of rank at most `r`. -/
theorem absTruncatedFactor_mul_transpose_eq_of_posSemidef {d : ℕ}
    {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.PosSemidef) (r : ℕ) (hr : r ≤ d)
    (hrank : Z.rank ≤ r) :
    absTruncatedFactor hZ.isHermitian r hr * (absTruncatedFactor hZ.isHermitian r hr)ᵀ = Z := by
  have h := isAbsSortedEigendecomp_absEigendecomp hZ.isHermitian
  have htop_nn : (fun i : Fin r ↦ |absEigenvalues hZ.isHermitian (Fin.castLE hr i)|) =
      fun i : Fin r ↦ absEigenvalues hZ.isHermitian (Fin.castLE hr i) :=
    funext fun i ↦ abs_of_nonneg (h.posSemidef_eq_singularValue hZ (Fin.castLE hr i)).1
  have htail_zero : (fun j : Fin (d - r) ↦ absEigenvalues hZ.isHermitian ⟨r + j.1, by omega⟩) =
      0 := funext fun j ↦ by
    rw [(h.posSemidef_eq_singularValue hZ ⟨r + j.1, by omega⟩).2]
    exact singularValue_eq_zero_of_rank_le (hrank.trans (Nat.le_add_right r j.1))
  have hdiag0 : diagonal (0 : Fin (d - r) → ℝ) = 0 := by ext i j; simp
  rw [absTruncatedFactor_mul_transpose, htop_nn]
  conv_rhs => rw [split_topCols_complCols hr h, htail_zero, hdiag0, Matrix.mul_zero,
    Matrix.zero_mul, add_zero]

/-- Rank bound `(absTruncatedFactor hZ r hr * (absTruncatedFactor hZ r hr)ᵀ).rank ≤ r`. -/
theorem absTruncatedFactor_mul_transpose_rank_le {d : ℕ} {Z : Matrix (Fin d) (Fin d) ℝ}
    (hZ : Z.IsHermitian) (r : ℕ) (hr : r ≤ d) :
    (absTruncatedFactor hZ r hr * (absTruncatedFactor hZ r hr)ᵀ).rank ≤ r :=
  (rank_mul_le_left _ _).trans
    (by simpa only [Fintype.card_fin] using (absTruncatedFactor hZ r hr).rank_le_card_width)

/-- Spectral truncation residual bound `spectralNorm (Z - F * Fᵀ) ≤ |absEigenvalues hZ r|`. -/
theorem spectralNorm_sub_absTruncatedFactor_mul_transpose_le {d r : ℕ}
    {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsHermitian) (hr_lt : r < d)
    (htop : ∀ i : Fin r, 0 ≤ absEigenvalues hZ (Fin.castLE hr_lt.le i)) :
    spectralNorm (Z - absTruncatedFactor hZ r hr_lt.le * (absTruncatedFactor hZ r hr_lt.le)ᵀ) ≤
      |absEigenvalues hZ ⟨r, hr_lt⟩| := by
  have h := isAbsSortedEigendecomp_absEigendecomp hZ
  have htop_nn : (fun i : Fin r ↦ |absEigenvalues hZ (Fin.castLE hr_lt.le i)|) =
      fun i : Fin r ↦ absEigenvalues hZ (Fin.castLE hr_lt.le i) :=
    funext fun i ↦ abs_of_nonneg (htop i)
  have hdiff : Z - absTruncatedFactor hZ r hr_lt.le * (absTruncatedFactor hZ r hr_lt.le)ᵀ =
      complCols r hr_lt.le (absEigenvectorMatrix hZ) *
        diagonal (fun j : Fin (d - r) ↦ absEigenvalues hZ ⟨r + j.1, by omega⟩) *
        (complCols r hr_lt.le (absEigenvectorMatrix hZ))ᵀ := by
    rw [absTruncatedFactor_mul_transpose, htop_nn]
    conv_lhs => lhs; rw [split_topCols_complCols hr_lt.le h]
    abel
  have hUp := complCols_isOrthonormalCols r hr_lt.le h.mem_orthogonalGroup
  rw [hdiff, hUp.spectralNorm_mul_transpose_right, hUp.spectralNorm_mul_left]
  exact spectralNorm_diagonal_le _ (abs_nonneg _) fun j ↦
    h.antitone_abs (Fin.mk_le_mk.mpr (by omega))

/-- Singular-value form of `Matrix.spectralNorm_sub_absTruncatedFactor_mul_transpose_le`. -/
theorem spectralNorm_sub_absTruncatedFactor_mul_transpose_le_singularValue {d r : ℕ}
    {Z : Matrix (Fin d) (Fin d) ℝ} (hZ : Z.IsHermitian) (hr_lt : r < d)
    (htop : ∀ i : Fin r, 0 ≤ absEigenvalues hZ (Fin.castLE hr_lt.le i)) :
    spectralNorm (Z - absTruncatedFactor hZ r hr_lt.le * (absTruncatedFactor hZ r hr_lt.le)ᵀ) ≤
      Z.singularValue r := by
  simpa only [absEigenvalues_abs_eq_singularValue hZ ⟨r, hr_lt⟩] using
    spectralNorm_sub_absTruncatedFactor_mul_transpose_le hZ hr_lt htop

/-- **Eckart–Young–Mirsky spectral lower bound**: for any matrix `X` with `X.rank ≤ r`,
`Z.singularValue r ≤ spectralNorm (Z - X)`. -/
theorem singularValue_le_spectralNorm_sub_of_rank_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Z : Matrix m n ℝ) {X : Matrix m n ℝ} {r : ℕ} (hX : X.rank ≤ r) :
    Z.singularValue r ≤ spectralNorm (Z - X) := by
  let T := LinearMap.toContinuousLinearMap Z.toEuclideanLin
  let R := LinearMap.toContinuousLinearMap X.toEuclideanLin
  have hR : R.rank ≤ r := by
    change X.toEuclideanLin.rank ≤ (r : Cardinal)
    rw [LinearMap.rank, ← Module.finrank_eq_rank, ← rank_eq_finrank_range_toEuclideanLin]
    exact_mod_cast hX
  have h := T.singularValue_le_nnnorm_sub hR
  rw [← NNReal.coe_le_coe, coe_nnNorm, T.singularValue_eq_linearMap_singularValues r,
    show T - R = LinearMap.toContinuousLinearMap (Z - X).toEuclideanLin from
      ContinuousLinearMap.ext fun x ↦ by simp [T, R], ← spectralNorm_def] at h
  change Z.toEuclideanLin.singularValues r ≤ spectralNorm (Z - X) at h
  rwa [← singularValue_def] at h

/-- Rank-`r` spectral condition number `κ_r(X) = spectralNorm X / X.singularValue (r - 1)`. -/
noncomputable def spectralCondNumber {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (r : ℕ) : ℝ :=
  spectralNorm X / X.singularValue (r - 1)

/-- Definitional expansion of `Matrix.spectralCondNumber`. -/
theorem spectralCondNumber_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (r : ℕ) :
    spectralCondNumber X r = spectralNorm X / X.singularValue (r - 1) := by rfl

/-- `Matrix.spectralCondNumber` is always nonnegative. -/
theorem spectralCondNumber_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (r : ℕ) :
    0 ≤ spectralCondNumber X r :=
  div_nonneg (spectralNorm_nonneg X) (singularValue_nonneg X (r - 1))

/-- When `0 < X.singularValue (r - 1)`, `1 ≤ spectralCondNumber X r`. -/
theorem one_le_spectralCondNumber {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {X : Matrix m n ℝ} {r : ℕ} (hσ : 0 < X.singularValue (r - 1)) :
    1 ≤ spectralCondNumber X r := by
  rw [spectralCondNumber_def, one_le_div hσ, ← singularValue_zero_eq_spectralNorm]
  exact X.singularValue_antitone (Nat.zero_le _)

/-- Factorization `spectralNorm X = spectralCondNumber X r * X.singularValue (r - 1)`. -/
theorem spectralNorm_eq_spectralCondNumber_mul_singularValue
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {X : Matrix m n ℝ} {r : ℕ} (hσ : X.singularValue (r - 1) ≠ 0) :
    spectralNorm X = spectralCondNumber X r * X.singularValue (r - 1) := by
  rw [spectralCondNumber_def, div_mul_cancel₀ _ hσ]

end SlicersAndTruncation

/-! ### 3. Magnitude-Ordered Davis–Kahan `sin Θ` Perturbation Theorems -/

section MagnitudeDavisKahan

private lemma magnitude_gap_lower {d r : ℕ} (_hr_pos : 1 ≤ r) (hr_lt : r < d)
    {Z₁ Z₂ U₁ U₂ : Matrix (Fin d) (Fin d) ℝ} {lam₁ lam₂ : Fin d → ℝ}
    (h₁ : IsAbsSortedEigendecomp Z₁ U₁ lam₁) (h₂ : IsAbsSortedEigendecomp Z₂ U₂ lam₂)
    (hgap : |lam₁ ⟨r, hr_lt⟩| < |lam₁ ⟨r - 1, by omega⟩|)
    (hpert : spectralNorm (Z₁ - Z₂) ≤
      (1 - 1 / Real.sqrt 2) * (|lam₁ ⟨r - 1, by omega⟩| - |lam₁ ⟨r, hr_lt⟩|)) :
    0 < |lam₁ ⟨r - 1, by omega⟩| - |lam₁ ⟨r, hr_lt⟩| ∧
    (∀ i : Fin r, |lam₁ ⟨r - 1, by omega⟩| ≤ |lam₁ (Fin.castLE hr_lt.le i)|) ∧
    (∀ j : Fin (d - r),
      |lam₂ ⟨r + j.1, by omega⟩| ≤ |lam₁ ⟨r, hr_lt⟩| + spectralNorm (Z₁ - Z₂)) ∧
    (|lam₁ ⟨r - 1, by omega⟩| - |lam₁ ⟨r, hr_lt⟩|) / Real.sqrt 2 ≤
      |lam₁ ⟨r - 1, by omega⟩| - (|lam₁ ⟨r, hr_lt⟩| + spectralNorm (Z₁ - Z₂)) := by
  have hweyl := (abs_sub_le_iff.mp (h₁.abs_sub_abs_le_spectralNorm h₂ ⟨r, hr_lt⟩)).2
  have hmul : (1 / Real.sqrt 2) * (|lam₁ ⟨r - 1, by omega⟩| - |lam₁ ⟨r, hr_lt⟩|) =
      (|lam₁ ⟨r - 1, by omega⟩| - |lam₁ ⟨r, hr_lt⟩|) / Real.sqrt 2 := by ring
  exact ⟨sub_pos.mpr hgap, fun i ↦ h₁.antitone_abs (Fin.mk_le_mk.mpr (by omega)),
    fun j ↦ by have hj : |lam₂ ⟨r + j.1, by omega⟩| ≤ |lam₂ ⟨r, hr_lt⟩| :=
      h₂.antitone_abs (Fin.mk_le_mk.mpr (Nat.le_add_right r j.1)); linarith, by linarith⟩

private lemma sylvester_compl_residual {d r : ℕ} (hr : r ≤ d)
    {Z₁ Z₂ U₁ U₂ : Matrix (Fin d) (Fin d) ℝ} {lam₁ lam₂ : Fin d → ℝ}
    (h₁ : IsAbsSortedEigendecomp Z₁ U₁ lam₁) (h₂ : IsAbsSortedEigendecomp Z₂ U₂ lam₂) :
    (complCols r hr U₂)ᵀ * topCols r hr U₁ * diagonal (fun i ↦ lam₁ (Fin.castLE hr i)) -
      diagonal (fun j : Fin (d - r) ↦ lam₂ ⟨r + j.1, by omega⟩) *
        ((complCols r hr U₂)ᵀ * topCols r hr U₁) =
      (complCols r hr U₂)ᵀ * ((Z₁ - Z₂) * topCols r hr U₁) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, ← Matrix.mul_assoc (complCols r hr U₂)ᵀ,
    Matrix.mul_assoc (complCols r hr U₂)ᵀ Z₁, h₁.mul_topCols hr,
    ← Matrix.mul_assoc (complCols r hr U₂)ᵀ Z₂, h₂.complCols_transpose_mul hr,
    Matrix.mul_assoc, Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- **Magnitude-ordered Davis–Kahan `sin Θ` theorem (Frobenius-norm form)**:
under a magnitude spectral gap at rank `r` and perturbation bound
`spectralNorm (Z₁ - Z₂) ≤ (1 - 1 / √2) * (|lam₁ (r - 1)| - |lam₁ r|)`,
the Frobenius norm of `(complCols r hr U₂)ᵀ * topCols r hr U₁` is at most
`√2 * ‖(Z₁ - Z₂) * topCols r hr U₁‖ / (|lam₁ (r - 1)| - |lam₁ r|)`. -/
theorem magnitudeDavisKahan_frobenius {d r : ℕ} (hr_pos : 1 ≤ r) (hr_lt : r < d)
    {Z₁ Z₂ U₁ U₂ : Matrix (Fin d) (Fin d) ℝ} {lam₁ lam₂ : Fin d → ℝ}
    (h₁ : IsAbsSortedEigendecomp Z₁ U₁ lam₁) (h₂ : IsAbsSortedEigendecomp Z₂ U₂ lam₂)
    (hgap : |lam₁ ⟨r, hr_lt⟩| < |lam₁ ⟨r - 1, by omega⟩|)
    (hpert : spectralNorm (Z₁ - Z₂) ≤
      (1 - 1 / Real.sqrt 2) * (|lam₁ ⟨r - 1, by omega⟩| - |lam₁ ⟨r, hr_lt⟩|)) :
    ‖(complCols r hr_lt.le U₂)ᵀ * topCols r hr_lt.le U₁‖ ≤
      Real.sqrt 2 * ‖(Z₁ - Z₂) * topCols r hr_lt.le U₁‖ /
        (|lam₁ ⟨r - 1, by omega⟩| - |lam₁ ⟨r, hr_lt⟩|) := by
  set δ := |lam₁ ⟨r - 1, by omega⟩| - |lam₁ ⟨r, hr_lt⟩|
  set X := (complCols r hr_lt.le U₂)ᵀ * topCols r hr_lt.le U₁
  set D₁ : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ lam₁ (Fin.castLE hr_lt.le i))
  set D₂ : Matrix (Fin (d - r)) (Fin (d - r)) ℝ :=
    diagonal (fun j : Fin (d - r) ↦ lam₂ ⟨r + j.1, by omega⟩)
  obtain ⟨hδ, htop, hbot, _⟩ := magnitude_gap_lower hr_pos hr_lt h₁ h₂ hgap hpert
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  have hlow : (δ / Real.sqrt 2) * ‖X‖ ≤ ‖X * D₁ - D₂ * X‖ := by
    refine (sq_le_sq₀ (mul_nonneg (div_nonneg hδ.le hsqrt_pos.le) (norm_nonneg _))
      (norm_nonneg _)).mp ?_
    rw [mul_pow, frobenius_norm_sq_eq_sum_row, frobenius_norm_sq_eq_sum_row, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hentry : (X * D₁ - D₂ * X) j i =
        X j i * (lam₁ (Fin.castLE hr_lt.le i) - lam₂ ⟨r + j.1, by omega⟩) := by
      simp [D₁, D₂, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
    have hdiff : δ / Real.sqrt 2 ≤ |lam₁ (Fin.castLE hr_lt.le i) - lam₂ ⟨r + j.1, by omega⟩| := by
      have htri := abs_sub_abs_le_abs_sub (lam₁ (Fin.castLE hr_lt.le i)) (lam₂ ⟨r + j.1, by omega⟩)
      linarith [htop i, hbot j]
    have hsq_diff : (δ / Real.sqrt 2) ^ 2 ≤
        (lam₁ (Fin.castLE hr_lt.le i) - lam₂ ⟨r + j.1, by omega⟩) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (div_nonneg hδ.le hsqrt_pos.le) hdiff 2
    simp only [Real.norm_eq_abs, sq_abs, hentry, mul_pow]
    rw [mul_comm ((δ / Real.sqrt 2) ^ 2)]
    exact mul_le_mul_of_nonneg_left hsq_diff (sq_nonneg _)
  have hup : ‖X * D₁ - D₂ * X‖ ≤ ‖(Z₁ - Z₂) * topCols r hr_lt.le U₁‖ := by
    rw [sylvester_compl_residual hr_lt.le h₁ h₂]
    refine (frobenius_norm_mul_le_spectralNorm_mul _ _).trans <| mul_le_of_le_one_left
      (norm_nonneg _) (by rw [spectralNorm_transpose]; exact
        (complCols_isOrthonormalCols r hr_lt.le h₂.mem_orthogonalGroup).spectralNorm_le_one)
  rw [le_div_iff₀ hδ]
  calc ‖X‖ * δ = Real.sqrt 2 * ((δ / Real.sqrt 2) * ‖X‖) := by field_simp
    _ ≤ Real.sqrt 2 * ‖(Z₁ - Z₂) * topCols r hr_lt.le U₁‖ :=
        mul_le_mul_of_nonneg_left (hlow.trans hup) hsqrt_pos.le

/-- **Magnitude-ordered Davis–Kahan `sin Θ` theorem (spectral-norm form)**:
under a magnitude spectral gap at rank `r` and perturbation bound
`spectralNorm (Z₁ - Z₂) ≤ (1 - 1 / √2) * (|lam₁ (r - 1)| - |lam₁ r|)`,
the spectral norm of `(complCols r hr U₂)ᵀ * topCols r hr U₁` is at most
`√2 * spectralNorm ((Z₁ - Z₂) * topCols r hr U₁) / (|lam₁ (r - 1)| - |lam₁ r|)`. -/
theorem magnitudeDavisKahan_spectral {d r : ℕ} (hr_pos : 1 ≤ r) (hr_lt : r < d)
    {Z₁ Z₂ U₁ U₂ : Matrix (Fin d) (Fin d) ℝ} {lam₁ lam₂ : Fin d → ℝ}
    (h₁ : IsAbsSortedEigendecomp Z₁ U₁ lam₁) (h₂ : IsAbsSortedEigendecomp Z₂ U₂ lam₂)
    (hgap : |lam₁ ⟨r, hr_lt⟩| < |lam₁ ⟨r - 1, by omega⟩|)
    (hpert : spectralNorm (Z₁ - Z₂) ≤
      (1 - 1 / Real.sqrt 2) * (|lam₁ ⟨r - 1, by omega⟩| - |lam₁ ⟨r, hr_lt⟩|)) :
    spectralNorm ((complCols r hr_lt.le U₂)ᵀ * topCols r hr_lt.le U₁) ≤
      Real.sqrt 2 * spectralNorm ((Z₁ - Z₂) * topCols r hr_lt.le U₁) /
        (|lam₁ ⟨r - 1, by omega⟩| - |lam₁ ⟨r, hr_lt⟩|) := by
  set α := |lam₁ ⟨r - 1, by omega⟩|; set β := |lam₁ ⟨r, hr_lt⟩|; set δ := α - β
  set X := (complCols r hr_lt.le U₂)ᵀ * topCols r hr_lt.le U₁
  set D₁ : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ lam₁ (Fin.castLE hr_lt.le i))
  set D₂ : Matrix (Fin (d - r)) (Fin (d - r)) ℝ :=
    diagonal (fun j : Fin (d - r) ↦ lam₂ ⟨r + j.1, by omega⟩)
  obtain ⟨hδ, htop, hbot, hgap_eff⟩ := magnitude_gap_lower hr_pos hr_lt h₁ h₂ hgap hpert
  have hα_pos : 0 < α := lt_of_le_of_lt (abs_nonneg _) hgap
  have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
  let D₁_inv : Matrix (Fin r) (Fin r) ℝ := diagonal (fun i ↦ (lam₁ (Fin.castLE hr_lt.le i))⁻¹)
  have hD₁_mul : D₁ * D₁_inv = 1 := by
    rw [diagonal_mul_diagonal]; convert diagonal_one with i
    exact mul_inv_cancel₀ fun h0 ↦ by have hi := htop i; rw [h0, abs_zero] at hi; linarith
  have hD₁_inv_norm : spectralNorm D₁_inv ≤ α⁻¹ :=
    spectralNorm_diagonal_le _ (inv_nonneg.mpr hα_pos.le) fun i ↦ by
      rw [abs_inv]; exact inv_anti₀ hα_pos (htop i)
  have hXD₁ : α * spectralNorm X ≤ spectralNorm (X * D₁) := by
    have hX_le : spectralNorm X ≤ spectralNorm (X * D₁) * α⁻¹ := calc
      spectralNorm X = spectralNorm ((X * D₁) * D₁_inv) := by
          rw [Matrix.mul_assoc, hD₁_mul, Matrix.mul_one]
        _ ≤ spectralNorm (X * D₁) * spectralNorm D₁_inv := spectralNorm_mul_le _ _
        _ ≤ spectralNorm (X * D₁) * α⁻¹ :=
            mul_le_mul_of_nonneg_left hD₁_inv_norm (spectralNorm_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hX_le hα_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one, mul_comm] at hmul
  have hD₂X : spectralNorm (D₂ * X) ≤ (β + spectralNorm (Z₁ - Z₂)) * spectralNorm X :=
    (spectralNorm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right
      (spectralNorm_diagonal_le _ (add_nonneg (abs_nonneg _) (spectralNorm_nonneg _)) hbot)
      (spectralNorm_nonneg _)
  have htri : spectralNorm (X * D₁) ≤ spectralNorm (X * D₁ - D₂ * X) + spectralNorm (D₂ * X) := by
    simpa only [sub_add_cancel] using spectralNorm_add_le (X * D₁ - D₂ * X) (D₂ * X)
  have hlow : (δ / Real.sqrt 2) * spectralNorm X ≤ spectralNorm (X * D₁ - D₂ * X) :=
    (mul_le_mul_of_nonneg_right hgap_eff (spectralNorm_nonneg _)).trans (by nlinarith)
  have hup : spectralNorm (X * D₁ - D₂ * X) ≤ spectralNorm ((Z₁ - Z₂) * topCols r hr_lt.le U₁) := by
    rw [sylvester_compl_residual hr_lt.le h₁ h₂]
    refine (spectralNorm_mul_le _ _).trans <| mul_le_of_le_one_left (spectralNorm_nonneg _) ?_
    rw [spectralNorm_transpose]
    exact (complCols_isOrthonormalCols r hr_lt.le h₂.mem_orthogonalGroup).spectralNorm_le_one
  rw [le_div_iff₀ hδ]
  calc spectralNorm X * δ = Real.sqrt 2 * ((δ / Real.sqrt 2) * spectralNorm X) := by field_simp
    _ ≤ Real.sqrt 2 * spectralNorm ((Z₁ - Z₂) * topCols r hr_lt.le U₁) :=
        mul_le_mul_of_nonneg_left (hlow.trans hup) hsqrt_pos.le

open scoped Matrix.Norms.Frobenius in
/-- Canonical-eigendecomposition specialization of `Matrix.magnitudeDavisKahan_frobenius`. -/
theorem magnitudeDavisKahan_absEigendecomp_frobenius {d r : ℕ} (hr_pos : 1 ≤ r) (hr_lt : r < d)
    {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ} (hZ₁ : Z₁.IsHermitian) (hZ₂ : Z₂.IsHermitian)
    (hgap : Z₁.singularValue r < Z₁.singularValue (r - 1))
    (hpert : spectralNorm (Z₁ - Z₂) ≤
      (1 - 1 / Real.sqrt 2) * (Z₁.singularValue (r - 1) - Z₁.singularValue r)) :
    ‖(complCols r hr_lt.le (absEigenvectorMatrix hZ₂))ᵀ *
        topCols r hr_lt.le (absEigenvectorMatrix hZ₁)‖ ≤
      Real.sqrt 2 * ‖(Z₁ - Z₂) * topCols r hr_lt.le (absEigenvectorMatrix hZ₁)‖ /
        (Z₁.singularValue (r - 1) - Z₁.singularValue r) := by
  rw [← absEigenvalues_abs_eq_singularValue hZ₁ ⟨r - 1, by omega⟩,
    ← absEigenvalues_abs_eq_singularValue hZ₁ ⟨r, hr_lt⟩] at hgap hpert ⊢
  exact magnitudeDavisKahan_frobenius hr_pos hr_lt (isAbsSortedEigendecomp_absEigendecomp hZ₁)
    (isAbsSortedEigendecomp_absEigendecomp hZ₂) hgap hpert

/-- Canonical-eigendecomposition specialization of `Matrix.magnitudeDavisKahan_spectral`. -/
theorem magnitudeDavisKahan_absEigendecomp_spectral {d r : ℕ} (hr_pos : 1 ≤ r) (hr_lt : r < d)
    {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ} (hZ₁ : Z₁.IsHermitian) (hZ₂ : Z₂.IsHermitian)
    (hgap : Z₁.singularValue r < Z₁.singularValue (r - 1))
    (hpert : spectralNorm (Z₁ - Z₂) ≤
      (1 - 1 / Real.sqrt 2) * (Z₁.singularValue (r - 1) - Z₁.singularValue r)) :
    spectralNorm ((complCols r hr_lt.le (absEigenvectorMatrix hZ₂))ᵀ *
        topCols r hr_lt.le (absEigenvectorMatrix hZ₁)) ≤
      Real.sqrt 2 * spectralNorm ((Z₁ - Z₂) * topCols r hr_lt.le (absEigenvectorMatrix hZ₁)) /
        (Z₁.singularValue (r - 1) - Z₁.singularValue r) := by
  rw [← absEigenvalues_abs_eq_singularValue hZ₁ ⟨r - 1, by omega⟩,
    ← absEigenvalues_abs_eq_singularValue hZ₁ ⟨r, hr_lt⟩] at hgap hpert ⊢
  exact magnitudeDavisKahan_spectral hr_pos hr_lt (isAbsSortedEigendecomp_absEigendecomp hZ₁)
    (isAbsSortedEigendecomp_absEigendecomp hZ₂) hgap hpert

open scoped Matrix.Norms.Frobenius in
/-- Rank-`r` PSD specialization of `Matrix.magnitudeDavisKahan_frobenius`. -/
theorem magnitudeDavisKahan_posSemidef_rank_frobenius {d r : ℕ} (hr_pos : 1 ≤ r) (hr_lt : r < d)
    {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ} (hZ₁ : Z₁.PosSemidef) (hZ₁_rank : Z₁.rank = r)
    (hZ₂ : Z₂.IsHermitian)
    (hpert : spectralNorm (Z₁ - Z₂) ≤ (1 - 1 / Real.sqrt 2) * Z₁.singularValue (r - 1)) :
    ‖(complCols r hr_lt.le (absEigenvectorMatrix hZ₂))ᵀ *
        topCols r hr_lt.le (absEigenvectorMatrix hZ₁.isHermitian)‖ ≤
      Real.sqrt 2 * ‖(Z₁ - Z₂) * topCols r hr_lt.le (absEigenvectorMatrix hZ₁.isHermitian)‖ /
        Z₁.singularValue (r - 1) := by
  have hσr : Z₁.singularValue r = 0 := singularValue_eq_zero_of_rank_le hZ₁_rank.le
  have h := magnitudeDavisKahan_absEigendecomp_frobenius hr_pos hr_lt hZ₁.isHermitian hZ₂
    (hσr ▸ singularValue_pos_of_lt_rank (by omega)) (by rwa [hσr, sub_zero])
  rwa [hσr, sub_zero] at h

/-- Rank-`r` PSD specialization of `Matrix.magnitudeDavisKahan_spectral`. -/
theorem magnitudeDavisKahan_posSemidef_rank_spectral {d r : ℕ} (hr_pos : 1 ≤ r) (hr_lt : r < d)
    {Z₁ Z₂ : Matrix (Fin d) (Fin d) ℝ} (hZ₁ : Z₁.PosSemidef) (hZ₁_rank : Z₁.rank = r)
    (hZ₂ : Z₂.IsHermitian)
    (hpert : spectralNorm (Z₁ - Z₂) ≤ (1 - 1 / Real.sqrt 2) * Z₁.singularValue (r - 1)) :
    spectralNorm ((complCols r hr_lt.le (absEigenvectorMatrix hZ₂))ᵀ *
        topCols r hr_lt.le (absEigenvectorMatrix hZ₁.isHermitian)) ≤
      Real.sqrt 2 *
        spectralNorm ((Z₁ - Z₂) * topCols r hr_lt.le (absEigenvectorMatrix hZ₁.isHermitian)) /
        Z₁.singularValue (r - 1) := by
  have hσr : Z₁.singularValue r = 0 := singularValue_eq_zero_of_rank_le hZ₁_rank.le
  have h := magnitudeDavisKahan_absEigendecomp_spectral hr_pos hr_lt hZ₁.isHermitian hZ₂
    (hσr ▸ singularValue_pos_of_lt_rank (by omega)) (by rwa [hσr, sub_zero])
  rwa [hσr, sub_zero] at h

end MagnitudeDavisKahan

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma eigenvalues₀_diag_fin_two {a b : ℝ} (hab : b ≤ a)
    (hZ : (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian) :
    hZ.eigenvalues₀ 0 = a ∧ hZ.eigenvalues₀ 1 = b := by
  let w := EuclideanSpace.basisFun (Fin 2) ℝ
  have hanti : Antitone (![a, b] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hw : ∀ k : Fin 2, (diagonal ![a, b]).toEuclideanLin (w k) =
      (![a, b] : Fin 2 → ℝ) k • w k := fun k ↦ by
    ext i; fin_cases k <;> fin_cases i <;> simp [w, toEuclideanLin_coord, mulVec_diagonal]
  have heq := (isSymmetric_toEuclideanLin_iff.mpr hZ).eigenvalues_eq_of_eigenbasis
    finrank_euclideanSpace w hanti hw
  exact ⟨by simpa [IsHermitian.eigenvalues₀] using congrFun heq 0,
    by simpa [IsHermitian.eigenvalues₀] using congrFun heq 1⟩

/-- Indefinite `Fin 2` witness `Z = diagonal ![1, -2]` showing that `absEigenvalues` orders
by magnitude `|-2| = 2 ≥ |1| = 1`, placing `-2` before `1`, unlike `eigenvalues₀`. -/
theorem absEigenvalues_diag_one_neg_two_witness :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -2]
    let hZ : Z.IsHermitian := isHermitian_diagonal_of_self_adjoint _ rfl
    absEigenvalues hZ 0 = -2 ∧ absEigenvalues hZ 1 = 1 ∧ |absEigenvalues hZ 0| = 2 ∧
      |absEigenvalues hZ 1| = 1 ∧ hZ.eigenvalues₀ 0 = 1 ∧ hZ.eigenvalues₀ 1 = -2 ∧
      absEigenvalues hZ 0 ≠ hZ.eigenvalues₀ 0 := by
  intro Z hZ
  have hsv : ∀ i : Fin 2, Z.singularValue i = |![(1 : ℝ), -2] (Equiv.swap 0 1 i)| := fun i ↦ by
    have hanti : Antitone (fun k : Fin 2 ↦ ‖(![(1 : ℝ), -2] : Fin 2 → ℝ) (Equiv.swap 0 1 k)‖) :=
      fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢
    simpa only [singularValue_def, toEuclideanLin_eq_toLin_orthonormal, Real.norm_eq_abs] using
      singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ)
        (![(1 : ℝ), -2] : Fin 2 → ℝ) (Equiv.swap 0 1) hanti i
  have habs0 : |absEigenvalues hZ 0| = 2 := by
    rw [absEigenvalues_abs_eq_singularValue]; simpa using hsv 0
  have habs1 : |absEigenvalues hZ 1| = 1 := by
    rw [absEigenvalues_abs_eq_singularValue]; simpa using hsv 1
  have hspec : spectrum ℝ Z = {1, -2} := by
    ext x; simp [Z, spectrum_diagonal, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hmem (k : Fin 2) : absEigenvalues hZ k = 1 ∨ absEigenvalues hZ k = -2 := by
    have h := hZ.eigenvalues_mem_spectrum_real (Tuple.sortDesc (fun i ↦ |hZ.eigenvalues i|) k)
    rw [hspec] at h; simpa [absEigenvalues_apply] using h
  have h0_eq : absEigenvalues hZ 0 = -2 :=
    (hmem 0).elim (fun h ↦ by rw [h] at habs0; norm_num at habs0) id
  have h1_eq : absEigenvalues hZ 1 = 1 :=
    (hmem 1).elim id (fun h ↦ by rw [h] at habs1; norm_num at habs1)
  obtain ⟨heig0, heig1⟩ := eigenvalues₀_diag_fin_two (by norm_num : (-2 : ℝ) ≤ 1) hZ
  exact ⟨h0_eq, h1_eq, habs0, habs1, heig0, heig1, by rw [h0_eq, heig0]; norm_num⟩

open scoped Matrix.Norms.Frobenius in
/-- Explicit `2 × 2` symmetric rank-1 perturbation witness verifying both
`Matrix.magnitudeDavisKahan_frobenius` and `Matrix.magnitudeDavisKahan_spectral` with strictly
positive subspace angle `0 < ‖U₂_⊥ᵀ U₁_r‖` and rank-1 perturbation `E = !![4, 10; 10, 25]`. -/
theorem magnitudeDavisKahan_finTwo_rankOne_witness :
    let Z₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![120, 0]
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![4, 10; 10, 25]
    let Z₂ : Matrix (Fin 2) (Fin 2) ℝ := Z₁ + E
    let U₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      !![10 / Real.sqrt 101, -1 / Real.sqrt 101; 1 / Real.sqrt 101, 10 / Real.sqrt 101]
    let lam₁ : Fin 2 → ℝ := ![120, 0]
    let lam₂ : Fin 2 → ℝ := ![125, 24]
    E.rank = 1 ∧ IsAbsSortedEigendecomp Z₁ U₁ lam₁ ∧ IsAbsSortedEigendecomp Z₂ U₂ lam₂ ∧
      0 < ‖(complCols 1 (by norm_num) U₂)ᵀ * topCols 1 (by norm_num) U₁‖ ∧
      0 < spectralNorm ((complCols 1 (by norm_num) U₂)ᵀ * topCols 1 (by norm_num) U₁) ∧
      ‖(complCols 1 (by norm_num) U₂)ᵀ * topCols 1 (by norm_num) U₁‖ ≤
        Real.sqrt 2 * ‖(Z₁ - Z₂) * topCols 1 (by norm_num) U₁‖ /
          (|lam₁ ⟨0, by norm_num⟩| - |lam₁ ⟨1, by norm_num⟩|) ∧
      spectralNorm ((complCols 1 (by norm_num) U₂)ᵀ * topCols 1 (by norm_num) U₁) ≤
        Real.sqrt 2 * spectralNorm ((Z₁ - Z₂) * topCols 1 (by norm_num) U₁) /
          (|lam₁ ⟨0, by norm_num⟩| - |lam₁ ⟨1, by norm_num⟩|) := by
  intro Z₁ E Z₂ U₁ U₂ lam₁ lam₂
  have hE_fac : E = replicateCol (Fin 1) (![(2 : ℝ), 5] : Fin 2 → ℝ) *
      replicateRow (Fin 1) (![(2 : ℝ), 5] : Fin 2 → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply] <;> norm_num
  have hE_le : E.rank ≤ 1 := hE_fac ▸ (rank_mul_le_left _ _).trans (by
    simpa only [Fintype.card_fin] using
      (replicateCol (Fin 1) (![(2 : ℝ), 5] : Fin 2 → ℝ)).rank_le_card_width)
  have hE_pos : 0 < E.rank := by
    by_contra h0
    have hσ0 := singularValue_zero_eq_spectralNorm E ▸
      singularValue_eq_zero_of_rank_le (Nat.le_of_not_lt h0)
    have h4 := congrFun (congrFun ((spectralNorm_eq_zero_iff E).mp hσ0) 0) 0
    norm_num [E] at h4
  have h₁ : IsAbsSortedEigendecomp Z₁ U₁ lam₁ :=
    ⟨(mem_orthogonalGroup_iff (Fin 2) ℝ).mpr (by simp [U₁]),
     by ext i j; fin_cases i <;> fin_cases j <;> simp [Z₁, U₁, lam₁],
     fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [lam₁]⟩
  have hsq101 : Real.sqrt 101 * Real.sqrt 101 = 101 := Real.mul_self_sqrt (by norm_num)
  have hne101 : Real.sqrt 101 ≠ 0 := by positivity
  have hU₂_orth : U₂ ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [U₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> linarith [hsq101]
  have hZ₂_decomp : Z₂ = U₂ * diagonal lam₂ * U₂ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z₂, Z₁, E, U₂, lam₂, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> nlinarith [hsq101]
  have h₂ : IsAbsSortedEigendecomp Z₂ U₂ lam₂ :=
    ⟨hU₂_orth, hZ₂_decomp,
     fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [lam₂]⟩
  have hgap : |lam₁ ⟨1, by norm_num⟩| < |lam₁ ⟨0, by norm_num⟩| := by norm_num [lam₁]
  have hF_E : ‖Z₁ - Z₂‖ = 29 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [frobenius_norm_sq_eq_sum_row]
    simp [Z₂, Z₁, E, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2]; norm_num
  have hpert : spectralNorm (Z₁ - Z₂) ≤
      (1 - 1 / Real.sqrt 2) * (|lam₁ ⟨0, by norm_num⟩| - |lam₁ ⟨1, by norm_num⟩|) := by
    have hspec : spectralNorm (Z₁ - Z₂) ≤ 29 := (spectralNorm_le_frobenius_norm _).trans_eq hF_E
    have hsqrt2 : (120 : ℝ) / Real.sqrt 2 ≤ 91 := (sq_le_sq₀ (by positivity) (by norm_num)).mp <| by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hlin : (1 - 1 / Real.sqrt 2) * (|lam₁ ⟨0, by norm_num⟩| - |lam₁ ⟨1, by norm_num⟩|) =
        120 - 120 / Real.sqrt 2 := by norm_num [lam₁]; ring
    linarith
  set X := (complCols 1 (by norm_num) U₂)ᵀ * topCols 1 (by norm_num) U₁
  have hX00 : X 0 0 = -(1 / Real.sqrt 101) := by
    simp [X, U₁, U₂, Matrix.mul_apply, Matrix.one_apply]; ring
  have hX_pos_spec : 0 < spectralNorm X := by
    have hv := norm_toEuclideanLin_le_spectralNorm X (EuclideanSpace.single 0 1)
    have hne : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by simp
    rw [hne, mul_one] at hv
    refine lt_of_lt_of_le (norm_pos_iff.mpr fun h0 ↦ ?_) hv
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simp only [toEuclideanLin_coord, mulVec, dotProduct, Fin.sum_univ_one,
      PiLp.ofLp_single, Pi.single_apply, ↓reduceIte, mul_one, PiLp.zero_apply, hX00] at h
    have hp : (0 : ℝ) < 1 / Real.sqrt 101 := by positivity
    linarith
  exact ⟨le_antisymm hE_le hE_pos, h₁, h₂, hX_pos_spec.trans_le (spectralNorm_le_frobenius_norm X),
    hX_pos_spec, magnitudeDavisKahan_frobenius (by norm_num) (by norm_num) h₁ h₂ hgap hpert,
    magnitudeDavisKahan_spectral (by norm_num) (by norm_num) h₁ h₂ hgap hpert⟩

end Witnesses

end Matrix
