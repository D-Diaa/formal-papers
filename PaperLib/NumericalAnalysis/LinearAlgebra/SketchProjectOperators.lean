module

public import PaperLib.Analysis.Matrix.SpectralOperators
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.LinearAlgebra.Matrix.Woodbury

import Mathlib.Tactic.Positivity

/-!
# Sketch-and-Project Operators, Nyström Preconditioning, and Diagonalized Woodbury Identities

For finite matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module provides the reusable
matrix-analytic API inside `namespace Matrix` for:

1. **Exact sketch-and-project (SAP) projection matrices (`Matrix.sapProjector`)**:
   definition `CFC.sqrt A * Sᴴ * (S * A * Sᴴ).pinv * S * CFC.sqrt A`, factorization
   identities (`(S * CFC.sqrt A).pinv * (S * CFC.sqrt A)`), orthogonal projection
   (`IsStarProjection`), PSD and Loewner upper bounds (`≤ A.pinv * A ≤ 1`), general left
   factor monotonicity `sapProjector A (T * S) ≤ sapProjector A S`, row-selection monotonicity
   and positive-definite submatrix specialization.
2. **Approximate Nyström projectors and preconditioned spectral constants
   (`Matrix.nystromProjector`, `Matrix.precondSmoothness`, `Matrix.precondMinEig`)**:
   definition `(eta : 𝕜) • (CFC.sqrt A * Sᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * S * CFC.sqrt A)`,
   Hermiticity, PSD preservation, spectral commutativity, and positivity/ordering of
   `precondMinEig` and `precondSmoothness`.
3. **Loewner sandwich bounds under stepsize control**:
   `(eta * precondMinEig ...) • sapProjector A S ≤ nystromProjector A S P rho eta ≤
   (eta * precondSmoothness ...) • sapProjector A S`, stepsize-controlled domination
   `nystromProjector ≤ sapProjector ≤ 1`, and eigenvalue bounds from two-sided Loewner
   preconditioning comparisons.
4. **Low-rank diagonalized shift Woodbury formulas**:
   exact inverse and inverse square-root identities for `U * diagonal d * Uᴴ + rho • 1`
   when `Uᴴ * U = 1`, matrix-vector evaluation formulas, and non-orthogonal Woodbury inverse.
5. **Concrete finite-dimensional witnesses**:
   non-trivial `Fin 2` / `Fin 3` positive witness verifying every operator, monotonicity,
   sandwich, and Woodbury identity, together with a `Fin 2` counterexample showing necessity of
   the stepsize condition `eta * precondSmoothness ... ≤ 1`.

## Main declarations

- `Matrix.sapProjector`, `Matrix.sapProjector_def`, `Matrix.sapProjector_zero_left`,
  `Matrix.sapProjector_zero_right`, `Matrix.sapProjector_eq_conjTranspose_mul_pinv`,
  `Matrix.sapProjector_eq_pinv_mul_self`, `Matrix.sapProjector_isHermitian`,
  `Matrix.sapProjector_isStarProjection`, `Matrix.sapProjector_posSemidef`,
  `Matrix.sapProjector_le_one`, `Matrix.sapProjector_le_sqrt_mul_pinv`,
  `Matrix.sapProjector_le_pinv_mul_self`, `Matrix.sapProjector_mul_factor_le`,
  `Matrix.sapProjector_rowSelection_mono`, `Matrix.sapProjector_rowSelectionFinset_mono`,
  `Matrix.sapProjector_rowSelection_posDef_eq`, `Matrix.sapProjector_one_eq_one`,
  `Matrix.sapProjector_rowSelectionFinset_univ_eq`.
- `Matrix.nystromProjector`, `Matrix.nystromProjector_def`,
  `Matrix.nystromProjector_isHermitian`, `Matrix.nystromProjector_posSemidef`,
  `Matrix.precondSmoothness`, `Matrix.precondSmoothness_def`, `Matrix.precondSmoothness_eq`,
  `Matrix.precondSmoothness_nonneg`, `Matrix.precondSmoothness_pos`,
  `Matrix.precondSmoothness_eq_alg_form`, `Matrix.precondMinEig`, `Matrix.precondMinEig_def`,
  `Matrix.precondMinEig_eq`, `Matrix.precondMinEig_nonneg`, `Matrix.precondMinEig_pos`,
  `Matrix.precondMinEig_eq_alg_form`, `Matrix.precondMinEig_le_precondSmoothness`.
- `Matrix.smul_sapProjector_le_nystromProjector`,
  `Matrix.nystromProjector_le_smul_sapProjector`, `Matrix.nystromProjector_le_sapProjector`,
  `Matrix.nystromProjector_le_one`, `Matrix.precondSmoothness_le_of_loewner`,
  `Matrix.le_precondMinEig_of_loewner`.
- `Matrix.diag_shift_inv_woodbury`, `Matrix.diag_shift_inv_sqrt_woodbury_sq`,
  `Matrix.cfc_sqrt_diag_shift_inv_eq_woodbury`, `Matrix.diag_shift_inv_woodbury_mulVec`,
  `Matrix.cfc_sqrt_diag_shift_inv_woodbury_mulVec`,
  `Matrix.diag_shift_inv_woodbury_nonorthogonal`.
- `Matrix.exists_sap_nystrom_woodbury_witness`,
  `Matrix.exists_nystromProjector_gt_sapProjector_of_stepsize_violation`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

private lemma ofReal_nonneg_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 ≤ r) :
    (0 : 𝕜) ≤ (r : 𝕜) := by
  rw [RCLike.nonneg_iff]
  exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma ofReal_pos_rclike {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r) :
    (0 : 𝕜) < (r : 𝕜) := by
  rw [RCLike.pos_iff]
  exact ⟨by simpa [RCLike.ofReal_re] using hr, by simp⟩

private lemma isHermitian_maxEigenvalue_congr {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n 𝕜} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma posSemidef_of_isStarProjection {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {P : Matrix n n 𝕜} (hP : IsStarProjection P) : P.PosSemidef :=
  (by rw [show Pᴴ = P from hP.isSelfAdjoint, hP.isIdempotentElem.eq] : Pᴴ * P = P) ▸
    posSemidef_conjTranspose_mul_self P

private lemma le_of_isStarProjection_mul_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {P₁ P₂ : Matrix n n 𝕜} (h₁ : IsStarProjection P₁) (h₂ : IsStarProjection P₂)
    (h12 : P₁ * P₂ = P₁) : P₁ ≤ P₂ := by
  have hP₁ : P₁.IsHermitian := h₁.isSelfAdjoint
  have hP₂ : P₂.IsHermitian := h₂.isSelfAdjoint
  have h21 : P₂ * P₁ = P₁ := by
    calc P₂ * P₁ = P₂ᴴ * P₁ᴴ := by rw [hP₁.eq, hP₂.eq]
      _ = (P₁ * P₂)ᴴ := (conjTranspose_mul P₁ P₂).symm
      _ = P₁ᴴ := by rw [h12]
      _ = P₁ := hP₁.eq
  have hdiff_star : (P₂ - P₁)ᴴ = P₂ - P₁ := by
    rw [conjTranspose_sub, hP₁.eq, hP₂.eq]
  have hdiff_sq : (P₂ - P₁)ᴴ * (P₂ - P₁) = P₂ - P₁ := by
    rw [hdiff_star, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      h₂.isIdempotentElem.eq, h₁.isIdempotentElem.eq, h12, h21]
    abel
  rw [Matrix.le_iff, ← hdiff_sq]
  exact posSemidef_conjTranspose_mul_self (P₂ - P₁)

private lemma isStarProjection_pinv_mul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (R : Matrix m n 𝕜) : IsStarProjection (R.pinv * R) := by
  refine ⟨?_, isHermitian_pinv_mul R⟩
  change (R.pinv * R) * (R.pinv * R) = R.pinv * R
  rw [Matrix.mul_assoc R.pinv R (R.pinv * R), ← Matrix.mul_assoc R R.pinv R, mul_pinv_mul_self]

private lemma isStarProjection_mul_pinv {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (R : Matrix m n 𝕜) : IsStarProjection (R * R.pinv) := by
  refine ⟨?_, isHermitian_mul_pinv R⟩
  change (R * R.pinv) * (R * R.pinv) = R * R.pinv
  rw [← Matrix.mul_assoc (R * R.pinv) R R.pinv, mul_pinv_mul_self]

private lemma sqrt_mul_pinv_eq_pinv_mul_self {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    let _ : DecidableEq n := Classical.decEq n
    CFC.sqrt A * (CFC.sqrt A).pinv = A.pinv * A := by
  intro _
  let H : Matrix n n 𝕜 := CFC.sqrt A
  have hH_herm : H.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hH_sq : H * H = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hA_comm : A.pinv * A = A * A.pinv := by
    calc A.pinv * A = (A.pinv * A)ᴴ := (isHermitian_pinv_mul A).eq.symm
      _ = Aᴴ * A.pinvᴴ := conjTranspose_mul A.pinv A
      _ = A * A.pinv := by rw [hA.isHermitian.eq, ← pinv_conjTranspose, hA.isHermitian.eq]
  have hAApH : (A * A.pinv) * H = H := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x ↦ ?_
    change ((A * A.pinv) * H) *ᵥ x = H *ᵥ x
    have hx_range : H.toEuclideanLin (WithLp.toLp 2 x) ∈ LinearMap.range A.toEuclideanLin := by
      rw [← hA.range_toEuclideanLin_sqrt]
      exact ⟨WithLp.toLp 2 x, rfl⟩
    obtain ⟨v, hv⟩ := hx_range
    have hEq : A *ᵥ v.ofLp = H *ᵥ x := congrArg WithLp.ofLp hv
    calc ((A * A.pinv) * H) *ᵥ x = (A * A.pinv) *ᵥ (H *ᵥ x) := (mulVec_mulVec _ _ _).symm
      _ = (A * A.pinv) *ᵥ (A *ᵥ v.ofLp) := by rw [← hEq]
      _ = (A * A.pinv * A) *ᵥ v.ofLp := mulVec_mulVec _ _ _
      _ = A *ᵥ v.ofLp := by rw [mul_pinv_mul_self]
      _ = H *ᵥ x := hEq
  have h1 : (A * A.pinv) * (H * H.pinv) = H * H.pinv := by
    calc (A * A.pinv) * (H * H.pinv) = ((A * A.pinv) * H) * H.pinv :=
          (Matrix.mul_assoc _ _ _).symm
      _ = H * H.pinv := by rw [hAApH]
  have h2 : (H * H.pinv) * (A * A.pinv) = H * H.pinv := by
    calc (H * H.pinv) * (A * A.pinv) = (H * H.pinv)ᴴ * (A * A.pinv)ᴴ := by
          rw [(isHermitian_mul_pinv H).eq, (isHermitian_mul_pinv A).eq]
      _ = ((A * A.pinv) * (H * H.pinv))ᴴ := (conjTranspose_mul _ _).symm
      _ = (H * H.pinv)ᴴ := by rw [h1]
      _ = H * H.pinv := (isHermitian_mul_pinv H).eq
  have h3 : (H * H.pinv) * (A * A.pinv) = A * A.pinv := by
    calc (H * H.pinv) * (A * A.pinv) = ((H * H.pinv * H) * H) * A.pinv := by
          rw [← hH_sq]; simp only [Matrix.mul_assoc]
      _ = (H * H) * A.pinv := by rw [mul_pinv_mul_self]
      _ = A * A.pinv := by rw [hH_sq]
  rw [← h2, h3, hA_comm]

/-! ### 1. Exact Sketch-and-Project Projector (`sapProjector`) -/

section SapProjector

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Exact sketch-and-project (SAP) orthogonal projector
`CFC.sqrt A * Sᴴ * (S * A * Sᴴ).pinv * S * CFC.sqrt A` associated with a matrix `A : Matrix n n 𝕜`
and sketch matrix `S : Matrix m n 𝕜`. -/
noncomputable def sapProjector (A : Matrix n n 𝕜) (S : Matrix m n 𝕜) : Matrix n n 𝕜 :=
  CFC.sqrt A * Sᴴ * (S * A * Sᴴ).pinv * S * CFC.sqrt A

/-- Definitional formula for `Matrix.sapProjector`. -/
theorem sapProjector_def (A : Matrix n n 𝕜) (S : Matrix m n 𝕜) :
    sapProjector A S = CFC.sqrt A * Sᴴ * (S * A * Sᴴ).pinv * S * CFC.sqrt A := by rfl

/-- The sketch-and-project projector of the zero matrix vanishes. -/
@[simp, grind =]
theorem sapProjector_zero_left (S : Matrix m n 𝕜) :
    sapProjector (0 : Matrix n n 𝕜) S = 0 := by
  simp [sapProjector_def]

/-- The sketch-and-project projector with zero sketch vanishes. -/
@[simp, grind =]
theorem sapProjector_zero_right (A : Matrix n n 𝕜) :
    sapProjector A (0 : Matrix m n 𝕜) = 0 := by
  simp [sapProjector_def]

/-- Gram-factorization form of `Matrix.sapProjector`: for `A.PosSemidef` and `R := S * CFC.sqrt A`,
`sapProjector A S = Rᴴ * (R * Rᴴ).pinv * R`. -/
theorem sapProjector_eq_conjTranspose_mul_pinv {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (S : Matrix m n 𝕜) :
    let R : Matrix m n 𝕜 := S * CFC.sqrt A
    sapProjector A S = Rᴴ * (R * Rᴴ).pinv * R := by
  intro R
  have hS_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hR_conj : Rᴴ = CFC.sqrt A * Sᴴ := by
    rw [conjTranspose_mul, hS_herm.eq]
  have hRR : R * Rᴴ = S * A * Sᴴ := by
    calc R * Rᴴ = (S * CFC.sqrt A) * (CFC.sqrt A * Sᴴ) := by rw [hR_conj]
      _ = S * (CFC.sqrt A * CFC.sqrt A) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = S * A * Sᴴ := by rw [hS_sq]
  symm
  rw [sapProjector_def, ← hRR, hR_conj]
  simp only [R, Matrix.mul_assoc]

/-- Row-space orthogonal projection form of `Matrix.sapProjector`: for `A.PosSemidef`,
`sapProjector A S = (S * CFC.sqrt A).pinv * (S * CFC.sqrt A)`. -/
theorem sapProjector_eq_pinv_mul_self {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (S : Matrix m n 𝕜) :
    sapProjector A S = (S * CFC.sqrt A).pinv * (S * CFC.sqrt A) := by
  let R : Matrix m n 𝕜 := S * CFC.sqrt A
  have hpinv : (Rᴴ).pinv = (R * Rᴴ).pinv * R := by
    simpa only [conjTranspose_conjTranspose] using
      pinv_eq_pinv_conjTranspose_mul_self_mul_conjTranspose Rᴴ
  calc sapProjector A S = Rᴴ * (R * Rᴴ).pinv * R := sapProjector_eq_conjTranspose_mul_pinv hA S
    _ = Rᴴ * ((R * Rᴴ).pinv * R) := Matrix.mul_assoc _ _ _
    _ = Rᴴ * (Rᴴ).pinv := by rw [← hpinv]
    _ = Rᴴ * R.pinvᴴ := by rw [pinv_conjTranspose]
    _ = (R.pinv * R)ᴴ := (conjTranspose_mul R.pinv R).symm
    _ = R.pinv * R := (isHermitian_pinv_mul R).eq

/-- `sapProjector A S` is Hermitian whenever `A` is positive semidefinite. -/
theorem sapProjector_isHermitian {A : Matrix n n 𝕜} (hA : A.PosSemidef) (S : Matrix m n 𝕜) :
    (sapProjector A S).IsHermitian := by
  rw [sapProjector_eq_pinv_mul_self hA S]
  exact isHermitian_pinv_mul (S * CFC.sqrt A)

/-- `sapProjector A S` is an orthogonal projection (`IsStarProjection`) whenever `A` is positive
semidefinite. -/
theorem sapProjector_isStarProjection {A : Matrix n n 𝕜} (hA : A.PosSemidef) (S : Matrix m n 𝕜) :
    IsStarProjection (sapProjector A S) := by
  rw [sapProjector_eq_pinv_mul_self hA S]
  exact isStarProjection_pinv_mul (S * CFC.sqrt A)

/-- `sapProjector A S` is positive semidefinite whenever `A` is positive semidefinite. -/
theorem sapProjector_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) (S : Matrix m n 𝕜) :
    (sapProjector A S).PosSemidef :=
  posSemidef_of_isStarProjection (sapProjector_isStarProjection hA S)

/-- `sapProjector A S ≤ 1` in the Loewner order whenever `A` is positive semidefinite. -/
theorem sapProjector_le_one {A : Matrix n n 𝕜} (hA : A.PosSemidef) (S : Matrix m n 𝕜) :
    sapProjector A S ≤ 1 :=
  le_of_isStarProjection_mul_eq (sapProjector_isStarProjection hA S)
    (IsStarProjection.one (Matrix n n 𝕜)) (Matrix.mul_one _)

/-- Range projection upper bound: `sapProjector A S ≤ CFC.sqrt A * (CFC.sqrt A).pinv` whenever `A`
is positive semidefinite. -/
theorem sapProjector_le_sqrt_mul_pinv {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (S : Matrix m n 𝕜) :
    sapProjector A S ≤ CFC.sqrt A * (CFC.sqrt A).pinv := by
  have hP := sapProjector_isStarProjection hA S
  have hQ := isStarProjection_mul_pinv (CFC.sqrt A)
  have hPh : (sapProjector A S).IsHermitian := hP.isSelfAdjoint
  have hQh : (CFC.sqrt A * (CFC.sqrt A).pinv).IsHermitian := hQ.isSelfAdjoint
  have hQP : (CFC.sqrt A * (CFC.sqrt A).pinv) * sapProjector A S = sapProjector A S := by
    rw [sapProjector_def]
    calc (CFC.sqrt A * (CFC.sqrt A).pinv) *
          (CFC.sqrt A * Sᴴ * (S * A * Sᴴ).pinv * S * CFC.sqrt A)
        = (CFC.sqrt A * (CFC.sqrt A).pinv * CFC.sqrt A) * Sᴴ *
            (S * A * Sᴴ).pinv * S * CFC.sqrt A := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt A * Sᴴ * (S * A * Sᴴ).pinv * S * CFC.sqrt A := by rw [mul_pinv_mul_self]
  have hPQ : sapProjector A S * (CFC.sqrt A * (CFC.sqrt A).pinv) = sapProjector A S := by
    calc sapProjector A S * (CFC.sqrt A * (CFC.sqrt A).pinv)
        = (sapProjector A S)ᴴ * (CFC.sqrt A * (CFC.sqrt A).pinv)ᴴ := by rw [hPh.eq, hQh.eq]
      _ = ((CFC.sqrt A * (CFC.sqrt A).pinv) * sapProjector A S)ᴴ := (conjTranspose_mul _ _).symm
      _ = (sapProjector A S)ᴴ := by rw [hQP]
      _ = sapProjector A S := hPh.eq
  exact le_of_isStarProjection_mul_eq hP hQ hPQ

/-- Range-orthogonal projection domination: `sapProjector A S ≤ A.pinv * A` whenever `A` is
positive semidefinite. -/
theorem sapProjector_le_pinv_mul_self {A : Matrix n n 𝕜} (hA : A.PosSemidef) (S : Matrix m n 𝕜) :
    sapProjector A S ≤ A.pinv * A := by
  have hsqrt : CFC.sqrt A * (CFC.sqrt A).pinv = A.pinv * A := by
    convert sqrt_mul_pinv_eq_pinv_mul_self hA
  exact hsqrt ▸ sapProjector_le_sqrt_mul_pinv hA S

/-- **General left-factor monotonicity**: for any `T : Matrix m' m 𝕜` and `S : Matrix m n 𝕜`,
if `A.PosSemidef`, then `sapProjector A (T * S) ≤ sapProjector A S`. -/
theorem sapProjector_mul_factor_le {m' : Type*} [Fintype m'] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) (T : Matrix m' m 𝕜) (S : Matrix m n 𝕜) :
    sapProjector A (T * S) ≤ sapProjector A S := by
  let R : Matrix m n 𝕜 := S * CFC.sqrt A
  have hP1 : IsStarProjection (sapProjector A (T * S)) := sapProjector_isStarProjection hA (T * S)
  have hP2 : IsStarProjection (sapProjector A S) := sapProjector_isStarProjection hA S
  have h12 : sapProjector A (T * S) * sapProjector A S = sapProjector A (T * S) := by
    rw [sapProjector_eq_pinv_mul_self hA (T * S), sapProjector_eq_pinv_mul_self hA S,
      Matrix.mul_assoc T S (CFC.sqrt A)]
    calc ((T * R).pinv * (T * R)) * (R.pinv * R)
        = (T * R).pinv * (T * (R * R.pinv * R)) := by simp only [Matrix.mul_assoc]
      _ = (T * R).pinv * (T * R) := by rw [mul_pinv_mul_self R]
  exact le_of_isStarProjection_mul_eq hP1 hP2 h12

/-- **Row-selection monotonicity**: if `f₁ : m₁ → n` factors through `f₂ : m₂ → n` as
`f₁ = f₂ ∘ g`, then `sapProjector A (rowSelection f₁) ≤ sapProjector A (rowSelection f₂)`. -/
theorem sapProjector_rowSelection_mono {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] (f₁ : m₁ → n) (f₂ : m₂ → n)
    (hf : ∃ g : m₁ → m₂, f₁ = f₂ ∘ g) :
    sapProjector A (rowSelection (R := 𝕜) f₁) ≤ sapProjector A (rowSelection (R := 𝕜) f₂) := by
  classical
  obtain ⟨g, rfl⟩ := hf
  have hfac : rowSelection (R := 𝕜) (f₂ ∘ g) =
      rowSelection (R := 𝕜) g * rowSelection (R := 𝕜) f₂ := by
    rw [rowSelection_mul]
    ext i j
    simp [rowSelection_apply]
  rw [hfac]
  exact sapProjector_mul_factor_le hA (rowSelection (R := 𝕜) g) (rowSelection (R := 𝕜) f₂)

/-- **Subset monotonicity for finset row selections**: if `B₁ ⊆ B₂`, then
`sapProjector A (rowSelectionFinset B₁) ≤ sapProjector A (rowSelectionFinset B₂)`. -/
theorem sapProjector_rowSelectionFinset_mono {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {B₁ B₂ : Finset n} (hB : B₁ ⊆ B₂) :
    sapProjector A (rowSelectionFinset (R := 𝕜) B₁) ≤
      sapProjector A (rowSelectionFinset (R := 𝕜) B₂) :=
  sapProjector_rowSelection_mono hA (Subtype.val : B₁ → n) (Subtype.val : B₂ → n)
    ⟨fun x ↦ ⟨x.1, hB x.2⟩, rfl⟩

/-- **Positive-definite submatrix specialization**: if `A.PosDef` and `f : m → n` is injective,
then `sapProjector A (rowSelection f) = CFC.sqrt A * (rowSelection f)ᴴ * (A.submatrix f f)⁻¹ *
rowSelection f * CFC.sqrt A`. -/
theorem sapProjector_rowSelection_posDef_eq [DecidableEq m] {A : Matrix n n 𝕜} (hA : A.PosDef)
    {f : m → n} (hf : Function.Injective f) :
    sapProjector A (rowSelection (R := 𝕜) f) =
      CFC.sqrt A * (rowSelection (R := 𝕜) f)ᴴ * (A.submatrix f f)⁻¹ *
        rowSelection (R := 𝕜) f * CFC.sqrt A := by
  have hsub : rowSelection (R := 𝕜) f * A * (rowSelection (R := 𝕜) f)ᴴ = A.submatrix f f :=
    rowSelection_mul_mul_rowSelection_conjTranspose A f
  have hsub_pd : (A.submatrix f f).PosDef := hA.submatrix hf
  rw [sapProjector_def, hsub, Matrix.IsUnit.pinv_eq_inv hsub_pd.isUnit]

/-- For positive-definite `A`, the full-space projector `sapProjector A 1` equals `1`. -/
theorem sapProjector_one_eq_one {A : Matrix n n 𝕜} (hA : A.PosDef) :
    sapProjector A (1 : Matrix n n 𝕜) = 1 := by
  rw [sapProjector_eq_pinv_mul_self hA.posSemidef 1, Matrix.one_mul]
  have hunit : IsUnit (CFC.sqrt A) := hA.isStrictlyPositive.isUnit_cfcSqrt A
  rw [Matrix.IsUnit.pinv_eq_inv hunit]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hunit)

/-- For any positive-semidefinite `A`, selecting all rows via `rowSelectionFinset Finset.univ`
yields the range orthogonal projection `A.pinv * A`. -/
theorem sapProjector_rowSelectionFinset_univ_eq {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    sapProjector A (rowSelectionFinset (R := 𝕜) (Finset.univ : Finset n)) = A.pinv * A := by
  let S : Matrix ↥(Finset.univ : Finset n) n 𝕜 :=
    rowSelection (R := 𝕜) (Subtype.val : ↥(Finset.univ : Finset n) → n)
  change sapProjector A S = A.pinv * A
  let H : Matrix n n 𝕜 := CFC.sqrt A
  have hShS : Sᴴ * S = 1 := by
    ext i j
    simp only [Matrix.mul_apply, S, rowSelection_conjTranspose_apply,
      rowSelection_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hmem : (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset n)) ∈ Finset.univ :=
        Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨i, Finset.mem_univ i⟩]
      · simp
      · intro k _ hk
        have hne : k.1 ≠ i := fun h ↦ hk (Subtype.ext h)
        simp [hne]
      · intro h; exact (h hmem).elim
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hij
      all_goals simp
  have hmp : IsMoorePenroseInverse (S * H) (H.pinv * Sᴴ) := by
    have h1 : (S * H) * (H.pinv * Sᴴ) * (S * H) = S * H := by
      calc (S * H) * (H.pinv * Sᴴ) * (S * H)
          = S * (H * H.pinv * ((Sᴴ * S) * H)) := by simp only [Matrix.mul_assoc]
        _ = S * (H * H.pinv * H) := by rw [hShS, Matrix.one_mul]
        _ = S * H := by rw [mul_pinv_mul_self]
    have h2 : (H.pinv * Sᴴ) * (S * H) * (H.pinv * Sᴴ) = H.pinv * Sᴴ := by
      calc (H.pinv * Sᴴ) * (S * H) * (H.pinv * Sᴴ)
          = H.pinv * (Sᴴ * S) * H * H.pinv * Sᴴ := by simp only [Matrix.mul_assoc]
        _ = (H.pinv * H * H.pinv) * Sᴴ := by rw [hShS, Matrix.mul_one]
        _ = H.pinv * Sᴴ := by rw [pinv_mul_self_mul_pinv]
    have h3 : ((S * H) * (H.pinv * Sᴴ)).IsHermitian := by
      rw [show (S * H) * (H.pinv * Sᴴ) = S * (H * H.pinv) * Sᴴ by simp only [Matrix.mul_assoc]]
      exact isHermitian_mul_mul_conjTranspose S (isHermitian_mul_pinv H)
    have h4 : ((H.pinv * Sᴴ) * (S * H)).IsHermitian := by
      rw [show (H.pinv * Sᴴ) * (S * H) = H.pinv * (Sᴴ * S) * H by simp only [Matrix.mul_assoc],
        hShS, Matrix.mul_one]
      exact isHermitian_pinv_mul H
    exact ⟨h1, h2, h3, h4⟩
  have hpinv : (S * H).pinv = H.pinv * Sᴴ := pinv_eq_iff_isMoorePenroseInverse.mpr hmp
  calc sapProjector A S = (S * H).pinv * (S * H) := sapProjector_eq_pinv_mul_self hA S
    _ = (H.pinv * Sᴴ) * (S * H) := by rw [hpinv]
    _ = H.pinv * (Sᴴ * S) * H := by simp only [Matrix.mul_assoc]
    _ = H.pinv * H := by rw [hShS, Matrix.mul_one]
    _ = H * H.pinv := by
        calc H.pinv * H = (H.pinv * H)ᴴ := (isHermitian_pinv_mul H).eq.symm
          _ = Hᴴ * H.pinvᴴ := conjTranspose_mul H.pinv H
          _ = H * H.pinv := by
              have hSh : (CFC.sqrt A).IsHermitian :=
                (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
              rw [hSh.eq, ← pinv_conjTranspose, hSh.eq]
    _ = A.pinv * A := by convert sqrt_mul_pinv_eq_pinv_mul_self hA

end SapProjector

/-! ### 2. Approximate Nyström Projector and Preconditioned Spectral Constants -/

section NystromAndPrecond

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- Approximate Nyström sketch-and-project operator
`(eta : 𝕜) • (CFC.sqrt A * Sᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * S * CFC.sqrt A)` using regularized
preconditioner `shiftDiag P (rho : 𝕜) = P + (rho : 𝕜) • 1` and stepsize `eta`. -/
noncomputable def nystromProjector [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix n n 𝕜) (S : Matrix m n 𝕜) (P : Matrix m m 𝕜) (rho eta : ℝ) : Matrix n n 𝕜 :=
  (eta : 𝕜) • (CFC.sqrt A * Sᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * S * CFC.sqrt A)

/-- Definitional formula for `Matrix.nystromProjector`. -/
theorem nystromProjector_def [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix n n 𝕜) (S : Matrix m n 𝕜) (P : Matrix m m 𝕜) (rho eta : ℝ) :
    nystromProjector A S P rho eta =
      (eta : 𝕜) • (CFC.sqrt A * Sᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * S * CFC.sqrt A) := by rfl

/-- `nystromProjector A S P rho eta` is Hermitian whenever `P` is Hermitian. -/
theorem nystromProjector_isHermitian [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix n n 𝕜) (S : Matrix m n 𝕜) {P : Matrix m m 𝕜} (hP : P.IsHermitian)
    (rho eta : ℝ) :
    (nystromProjector A S P rho eta).IsHermitian := by
  have hQinv : ((shiftDiag P (rho : 𝕜))⁻¹).IsHermitian := (hP.shiftDiag_real rho).inv
  have hmid : (Sᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * S).IsHermitian := by
    simpa only [conjTranspose_conjTranspose] using
      isHermitian_mul_mul_conjTranspose Sᴴ hQinv
  have hsand : (CFC.sqrt A * (Sᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * S) * CFC.sqrt A).IsHermitian :=
    isHermitian_sqrt_mul_mul_sqrt A hmid
  rw [nystromProjector_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simpa only [Matrix.mul_assoc] using hsand.smul (IsSelfAdjoint.all eta)

/-- `nystromProjector A S P rho eta` is positive semidefinite whenever `P` is positive
semidefinite, `0 < rho`, and `0 ≤ eta`. -/
theorem nystromProjector_posSemidef [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix n n 𝕜) (S : Matrix m n 𝕜) {P : Matrix m m 𝕜} (hP : P.PosSemidef)
    {rho eta : ℝ} (hrho : 0 < rho) (heta : 0 ≤ eta) :
    (nystromProjector A S P rho eta).PosSemidef := by
  have hQinv : ((shiftDiag P (rho : 𝕜))⁻¹).PosSemidef := (hP.shiftDiag_posDef hrho).inv.posSemidef
  have hmid : (Sᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * S).PosSemidef := hQinv.conjTranspose_mul_mul_same S
  have hS_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hsand : (CFC.sqrt A * (Sᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * S) * CFC.sqrt A).PosSemidef := by
    simpa only [hS_herm.eq] using hmid.mul_mul_conjTranspose_same (CFC.sqrt A)
  rw [nystromProjector_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simpa only [Matrix.mul_assoc] using hsand.smul heta

/-- Preconditioned smoothness constant `λ_max(H^{1/2} (P + rho I)⁻¹ H^{1/2})`, defaulting to `0`
if `m` is empty or `P` is not Hermitian. -/
noncomputable def precondSmoothness [Fintype m] [DecidableEq m]
    (H P : Matrix m m 𝕜) (rho : ℝ) : ℝ :=
  @dite ℝ (Nonempty m ∧ P.IsHermitian) (Classical.propDecidable _)
    (fun h ↦ let _ := h.1
      (isHermitian_sqrt_mul_mul_sqrt H (h.2.shiftDiag_real rho).inv).maxEigenvalue)
    (fun _ ↦ 0)

/-- Definitional formula for `Matrix.precondSmoothness`. -/
theorem precondSmoothness_def [Fintype m] [DecidableEq m]
    (H P : Matrix m m 𝕜) (rho : ℝ) :
    precondSmoothness H P rho =
      @dite ℝ (Nonempty m ∧ P.IsHermitian) (Classical.propDecidable _)
        (fun h ↦ let _ := h.1
          (isHermitian_sqrt_mul_mul_sqrt H (h.2.shiftDiag_real rho).inv).maxEigenvalue)
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `Matrix.precondSmoothness` on a nonempty index type when `P` is Hermitian. -/
theorem precondSmoothness_eq [Fintype m] [DecidableEq m] [Nonempty m]
    (H : Matrix m m 𝕜) {P : Matrix m m 𝕜} (hP : P.IsHermitian) (rho : ℝ) :
    precondSmoothness H P rho =
      (isHermitian_sqrt_mul_mul_sqrt H (hP.shiftDiag_real rho).inv).maxEigenvalue := by
  rw [precondSmoothness_def, dite_eq_left ⟨‹_›, hP⟩]

/-- `precondSmoothness H P rho` is nonnegative when `H` and `P` are positive semidefinite and
`0 < rho`. -/
theorem precondSmoothness_nonneg [Fintype m] [DecidableEq m]
    (H : Matrix m m 𝕜) {P : Matrix m m 𝕜} (hP : P.PosSemidef) {rho : ℝ} (hrho : 0 < rho) :
    0 ≤ precondSmoothness H P rho := by
  by_cases hm : Nonempty m
  · rw [precondSmoothness_eq H hP.isHermitian rho]
    have hQinv : ((shiftDiag P (rho : 𝕜))⁻¹).PosSemidef :=
      (hP.shiftDiag_posDef hrho).inv.posSemidef
    have hSh : (CFC.sqrt H).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
    have hsand : (CFC.sqrt H * (shiftDiag P (rho : 𝕜))⁻¹ * CFC.sqrt H).PosSemidef := by
      simpa only [hSh.eq] using hQinv.mul_mul_conjTranspose_same (CFC.sqrt H)
    exact (hsand.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hsand).trans
      hsand.isHermitian.minEigenvalue_le_maxEigenvalue
  · rw [precondSmoothness_def, dite_eq_right (fun h ↦ hm h.1)]

/-- `precondSmoothness H P rho` is strictly positive on a nonempty index type when `H.PosDef`,
`P.PosSemidef`, and `0 < rho`. -/
theorem precondSmoothness_pos [Fintype m] [DecidableEq m] [Nonempty m]
    {H P : Matrix m m 𝕜} (hH : H.PosDef) (hP : P.PosSemidef) {rho : ℝ} (hrho : 0 < rho) :
    0 < precondSmoothness H P rho := by
  rw [precondSmoothness_eq H hP.isHermitian rho]
  have hpd := hH.sqrt_mul_mul_sqrt_posDef (hP.shiftDiag_posDef hrho).inv
  exact hpd.minEigenvalue_pos.trans_le
    (isHermitian_sqrt_mul_mul_sqrt H
      (hP.isHermitian.shiftDiag_real rho).inv).minEigenvalue_le_maxEigenvalue

/-- Equivalent commutative spectral form
`precondSmoothness H P rho = λ_max((P + rho I)^{-1/2} H (P + rho I)^{-1/2})`. -/
theorem precondSmoothness_eq_alg_form [Fintype m] [DecidableEq m] [Nonempty m]
    {H P : Matrix m m 𝕜} (hH : H.PosSemidef) (hP : P.PosSemidef) {rho : ℝ} (hrho : 0 < rho) :
    precondSmoothness H P rho =
      (isHermitian_sqrt_mul_mul_sqrt (shiftDiag P (rho : 𝕜))⁻¹ hH.isHermitian).maxEigenvalue := by
  rw [precondSmoothness_eq H hP.isHermitian rho]
  exact hH.maxEigenvalue_sqrt_mul_mul_sqrt_comm (hP.shiftDiag_posDef hrho).inv.posSemidef

/-- Preconditioned minimum eigenvalue `λ_min(H^{1/2} (P + rho I)⁻¹ H^{1/2})`, defaulting to `0`
if `m` is empty or `P` is not Hermitian. -/
noncomputable def precondMinEig [Fintype m] [DecidableEq m]
    (H P : Matrix m m 𝕜) (rho : ℝ) : ℝ :=
  @dite ℝ (Nonempty m ∧ P.IsHermitian) (Classical.propDecidable _)
    (fun h ↦ let _ := h.1
      (isHermitian_sqrt_mul_mul_sqrt H (h.2.shiftDiag_real rho).inv).minEigenvalue)
    (fun _ ↦ 0)

/-- Definitional formula for `Matrix.precondMinEig`. -/
theorem precondMinEig_def [Fintype m] [DecidableEq m]
    (H P : Matrix m m 𝕜) (rho : ℝ) :
    precondMinEig H P rho =
      @dite ℝ (Nonempty m ∧ P.IsHermitian) (Classical.propDecidable _)
        (fun h ↦ let _ := h.1
          (isHermitian_sqrt_mul_mul_sqrt H (h.2.shiftDiag_real rho).inv).minEigenvalue)
        (fun _ ↦ 0) := by rfl

/-- Evaluation of `Matrix.precondMinEig` on a nonempty index type when `P` is Hermitian. -/
theorem precondMinEig_eq [Fintype m] [DecidableEq m] [Nonempty m]
    (H : Matrix m m 𝕜) {P : Matrix m m 𝕜} (hP : P.IsHermitian) (rho : ℝ) :
    precondMinEig H P rho =
      (isHermitian_sqrt_mul_mul_sqrt H (hP.shiftDiag_real rho).inv).minEigenvalue := by
  rw [precondMinEig_def, dite_eq_left ⟨‹_›, hP⟩]

/-- `precondMinEig H P rho` is nonnegative when `H` and `P` are positive semidefinite and
`0 < rho`. -/
theorem precondMinEig_nonneg [Fintype m] [DecidableEq m]
    (H : Matrix m m 𝕜) {P : Matrix m m 𝕜} (hP : P.PosSemidef) {rho : ℝ} (hrho : 0 < rho) :
    0 ≤ precondMinEig H P rho := by
  by_cases hm : Nonempty m
  · rw [precondMinEig_eq H hP.isHermitian rho]
    have hQinv : ((shiftDiag P (rho : 𝕜))⁻¹).PosSemidef :=
      (hP.shiftDiag_posDef hrho).inv.posSemidef
    have hSh : (CFC.sqrt H).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
    have hsand : (CFC.sqrt H * (shiftDiag P (rho : 𝕜))⁻¹ * CFC.sqrt H).PosSemidef := by
      simpa only [hSh.eq] using hQinv.mul_mul_conjTranspose_same (CFC.sqrt H)
    exact hsand.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hsand
  · rw [precondMinEig_def, dite_eq_right (fun h ↦ hm h.1)]

/-- `precondMinEig H P rho` is strictly positive on a nonempty index type when `H.PosDef`,
`P.PosSemidef`, and `0 < rho`. -/
theorem precondMinEig_pos [Fintype m] [DecidableEq m] [Nonempty m]
    {H P : Matrix m m 𝕜} (hH : H.PosDef) (hP : P.PosSemidef) {rho : ℝ} (hrho : 0 < rho) :
    0 < precondMinEig H P rho := by
  rw [precondMinEig_eq H hP.isHermitian rho]
  exact (hH.sqrt_mul_mul_sqrt_posDef (hP.shiftDiag_posDef hrho).inv).minEigenvalue_pos

/-- Equivalent commutative spectral form
`precondMinEig H P rho = λ_min((P + rho I)^{-1/2} H (P + rho I)^{-1/2})`. -/
theorem precondMinEig_eq_alg_form [Fintype m] [DecidableEq m] [Nonempty m]
    {H P : Matrix m m 𝕜} (hH : H.PosSemidef) (hP : P.PosSemidef) {rho : ℝ} (hrho : 0 < rho) :
    precondMinEig H P rho =
      (isHermitian_sqrt_mul_mul_sqrt (shiftDiag P (rho : 𝕜))⁻¹ hH.isHermitian).minEigenvalue := by
  rw [precondMinEig_eq H hP.isHermitian rho, IsHermitian.minEigenvalue_def,
    IsHermitian.minEigenvalue_def,
    hH.eigenvaluesInc_sqrt_mul_mul_sqrt_eq (hP.shiftDiag_posDef hrho).inv.posSemidef]

/-- The preconditioned minimum eigenvalue is always at most the preconditioned smoothness. -/
theorem precondMinEig_le_precondSmoothness [Fintype m] [DecidableEq m]
    (H P : Matrix m m 𝕜) (rho : ℝ) :
    precondMinEig H P rho ≤ precondSmoothness H P rho := by
  by_cases h : Nonempty m ∧ P.IsHermitian
  · have := h.1
    rw [precondMinEig_eq H h.2 rho, precondSmoothness_eq H h.2 rho]
    exact (isHermitian_sqrt_mul_mul_sqrt H
      (h.2.shiftDiag_real rho).inv).minEigenvalue_le_maxEigenvalue
  · rw [precondMinEig_def, precondSmoothness_def, dite_eq_right h, dite_eq_right h]

end NystromAndPrecond

/-! ### 3. Main Approximation Sandwich and Loewner Preconditioning Bounds -/

section LoewnerSandwich

variable {𝕜 m n : Type*} [RCLike 𝕜]

private lemma inv_sqrt_mul_sqrt_mul_inv_sqrt [Fintype m] [DecidableEq m]
    {H : Matrix m m 𝕜} (hH : H.PosDef) (B : Matrix m m 𝕜) :
    (CFC.sqrt H)⁻¹ * (CFC.sqrt H * B * CFC.sqrt H) * (CFC.sqrt H)⁻¹ = B := by
  have hunit : IsUnit (CFC.sqrt H) := hH.isStrictlyPositive.isUnit_cfcSqrt H
  have hdet : IsUnit (CFC.sqrt H).det := (isUnit_iff_isUnit_det _).mp hunit
  calc (CFC.sqrt H)⁻¹ * (CFC.sqrt H * B * CFC.sqrt H) * (CFC.sqrt H)⁻¹
      = ((CFC.sqrt H)⁻¹ * CFC.sqrt H) * B * (CFC.sqrt H * (CFC.sqrt H)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = B := by rw [nonsing_inv_mul _ hdet, mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_one]

private lemma inv_sqrt_mul_inv_sqrt_eq_inv [Fintype m] [DecidableEq m]
    {H : Matrix m m 𝕜} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹ = H⁻¹ := by
  have hunit : IsUnit (CFC.sqrt H) := hH.isStrictlyPositive.isUnit_cfcSqrt H
  have hdet : IsUnit (CFC.sqrt H).det := (isUnit_iff_isUnit_det _).mp hunit
  have hsq : CFC.sqrt H * CFC.sqrt H = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  symm
  refine inv_eq_right_inv ?_
  calc H * ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹)
      = (CFC.sqrt H * CFC.sqrt H) * ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) := by
          nth_rewrite 1 [← hsq]; rfl
    _ = CFC.sqrt H * ((CFC.sqrt H * (CFC.sqrt H)⁻¹) * (CFC.sqrt H)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          have h1 : CFC.sqrt H * (CFC.sqrt H)⁻¹ = 1 := mul_nonsing_inv _ hdet
          rw [h1, Matrix.one_mul, h1]

private lemma precond_inv_loewner_sandwich [Fintype m] [DecidableEq m] [Nonempty m]
    {H P : Matrix m m 𝕜} (hH : H.PosDef) (hP : P.IsHermitian) (rho : ℝ) :
    precondMinEig H P rho • H⁻¹ ≤ (shiftDiag P (rho : 𝕜))⁻¹ ∧
      (shiftDiag P (rho : 𝕜))⁻¹ ≤ precondSmoothness H P rho • H⁻¹ := by
  let Qinv := (shiftDiag P (rho : 𝕜))⁻¹
  have hQinv : Qinv.IsHermitian := (hP.shiftDiag_real rho).inv
  let M := CFC.sqrt H * Qinv * CFC.sqrt H
  have hM : M.IsHermitian := isHermitian_sqrt_mul_mul_sqrt H hQinv
  have hlow_M : hM.minEigenvalue • (1 : Matrix m m 𝕜) ≤ M :=
    (hM.smul_one_le_iff_le_re_inner hM.minEigenvalue).mpr hM.minEigenvalue_mul_norm_sq_le_re_inner
  have hup_M : M ≤ hM.maxEigenvalue • (1 : Matrix m m 𝕜) :=
    (hM.le_smul_one_iff_re_inner_le hM.maxEigenvalue).mpr hM.re_inner_le_maxEigenvalue_mul_norm_sq
  have hS_herm : (CFC.sqrt H).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hSinv_herm : (CFC.sqrt H)⁻¹.IsHermitian := hS_herm.inv
  have hleft_conj : (CFC.sqrt H)⁻¹ᴴ * (hM.minEigenvalue • (1 : Matrix m m 𝕜)) * (CFC.sqrt H)⁻¹ =
      precondMinEig H P rho • H⁻¹ := by
    rw [hSinv_herm.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      inv_sqrt_mul_inv_sqrt_eq_inv hH, precondMinEig_eq H hP rho]
  have hmid_conj : (CFC.sqrt H)⁻¹ᴴ * M * (CFC.sqrt H)⁻¹ = Qinv := by
    rw [hSinv_herm.eq]
    exact inv_sqrt_mul_sqrt_mul_inv_sqrt hH Qinv
  have hright_conj : (CFC.sqrt H)⁻¹ᴴ * (hM.maxEigenvalue • (1 : Matrix m m 𝕜)) * (CFC.sqrt H)⁻¹ =
      precondSmoothness H P rho • H⁻¹ := by
    rw [hSinv_herm.eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      inv_sqrt_mul_inv_sqrt_eq_inv hH, precondSmoothness_eq H hP rho]
  refine ⟨?_, ?_⟩
  · simpa only [hleft_conj, hmid_conj] using
      conjTranspose_mul_le_conjTranspose_mul hlow_M (CFC.sqrt H)⁻¹
  · simpa only [hmid_conj, hright_conj] using
      conjTranspose_mul_le_conjTranspose_mul hup_M (CFC.sqrt H)⁻¹

private lemma loewner_smul_real {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix n n 𝕜} (hAB : A ≤ B) : c • A ≤ c • B := by
  rw [Matrix.le_iff] at hAB ⊢
  rw [← smul_sub]
  exact hAB.smul hc

/-- **Lower Nyström Loewner sandwich**: if `A.PosSemidef`, `P.IsHermitian`,
`(S * A * Sᴴ).PosDef`, and `0 ≤ eta`, then
`(eta * precondMinEig (S * A * Sᴴ) P rho) • sapProjector A S ≤ nystromProjector A S P rho eta`. -/
theorem smul_sapProjector_le_nystromProjector [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (S : Matrix m n 𝕜) {P : Matrix m m 𝕜}
    (hP : P.IsHermitian) (rho : ℝ) {eta : ℝ} (heta : 0 ≤ eta)
    (hH : (S * A * Sᴴ).PosDef) :
    (eta * precondMinEig (S * A * Sᴴ) P rho) • sapProjector A S ≤
      nystromProjector A S P rho eta := by
  by_cases hm : Nonempty m
  · let H := S * A * Sᴴ
    let R := S * CFC.sqrt A
    have hlow := (precond_inv_loewner_sandwich hH hP rho).1
    have hconj := conjTranspose_mul_le_conjTranspose_mul hlow R
    have hR_conj : Rᴴ = CFC.sqrt A * Sᴴ := by
      have hSh : (CFC.sqrt A).IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
      rw [conjTranspose_mul, hSh.eq]
    have hRR : R * Rᴴ = H := by
      calc R * Rᴴ = (S * CFC.sqrt A) * (CFC.sqrt A * Sᴴ) := by rw [hR_conj]
        _ = S * (CFC.sqrt A * CFC.sqrt A) * Sᴴ := by simp only [Matrix.mul_assoc]
        _ = S * A * Sᴴ := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
    have hLHS : Rᴴ * (precondMinEig H P rho • H⁻¹) * R =
        precondMinEig H P rho • sapProjector A S := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [← Matrix.IsUnit.pinv_eq_inv hH.isUnit, show S * A * Sᴴ = R * Rᴴ from hRR.symm,
        ← sapProjector_eq_conjTranspose_mul_pinv hA S]
    have hRHS : Rᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * R =
        CFC.sqrt A * Sᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * S * CFC.sqrt A := by
      rw [hR_conj]; simp only [R, Matrix.mul_assoc]
    rw [hLHS, hRHS] at hconj
    have hscaled := loewner_smul_real heta hconj
    rw [smul_smul] at hscaled
    simpa only [nystromProjector_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hscaled
  · have := not_nonempty_iff.mp hm
    have hS0 : S = 0 := Subsingleton.elim S 0
    simp [hS0, nystromProjector_def]

/-- **Upper Nyström Loewner sandwich**: if `A.PosSemidef`, `P.IsHermitian`,
`(S * A * Sᴴ).PosDef`, and `0 ≤ eta`, then
`nystromProjector A S P rho eta ≤ (eta * precondSmoothness (S * A * Sᴴ) P rho) • sapProjector A S`.
-/
theorem nystromProjector_le_smul_sapProjector [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (S : Matrix m n 𝕜) {P : Matrix m m 𝕜}
    (hP : P.IsHermitian) (rho : ℝ) {eta : ℝ} (heta : 0 ≤ eta)
    (hH : (S * A * Sᴴ).PosDef) :
    nystromProjector A S P rho eta ≤
      (eta * precondSmoothness (S * A * Sᴴ) P rho) • sapProjector A S := by
  by_cases hm : Nonempty m
  · let H := S * A * Sᴴ
    let R := S * CFC.sqrt A
    have hup := (precond_inv_loewner_sandwich hH hP rho).2
    have hconj := conjTranspose_mul_le_conjTranspose_mul hup R
    have hR_conj : Rᴴ = CFC.sqrt A * Sᴴ := by
      have hSh : (CFC.sqrt A).IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
      rw [conjTranspose_mul, hSh.eq]
    have hRR : R * Rᴴ = H := by
      calc R * Rᴴ = (S * CFC.sqrt A) * (CFC.sqrt A * Sᴴ) := by rw [hR_conj]
        _ = S * (CFC.sqrt A * CFC.sqrt A) * Sᴴ := by simp only [Matrix.mul_assoc]
        _ = S * A * Sᴴ := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
    have hLHS : Rᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * R =
        CFC.sqrt A * Sᴴ * (shiftDiag P (rho : 𝕜))⁻¹ * S * CFC.sqrt A := by
      rw [hR_conj]; simp only [R, Matrix.mul_assoc]
    have hRHS : Rᴴ * (precondSmoothness H P rho • H⁻¹) * R =
        precondSmoothness H P rho • sapProjector A S := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [← Matrix.IsUnit.pinv_eq_inv hH.isUnit, show S * A * Sᴴ = R * Rᴴ from hRR.symm,
        ← sapProjector_eq_conjTranspose_mul_pinv hA S]
    rw [hLHS, hRHS] at hconj
    have hscaled := loewner_smul_real heta hconj
    rw [smul_smul] at hscaled
    simpa only [nystromProjector_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)] using hscaled
  · have := not_nonempty_iff.mp hm
    have hS0 : S = 0 := Subsingleton.elim S 0
    simp [hS0, nystromProjector_def]

/-- **Stepsize-controlled Nyström domination**: when `0 ≤ eta` and
`eta * precondSmoothness (S * A * Sᴴ) P rho ≤ 1`,
`nystromProjector A S P rho eta ≤ sapProjector A S`. -/
theorem nystromProjector_le_sapProjector [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) (S : Matrix m n 𝕜) {P : Matrix m m 𝕜}
    (hP : P.IsHermitian) (rho : ℝ) {eta : ℝ} (heta : 0 ≤ eta) (hH : (S * A * Sᴴ).PosDef)
    (hL : eta * precondSmoothness (S * A * Sᴴ) P rho ≤ 1) :
    nystromProjector A S P rho eta ≤ sapProjector A S := by
  refine (nystromProjector_le_smul_sapProjector hA S hP rho heta hH).trans ?_
  rw [Matrix.le_iff, show sapProjector A S -
      (eta * precondSmoothness (S * A * Sᴴ) P rho) • sapProjector A S =
      (1 - eta * precondSmoothness (S * A * Sᴴ) P rho) • sapProjector A S by
    rw [sub_smul, one_smul]]
  exact (sapProjector_posSemidef hA S).smul (sub_nonneg.mpr hL)

/-- Under the stepsize bound `eta * precondSmoothness (S * A * Sᴴ) P rho ≤ 1`,
`nystromProjector A S P rho eta ≤ 1`. -/
theorem nystromProjector_le_one [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (S : Matrix m n 𝕜) {P : Matrix m m 𝕜}
    (hP : P.IsHermitian) (rho : ℝ) {eta : ℝ} (heta : 0 ≤ eta) (hH : (S * A * Sᴴ).PosDef)
    (hL : eta * precondSmoothness (S * A * Sᴴ) P rho ≤ 1) :
    nystromProjector A S P rho eta ≤ 1 :=
  (nystromProjector_le_sapProjector hA S hP rho heta hH hL).trans (sapProjector_le_one hA S)

private lemma sqrt_inv_mul_self_mul_sqrt_inv [Fintype m] [DecidableEq m]
    {Q : Matrix m m 𝕜} (hQ : Q.PosDef) :
    CFC.sqrt Q⁻¹ * Q * CFC.sqrt Q⁻¹ = 1 := by
  have hQinv : Q⁻¹.PosDef := hQ.inv
  have hsq : CFC.sqrt Q⁻¹ * CFC.sqrt Q⁻¹ = Q⁻¹ := CFC.sqrt_mul_sqrt_self Q⁻¹ hQinv.posSemidef.nonneg
  have hunit : IsUnit (CFC.sqrt Q⁻¹) := hQinv.isStrictlyPositive.isUnit_cfcSqrt Q⁻¹
  have hdet : IsUnit (CFC.sqrt Q⁻¹).det := (isUnit_iff_isUnit_det _).mp hunit
  have hinv_inv : (Q⁻¹)⁻¹ = Q := by
    let _ := hQ.isUnit.invertible
    exact inv_inv_of_invertible Q
  have hQeq : Q = (CFC.sqrt Q⁻¹)⁻¹ * (CFC.sqrt Q⁻¹)⁻¹ := by
    conv_lhs => rw [← hinv_inv, ← hsq, Matrix.mul_inv_rev]
  calc CFC.sqrt Q⁻¹ * Q * CFC.sqrt Q⁻¹
      = CFC.sqrt Q⁻¹ * ((CFC.sqrt Q⁻¹)⁻¹ * (CFC.sqrt Q⁻¹)⁻¹) * CFC.sqrt Q⁻¹ := by
          conv_lhs => lhs; rhs; rw [hQeq]
    _ = (CFC.sqrt Q⁻¹ * (CFC.sqrt Q⁻¹)⁻¹) * ((CFC.sqrt Q⁻¹)⁻¹ * CFC.sqrt Q⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv _ hdet, nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- **Loewner upper bound for `precondSmoothness`**: if `H.PosSemidef`,
`(shiftDiag P (rho : 𝕜)).PosDef`, and `H ≤ c₂ • shiftDiag P (rho : 𝕜)`, then
`precondSmoothness H P rho ≤ c₂`. -/
theorem precondSmoothness_le_of_loewner [Fintype m] [DecidableEq m] [Nonempty m]
    {H P : Matrix m m 𝕜} {rho c₂ : ℝ} (hH : H.PosSemidef)
    (hQ : (shiftDiag P (rho : 𝕜)).PosDef) (hle : H ≤ c₂ • shiftDiag P (rho : 𝕜)) :
    precondSmoothness H P rho ≤ c₂ := by
  let Q := shiftDiag P (rho : 𝕜)
  have hP : P.IsHermitian := by
    have hsub : P = Q - (rho : 𝕜) • (1 : Matrix m m 𝕜) := by
      rw [show Q = P + (rho : 𝕜) • (1 : Matrix m m 𝕜) from shiftDiag_def P (rho : 𝕜),
        add_sub_cancel_right]
    rw [hsub, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hQ.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all rho))
  rw [precondSmoothness_eq H hP rho,
    hH.maxEigenvalue_sqrt_mul_mul_sqrt_comm hQ.inv.posSemidef]
  have hS_herm : (CFC.sqrt Q⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q⁻¹)).isHermitian
  have hconj := conjTranspose_mul_le_conjTranspose_mul hle (CFC.sqrt Q⁻¹)
  have h_id : CFC.sqrt Q⁻¹ * shiftDiag P (rho : 𝕜) * CFC.sqrt Q⁻¹ = 1 :=
    sqrt_inv_mul_self_mul_sqrt_inv hQ
  have hconj' : CFC.sqrt Q⁻¹ * H * CFC.sqrt Q⁻¹ ≤ c₂ • (1 : Matrix m m 𝕜) := by
    simpa only [hS_herm.eq, Matrix.mul_smul, Matrix.smul_mul, h_id] using hconj
  let M := CFC.sqrt Q⁻¹ * H * CFC.sqrt Q⁻¹
  have hM : M.IsHermitian := isHermitian_sqrt_mul_mul_sqrt Q⁻¹ hH.isHermitian
  obtain ⟨i, hi⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : EuclideanSpace 𝕜 m := hM.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
  have hv_eig : M.toEuclideanLin v = (hM.maxEigenvalue : 𝕜) • v :=
    WithLp.ofLp_injective 2 (by
      change M *ᵥ v.ofLp = (hM.maxEigenvalue : 𝕜) • v.ofLp
      rw [hM.mulVec_eigenvectorBasis i, hi, RCLike.real_smul_eq_coe_smul (K := 𝕜)])
  have hquad := (hM.le_smul_one_iff_re_inner_le c₂).mp hconj' v
  rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm] at hquad
  simpa using hquad

/-- **Loewner lower bound for `precondMinEig`**: if `H.PosSemidef`,
`(shiftDiag P (rho : 𝕜)).PosDef`, and `c₁ • shiftDiag P (rho : 𝕜) ≤ H`, then
`c₁ ≤ precondMinEig H P rho`. -/
theorem le_precondMinEig_of_loewner [Fintype m] [DecidableEq m] [Nonempty m]
    {H P : Matrix m m 𝕜} {rho c₁ : ℝ} (hH : H.PosSemidef)
    (hQ : (shiftDiag P (rho : 𝕜)).PosDef) (hle : c₁ • shiftDiag P (rho : 𝕜) ≤ H) :
    c₁ ≤ precondMinEig H P rho := by
  let Q := shiftDiag P (rho : 𝕜)
  have hP : P.IsHermitian := by
    have hsub : P = Q - (rho : 𝕜) • (1 : Matrix m m 𝕜) := by
      rw [show Q = P + (rho : 𝕜) • (1 : Matrix m m 𝕜) from shiftDiag_def P (rho : 𝕜),
        add_sub_cancel_right]
    rw [hsub, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hQ.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all rho))
  rw [precondMinEig_eq H hP rho, IsHermitian.minEigenvalue_def,
    hH.eigenvaluesInc_sqrt_mul_mul_sqrt_eq hQ.inv.posSemidef, ← IsHermitian.minEigenvalue_def]
  have hS_herm : (CFC.sqrt Q⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q⁻¹)).isHermitian
  have hconj := conjTranspose_mul_le_conjTranspose_mul hle (CFC.sqrt Q⁻¹)
  have h_id : CFC.sqrt Q⁻¹ * shiftDiag P (rho : 𝕜) * CFC.sqrt Q⁻¹ = 1 :=
    sqrt_inv_mul_self_mul_sqrt_inv hQ
  have hconj' : c₁ • (1 : Matrix m m 𝕜) ≤ CFC.sqrt Q⁻¹ * H * CFC.sqrt Q⁻¹ := by
    simpa only [hS_herm.eq, Matrix.mul_smul, Matrix.smul_mul, h_id] using hconj
  let M := CFC.sqrt Q⁻¹ * H * CFC.sqrt Q⁻¹
  have hM : M.IsHermitian := isHermitian_sqrt_mul_mul_sqrt Q⁻¹ hH.isHermitian
  obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
  let v : EuclideanSpace 𝕜 m := hM.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.norm_eq_one i
  have hv_eig : M.toEuclideanLin v = (hM.minEigenvalue : 𝕜) • v :=
    WithLp.ofLp_injective 2 (by
      change M *ᵥ v.ofLp = (hM.minEigenvalue : 𝕜) • v.ofLp
      rw [hM.mulVec_eigenvectorBasis i, hi, RCLike.real_smul_eq_coe_smul (K := 𝕜)])
  have hquad := (hM.smul_one_le_iff_le_re_inner c₁).mp hconj' v
  rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm] at hquad
  simpa using hquad

end LoewnerSandwich

/-! ### 4. Woodbury Formulas for Low-Rank Diagonalized Shifts -/

section DiagonalWoodbury

variable {𝕜 m r : Type*} [RCLike 𝕜] [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]

private lemma mul_diag_conj_mul_one_sub {U : Matrix m r 𝕜} (hU : Uᴴ * U = 1)
    (D : Matrix r r 𝕜) :
    (U * D * Uᴴ) * (1 - U * Uᴴ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one]
  conv_lhs => rhs; rw [Matrix.mul_assoc (U * D), ← Matrix.mul_assoc Uᴴ U Uᴴ, hU, Matrix.one_mul]
  exact sub_self _

private lemma one_sub_mul_diag_conj {U : Matrix m r 𝕜} (hU : Uᴴ * U = 1)
    (D : Matrix r r 𝕜) :
    (1 - U * Uᴴ) * (U * D * Uᴴ) = 0 := by
  have h : (U * Uᴴ) * (U * D * Uᴴ) = U * D * Uᴴ := by
    calc (U * Uᴴ) * (U * D * Uᴴ)
        = U * ((Uᴴ * U) * (D * Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = U * D * Uᴴ := by rw [hU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.one_mul, h, sub_self]

omit [DecidableEq m] in
private lemma mul_diag_conj_mul_diag_conj {U : Matrix m r 𝕜} (hU : Uᴴ * U = 1)
    (D₁ D₂ : Matrix r r 𝕜) :
    (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ) = U * (D₁ * D₂) * Uᴴ := by
  calc (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ)
      = U * D₁ * (Uᴴ * U) * D₂ * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D₁ * D₂) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma one_sub_conj_idem {U : Matrix m r 𝕜} (hU : Uᴴ * U = 1) :
    (1 - U * Uᴴ) * (1 - U * Uᴴ) = 1 - U * Uᴴ := by
  have h1 : (1 - U * Uᴴ) * (U * (1 : Matrix r r 𝕜) * Uᴴ) = 0 :=
    one_sub_mul_diag_conj hU 1
  rw [Matrix.mul_one] at h1
  calc (1 - U * Uᴴ) * (1 - U * Uᴴ)
      = (1 - U * Uᴴ) - (1 - U * Uᴴ) * (U * Uᴴ) := by rw [Matrix.mul_sub, Matrix.mul_one]
    _ = 1 - U * Uᴴ := by rw [h1, sub_zero]

/-- **Woodbury inverse formula for orthonormal low-rank diagonalized shifts**:
if `Uᴴ * U = 1`, `0 < rho`, and `∀ i, 0 ≤ d i`, then
`(U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ + (rho : 𝕜) • 1)⁻¹ =`
`U * diagonal (fun i ↦ ((d i + rho)⁻¹ : 𝕜)) * Uᴴ + (rho⁻¹ : 𝕜) • (1 - U * Uᴴ)`. -/
theorem diag_shift_inv_woodbury (U : Matrix m r 𝕜) (hU : Uᴴ * U = 1) (d : r → ℝ) {rho : ℝ}
    (hrho : 0 < rho) (hd : ∀ i, 0 ≤ d i) :
    (U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ + (rho : 𝕜) • 1)⁻¹ =
      U * diagonal (fun i ↦ ((d i + rho)⁻¹ : 𝕜)) * Uᴴ + (rho⁻¹ : 𝕜) • (1 - U * Uᴴ) := by
  let D : Matrix r r 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  let E : Matrix r r 𝕜 := diagonal fun i ↦ ((d i + rho)⁻¹ : 𝕜)
  refine inv_eq_right_inv ?_
  have h1 : (U * D * Uᴴ) * (U * E * Uᴴ) = U * (D * E) * Uᴴ :=
    mul_diag_conj_mul_diag_conj hU D E
  have h2 : (U * D * Uᴴ) * ((rho⁻¹ : 𝕜) • (1 - U * Uᴴ)) = 0 := by
    rw [Matrix.mul_smul, mul_diag_conj_mul_one_sub hU D, smul_zero]
  have h3 : ((rho : 𝕜) • (1 : Matrix m m 𝕜)) * (U * E * Uᴴ) = U * ((rho : 𝕜) • E) * Uᴴ := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h4 : ((rho : 𝕜) • (1 : Matrix m m 𝕜)) * ((rho⁻¹ : 𝕜) • (1 - U * Uᴴ)) = 1 - U * Uᴴ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, mul_inv_cancel₀ hrho.ne', RCLike.ofReal_one,
      one_smul]
  have hDE : D * E + (rho : 𝕜) • E = 1 := by
    rw [← diagonal_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hsum_pos : 0 < d i + rho := add_pos_of_nonneg_of_pos (hd i) hrho
      simp only [D, E, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_mul_diagonal,
        diagonal_apply_eq, ← RCLike.ofReal_add, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
      rw [← add_mul, mul_inv_cancel₀ hsum_pos.ne', RCLike.ofReal_one]
    · simp [D, E, hij]
  calc (U * D * Uᴴ + (rho : 𝕜) • 1) * (U * E * Uᴴ + (rho⁻¹ : 𝕜) • (1 - U * Uᴴ))
      = (U * D * Uᴴ) * (U * E * Uᴴ) + (U * D * Uᴴ) * ((rho⁻¹ : 𝕜) • (1 - U * Uᴴ)) +
          (((rho : 𝕜) • 1) * (U * E * Uᴴ) + ((rho : 𝕜) • 1) * ((rho⁻¹ : 𝕜) • (1 - U * Uᴴ))) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    _ = U * (D * E) * Uᴴ + U * ((rho : 𝕜) • E) * Uᴴ + (1 - U * Uᴴ) := by
          rw [h1, h2, h3, h4, add_zero, add_assoc]
    _ = U * (D * E + (rho : 𝕜) • E) * Uᴴ + (1 - U * Uᴴ) := by
          rw [← Matrix.add_mul (U * (D * E)) (U * ((rho : 𝕜) • E)) Uᴴ, ← Matrix.mul_add U]
    _ = 1 := by rw [hDE, Matrix.mul_one, add_sub_cancel]

/-- **Inverse square-root square verification for orthonormal low-rank diagonalized shifts**:
for `Uᴴ * U = 1`, `0 < rho`, and `∀ i, 0 ≤ d i`, the matrix
`W := U * diagonal (fun i ↦ ((Real.sqrt (d i + rho))⁻¹ : 𝕜)) * Uᴴ +`
`((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)`
is Hermitian, positive definite, and satisfies `W * W = (M + (rho : 𝕜) • 1)⁻¹`. -/
theorem diag_shift_inv_sqrt_woodbury_sq (U : Matrix m r 𝕜) (hU : Uᴴ * U = 1) (d : r → ℝ)
    {rho : ℝ} (hrho : 0 < rho) (hd : ∀ i, 0 ≤ d i) :
    let M : Matrix m m 𝕜 := U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ
    let W : Matrix m m 𝕜 :=
      U * diagonal (fun i ↦ ((Real.sqrt (d i + rho))⁻¹ : 𝕜)) * Uᴴ +
        ((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)
    W.IsHermitian ∧ W.PosDef ∧ W * W = (M + (rho : 𝕜) • 1)⁻¹ := by
  intro M W
  let Ds : Matrix r r 𝕜 := diagonal fun i ↦ ((Real.sqrt (d i + rho))⁻¹ : 𝕜)
  have hDs_herm : Ds.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Ds]
    · simp [Ds, hij, Ne.symm hij]
  have hQ_proj : IsStarProjection (1 - U * Uᴴ) := by
    refine ⟨one_sub_conj_idem hU, (isHermitian_one.sub (isHermitian_mul_conjTranspose_self U)).eq⟩
  have hW_herm : W.IsHermitian := by
    have h1 : (U * Ds * Uᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose U hDs_herm
    have h2 : (((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)).IsHermitian := by
      rw [← RCLike.ofReal_inv, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact (isHermitian_one.sub (isHermitian_mul_conjTranspose_self U)).smul
        (IsSelfAdjoint.all (Real.sqrt rho)⁻¹)
    exact h1.add h2
  have hWW : W * W = (M + (rho : 𝕜) • 1)⁻¹ := by
    have hDs_sq : Ds * Ds = diagonal fun i ↦ ((d i + rho)⁻¹ : 𝕜) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Ds, diagonal_mul_diagonal, diagonal_apply_eq, ← RCLike.ofReal_add,
          ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
        rw [← mul_inv, Real.mul_self_sqrt (add_nonneg (hd i) hrho.le)]
      · simp [Ds, hij]
    have h12 : (U * Ds * Uᴴ) * (((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)) = 0 := by
      rw [Matrix.mul_smul, mul_diag_conj_mul_one_sub hU Ds, smul_zero]
    have h21 : (((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)) * (U * Ds * Uᴴ) = 0 := by
      rw [Matrix.smul_mul, one_sub_mul_diag_conj hU Ds, smul_zero]
    have h22 : (((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)) *
        (((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)) = (rho⁻¹ : 𝕜) • (1 - U * Uᴴ) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_sub_conj_idem hU,
        ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hrho.le,
        RCLike.ofReal_inv]
    calc W * W = (U * Ds * Uᴴ) * (U * Ds * Uᴴ) +
          (U * Ds * Uᴴ) * (((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)) +
          (((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)) * (U * Ds * Uᴴ) +
          (((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)) *
            (((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
      _ = U * diagonal (fun i ↦ ((d i + rho)⁻¹ : 𝕜)) * Uᴴ + (rho⁻¹ : 𝕜) • (1 - U * Uᴴ) := by
            rw [mul_diag_conj_mul_diag_conj hU Ds Ds, hDs_sq, h12, h21, h22, add_zero, add_zero]
      _ = (M + (rho : 𝕜) • 1)⁻¹ := (diag_shift_inv_woodbury U hU d hrho hd).symm
  have hM_pd : (M + (rho : 𝕜) • 1).PosDef := by
    have hD_psd : (diagonal fun i ↦ (d i : 𝕜)).PosSemidef :=
      PosSemidef.diagonal fun i ↦ ofReal_nonneg_rclike (hd i)
    simpa only [shiftDiag_def] using (hD_psd.mul_mul_conjTranspose_same U).shiftDiag_posDef hrho
  have hW_psd : W.PosSemidef := by
    have hDs_psd : Ds.PosSemidef := by
      simp only [Ds, ← RCLike.ofReal_inv]
      exact PosSemidef.diagonal fun i ↦ ofReal_nonneg_rclike (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have h1 : (U * Ds * Uᴴ).PosSemidef := hDs_psd.mul_mul_conjTranspose_same U
    have h2 : (((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)).PosSemidef := by
      rw [← RCLike.ofReal_inv, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact (posSemidef_of_isStarProjection hQ_proj).smul
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact h1.add h2
  have hW_det : W.det ≠ 0 := by
    intro h0
    have hdet_sq : (W * W).det = 0 := by rw [Matrix.det_mul, h0, mul_zero]
    rw [hWW] at hdet_sq
    exact ((isUnit_iff_isUnit_det _).mp hM_pd.inv.isUnit).ne_zero hdet_sq
  exact ⟨hW_herm, hW_psd.posDef_iff_det_ne_zero.mpr hW_det, hWW⟩

/-- **Exact CFC inverse square-root formula for orthonormal low-rank diagonalized shifts**:
if `Uᴴ * U = 1`, `0 < rho`, and `∀ i, 0 ≤ d i`, then
`CFC.sqrt ((U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ + (rho : 𝕜) • 1)⁻¹) =`
`U * diagonal (fun i ↦ ((Real.sqrt (d i + rho))⁻¹ : 𝕜)) * Uᴴ +`
`((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)`.
-/
theorem cfc_sqrt_diag_shift_inv_eq_woodbury (U : Matrix m r 𝕜) (hU : Uᴴ * U = 1) (d : r → ℝ)
    {rho : ℝ} (hrho : 0 < rho) (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt ((U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ + (rho : 𝕜) • 1)⁻¹) =
      U * diagonal (fun i ↦ ((Real.sqrt (d i + rho))⁻¹ : 𝕜)) * Uᴴ +
        ((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ) := by
  let W : Matrix m m 𝕜 :=
    U * diagonal (fun i ↦ ((Real.sqrt (d i + rho))⁻¹ : 𝕜)) * Uᴴ +
      ((Real.sqrt rho)⁻¹ : 𝕜) • (1 - U * Uᴴ)
  obtain ⟨_, hW_pd, hWW⟩ := diag_shift_inv_sqrt_woodbury_sq U hU d hrho hd
  rw [← hWW, ← sq W]
  exact CFC.sqrt_sq W hW_pd.posSemidef.nonneg

/-- **Vector evaluation of the orthonormal Woodbury inverse**:
for any `g : m → 𝕜`,
`(U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ + (rho : 𝕜) • 1)⁻¹ *ᵥ g =`
`U *ᵥ (fun i ↦ ((d i + rho)⁻¹ : 𝕜) * (Uᴴ *ᵥ g) i) + (rho⁻¹ : 𝕜) • (g - U *ᵥ (Uᴴ *ᵥ g))`. -/
theorem diag_shift_inv_woodbury_mulVec (U : Matrix m r 𝕜) (hU : Uᴴ * U = 1) (d : r → ℝ)
    {rho : ℝ} (hrho : 0 < rho) (hd : ∀ i, 0 ≤ d i) (g : m → 𝕜) :
    (U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ + (rho : 𝕜) • 1)⁻¹ *ᵥ g =
      U *ᵥ (fun i ↦ ((d i + rho)⁻¹ : 𝕜) * (Uᴴ *ᵥ g) i) + (rho⁻¹ : 𝕜) • (g - U *ᵥ (Uᴴ *ᵥ g)) := by
  rw [diag_shift_inv_woodbury U hU d hrho hd, add_mulVec,
    ← mulVec_mulVec g (U * diagonal _), ← mulVec_mulVec (Uᴴ *ᵥ g) U,
    show (diagonal fun i ↦ ((d i + rho)⁻¹ : 𝕜)) *ᵥ (Uᴴ *ᵥ g) =
      fun i ↦ ((d i + rho)⁻¹ : 𝕜) * (Uᴴ *ᵥ g) i from funext fun i ↦ mulVec_diagonal _ _ i,
    smul_mulVec, sub_mulVec, one_mulVec, mulVec_mulVec]

/-- **Vector evaluation of the orthonormal Woodbury inverse square root**:
for any `v : m → 𝕜`,
`CFC.sqrt ((U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ + (rho : 𝕜) • 1)⁻¹) *ᵥ v =`
`U *ᵥ (fun i ↦ ((Real.sqrt (d i + rho))⁻¹ : 𝕜) * (Uᴴ *ᵥ v) i) +`
`((Real.sqrt rho)⁻¹ : 𝕜) • (v - U *ᵥ (Uᴴ *ᵥ v))`.
-/
theorem cfc_sqrt_diag_shift_inv_woodbury_mulVec (U : Matrix m r 𝕜) (hU : Uᴴ * U = 1) (d : r → ℝ)
    {rho : ℝ} (hrho : 0 < rho) (hd : ∀ i, 0 ≤ d i) (v : m → 𝕜) :
    CFC.sqrt ((U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ + (rho : 𝕜) • 1)⁻¹) *ᵥ v =
      U *ᵥ (fun i ↦ ((Real.sqrt (d i + rho))⁻¹ : 𝕜) * (Uᴴ *ᵥ v) i) +
        ((Real.sqrt rho)⁻¹ : 𝕜) • (v - U *ᵥ (Uᴴ *ᵥ v)) := by
  rw [cfc_sqrt_diag_shift_inv_eq_woodbury U hU d hrho hd, add_mulVec,
    ← mulVec_mulVec v (U * diagonal _), ← mulVec_mulVec (Uᴴ *ᵥ v) U,
    show (diagonal fun i ↦ ((Real.sqrt (d i + rho))⁻¹ : 𝕜)) *ᵥ (Uᴴ *ᵥ v) =
      fun i ↦ ((Real.sqrt (d i + rho))⁻¹ : 𝕜) * (Uᴴ *ᵥ v) i from
      funext fun i ↦ mulVec_diagonal _ _ i,
    smul_mulVec, sub_mulVec, one_mulVec, mulVec_mulVec]

/-- **General non-orthogonal Woodbury inverse formula**: for arbitrary `U : Matrix m r 𝕜`,
`0 < rho`, and strictly positive `∀ i, 0 < d i`,
`(U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ + (rho : 𝕜) • 1)⁻¹ =`
`(rho⁻¹ : 𝕜) • 1 - (rho⁻¹ : 𝕜) • (U * ((rho : 𝕜) • diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) + Uᴴ * U)⁻¹ *`
`Uᴴ)`. -/
theorem diag_shift_inv_woodbury_nonorthogonal (U : Matrix m r 𝕜) (d : r → ℝ) {rho : ℝ}
    (hrho : 0 < rho) (hd : ∀ i, 0 < d i) :
    (U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ + (rho : 𝕜) • 1)⁻¹ =
      (rho⁻¹ : 𝕜) • 1 -
        (rho⁻¹ : 𝕜) • (U * ((rho : 𝕜) • diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) + Uᴴ * U)⁻¹ * Uᴴ) := by
  let P : Matrix m m 𝕜 := (rho : 𝕜) • 1
  let D : Matrix r r 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  have hP : P.PosDef := (PosDef.one (n := m) (R := 𝕜)).smul (ofReal_pos_rclike hrho)
  have hD : D.PosDef := PosDef.diagonal fun i ↦ ofReal_pos_rclike (hd i)
  have hW := hP.woodbury_inv_eq_sub' hD U
  have hPinv : P⁻¹ = (rho⁻¹ : 𝕜) • (1 : Matrix m m 𝕜) := inv_eq_right_inv (by
    change ((rho : 𝕜) • (1 : Matrix m m 𝕜)) * ((rho⁻¹ : 𝕜) • (1 : Matrix m m 𝕜)) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← RCLike.ofReal_inv,
      ← RCLike.ofReal_mul, mul_inv_cancel₀ hrho.ne', RCLike.ofReal_one, one_smul])
  have hDinv : D⁻¹ = diagonal fun i ↦ ((d i)⁻¹ : 𝕜) := inv_eq_right_inv (by
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [D, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.one_apply_eq,
        ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
      rw [mul_inv_cancel₀ (hd i).ne', RCLike.ofReal_one]
    · simp [D, hij])
  let C : Matrix r r 𝕜 := D⁻¹ + (rho⁻¹ : 𝕜) • (Uᴴ * U)
  have hrhoC : (rho : 𝕜) • C = (rho : 𝕜) • diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) + Uᴴ * U := by
    rw [show C = D⁻¹ + (rho⁻¹ : 𝕜) • (Uᴴ * U) from rfl, smul_add, smul_smul,
      ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, mul_inv_cancel₀ hrho.ne', RCLike.ofReal_one,
      one_smul, hDinv]
  have hCinv : (rho⁻¹ : 𝕜) • C⁻¹ = ((rho : 𝕜) • C)⁻¹ := by
    have hC_pd : C.PosDef :=
      hD.inv.add_posSemidef ((posSemidef_conjTranspose_mul_self U).smul
        (inv_nonneg.mpr (ofReal_nonneg_rclike hrho.le)))
    symm
    refine inv_eq_right_inv ?_
    change ((rho : 𝕜) • C) * ((rho⁻¹ : 𝕜) • C⁻¹) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul,
      mul_inv_cancel₀ hrho.ne', RCLike.ofReal_one, one_smul]
    exact mul_nonsing_inv C ((isUnit_iff_isUnit_det C).mp hC_pd.isUnit)
  rw [add_comm (U * D * Uᴴ) P, hW, hPinv]
  congr 1
  calc ((rho⁻¹ : 𝕜) • (1 : Matrix m m 𝕜)) * U *
        (D⁻¹ + Uᴴ * ((rho⁻¹ : 𝕜) • (1 : Matrix m m 𝕜)) * U)⁻¹ * Uᴴ *
        ((rho⁻¹ : 𝕜) • (1 : Matrix m m 𝕜))
      = (rho⁻¹ : 𝕜) • (U * ((rho⁻¹ : 𝕜) • C⁻¹) * Uᴴ) := by
          simp only [C, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
    _ = (rho⁻¹ : 𝕜) • (U * ((rho : 𝕜) • diagonal (fun i ↦ ((d i)⁻¹ : 𝕜)) + Uᴴ * U)⁻¹ * Uᴴ) := by
          rw [hCinv, hrhoC]

end DiagonalWoodbury

/-! ### 5. Concrete Finite-Dimensional Witnesses -/

section Witnesses

/-- **Concrete `Fin 2` / `Fin 3` positive witness**: with `A = diag(1, 4, 9)`, subset selections
`B₁ = {0} ⊆ B₂ = {0, 1}`, row selection `S : Matrix (Fin 2) (Fin 3) ℝ`, non-diagonal rank-`1`
PSD matrix `P = U * diag(16) * Uᴴ` (`U = col ![3/5, 4/5]`, `rho = 9`, `eta = 1 / L`), checks
`sapProjector`, monotonicity `Π_{B₁} ≤ Π_{B₂}`, the Nyström Loewner sandwich, and the exact
Woodbury inverse and inverse square-root identities. -/
theorem exists_sap_nystrom_woodbury_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (S : Matrix (Fin 2) (Fin 3) ℝ)
      (U : Matrix (Fin 2) (Fin 1) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (B₁ B₂ : Finset (Fin 3)) (d : Fin 1 → ℝ) (rho eta : ℝ),
      A.PosDef ∧ S * A * Sᴴ = diagonal ![1, 4] ∧
      B₁ ⊆ B₂ ∧
      sapProjector A (rowSelectionFinset (R := ℝ) B₁) ≤
        sapProjector A (rowSelectionFinset (R := ℝ) B₂) ∧
      sapProjector A S = diagonal ![1, 1, 0] ∧
      Uᴴ * U = 1 ∧ P = U * diagonal d * Uᴴ ∧ P.PosSemidef ∧ 0 < rho ∧ 0 ≤ eta ∧
      (eta * precondMinEig (S * A * Sᴴ) P rho) • sapProjector A S ≤
        nystromProjector A S P rho eta ∧
      nystromProjector A S P rho eta ≤
        (eta * precondSmoothness (S * A * Sᴴ) P rho) • sapProjector A S ∧
      (P + rho • 1)⁻¹ =
        U * diagonal (fun i ↦ (d i + rho)⁻¹) * Uᴴ + rho⁻¹ • (1 - U * Uᴴ) ∧
      CFC.sqrt (P + rho • 1)⁻¹ =
        U * diagonal (fun i ↦ (Real.sqrt (d i + rho))⁻¹) * Uᴴ +
          (Real.sqrt rho)⁻¹ • (1 - U * Uᴴ) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 4, 9]
  let f : Fin 2 → Fin 3 := Fin.castLE (by decide)
  let S : Matrix (Fin 2) (Fin 3) ℝ := rowSelection f
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 5 else 4 / 5
  let d : Fin 1 → ℝ := ![16]
  let P : Matrix (Fin 2) (Fin 2) ℝ := U * diagonal d * Uᴴ
  let B₁ : Finset (Fin 3) := {0}
  let B₂ : Finset (Fin 3) := {0, 1}
  let rho : ℝ := 9
  let eta : ℝ := (precondSmoothness (S * A * Sᴴ) P rho)⁻¹
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA_sqrt : CFC.sqrt A = diagonal (![1, 2, 3] : Fin 3 → ℝ) := by
    let W : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 3]
    have hW_psd : W.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    have hW_sq : W * W = A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W, A] <;> norm_num
    rw [← hW_sq, ← sq W]
    exact CFC.sqrt_sq W hW_psd.nonneg
  have hf_inj : Function.Injective f := Fin.castLE_injective (by decide)
  have hSAS : S * A * Sᴴ = diagonal ![1, 4] := by
    rw [show S = rowSelection f from rfl, rowSelection_mul_mul_rowSelection_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, f]
  have hSAS_pd : (S * A * Sᴴ).PosDef := by
    rw [hSAS]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B₁ ⊆ B₂ := by decide
  have hmono := sapProjector_rowSelectionFinset_mono (𝕜 := ℝ) hA.posSemidef hB
  have hsap : sapProjector A S = diagonal (![1, 1, 0] : Fin 3 → ℝ) := by
    rw [show S = rowSelection f from rfl, sapProjector_rowSelection_posDef_eq hA hf_inj, hA_sqrt]
    have hsub_eq : A.submatrix f f = diagonal (![1, 4] : Fin 2 → ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, f]
    have hsub_inv : (A.submatrix f f)⁻¹ = diagonal (![1, 1 / 4] : Fin 2 → ℝ) := by
      rw [hsub_eq]
      refine inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hmid : (rowSelection (R := ℝ) f)ᴴ * diagonal (![1, 1 / 4] : Fin 2 → ℝ) *
        rowSelection (R := ℝ) f = diagonal (![1, 1 / 4, 0] : Fin 3 → ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, rowSelection_apply, f, Fin.sum_univ_two]
    rw [hsub_inv]
    calc diagonal (![1, 2, 3] : Fin 3 → ℝ) * (rowSelection (R := ℝ) f)ᴴ *
          diagonal (![1, 1 / 4] : Fin 2 → ℝ) * rowSelection (R := ℝ) f *
          diagonal (![1, 2, 3] : Fin 3 → ℝ)
        = diagonal (![1, 2, 3] : Fin 3 → ℝ) *
            ((rowSelection (R := ℝ) f)ᴴ * diagonal (![1, 1 / 4] : Fin 2 → ℝ) *
              rowSelection (R := ℝ) f) * diagonal (![1, 2, 3] : Fin 3 → ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (![1, 2, 3] : Fin 3 → ℝ) * diagonal (![1, 1 / 4, 0] : Fin 3 → ℝ) *
            diagonal (![1, 2, 3] : Fin 3 → ℝ) := by rw [hmid]
      _ = diagonal (![1, 1, 0] : Fin 3 → ℝ) := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
          ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [U, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hd : ∀ i : Fin 1, 0 ≤ d i := fun i ↦ by fin_cases i; norm_num [d]
  have hP_psd : P.PosSemidef :=
    (PosSemidef.diagonal hd).mul_mul_conjTranspose_same U
  have hrho : (0 : ℝ) < rho := by norm_num [rho]
  have heta : 0 ≤ eta :=
    inv_nonneg.mpr (precondSmoothness_nonneg (S * A * Sᴴ) hP_psd hrho)
  have hlow := smul_sapProjector_le_nystromProjector hA.posSemidef S hP_psd.isHermitian rho
    heta hSAS_pd
  have hup := nystromProjector_le_smul_sapProjector hA.posSemidef S hP_psd.isHermitian rho
    heta hSAS_pd
  have hW_inv : (P + rho • 1)⁻¹ =
      U * diagonal (fun i ↦ (d i + rho)⁻¹) * Uᴴ + rho⁻¹ • (1 - U * Uᴴ) := by
    simpa only [show P = U * diagonal d * Uᴴ from rfl, RCLike.ofReal_real_eq_id, id_eq] using
      diag_shift_inv_woodbury U hU d hrho hd
  have hW_sqrt : CFC.sqrt (P + rho • 1)⁻¹ =
      U * diagonal (fun i ↦ (Real.sqrt (d i + rho))⁻¹) * Uᴴ +
        (Real.sqrt rho)⁻¹ • (1 - U * Uᴴ) := by
    simpa only [show P = U * diagonal d * Uᴴ from rfl, RCLike.ofReal_real_eq_id, id_eq] using
      cfc_sqrt_diag_shift_inv_eq_woodbury U hU d hrho hd
  exact ⟨A, S, U, P, B₁, B₂, d, rho, eta, hA, hSAS, hB, hmono, hsap, hU, rfl, hP_psd, hrho,
    heta, hlow, hup, hW_inv, hW_sqrt⟩

/-- **Stepsize sharpness counterexample on `Fin 2`**: taking `A = 1`, `S = 1`, `P = 0`, `rho = 1`,
and `eta = 2`, we have `precondSmoothness (S * A * Sᴴ) P rho = 1`, so `eta * L = 2 > 1`, and
`¬ (nystromProjector A S P rho eta ≤ sapProjector A S)` (as `nystromProjector` equals `2 • 1` while
`sapProjector` equals `1`). -/
theorem exists_nystromProjector_gt_sapProjector_of_stepsize_violation :
    ∃ (A S P : Matrix (Fin 2) (Fin 2) ℝ) (rho eta : ℝ),
      A.PosDef ∧ P.PosSemidef ∧ 0 < rho ∧ 0 ≤ eta ∧ (S * A * Sᴴ).PosDef ∧
        1 < eta * precondSmoothness (S * A * Sᴴ) P rho ∧
        ¬ (nystromProjector A S P rho eta ≤ sapProjector A S) := by
  refine ⟨1, 1, 0, 1, 2, PosDef.one, PosSemidef.zero, zero_lt_one, by norm_num, ?_, ?_, ?_⟩
  · simpa using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
  · have hS1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ) = 1 := by
      simp
    have hQ1 : shiftDiag (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by simp [shiftDiag_def]
    have hL : precondSmoothness
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ) 0 1 = 1 := by
      rw [hS1, precondSmoothness_eq 1 isHermitian_zero 1]
      have hM : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          (shiftDiag (0 : Matrix (Fin 2) (Fin 2) ℝ) 1)⁻¹ *
          CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        simp [hQ1, CFC.sqrt_one]
      rw [isHermitian_maxEigenvalue_congr hM _ isHermitian_one, IsHermitian.maxEigenvalue_one]
    rw [hL]; norm_num
  · intro hle
    have hQ1 : shiftDiag (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by simp [shiftDiag_def]
    have hny : nystromProjector (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        0 1 2 = (2 : ℝ) • 1 := by
      simp [nystromProjector_def, hQ1, CFC.sqrt_one]
    have hsap : sapProjector (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 :=
      sapProjector_one_eq_one (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
    rw [hny, hsap, Matrix.le_iff] at hle
    have h00 := hle.diag_nonneg (i := (0 : Fin 2))
    simp at h00

end Witnesses

end Matrix
