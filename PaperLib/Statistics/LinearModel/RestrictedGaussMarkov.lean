/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Linearly Restricted Gauss–Markov Estimation Under Positive-Definite and Singular Dispersion

This module develops the matrix-analytic and statistical theory of linearly restricted linear
models under positive-definite precision matrices and general positive-semidefinite (possibly
singular) dispersion matrices:

1. **Symmetric positive-semidefinite Moore–Penrose calculus** (`namespace PaperLib.Matrix`):
   symmetry, commutativity, positive-semidefiniteness, kernel invariance, quadratic-form kernel
   characterization, orthonormal spectral-factor pseudoinversion, orthogonal-complement range
   annihilation, and the Gram-transpose identity `Hᵀ * (H * Hᵀ).pinv * H * Hᵀ = Hᵀ`.
2. **Khatri–Rao positive-definite nullspace identity and closed-form restricted update**
   (`namespace PaperLib.ProbabilityTheory`): `restrictedUpdate`, the Khatri–Rao nullspace
   precision identity
   `N * (Nᵀ * C * N)⁻¹ * Nᵀ = C⁻¹ - C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹ * R * C⁻¹`, and equivalence with
   nullspace reparametrization.
3. **Rao–Haupt–Oberhofer restricted singular-dispersion BAUE theory**
   (`namespace PaperLib.ProbabilityTheory`): `singularInfoMatrix`, `restrictedReducedMatrix`,
   `restrictedSingularGain`, `restrictedSingularEstimate`, positive definiteness of the reduced
   information matrix under joint identifiability, projected normal equations and Lagrangian KKT
   saddle-point solvability, Loewner minimum-dispersion optimality, and complete affine
   characterization of best affine unbiased estimators (BAUE).

All proofs use only standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.restrictedUpdate`: closed-form linearly restricted least-squares
  update enforcing `R *ᵥ β = r` from an unrestricted estimate under normal matrix `C`.
* `PaperLib.ProbabilityTheory.singularInfoMatrix`: singular-dispersion generalized information
  matrix `Xᵀ * Ω.pinv * X`.
* `PaperLib.ProbabilityTheory.restrictedReducedMatrix`: reduced singular-dispersion information
  matrix `Nᵀ * singularInfoMatrix X Ω * N`.
* `PaperLib.ProbabilityTheory.restrictedSingularGain`: canonical linear gain matrix
  `N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * Xᵀ * Ω.pinv`.
* `PaperLib.ProbabilityTheory.restrictedSingularEstimate`: restricted singular-dispersion
  Gauss–Markov affine estimator.

## Main results

* `PaperLib.Matrix.IsSymm.pinv`, `PaperLib.Matrix.IsSymm.pinv_transpose`,
  `PaperLib.Matrix.IsSymm.mul_pinv_comm`, `PaperLib.Matrix.PosSemidef.pinv_posSemidef`,
  `PaperLib.Matrix.IsSymm.pinv_mulVec_eq_zero_iff`,
  `PaperLib.Matrix.PosSemidef.dotProduct_pinv_mulVec_eq_zero_iff`,
  `PaperLib.Matrix.pinv_spectral_factor`, `PaperLib.Matrix.pinv_spectral_factor_of_pos`,
  `PaperLib.Matrix.IsSymm.one_sub_mul_pinv_mul_eq_zero`,
  `PaperLib.Matrix.IsSymm.mul_pinv_mul_eq_self`,
  `PaperLib.Matrix.transpose_mul_pinv_self_mul_transpose`:
  symmetric positive-semidefinite Moore–Penrose pseudoinverse calculus.
* `PaperLib.ProbabilityTheory.posDef_quad_inv`, `PaperLib.ProbabilityTheory.isUnit_quad_inv`,
  `PaperLib.ProbabilityTheory.mulVec_restrictedUpdate`,
  `PaperLib.ProbabilityTheory.posDef_transpose_mul_posDef_mul`,
  `PaperLib.ProbabilityTheory.isUnit_transpose_mul_posDef_mul`,
  `PaperLib.ProbabilityTheory.khatri_rao_nullspace_inv`,
  `PaperLib.ProbabilityTheory.restrictedUpdate_eq_reparam`,
  `PaperLib.ProbabilityTheory.restrictedUpdate_eq_reparam_pinv`:
  Khatri–Rao nullspace precision identity and reparametrization equivalence for linearly
  restricted weighted least squares.
* `PaperLib.ProbabilityTheory.posDef_restrictedReducedMatrix`,
  `PaperLib.ProbabilityTheory.eq_of_restricted_projected_normal_eq`,
  `PaperLib.ProbabilityTheory.isUnit_restrictedReducedMatrix`,
  `PaperLib.ProbabilityTheory.restrictedSingularGain_mul_design_mul`,
  `PaperLib.ProbabilityTheory.restrictedSingularGain_mul_disp_mul_transpose`,
  `PaperLib.ProbabilityTheory.mul_disp_restrictedSingularGain_transpose`,
  `PaperLib.ProbabilityTheory.cov_sub_restrictedSingular_eq`,
  `PaperLib.ProbabilityTheory.posSemidef_cov_sub_restrictedSingular`,
  `PaperLib.ProbabilityTheory.le_loewner_restrictedSingular`,
  `PaperLib.ProbabilityTheory.eq_cov_restrictedSingular_iff_exists_matrix`,
  `PaperLib.ProbabilityTheory.restrictedSingularEstimate_solves`,
  `PaperLib.ProbabilityTheory.restrictedSingularEstimate_unique`,
  `PaperLib.ProbabilityTheory.eq_restrictedSingularEstimate_iff`,
  `PaperLib.ProbabilityTheory.restrictedSingularEstimate_congr_betaStar`,
  `PaperLib.ProbabilityTheory.restrictedSingularEstimate_lagrangian`,
  `PaperLib.ProbabilityTheory.restrictedSingularEstimate_sub_true`,
  `PaperLib.ProbabilityTheory.restrictedSingularEstimate_noiseless`,
  `PaperLib.ProbabilityTheory.baue_affine_representation_iff`,
  `PaperLib.ProbabilityTheory.restrictedSingularGain_add_mul_transpose_eval_eq`,
  `PaperLib.ProbabilityTheory.baue_eval_eq_restrictedSingularEstimate`:
  Rao–Haupt–Oberhofer restricted singular-dispersion Gauss–Markov optimality, saddle-point
  characterization, and complete BAUE affine representation theory.

This module also includes concrete collinear `3 × 2` rank-1 design and `3 × 3` rank-2 singular
positive-semidefinite dispersion examples illustrating reduced-matrix positive definiteness,
noiseless recovery, and off-hyperplane separation of BAUE representations.

## References

* C. R. Rao, *Linear Statistical Inference and its Applications*, Wiley, 1973,
  `doi:10.1002/9780470316436`.
* A. C. Aitken, *IV.—On Least Squares and Linear Combination of Observations*, Proceedings of
  the Royal Society of Edinburgh, 1936, `doi:10.1017/s0370164600014346`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`.
-/

public section

open scoped Matrix MatrixOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Symmetric positive-semidefinite pseudoinverse calculus -/

section RealSymmPinv

variable {m : Type*} [Fintype m]

/-- The Moore–Penrose pseudoinverse of a real symmetric matrix is symmetric. -/
theorem IsSymm.pinv {A : Matrix m m ℝ} (hA : A.IsSymm) : A.pinv.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, ← pinv_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- For a real symmetric matrix `A`, `A.pinvᵀ = A.pinv`. -/
theorem IsSymm.pinv_transpose {A : Matrix m m ℝ} (hA : A.IsSymm) : A.pinvᵀ = A.pinv :=
  (IsSymm.pinv hA).eq

/-- A real symmetric matrix commutes with its Moore–Penrose pseudoinverse:
`A * A.pinv = A.pinv * A`. -/
theorem IsSymm.mul_pinv_comm {A : Matrix m m ℝ} (hA : A.IsSymm) :
    A * A.pinv = A.pinv * A :=
  calc A * A.pinv
      = (A * A.pinv)ᵀ := (isHermitian_iff_isSymm.mp (isHermitian_mul_pinv A)).eq.symm
    _ = A.pinvᵀ * Aᵀ := transpose_mul A A.pinv
    _ = A.pinv * A := by rw [(IsSymm.pinv hA).eq, hA.eq]

/-- The Moore–Penrose pseudoinverse of a real positive-semidefinite matrix is positive
semidefinite. -/
theorem PosSemidef.pinv_posSemidef {A : Matrix m m ℝ} (hA : A.PosSemidef) : A.pinv.PosSemidef := by
  have hsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have h := hA.conjTranspose_mul_mul_same A.pinv
  rwa [conjTranspose_eq_transpose_of_trivial, (IsSymm.pinv hsymm).eq, pinv_mul_self_mul_pinv] at h

private lemma IsSymm.pinv_mulVec_eq_zero_of_mulVec_eq_zero {A : Matrix m m ℝ} (hA : A.IsSymm)
    {v : m → ℝ} (hv : A *ᵥ v = 0) : A.pinv *ᵥ v = 0 :=
  calc A.pinv *ᵥ v
      = (A.pinv * (A * A.pinv)) *ᵥ v := by rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    _ = A.pinv *ᵥ (A.pinv *ᵥ (A *ᵥ v)) := by
        rw [IsSymm.mul_pinv_comm hA, ← mulVec_mulVec, ← mulVec_mulVec]
    _ = 0 := by rw [hv, mulVec_zero, mulVec_zero]

/-- A real symmetric matrix and its Moore–Penrose pseudoinverse have identical nullspaces:
`A.pinv *ᵥ v = 0 ↔ A *ᵥ v = 0`. -/
@[simp, grind =] theorem IsSymm.pinv_mulVec_eq_zero_iff {A : Matrix m m ℝ} (hA : A.IsSymm)
    {v : m → ℝ} : A.pinv *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
  refine ⟨fun hv ↦ ?_, IsSymm.pinv_mulVec_eq_zero_of_mulVec_eq_zero hA⟩
  simpa only [pinv_pinv] using IsSymm.pinv_mulVec_eq_zero_of_mulVec_eq_zero (IsSymm.pinv hA) hv

/-- For a real positive-semidefinite matrix `A`, the pseudoinverse quadratic form
`v ⬝ᵥ (A.pinv *ᵥ v)` vanishes if and only if `A *ᵥ v = 0`. -/
@[simp, grind =] theorem PosSemidef.dotProduct_pinv_mulVec_eq_zero_iff {A : Matrix m m ℝ}
    (hA : A.PosSemidef) {v : m → ℝ} :
    v ⬝ᵥ (A.pinv *ᵥ v) = 0 ↔ A *ᵥ v = 0 := by
  have h1 : v ⬝ᵥ (A.pinv *ᵥ v) = 0 ↔ A.pinv *ᵥ v = 0 := by
    simpa only [star_trivial] using
      (PosSemidef.pinv_posSemidef hA).dotProduct_mulVec_zero_iff (x := v)
  exact h1.trans (IsSymm.pinv_mulVec_eq_zero_iff (isHermitian_iff_isSymm.mp hA.isHermitian))

end RealSymmPinv

section SpectralFactor

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]

/-- **Pseudoinverse of an orthonormal spectral factorization.** For `F : Matrix m r ℝ` with
orthonormal columns `Fᵀ * F = 1` and nonzero diagonal weights `lam : r → ℝ`,
`(F * diagonal lam * Fᵀ).pinv = F * diagonal (fun j ↦ (lam j)⁻¹) * Fᵀ`. -/
theorem pinv_spectral_factor {F : Matrix m r ℝ} {lam : r → ℝ}
    (hF : Fᵀ * F = 1) (hlam : ∀ j, lam j ≠ 0) :
    (F * diagonal lam * Fᵀ).pinv = F * diagonal (fun j ↦ (lam j)⁻¹) * Fᵀ := by
  let D : Matrix r r ℝ := diagonal lam
  let Dinv : Matrix r r ℝ := diagonal (fun j ↦ (lam j)⁻¹)
  have hDD : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := r) (α := ℝ) with j; exact mul_inv_cancel₀ (hlam j)
  have hDinvD : Dinv * D = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := r) (α := ℝ) with j; exact inv_mul_cancel₀ (hlam j)
  have hMG : (F * D * Fᵀ) * (F * Dinv * Fᵀ) = F * Fᵀ := by
    calc (F * D * Fᵀ) * (F * Dinv * Fᵀ)
        = F * D * (Fᵀ * F) * Dinv * Fᵀ := by simp only [Matrix.mul_assoc]
      _ = F * Fᵀ := by rw [hF, Matrix.mul_one, Matrix.mul_assoc F D Dinv, hDD, Matrix.mul_one]
  have hGM : (F * Dinv * Fᵀ) * (F * D * Fᵀ) = F * Fᵀ := by
    calc (F * Dinv * Fᵀ) * (F * D * Fᵀ)
        = F * Dinv * (Fᵀ * F) * D * Fᵀ := by simp only [Matrix.mul_assoc]
      _ = F * Fᵀ := by rw [hF, Matrix.mul_one, Matrix.mul_assoc F Dinv D, hDinvD, Matrix.mul_one]
  have hFFH : (F * Fᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self F
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, hMG ▸ hFFH, hGM ▸ hFFH⟩
  · calc (F * D * Fᵀ) * (F * Dinv * Fᵀ) * (F * D * Fᵀ)
        = F * (Fᵀ * F) * D * Fᵀ := by rw [hMG]; simp only [Matrix.mul_assoc]
      _ = F * D * Fᵀ := by rw [hF, Matrix.mul_one]
  · calc (F * Dinv * Fᵀ) * (F * D * Fᵀ) * (F * Dinv * Fᵀ)
        = F * (Fᵀ * F) * Dinv * Fᵀ := by rw [hGM]; simp only [Matrix.mul_assoc]
      _ = F * Dinv * Fᵀ := by rw [hF, Matrix.mul_one]

/-- Positive-eigenvalue specialization of `PaperLib.Matrix.pinv_spectral_factor`. -/
theorem pinv_spectral_factor_of_pos {F : Matrix m r ℝ} {lam : r → ℝ}
    (hF : Fᵀ * F = 1) (hlam : ∀ j, 0 < lam j) :
    (F * diagonal lam * Fᵀ).pinv = F * diagonal (fun j ↦ (lam j)⁻¹) * Fᵀ :=
  pinv_spectral_factor hF fun j ↦ (hlam j).ne'

end SpectralFactor

section NullspaceProjector

private lemma mulVec_dotProduct_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) (w : m → ℝ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec]

/-- If `Ω : Matrix m m ℝ` is symmetric, every vector in `ker Ω.mulVec` lies in `Set.range A.mulVec`,
and `Aᵀ * M = 0`, then `(1 - Ω * Ω.pinv) * M = 0`. -/
theorem IsSymm.one_sub_mul_pinv_mul_eq_zero {m α β : Type*} [Fintype m] [DecidableEq m]
    [Fintype α] {Ω : Matrix m m ℝ} (hΩ : Ω.IsSymm) {A : Matrix m α ℝ}
    (hA : ∀ v : m → ℝ, Ω *ᵥ v = 0 → v ∈ Set.range A.mulVec)
    {M : Matrix m β ℝ} (hAM : Aᵀ * M = 0) :
    (1 - Ω * Ω.pinv) * M = 0 := by
  let P : Matrix m m ℝ := 1 - Ω * Ω.pinv
  have hPsymm : Pᵀ = P := by
    rw [transpose_sub, transpose_one, (isHermitian_iff_isSymm.mp (isHermitian_mul_pinv Ω)).eq]
  have hPidem : P * P = P := by
    calc P * P
        = (1 - Ω * Ω.pinv) - (Ω * Ω.pinv) * 1 + (Ω * Ω.pinv * Ω) * Ω.pinv := by
            simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              sub_sub, Matrix.mul_assoc]; abel
      _ = P := by rw [Matrix.mul_one, mul_pinv_mul_self, sub_add_cancel]
  have hΩP : Ω * P = 0 := by
    calc Ω * P
        = Ω - Ω * (Ω.pinv * Ω) := by
            rw [Matrix.mul_sub, Matrix.mul_one, IsSymm.mul_pinv_comm hΩ]
      _ = 0 := by rw [← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]
  change P * M = 0
  ext i₀ j₀
  let x : m → ℝ := fun i ↦ M i j₀
  let u : m → ℝ := P *ᵥ x
  change u i₀ = 0
  have hΩu : Ω *ᵥ u = 0 := by
    rw [show Ω *ᵥ u = (Ω * P) *ᵥ x from mulVec_mulVec x Ω P, hΩP, zero_mulVec]
  obtain ⟨z, hz⟩ := hA u hΩu
  have hATx : Aᵀ *ᵥ x = 0 := by ext k; exact congrArg (fun B : Matrix α β ℝ ↦ B k j₀) hAM
  have huu : u ⬝ᵥ u = 0 := by
    calc u ⬝ᵥ u
        = x ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ x)) := mulVec_dotProduct_transpose P x (P *ᵥ x)
      _ = (A *ᵥ z) ⬝ᵥ x := by
          rw [hPsymm, mulVec_mulVec, hPidem, dotProduct_comm, show P *ᵥ x = u from rfl, ← hz]
      _ = z ⬝ᵥ (Aᵀ *ᵥ x) := mulVec_dotProduct_transpose A z x
      _ = 0 := by rw [hATx, dotProduct_zero]
  exact congrFun (dotProduct_self_eq_zero.mp huu) i₀

/-- If `Ω : Matrix m m ℝ` is symmetric, every vector in `ker Ω.mulVec` lies in `Set.range A.mulVec`,
and `Aᵀ * M = 0`, then `Ω * Ω.pinv * M = M`. -/
theorem IsSymm.mul_pinv_mul_eq_self {m α β : Type*} [Fintype m] [Fintype α]
    {Ω : Matrix m m ℝ} (hΩ : Ω.IsSymm) {A : Matrix m α ℝ}
    (hA : ∀ v : m → ℝ, Ω *ᵥ v = 0 → v ∈ Set.range A.mulVec)
    {M : Matrix m β ℝ} (hAM : Aᵀ * M = 0) :
    Ω * Ω.pinv * M = M := by
  classical
  have h0 := IsSymm.one_sub_mul_pinv_mul_eq_zero hΩ hA hAM
  rw [Matrix.sub_mul, Matrix.one_mul] at h0
  exact (sub_eq_zero.mp h0).symm

/-- For every real matrix `H : Matrix m n ℝ`, `Hᵀ * (H * Hᵀ).pinv * H * Hᵀ = Hᵀ`. -/
theorem transpose_mul_pinv_self_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (H : Matrix m n ℝ) :
    Hᵀ * (H * Hᵀ).pinv * H * Hᵀ = Hᵀ := by
  have h1 : H.pinv * H * Hᵀ = Hᵀ :=
    calc H.pinv * H * Hᵀ
        = (H.pinv * H)ᵀ * Hᵀ := by rw [(isHermitian_iff_isSymm.mp (isHermitian_pinv_mul H)).eq]
      _ = (H * H.pinv * H)ᵀ := by rw [← transpose_mul, Matrix.mul_assoc]
      _ = Hᵀ := by rw [mul_pinv_mul_self]
  calc Hᵀ * (H * Hᵀ).pinv * H * Hᵀ
      = (H.pinv * H * Hᵀ) * (H * Hᵀ).pinv * H * Hᵀ := by nth_rw 1 [← h1]
    _ = H.pinv * ((H * Hᵀ) * (H * Hᵀ).pinv * (H * Hᵀ)) := by simp only [Matrix.mul_assoc]
    _ = Hᵀ := by rw [mul_pinv_mul_self, ← Matrix.mul_assoc, h1]

end NullspaceProjector

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

open PaperLib.Matrix

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) (w : m → ℝ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

private lemma eq_zero_of_forall_mulVec_eq_zero {m n : Type*} [Fintype n]
    {M : Matrix m n ℝ} (h : ∀ v : n → ℝ, M *ᵥ v = 0) : M = 0 := by
  classical
  exact Matrix.toLin'.injective
    (LinearMap.ext fun v ↦ by rw [Matrix.toLin'_apply, map_zero]; exact h v)

private lemma mul_eq_zero_of_range_subset_ker {m κ ν : Type*} [Fintype κ] [Fintype ν]
    {R : Matrix m κ ℝ} {N : Matrix κ ν ℝ}
    (hN : Set.range N.mulVec ⊆ {x : κ → ℝ | R *ᵥ x = 0}) :
    R * N = 0 :=
  eq_zero_of_forall_mulVec_eq_zero fun v ↦ by rw [← Matrix.mulVec_mulVec]; exact hN ⟨v, rfl⟩

/-! ### Khatri–Rao positive-definite nullspace identity and restricted update -/

section RestrictedUpdateDefs

variable {κ q : Type*} [Fintype κ] [DecidableEq κ] [Fintype q] [DecidableEq q]

/-- Closed-form linearly restricted least-squares update
`βHat - (C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹) *ᵥ (R *ᵥ βHat - r)` enforcing `R *ᵥ β = r` from an
unrestricted estimate `βHat` under normal matrix `C`. -/
@[expose]
noncomputable def restrictedUpdate (C : Matrix κ κ ℝ) (R : Matrix q κ ℝ)
    (r : q → ℝ) (βHat : κ → ℝ) : κ → ℝ :=
  βHat - (C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹) *ᵥ (R *ᵥ βHat - r)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.restrictedUpdate`. -/
theorem restrictedUpdate_def (C : Matrix κ κ ℝ) (R : Matrix q κ ℝ)
    (r : q → ℝ) (βHat : κ → ℝ) :
    restrictedUpdate C R r βHat =
      βHat - (C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹) *ᵥ (R *ᵥ βHat - r) := rfl

@[simp, grind =] theorem restrictedUpdate_apply (C : Matrix κ κ ℝ) (R : Matrix q κ ℝ)
    (r : q → ℝ) (βHat : κ → ℝ) (j : κ) :
    restrictedUpdate C R r βHat j =
      βHat j - ((C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹) *ᵥ (R *ᵥ βHat - r)) j := rfl

end RestrictedUpdateDefs

section KhatriRaoNullspace

/-- If `C : Matrix κ κ ℝ` is positive definite and `R : Matrix q κ ℝ` has full row rank
(`Function.Injective R.vecMul`), then `R * C⁻¹ * Rᵀ` is positive definite. -/
theorem posDef_quad_inv {κ q : Type*} [Fintype κ] [DecidableEq κ] [Fintype q]
    {C : Matrix κ κ ℝ} {R : Matrix q κ ℝ}
    (hC : C.PosDef) (hR : Function.Injective R.vecMul) :
    (R * C⁻¹ * Rᵀ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hC.inv.mul_mul_conjTranspose_same hR

/-- If `C : Matrix κ κ ℝ` is positive definite and `R : Matrix q κ ℝ` has full row rank, then
`R * C⁻¹ * Rᵀ` is invertible (`IsUnit`). -/
theorem isUnit_quad_inv {κ q : Type*} [Fintype κ] [DecidableEq κ] [Fintype q] [DecidableEq q]
    {C : Matrix κ κ ℝ} {R : Matrix q κ ℝ}
    (hC : C.PosDef) (hR : Function.Injective R.vecMul) :
    IsUnit (R * C⁻¹ * Rᵀ) :=
  (posDef_quad_inv hC hR).isUnit

/-- The restricted update `restrictedUpdate C R r βHat` satisfies the linear restriction
`R *ᵥ restrictedUpdate C R r βHat = r`. -/
@[simp, grind =] theorem mulVec_restrictedUpdate {κ q : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype q] [DecidableEq q] {C : Matrix κ κ ℝ} {R : Matrix q κ ℝ}
    (hC : C.PosDef) (hR : Function.Injective R.vecMul) (r : q → ℝ) (βHat : κ → ℝ) :
    R *ᵥ restrictedUpdate C R r βHat = r := by
  have hdet : IsUnit (R * C⁻¹ * Rᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_quad_inv hC hR)
  calc R *ᵥ restrictedUpdate C R r βHat
      = R *ᵥ βHat - ((R * C⁻¹ * Rᵀ) * (R * C⁻¹ * Rᵀ)⁻¹) *ᵥ (R *ᵥ βHat - r) := by
          rw [restrictedUpdate_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
    _ = r := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_sub_cancel]

/-- If `C : Matrix κ κ ℝ` is positive definite and `N : Matrix κ ν ℝ` has full column rank
(`Function.Injective N.mulVec`), then `Nᵀ * C * N` is positive definite. -/
theorem posDef_transpose_mul_posDef_mul {κ ν : Type*} [Fintype κ] [Fintype ν]
    {C : Matrix κ κ ℝ} {N : Matrix κ ν ℝ}
    (hC : C.PosDef) (hN : Function.Injective N.mulVec) :
    (Nᵀ * C * N).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.conjTranspose_mul_mul_same hN

/-- If `C : Matrix κ κ ℝ` is positive definite and `N : Matrix κ ν ℝ` has full column rank, then
`Nᵀ * C * N` is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_posDef_mul {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    {C : Matrix κ κ ℝ} {N : Matrix κ ν ℝ}
    (hC : C.PosDef) (hN : Function.Injective N.mulVec) :
    IsUnit (Nᵀ * C * N) :=
  (posDef_transpose_mul_posDef_mul hC hN).isUnit

/-- **Khatri–Rao positive-definite nullspace identity.** For positive-definite `C : Matrix κ κ ℝ`,
full-row-rank `R : Matrix q κ ℝ`, and a basis matrix `N : Matrix κ ν ℝ` of `ker R.mulVec`,
`N * (Nᵀ * C * N)⁻¹ * Nᵀ = C⁻¹ - C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹ * R * C⁻¹`. -/
theorem khatri_rao_nullspace_inv {κ q ν : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype q] [DecidableEq q] [Fintype ν] [DecidableEq ν]
    {C : Matrix κ κ ℝ} {R : Matrix q κ ℝ} {N : Matrix κ ν ℝ}
    (hC : C.PosDef) (hR : Function.Injective R.vecMul) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {x : κ → ℝ | R *ᵥ x = 0}) :
    N * (Nᵀ * C * N)⁻¹ * Nᵀ = C⁻¹ - C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹ * R * C⁻¹ := by
  have hdetC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hdetNCN : IsUnit (Nᵀ * C * N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_posDef_mul hC hN_inj)
  have hdetRCR : IsUnit (R * C⁻¹ * Rᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_quad_inv hC hR)
  have hNR : Nᵀ * Rᵀ = 0 := by
    rw [← Matrix.transpose_mul, mul_eq_zero_of_range_subset_ker hN_range.subset,
      Matrix.transpose_zero]
  let P₁ : Matrix κ κ ℝ := N * (Nᵀ * C * N)⁻¹ * Nᵀ * C
  let P₂ : Matrix κ κ ℝ := 1 - C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹ * R
  have hP₁_on_N : ∀ v : ν → ℝ, P₁ *ᵥ (N *ᵥ v) = N *ᵥ v := fun v ↦ by
    calc P₁ *ᵥ (N *ᵥ v)
        = (N * ((Nᵀ * C * N)⁻¹ * (Nᵀ * C * N))) *ᵥ v := by
            rw [Matrix.mulVec_mulVec]; simp only [P₁, Matrix.mul_assoc]
      _ = N *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hdetNCN, Matrix.mul_one]
  have hP₁_on_CR : ∀ w : q → ℝ, P₁ *ᵥ ((C⁻¹ * Rᵀ) *ᵥ w) = 0 := fun w ↦ by
    have hkill : P₁ * (C⁻¹ * Rᵀ) = 0 := by
      calc P₁ * (C⁻¹ * Rᵀ)
          = N * (Nᵀ * C * N)⁻¹ * Nᵀ * (C * C⁻¹) * Rᵀ := by simp only [P₁, Matrix.mul_assoc]
        _ = 0 := by rw [Matrix.mul_nonsing_inv _ hdetC, Matrix.mul_one, Matrix.mul_assoc, hNR,
            Matrix.mul_zero]
    rw [Matrix.mulVec_mulVec, hkill, Matrix.zero_mulVec]
  have hP₁₂ : P₁ = P₂ := by
    refine sub_eq_zero.mp (eq_zero_of_forall_mulVec_eq_zero fun z ↦ ?_)
    rw [Matrix.sub_mulVec, sub_eq_zero]
    let z₁ : κ → ℝ := P₂ *ᵥ z
    let w : q → ℝ := ((R * C⁻¹ * Rᵀ)⁻¹ * R) *ᵥ z
    have hz_decomp : z = z₁ + (C⁻¹ * Rᵀ) *ᵥ w := by
      simp only [z₁, P₂, w, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, sub_add_cancel]
    have hRz₁ : R *ᵥ z₁ = 0 := by
      calc R *ᵥ z₁
          = R *ᵥ z - ((R * C⁻¹ * Rᵀ) * (R * C⁻¹ * Rᵀ)⁻¹ * R) *ᵥ z := by
              simp only [z₁, P₂, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
                Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [Matrix.mul_nonsing_inv _ hdetRCR, Matrix.one_mul, sub_self]
    obtain ⟨v, hv⟩ : z₁ ∈ Set.range N.mulVec := by rw [hN_range]; exact hRz₁
    calc P₁ *ᵥ z
        = P₁ *ᵥ (N *ᵥ v) + P₁ *ᵥ ((C⁻¹ * Rᵀ) *ᵥ w) := by rw [hz_decomp, Matrix.mulVec_add, ← hv]
      _ = z₁ := by rw [hP₁_on_N, hv, hP₁_on_CR, add_zero]
  calc N * (Nᵀ * C * N)⁻¹ * Nᵀ
      = N * (Nᵀ * C * N)⁻¹ * Nᵀ * (C * C⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdetC, Matrix.mul_one]
    _ = P₂ * C⁻¹ := by rw [← hP₁₂]; simp only [P₁, Matrix.mul_assoc]
    _ = C⁻¹ - C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹ * R * C⁻¹ := by
          simp only [P₂, Matrix.sub_mul, Matrix.one_mul]

/-- **Reparametrization equivalence for linearly restricted weighted least squares.** -/
theorem restrictedUpdate_eq_reparam {ι κ q ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype q] [DecidableEq q] [Fintype ν] [DecidableEq ν]
    {X : Matrix ι κ ℝ} {W : Matrix ι ι ℝ} {R : Matrix q κ ℝ} {N : Matrix κ ν ℝ}
    (hC : (Xᵀ * W * X).PosDef) (hR : Function.Injective R.vecMul)
    (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {x : κ → ℝ | R *ᵥ x = 0})
    {r : q → ℝ} {β₀ : κ → ℝ} (hβ₀ : R *ᵥ β₀ = r) (y : ι → ℝ) :
    restrictedUpdate (Xᵀ * W * X) R r ((Xᵀ * W * X)⁻¹ *ᵥ ((Xᵀ * W) *ᵥ y)) =
      β₀ + N *ᵥ ((Nᵀ * (Xᵀ * W * X) * N)⁻¹ *ᵥ ((Nᵀ * Xᵀ * W) *ᵥ (y - X *ᵥ β₀))) := by
  let C : Matrix κ κ ℝ := Xᵀ * W * X
  let βHat : κ → ℝ := C⁻¹ *ᵥ ((Xᵀ * W) *ᵥ y)
  have hdetC : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hKR := khatri_rao_nullspace_inv hC hR hN_inj hN_range
  have hCinv_diff : C⁻¹ *ᵥ ((Xᵀ * W) *ᵥ (y - X *ᵥ β₀)) = βHat - β₀ := by
    calc C⁻¹ *ᵥ ((Xᵀ * W) *ᵥ (y - X *ᵥ β₀))
        = C⁻¹ *ᵥ ((Xᵀ * W) *ᵥ y - C *ᵥ β₀) := by
            simp only [C, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = βHat - (C⁻¹ * C) *ᵥ β₀ := by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec β₀ C⁻¹ C]
      _ = βHat - β₀ := by rw [Matrix.nonsing_inv_mul _ hdetC, Matrix.one_mulVec]
  calc restrictedUpdate C R r βHat
      = β₀ + (βHat - β₀ - (C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹) *ᵥ (R *ᵥ (βHat - β₀))) := by
          rw [restrictedUpdate_def, ← hβ₀, ← Matrix.mulVec_sub R βHat β₀]; abel
    _ = β₀ + (1 - C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹ * R) *ᵥ (βHat - β₀) := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = β₀ + ((1 - C⁻¹ * Rᵀ * (R * C⁻¹ * Rᵀ)⁻¹ * R) * C⁻¹) *ᵥ ((Xᵀ * W) *ᵥ (y - X *ᵥ β₀)) := by
          rw [← hCinv_diff, Matrix.mulVec_mulVec]
    _ = β₀ + (N * (Nᵀ * C * N)⁻¹ * Nᵀ) *ᵥ ((Xᵀ * W) *ᵥ (y - X *ᵥ β₀)) := by
          rw [Matrix.sub_mul, Matrix.one_mul, ← hKR]
    _ = β₀ + N *ᵥ ((Nᵀ * (Xᵀ * W * X) * N)⁻¹ *ᵥ ((Nᵀ * Xᵀ * W) *ᵥ (y - X *ᵥ β₀))) := by
          simp only [C, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Specialization of `PaperLib.ProbabilityTheory.restrictedUpdate_eq_reparam` to `β₀ = R.pinv *ᵥ r`
when `r ∈ Set.range R.mulVec`. -/
theorem restrictedUpdate_eq_reparam_pinv {ι κ q ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype q] [DecidableEq q] [Fintype ν] [DecidableEq ν]
    {X : Matrix ι κ ℝ} {W : Matrix ι ι ℝ} {R : Matrix q κ ℝ} {N : Matrix κ ν ℝ}
    (hC : (Xᵀ * W * X).PosDef) (hR : Function.Injective R.vecMul)
    (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {x : κ → ℝ | R *ᵥ x = 0})
    {r : q → ℝ} (hr : r ∈ Set.range R.mulVec) (y : ι → ℝ) :
    restrictedUpdate (Xᵀ * W * X) R r ((Xᵀ * W * X)⁻¹ *ᵥ ((Xᵀ * W) *ᵥ y)) =
      R.pinv *ᵥ r +
        N *ᵥ ((Nᵀ * (Xᵀ * W * X) * N)⁻¹ *ᵥ ((Nᵀ * Xᵀ * W) *ᵥ (y - X *ᵥ (R.pinv *ᵥ r)))) := by
  have hβ₀ : R *ᵥ (R.pinv *ᵥ r) = r := by
    obtain ⟨x, rfl⟩ := hr
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  exact restrictedUpdate_eq_reparam hC hR hN_inj hN_range hβ₀ y

end KhatriRaoNullspace

/-! ### Rao–Haupt–Oberhofer restricted singular-dispersion Gauss–Markov BAUE theory -/

section SingularRestrictedDefs

/-- The singular-dispersion generalized information matrix `Xᵀ * Ω.pinv * X`. -/
@[expose]
noncomputable def singularInfoMatrix {ι κ : Type*} [Fintype ι]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) : Matrix κ κ ℝ := Xᵀ * Ω.pinv * X

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.singularInfoMatrix`. -/
theorem singularInfoMatrix_def {ι κ : Type*} [Fintype ι]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) : singularInfoMatrix X Ω = Xᵀ * Ω.pinv * X := rfl

/-- When `Ω` is symmetric, `singularInfoMatrix X Ω` is symmetric. -/
theorem isSymm_singularInfoMatrix {ι κ : Type*} [Fintype ι]
    (X : Matrix ι κ ℝ) {Ω : Matrix ι ι ℝ} (hΩ : Ω.IsSymm) :
    (singularInfoMatrix X Ω).IsSymm := by
  rw [Matrix.IsSymm, singularInfoMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, IsSymm.pinv_transpose hΩ, Matrix.mul_assoc]

/-- When `Ω` is symmetric, `(singularInfoMatrix X Ω)ᵀ = singularInfoMatrix X Ω`. -/
@[simp] theorem singularInfoMatrix_transpose {ι κ : Type*} [Fintype ι]
    (X : Matrix ι κ ℝ) {Ω : Matrix ι ι ℝ} (hΩ : Ω.IsSymm) :
    (singularInfoMatrix X Ω)ᵀ = singularInfoMatrix X Ω :=
  (isSymm_singularInfoMatrix X hΩ).eq

/-- When `Ω` is positive semidefinite, `singularInfoMatrix X Ω` is positive semidefinite. -/
theorem posSemidef_singularInfoMatrix {ι κ : Type*} [Fintype ι]
    (X : Matrix ι κ ℝ) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosSemidef) :
    (singularInfoMatrix X Ω).PosSemidef := by
  simpa only [singularInfoMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.pinv_posSemidef hΩ).conjTranspose_mul_mul_same X

/-- The reduced singular-dispersion information matrix `Nᵀ * singularInfoMatrix X Ω * N`. -/
@[expose]
noncomputable def restrictedReducedMatrix {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (N : Matrix κ ν ℝ) : Matrix ν ν ℝ :=
  Nᵀ * singularInfoMatrix X Ω * N

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.restrictedReducedMatrix`. -/
theorem restrictedReducedMatrix_def {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (N : Matrix κ ν ℝ) :
    restrictedReducedMatrix X Ω N = Nᵀ * singularInfoMatrix X Ω * N := rfl

/-- When `Ω` is symmetric, `restrictedReducedMatrix X Ω N` is symmetric. -/
theorem isSymm_restrictedReducedMatrix {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) {Ω : Matrix ι ι ℝ} (hΩ : Ω.IsSymm) (N : Matrix κ ν ℝ) :
    (restrictedReducedMatrix X Ω N).IsSymm := by
  rw [Matrix.IsSymm, restrictedReducedMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, singularInfoMatrix_transpose X hΩ, Matrix.mul_assoc]

/-- When `Ω` is symmetric, `(restrictedReducedMatrix X Ω N)ᵀ = restrictedReducedMatrix X Ω N`. -/
@[simp] theorem restrictedReducedMatrix_transpose {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) {Ω : Matrix ι ι ℝ} (hΩ : Ω.IsSymm) (N : Matrix κ ν ℝ) :
    (restrictedReducedMatrix X Ω N)ᵀ = restrictedReducedMatrix X Ω N :=
  (isSymm_restrictedReducedMatrix X hΩ N).eq

/-- When `Ω` is positive semidefinite, `restrictedReducedMatrix X Ω N` is positive semidefinite. -/
theorem posSemidef_restrictedReducedMatrix {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosSemidef) (N : Matrix κ ν ℝ) :
    (restrictedReducedMatrix X Ω N).PosSemidef := by
  simpa only [restrictedReducedMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_singularInfoMatrix X hΩ).conjTranspose_mul_mul_same N

/-- Linear gain matrix `N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * Xᵀ * Ω.pinv`. -/
@[expose]
noncomputable def restrictedSingularGain {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    [Fintype ν] [DecidableEq ν]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (N : Matrix κ ν ℝ) : Matrix κ ι ℝ :=
  N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * Xᵀ * Ω.pinv

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.restrictedSingularGain`. -/
theorem restrictedSingularGain_def {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    [Fintype ν] [DecidableEq ν]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (N : Matrix κ ν ℝ) :
    restrictedSingularGain X Ω N = N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * Xᵀ * Ω.pinv := rfl

/-- Restricted singular-dispersion Gauss–Markov affine estimator. -/
@[expose]
noncomputable def restrictedSingularEstimate {ι κ ν : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (N : Matrix κ ν ℝ)
    (βStar : κ → ℝ) (y : ι → ℝ) : κ → ℝ :=
  restrictedSingularGain X Ω N *ᵥ y +
    (1 - N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * singularInfoMatrix X Ω) *ᵥ βStar

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.restrictedSingularEstimate`. -/
theorem restrictedSingularEstimate_def {ι κ ν : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (N : Matrix κ ν ℝ) (βStar : κ → ℝ) (y : ι → ℝ) :
    restrictedSingularEstimate X Ω N βStar y =
      restrictedSingularGain X Ω N *ᵥ y +
        (1 - N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * singularInfoMatrix X Ω) *ᵥ βStar := rfl

@[simp, grind =] theorem restrictedSingularEstimate_apply {ι κ ν : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (N : Matrix κ ν ℝ)
    (βStar : κ → ℝ) (y : ι → ℝ) (j : κ) :
    restrictedSingularEstimate X Ω N βStar y j =
      (restrictedSingularGain X Ω N *ᵥ y) j +
        ((1 - N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * singularInfoMatrix X Ω) *ᵥ βStar) j :=
  rfl

end SingularRestrictedDefs

private lemma mem_range_transpose_mulVec_of_ker_orthogonal {m κ : Type*} [Fintype m] [Fintype κ]
    (H : Matrix m κ ℝ) {w : κ → ℝ} (hw : ∀ x : κ → ℝ, H *ᵥ x = 0 → x ⬝ᵥ w = 0) :
    w ∈ Set.range Hᵀ.mulVec := by
  let u : m → ℝ := H.pinvᵀ *ᵥ w
  refine ⟨u, ?_⟩
  have hdiff : ∀ z : κ → ℝ, z ⬝ᵥ (w - Hᵀ *ᵥ u) = 0 := fun z ↦ by
    let x : κ → ℝ := z - (H.pinv * H) *ᵥ z
    have hHx : H *ᵥ x = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_pinv_mul_self, sub_self]
    have hx0 : x ⬝ᵥ w = 0 := hw x hHx
    rw [sub_dotProduct] at hx0
    have hproj : ((H.pinv * H) *ᵥ z) ⬝ᵥ w = z ⬝ᵥ (Hᵀ *ᵥ u) := by
      rw [mulVec_dotProduct_eq, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    rw [dotProduct_sub, ← hproj, hx0]
  exact (sub_eq_zero.mp (dotProduct_self_eq_zero.mp (hdiff (w - Hᵀ *ᵥ u)))).symm

private lemma nullBasis_transpose_mul_design_mul_nullspace {ι κ ν α q : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν]
    {X : Matrix ι κ ℝ} {A : Matrix ι α ℝ} {R : Matrix q κ ℝ} {N : Matrix κ ν ℝ}
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0}) :
    (Aᵀ * X) * N = 0 := by
  refine eq_zero_of_forall_mulVec_eq_zero fun c ↦ ?_
  have hHNc : Matrix.fromRows R (Aᵀ * X) *ᵥ (N *ᵥ c) = 0 := hN_range.subset ⟨c, rfl⟩
  rw [Matrix.fromRows_mulVec] at hHNc
  rw [← Matrix.mulVec_mulVec]; ext k; exact congrFun hHNc (Sum.inr k)

section ReducedMatrixPosDef

variable {ι κ ν α q : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype α]
variable {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ} {A : Matrix ι α ℝ}
variable {R : Matrix q κ ℝ} {N : Matrix κ ν ℝ}

/-- **Positive definiteness of the reduced singular-dispersion information matrix.** -/
theorem posDef_restrictedReducedMatrix (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec) :
    (restrictedReducedMatrix X Ω N).PosDef := by
  rw [(posSemidef_restrictedReducedMatrix X hΩ N).posDef_iff_mulVec_injective]
  intro c₁ c₂ hc
  refine sub_eq_zero.mp ?_
  let c : ν → ℝ := c₁ - c₂
  have hSc : restrictedReducedMatrix X Ω N *ᵥ c = 0 := by rw [Matrix.mulVec_sub, hc, sub_self]
  have hquad : (X *ᵥ (N *ᵥ c)) ⬝ᵥ (Ω.pinv *ᵥ (X *ᵥ (N *ᵥ c))) = 0 := by
    calc (X *ᵥ (N *ᵥ c)) ⬝ᵥ (Ω.pinv *ᵥ (X *ᵥ (N *ᵥ c)))
        = (N *ᵥ c) ⬝ᵥ (Xᵀ *ᵥ (Ω.pinv *ᵥ (X *ᵥ (N *ᵥ c)))) := mulVec_dotProduct_eq X _ _
      _ = c ⬝ᵥ (Nᵀ *ᵥ (Xᵀ *ᵥ (Ω.pinv *ᵥ (X *ᵥ (N *ᵥ c))))) := mulVec_dotProduct_eq N _ _
      _ = c ⬝ᵥ (restrictedReducedMatrix X Ω N *ᵥ c) := by
            simp only [restrictedReducedMatrix_def, singularInfoMatrix_def,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hSc, dotProduct_zero]
  obtain ⟨w, hw⟩ : X *ᵥ (N *ᵥ c) ∈ Set.range A.mulVec := by
    rw [hA]; exact (PosSemidef.dotProduct_pinv_mulVec_eq_zero_iff hΩ).mp hquad
  have hHNc : Matrix.fromRows R (Aᵀ * X) *ᵥ (N *ᵥ c) = 0 := hN_range.subset ⟨c, rfl⟩
  rw [Matrix.fromRows_mulVec] at hHNc
  have hRNc : R *ᵥ (N *ᵥ c) = 0 := by ext i; exact congrFun hHNc (Sum.inl i)
  have hATXNc : Aᵀ *ᵥ (X *ᵥ (N *ᵥ c)) = 0 := by
    rw [Matrix.mulVec_mulVec]; ext k; exact congrFun hHNc (Sum.inr k)
  have hAw0 : A *ᵥ w = 0 := dotProduct_self_eq_zero.mp <| by
    rw [mulVec_dotProduct_eq, hw, hATXNc, dotProduct_zero]
  have hRXNc : Matrix.fromRows R X *ᵥ (N *ᵥ c) = Matrix.fromRows R X *ᵥ 0 := by
    rw [Matrix.mulVec_zero, Matrix.fromRows_mulVec, hRNc, ← hw, hAw0]
    ext (_ | _) <;> rfl
  exact hN_inj (by rw [Matrix.mulVec_zero]; exact hId hRXNc)

/-- **Uniqueness for the projected restricted normal equations.** -/
theorem eq_of_restricted_projected_normal_eq (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {h : q ⊕ α → ℝ} {y : ι → ℝ} {b₁ b₂ : κ → ℝ}
    (hb₁ : Matrix.fromRows R (Aᵀ * X) *ᵥ b₁ = h ∧
      (Nᵀ * singularInfoMatrix X Ω) *ᵥ b₁ = (Nᵀ * Xᵀ * Ω.pinv) *ᵥ y)
    (hb₂ : Matrix.fromRows R (Aᵀ * X) *ᵥ b₂ = h ∧
      (Nᵀ * singularInfoMatrix X Ω) *ᵥ b₂ = (Nᵀ * Xᵀ * Ω.pinv) *ᵥ y) :
    b₁ = b₂ := by
  obtain ⟨c, hc⟩ : b₁ - b₂ ∈ Set.range N.mulVec := by
    rw [hN_range, Set.mem_ofPred_eq, Matrix.mulVec_sub, hb₁.1, hb₂.1, sub_self]
  have hSc : restrictedReducedMatrix X Ω N *ᵥ c = restrictedReducedMatrix X Ω N *ᵥ 0 := by
    rw [Matrix.mulVec_zero, restrictedReducedMatrix_def, ← Matrix.mulVec_mulVec, hc,
      Matrix.mulVec_sub, hb₁.2, hb₂.2, sub_self]
  have hc0 : c = 0 :=
    (posDef_restrictedReducedMatrix hΩ hA hN_inj hN_range hId).mulVec_injective hSc
  rw [hc0, Matrix.mulVec_zero] at hc
  exact sub_eq_zero.mp hc.symm

end ReducedMatrixPosDef

section HauptOberhoferGain

variable {ι κ ν α q : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν] [Fintype α]
variable {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ} {A : Matrix ι α ℝ}
variable {R : Matrix q κ ℝ} {N : Matrix κ ν ℝ}

/-- Under the standing Rao–Haupt–Oberhofer identifiability assumptions,
`restrictedReducedMatrix X Ω N` is invertible (`IsUnit`). -/
theorem isUnit_restrictedReducedMatrix (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec) :
    IsUnit (restrictedReducedMatrix X Ω N) :=
  (posDef_restrictedReducedMatrix hΩ hA hN_inj hN_range hId).isUnit

private lemma restrictedSingularGain_transpose_eq (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec) :
    (restrictedSingularGain X Ω N)ᵀ =
      Ω.pinv * X * N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ := by
  have hS := posDef_restrictedReducedMatrix hΩ hA hN_inj hN_range hId
  have hSinv : (restrictedReducedMatrix X Ω N)⁻¹ᵀ = (restrictedReducedMatrix X Ω N)⁻¹ :=
    (Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian).eq
  have hΩ_symm : Ω.IsSymm := Matrix.isHermitian_iff_isSymm.mp hΩ.isHermitian
  simp only [restrictedSingularGain_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    IsSymm.pinv_transpose hΩ_symm, hSinv, Matrix.mul_assoc]

/-- The canonical gain `restrictedSingularGain X Ω N` satisfies `L₀ * X * N = N`. -/
theorem restrictedSingularGain_mul_design_mul (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec) :
    restrictedSingularGain X Ω N * X * N = N := by
  have hdetS : IsUnit (restrictedReducedMatrix X Ω N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_restrictedReducedMatrix hΩ hA hN_inj hN_range hId)
  calc restrictedSingularGain X Ω N * X * N
      = N * ((restrictedReducedMatrix X Ω N)⁻¹ * restrictedReducedMatrix X Ω N) := by
          simp only [restrictedSingularGain_def, restrictedReducedMatrix_def,
            singularInfoMatrix_def, Matrix.mul_assoc]
    _ = N := by rw [Matrix.nonsing_inv_mul _ hdetS, Matrix.mul_one]

/-- **Dispersion matrix of the restricted singular-dispersion Gauss–Markov estimator.** -/
theorem restrictedSingularGain_mul_disp_mul_transpose (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec) :
    restrictedSingularGain X Ω N * Ω * (restrictedSingularGain X Ω N)ᵀ =
      N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ := by
  let S : Matrix ν ν ℝ := restrictedReducedMatrix X Ω N
  have hdetS : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_restrictedReducedMatrix hΩ hA hN_inj hN_range hId)
  calc restrictedSingularGain X Ω N * Ω * (restrictedSingularGain X Ω N)ᵀ
      = N * S⁻¹ * Nᵀ * Xᵀ * (Ω.pinv * Ω * Ω.pinv) * X * N * S⁻¹ * Nᵀ := by
          rw [restrictedSingularGain_transpose_eq hΩ hA hN_inj hN_range hId,
            restrictedSingularGain_def]; simp only [S, Matrix.mul_assoc]
    _ = N * (S⁻¹ * S) * S⁻¹ * Nᵀ := by
          rw [Matrix.pinv_mul_self_mul_pinv]
          simp only [S, restrictedReducedMatrix_def, singularInfoMatrix_def, Matrix.mul_assoc]
    _ = N * S⁻¹ * Nᵀ := by rw [Matrix.nonsing_inv_mul _ hdetS, Matrix.mul_one]

/-- **Cross-dispersion identity** for any nullspace-unbiased linear gain `L * X * N = N`. -/
theorem mul_disp_restrictedSingularGain_transpose (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {L : Matrix κ ι ℝ} (hL : L * X * N = N) :
    L * Ω * (restrictedSingularGain X Ω N)ᵀ = N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ := by
  have hΩ_symm : Ω.IsSymm := Matrix.isHermitian_iff_isSymm.mp hΩ.isHermitian
  have hATXN : Aᵀ * (X * N) = 0 := by
    rw [← Matrix.mul_assoc]; exact nullBasis_transpose_mul_design_mul_nullspace hN_range
  have hΩpinvXN : Ω * Ω.pinv * (X * N) = X * N :=
    IsSymm.mul_pinv_mul_eq_self hΩ_symm (fun v hv ↦ by rw [hA]; exact hv) hATXN
  calc L * Ω * (restrictedSingularGain X Ω N)ᵀ
      = L * ((Ω * Ω.pinv) * (X * N)) * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ := by
          rw [restrictedSingularGain_transpose_eq hΩ hA hN_inj hN_range hId]
          simp only [Matrix.mul_assoc]
    _ = (L * X * N) * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ := by
          rw [hΩpinvXN]; simp only [Matrix.mul_assoc]
    _ = N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ := by rw [hL]

/-- **Pythagorean dispersion-excess identity** for any nullspace-unbiased gain `L * X * N = N`. -/
theorem cov_sub_restrictedSingular_eq (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {L : Matrix κ ι ℝ} (hL : L * X * N = N) :
    L * Ω * Lᵀ - N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ =
      (L - restrictedSingularGain X Ω N) * Ω * (L - restrictedSingularGain X Ω N)ᵀ := by
  let S : Matrix ν ν ℝ := restrictedReducedMatrix X Ω N
  have hS := posDef_restrictedReducedMatrix hΩ hA hN_inj hN_range hId
  have hSinv : S⁻¹ᵀ = S⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian).eq
  have hΩ_symm : Ω.IsSymm := Matrix.isHermitian_iff_isSymm.mp hΩ.isHermitian
  have hcross₁ := mul_disp_restrictedSingularGain_transpose hΩ hA hN_inj hN_range hId hL
  have hcross₂ : restrictedSingularGain X Ω N * Ω * Lᵀ = N * S⁻¹ * Nᵀ := by
    simpa only [S, Matrix.transpose_mul, Matrix.transpose_transpose, hΩ_symm.eq, hSinv,
      Matrix.mul_assoc] using congrArg Matrix.transpose hcross₁
  have hself := restrictedSingularGain_mul_disp_mul_transpose hΩ hA hN_inj hN_range hId
  calc L * Ω * Lᵀ - N * S⁻¹ * Nᵀ
      = L * Ω * Lᵀ - L * Ω * (restrictedSingularGain X Ω N)ᵀ -
          restrictedSingularGain X Ω N * Ω * Lᵀ +
          restrictedSingularGain X Ω N * Ω * (restrictedSingularGain X Ω N)ᵀ := by
          rw [hcross₁, hcross₂, hself]; abel
    _ = (L - restrictedSingularGain X Ω N) * Ω * (L - restrictedSingularGain X Ω N)ᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub]; abel

/-- **Gauss–Markov positive-semidefinite optimality** in the restricted singular-dispersion
model. -/
theorem posSemidef_cov_sub_restrictedSingular (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {L : Matrix κ ι ℝ} (hL : L * X * N = N) :
    (L * Ω * Lᵀ - N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ).PosSemidef := by
  rw [cov_sub_restrictedSingular_eq hΩ hA hN_inj hN_range hId hL]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΩ.mul_mul_conjTranspose_same (L - restrictedSingularGain X Ω N)

/-- **Loewner-order optimality** of `restrictedSingularGain X Ω N`. -/
theorem le_loewner_restrictedSingular (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {L : Matrix κ ι ℝ} (hL : L * X * N = N) :
    N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ ≤ L * Ω * Lᵀ :=
  Matrix.le_iff.mpr (posSemidef_cov_sub_restrictedSingular hΩ hA hN_inj hN_range hId hL)

/-- **Complete matrix characterization of minimum-dispersion unbiased linear gains.** -/
theorem eq_cov_restrictedSingular_iff_exists_matrix (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec) {L : Matrix κ ι ℝ} :
    (L * X * N = N ∧ L * Ω * Lᵀ = N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ) ↔
      ∃ G : Matrix κ α ℝ, L = restrictedSingularGain X Ω N + G * Aᵀ := by
  let L₀ : Matrix κ ι ℝ := restrictedSingularGain X Ω N
  have hΩ_symm : Ω.IsSymm := Matrix.isHermitian_iff_isSymm.mp hΩ.isHermitian
  refine ⟨fun ⟨hLXN, hCov⟩ ↦ ?_, fun ⟨G, hLG⟩ ↦ ?_⟩
  · let Δ : Matrix κ ι ℝ := L - L₀
    have hΔΩΔ : Δ * Ω * Δᵀ = 0 := by
      have hexcess := cov_sub_restrictedSingular_eq hΩ hA hN_inj hN_range hId hLXN
      rwa [hCov, sub_self, eq_comm] at hexcess
    have hΩΔT : Ω * Δᵀ = 0 := by
      refine eq_zero_of_forall_mulVec_eq_zero fun v ↦ ?_
      rw [← Matrix.mulVec_mulVec]
      refine (hΩ.dotProduct_mulVec_zero_iff (x := Δᵀ *ᵥ v)).mp ?_
      rw [star_trivial]
      calc (Δᵀ *ᵥ v) ⬝ᵥ (Ω *ᵥ (Δᵀ *ᵥ v))
          = v ⬝ᵥ (Δᵀᵀ *ᵥ (Ω *ᵥ (Δᵀ *ᵥ v))) := mulVec_dotProduct_eq Δᵀ v _
        _ = v ⬝ᵥ ((Δ * Ω * Δᵀ) *ᵥ v) := by
              rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                Matrix.mul_assoc]
        _ = 0 := by rw [hΔΩΔ, Matrix.zero_mulVec, dotProduct_zero]
    refine ⟨Δ * A.pinvᵀ, ?_⟩
    have hGA : (Δ * A.pinvᵀ) * Aᵀ = Δ := by
      refine Matrix.transpose_inj.mp ?_
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, ← Matrix.mul_assoc]
      ext i j
      let d : ι → ℝ := fun k ↦ Δᵀ k j
      have hΩd : Ω *ᵥ d = 0 := by ext k; exact congrArg (fun M : Matrix ι κ ℝ ↦ M k j) hΩΔT
      obtain ⟨z, hz⟩ : d ∈ Set.range A.mulVec := by rw [hA]; exact hΩd
      have hcol : ((A * A.pinv) * Δᵀ) i j = ((A * A.pinv) *ᵥ d) i := rfl
      rw [hcol, ← hz, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self, hz]
    rw [hGA, add_sub_cancel]
  · subst hLG
    have hATXN := nullBasis_transpose_mul_design_mul_nullspace hN_range
    have hΩA : Ω * A = 0 :=
      eq_zero_of_forall_mulVec_eq_zero fun w ↦ by
        rw [← Matrix.mulVec_mulVec]; exact hA.subset ⟨w, rfl⟩
    have hATΩ : Aᵀ * Ω = 0 := by
      simpa only [Matrix.transpose_mul, hΩ_symm.eq, Matrix.transpose_zero] using
        congrArg Matrix.transpose hΩA
    refine ⟨?_, ?_⟩
    · calc (L₀ + G * Aᵀ) * X * N
          = L₀ * X * N + G * ((Aᵀ * X) * N) := by simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = N := by
              rw [restrictedSingularGain_mul_design_mul hΩ hA hN_inj hN_range hId,
                hATXN, Matrix.mul_zero, add_zero]
    · calc (L₀ + G * Aᵀ) * Ω * (L₀ + G * Aᵀ)ᵀ
          = (L₀ * Ω + G * (Aᵀ * Ω)) * (L₀ᵀ + A * Gᵀ) := by
              simp only [Matrix.add_mul, Matrix.transpose_add, Matrix.transpose_mul,
                Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = L₀ * Ω * L₀ᵀ + L₀ * (Ω * A) * Gᵀ := by
              rw [hATΩ, Matrix.mul_zero, add_zero, Matrix.mul_add]; simp only [Matrix.mul_assoc]
        _ = N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ := by
              rw [hΩA, Matrix.mul_zero, Matrix.zero_mul, add_zero,
                restrictedSingularGain_mul_disp_mul_transpose hΩ hA hN_inj hN_range hId]

end HauptOberhoferGain

section HauptOberhoferAffine

variable {ι κ ν α q : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  [Fintype α]
variable {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ} {A : Matrix ι α ℝ}
variable {R : Matrix q κ ℝ} {N : Matrix κ ν ℝ}

/-- **Solvability of the projected restricted normal equations.** -/
theorem restrictedSingularEstimate_solves (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {βStar : κ → ℝ} {h : q ⊕ α → ℝ}
    (hβStar : Matrix.fromRows R (Aᵀ * X) *ᵥ βStar = h) (y : ι → ℝ) :
    Matrix.fromRows R (Aᵀ * X) *ᵥ restrictedSingularEstimate X Ω N βStar y = h ∧
      (Nᵀ * singularInfoMatrix X Ω) *ᵥ restrictedSingularEstimate X Ω N βStar y =
        (Nᵀ * Xᵀ * Ω.pinv) *ᵥ y := by
  let S : Matrix ν ν ℝ := restrictedReducedMatrix X Ω N
  let d : ν → ℝ := S⁻¹ *ᵥ ((Nᵀ * Xᵀ * Ω.pinv) *ᵥ y - (Nᵀ * singularInfoMatrix X Ω) *ᵥ βStar)
  have hdetS : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_restrictedReducedMatrix hΩ hA hN_inj hN_range hId)
  have hb_eq : restrictedSingularEstimate X Ω N βStar y = βStar + N *ᵥ d := by
    simp only [restrictedSingularEstimate_def, restrictedSingularGain_def, S, d,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]; abel
  refine ⟨by rw [hb_eq, Matrix.mulVec_add, hβStar, hN_range.subset ⟨d, rfl⟩, add_zero], ?_⟩
  calc (Nᵀ * singularInfoMatrix X Ω) *ᵥ restrictedSingularEstimate X Ω N βStar y
      = (Nᵀ * singularInfoMatrix X Ω) *ᵥ βStar + (S * S⁻¹) *ᵥ
          ((Nᵀ * Xᵀ * Ω.pinv) *ᵥ y - (Nᵀ * singularInfoMatrix X Ω) *ᵥ βStar) := by
          rw [hb_eq, Matrix.mulVec_add]
          simp only [S, d, restrictedReducedMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (Nᵀ * Xᵀ * Ω.pinv) *ᵥ y := by
          rw [Matrix.mul_nonsing_inv _ hdetS, Matrix.one_mulVec, add_sub_cancel]

end HauptOberhoferAffine

/-- **Existence and uniqueness for the projected restricted normal equations.** -/
theorem restrictedSingularEstimate_unique {ι κ ν α q : Type*} [Fintype ι] [Fintype κ]
    [Fintype ν] [Fintype α] {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ} {A : Matrix ι α ℝ}
    {R : Matrix q κ ℝ} {N : Matrix κ ν ℝ} (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {βStar : κ → ℝ} {h : q ⊕ α → ℝ}
    (hβStar : Matrix.fromRows R (Aᵀ * X) *ᵥ βStar = h) (y : ι → ℝ) :
    ∃! b : κ → ℝ,
      Matrix.fromRows R (Aᵀ * X) *ᵥ b = h ∧
        (Nᵀ * singularInfoMatrix X Ω) *ᵥ b = (Nᵀ * Xᵀ * Ω.pinv) *ᵥ y := by
  classical
  have hsol := restrictedSingularEstimate_solves hΩ hA hN_inj hN_range hId hβStar y
  exact ⟨restrictedSingularEstimate X Ω N βStar y, hsol,
    fun b hb ↦ eq_of_restricted_projected_normal_eq hΩ hA hN_inj hN_range hId hb hsol⟩

section HauptOberhoferAffineMore

variable {ι κ ν α q : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  [Fintype α]
variable {X : Matrix ι κ ℝ} {Ω : Matrix ι ι ℝ} {A : Matrix ι α ℝ}
variable {R : Matrix q κ ℝ} {N : Matrix κ ν ℝ}

/-- Characterization of `restrictedSingularEstimate X Ω N βStar y` by the projected restricted
normal equations. -/
theorem eq_restrictedSingularEstimate_iff (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {βStar : κ → ℝ} {h : q ⊕ α → ℝ}
    (hβStar : Matrix.fromRows R (Aᵀ * X) *ᵥ βStar = h) (y : ι → ℝ) {b : κ → ℝ} :
    b = restrictedSingularEstimate X Ω N βStar y ↔
      Matrix.fromRows R (Aᵀ * X) *ᵥ b = h ∧
        (Nᵀ * singularInfoMatrix X Ω) *ᵥ b = (Nᵀ * Xᵀ * Ω.pinv) *ᵥ y := by
  have hsol := restrictedSingularEstimate_solves hΩ hA hN_inj hN_range hId hβStar y
  exact ⟨fun hb ↦ hb ▸ hsol,
    fun hb ↦ eq_of_restricted_projected_normal_eq hΩ hA hN_inj hN_range hId hb hsol⟩

/-- **Invariance with respect to the particular solution `βStar`.** -/
theorem restrictedSingularEstimate_congr_betaStar (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {β₁ β₂ : κ → ℝ} {h : q ⊕ α → ℝ}
    (hβ₁ : Matrix.fromRows R (Aᵀ * X) *ᵥ β₁ = h)
    (hβ₂ : Matrix.fromRows R (Aᵀ * X) *ᵥ β₂ = h) (y : ι → ℝ) :
    restrictedSingularEstimate X Ω N β₁ y = restrictedSingularEstimate X Ω N β₂ y :=
  eq_of_restricted_projected_normal_eq hΩ hA hN_inj hN_range hId
    (restrictedSingularEstimate_solves hΩ hA hN_inj hN_range hId hβ₁ y)
    (restrictedSingularEstimate_solves hΩ hA hN_inj hN_range hId hβ₂ y)

/-- **Lagrangian KKT saddle-point solvability** with explicit multiplier
`lam = ((H * Hᵀ).pinv * H) *ᵥ ((Xᵀ * Ω.pinv) *ᵥ y - singularInfoMatrix X Ω *ᵥ b)`. -/
theorem restrictedSingularEstimate_lagrangian [Fintype q] (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {βStar : κ → ℝ} {h : q ⊕ α → ℝ}
    (hβStar : Matrix.fromRows R (Aᵀ * X) *ᵥ βStar = h) (y : ι → ℝ) :
    let H := Matrix.fromRows R (Aᵀ * X)
    let b := restrictedSingularEstimate X Ω N βStar y
    let lam := ((H * Hᵀ).pinv * H) *ᵥ ((Xᵀ * Ω.pinv) *ᵥ y - singularInfoMatrix X Ω *ᵥ b)
    singularInfoMatrix X Ω *ᵥ b + Hᵀ *ᵥ lam = (Xᵀ * Ω.pinv) *ᵥ y ∧ H *ᵥ b = h := by
  let H : Matrix (q ⊕ α) κ ℝ := Matrix.fromRows R (Aᵀ * X)
  let b : κ → ℝ := restrictedSingularEstimate X Ω N βStar y
  let w : κ → ℝ := (Xᵀ * Ω.pinv) *ᵥ y - singularInfoMatrix X Ω *ᵥ b
  have hsol := restrictedSingularEstimate_solves hΩ hA hN_inj hN_range hId hβStar y
  have hNTw : Nᵀ *ᵥ w = 0 := by
    change Nᵀ *ᵥ ((Xᵀ * Ω.pinv) *ᵥ y - singularInfoMatrix X Ω *ᵥ b) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      hsol.2, sub_self]
  have hw_orth : ∀ x : κ → ℝ, H *ᵥ x = 0 → x ⬝ᵥ w = 0 := fun x hx ↦ by
    obtain ⟨c, rfl⟩ : x ∈ Set.range N.mulVec := by rw [hN_range]; exact hx
    rw [mulVec_dotProduct_eq, hNTw, dotProduct_zero]
  obtain ⟨u, hu⟩ := mem_range_transpose_mulVec_of_ker_orthogonal H hw_orth
  have hHlam : Hᵀ *ᵥ (((H * Hᵀ).pinv * H) *ᵥ w) = w := by
    calc Hᵀ *ᵥ (((H * Hᵀ).pinv * H) *ᵥ w)
        = (Hᵀ * (H * Hᵀ).pinv * H * Hᵀ) *ᵥ u := by
            rw [← hu]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = w := by rw [PaperLib.Matrix.transpose_mul_pinv_self_mul_transpose, hu]
  exact ⟨by rw [hHlam, add_sub_cancel], hsol.1⟩

/-- **Estimation-error representation on the restricted parameter manifold.** -/
theorem restrictedSingularEstimate_sub_true (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {β βStar : κ → ℝ} {h : q ⊕ α → ℝ}
    (hβ : Matrix.fromRows R (Aᵀ * X) *ᵥ β = h)
    (hβStar : Matrix.fromRows R (Aᵀ * X) *ᵥ βStar = h) (u : ι → ℝ) :
    restrictedSingularEstimate X Ω N βStar (X *ᵥ β + u) - β =
      restrictedSingularGain X Ω N *ᵥ u := by
  rw [restrictedSingularEstimate_congr_betaStar hΩ hA hN_inj hN_range hId hβStar hβ (X *ᵥ β + u),
    restrictedSingularEstimate_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec]
  have hGX : restrictedSingularGain X Ω N * X =
      N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * singularInfoMatrix X Ω := by
    simp only [restrictedSingularGain_def, singularInfoMatrix_def, Matrix.mul_assoc]
  rw [hGX]; abel

/-- **Exact noiseless recovery** on the restricted parameter manifold. -/
theorem restrictedSingularEstimate_noiseless (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {β βStar : κ → ℝ} {h : q ⊕ α → ℝ}
    (hβ : Matrix.fromRows R (Aᵀ * X) *ᵥ β = h)
    (hβStar : Matrix.fromRows R (Aᵀ * X) *ᵥ βStar = h) :
    restrictedSingularEstimate X Ω N βStar (X *ᵥ β) = β := by
  have herr := restrictedSingularEstimate_sub_true hΩ hA hN_inj hN_range hId hβ hβStar 0
  rwa [add_zero, Matrix.mulVec_zero, sub_eq_zero] at herr

/-- **Rao–Haupt–Oberhofer BAUE affine representation theorem.** -/
theorem baue_affine_representation_iff (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {βStar : κ → ℝ} {r : q → ℝ} {g : α → ℝ}
    (hβStar : Matrix.fromRows R (Aᵀ * X) *ᵥ βStar = Sum.elim r g)
    {L : Matrix κ ι ℝ} {l : κ → ℝ} :
    (L * X * N = N ∧ l = (1 - L * X) *ᵥ βStar ∧
      L * Ω * Lᵀ = N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ) ↔
      ∃ G : Matrix κ α ℝ,
        L = restrictedSingularGain X Ω N + G * Aᵀ ∧
          l = (1 - N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * singularInfoMatrix X Ω) *ᵥ βStar -
            G *ᵥ g := by
  have hATXg : (Aᵀ * X) *ᵥ βStar = g := by
    rw [Matrix.fromRows_mulVec] at hβStar; ext k; exact congrFun hβStar (Sum.inr k)
  have hL₀X : restrictedSingularGain X Ω N * X =
      N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * singularInfoMatrix X Ω := by
    simp only [restrictedSingularGain_def, singularInfoMatrix_def, Matrix.mul_assoc]
  have hl_rewrite : ∀ G : Matrix κ α ℝ,
      (1 - (restrictedSingularGain X Ω N + G * Aᵀ) * X) *ᵥ βStar =
        (1 - N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * singularInfoMatrix X Ω) *ᵥ βStar -
          G *ᵥ g := fun G ↦ by
    rw [Matrix.add_mul, sub_add_eq_sub_sub, Matrix.sub_mulVec, hL₀X, Matrix.mul_assoc G Aᵀ X,
      ← Matrix.mulVec_mulVec, hATXg]
  refine ⟨fun ⟨hLXN, hl, hCov⟩ ↦ ?_, fun ⟨G, hLG, hlG⟩ ↦ ?_⟩
  · obtain ⟨G, hLG⟩ :=
      (eq_cov_restrictedSingular_iff_exists_matrix hΩ hA hN_inj hN_range hId).mp ⟨hLXN, hCov⟩
    exact ⟨G, hLG, by rw [hl, hLG, hl_rewrite]⟩
  · obtain ⟨hLXN, hCov⟩ :=
      (eq_cov_restrictedSingular_iff_exists_matrix hΩ hA hN_inj hN_range hId).mpr ⟨G, hLG⟩
    exact ⟨hLXN, by rw [hlG, hLG, hl_rewrite], hCov⟩

/-- Every affine BAUE representative parameterized by `G : Matrix κ α ℝ` agrees identically with
`restrictedSingularEstimate X Ω N βStar y` on the model-consistent hyperplane `Aᵀ *ᵥ y = g`. -/
theorem restrictedSingularGain_add_mul_transpose_eval_eq
    (X : Matrix ι κ ℝ) (Ω : Matrix ι ι ℝ) (N : Matrix κ ν ℝ)
    (G : Matrix κ α ℝ) (βStar : κ → ℝ) {g : α → ℝ} {y : ι → ℝ} (hy : Aᵀ *ᵥ y = g) :
    ((restrictedSingularGain X Ω N + G * Aᵀ) *ᵥ y +
      ((1 - N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * singularInfoMatrix X Ω) *ᵥ βStar -
        G *ᵥ g)) =
      restrictedSingularEstimate X Ω N βStar y := by
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hy, restrictedSingularEstimate_def]; abel

/-- Every affine BAUE `(L, l)` evaluates to `restrictedSingularEstimate X Ω N βStar y` for every
observation `y` satisfying `Aᵀ *ᵥ y = g`. -/
theorem baue_eval_eq_restrictedSingularEstimate (hΩ : Ω.PosSemidef)
    (hA : Set.range A.mulVec = {v : ι → ℝ | Ω *ᵥ v = 0}) (hN_inj : Function.Injective N.mulVec)
    (hN_range : Set.range N.mulVec = {β : κ → ℝ | Matrix.fromRows R (Aᵀ * X) *ᵥ β = 0})
    (hId : Function.Injective (Matrix.fromRows R X).mulVec)
    {βStar : κ → ℝ} {r : q → ℝ} {g : α → ℝ}
    (hβStar : Matrix.fromRows R (Aᵀ * X) *ᵥ βStar = Sum.elim r g)
    {L : Matrix κ ι ℝ} {l : κ → ℝ}
    (hBAUE : L * X * N = N ∧ l = (1 - L * X) *ᵥ βStar ∧
      L * Ω * Lᵀ = N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ)
    {y : ι → ℝ} (hy : Aᵀ *ᵥ y = g) :
    L *ᵥ y + l = restrictedSingularEstimate X Ω N βStar y := by
  obtain ⟨G, rfl, rfl⟩ :=
    (baue_affine_representation_iff hΩ hA hN_inj hN_range hId hβStar).mp hBAUE
  exact restrictedSingularGain_add_mul_transpose_eval_eq X Ω N G βStar hy

end HauptOberhoferAffineMore

/-! ### Concrete collinear `3 × 2` design and singular `3 × 3` dispersion witnesses -/

section RestrictedWitnesses

private lemma rank_eq_card_iff_mulVec_inj_real {m n : Type*} [Finite m] [Fintype n]
    (L : Matrix m n ℝ) : L.rank = Fintype.card n ↔ Function.Injective L.mulVec := by
  classical
  have := Fintype.ofFinite m
  exact (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card L).symm.trans
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective L)

private def gmRestrictedDesignWitness : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1], ![1, 1], ![0, 0]]

private def gmRestrictedDispWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(1 : ℝ), 1, 0]

private def gmRestrictedNullBasisWitness : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![![(0 : ℝ)], ![0], ![1]]

private def gmRestrictedMatrixWitness : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 0]]

private def gmRestrictedNullspaceWitness : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![(0 : ℝ)], ![1]]

private lemma nullBasis_transpose_mul_design_witness :
    gmRestrictedNullBasisWitnessᵀ * gmRestrictedDesignWitness = 0 := by
  ext i j; fin_cases i; fin_cases j <;>
    simp [gmRestrictedNullBasisWitness, gmRestrictedDesignWitness, Matrix.mul_apply,
      Fin.sum_univ_three]

/- `gmRestrictedDesignWitness` is collinear of exact rank `1 < 2`. -/
example :
    gmRestrictedDesignWitness.rank = 1 ∧ ¬ Function.Injective gmRestrictedDesignWitness.mulVec := by
  have hnotinj : ¬ Function.Injective gmRestrictedDesignWitness.mulVec := fun hinj ↦ by
    have hcol : gmRestrictedDesignWitness *ᵥ ![(1 : ℝ), -1] =
        gmRestrictedDesignWitness *ᵥ ![0, 0] := by
      ext i; fin_cases i <;> simp [gmRestrictedDesignWitness, Matrix.mulVec, dotProduct]
    have heq := congrFun (hinj hcol) 0; norm_num at heq
  refine ⟨le_antisymm ?_ ?_, hnotinj⟩
  · have hne2 : gmRestrictedDesignWitness.rank ≠ 2 := fun hr2 ↦
      hnotinj ((rank_eq_card_iff_mulVec_inj_real _).mp (hr2.trans (Fintype.card_fin 2).symm))
    have hle2 : gmRestrictedDesignWitness.rank ≤ 2 := by
      simpa using gmRestrictedDesignWitness.rank_le_card_width
    omega
  · let c₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
    have hXc : Function.Injective (gmRestrictedDesignWitness * c₀).mulVec := by
      intro u v huv; ext j; fin_cases j
      simpa [gmRestrictedDesignWitness, c₀, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congrFun huv 0
    have hr1 : (gmRestrictedDesignWitness * c₀).rank = 1 := by
      simpa using (rank_eq_card_iff_mulVec_inj_real _).mpr hXc
    exact hr1 ▸ Matrix.rank_mul_le_left _ _

private theorem posSemidef_gmRestrictedDispWitness : gmRestrictedDispWitness.PosSemidef := by
  rw [gmRestrictedDispWitness, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/- `gmRestrictedDispWitness` is singular (`¬ IsUnit`) of exact rank `2 < 3`. -/
example :
    gmRestrictedDispWitness.rank = 2 ∧ ¬ IsUnit gmRestrictedDispWitness := by
  have hnotu : ¬ IsUnit gmRestrictedDispWitness := fun hu ↦ by
    have hdet : gmRestrictedDispWitness.det = 0 := by
      simp [gmRestrictedDispWitness, Matrix.det_diagonal, Fin.prod_univ_three]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero hdet
  refine ⟨le_antisymm ?_ ?_, hnotu⟩
  · have hnot3 : gmRestrictedDispWitness.rank ≠ 3 := fun hr3 ↦ by
      have hinj := (rank_eq_card_iff_mulVec_inj_real _).mp (hr3.trans (Fintype.card_fin 3).symm)
      have hker : gmRestrictedDispWitness *ᵥ ![(0 : ℝ), 0, 1] =
          gmRestrictedDispWitness *ᵥ ![0, 0, 0] := by
        ext i; fin_cases i <;> simp [gmRestrictedDispWitness, Matrix.mulVec_diagonal]
      have h2 := congrFun (hinj hker) 2; norm_num at h2
    have hle3 : gmRestrictedDispWitness.rank ≤ 3 := by
      simpa using gmRestrictedDispWitness.rank_le_card_width
    omega
  · let E : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]
    have hΩE : gmRestrictedDispWitness * E = E := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gmRestrictedDispWitness, E, Matrix.mul_apply, Fin.sum_univ_three]
    have hEinj : Function.Injective E.mulVec := by
      intro u v huv; ext j; fin_cases j
      · simpa [E, Matrix.mulVec, dotProduct] using congrFun huv 0
      · simpa [E, Matrix.mulVec, dotProduct] using congrFun huv 1
    have hErank : E.rank = 2 := by simpa using (rank_eq_card_iff_mulVec_inj_real _).mpr hEinj
    calc 2 = (gmRestrictedDispWitness * E).rank := by rw [hΩE, hErank]
      _ ≤ gmRestrictedDispWitness.rank := Matrix.rank_mul_le_left _ _

private theorem pinv_gmRestrictedDispWitness :
    gmRestrictedDispWitness.pinv = gmRestrictedDispWitness := by
  have hmul : gmRestrictedDispWitness * gmRestrictedDispWitness = gmRestrictedDispWitness := by
    rw [gmRestrictedDispWitness, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff, hmul, hmul]
  exact ⟨rfl, rfl, posSemidef_gmRestrictedDispWitness.isHermitian,
    posSemidef_gmRestrictedDispWitness.isHermitian⟩

private theorem range_gmRestrictedNullBasisWitness :
    Set.range gmRestrictedNullBasisWitness.mulVec =
      {v : Fin 3 → ℝ | gmRestrictedDispWitness *ᵥ v = 0} := by
  ext v; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hv ↦ ⟨![v 2], ?_⟩⟩
  · rintro ⟨c, rfl⟩
    ext i
    rw [gmRestrictedDispWitness, Matrix.mulVec_diagonal, Pi.zero_apply]
    fin_cases i <;> simp [gmRestrictedNullBasisWitness, Matrix.mulVec, dotProduct]
  · have hv0 : v 0 = 0 := by
      simpa [gmRestrictedDispWitness, Matrix.mulVec_diagonal] using congrFun hv 0
    have hv1 : v 1 = 0 := by
      simpa [gmRestrictedDispWitness, Matrix.mulVec_diagonal] using congrFun hv 1
    ext i; fin_cases i <;> simp [gmRestrictedNullBasisWitness, Matrix.mulVec, dotProduct, hv0, hv1]

private theorem mulVec_injective_gmRestrictedNullspaceWitness :
    Function.Injective gmRestrictedNullspaceWitness.mulVec := by
  intro u v huv; ext j; fin_cases j
  simpa [gmRestrictedNullspaceWitness, Matrix.mulVec, dotProduct] using congrFun huv 1

private theorem range_gmRestrictedNullspaceWitness :
    Set.range gmRestrictedNullspaceWitness.mulVec =
      {β : Fin 2 → ℝ |
        Matrix.fromRows gmRestrictedMatrixWitness
          (gmRestrictedNullBasisWitnessᵀ * gmRestrictedDesignWitness) *ᵥ β = 0} := by
  ext β
  simp only [Set.mem_range, Set.mem_ofPred_eq, nullBasis_transpose_mul_design_witness,
    Matrix.fromRows_mulVec, Matrix.zero_mulVec]
  refine ⟨?_, fun hβ ↦ ⟨![β 1], ?_⟩⟩
  · rintro ⟨c, rfl⟩; ext (i | i) <;> fin_cases i <;>
      simp [gmRestrictedMatrixWitness, gmRestrictedNullspaceWitness, dotProduct]
  · have hβ0 : β 0 = 0 := by
      simpa [gmRestrictedMatrixWitness, Matrix.mulVec, dotProduct] using congrFun hβ (Sum.inl 0)
    ext j; fin_cases j <;> simp [gmRestrictedNullspaceWitness, Matrix.mulVec, dotProduct, hβ0]

private theorem mulVec_injective_fromRows_gmRestrictedWitness :
    Function.Injective
      (Matrix.fromRows gmRestrictedMatrixWitness gmRestrictedDesignWitness).mulVec := by
  intro u v huv; simp only [Matrix.fromRows_mulVec] at huv
  have h0 : u 0 = v 0 := by
    simpa [gmRestrictedMatrixWitness, Matrix.mulVec, dotProduct] using congrFun huv (Sum.inl 0)
  have h01 : u 0 + u 1 = v 0 + v 1 := by
    simpa [gmRestrictedDesignWitness, Matrix.mulVec, dotProduct] using congrFun huv (Sum.inr 0)
  ext j; fin_cases j
  · exact h0
  · exact add_left_cancel (h0 ▸ h01)

/- The unrestricted singular information matrix `Xᵀ * Ω.pinv * X` of the witness is singular. -/
example :
    ¬ IsUnit (singularInfoMatrix gmRestrictedDesignWitness gmRestrictedDispWitness) := by
  intro hu
  have hinfo : singularInfoMatrix gmRestrictedDesignWitness gmRestrictedDispWitness =
      Matrix.of ![![(2 : ℝ), 2], ![2, 2]] := by
    rw [singularInfoMatrix_def, pinv_gmRestrictedDispWitness]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [gmRestrictedDesignWitness, gmRestrictedDispWitness, Matrix.mul_apply,
        Fin.sum_univ_three]
  rw [hinfo] at hu
  have hdet : (Matrix.of ![![(2 : ℝ), 2], ![2, 2]]).det = 0 := by norm_num [Matrix.det_fin_two]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero hdet

/- Explicit computation `restrictedReducedMatrix X Ω N = Matrix.of ![![2]]` on the witness. -/
example :
    restrictedReducedMatrix gmRestrictedDesignWitness gmRestrictedDispWitness
      gmRestrictedNullspaceWitness = Matrix.of ![![(2 : ℝ)]] := by
  rw [restrictedReducedMatrix_def, singularInfoMatrix_def, pinv_gmRestrictedDispWitness]
  ext i j; fin_cases i; fin_cases j
  norm_num [gmRestrictedDesignWitness, gmRestrictedDispWitness, gmRestrictedNullspaceWitness,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

/- Non-vacuity witness for `PaperLib.ProbabilityTheory.posDef_restrictedReducedMatrix`. -/
example :
    (restrictedReducedMatrix gmRestrictedDesignWitness gmRestrictedDispWitness
      gmRestrictedNullspaceWitness).PosDef :=
  posDef_restrictedReducedMatrix posSemidef_gmRestrictedDispWitness
    range_gmRestrictedNullBasisWitness mulVec_injective_gmRestrictedNullspaceWitness
    range_gmRestrictedNullspaceWitness mulVec_injective_fromRows_gmRestrictedWitness

/- Non-vacuity witness for exact noiseless recovery on the collinear singular-dispersion model. -/
example (r₀ β₁ : ℝ) :
    restrictedSingularEstimate gmRestrictedDesignWitness gmRestrictedDispWitness
      gmRestrictedNullspaceWitness ![r₀, 0]
      (gmRestrictedDesignWitness *ᵥ ![r₀, β₁]) = ![r₀, β₁] := by
  have hβ : ∀ b : ℝ, Matrix.fromRows gmRestrictedMatrixWitness
      (gmRestrictedNullBasisWitnessᵀ * gmRestrictedDesignWitness) *ᵥ ![r₀, b] =
      Sum.elim ![r₀] ![0] := fun b ↦ by
    rw [nullBasis_transpose_mul_design_witness, Matrix.fromRows_mulVec, Matrix.zero_mulVec]
    ext (i | i) <;> fin_cases i <;> simp [gmRestrictedMatrixWitness]
  exact restrictedSingularEstimate_noiseless posSemidef_gmRestrictedDispWitness
    range_gmRestrictedNullBasisWitness mulVec_injective_gmRestrictedNullspaceWitness
    range_gmRestrictedNullspaceWitness mulVec_injective_fromRows_gmRestrictedWitness
    (hβ β₁) (hβ 0)

/- Sharpness and hyperplane-separation witness for BAUE representations: choosing nonzero
`G = Matrix.of ![![1], ![0]]` produces an alternative BAUE `(L, l)` agreeing with
`restrictedSingularEstimate` on `Aᵀ *ᵥ y = ![0]` while disagreeing off that hyperplane. -/
example (r₀ : ℝ) :
    let X := gmRestrictedDesignWitness
    let Ω := gmRestrictedDispWitness
    let A := gmRestrictedNullBasisWitness
    let N := gmRestrictedNullspaceWitness
    let βStar : Fin 2 → ℝ := ![r₀, 0]
    let g : Fin 1 → ℝ := ![0]
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
    let L := restrictedSingularGain X Ω N + G * Aᵀ
    let l := (1 - N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ * singularInfoMatrix X Ω) *ᵥ βStar -
      G *ᵥ g
    (L * X * N = N ∧ l = (1 - L * X) *ᵥ βStar ∧
      L * Ω * Lᵀ = N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ) ∧
    (∀ y : Fin 3 → ℝ, Aᵀ *ᵥ y = g → L *ᵥ y + l = restrictedSingularEstimate X Ω N βStar y) ∧
    L *ᵥ ![(0 : ℝ), 0, 1] + l ≠ restrictedSingularEstimate X Ω N βStar ![(0 : ℝ), 0, 1] := by
  intro X Ω A N βStar g G L l
  have hβStar : Matrix.fromRows gmRestrictedMatrixWitness (Aᵀ * X) *ᵥ βStar =
      Sum.elim ![r₀] g := by
    rw [show Aᵀ * X = 0 from nullBasis_transpose_mul_design_witness,
      Matrix.fromRows_mulVec, Matrix.zero_mulVec]
    ext (i | i) <;> fin_cases i <;> simp [βStar, g, gmRestrictedMatrixWitness]
  have hBAUE : L * X * N = N ∧ l = (1 - L * X) *ᵥ βStar ∧
      L * Ω * Lᵀ = N * (restrictedReducedMatrix X Ω N)⁻¹ * Nᵀ :=
    (baue_affine_representation_iff posSemidef_gmRestrictedDispWitness
      range_gmRestrictedNullBasisWitness mulVec_injective_gmRestrictedNullspaceWitness
      range_gmRestrictedNullspaceWitness mulVec_injective_fromRows_gmRestrictedWitness
      hβStar).mpr ⟨G, rfl, rfl⟩
  refine ⟨hBAUE, fun y hy ↦
    baue_eval_eq_restrictedSingularEstimate posSemidef_gmRestrictedDispWitness
      range_gmRestrictedNullBasisWitness mulVec_injective_gmRestrictedNullspaceWitness
      range_gmRestrictedNullspaceWitness mulVec_injective_fromRows_gmRestrictedWitness
      hβStar hBAUE hy, ?_⟩
  intro heq
  have hdiff : ((L *ᵥ ![(0 : ℝ), 0, 1] + l) -
      restrictedSingularEstimate X Ω N βStar ![(0 : ℝ), 0, 1]) 0 = 0 := by
    rw [heq, sub_self, Pi.zero_apply]
  have hcalc : ((L *ᵥ ![(0 : ℝ), 0, 1] + l) -
      restrictedSingularEstimate X Ω N βStar ![(0 : ℝ), 0, 1]) =
      G *ᵥ (Aᵀ *ᵥ ![(0 : ℝ), 0, 1] - g) := by
    simp only [L, l, restrictedSingularEstimate_def, Matrix.add_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]; abel
  rw [hcalc] at hdiff
  norm_num [G, A, g, gmRestrictedNullBasisWitness, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Fin.sum_univ_three] at hdiff

end RestrictedWitnesses

end PaperLib.ProbabilityTheory
