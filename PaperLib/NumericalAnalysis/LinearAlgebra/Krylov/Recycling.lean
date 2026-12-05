module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Krylov Subspace Recycling, GCRO-DR Deflation, and Petrov–Galerkin Harmonic Ritz Pairs

Algebraic, variational, and spectral foundations for Krylov subspace recycling and deflated
restarting over real or complex Euclidean spaces (`[RCLike 𝕜]`):

1. **Recycled basis pairs, minimum-residual updates, and oblique deflation
   (`Matrix.IsRecycledPair`, `Matrix.recycledUpdate`, `Matrix.recycledResidual`,
   `Matrix.deflatedOperator`)**: recycled search/image pairs $(U, C)$ satisfying $A U = C$ and
   $C^* C = I_J$, affine minimum-residual update $x_1 = x_0 + U C^* r_0$, projected residual
   $r_1 = r_0 - C C^* r_0$, orthogonal complementarity $C^* r_1 = 0$, exact Pythagorean residual
   and least-squares excess identities, Hermitian idempotence and spectral norm contractivity of
   $I - C C^*$, kernel and residual annihilation on $\mathrm{ran}(U)$ and $\mathrm{ran}(A U)$,
   and constructive realization from thin QR factorizations $A \widetilde{Y} = Q R$.
2. **GCRO-DR augmented search/test bases and block Hessenberg compression
   (`Matrix.gcrodrVHat`, `Matrix.gcrodrWHat`, `Matrix.gcrodrGHat`)**: Parks–de Sturler–Mackey–
   Johnson–Maiti (2006) augmented factorization $A \widehat{V} = \widehat{W} \underline{G}$,
   column orthonormality $\widehat{W}^* \widehat{W} = I$, cross-Gram block formula for
   $\widehat{W}^* \widehat{V}$, Pythagorean residual splitting and isometric compression onto
   $\underline{G}$, and cycle-end thin-QR subspace updates.
3. **Petrov–Galerkin harmonic Ritz pairs (`Matrix.IsHarmonicRitzPair`)**: nonvanishing
   $\theta \ne 0$ and inverted Galerkin Ritz duality for nonsingular $A$, exact equivalence on
   $\mathrm{ran}(\widehat{V})$ with the GCRO-DR generalized eigenvalue pencil
   $\underline{G}^* \underline{G} z = \theta\, \underline{G}^* \widehat{W}^* \widehat{V} z$,
   Morgan's rank-one perturbation characterization for standard Arnoldi decompositions, and
   concrete `Fin 2` and `Fin 3` benchmark and separation witnesses.

## Main declarations

- `Matrix.IsRecycledPair`, `Matrix.recycledUpdate`, `Matrix.recycledResidual`,
  `Matrix.deflatedOperator`, `Matrix.IsRecycledPair.linearResidual_recycledUpdate`,
  `Matrix.IsUnitaryCols.conjTranspose_toEuclideanLin_recycledResidual`,
  `Matrix.IsUnitaryCols.inner_recycledResidual_eq_zero`,
  `Matrix.IsUnitaryCols.norm_recycledResidual_sq_add`,
  `Matrix.IsUnitaryCols.norm_recycledResidual_le`,
  `Matrix.IsRecycledPair.conjTranspose_toEuclideanLin_recycledResidual`,
  `Matrix.IsRecycledPair.inner_recycledResidual_eq_zero`,
  `Matrix.IsRecycledPair.norm_recycledResidual_sq_add`,
  `Matrix.IsRecycledPair.norm_recycledResidual_le`,
  `Matrix.IsRecycledPair.norm_linearResidual_add_sq_eq`,
  `Matrix.IsRecycledPair.norm_linearResidual_recycledUpdate_le`,
  `Matrix.IsRecycledPair.isLeast_norm_linearResidual_recycledUpdate`,
  `Matrix.IsRecycledPair.deflatedOperator_mul_eq_zero`,
  `Matrix.isHermitian_one_sub_mul_conjTranspose`,
  `Matrix.IsUnitaryCols.one_sub_mul_conjTranspose_mul_self`,
  `Matrix.IsUnitaryCols.l2_opNorm_one_sub_mul_conjTranspose_le_one`,
  `Matrix.IsRecycledPair.recycledResidual_add_mul_toEuclideanLin`,
  `Matrix.IsRecycledPair.recycledResidual_toEuclideanLin_eq_zero`,
  `Matrix.isRecycledPair_of_qr`, `Matrix.range_mul_inv_toEuclideanLin`,
  `Matrix.isRecycledPair_and_range_eq_of_qr`.
- `Matrix.gcrodrVHat`, `Matrix.gcrodrWHat`, `Matrix.gcrodrGHat`, `Matrix.mul_gcrodrVHat_eq`,
  `Matrix.IsRecycledPair.mul_gcrodrVHat_eq`, `Matrix.isUnitaryCols_gcrodrWHat`,
  `Matrix.conjTranspose_gcrodrWHat_mul_gcrodrVHat`, `Matrix.norm_gcrodr_residual_sq_eq`,
  `Matrix.norm_gcrodr_residual_eq_compressed`,
  `Matrix.forall_norm_gcrodr_residual_le_iff_isLeastSquaresSol`,
  `Matrix.isRecycledPair_gcrodr_qr_update`.
- `Matrix.IsHarmonicRitzPair`, `Matrix.IsHarmonicRitzPair.theta_ne_zero`,
  `Matrix.IsHarmonicRitzPair.inner_inv_toEuclideanLin_sub_inv_smul`,
  `Matrix.isHarmonicRitzPair_range_iff_pencil`, `Matrix.isHarmonicRitzPair_arnoldi_iff_rankOne`,
  `Matrix.exists_isRecycledPair_fin_two`, `Matrix.exists_not_isRecycledPair_fin_two`,
  `Matrix.exists_isHarmonicRitzPair_fin_two`, `Matrix.exists_gcrodr_augmented_fin_two`,
  `Matrix.exists_gcrodr_augmented_fin_three`.
-/

public section

namespace Matrix

open scoped Matrix InnerProductSpace

/-! ### 1. Recycled basis pairs, minimum-residual updates, and deflated operators -/

section RecycledPairAlgebraic
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq J] [RCLike 𝕜]

/-- A pair `(U, C)` in `Matrix I J 𝕜` is a *recycled basis pair* for `A : Matrix I I 𝕜` if
`A * U = C` and `C` has orthonormal columns (`Cᴴ * C = 1`). -/
def IsRecycledPair (A : Matrix I I 𝕜) (U C : Matrix I J 𝕜) : Prop :=
  A * U = C ∧ C.IsUnitaryCols

/-- Definitional expansion of `Matrix.IsRecycledPair`. -/
theorem isRecycledPair_def (A : Matrix I I 𝕜) (U C : Matrix I J 𝕜) :
    A.IsRecycledPair U C ↔ A * U = C ∧ C.IsUnitaryCols := by rfl

/-- Characterization of `Matrix.IsRecycledPair`. -/
theorem isRecycledPair_iff {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜} :
    A.IsRecycledPair U C ↔ A * U = C ∧ C.IsUnitaryCols := by rfl

/-- First projection of `Matrix.IsRecycledPair`: `A * U = C`. -/
theorem IsRecycledPair.mul_eq {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) : A * U = C := hUC.1

/-- Second projection of `Matrix.IsRecycledPair`: `C.IsUnitaryCols`. -/
theorem IsRecycledPair.isUnitaryCols {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) : C.IsUnitaryCols := hUC.2

/-- In any recycled basis pair `(U, C)`, left multiplication of coordinate vectors by `U` is
injective. -/
theorem IsRecycledPair.mulVec_injective [Fintype J] {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) : Function.Injective U.mulVec := fun x y hxy ↦ by
  apply hUC.2.mulVec_injective; rw [← hUC.1, ← mulVec_mulVec, ← mulVec_mulVec, hxy]

end RecycledPairAlgebraic

section DeflatedOperator
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [RCLike 𝕜]

/-- The left-deflated matrix `(1 - C * Cᴴ) * A` annihilating the recycled image space spanned by the
columns of `C`. -/
def deflatedOperator (A : Matrix I I 𝕜) (C : Matrix I J 𝕜) : Matrix I I 𝕜 := (1 - C * Cᴴ) * A

/-- Definitional formula for `Matrix.deflatedOperator`. -/
theorem deflatedOperator_def (A : Matrix I I 𝕜) (C : Matrix I J 𝕜) :
    deflatedOperator A C = (1 - C * Cᴴ) * A := by rfl

@[simp, grind =] theorem deflatedOperator_zero_left (C : Matrix I J 𝕜) :
    deflatedOperator (0 : Matrix I I 𝕜) C = 0 := by simp [deflatedOperator_def]

@[simp, grind =] theorem deflatedOperator_zero_right (A : Matrix I I 𝕜) :
    deflatedOperator A (0 : Matrix I J 𝕜) = A := by simp [deflatedOperator_def]
end DeflatedOperator

section ProjectorHermitian
variable {I J 𝕜 : Type*} [DecidableEq I] [Fintype J] [RCLike 𝕜]

/-- For every rectangular matrix `C : Matrix I J 𝕜`, `1 - C * Cᴴ` is Hermitian. -/
theorem isHermitian_one_sub_mul_conjTranspose (C : Matrix I J 𝕜) :
    (1 - C * Cᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose]

end ProjectorHermitian

section RecycledRangeAndQR
variable {I J 𝕜 : Type*} [Fintype J] [DecidableEq J] [RCLike 𝕜]

/-- Right multiplication by the inverse of a nonsingular matrix `R` preserves the Euclidean range
of `Y`. -/
theorem range_mul_inv_toEuclideanLin (Y : Matrix I J 𝕜) {R : Matrix J J 𝕜} (hR : IsUnit R) :
    LinearMap.range (Y * R⁻¹).toEuclideanLin = LinearMap.range Y.toEuclideanLin := by
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨R⁻¹.toEuclideanLin z, by simp [toEuclideanLin, toLpLin_mul_same]⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨R.toEuclideanLin z, ?_⟩
    change ((Y * R⁻¹).toEuclideanLin ∘ₗ R.toEuclideanLin) z = Y.toEuclideanLin z
    rw [toEuclideanLin, ← toLpLin_mul_same, Matrix.mul_assoc, nonsing_inv_mul R hdet,
      Matrix.mul_one]

section FintypeI
variable [Fintype I]

/-- In any recycled basis pair `(U, C)`, `U.toEuclideanLin` is injective on `EuclideanSpace 𝕜 J`. -/
theorem IsRecycledPair.toEuclideanLin_injective {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) : Function.Injective U.toEuclideanLin := by
  intro x y hxy
  exact WithLp.ofLp_injective 2 (hUC.mulVec_injective (congrArg (WithLp.ofLp (p := 2)) hxy))

/-- **Thin-QR construction of a recycled basis pair**: if `A * Y = Q * R`, `Q.IsUnitaryCols`, and
`IsUnit R`, then `(Y * R⁻¹, Q)` is a recycled basis pair for `A`. -/
theorem isRecycledPair_of_qr {A : Matrix I I 𝕜} {Y Q : Matrix I J 𝕜} {R : Matrix J J 𝕜}
    (hQR : A * Y = Q * R) (hQ : Q.IsUnitaryCols) (hR : IsUnit R) :
    A.IsRecycledPair (Y * R⁻¹) Q := by
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  refine ⟨?_, hQ⟩
  rw [← Matrix.mul_assoc, hQR, Matrix.mul_assoc, mul_nonsing_inv R hdet, Matrix.mul_one]

/-- Combined thin-QR realization theorem: if `A * Y = Q * R`, `Q.IsUnitaryCols`, and `IsUnit R`,
then `A.IsRecycledPair (Y * R⁻¹) Q` and `ran(Y * R⁻¹) = ran(Y)`. -/
theorem isRecycledPair_and_range_eq_of_qr {A : Matrix I I 𝕜} {Y Q : Matrix I J 𝕜}
    {R : Matrix J J 𝕜} (hQR : A * Y = Q * R) (hQ : Q.IsUnitaryCols) (hR : IsUnit R) :
    A.IsRecycledPair (Y * R⁻¹) Q ∧
      LinearMap.range (Y * R⁻¹).toEuclideanLin = LinearMap.range Y.toEuclideanLin :=
  ⟨isRecycledPair_of_qr hQR hQ hR, range_mul_inv_toEuclideanLin Y hR⟩

end FintypeI
end RecycledRangeAndQR

section RecycledEuclideanDefs
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]

/-- The affine minimum-residual recycled update `x₀ + U (Cᴴ r₀)` on `EuclideanSpace 𝕜 I`. -/
noncomputable def recycledUpdate (U C : Matrix I J 𝕜) (x₀ r₀ : EuclideanSpace 𝕜 I) :
    EuclideanSpace 𝕜 I :=
  x₀ + U.toEuclideanLin (Cᴴ.toEuclideanLin r₀)

/-- Definitional formula for `Matrix.recycledUpdate`. -/
theorem recycledUpdate_def (U C : Matrix I J 𝕜) (x₀ r₀ : EuclideanSpace 𝕜 I) :
    recycledUpdate U C x₀ r₀ = x₀ + U.toEuclideanLin (Cᴴ.toEuclideanLin r₀) := by rfl

@[simp, grind =] theorem recycledUpdate_zero_residual (U C : Matrix I J 𝕜)
    (x₀ : EuclideanSpace 𝕜 I) : recycledUpdate U C x₀ 0 = x₀ := by simp [recycledUpdate_def]

@[simp, grind =] theorem recycledUpdate_zero_left (C : Matrix I J 𝕜)
    (x₀ r₀ : EuclideanSpace 𝕜 I) : recycledUpdate (0 : Matrix I J 𝕜) C x₀ r₀ = x₀ := by
  simp [recycledUpdate_def]

@[simp, grind =] theorem recycledUpdate_zero_right (U : Matrix I J 𝕜)
    (x₀ r₀ : EuclideanSpace 𝕜 I) : recycledUpdate U (0 : Matrix I J 𝕜) x₀ r₀ = x₀ := by
  simp [recycledUpdate_def]

/-- The recycled residual `r₀ - C (Cᴴ r₀)` obtained by orthogonally projecting `r₀` off the column
space of `C`. -/
noncomputable def recycledResidual (C : Matrix I J 𝕜) (r₀ : EuclideanSpace 𝕜 I) :
    EuclideanSpace 𝕜 I :=
  r₀ - C.toEuclideanLin (Cᴴ.toEuclideanLin r₀)

/-- Definitional formula for `Matrix.recycledResidual`. -/
theorem recycledResidual_def (C : Matrix I J 𝕜) (r₀ : EuclideanSpace 𝕜 I) :
    recycledResidual C r₀ = r₀ - C.toEuclideanLin (Cᴴ.toEuclideanLin r₀) := by rfl

@[simp, grind =] theorem recycledResidual_zero (C : Matrix I J 𝕜) :
    recycledResidual C 0 = 0 := by simp [recycledResidual_def]

@[simp, grind =] theorem recycledResidual_zero_matrix (r₀ : EuclideanSpace 𝕜 I) :
    recycledResidual (0 : Matrix I J 𝕜) r₀ = r₀ := by simp [recycledResidual_def]

/-- Operator-form identity `recycledResidual C r₀ = (1 - C * Cᴴ).toEuclideanLin r₀`. -/
theorem recycledResidual_eq_one_sub_mul_toEuclideanLin (C : Matrix I J 𝕜)
    (r₀ : EuclideanSpace 𝕜 I) :
    recycledResidual C r₀ = (1 - C * Cᴴ).toEuclideanLin r₀ := by
  rw [recycledResidual_def, map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one,
    LinearMap.id_apply, toLpLin_mul_same, LinearMap.comp_apply]

/-! ### 2. Optimality, projection geometry, deflation annihilation, and thin-QR construction -/

/-- Action of `A.toEuclideanLin` on `U.toEuclideanLin z` for a recycled pair `(U, C)`. -/
theorem IsRecycledPair.toEuclideanLin_toEuclideanLin {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) (z : EuclideanSpace 𝕜 J) :
    A.toEuclideanLin (U.toEuclideanLin z) = C.toEuclideanLin z := by
  rw [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hUC.1]

/-- **Exact residual update**: the linear residual at
`recycledUpdate U C x₀ (A.linearResidual b x₀)` equals
`recycledResidual C (A.linearResidual b x₀)`. -/
theorem IsRecycledPair.linearResidual_recycledUpdate {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) (b x₀ : EuclideanSpace 𝕜 I) :
    A.linearResidual b (recycledUpdate U C x₀ (A.linearResidual b x₀)) =
      recycledResidual C (A.linearResidual b x₀) := by
  set r₀ := A.linearResidual b x₀
  rw [A.linearResidual_def b, recycledUpdate_def, map_add, hUC.toEuclideanLin_toEuclideanLin,
    sub_add_eq_sub_sub, ← A.linearResidual_def b x₀, ← recycledResidual_def]

/-- **Compressed residual orthogonality**: `Cᴴ (recycledResidual C r₀) = 0` for any recycled pair
`(U, C)`. -/
theorem IsRecycledPair.conjTranspose_toEuclideanLin_recycledResidual {A : Matrix I I 𝕜}
    {U C : Matrix I J 𝕜} (hUC : A.IsRecycledPair U C) (r₀ : EuclideanSpace 𝕜 I) :
    Cᴴ.toEuclideanLin (recycledResidual C r₀) = 0 := by
  rw [recycledResidual_def, map_sub, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    isUnitaryCols_iff.mp hUC.2, toLpLin_one, LinearMap.id_apply, sub_self]

/-- **Euclidean Galerkin orthogonality**: `recycledResidual C r₀` is orthogonal to `ran(C)`. -/
theorem IsRecycledPair.inner_recycledResidual_eq_zero {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) (r₀ : EuclideanSpace 𝕜 I) (z : EuclideanSpace 𝕜 J) :
    ⟪C.toEuclideanLin z, recycledResidual C r₀⟫_𝕜 = 0 := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    hUC.conjTranspose_toEuclideanLin_recycledResidual, inner_zero_right]

/-- **Pythagorean residual norm decomposition**:
`‖recycledResidual C r₀‖ ^ 2 + ‖Cᴴ r₀‖ ^ 2 = ‖r₀‖ ^ 2`. -/
theorem IsRecycledPair.norm_recycledResidual_sq_add {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) (r₀ : EuclideanSpace 𝕜 I) :
    ‖recycledResidual C r₀‖ ^ 2 + ‖Cᴴ.toEuclideanLin r₀‖ ^ 2 = ‖r₀‖ ^ 2 := by
  rw [recycledResidual_def, add_comm, ← hUC.2.norm_sq_eq_add_norm_sq_sub_proj r₀]

/-- **Residual norm contractivity**: `‖recycledResidual C r₀‖ ≤ ‖r₀‖`. -/
theorem IsRecycledPair.norm_recycledResidual_le {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) (r₀ : EuclideanSpace 𝕜 I) :
    ‖recycledResidual C r₀‖ ≤ ‖r₀‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← hUC.norm_recycledResidual_sq_add r₀]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Exact quadratic excess identity over `x₀ + ran(U)`**:
`‖b - A(x₀ + U z)‖ ^ 2 = ‖b - A x₁‖ ^ 2 + ‖Cᴴ r₀ - z‖ ^ 2`. -/
theorem IsRecycledPair.norm_linearResidual_add_sq_eq {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) (b x₀ : EuclideanSpace 𝕜 I) (z : EuclideanSpace 𝕜 J) :
    ‖A.linearResidual b (x₀ + U.toEuclideanLin z)‖ ^ 2 =
      ‖A.linearResidual b (recycledUpdate U C x₀ (A.linearResidual b x₀))‖ ^ 2 +
        ‖Cᴴ.toEuclideanLin (A.linearResidual b x₀) - z‖ ^ 2 := by
  set r₀ := A.linearResidual b x₀
  set d := Cᴴ.toEuclideanLin r₀ - z
  have hsplit : A.linearResidual b (x₀ + U.toEuclideanLin z) =
      recycledResidual C r₀ + C.toEuclideanLin d := by
    rw [A.linearResidual_def b (x₀ + U.toEuclideanLin z), map_add,
      hUC.toEuclideanLin_toEuclideanLin, sub_add_eq_sub_sub, ← A.linearResidual_def b x₀,
      recycledResidual_def]
    simp only [r₀, d, map_sub]
    abel
  have horth : ⟪recycledResidual C r₀, C.toEuclideanLin d⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, hUC.inner_recycledResidual_eq_zero r₀ d, map_zero]
  rw [hUC.linearResidual_recycledUpdate, hsplit, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
    hUC.2.norm_toEuclideanLin d]

/-- **Affine least-squares optimality of `recycledUpdate`**: for every `z : EuclideanSpace 𝕜 J`,
`‖b - A x₁‖ ≤ ‖b - A(x₀ + U z)‖`. -/
theorem IsRecycledPair.norm_linearResidual_recycledUpdate_le {A : Matrix I I 𝕜}
    {U C : Matrix I J 𝕜} (hUC : A.IsRecycledPair U C) (b x₀ : EuclideanSpace 𝕜 I)
    (z : EuclideanSpace 𝕜 J) :
    ‖A.linearResidual b (recycledUpdate U C x₀ (A.linearResidual b x₀))‖ ≤
      ‖A.linearResidual b (x₀ + U.toEuclideanLin z)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hUC.norm_linearResidual_add_sq_eq b x₀ z]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **`IsLeast` formulation of recycled minimum-residual optimality** over `x₀ + ran(U)`. -/
theorem IsRecycledPair.isLeast_norm_linearResidual_recycledUpdate {A : Matrix I I 𝕜}
    {U C : Matrix I J 𝕜} (hUC : A.IsRecycledPair U C) (b x₀ : EuclideanSpace 𝕜 I) :
    IsLeast (Set.range fun z : EuclideanSpace 𝕜 J ↦
        ‖A.linearResidual b (x₀ + U.toEuclideanLin z)‖)
      ‖A.linearResidual b (recycledUpdate U C x₀ (A.linearResidual b x₀))‖ :=
  ⟨⟨Cᴴ.toEuclideanLin (A.linearResidual b x₀), rfl⟩,
    by rintro _ ⟨z, rfl⟩; exact hUC.norm_linearResidual_recycledUpdate_le b x₀ z⟩

/-- **Uniqueness of the recycled minimum-residual coefficient**: `x₀ + U z` attains the minimum
residual norm on `x₀ + ran(U)` if and only if `z = Cᴴ (b - A x₀)`. -/
theorem IsRecycledPair.norm_linearResidual_add_eq_iff {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) (b x₀ : EuclideanSpace 𝕜 I) (z : EuclideanSpace 𝕜 J) :
    ‖A.linearResidual b (x₀ + U.toEuclideanLin z)‖ =
      ‖A.linearResidual b (recycledUpdate U C x₀ (A.linearResidual b x₀))‖ ↔
        z = Cᴴ.toEuclideanLin (A.linearResidual b x₀) := by
  refine ⟨fun heq ↦ ?_, fun hz ↦ by rw [hz, ← recycledUpdate_def]⟩
  have hsq := hUC.norm_linearResidual_add_sq_eq b x₀ z
  rw [heq] at hsq
  have hzero : ‖Cᴴ.toEuclideanLin (A.linearResidual b x₀) - z‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm

/-- For any `C : Matrix I J 𝕜` with unitary columns, the complementary projector `1 - C * Cᴴ` is
idempotent. -/
theorem IsUnitaryCols.one_sub_mul_conjTranspose_mul_self {C : Matrix I J 𝕜}
    (hC : C.IsUnitaryCols) : (1 - C * Cᴴ) * (1 - C * Cᴴ) = 1 - C * Cᴴ := by
  have hCC : C * Cᴴ * (C * Cᴴ) = C * Cᴴ := by
    calc C * Cᴴ * (C * Cᴴ) = C * (Cᴴ * C) * Cᴴ := by simp only [Matrix.mul_assoc]
      _ = C * Cᴴ := by rw [isUnitaryCols_iff.mp hC, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hCC, sub_self, sub_zero]

/-- Projector idempotence `(1 - C * Cᴴ) * (1 - C * Cᴴ) = 1 - C * Cᴴ` for a recycled pair. -/
theorem IsRecycledPair.one_sub_mul_conjTranspose_mul_self {A : Matrix I I 𝕜}
    {U C : Matrix I J 𝕜} (hUC : A.IsRecycledPair U C) :
    (1 - C * Cᴴ) * (1 - C * Cᴴ) = 1 - C * Cᴴ :=
  hUC.2.one_sub_mul_conjTranspose_mul_self

open scoped Matrix.Norms.L2Operator in
/-- **Spectral operator-norm contractivity**: when `C.IsUnitaryCols`, `‖1 - C * Cᴴ‖ ≤ 1` in the
Euclidean operator norm. -/
theorem IsUnitaryCols.l2_opNorm_one_sub_mul_conjTranspose_le_one {C : Matrix I J 𝕜}
    (hC : C.IsUnitaryCols) : ‖1 - C * Cᴴ‖ ≤ 1 := by
  have hpair : (1 : Matrix I I 𝕜).IsRecycledPair C C := ⟨Matrix.one_mul C, hC⟩
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ ?_
  rw [one_mul]
  change ‖(1 - C * Cᴴ).toEuclideanLin r‖ ≤ ‖r‖
  rw [← recycledResidual_eq_one_sub_mul_toEuclideanLin]
  exact hpair.norm_recycledResidual_le r

open scoped Matrix.Norms.L2Operator in
/-- Spectral operator-norm bound `‖1 - C * Cᴴ‖ ≤ 1` for a recycled pair `(U, C)`. -/
theorem IsRecycledPair.l2_opNorm_one_sub_mul_conjTranspose_le_one {A : Matrix I I 𝕜}
    {U C : Matrix I J 𝕜} (hUC : A.IsRecycledPair U C) : ‖1 - C * Cᴴ‖ ≤ 1 :=
  hUC.2.l2_opNorm_one_sub_mul_conjTranspose_le_one

/-- **Deflated subspace annihilation**: `deflatedOperator A C * U = 0` for any recycled pair
`(U, C)`. -/
theorem IsRecycledPair.deflatedOperator_mul_eq_zero {A : Matrix I I 𝕜} {U C : Matrix I J 𝕜}
    (hUC : A.IsRecycledPair U C) : deflatedOperator A C * U = 0 := by
  rw [deflatedOperator_def, Matrix.mul_assoc, hUC.1, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, isUnitaryCols_iff.mp hUC.2, Matrix.mul_one, sub_self]

/-- **Residual invariance modulo `ran(A * U)`**: adding `A (U z)` to `w` leaves
`recycledResidual C` unchanged. -/
theorem IsRecycledPair.recycledResidual_add_mul_toEuclideanLin {A : Matrix I I 𝕜}
    {U C : Matrix I J 𝕜} (hUC : A.IsRecycledPair U C) (z : EuclideanSpace 𝕜 J)
    (w : EuclideanSpace 𝕜 I) :
    recycledResidual C (A.toEuclideanLin (U.toEuclideanLin z) + w) = recycledResidual C w := by
  have hann : (1 - C * Cᴴ).toEuclideanLin (A.toEuclideanLin (U.toEuclideanLin z)) = 0 := by
    change (((1 - C * Cᴴ).toEuclideanLin ∘ₗ A.toEuclideanLin) ∘ₗ U.toEuclideanLin) z = 0
    rw [toEuclideanLin, ← toLpLin_mul_same, ← toLpLin_mul_same, ← deflatedOperator_def,
      hUC.deflatedOperator_mul_eq_zero, map_zero, LinearMap.zero_apply]
  rw [recycledResidual_eq_one_sub_mul_toEuclideanLin,
    recycledResidual_eq_one_sub_mul_toEuclideanLin, map_add, hann, zero_add]

/-- **Exact residual annihilation on `ran(A * U)`**: `recycledResidual C (A (U z)) = 0`. -/
theorem IsRecycledPair.recycledResidual_toEuclideanLin_eq_zero {A : Matrix I I 𝕜}
    {U C : Matrix I J 𝕜} (hUC : A.IsRecycledPair U C) (z : EuclideanSpace 𝕜 J) :
    recycledResidual C (A.toEuclideanLin (U.toEuclideanLin z)) = 0 := by
  simpa using hUC.recycledResidual_add_mul_toEuclideanLin z 0

end RecycledEuclideanDefs

/-! ### 3. GCRO-DR augmented basis matrices, residual compression, and QR subspace updates -/

section GCRODRDefs
variable {I 𝕜 : Type*}

/-- The GCRO-DR augmented search basis `[U * D, V.firstCols]` of size `I × (Fin k ⊕ Fin d)`. -/
def gcrodrVHat [RCLike 𝕜] {k d : ℕ} (U : Matrix I (Fin k) 𝕜) (D : Matrix (Fin k) (Fin k) 𝕜)
    (V : Matrix I (Fin (d + 1)) 𝕜) : Matrix I (Fin k ⊕ Fin d) 𝕜 :=
  Matrix.fromCols (U * D) V.firstCols

/-- Definitional expansion of `Matrix.gcrodrVHat`. -/
theorem gcrodrVHat_def [RCLike 𝕜] {k d : ℕ} (U : Matrix I (Fin k) 𝕜)
    (D : Matrix (Fin k) (Fin k) 𝕜) (V : Matrix I (Fin (d + 1)) 𝕜) :
    gcrodrVHat U D V = Matrix.fromCols (U * D) V.firstCols := by rfl

@[simp, grind =] theorem gcrodrVHat_apply_inl [RCLike 𝕜] {k d : ℕ} (U : Matrix I (Fin k) 𝕜)
    (D : Matrix (Fin k) (Fin k) 𝕜) (V : Matrix I (Fin (d + 1)) 𝕜) (i : I) (j : Fin k) :
    gcrodrVHat U D V i (Sum.inl j) = (U * D) i j := by rfl

@[simp, grind =] theorem gcrodrVHat_apply_inr [RCLike 𝕜] {k d : ℕ} (U : Matrix I (Fin k) 𝕜)
    (D : Matrix (Fin k) (Fin k) 𝕜) (V : Matrix I (Fin (d + 1)) 𝕜) (i : I) (j : Fin d) :
    gcrodrVHat U D V i (Sum.inr j) = V i j.castSucc := by simp [gcrodrVHat_def]

/-- The GCRO-DR augmented test basis `[C, V]` of size `I × (Fin k ⊕ Fin (d + 1))`. -/
def gcrodrWHat {k d : ℕ} (C : Matrix I (Fin k) 𝕜) (V : Matrix I (Fin (d + 1)) 𝕜) :
    Matrix I (Fin k ⊕ Fin (d + 1)) 𝕜 :=
  Matrix.fromCols C V

/-- Definitional expansion of `Matrix.gcrodrWHat`. -/
theorem gcrodrWHat_def {k d : ℕ} (C : Matrix I (Fin k) 𝕜) (V : Matrix I (Fin (d + 1)) 𝕜) :
    gcrodrWHat C V = Matrix.fromCols C V := by rfl

@[simp, grind =] theorem gcrodrWHat_apply_inl {k d : ℕ} (C : Matrix I (Fin k) 𝕜)
    (V : Matrix I (Fin (d + 1)) 𝕜) (i : I) (j : Fin k) :
    gcrodrWHat C V i (Sum.inl j) = C i j := by rfl

@[simp, grind =] theorem gcrodrWHat_apply_inr {k d : ℕ} (C : Matrix I (Fin k) 𝕜)
    (V : Matrix I (Fin (d + 1)) 𝕜) (i : I) (j : Fin (d + 1)) :
    gcrodrWHat C V i (Sum.inr j) = V i j := by rfl

/-- The GCRO-DR block compression matrix `fromBlocks D B 0 H` of size
`(Fin k ⊕ Fin (d + 1)) × (Fin k ⊕ Fin d)`. -/
def gcrodrGHat [Zero 𝕜] {k d : ℕ} (D : Matrix (Fin k) (Fin k) 𝕜) (B : Matrix (Fin k) (Fin d) 𝕜)
    (H : Matrix (Fin (d + 1)) (Fin d) 𝕜) :
    Matrix (Fin k ⊕ Fin (d + 1)) (Fin k ⊕ Fin d) 𝕜 :=
  Matrix.fromBlocks D B 0 H

/-- Definitional expansion of `Matrix.gcrodrGHat`. -/
theorem gcrodrGHat_def [Zero 𝕜] {k d : ℕ} (D : Matrix (Fin k) (Fin k) 𝕜)
    (B : Matrix (Fin k) (Fin d) 𝕜) (H : Matrix (Fin (d + 1)) (Fin d) 𝕜) :
    gcrodrGHat D B H = Matrix.fromBlocks D B 0 H := by rfl

@[simp, grind =] theorem gcrodrGHat_apply_inl_inl [Zero 𝕜] {k d : ℕ}
    (D : Matrix (Fin k) (Fin k) 𝕜) (B : Matrix (Fin k) (Fin d) 𝕜)
    (H : Matrix (Fin (d + 1)) (Fin d) 𝕜) (i j : Fin k) :
    gcrodrGHat D B H (Sum.inl i) (Sum.inl j) = D i j := by rfl

@[simp, grind =] theorem gcrodrGHat_apply_inl_inr [Zero 𝕜] {k d : ℕ}
    (D : Matrix (Fin k) (Fin k) 𝕜) (B : Matrix (Fin k) (Fin d) 𝕜)
    (H : Matrix (Fin (d + 1)) (Fin d) 𝕜) (i : Fin k) (j : Fin d) :
    gcrodrGHat D B H (Sum.inl i) (Sum.inr j) = B i j := by rfl

@[simp, grind =] theorem gcrodrGHat_apply_inr_inl [Zero 𝕜] {k d : ℕ}
    (D : Matrix (Fin k) (Fin k) 𝕜) (B : Matrix (Fin k) (Fin d) 𝕜)
    (H : Matrix (Fin (d + 1)) (Fin d) 𝕜) (i : Fin (d + 1)) (j : Fin k) :
    gcrodrGHat D B H (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem gcrodrGHat_apply_inr_inr [Zero 𝕜] {k d : ℕ}
    (D : Matrix (Fin k) (Fin k) 𝕜) (B : Matrix (Fin k) (Fin d) 𝕜)
    (H : Matrix (Fin (d + 1)) (Fin d) 𝕜) (i : Fin (d + 1)) (j : Fin d) :
    gcrodrGHat D B H (Sum.inr i) (Sum.inr j) = H i j := by rfl

end GCRODRDefs

section GCRODRAlgebraic
variable {I 𝕜 : Type*} [Fintype I] [RCLike 𝕜]

/-- **Mutual column orthonormality of `gcrodrWHat`**: if `C.IsUnitaryCols`, `V.IsUnitaryCols`, and
`Cᴴ * V = 0`, then `(gcrodrWHat C V).IsUnitaryCols`. -/
theorem isUnitaryCols_gcrodrWHat {k d : ℕ} {C : Matrix I (Fin k) 𝕜}
    {V : Matrix I (Fin (d + 1)) 𝕜} (hC : C.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (hCV : Cᴴ * V = 0) : (gcrodrWHat C V).IsUnitaryCols := by
  have hVC : Vᴴ * C = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hCV
  rw [isUnitaryCols_iff, gcrodrWHat_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul_fromCols, isUnitaryCols_iff.mp hC, isUnitaryCols_iff.mp hV, hCV, hVC,
    fromBlocks_one]

/-- **Cross-Gram block formula for `(gcrodrWHat C V)ᴴ * gcrodrVHat U D V`**: when `Cᴴ * V = 0`,
the top-right `Fin k × Fin d` block vanishes. -/
theorem conjTranspose_gcrodrWHat_mul_gcrodrVHat {k d : ℕ} (U C : Matrix I (Fin k) 𝕜)
    (D : Matrix (Fin k) (Fin k) 𝕜) {V : Matrix I (Fin (d + 1)) 𝕜} (hCV : Cᴴ * V = 0) :
    (gcrodrWHat C V)ᴴ * gcrodrVHat U D V =
      Matrix.fromBlocks (Cᴴ * (U * D)) 0 (Vᴴ * (U * D)) (Vᴴ * V.firstCols) := by
  have hCV_first : Cᴴ * V.firstCols = 0 := by
    rw [mul_firstCols, hCV, firstCols_zero]
  rw [gcrodrWHat_def, gcrodrVHat_def, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mul_fromCols, hCV_first]

/-- **Exact GCRO-DR augmented Arnoldi identity**: whenever `A * U = C`, `B = Cᴴ * A * V.firstCols`,
and `(1 - C * Cᴴ) * A * V.firstCols = V * H`, one has
`A * gcrodrVHat U D V = gcrodrWHat C V * gcrodrGHat D B H`. -/
theorem mul_gcrodrVHat_eq [DecidableEq I] {k d : ℕ} {A : Matrix I I 𝕜}
    {U C : Matrix I (Fin k) 𝕜} (D : Matrix (Fin k) (Fin k) 𝕜)
    {V : Matrix I (Fin (d + 1)) 𝕜} {B : Matrix (Fin k) (Fin d) 𝕜}
    {H : Matrix (Fin (d + 1)) (Fin d) 𝕜}
    (hAU : A * U = C) (hB : B = Cᴴ * A * V.firstCols)
    (hDefl : (1 - C * Cᴴ) * A * V.firstCols = V * H) :
    A * gcrodrVHat U D V = gcrodrWHat C V * gcrodrGHat D B H := by
  rw [gcrodrVHat_def, gcrodrWHat_def, gcrodrGHat_def, mul_fromCols, fromCols_mul_fromBlocks,
    ← Matrix.mul_assoc A U D, hAU, Matrix.mul_zero, add_zero, hB, ← hDefl]
  congr 1
  calc A * V.firstCols
      = 1 * (A * V.firstCols) := (Matrix.one_mul _).symm
    _ = (C * Cᴴ + (1 - C * Cᴴ)) * (A * V.firstCols) := by rw [add_sub_cancel]
    _ = C * (Cᴴ * A * V.firstCols) + (1 - C * Cᴴ) * A * V.firstCols := by
        simp only [Matrix.add_mul, Matrix.mul_assoc]

/-- Specialization of `mul_gcrodrVHat_eq` to a recycled pair `hUC : A.IsRecycledPair U C` and a
rectangular Arnoldi decomposition `hAr : (deflatedOperator A C).IsRectArnoldi V H`. -/
theorem IsRecycledPair.mul_gcrodrVHat_eq [DecidableEq I] {k d : ℕ} {A : Matrix I I 𝕜}
    {U C : Matrix I (Fin k) 𝕜} (hUC : A.IsRecycledPair U C) (D : Matrix (Fin k) (Fin k) 𝕜)
    {V : Matrix I (Fin (d + 1)) 𝕜} {H : Matrix (Fin (d + 1)) (Fin d) 𝕜}
    (hAr : (deflatedOperator A C).IsRectArnoldi V H) :
    A * gcrodrVHat U D V = gcrodrWHat C V * gcrodrGHat D (Cᴴ * A * V.firstCols) H :=
  Matrix.mul_gcrodrVHat_eq D hUC.1 rfl
    (by simpa only [deflatedOperator_def] using (isRectArnoldi_iff.mp hAr).2.2)

end GCRODRAlgebraic

section GCRODRCompressionAndUpdate
variable {I M N 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Fintype N] [DecidableEq N] [RCLike 𝕜]

/-- **General Pythagorean residual decomposition for augmented bases**: when `W.IsUnitaryCols`,
`‖r - W (G y)‖ ^ 2 = ‖r - W (Wᴴ r)‖ ^ 2 + ‖Wᴴ r - G y‖ ^ 2`. -/
theorem norm_gcrodr_residual_sq_eq {W : Matrix I M 𝕜} (hW : W.IsUnitaryCols) (G : Matrix M N 𝕜)
    (r : EuclideanSpace 𝕜 I) (y : EuclideanSpace 𝕜 N) :
    ‖r - W.toEuclideanLin (G.toEuclideanLin y)‖ ^ 2 =
      ‖r - W.toEuclideanLin (Wᴴ.toEuclideanLin r)‖ ^ 2 +
        ‖Wᴴ.toEuclideanLin r - G.toEuclideanLin y‖ ^ 2 := by
  have hWW : Wᴴ.toEuclideanLin (W.toEuclideanLin (G.toEuclideanLin y)) = G.toEuclideanLin y := by
    change (Wᴴ.toEuclideanLin ∘ₗ W.toEuclideanLin) (G.toEuclideanLin y) = G.toEuclideanLin y
    rw [toEuclideanLin, ← toLpLin_mul_same, isUnitaryCols_iff.mp hW, toLpLin_one,
      LinearMap.id_apply]
  have hproj : Wᴴ.toEuclideanLin (r - W.toEuclideanLin (G.toEuclideanLin y)) =
      Wᴴ.toEuclideanLin r - G.toEuclideanLin y := by
    rw [map_sub, hWW]
  have hperp : (r - W.toEuclideanLin (G.toEuclideanLin y)) -
      W.toEuclideanLin (Wᴴ.toEuclideanLin (r - W.toEuclideanLin (G.toEuclideanLin y))) =
      r - W.toEuclideanLin (Wᴴ.toEuclideanLin r) := by
    rw [hproj, map_sub]
    abel
  rw [hW.norm_sq_eq_add_norm_sq_sub_proj (r - W.toEuclideanLin (G.toEuclideanLin y)), hperp,
    hproj, add_comm]

/-- **Isometric GCRO-DR residual compression**: when `W.IsUnitaryCols` and `r = W (Wᴴ r)` lies in
`ran(W)`, `‖r - W (G y)‖ = ‖Wᴴ r - G y‖`. -/
theorem norm_gcrodr_residual_eq_compressed {W : Matrix I M 𝕜} (hW : W.IsUnitaryCols)
    (G : Matrix M N 𝕜) {r : EuclideanSpace 𝕜 I} (hr : r = W.toEuclideanLin (Wᴴ.toEuclideanLin r))
    (y : EuclideanSpace 𝕜 N) :
    ‖r - W.toEuclideanLin (G.toEuclideanLin y)‖ = ‖Wᴴ.toEuclideanLin r - G.toEuclideanLin y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_gcrodr_residual_sq_eq hW G r y, sub_eq_zero.mpr hr, norm_zero, zero_pow two_ne_zero,
    zero_add]

/-- **GCRO-DR compressed least-squares equivalence**: when `W.IsUnitaryCols` and `r = W (Wᴴ r)`,
minimizing `‖r - W (G y)‖` over `y` is equivalent to `G.IsLeastSquaresSol (Wᴴ r) y`. -/
theorem forall_norm_gcrodr_residual_le_iff_isLeastSquaresSol {W : Matrix I M 𝕜}
    (hW : W.IsUnitaryCols) (G : Matrix M N 𝕜) {r : EuclideanSpace 𝕜 I}
    (hr : r = W.toEuclideanLin (Wᴴ.toEuclideanLin r)) (y : EuclideanSpace 𝕜 N) :
    (∀ z : EuclideanSpace 𝕜 N,
      ‖r - W.toEuclideanLin (G.toEuclideanLin y)‖ ≤
        ‖r - W.toEuclideanLin (G.toEuclideanLin z)‖) ↔
      G.IsLeastSquaresSol (Wᴴ.toEuclideanLin r) y := by
  simp only [norm_gcrodr_residual_eq_compressed hW G hr, isLeastSquaresSol_iff, norm_sub_rev]

end GCRODRCompressionAndUpdate

section GCRODRQRUpdate
variable {I M N K 𝕜 : Type*} [Fintype I] [Fintype M] [DecidableEq M] [Fintype N]
  [Fintype K] [DecidableEq K] [RCLike 𝕜]

/-- **Cycle-end GCRO-DR QR subspace update**: if `A * VHat = WHat * GHat`, `WHat.IsUnitaryCols`,
`GHat * P = Q * R`, `Q.IsUnitaryCols`, and `IsUnit R`, then
`A.IsRecycledPair (VHat * P * R⁻¹) (WHat * Q)`. -/
theorem isRecycledPair_gcrodr_qr_update {A : Matrix I I 𝕜} {VHat : Matrix I N 𝕜}
    {WHat : Matrix I M 𝕜} {GHat : Matrix M N 𝕜} {P : Matrix N K 𝕜} {Q : Matrix M K 𝕜}
    {R : Matrix K K 𝕜} (hAV : A * VHat = WHat * GHat) (hW : WHat.IsUnitaryCols)
    (hQR : GHat * P = Q * R) (hQ : Q.IsUnitaryCols) (hR : IsUnit R) :
    A.IsRecycledPair (VHat * P * R⁻¹) (WHat * Q) := by
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR
  refine ⟨?_, hW.mul hQ⟩
  calc A * (VHat * P * R⁻¹)
      = (A * VHat) * P * R⁻¹ := by simp only [Matrix.mul_assoc]
    _ = WHat * (GHat * P) * R⁻¹ := by rw [hAV, Matrix.mul_assoc WHat GHat P]
    _ = (WHat * Q) * (R * R⁻¹) := by rw [hQR]; simp only [Matrix.mul_assoc]
    _ = WHat * Q := by rw [mul_nonsing_inv R hdet, Matrix.mul_one]

end GCRODRQRUpdate

/-! ### 4. Petrov–Galerkin harmonic Ritz pairs and generalized eigenvalue pencils -/

section HarmonicRitz
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- A pair `(θ, u)` is a *Petrov–Galerkin harmonic Ritz pair* of `A : Matrix I I 𝕜` with respect to
`S : Submodule 𝕜 (EuclideanSpace 𝕜 I)` if `u ∈ S`, `u ≠ 0`, and `⟪A w, A u - θ • u⟫_𝕜 = 0` for
every `w ∈ S`. -/
def IsHarmonicRitzPair (A : Matrix I I 𝕜) (S : Submodule 𝕜 (EuclideanSpace 𝕜 I))
    (θ : 𝕜) (u : EuclideanSpace 𝕜 I) : Prop :=
  u ∈ S ∧ u ≠ 0 ∧ ∀ w ∈ S, ⟪A.toEuclideanLin w, A.toEuclideanLin u - θ • u⟫_𝕜 = 0

/-- Definitional expansion of `Matrix.IsHarmonicRitzPair`. -/
theorem isHarmonicRitzPair_def (A : Matrix I I 𝕜) (S : Submodule 𝕜 (EuclideanSpace 𝕜 I))
    (θ : 𝕜) (u : EuclideanSpace 𝕜 I) :
    A.IsHarmonicRitzPair S θ u ↔
      u ∈ S ∧ u ≠ 0 ∧ ∀ w ∈ S, ⟪A.toEuclideanLin w, A.toEuclideanLin u - θ • u⟫_𝕜 = 0 := by rfl

/-- Simplification characterization of `Matrix.IsHarmonicRitzPair`. -/
@[simp, grind =] theorem isHarmonicRitzPair_iff {A : Matrix I I 𝕜}
    {S : Submodule 𝕜 (EuclideanSpace 𝕜 I)} {θ : 𝕜} {u : EuclideanSpace 𝕜 I} :
    A.IsHarmonicRitzPair S θ u ↔
      u ∈ S ∧ u ≠ 0 ∧ ∀ w ∈ S, ⟪A.toEuclideanLin w, A.toEuclideanLin u - θ • u⟫_𝕜 = 0 := by rfl

/-- Every nonzero exact eigenvector `u ∈ S` with `A u = θ • u` is a harmonic Ritz pair on `S`. -/
theorem isHarmonicRitzPair_of_toEuclideanLin_eq_smul {A : Matrix I I 𝕜}
    {S : Submodule 𝕜 (EuclideanSpace 𝕜 I)} {θ : 𝕜} {u : EuclideanSpace 𝕜 I}
    (huS : u ∈ S) (hu0 : u ≠ 0) (heig : A.toEuclideanLin u = θ • u) :
    A.IsHarmonicRitzPair S θ u :=
  ⟨huS, hu0, fun w _ ↦ by rw [heig, sub_self, inner_zero_right]⟩

/-- For nonsingular `A`, the image `A u` of any harmonic Ritz vector `u` is nonzero. -/
theorem IsHarmonicRitzPair.toEuclideanLin_ne_zero {A : Matrix I I 𝕜}
    {S : Submodule 𝕜 (EuclideanSpace 𝕜 I)} {θ : 𝕜} {u : EuclideanSpace 𝕜 I}
    (h : A.IsHarmonicRitzPair S θ u) (hA : IsUnit A) : A.toEuclideanLin u ≠ 0 := by
  intro hAu
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hu : u = 0 := by
    calc u = (1 : Matrix I I 𝕜).toEuclideanLin u := by simp [toEuclideanLin]
      _ = (A⁻¹ * A).toEuclideanLin u := by rw [nonsing_inv_mul A hdet]
      _ = A⁻¹.toEuclideanLin (A.toEuclideanLin u) := by simp [toEuclideanLin, toLpLin_mul_same]
      _ = 0 := by rw [hAu, map_zero]
  exact h.2.1 hu

/-- **Nonvanishing of harmonic Ritz values**: if `IsUnit A` and `A.IsHarmonicRitzPair S θ u`, then
`θ ≠ 0`. -/
theorem IsHarmonicRitzPair.theta_ne_zero {A : Matrix I I 𝕜}
    {S : Submodule 𝕜 (EuclideanSpace 𝕜 I)} {θ : 𝕜} {u : EuclideanSpace 𝕜 I}
    (h : A.IsHarmonicRitzPair S θ u) (hA : IsUnit A) : θ ≠ 0 := by
  intro hθ
  have horth := h.2.2 u h.1
  rw [hθ, zero_smul, sub_zero, inner_self_eq_zero] at horth
  exact h.toEuclideanLin_ne_zero hA horth

/-- **Inverted Galerkin Ritz duality**: when `IsUnit A`, every harmonic Ritz pair `(θ, u)` of `A`
on `S` satisfies `⟪A w, A⁻¹ (A u) - θ⁻¹ • (A u)⟫_𝕜 = 0` for all `w ∈ S`. -/
theorem IsHarmonicRitzPair.inner_inv_toEuclideanLin_sub_inv_smul {A : Matrix I I 𝕜}
    {S : Submodule 𝕜 (EuclideanSpace 𝕜 I)} {θ : 𝕜} {u : EuclideanSpace 𝕜 I}
    (h : A.IsHarmonicRitzPair S θ u) (hA : IsUnit A) {w : EuclideanSpace 𝕜 I} (hw : w ∈ S) :
    ⟪A.toEuclideanLin w,
      A⁻¹.toEuclideanLin (A.toEuclideanLin u) - θ⁻¹ • A.toEuclideanLin u⟫_𝕜 = 0 := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hθ : θ ≠ 0 := h.theta_ne_zero hA
  have hinv : A⁻¹.toEuclideanLin (A.toEuclideanLin u) = u := by
    change (A⁻¹.toEuclideanLin ∘ₗ A.toEuclideanLin) u = u
    rw [toEuclideanLin, ← toLpLin_mul_same, nonsing_inv_mul A hdet, toLpLin_one,
      LinearMap.id_apply]
  have hrel : u - θ⁻¹ • A.toEuclideanLin u = (-θ⁻¹) • (A.toEuclideanLin u - θ • u) := by
    rw [smul_sub, neg_smul, neg_smul, smul_smul, inv_mul_cancel₀ hθ, one_smul]
    abel
  rw [hinv, hrel, inner_smul_right, h.2.2 w hw, mul_zero]

/-- **GCRO-DR generalized pencil equivalence**: when `A * VHat = WHat * GHat`, `WHat.IsUnitaryCols`,
and `VHat.mulVec` is injective, `(θ, VHat z)` is a harmonic Ritz pair on `ran(VHat)` if and only if
`z ≠ 0` and `(GHatᴴ * GHat) z = θ • (GHatᴴ * WHatᴴ * VHat) z`. -/
theorem isHarmonicRitzPair_range_iff_pencil {M N : Type*} [Fintype M] [DecidableEq M]
    [Fintype N] [DecidableEq N] {A : Matrix I I 𝕜} {VHat : Matrix I N 𝕜}
    {WHat : Matrix I M 𝕜} {GHat : Matrix M N 𝕜}
    (hAV : A * VHat = WHat * GHat) (hW : WHat.IsUnitaryCols) (hV : Function.Injective VHat.mulVec)
    (θ : 𝕜) (z : EuclideanSpace 𝕜 N) :
    A.IsHarmonicRitzPair (LinearMap.range VHat.toEuclideanLin) θ (VHat.toEuclideanLin z) ↔
      z ≠ 0 ∧
        (GHatᴴ * GHat).toEuclideanLin z = θ • (GHatᴴ * WHatᴴ * VHat).toEuclideanLin z := by
  have hV_inj : Function.Injective VHat.toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (hV (congrArg (WithLp.ofLp (p := 2)) hxy))
  have hVz_ne : VHat.toEuclideanLin z ≠ 0 ↔ z ≠ 0 :=
    ⟨fun h h0 ↦ h (by rw [h0, map_zero]), fun h h0 ↦ h (hV_inj (h0.trans (map_zero _).symm))⟩
  have hAV_apply : ∀ y : EuclideanSpace 𝕜 N,
      A.toEuclideanLin (VHat.toEuclideanLin y) = (WHat * GHat).toEuclideanLin y := fun y ↦ by
    change (A.toEuclideanLin ∘ₗ VHat.toEuclideanLin) y = (WHat * GHat).toEuclideanLin y
    rw [toEuclideanLin, ← toLpLin_mul_same, hAV]
  have hinner : ∀ y : EuclideanSpace 𝕜 N,
      ⟪A.toEuclideanLin (VHat.toEuclideanLin y),
          A.toEuclideanLin (VHat.toEuclideanLin z) - θ • VHat.toEuclideanLin z⟫_𝕜 =
        ⟪y, (GHatᴴ * GHat).toEuclideanLin z -
            θ • (GHatᴴ * WHatᴴ * VHat).toEuclideanLin z⟫_𝕜 := fun y ↦ by
    rw [hAV_apply y, hAV_apply z, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, map_sub, map_smul]
    congr 2
    · change ((WHat * GHat)ᴴ.toEuclideanLin ∘ₗ (WHat * GHat).toEuclideanLin) z = _
      rw [toEuclideanLin, ← toLpLin_mul_same, hW.conjTranspose_mul_self_mul GHat]
    · congr 1
      change ((WHat * GHat)ᴴ.toEuclideanLin ∘ₗ VHat.toEuclideanLin) z = _
      rw [toEuclideanLin, ← toLpLin_mul_same, conjTranspose_mul, Matrix.mul_assoc]
  have hrange : (∀ w ∈ LinearMap.range VHat.toEuclideanLin,
      ⟪A.toEuclideanLin w, A.toEuclideanLin (VHat.toEuclideanLin z) -
        θ • VHat.toEuclideanLin z⟫_𝕜 = 0) ↔
      ∀ y : EuclideanSpace 𝕜 N,
        ⟪A.toEuclideanLin (VHat.toEuclideanLin y),
          A.toEuclideanLin (VHat.toEuclideanLin z) - θ • VHat.toEuclideanLin z⟫_𝕜 = 0 :=
    ⟨fun h y ↦ h _ (LinearMap.mem_range_self _ y),
      fun h _ hw ↦ by rcases LinearMap.mem_range.mp hw with ⟨y, rfl⟩; exact h y⟩
  rw [isHarmonicRitzPair_iff, and_iff_right (LinearMap.mem_range_self _ z), hVz_ne, hrange]
  refine and_congr_right' ?_
  simp only [hinner]
  exact ⟨fun hall ↦ sub_eq_zero.mp (inner_self_eq_zero.mp (hall _)),
    fun heq _ ↦ by rw [sub_eq_zero.mpr heq, inner_zero_right]⟩

/-- **Morgan's rank-one Arnoldi harmonic Ritz characterization**: for a `(k + 1)`-step Arnoldi
decomposition `A.IsArnoldiDecomp V H h v_next` with `‖v_next‖ = 1` and `IsUnit H`, `(θ, V z)` is a
harmonic Ritz pair on `ran(V)` if and only if `z ≠ 0` and
`(H + (‖h‖ ^ 2 : 𝕜) • (H⁻¹)ᴴ * e_k e_kᴴ) z = θ • z`. -/
theorem isHarmonicRitzPair_arnoldi_iff_rankOne {k : ℕ} {A : Matrix I I 𝕜}
    {V : Matrix I (Fin (k + 1)) 𝕜} {H : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜}
    {h : 𝕜} {v_next : EuclideanSpace 𝕜 I}
    (hA : A.IsArnoldiDecomp V H h v_next) (hv : ‖v_next‖ = 1) (hH : IsUnit H)
    (θ : 𝕜) (z : EuclideanSpace 𝕜 (Fin (k + 1))) :
    A.IsHarmonicRitzPair (LinearMap.range V.toEuclideanLin) θ (V.toEuclideanLin z) ↔
      z ≠ 0 ∧
        (H + (‖h‖ ^ 2 : 𝕜) • (H⁻¹)ᴴ *
          vecMulVec (Pi.single (Fin.last k) 1)
            (star (Pi.single (Fin.last k) 1))).toEuclideanLin z = θ • z := by
  rcases isArnoldiDecomp_iff.mp hA with ⟨hVV, hVnext, -, -, hAV⟩
  have hV_unit : V.IsUnitaryCols := isUnitaryCols_iff.mpr hVV
  let e : Fin (k + 1) → 𝕜 := Pi.single (Fin.last k) 1
  let R : Matrix I (Fin (k + 1)) 𝕜 := Matrix.of fun i (j : Fin (k + 1)) ↦
    if (j : ℕ) + 1 = k + 1 then h * v_next.ofLp i else 0
  have hR_apply : ∀ (i : I) (j : Fin (k + 1)),
      R i j = if j = Fin.last k then h * v_next.ofLp i else 0 := fun i j ↦ by
    have hj : ((j : ℕ) + 1 = k + 1) ↔ j = Fin.last k :=
      ⟨fun h1 ↦ Fin.ext (by dsimp; omega), fun h2 ↦ by subst h2; rfl⟩
    simp only [R, Matrix.of_apply, hj]
  have hVnext_sum : ∀ r : Fin (k + 1), ∑ i : I, star (V i r) * v_next.ofLp i = 0 := fun r ↦ by
    simpa [toLpLin_apply, mulVec, dotProduct] using congr_fun (congrArg WithLp.ofLp hVnext) r
  have hVR : Vᴴ * R = 0 := by
    ext r j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hterm : ∀ i : I, Vᴴ r i * R i j =
        (if j = Fin.last k then h else 0) * (star (V i r) * v_next.ofLp i) := fun i ↦ by
      rw [conjTranspose_apply, hR_apply]; split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, hVnext_sum r, mul_zero]
  have hRV : Rᴴ * V = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hVR
  have hv_sum : ∑ i : I, star (v_next.ofLp i) * v_next.ofLp i = 1 := by
    have hsq : ‖v_next‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [RCLike.star_def, RCLike.conj_mul] using
      (by exact_mod_cast hsq : ((∑ i : I, ‖v_next.ofLp i‖ ^ 2 : ℝ) : 𝕜) = 1)
  have hRR : Rᴴ * R = (‖h‖ ^ 2 : 𝕜) • vecMulVec e (star e) := by
    ext r s
    rw [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    by_cases hr : r = Fin.last k
    · subst hr
      by_cases hs : s = Fin.last k
      · subst hs
        have hterm : ∀ i : I, Rᴴ (Fin.last k) i * R i (Fin.last k) =
            (star h * h) * (star (v_next.ofLp i) * v_next.ofLp i) := fun i ↦ by
          rw [conjTranspose_apply, hR_apply]; simp [star_mul]; ring
        simp_rw [hterm, ← Finset.mul_sum, hv_sum, mul_one]
        simp [e, RCLike.star_def, RCLike.conj_mul]
      · simp [conjTranspose_apply, hR_apply, e, hs]
    · simp [conjTranspose_apply, hR_apply, e, hr]
  have hAV_gram : (A * V)ᴴ * (A * V) = Hᴴ * H + (‖h‖ ^ 2 : 𝕜) • vecMulVec e (star e) := by
    rw [hAV, conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_assoc Hᴴ Vᴴ (V * H), ← Matrix.mul_assoc Vᴴ V H, hVV, Matrix.one_mul,
      Matrix.mul_assoc Hᴴ Vᴴ R, hVR, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc Rᴴ V H, hRV,
      Matrix.zero_mul, zero_add, hRR]
  have hAV_cross : (A * V)ᴴ * V = Hᴴ := by
    rw [hAV, conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_assoc, hVV,
      Matrix.mul_one, hRV, add_zero]
  have hpencil := isHarmonicRitzPair_range_iff_pencil
    (A := A) (VHat := V) (WHat := (1 : Matrix I I 𝕜)) (GHat := A * V)
    (Matrix.one_mul (A * V)).symm isUnitaryCols_one hV_unit.mulVec_injective θ z
  rw [conjTranspose_one, Matrix.mul_one, hAV_gram, hAV_cross] at hpencil
  rw [hpencil]
  refine and_congr_right' ?_
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH
  have hH_left : (H⁻¹)ᴴ * Hᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv H hdet, conjTranspose_one]
  have hH_right : Hᴴ * (H⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul H hdet, conjTranspose_one]
  let M₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
    Hᴴ * H + (‖h‖ ^ 2 : 𝕜) • vecMulVec e (star e)
  let M₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
    H + (‖h‖ ^ 2 : 𝕜) • (H⁻¹)ᴴ * vecMulVec e (star e)
  have hprod : (H⁻¹)ᴴ * M₁ = M₂ := by
    dsimp only [M₁, M₂]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hH_left, Matrix.one_mul, Matrix.mul_smul,
      smul_mul_assoc]
  have hmul_apply {P Q : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜}
      (x : EuclideanSpace 𝕜 (Fin (k + 1))) :
      P.toEuclideanLin (Q.toEuclideanLin x) = (P * Q).toEuclideanLin x := by
    apply WithLp.ofLp_injective 2
    exact mulVec_mulVec x.ofLp P Q
  change M₁.toEuclideanLin z = θ • Hᴴ.toEuclideanLin z ↔ M₂.toEuclideanLin z = θ • z
  constructor
  · intro heq
    have hmul := congrArg (H⁻¹)ᴴ.toEuclideanLin heq
    rw [hmul_apply, hprod, map_smul, hmul_apply, hH_left] at hmul
    have hid : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜).toEuclideanLin z = z :=
      WithLp.ofLp_injective 2 (one_mulVec z.ofLp)
    rwa [hid] at hmul
  · intro heq
    have hmul := congrArg Hᴴ.toEuclideanLin heq
    have hprod2 : Hᴴ * M₂ = M₁ := by
      rw [← hprod, ← Matrix.mul_assoc, hH_right, Matrix.one_mul]
    rw [hmul_apply, hprod2, map_smul] at hmul
    exact hmul

end HarmonicRitz

/-! ### 5. Concrete `Fin 2` and `Fin 3` benchmark, separation, and non-vacuity witnesses -/

section Witnesses
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Positive `Fin 2` witness for `Matrix.IsRecycledPair`: `A = [[2, 1], [0, 1]]` with
`U = [[1/2], [0]]` and `C = [[1], [0]]` satisfies `A.IsRecycledPair U C`, `U ≠ C`, and
`deflatedOperator A C ≠ 0`. -/
theorem exists_isRecycledPair_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (U C : Matrix (Fin 2) (Fin 1) 𝕜),
      A.IsRecycledPair U C ∧ U ≠ C ∧ deflatedOperator A C ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0
  let U : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then (2 : 𝕜)⁻¹ else 0
  let C : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨A, U, C, ⟨?_, ?_⟩, fun hUC ↦ ?_, fun hdefl ↦ ?_⟩
  · ext i j; fin_cases j; fin_cases i <;> simp [A, U, C, Matrix.mul_apply, htwo]
  · rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [C, Matrix.mul_apply]
  · have h00 := congr_fun (congr_fun hUC 0) 0
    simp only [U, C, Matrix.of_apply, ↓reduceIte] at h00
    have hmul := congrArg ((2 : 𝕜) * ·) h00
    rw [mul_inv_cancel₀ htwo, mul_one] at hmul
    have hsub : (2 : 𝕜) - 1 = 0 := sub_eq_zero.mpr hmul.symm
    norm_num at hsub
  · have h11 := congr_fun (congr_fun hdefl 1) 1
    simp [deflatedOperator_def, A, C, Matrix.mul_apply, Fin.sum_univ_two] at h11

/-- Negative `Fin 2` separation witness for `Matrix.IsRecycledPair`: `A * U = C` with `C ≠ 0` can
still fail `A.IsRecycledPair U C` when the columns of `C` are not unit-normalized. -/
theorem exists_not_isRecycledPair_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (U C : Matrix (Fin 2) (Fin 1) 𝕜),
      A * U = C ∧ C ≠ 0 ∧ ¬ A.IsRecycledPair U C := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  let U : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let C : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then 2 else 0
  refine ⟨A, U, C, ?_, fun hC ↦ ?_, fun hUC ↦ ?_⟩
  · ext i j; fin_cases j; fin_cases i <;> simp [A, U, C, Matrix.mul_apply]
  · have h00 := congr_fun (congr_fun hC 0) 0
    simp only [C, Matrix.of_apply, ↓reduceIte, Matrix.zero_apply] at h00
    exact two_ne_zero h00
  · have hre := congrArg RCLike.re (congr_fun (congr_fun (isUnitaryCols_iff.mp hUC.2) 0) 0)
    simp [C, Matrix.mul_apply] at hre
    norm_num at hre

/-- Concrete `Fin 2` witness for `Matrix.IsHarmonicRitzPair`: on `A = [[1, 0], [1, 1]]` and
`S = 𝕜 ∙ e₀`, `(2, e₀)` is a harmonic Ritz pair with `A e₀ ≠ 2 • e₀` and strictly nonzero ordinary
Galerkin residual `⟪e₀, A e₀ - 2 • e₀⟫_𝕜 ≠ 0`. -/
theorem exists_isHarmonicRitzPair_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)))
      (θ : 𝕜) (u : EuclideanSpace 𝕜 (Fin 2)),
      IsUnit A ∧ A.IsHarmonicRitzPair S θ u ∧ A.toEuclideanLin u ≠ θ • u ∧
        ⟪u, A.toEuclideanLin u - θ • u⟫_𝕜 ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦ if i = j ∨ (i = 1 ∧ j = 0) then 1 else 0
  let u : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  have hdet : A.det = 1 := by rw [det_fin_two]; simp [A]
  have hA_unit : IsUnit A := A.isUnit_iff_isUnit_det.mpr (hdet ▸ isUnit_one)
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    simpa [u, EuclideanSpace.single] using congr_fun (congrArg WithLp.ofLp h0) 0
  have hu0 : u.ofLp 0 = 1 := by simp [u, EuclideanSpace.single]
  have hu1 : u.ofLp 1 = 0 := by simp [u, EuclideanSpace.single]
  have hAu_0 : (A.toEuclideanLin u).ofLp 0 = 1 := by
    simp [A, u, toLpLin_apply, EuclideanSpace.single]
  have hAu_1 : (A.toEuclideanLin u).ofLp 1 = 1 := by
    simp [A, u, toLpLin_apply, EuclideanSpace.single]
  have hinner_u : ⟪A.toEuclideanLin u, A.toEuclideanLin u - (2 : 𝕜) • u⟫_𝕜 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hAu_0, hAu_1, hu0, hu1, RCLike.inner_apply, map_one, mul_one, mul_zero, sub_zero]
    ring
  refine ⟨A, 𝕜 ∙ u, 2, u, hA_unit, ⟨Submodule.mem_span_singleton_self u, hu_ne, fun w hw ↦ ?_⟩,
    fun heig ↦ ?_, ?_⟩
  · rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    rw [map_smul, inner_smul_left, hinner_u, mul_zero]
  · have h1 := congr_fun (congrArg WithLp.ofLp heig) 1
    simp only [hAu_1, WithLp.ofLp_smul, Pi.smul_apply, hu1, smul_zero] at h1
    exact one_ne_zero h1
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hAu_0, hAu_1, hu0, hu1, RCLike.inner_apply, map_one, map_zero, mul_one, mul_zero, add_zero]
    norm_num

/-- Concrete `Fin 2` witness (`k = 1, d = 0`) for the GCRO-DR augmented relation and test-basis
orthonormality. -/
theorem exists_gcrodr_augmented_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (U C : Matrix (Fin 2) (Fin 1) 𝕜)
      (D : Matrix (Fin 1) (Fin 1) 𝕜) (V : Matrix (Fin 2) (Fin 1) 𝕜)
      (B H : Matrix (Fin 1) (Fin 0) 𝕜),
      A.IsRecycledPair U C ∧ V.IsUnitaryCols ∧ Cᴴ * V = 0 ∧
        (gcrodrWHat C V).IsUnitaryCols ∧
        A * gcrodrVHat U D V = gcrodrWHat C V * gcrodrGHat D B H := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0
  let U : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then (2 : 𝕜)⁻¹ else 0
  let C : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let D : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of fun _ _ ↦ 2
  let V : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hAU : A * U = C := by
    ext i j; fin_cases j; fin_cases i <;> simp [A, U, C, Matrix.mul_apply, htwo]
  have hC : C.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [C, Matrix.mul_apply]
  have hV : V.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply]
  have hCV : Cᴴ * V = 0 := by ext i j; fin_cases i; fin_cases j; simp [C, V, Matrix.mul_apply]
  refine ⟨A, U, C, D, V, 0, 0, ⟨hAU, hC⟩, hV, hCV, isUnitaryCols_gcrodrWHat hC hV hCV,
    mul_gcrodrVHat_eq D hAU (by ext _ j; exact j.elim0) (by ext _ j; exact j.elim0)⟩

/-- Concrete `Fin 3` witness (`k = 1, d = 1`) for GCRO-DR with simultaneously nonvanishing recycled
scaling `D ≠ 0`, cross-projection `B ≠ 0`, and deflated Hessenberg compression `H ≠ 0`. -/
theorem exists_gcrodr_augmented_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) 𝕜) (U C : Matrix (Fin 3) (Fin 1) 𝕜)
      (D : Matrix (Fin 1) (Fin 1) 𝕜) (V : Matrix (Fin 3) (Fin 2) 𝕜)
      (B : Matrix (Fin 1) (Fin 1) 𝕜) (H : Matrix (Fin 2) (Fin 1) 𝕜),
      A.IsRecycledPair U C ∧ (deflatedOperator A C).IsRectArnoldi V H ∧ Cᴴ * V = 0 ∧
        D ≠ 0 ∧ B ≠ 0 ∧ H ≠ 0 ∧ (gcrodrWHat C V).IsUnitaryCols ∧
        A * gcrodrVHat U D V = gcrodrWHat C V * gcrodrGHat D B H := by
  let A : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 else 0
  let U : Matrix (Fin 3) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then (2 : 𝕜)⁻¹ else 0
  let C : Matrix (Fin 3) (Fin 1) 𝕜 := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let D : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of fun _ _ ↦ 2
  let V : Matrix (Fin 3) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦ if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0
  let B : Matrix (Fin 1) (Fin 1) 𝕜 := Matrix.of fun _ _ ↦ 1
  let H : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of fun _ _ ↦ 1
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hAU : A * U = C := by
    ext i j; fin_cases j; fin_cases i <;> simp [A, U, C, Matrix.mul_apply, htwo]
  have hC : C.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [C, Matrix.mul_apply]
  have hV : V.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply]
  have hCV : Cᴴ * V = 0 := by ext i j; fin_cases i; fin_cases j <;> simp [C, V, Matrix.mul_apply]
  have hH_hess : H.IsRectUpperHessenberg := by
    rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> omega
  have hDefl : deflatedOperator A C * V.firstCols = V * H := by
    ext i j; fin_cases j; fin_cases i <;>
      simp [deflatedOperator_def, A, C, V, H, Matrix.mul_apply, Fin.sum_univ_three]
  have hB_eq : B = Cᴴ * A * V.firstCols := by
    ext i j; fin_cases i; fin_cases j; simp [B, C, A, V, Matrix.mul_apply, Fin.sum_univ_three]
  have hUC : A.IsRecycledPair U C := ⟨hAU, hC⟩
  have hAr : (deflatedOperator A C).IsRectArnoldi V H := isRectArnoldi_iff.mpr ⟨hV, hH_hess, hDefl⟩
  refine ⟨A, U, C, D, V, B, H, hUC, hAr, hCV,
    fun h0 ↦ htwo (by simpa [D] using congr_fun (congr_fun h0 (0 : Fin 1)) (0 : Fin 1)),
    fun h0 ↦ one_ne_zero (α := 𝕜)
      (by simpa [B] using congr_fun (congr_fun h0 (0 : Fin 1)) (0 : Fin 1)),
    fun h0 ↦ one_ne_zero (α := 𝕜)
      (by simpa [H] using congr_fun (congr_fun h0 (0 : Fin 2)) (0 : Fin 1)),
    isUnitaryCols_gcrodrWHat hC hV hCV, hB_eq ▸ hUC.mul_gcrodrVHat_eq D hAr⟩

end Witnesses

end Matrix
