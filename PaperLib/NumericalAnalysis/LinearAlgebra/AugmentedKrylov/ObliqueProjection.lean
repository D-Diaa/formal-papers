module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos

/-!
# Oblique Projectors and Abstract Petrov–Galerkin Projection

General algebraic oblique projectors $P_{V, W} = V (W^* V)^{-1} W^*$ over commutative star rings,
Euclidean adjoint, range, kernel, complementarity, and orthogonal-projection specializations over
`RCLike` fields, coordinate-free and matrix Petrov–Galerkin linear system solutions, and the
abstract projected-versus-unprojected equivalence relating `Q * A` against `W` to `A` against
`W.map Qᴴ.toEuclideanLin`.

## Main declarations

- `Matrix.obliqueProjMat`, `Matrix.obliqueProjMat_def`, `Matrix.obliqueProjMat_zero_left`,
  `Matrix.obliqueProjMat_zero_right`, `Matrix.obliqueProjMat_one`,
  `Matrix.conjTranspose_obliqueProjMat`,
  `Matrix.obliqueProjMat_eq_mul_conjTranspose_of_isBiorthogonalPair`,
  `Matrix.obliqueProjMat_eq_mul_conjTranspose_of_isUnitaryCols`, `Matrix.obliqueProjMat_mul_left`,
  `Matrix.conjTranspose_mul_obliqueProjMat`, `Matrix.obliqueProjMat_mul_self`,
  `Matrix.one_sub_obliqueProjMat_mul_self`, `Matrix.one_sub_obliqueProjMat_mul_left`,
  `Matrix.conjTranspose_mul_one_sub_obliqueProjMat`, `Matrix.obliqueProjMat_mul_one_sub`,
  `Matrix.one_sub_obliqueProjMat_mul`.
- `Matrix.toEuclideanLin_obliqueProjMat_adjoint`,
  `Matrix.toEuclideanLin_one_sub_obliqueProjMat_adjoint`,
  `Matrix.range_toEuclideanLin_obliqueProjMat`, `Matrix.ker_toEuclideanLin_obliqueProjMat`,
  `Matrix.isCompl_range_orthogonal_of_isUnit`,
  `Matrix.toEuclideanLin_obliqueProjMat_eq_starProjection`.
- `Matrix.IsPetrovGalerkinSol`, `Matrix.isPetrovGalerkinSol_def`,
  `Matrix.isPetrovGalerkinSol_iff`, `Matrix.isPetrovGalerkinSol_iff_forall_inner_eq_zero`,
  `Matrix.isPetrovGalerkinSol_iff_linearResidual`, `Matrix.isPetrovGalerkinSol_range_iff`,
  `Matrix.isPetrovGalerkinSol_range_iff_mulVec`,
  `Matrix.isPetrovGalerkinSol_mul_iff_map_conjTranspose_of_init`,
  `Matrix.isPetrovGalerkinSol_mul_iff_map_conjTranspose`,
  `Matrix.isPetrovGalerkinSol_mul_sub_iff_map_conjTranspose`,
  `Matrix.isPetrovGalerkinSol_iff_eq_inv_of_isUnit`,
  `Matrix.isPetrovGalerkinSol_eq_inv_of_isUnit`,
  `Matrix.existsUnique_isPetrovGalerkinSol_of_isUnit`,
  `Matrix.isPetrovGalerkinSol_mul_iff_eq_inv_of_isUnit`,
  `Matrix.isPetrovGalerkinSol_mul_eq_inv_of_isUnit`,
  `Matrix.existsUnique_isPetrovGalerkinSol_mul_of_isUnit`.
- `Matrix.exists_obliqueProjMat_witness_fin_two`,
  `Matrix.exists_not_isUnit_obliqueProjMat_fin_two`,
  `Matrix.exists_isPetrovGalerkinSol_proj_unproj_witness_fin_two`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. General oblique projector matrices over commutative star rings -/

section ObliqueProjMatAlgebra

variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq J] [CommRing R] [StarRing R]

/-- The general oblique projector matrix `V * (Wᴴ * V)⁻¹ * Wᴴ` onto the column space of `V`
along the orthogonal complement of the column space of `W` (using Mathlib's nonsingular inverse
when `Wᴴ * V` is a unit, and `0` otherwise). -/
noncomputable def obliqueProjMat (V W : Matrix I J R) : Matrix I I R :=
  V * (Wᴴ * V)⁻¹ * Wᴴ

/-- Definitional expansion of `Matrix.obliqueProjMat`. -/
theorem obliqueProjMat_def (V W : Matrix I J R) :
    obliqueProjMat V W = V * (Wᴴ * V)⁻¹ * Wᴴ := by rfl

/-- The oblique projector vanishes when the left matrix is `0`. -/
@[simp, grind =] theorem obliqueProjMat_zero_left (W : Matrix I J R) :
    obliqueProjMat (0 : Matrix I J R) W = 0 := by
  simp [obliqueProjMat_def]

/-- The oblique projector vanishes when the right matrix is `0`. -/
@[simp, grind =] theorem obliqueProjMat_zero_right (V : Matrix I J R) :
    obliqueProjMat V (0 : Matrix I J R) = 0 := by
  simp [obliqueProjMat_def]

/-- Conjugate transpose symmetry of `Matrix.obliqueProjMat`:
`(obliqueProjMat V W)ᴴ = obliqueProjMat W V`. -/
@[simp, grind =] theorem conjTranspose_obliqueProjMat (V W : Matrix I J R) :
    (obliqueProjMat V W)ᴴ = obliqueProjMat W V := by
  rw [obliqueProjMat_def, obliqueProjMat_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- For a biorthogonal pair `(V, W)` (`Wᴴ * V = 1`), `obliqueProjMat V W = V * Wᴴ`. -/
theorem obliqueProjMat_eq_mul_conjTranspose_of_isBiorthogonalPair {V W : Matrix I J R}
    (hVW : IsBiorthogonalPair V W) : obliqueProjMat V W = V * Wᴴ := by
  rw [obliqueProjMat_def, isBiorthogonalPair_iff.mp hVW, inv_one, Matrix.mul_one]

/-- When `V` has unitary columns (`Vᴴ * V = 1`), `obliqueProjMat V V = V * Vᴴ`. -/
theorem obliqueProjMat_eq_mul_conjTranspose_of_isUnitaryCols {V : Matrix I J R}
    (hV : V.IsUnitaryCols) : obliqueProjMat V V = V * Vᴴ :=
  obliqueProjMat_eq_mul_conjTranspose_of_isBiorthogonalPair
    (isBiorthogonalPair_self_iff_isUnitaryCols.mpr hV)

section IsUnitPair

private lemma isUnit_det_conjTranspose_mul {V W : Matrix I J R} (hWV : IsUnit (Wᴴ * V)) :
    IsUnit (Wᴴ * V).det :=
  (Matrix.isUnit_iff_isUnit_det (Wᴴ * V)).mp hWV

/-- Left invariance on the trial basis: when `IsUnit (Wᴴ * V)`, `obliqueProjMat V W * V = V`. -/
theorem obliqueProjMat_mul_left {V W : Matrix I J R} (hWV : IsUnit (Wᴴ * V)) :
    obliqueProjMat V W * V = V := by
  rw [obliqueProjMat_def]
  calc
    V * (Wᴴ * V)⁻¹ * Wᴴ * V = V * ((Wᴴ * V)⁻¹ * (Wᴴ * V)) := by simp only [Matrix.mul_assoc]
    _ = V := by rw [nonsing_inv_mul _ (isUnit_det_conjTranspose_mul hWV), Matrix.mul_one]

/-- Left conjugate-transpose invariance on the constraint basis: when `IsUnit (Wᴴ * V)`,
`Wᴴ * obliqueProjMat V W = Wᴴ`. -/
theorem conjTranspose_mul_obliqueProjMat {V W : Matrix I J R} (hWV : IsUnit (Wᴴ * V)) :
    Wᴴ * obliqueProjMat V W = Wᴴ := by
  rw [obliqueProjMat_def]
  calc
    Wᴴ * (V * (Wᴴ * V)⁻¹ * Wᴴ) = ((Wᴴ * V) * (Wᴴ * V)⁻¹) * Wᴴ := by
      simp only [Matrix.mul_assoc]
    _ = Wᴴ := by rw [mul_nonsing_inv _ (isUnit_det_conjTranspose_mul hWV), Matrix.one_mul]

/-- Idempotence of `obliqueProjMat V W` whenever `IsUnit (Wᴴ * V)`. -/
theorem obliqueProjMat_mul_self {V W : Matrix I J R} (hWV : IsUnit (Wᴴ * V)) :
    obliqueProjMat V W * obliqueProjMat V W = obliqueProjMat V W := by
  calc
    obliqueProjMat V W * obliqueProjMat V W
        = (obliqueProjMat V W * V) * (Wᴴ * V)⁻¹ * Wᴴ := by
          rw [obliqueProjMat_def]; simp only [Matrix.mul_assoc]
    _ = V * (Wᴴ * V)⁻¹ * Wᴴ := by rw [obliqueProjMat_mul_left hWV]
    _ = obliqueProjMat V W := rfl

variable [DecidableEq I]

/-- Idempotence of the complementary oblique projector `1 - obliqueProjMat V W` when
`IsUnit (Wᴴ * V)`. -/
theorem one_sub_obliqueProjMat_mul_self {V W : Matrix I J R} (hWV : IsUnit (Wᴴ * V)) :
    (1 - obliqueProjMat V W) * (1 - obliqueProjMat V W) = 1 - obliqueProjMat V W := by
  rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, obliqueProjMat_mul_self hWV, sub_self,
    sub_zero]

/-- Annihilation of the trial basis by the complementary projector:
`(1 - obliqueProjMat V W) * V = 0`. -/
theorem one_sub_obliqueProjMat_mul_left {V W : Matrix I J R} (hWV : IsUnit (Wᴴ * V)) :
    (1 - obliqueProjMat V W) * V = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, obliqueProjMat_mul_left hWV, sub_self]

/-- Left annihilation of the complementary projector by `Wᴴ`:
`Wᴴ * (1 - obliqueProjMat V W) = 0`. -/
theorem conjTranspose_mul_one_sub_obliqueProjMat {V W : Matrix I J R} (hWV : IsUnit (Wᴴ * V)) :
    Wᴴ * (1 - obliqueProjMat V W) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, conjTranspose_mul_obliqueProjMat hWV, sub_self]

/-- Orthogonality of complementary oblique projectors:
`obliqueProjMat V W * (1 - obliqueProjMat V W) = 0`. -/
theorem obliqueProjMat_mul_one_sub {V W : Matrix I J R} (hWV : IsUnit (Wᴴ * V)) :
    obliqueProjMat V W * (1 - obliqueProjMat V W) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, obliqueProjMat_mul_self hWV, sub_self]

/-- Orthogonality of complementary oblique projectors:
`(1 - obliqueProjMat V W) * obliqueProjMat V W = 0`. -/
theorem one_sub_obliqueProjMat_mul {V W : Matrix I J R} (hWV : IsUnit (Wᴴ * V)) :
    (1 - obliqueProjMat V W) * obliqueProjMat V W = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, obliqueProjMat_mul_self hWV, sub_self]

end IsUnitPair

end ObliqueProjMatAlgebra

section ObliqueProjMatOne

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [StarRing R]

/-- The oblique projector associated with the pair `(1, 1)` is the identity matrix `1`. -/
@[simp, grind =] theorem obliqueProjMat_one :
    obliqueProjMat (1 : Matrix I I R) 1 = 1 := by
  simp [obliqueProjMat_def]

end ObliqueProjMatOne

/-! ### 2. Euclidean adjoint, range, kernel, complementarity, and orthogonal projection -/

section EuclideanObliqueProj

variable {I J 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [Fintype J] [DecidableEq J]

private lemma mem_orthogonal_range_toEuclideanLin_iff [DecidableEq I] (W : Matrix I J 𝕜)
    (x : EuclideanSpace 𝕜 I) :
    x ∈ (LinearMap.range W.toEuclideanLin)ᗮ ↔ Wᴴ.toEuclideanLin x = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun hx ↦ ?_, fun hx u hu ↦ ?_⟩
  · have hself : ⟪Wᴴ.toEuclideanLin x, Wᴴ.toEuclideanLin x⟫_𝕜 = 0 := by
      calc
        ⟪Wᴴ.toEuclideanLin x, Wᴴ.toEuclideanLin x⟫_𝕜
            = ⟪W.toEuclideanLin (Wᴴ.toEuclideanLin x), x⟫_𝕜 := by
              rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        _ = 0 := hx _ ⟨Wᴴ.toEuclideanLin x, rfl⟩
    exact inner_self_eq_zero.mp hself
  · rcases hu with ⟨z, rfl⟩
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hx,
      inner_zero_right]

section WithDecidableEqI

variable [DecidableEq I]

/-- The Euclidean adjoint of `(obliqueProjMat V W).toEuclideanLin` is
`(obliqueProjMat W V).toEuclideanLin`. -/
theorem toEuclideanLin_obliqueProjMat_adjoint (V W : Matrix I J 𝕜) :
    LinearMap.adjoint (obliqueProjMat V W).toEuclideanLin =
      (obliqueProjMat W V).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_obliqueProjMat]

/-- The Euclidean adjoint of `(1 - obliqueProjMat V W).toEuclideanLin` is
`(1 - obliqueProjMat W V).toEuclideanLin`. -/
theorem toEuclideanLin_one_sub_obliqueProjMat_adjoint (V W : Matrix I J 𝕜) :
    LinearMap.adjoint (1 - obliqueProjMat V W).toEuclideanLin =
      (1 - obliqueProjMat W V).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_sub, conjTranspose_one,
    conjTranspose_obliqueProjMat]

/-- When `IsUnit (Wᴴ * V)`, the range of `(obliqueProjMat V W).toEuclideanLin` equals
`LinearMap.range V.toEuclideanLin`. -/
theorem range_toEuclideanLin_obliqueProjMat {V W : Matrix I J 𝕜} (hWV : IsUnit (Wᴴ * V)) :
    LinearMap.range (obliqueProjMat V W).toEuclideanLin = LinearMap.range V.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨((Wᴴ * V)⁻¹ * Wᴴ).toEuclideanLin x, ?_⟩
    rw [obliqueProjMat_def, Matrix.mul_assoc]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  · rintro _ ⟨z, rfl⟩
    refine ⟨V.toEuclideanLin z, ?_⟩
    have hmul : (obliqueProjMat V W * V).toEuclideanLin z = V.toEuclideanLin z := by
      rw [obliqueProjMat_mul_left hWV]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul

/-- When `IsUnit (Wᴴ * V)`, the kernel of `(obliqueProjMat V W).toEuclideanLin` equals
`(LinearMap.range W.toEuclideanLin)ᗮ`. -/
theorem ker_toEuclideanLin_obliqueProjMat {V W : Matrix I J 𝕜} (hWV : IsUnit (Wᴴ * V)) :
    LinearMap.ker (obliqueProjMat V W).toEuclideanLin =
      (LinearMap.range W.toEuclideanLin)ᗮ := by
  ext x
  rw [LinearMap.mem_ker, mem_orthogonal_range_toEuclideanLin_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmul : (Wᴴ * obliqueProjMat V W).toEuclideanLin x = Wᴴ.toEuclideanLin x := by
      rw [conjTranspose_mul_obliqueProjMat hWV]
    rw [← hmul]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hx, map_zero]
  · rw [obliqueProjMat_def]
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hx, map_zero]

/-- When `V.IsUnitaryCols`, `(obliqueProjMat V V).toEuclideanLin` coincides with the orthogonal
projection `(LinearMap.range V.toEuclideanLin).starProjection.toLinearMap`. -/
theorem toEuclideanLin_obliqueProjMat_eq_starProjection {V : Matrix I J 𝕜}
    (hV : V.IsUnitaryCols) :
    (obliqueProjMat V V).toEuclideanLin =
      (LinearMap.range V.toEuclideanLin).starProjection.toLinearMap := by
  have hVV : IsUnit (Vᴴ * V) := by
    rw [isUnitaryCols_iff.mp hV]
    exact isUnit_one
  refine LinearMap.ext fun x ↦ ?_
  have hmem : (obliqueProjMat V V).toEuclideanLin x ∈ LinearMap.range V.toEuclideanLin := by
    rw [← range_toEuclideanLin_obliqueProjMat hVV]
    exact ⟨x, rfl⟩
  have horth : x - (obliqueProjMat V V).toEuclideanLin x ∈
      (LinearMap.range V.toEuclideanLin)ᗮ := by
    rw [mem_orthogonal_range_toEuclideanLin_iff]
    have hsub : x - (obliqueProjMat V V).toEuclideanLin x =
        (1 - obliqueProjMat V V).toEuclideanLin x := by
      rw [map_sub, LinearMap.sub_apply, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    have hmul : (Vᴴ * (1 - obliqueProjMat V V)).toEuclideanLin x = 0 := by
      rw [conjTranspose_mul_one_sub_obliqueProjMat hVV, map_zero, LinearMap.zero_apply]
    rw [hsub]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul
  exact (Submodule.eq_starProjection_of_mem_orthogonal hmem horth).symm

end WithDecidableEqI

/-- Direct-sum complementarity `IsCompl (LinearMap.range V.toEuclideanLin)
(LinearMap.range W.toEuclideanLin)ᗮ` whenever `IsUnit (Wᴴ * V)`. -/
theorem isCompl_range_orthogonal_of_isUnit {V W : Matrix I J 𝕜} (hWV : IsUnit (Wᴴ * V)) :
    IsCompl (LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin)ᗮ := by
  classical
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxV hxW
    have hxker : x ∈ LinearMap.ker (obliqueProjMat V W).toEuclideanLin := by
      rwa [ker_toEuclideanLin_obliqueProjMat hWV]
    rcases hxV with ⟨z, rfl⟩
    have hP : (obliqueProjMat V W).toEuclideanLin (V.toEuclideanLin z) = V.toEuclideanLin z := by
      have hmul : (obliqueProjMat V W * V).toEuclideanLin z = V.toEuclideanLin z := by
        rw [obliqueProjMat_mul_left hWV]
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul
    rw [← hP]
    exact LinearMap.mem_ker.mp hxker
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro x
    refine ⟨(obliqueProjMat V W).toEuclideanLin x, (1 - obliqueProjMat V W).toEuclideanLin x,
      ?_, ?_, ?_⟩
    · rw [← range_toEuclideanLin_obliqueProjMat hWV]
      exact ⟨x, rfl⟩
    · rw [mem_orthogonal_range_toEuclideanLin_iff]
      have hmul : (Wᴴ * (1 - obliqueProjMat V W)).toEuclideanLin x = 0 := by
        rw [conjTranspose_mul_one_sub_obliqueProjMat hWV, map_zero, LinearMap.zero_apply]
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul
    · rw [← LinearMap.add_apply, ← map_add, add_sub_cancel, toEuclideanLin, toLpLin_one,
        LinearMap.id_apply]

end EuclideanObliqueProj

/-! ### 3. Petrov–Galerkin solutions and abstract projected-vs-unprojected equivalence -/

section PetrovGalerkin

variable {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]

/-- A vector `x : EuclideanSpace 𝕜 I` is a *Petrov–Galerkin solution* for `A`, right-hand side `b`,
initial guess `x₀`, trial space `V`, and constraint space `W` if `x - x₀ ∈ V` and the residual
`b - A.toEuclideanLin x` lies in `Wᗮ`. -/
def IsPetrovGalerkinSol (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I)
    (V W : Submodule 𝕜 (EuclideanSpace 𝕜 I)) (x : EuclideanSpace 𝕜 I) : Prop :=
  x - x₀ ∈ V ∧ b - A.toEuclideanLin x ∈ Wᗮ

/-- Definitional expansion of `Matrix.IsPetrovGalerkinSol`. -/
theorem isPetrovGalerkinSol_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I)
    (V W : Submodule 𝕜 (EuclideanSpace 𝕜 I)) (x : EuclideanSpace 𝕜 I) :
    A.IsPetrovGalerkinSol b x₀ V W x ↔ x - x₀ ∈ V ∧ b - A.toEuclideanLin x ∈ Wᗮ := by rfl

/-- Simplification characterization of `Matrix.IsPetrovGalerkinSol`. -/
@[simp, grind =] theorem isPetrovGalerkinSol_iff {A : Matrix I I 𝕜} {b x₀ : EuclideanSpace 𝕜 I}
    {V W : Submodule 𝕜 (EuclideanSpace 𝕜 I)} {x : EuclideanSpace 𝕜 I} :
    A.IsPetrovGalerkinSol b x₀ V W x ↔ x - x₀ ∈ V ∧ b - A.toEuclideanLin x ∈ Wᗮ := by rfl

/-- Inner-product orthogonality form of `Matrix.IsPetrovGalerkinSol`. -/
theorem isPetrovGalerkinSol_iff_forall_inner_eq_zero {A : Matrix I I 𝕜}
    {b x₀ : EuclideanSpace 𝕜 I} {V W : Submodule 𝕜 (EuclideanSpace 𝕜 I)}
    {x : EuclideanSpace 𝕜 I} :
    A.IsPetrovGalerkinSol b x₀ V W x ↔
      x - x₀ ∈ V ∧ ∀ w ∈ W, ⟪w, b - A.toEuclideanLin x⟫_𝕜 = 0 := by
  simp only [isPetrovGalerkinSol_iff, Submodule.mem_orthogonal]

/-- Residual-predicate formulation of `Matrix.IsPetrovGalerkinSol`. -/
theorem isPetrovGalerkinSol_iff_linearResidual {A : Matrix I I 𝕜} {b x₀ : EuclideanSpace 𝕜 I}
    {V W : Submodule 𝕜 (EuclideanSpace 𝕜 I)} {x : EuclideanSpace 𝕜 I} :
    A.IsPetrovGalerkinSol b x₀ V W x ↔ x - x₀ ∈ V ∧ A.linearResidual b x ∈ Wᗮ := by
  rw [isPetrovGalerkinSol_iff, linearResidual_def]

private lemma isPetrovGalerkinSol_add_iff_zero (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I)
    (V W : Submodule 𝕜 (EuclideanSpace 𝕜 I)) (t : EuclideanSpace 𝕜 I) :
    A.IsPetrovGalerkinSol b x₀ V W (x₀ + t) ↔
      A.IsPetrovGalerkinSol (b - A.toEuclideanLin x₀) 0 V W t := by
  simp only [isPetrovGalerkinSol_iff, add_sub_cancel_left, sub_zero, map_add, sub_add_eq_sub_sub]

/-- **Abstract projected-vs-unprojected equivalence (arbitrary initial guess)**: for any square
matrices `A, Q` and any subspaces `V, W`, Petrov–Galerkin solution for `Q * A` with right-hand side
`Q b` and constraint space `W` is equivalent to Petrov–Galerkin solution for `A` with right-hand
side `b` and transformed constraint space `W.map Qᴴ.toEuclideanLin`. -/
theorem isPetrovGalerkinSol_mul_iff_map_conjTranspose_of_init (A Q : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (V W : Submodule 𝕜 (EuclideanSpace 𝕜 I))
    (x : EuclideanSpace 𝕜 I) :
    (Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin b) x₀ V W x ↔
      A.IsPetrovGalerkinSol b x₀ V (W.map Qᴴ.toEuclideanLin) x := by
  rw [isPetrovGalerkinSol_iff_forall_inner_eq_zero, isPetrovGalerkinSol_iff_forall_inner_eq_zero]
  refine and_congr Iff.rfl ?_
  have hres : Q.toEuclideanLin b - (Q * A).toEuclideanLin x =
      Q.toEuclideanLin (b - A.toEuclideanLin x) := by
    rw [map_sub, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [hres]
  constructor
  · intro h u hu
    rcases Submodule.mem_map.mp hu with ⟨w, hw, rfl⟩
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    exact h w hw
  · intro h w hw
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact h _ (Submodule.mem_map_of_mem hw)

/-- **Abstract projected-vs-unprojected equivalence**: for ANY square matrices `A, Q` and ANY
search and constraint subspaces `V, W`,
`IsPetrovGalerkinSol (Q * A) (Q.toEuclideanLin b) 0 V W t ↔
  IsPetrovGalerkinSol A b 0 V (W.map Qᴴ.toEuclideanLin) t`. -/
theorem isPetrovGalerkinSol_mul_iff_map_conjTranspose (A Q : Matrix I I 𝕜)
    (b : EuclideanSpace 𝕜 I) (V W : Submodule 𝕜 (EuclideanSpace 𝕜 I))
    (t : EuclideanSpace 𝕜 I) :
    (Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin b) 0 V W t ↔
      A.IsPetrovGalerkinSol b 0 V (W.map Qᴴ.toEuclideanLin) t :=
  isPetrovGalerkinSol_mul_iff_map_conjTranspose_of_init A Q b 0 V W t

/-- **Shifted abstract projected-vs-unprojected equivalence**:
`IsPetrovGalerkinSol (Q * A) (Q.toEuclideanLin (b - A.toEuclideanLin x₀)) 0 V W t ↔
  IsPetrovGalerkinSol A b x₀ V (W.map Qᴴ.toEuclideanLin) (x₀ + t)`. -/
theorem isPetrovGalerkinSol_mul_sub_iff_map_conjTranspose (A Q : Matrix I I 𝕜)
    (b x₀ : EuclideanSpace 𝕜 I) (V W : Submodule 𝕜 (EuclideanSpace 𝕜 I))
    (t : EuclideanSpace 𝕜 I) :
    (Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin (b - A.toEuclideanLin x₀)) 0 V W t ↔
      A.IsPetrovGalerkinSol b x₀ V (W.map Qᴴ.toEuclideanLin) (x₀ + t) := by
  rw [isPetrovGalerkinSol_mul_iff_map_conjTranspose, isPetrovGalerkinSol_add_iff_zero]

section CoordinateEquivalence

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **Coordinate equivalence for matrix Petrov–Galerkin equations**: for `V, W : Matrix I J 𝕜`,
`A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin) x`
holds iff there exists `y : EuclideanSpace 𝕜 J` such that `x = x₀ + V.toEuclideanLin y` and
`(Wᴴ * A * V).toEuclideanLin y = Wᴴ.toEuclideanLin (b - A.toEuclideanLin x₀)`. -/
theorem isPetrovGalerkinSol_range_iff (A : Matrix I I 𝕜) (V W : Matrix I J 𝕜)
    (b x₀ x : EuclideanSpace 𝕜 I) :
    A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin)
        (LinearMap.range W.toEuclideanLin) x ↔
      ∃ y : EuclideanSpace 𝕜 J,
        x = x₀ + V.toEuclideanLin y ∧
        (Wᴴ * A * V).toEuclideanLin y = Wᴴ.toEuclideanLin (b - A.toEuclideanLin x₀) := by
  rw [isPetrovGalerkinSol_iff, mem_orthogonal_range_toEuclideanLin_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, hres⟩
    have hx : x = x₀ + V.toEuclideanLin y := (sub_eq_iff_eq_add'.mp hy.symm)
    refine ⟨y, hx, ?_⟩
    rw [hx, map_add, sub_add_eq_sub_sub, map_sub] at hres
    have hmul : (Wᴴ * A * V).toEuclideanLin y = Wᴴ.toEuclideanLin (A.toEuclideanLin
        (V.toEuclideanLin y)) := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, sub_eq_zero.mp hres]
  · rintro ⟨y, rfl, hy⟩
    refine ⟨⟨y, by rw [add_sub_cancel_left]⟩, ?_⟩
    have hmul : Wᴴ.toEuclideanLin (A.toEuclideanLin (V.toEuclideanLin y)) =
        (Wᴴ * A * V).toEuclideanLin y := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [map_add, sub_add_eq_sub_sub, map_sub, hmul, hy, sub_self]

/-- Raw coordinate `mulVec` form of `Matrix.isPetrovGalerkinSol_range_iff`. -/
theorem isPetrovGalerkinSol_range_iff_mulVec (A : Matrix I I 𝕜) (V W : Matrix I J 𝕜)
    (b x₀ x : EuclideanSpace 𝕜 I) :
    A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin)
        (LinearMap.range W.toEuclideanLin) x ↔
      ∃ y : J → 𝕜,
        x.ofLp = x₀.ofLp + V *ᵥ y ∧
        (Wᴴ * A * V) *ᵥ y = Wᴴ *ᵥ (b.ofLp - A *ᵥ x₀.ofLp) := by
  rw [isPetrovGalerkinSol_range_iff]
  refine ⟨fun ⟨y, hy1, hy2⟩ ↦ ⟨y.ofLp, ?_, ?_⟩,
    fun ⟨y, hy1, hy2⟩ ↦ ⟨WithLp.toLp 2 y, ?_, ?_⟩⟩
  · simpa [toEuclideanLin, toLpLin_apply] using congr_arg WithLp.ofLp hy1
  · simpa [toEuclideanLin, toLpLin_apply, Matrix.mul_assoc] using congr_arg WithLp.ofLp hy2
  · apply WithLp.ofLp_injective 2
    simpa [toEuclideanLin, toLpLin_apply] using hy1
  · apply WithLp.ofLp_injective 2
    simpa [toEuclideanLin, toLpLin_apply, Matrix.mul_assoc] using hy2

/-- **Explicit inverse characterization for projected/unprojected Petrov–Galerkin equations**:
when `IsUnit (Wᴴ * Q * A * V)`, `x` solves the unprojected Petrov–Galerkin problem for `(A, b, x₀)`
with trial space `range V` and transformed constraint space `(range W).map Qᴴ.toEuclideanLin` iff
`x = x₀ + (V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀)`. -/
theorem isPetrovGalerkinSol_iff_eq_inv_of_isUnit {A Q : Matrix I I 𝕜} {V W : Matrix I J 𝕜}
    (h : IsUnit (Wᴴ * Q * A * V)) (b x₀ x : EuclideanSpace 𝕜 I) :
    A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin)
        ((LinearMap.range W.toEuclideanLin).map Qᴴ.toEuclideanLin) x ↔
      x = x₀ + (V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀) := by
  rw [← isPetrovGalerkinSol_mul_iff_map_conjTranspose_of_init, isPetrovGalerkinSol_range_iff]
  have hdet : IsUnit (Wᴴ * Q * A * V).det :=
    (Matrix.isUnit_iff_isUnit_det (Wᴴ * Q * A * V)).mp h
  have hassoc : Wᴴ * (Q * A) * V = Wᴴ * Q * A * V := by simp only [Matrix.mul_assoc]
  have hrhs : Wᴴ.toEuclideanLin (Q.toEuclideanLin b - (Q * A).toEuclideanLin x₀) =
      (Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀) := by
    have hQA : (Q * A).toEuclideanLin x₀ = Q.toEuclideanLin (A.toEuclideanLin x₀) := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hQA, ← map_sub, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hsol : (V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀) =
      V.toEuclideanLin ((Wᴴ * Q * A * V)⁻¹.toEuclideanLin
        ((Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀))) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [hassoc, hrhs, hsol]
  constructor
  · rintro ⟨y, rfl, hy⟩
    have hy' : y = (Wᴴ * Q * A * V)⁻¹.toEuclideanLin
        ((Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀)) := by
      have hinv := congr_arg (Wᴴ * Q * A * V)⁻¹.toEuclideanLin hy
      have hid : (Wᴴ * Q * A * V)⁻¹.toEuclideanLin ((Wᴴ * Q * A * V).toEuclideanLin y) = y := by
        have hmul : ((Wᴴ * Q * A * V)⁻¹ * (Wᴴ * Q * A * V)).toEuclideanLin y = y := by
          rw [nonsing_inv_mul _ hdet, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
        simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul
      rwa [hid] at hinv
    rw [hy']
  · rintro rfl
    refine ⟨(Wᴴ * Q * A * V)⁻¹.toEuclideanLin
        ((Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀)), rfl, ?_⟩
    have hmul : ((Wᴴ * Q * A * V) * (Wᴴ * Q * A * V)⁻¹).toEuclideanLin
        ((Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀)) =
        (Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀) := by
      rw [mul_nonsing_inv _ hdet, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul

/-- **Explicit inverse formula for unprojected Petrov–Galerkin solution**: when
`IsUnit (Wᴴ * Q * A * V)`, any solution `x` satisfies
`x = x₀ + (V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀)`. -/
theorem isPetrovGalerkinSol_eq_inv_of_isUnit {A Q : Matrix I I 𝕜} {V W : Matrix I J 𝕜}
    (h : IsUnit (Wᴴ * Q * A * V)) {b x₀ x : EuclideanSpace 𝕜 I}
    (hx : A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin)
      ((LinearMap.range W.toEuclideanLin).map Qᴴ.toEuclideanLin) x) :
    x = x₀ + (V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀) :=
  (isPetrovGalerkinSol_iff_eq_inv_of_isUnit h b x₀ x).mp hx

/-- **Existence and uniqueness for unprojected Petrov–Galerkin equations**: when
`IsUnit (Wᴴ * Q * A * V)`, there is a unique `x : EuclideanSpace 𝕜 I` satisfying
`A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin)
((LinearMap.range W.toEuclideanLin).map Qᴴ.toEuclideanLin) x`. -/
theorem existsUnique_isPetrovGalerkinSol_of_isUnit {A Q : Matrix I I 𝕜} {V W : Matrix I J 𝕜}
    (h : IsUnit (Wᴴ * Q * A * V)) (b x₀ : EuclideanSpace 𝕜 I) :
    ∃! x : EuclideanSpace 𝕜 I,
      A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin)
        ((LinearMap.range W.toEuclideanLin).map Qᴴ.toEuclideanLin) x := by
  refine ⟨x₀ + (V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀),
    (isPetrovGalerkinSol_iff_eq_inv_of_isUnit h b x₀ _).mpr rfl,
    fun x hx ↦ isPetrovGalerkinSol_eq_inv_of_isUnit h hx⟩

/-- **Explicit inverse formula for the projected Petrov–Galerkin problem**: when
`IsUnit (Wᴴ * Q * A * V)`, `t` solves
`(Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin (b - A.toEuclideanLin x₀)) 0
(LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin) t` iff
`t = (V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀)`. -/
theorem isPetrovGalerkinSol_mul_iff_eq_inv_of_isUnit {A Q : Matrix I I 𝕜} {V W : Matrix I J 𝕜}
    (h : IsUnit (Wᴴ * Q * A * V)) (b x₀ t : EuclideanSpace 𝕜 I) :
    (Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin (b - A.toEuclideanLin x₀)) 0
        (LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin) t ↔
      t = (V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀) := by
  rw [isPetrovGalerkinSol_mul_sub_iff_map_conjTranspose,
    isPetrovGalerkinSol_iff_eq_inv_of_isUnit h]
  exact ⟨fun ht ↦ add_left_cancel ht, fun ht ↦ congrArg (x₀ + ·) ht⟩

/-- **Explicit inverse formula for the projected correction `t`**: when `IsUnit (Wᴴ * Q * A * V)`,
any solution `t` to `(Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin (b - A.toEuclideanLin x₀)) 0
(LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin) t` equals
`(V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀)`. -/
theorem isPetrovGalerkinSol_mul_eq_inv_of_isUnit {A Q : Matrix I I 𝕜} {V W : Matrix I J 𝕜}
    (h : IsUnit (Wᴴ * Q * A * V)) {b x₀ t : EuclideanSpace 𝕜 I}
    (ht : (Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin (b - A.toEuclideanLin x₀)) 0
      (LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin) t) :
    t = (V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀) :=
  (isPetrovGalerkinSol_mul_iff_eq_inv_of_isUnit h b x₀ t).mp ht

/-- **Existence and uniqueness for the projected Petrov–Galerkin correction**: when
`IsUnit (Wᴴ * Q * A * V)`, there is a unique `t : EuclideanSpace 𝕜 I` satisfying
`(Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin (b - A.toEuclideanLin x₀)) 0
(LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin) t`. -/
theorem existsUnique_isPetrovGalerkinSol_mul_of_isUnit {A Q : Matrix I I 𝕜} {V W : Matrix I J 𝕜}
    (h : IsUnit (Wᴴ * Q * A * V)) (b x₀ : EuclideanSpace 𝕜 I) :
    ∃! t : EuclideanSpace 𝕜 I,
      (Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin (b - A.toEuclideanLin x₀)) 0
        (LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin) t := by
  refine ⟨(V * (Wᴴ * Q * A * V)⁻¹ * Wᴴ * Q).toEuclideanLin (b - A.toEuclideanLin x₀),
    (isPetrovGalerkinSol_mul_iff_eq_inv_of_isUnit h b x₀ _).mpr rfl,
    fun t ht ↦ isPetrovGalerkinSol_mul_eq_inv_of_isUnit h ht⟩

end CoordinateEquivalence

end PetrovGalerkin

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness for `Matrix.obliqueProjMat` on `Fin 2`**: non-orthogonal oblique pair
`V = [1, 0]ᵀ`, `W = [2, 1]ᵀ` with `V ≠ W`, `Wᴴ * V ≠ 1`, `IsUnit (Wᴴ * V)`,
`obliqueProjMat V W ≠ (obliqueProjMat V W)ᴴ`, idempotence `P * P = P`, and projection invariances
`P * V = V` and `Wᴴ * P = Wᴴ`. -/
theorem exists_obliqueProjMat_witness_fin_two :
    ∃ (V W : Matrix (Fin 2) (Fin 1) ℝ),
      V ≠ W ∧ Wᴴ * V ≠ 1 ∧ IsUnit (Wᴴ * V) ∧
      obliqueProjMat V W ≠ (obliqueProjMat V W)ᴴ ∧
      obliqueProjMat V W * obliqueProjMat V W = obliqueProjMat V W ∧
      obliqueProjMat V W * V = V ∧
      Wᴴ * obliqueProjMat V W = Wᴴ := by
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2 else 1
  have hVW_ne : V ≠ W := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [V, W] at h00
  have hWV_ne1 : Wᴴ * V ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [V, W, Matrix.mul_apply] at h00
  have hWV_det : (Wᴴ * V).det = 2 := by
    rw [Matrix.det_unique]
    simp [V, W, Matrix.mul_apply]
  have hWV : IsUnit (Wᴴ * V) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hWV_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hP_entry : obliqueProjMat V W = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (1 : ℝ) else 1 / 2) else 0 := by
    have hinv : (Wᴴ * V)⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [V, W, Matrix.mul_apply]
    rw [obliqueProjMat_def, hinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, W, Matrix.mul_apply]
  have hP_nonherm : obliqueProjMat V W ≠ (obliqueProjMat V W)ᴴ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    rw [hP_entry] at h01
    simp at h01
  exact ⟨V, W, hVW_ne, hWV_ne1, hWV, hP_nonherm, obliqueProjMat_mul_self hWV,
    obliqueProjMat_mul_left hWV, conjTranspose_mul_obliqueProjMat hWV⟩

/-- **Sharpness negative witness for `Matrix.obliqueProjMat` on `Fin 2`**: when `Wᴴ * V = 0`,
`¬ IsUnit (Wᴴ * V)` and `obliqueProjMat V W = 0`, so `obliqueProjMat V W * V = 0 ≠ V`. -/
theorem exists_not_isUnit_obliqueProjMat_fin_two :
    ∃ (V W : Matrix (Fin 2) (Fin 1) ℝ),
      V ≠ 0 ∧ W ≠ 0 ∧ Wᴴ * V = 0 ∧ ¬ IsUnit (Wᴴ * V) ∧
      obliqueProjMat V W = 0 ∧ obliqueProjMat V W * V ≠ V := by
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hV0 : V ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [V] at h00
  have hW0 : W ≠ 0 := fun h ↦ by
    have h10 := congr_fun (congr_fun h 1) 0
    simp [W] at h10
  have hWV0 : Wᴴ * V = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [V, W, Matrix.mul_apply]
  have hnot : ¬ IsUnit (Wᴴ * V) := by
    rw [hWV0]
    exact not_isUnit_zero
  have hP0 : obliqueProjMat V W = 0 := by
    rw [obliqueProjMat_def, hWV0, inv_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hPV : obliqueProjMat V W * V ≠ V := by
    rw [hP0, Matrix.zero_mul]
    exact fun h ↦ hV0 h.symm
  exact ⟨V, W, hV0, hW0, hWV0, hnot, hP0, hPV⟩

/-- **Non-vacuity and separation witness for the projected-vs-unprojected Petrov–Galerkin
equivalence on `Fin 2`**: with non-Hermitian `A`, non-orthogonal oblique augmentation projector
`Q = 1 - obliqueProjMat (A * U) Utilde`, non-orthogonal oblique pair `(V, W)` (`V ≠ W`,
`IsUnit (Wᴴ * V)`, `obliqueProjMat V W ≠ (obliqueProjMat V W)ᴴ`), nonzero initial guess `x₀`,
and `IsUnit (Wᴴ * Q * A * V)`, the correction `t = [0, 1]ᵀ` solves the projected problem and
`x₀ + t = [1, 1]ᵀ` solves the unprojected problem against `(range W).map Qᴴ.toEuclideanLin` while
failing to solve the unprojected problem against `range W`. -/
theorem exists_isPetrovGalerkinSol_proj_unproj_witness_fin_two :
    ∃ (U Utilde V W : Matrix (Fin 2) (Fin 1) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (b x₀ t : EuclideanSpace ℝ (Fin 2)),
      let Q := 1 - obliqueProjMat (A * U) Utilde
      let P := obliqueProjMat V W
      A ≠ Aᴴ ∧ V ≠ W ∧ IsUnit (Wᴴ * V) ∧ P ≠ Pᴴ ∧
      IsUnit (Utildeᴴ * (A * U)) ∧ Q ≠ Qᴴ ∧ IsUnit (Wᴴ * Q * A * V) ∧
      (Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin (b - A.toEuclideanLin x₀)) 0
        (LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin) t ∧
      A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin)
        ((LinearMap.range W.toEuclideanLin).map Qᴴ.toEuclideanLin) (x₀ + t) ∧
      ¬ A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin)
        (LinearMap.range W.toEuclideanLin) (x₀ + t) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else 3)
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Utilde : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 2
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 4 else 3
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 1 then 1 else 0
  have hA_nonherm : A ≠ Aᴴ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A] at h01
  have hVW_ne : V ≠ W := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [V, W] at h00
  have hWV_det : (Wᴴ * V).det = 2 := by
    rw [Matrix.det_unique]
    simp [V, W, Matrix.mul_apply]
  have hWV : IsUnit (Wᴴ * V) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hWV_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hP_entry : obliqueProjMat V W = Matrix.of fun i j ↦
      if i = 1 then (if j = 0 then (1 / 2 : ℝ) else 1) else 0 := by
    have hinv : (Wᴴ * V)⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [V, W, Matrix.mul_apply]
    rw [obliqueProjMat_def, hinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, W, Matrix.mul_apply]
  have hP_nonherm : obliqueProjMat V W ≠ (obliqueProjMat V W)ᴴ := fun h ↦ by
    have h10 := congr_fun (congr_fun h 1) 0
    rw [hP_entry] at h10
    simp at h10
  have hU_det : (Utildeᴴ * (A * U)).det = 2 := by
    rw [Matrix.det_unique]
    simp [A, U, Utilde, Matrix.mul_apply]
  have hU_unit : IsUnit (Utildeᴴ * (A * U)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hU_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1 - obliqueProjMat (A * U) Utilde
  have hQ_entry : Q = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (0 : ℝ) else -1) else (if j = 0 then 0 else 1) := by
    have hinv : (Utildeᴴ * (A * U))⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i; fin_cases j
      simp [A, U, Utilde, Matrix.mul_apply]
    dsimp only [Q]
    rw [obliqueProjMat_def, hinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, U, Utilde, Matrix.mul_apply]
  have hQ_nonherm : Q ≠ Qᴴ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    rw [hQ_entry] at h01
    simp at h01
  have hWQAV_det : (Wᴴ * Q * A * V).det = 3 := by
    rw [Matrix.det_unique, hQ_entry]
    simp [A, V, W, Matrix.mul_apply, Function.swap]
    norm_num
  have hWQAV : IsUnit (Wᴴ * Q * A * V) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hWQAV_det]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hproj : (Q * A).IsPetrovGalerkinSol (Q.toEuclideanLin (b - A.toEuclideanLin x₀)) 0
      (LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin) t := by
    rw [isPetrovGalerkinSol_range_iff]
    refine ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), ?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [V, t, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    · apply WithLp.ofLp_injective 2
      ext i; fin_cases i
      simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
        WithLp.ofLp_sub, Pi.sub_apply, hQ_entry]
      simp [A, V, W, b, x₀, Matrix.mul_apply]
  have hunproj : A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin)
      ((LinearMap.range W.toEuclideanLin).map Qᴴ.toEuclideanLin) (x₀ + t) :=
    (isPetrovGalerkinSol_mul_sub_iff_map_conjTranspose A Q b x₀
      (LinearMap.range V.toEuclideanLin) (LinearMap.range W.toEuclideanLin) t).mp hproj
  have hnot : ¬ A.IsPetrovGalerkinSol b x₀ (LinearMap.range V.toEuclideanLin)
      (LinearMap.range W.toEuclideanLin) (x₀ + t) := by
    intro h
    rw [isPetrovGalerkinSol_iff_forall_inner_eq_zero] at h
    have hinner := h.2 (W.toEuclideanLin (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))) ⟨_, rfl⟩
    simp only [toEuclideanLin, toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply',
      RCLike.conj_to_real, Fin.sum_univ_two, mulVec, dotProduct, WithLp.ofLp_sub,
      WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply] at hinner
    simp [A, W, b, x₀, t] at hinner
    norm_num at hinner
  exact ⟨U, Utilde, V, W, A, b, x₀, t, hA_nonherm, hVW_ne, hWV, hP_nonherm,
    hU_unit, hQ_nonherm, hWQAV, hproj, hunproj, hnot⟩

end Witnesses

end Matrix
