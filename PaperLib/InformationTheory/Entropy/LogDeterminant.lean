module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations

import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Log-Determinant Entropy, Conditional Entropy, and Mutual Information

This module develops the abstract Hilbert-space theory of log-determinant entropy, conditional
entropy, mutual information, and conditional mutual information for linear maps from
finite-dimensional complex inner product spaces into arbitrary complex inner product spaces
(without requiring finite-dimensionality or completeness on the codomain).

For a linear map `T : K →ₗ[ℂ] H` from a finite-dimensional complex inner product space `K` into
a complex inner product space `H`, the abstract absolute determinant `InformationTheory.absDet T`
is the nonnegative volume factor `LinearMap.normDet T`, characterized by the Gram determinant
formula `((absDet T : ℂ) ^ 2) = (Matrix.gram ℂ (fun i => T (b i))).det` for any orthonormal basis
`b` of `K`. Its extended-real logarithm `InformationTheory.logDetEntropy T : EReal` takes value
`⊥` on non-injective maps and satisfies exact chain rules, symmetry, nonnegativity, monotonicity,
subadditivity, and Koteljanskii's strong subadditivity inequality across all degenerate (`⊥`/`⊤`)
cases. Applying the framework to the square root `CFC.sqrt Q` of a positive-semidefinite matrix
`Q` yields the corresponding Gram-matrix entropy and mutual-information identities.

## Main declarations

* `InformationTheory.absDet`, `InformationTheory.absDet_pos_iff`,
  `InformationTheory.absDet_sq_eq_det_adjoint_comp`, `InformationTheory.absDet_comp_of_surjective`,
  `InformationTheory.exists_not_absDet_comp_eq_mul`.
* `InformationTheory.logDetEntropy`, `InformationTheory.orthProjCompl`,
  `InformationTheory.condLogDetEntropy`, `InformationTheory.condLogDetEntropyMap`,
  `InformationTheory.vecMap`, `InformationTheory.coprodMap`,
  `InformationTheory.logDetEntropy_coprodMap` (Chain Rule I).
* `InformationTheory.logDetMutualInfo`, `InformationTheory.logDetMutualInfoMap`,
  `InformationTheory.logDetMutualInfo_nonneg`, `InformationTheory.logDetMutualInfo_eq_zero_iff`,
  `InformationTheory.logDetEntropy_sub_mutualInfo` (Chain Rule II),
  `InformationTheory.logDetMutualInfo_symm`.
* `InformationTheory.condLogDetEntropy_le`, `InformationTheory.logDetEntropy_coprodMap_le`,
  `InformationTheory.logDetEntropy_strong_subadditivity` (Koteljanskii's inequality).
* `InformationTheory.condLogDetMutualInfo`, `InformationTheory.orthProjCompl_sup_of_ortho`,
  `InformationTheory.condLogDetEntropy_sub_condMutualInfo` (Conditional Chain Rule).
* `InformationTheory.logDetEntropy_eq_half_gram`, `InformationTheory.gramLogDetEntropy`,
  `InformationTheory.gramCondLogDetEntropy`, `InformationTheory.gramLogDetMutualInfo`,
  `InformationTheory.gramCondLogDetMutualInfo`,
  `InformationTheory.exists_pos_lt_top_logDetMutualInfo`.

All theorems are proved using only standard Lean axioms.
-/

public section

open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace InformationTheory

/-! ### Section 1: Abstract Absolute Determinant -/

section AbsDet

variable {J K L H : Type*}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The abstract absolute determinant of a complex linear map from a finite-dimensional inner
product space `K` into an arbitrary complex inner product space `H`. -/
noncomputable def absDet [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H) : ℝ :=
  LinearMap.normDet T

/-- Unfolding identity for `absDet`. -/
theorem absDet_def [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H) :
    absDet T = LinearMap.normDet T := by rfl

/-- The abstract absolute determinant is nonnegative. -/
theorem absDet_nonneg [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H) : 0 ≤ absDet T :=
  LinearMap.normDet_nonneg T

/-- The abstract absolute determinant vanishes if and only if `T` is not injective. -/
theorem absDet_eq_zero_iff [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H) :
    absDet T = 0 ↔ ¬ Function.Injective T :=
  T.normDet_eq_zero_tfae.out 1 6

/-- The abstract absolute determinant is strictly positive if and only if `T` is injective. -/
theorem absDet_pos_iff [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H) :
    0 < absDet T ↔ Function.Injective T := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ => not_not.mp ((absDet_eq_zero_iff T).not.mp hne.symm),
    fun hinj => ⟨absDet_nonneg T, Ne.symm ((absDet_eq_zero_iff T).not.mpr (not_not.mpr hinj))⟩⟩

/-- Basis-independence formula: for any orthonormal bases of `K` and `LinearMap.range T` of the
same index type, `absDet T` equals the modulus of the determinant of `T.rangeRestrict`. -/
theorem absDet_eq_norm_det_toMatrix_rangeRestrict [FiniteDimensional ℂ K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : K →ₗ[ℂ] H)
    (bK : OrthonormalBasis ι ℂ K) (bR : OrthonormalBasis ι ℂ (LinearMap.range T)) :
    absDet T = ‖(T.rangeRestrict.toMatrix bK.toBasis bR.toBasis).det‖ :=
  T.normDet_eq_norm_det_toMatrix_rangeRestrict bK bR

/-- Gram-determinant formula: the square of `absDet T` equals the determinant of the Gram matrix
of the images of any orthonormal basis of `K`. -/
theorem absDet_sq_eq_det_gram [FiniteDimensional ℂ K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : K →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ K) :
    ((absDet T : ℂ) ^ 2) = (Matrix.gram ℂ (fun i => T (b i))).det := by
  simpa [absDet_def] using T.normDet_sq_eq_det_gram b

/-- Adjoint-composition formula without finite-dimensionality on `H`, via `T.rangeRestrict`. -/
theorem absDet_sq_eq_det_rangeRestrict_adjoint_comp [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H) :
    ((absDet T : ℂ) ^ 2) = LinearMap.det (T.rangeRestrict.adjoint ∘ₗ T.rangeRestrict) := by
  have hcod : absDet T.rangeRestrict = absDet T := LinearMap.normDet_codRestrict (f := T) _
  rw [← hcod]
  simpa [absDet_def] using T.rangeRestrict.normDet_sq

/-- Adjoint-composition formula for finite-dimensional codomains `H`. -/
theorem absDet_sq_eq_det_adjoint_comp [FiniteDimensional ℂ K] [FiniteDimensional ℂ H]
    (T : K →ₗ[ℂ] H) :
    ((absDet T : ℂ) ^ 2) = LinearMap.det (T.adjoint ∘ₗ T) := by
  simpa [absDet_def] using T.normDet_sq

/-- Real-part adjoint-composition formula for finite-dimensional codomains `H`. -/
theorem absDet_sq_eq_re_det_adjoint_comp [FiniteDimensional ℂ K] [FiniteDimensional ℂ H]
    (T : K →ₗ[ℂ] H) :
    absDet T ^ 2 = (LinearMap.det (T.adjoint ∘ₗ T)).re := by
  have h := congrArg Complex.re (absDet_sq_eq_det_adjoint_comp T)
  simpa [← Complex.ofReal_pow] using h

/-- For an endomorphism, `absDet` equals the modulus of `LinearMap.det`. -/
theorem absDet_eq_abs_det [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] K) :
    absDet T = ‖LinearMap.det T‖ :=
  T.normDet_eq_norm_det

/-- Every linear isometry has abstract absolute determinant `1`. -/
@[simp]
theorem absDet_isometry [FiniteDimensional ℂ K] (f : K →ₗᵢ[ℂ] H) :
    absDet f.toLinearMap = 1 :=
  f.normDet_eq_one

/-- Every linear isometry equivalence has abstract absolute determinant `1`. -/
@[simp]
theorem absDet_linearIsometryEquiv [FiniteDimensional ℂ K] (e : K ≃ₗᵢ[ℂ] H) :
    absDet e.toLinearEquiv.toLinearMap = 1 :=
  absDet_isometry e.toLinearIsometry

/-- The identity linear map has abstract absolute determinant `1`. -/
@[simp]
theorem absDet_id [FiniteDimensional ℂ K] :
    absDet (LinearMap.id : K →ₗ[ℂ] K) = 1 :=
  LinearMap.normDet_id

/-- The subtype inclusion of a finite-dimensional submodule has abstract absolute determinant
`1`. -/
@[simp]
theorem absDet_subtype (M : Submodule ℂ H) [FiniteDimensional ℂ M] :
    absDet M.subtype = 1 :=
  absDet_isometry M.subtypeₗᵢ

/-- General composition formula for `absDet`. -/
theorem absDet_comp [FiniteDimensional ℂ J] (S : K →ₗ[ℂ] H) (T : J →ₗ[ℂ] K) :
    absDet (S.comp T) = absDet (S.domRestrict (LinearMap.range T)) * absDet T :=
  LinearMap.normDet_comp T S

/-- Multiplicativity of `absDet` when the inner map `T` is surjective. -/
theorem absDet_comp_of_surjective [FiniteDimensional ℂ J] [FiniteDimensional ℂ K]
    (S : K →ₗ[ℂ] H) (T : J →ₗ[ℂ] K) (hT : Function.Surjective T) :
    absDet (S.comp T) = absDet S * absDet T := by
  rw [absDet_comp]
  congr 1
  have htop : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hT
  have hid : (⊤ : Submodule ℂ K) = LinearMap.range (LinearMap.id : K →ₗ[ℂ] K) := by simp
  have hcomp := absDet_comp S (LinearMap.id : K →ₗ[ℂ] K)
  simp only [LinearMap.comp_id, absDet_id, mul_one] at hcomp
  have hdom : ∀ {P Q : Submodule ℂ K} [FiniteDimensional ℂ P] [FiniteDimensional ℂ Q],
      P = Q → absDet (S.domRestrict P) = absDet (S.domRestrict Q) := by
    rintro P Q _ _ rfl; rfl
  rw [hdom (htop.trans hid), ← hcomp]

/-- Sharpness witness for multiplicativity: without surjectivity of `T`, `absDet (S ∘ T)` need
not equal `absDet S * absDet T`. -/
theorem exists_not_absDet_comp_eq_mul :
    ∃ (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ) (T : ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      absDet (S.comp T) ≠ absDet S * absDet T := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let T : ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := LinearMap.toSpanSingleton ℂ _ e0
  let S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ := (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  refine ⟨S, T, ?_⟩
  have hST : S.comp T = LinearMap.id := by ext; simp [S, T, e0]
  have hS_not_inj : ¬ Function.Injective S := fun hinj => by
    have he1 : e1 = 0 := hinj (by simp [S, e1])
    have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) he1
    simp [e1] at h1
  rw [hST, absDet_id, (absDet_eq_zero_iff S).mpr hS_not_inj, zero_mul]
  exact one_ne_zero

end AbsDet

/-! ### Section 2: Log-Determinant Entropy, Projections, and Chain Rule I -/

section LogDetEntropy

variable {J K L H : Type*}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The log-determinant entropy of a linear map `T : K →ₗ[ℂ] H`, valued in `EReal`: it equals
`Real.log (absDet T)` when `T` is injective and `⊥` otherwise. -/
noncomputable def logDetEntropy [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H) : EReal :=
  @ite EReal (Function.Injective T) (Classical.propDecidable _)
    (Real.log (absDet T) : EReal) ⊥

/-- Unfolding identity for `logDetEntropy`. -/
theorem logDetEntropy_def [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    [Decidable (Function.Injective T)] :
    logDetEntropy T =
      if Function.Injective T then (Real.log (absDet T) : EReal) else ⊥ := by
  change @ite EReal (Function.Injective T) (Classical.propDecidable _) _ _ = _
  split_ifs <;> rfl

/-- Evaluation of `logDetEntropy` on an injective linear map. -/
theorem logDetEntropy_of_injective [FiniteDimensional ℂ K] {T : K →ₗ[ℂ] H}
    (hT : Function.Injective T) :
    logDetEntropy T = (Real.log (absDet T) : EReal) := by
  classical
  simp [logDetEntropy_def, hT]

/-- Evaluation of `logDetEntropy` on a non-injective linear map. -/
theorem logDetEntropy_of_not_injective [FiniteDimensional ℂ K] {T : K →ₗ[ℂ] H}
    (hT : ¬ Function.Injective T) :
    logDetEntropy T = ⊥ := by
  classical
  simp [logDetEntropy_def, hT]

/-- `logDetEntropy T = ⊥` if and only if `T` is not injective. -/
theorem logDetEntropy_eq_bot_iff [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H) :
    logDetEntropy T = ⊥ ↔ ¬ Function.Injective T := by
  by_cases hT : Function.Injective T
  · simp [logDetEntropy_of_injective hT, hT]
  · simp [logDetEntropy_of_not_injective hT, hT]

/-- `logDetEntropy` never takes the value `⊤`. -/
theorem logDetEntropy_ne_top [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H) :
    logDetEntropy T ≠ ⊤ := by
  by_cases hT : Function.Injective T
  · rw [logDetEntropy_of_injective hT]; exact EReal.coe_ne_top _
  · rw [logDetEntropy_of_not_injective hT]; exact bot_ne_top

/-- Every linear isometry has log-determinant entropy `0`. -/
@[simp]
theorem logDetEntropy_isometry [FiniteDimensional ℂ K] (f : K →ₗᵢ[ℂ] H) :
    logDetEntropy f.toLinearMap = 0 := by
  rw [logDetEntropy_of_injective f.injective, absDet_isometry, Real.log_one]; rfl

/-- Every linear isometry equivalence has log-determinant entropy `0`. -/
@[simp]
theorem logDetEntropy_linearIsometryEquiv [FiniteDimensional ℂ K] (e : K ≃ₗᵢ[ℂ] H) :
    logDetEntropy e.toLinearEquiv.toLinearMap = 0 :=
  logDetEntropy_isometry e.toLinearIsometry

/-- The identity map has log-determinant entropy `0`. -/
@[simp]
theorem logDetEntropy_id [FiniteDimensional ℂ K] :
    logDetEntropy (LinearMap.id : K →ₗ[ℂ] K) = 0 := by
  simpa using logDetEntropy_isometry (LinearIsometry.id : K →ₗᵢ[ℂ] K)

/-- The subtype inclusion of a finite-dimensional submodule has log-determinant entropy `0`. -/
@[simp]
theorem logDetEntropy_subtype (M : Submodule ℂ H) [FiniteDimensional ℂ M] :
    logDetEntropy M.subtype = 0 := by
  simpa using logDetEntropy_isometry M.subtypeₗᵢ

/-- General composition formula for `logDetEntropy` in `EReal`. -/
theorem logDetEntropy_comp [FiniteDimensional ℂ J] (S : K →ₗ[ℂ] H) (T : J →ₗ[ℂ] K) :
    logDetEntropy (S.comp T) =
      logDetEntropy (S.domRestrict (LinearMap.range T)) + logDetEntropy T := by
  by_cases hT : Function.Injective T
  · by_cases hS : Function.Injective (S.domRestrict (LinearMap.range T))
    · have hST : Function.Injective (S.comp T) := fun x y hxy =>
        hT (congrArg Subtype.val (hS (show (S.domRestrict (LinearMap.range T))
          ⟨T x, LinearMap.mem_range_self T x⟩ =
          (S.domRestrict (LinearMap.range T)) ⟨T y, LinearMap.mem_range_self T y⟩ from hxy)))
      rw [logDetEntropy_of_injective hST, logDetEntropy_of_injective hS,
        logDetEntropy_of_injective hT, absDet_comp,
        Real.log_mul ((absDet_pos_iff _).mpr hS).ne' ((absDet_pos_iff _).mpr hT).ne',
        EReal.coe_add]
    · have hST : ¬ Function.Injective (S.comp T) := fun hinj =>
        hS fun ⟨_, x, hx⟩ ⟨_, y, hy⟩ h => by
          subst hx; subst hy; exact Subtype.ext (congrArg T (hinj h))
      rw [logDetEntropy_of_not_injective hST, logDetEntropy_of_not_injective hS, EReal.bot_add]
  · have hST : ¬ Function.Injective (S.comp T) := fun hinj => hT (Function.Injective.of_comp hinj)
    rw [logDetEntropy_of_not_injective hST, logDetEntropy_of_not_injective hT, EReal.add_bot]

/-- Additivity of `logDetEntropy` under composition with a surjective inner map. -/
theorem logDetEntropy_comp_of_surjective [FiniteDimensional ℂ J] [FiniteDimensional ℂ K]
    (S : K →ₗ[ℂ] H) (T : J →ₗ[ℂ] K) (hT : Function.Surjective T) :
    logDetEntropy (S.comp T) = logDetEntropy S + logDetEntropy T := by
  by_cases hTin : Function.Injective T
  · by_cases hSin : Function.Injective S
    · have hST : Function.Injective (S.comp T) := fun x y hxy => hTin (hSin hxy)
      rw [logDetEntropy_of_injective hST, logDetEntropy_of_injective hSin,
        logDetEntropy_of_injective hTin, absDet_comp_of_surjective S T hT,
        Real.log_mul ((absDet_pos_iff S).mpr hSin).ne' ((absDet_pos_iff T).mpr hTin).ne',
        EReal.coe_add]
    · have hST : ¬ Function.Injective (S.comp T) := fun hinj =>
        hSin (Function.Injective.of_comp_right hinj hT)
      rw [logDetEntropy_of_not_injective hST, logDetEntropy_of_not_injective hSin, EReal.bot_add]
  · have hST : ¬ Function.Injective (S.comp T) := fun hinj =>
      hTin (Function.Injective.of_comp hinj)
    rw [logDetEntropy_of_not_injective hST, logDetEntropy_of_not_injective hTin, EReal.add_bot]

/-- The orthogonal projection onto the orthogonal complement `Mᗮ`, defined as
`1 - M.starProjection`. -/
noncomputable def orthProjCompl (M : Submodule ℂ H) [M.HasOrthogonalProjection] : H →L[ℂ] H :=
  1 - M.starProjection

/-- Unfolding identity for `orthProjCompl`. -/
theorem orthProjCompl_def (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    orthProjCompl M = 1 - M.starProjection := by rfl

/-- Evaluation of `orthProjCompl` at a vector. -/
@[simp]
theorem orthProjCompl_apply (M : Submodule ℂ H) [M.HasOrthogonalProjection] (x : H) :
    orthProjCompl M x = x - M.starProjection x := by
  rw [orthProjCompl_def]; rfl

/-- `orthProjCompl M` coincides with the orthogonal projection onto `Mᗮ`. -/
theorem orthProjCompl_eq_starProjection_orthogonal (M : Submodule ℂ H)
    [M.HasOrthogonalProjection] :
    orthProjCompl M = Mᗮ.starProjection :=
  (Submodule.starProjection_orthogonal' M).symm

/-- Every value of `orthProjCompl M` lies in `Mᗮ`. -/
theorem orthProjCompl_apply_mem_orthogonal (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    (x : H) : orthProjCompl M x ∈ Mᗮ := by
  rw [orthProjCompl_eq_starProjection_orthogonal]
  exact Mᗮ.starProjection_apply_mem x

/-- `orthProjCompl M` vanishes on `M`. -/
theorem orthProjCompl_apply_eq_zero_of_mem {M : Submodule ℂ H} [M.HasOrthogonalProjection]
    {x : H} (hx : x ∈ M) : orthProjCompl M x = 0 := by
  rw [orthProjCompl_eq_starProjection_orthogonal]
  exact Submodule.starProjection_orthogonal_apply_eq_zero hx

/-- `orthProjCompl M` fixes every vector in `Mᗮ`. -/
theorem orthProjCompl_apply_eq_self_of_mem_orthogonal {M : Submodule ℂ H}
    [M.HasOrthogonalProjection] {x : H} (hx : x ∈ Mᗮ) : orthProjCompl M x = x := by
  rw [orthProjCompl_eq_starProjection_orthogonal]
  exact Submodule.starProjection_eq_self_iff.mpr hx

/-- A vector lies in `Mᗮ` if and only if `M.starProjection` vanishes on it. -/
private theorem starProjection_eq_zero_iff_mem_orth {M : Submodule ℂ H}
    [M.HasOrthogonalProjection] {x : H} : M.starProjection x = 0 ↔ x ∈ Mᗮ := by
  have h : orthProjCompl M x = x ↔ x ∈ Mᗮ := by
    rw [orthProjCompl_eq_starProjection_orthogonal]
    exact Submodule.starProjection_eq_self_iff
  rw [← h, orthProjCompl_apply, sub_eq_self]

/-- Pythagorean decomposition for `orthProjCompl M`. -/
theorem norm_sq_eq_norm_starProjection_sq_add_norm_orthProjCompl_sq (M : Submodule ℂ H)
    [M.HasOrthogonalProjection] (x : H) :
    ‖x‖ ^ 2 = ‖M.starProjection x‖ ^ 2 + ‖orthProjCompl M x‖ ^ 2 := by
  have horth : ⟪M.starProjection x, orthProjCompl M x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal M (orthProjCompl M x)).mp
      (orthProjCompl_apply_mem_orthogonal M x) _ (M.starProjection_apply_mem x)
  have hsum : M.starProjection x + orthProjCompl M x = x := by simp [orthProjCompl_apply]
  have hpyth := norm_add_sq (𝕜 := ℂ) (M.starProjection x) (orthProjCompl M x)
  rw [hsum, horth] at hpyth
  simpa using hpyth

/-- `orthProjCompl M` is non-expansive. -/
theorem norm_orthProjCompl_apply_le (M : Submodule ℂ H) [M.HasOrthogonalProjection] (x : H) :
    ‖orthProjCompl M x‖ ≤ ‖x‖ := by
  have h := norm_sq_eq_norm_starProjection_sq_add_norm_orthProjCompl_sq M x
  nlinarith [sq_nonneg ‖M.starProjection x‖, norm_nonneg (orthProjCompl M x), norm_nonneg x]

/-- For pairwise orthogonal submodules admitting orthogonal projections, `orthProjCompl` of their
supremum factors as the composition of their orthogonal complement projections. -/
theorem orthProjCompl_sup_of_ortho {M N : Submodule ℂ H}
    [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] [(M ⊔ N).HasOrthogonalProjection]
    (hMN : M.IsOrtho N) :
    orthProjCompl (M ⊔ N) = (orthProjCompl N).comp (orthProjCompl M) := by
  ext x
  have hsup := Submodule.starProjection_sup_of_isOrtho hMN
  have hzero : N.starProjection (M.starProjection x) = 0 :=
    starProjection_eq_zero_iff_mem_orth.mpr (hMN (M.starProjection_apply_mem x))
  simp only [orthProjCompl_apply, ContinuousLinearMap.comp_apply, hsup,
    FunLike.coe_add, Pi.add_apply, map_sub, hzero, sub_zero]
  abel

/-- If `M` is finite-dimensional and `N` admits an orthogonal projection, then `M ⊔ N` admits an
orthogonal projection (without requiring completeness of `H`). -/
theorem hasOrthogonalProjection_sup_of_finiteDimensional (M N : Submodule ℂ H)
    [FiniteDimensional ℂ M] [N.HasOrthogonalProjection] :
    (M ⊔ N).HasOrthogonalProjection := by
  let M' : Submodule ℂ H := M.map (orthProjCompl N).toLinearMap
  have hM' : M'.IsOrtho N := by
    rintro _ ⟨x, _, rfl⟩ y hy
    exact (Submodule.mem_orthogonal N _).mp (orthProjCompl_apply_mem_orthogonal N x) y hy
  have heq : M ⊔ N = M' ⊔ N := by
    apply le_antisymm
    · refine sup_le (fun x hx => ?_) le_sup_right
      rw [show x = orthProjCompl N x + N.starProjection x by simp [orthProjCompl_apply]]
      exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ (N.starProjection_apply_mem x)
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨x, hx, rfl⟩
      change orthProjCompl N x ∈ M ⊔ N
      rw [orthProjCompl_apply]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hx)
        (Submodule.mem_sup_right (N.starProjection_apply_mem x))
  rw [heq]
  exact Submodule.hasOrthogonalProjection_sup_of_isOrtho hM'

/-- The conditional log-determinant entropy of `T : K →ₗ[ℂ] H` given a submodule `M` admitting an
orthogonal projection. -/
noncomputable def condLogDetEntropy [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    (M : Submodule ℂ H) [M.HasOrthogonalProjection] : EReal :=
  logDetEntropy ((orthProjCompl M).toLinearMap.comp T)

/-- Unfolding identity for `condLogDetEntropy`. -/
theorem condLogDetEntropy_def [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    condLogDetEntropy T M = logDetEntropy ((orthProjCompl M).toLinearMap.comp T) := by rfl

/-- Congruence for `condLogDetEntropy` in the conditioning submodule. -/
theorem condLogDetEntropy_congr [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    {M₁ M₂ : Submodule ℂ H} [M₁.HasOrthogonalProjection] [M₂.HasOrthogonalProjection]
    (h : M₁ = M₂) :
    condLogDetEntropy T M₁ = condLogDetEntropy T M₂ := by
  subst h; rfl

/-- `condLogDetEntropy` never takes the value `⊤`. -/
theorem condLogDetEntropy_ne_top [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    condLogDetEntropy T M ≠ ⊤ :=
  logDetEntropy_ne_top _

/-- The conditional log-determinant entropy of `T` given another linear map `S`, conditioning on
`LinearMap.range S`. -/
noncomputable def condLogDetEntropyMap [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) : EReal :=
  condLogDetEntropy T (LinearMap.range S)

/-- Unfolding identity for `condLogDetEntropyMap`. -/
theorem condLogDetEntropyMap_def [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) :
    condLogDetEntropyMap T S = condLogDetEntropy T (LinearMap.range S) := by rfl

/-- `condLogDetEntropyMap` never takes the value `⊤`. -/
theorem condLogDetEntropyMap_ne_top [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) :
    condLogDetEntropyMap T S ≠ ⊤ :=
  condLogDetEntropy_ne_top T (LinearMap.range S)

/-- The canonical one-dimensional linear map `c ↦ c • v` associated with a vector `v : H`. -/
def vecMap (v : H) : ℂ →ₗ[ℂ] H :=
  LinearMap.toSpanSingleton ℂ H v

/-- Unfolding identity for `vecMap`. -/
theorem vecMap_def (v : H) : vecMap v = LinearMap.toSpanSingleton ℂ H v := by rfl

/-- Evaluation of `vecMap`. -/
@[simp]
theorem vecMap_apply (v : H) (c : ℂ) : vecMap v c = c • v := by rfl

/-- The abstract absolute determinant of `vecMap v` is `‖v‖`. -/
theorem absDet_vecMap (v : H) : absDet (vecMap v) = ‖v‖ := by
  have h := absDet_sq_eq_det_gram (vecMap v) (OrthonormalBasis.singleton Unit ℂ)
  rw [Matrix.det_unique] at h
  simp only [OrthonormalBasis.singleton_apply, Matrix.gram_apply, vecMap_apply, one_smul,
    inner_self_eq_norm_sq_to_K] at h
  have hsq : absDet (vecMap v) ^ 2 = ‖v‖ ^ 2 :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h)
  exact (sq_eq_sq₀ (absDet_nonneg _) (norm_nonneg v)).mp hsq

/-- One-dimensional log-determinant entropy: `logDetEntropy (vecMap v)` is `⊥` if `v = 0` and
`Real.log ‖v‖` otherwise. -/
theorem logDetEntropy_vecMap (v : H) [Decidable (v = 0)] :
    logDetEntropy (vecMap v) = if v = 0 then ⊥ else (Real.log ‖v‖ : EReal) := by
  by_cases hv : v = 0
  · subst hv
    have hnot : ¬ Function.Injective (vecMap (0 : H)) := fun hinj =>
      one_ne_zero (hinj (by simp : vecMap (0 : H) 1 = vecMap 0 0))
    simp [logDetEntropy_of_not_injective hnot]
  · have hinj : Function.Injective (vecMap v) := fun a b hab =>
      sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact hab)).resolve_right hv)
    simp [hv, logDetEntropy_of_injective hinj, absDet_vecMap]

/-- One-dimensional conditional log-determinant entropy. -/
theorem condLogDetEntropy_vecMap (v : H) (M : Submodule ℂ H) [M.HasOrthogonalProjection]
    [Decidable (orthProjCompl M v = 0)] :
    condLogDetEntropy (vecMap v) M =
      if orthProjCompl M v = 0 then ⊥ else (Real.log ‖orthProjCompl M v‖ : EReal) := by
  have hcomp : (orthProjCompl M).toLinearMap.comp (vecMap v) = vecMap (orthProjCompl M v) := by
    ext; simp
  rw [condLogDetEntropy_def, hcomp, logDetEntropy_vecMap]

/-- The combined coproduct linear map `WithLp 2 (K × L) →ₗ[ℂ] H` sending `(x, y) ↦ T x + S y`. -/
def coprodMap (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) : WithLp 2 (K × L) →ₗ[ℂ] H :=
  T.coprod S ∘ₗ (WithLp.linearEquiv 2 ℂ (K × L)).toLinearMap

/-- Unfolding identity for `coprodMap`. -/
theorem coprodMap_def (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) :
    coprodMap T S = T.coprod S ∘ₗ (WithLp.linearEquiv 2 ℂ (K × L)).toLinearMap := by rfl

/-- Evaluation of `coprodMap`. -/
@[simp]
theorem coprodMap_apply (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) (p : WithLp 2 (K × L)) :
    coprodMap T S p = T (WithLp.ofLp p).1 + S (WithLp.ofLp p).2 := by rfl

/-- The range of `coprodMap T S` is the supremum of the ranges of `T` and `S`. -/
theorem range_coprodMap (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) :
    LinearMap.range (coprodMap T S) = LinearMap.range T ⊔ LinearMap.range S := by
  ext z
  simp only [LinearMap.mem_range, Submodule.mem_sup]
  exact ⟨fun ⟨p, hp⟩ => ⟨T (WithLp.ofLp p).1, ⟨_, rfl⟩, S (WithLp.ofLp p).2, ⟨_, rfl⟩, hp⟩,
    fun ⟨_, ⟨x, hx⟩, _, ⟨y, hy⟩, hxy⟩ => ⟨WithLp.toLp 2 (x, y), by simpa [hx, hy] using hxy⟩⟩

/-- Symmetry of `absDet` on `coprodMap`. -/
theorem absDet_coprodMap_comm [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) :
    absDet (coprodMap T S) = absDet (coprodMap S T) := by
  let e : WithLp 2 (K × L) ≃ₗᵢ[ℂ] WithLp 2 (L × K) :=
    LinearIsometryEquiv.withLpProdComm 2 ℂ K L
  have hcomp : coprodMap T S = (coprodMap S T).comp e.toLinearEquiv.toLinearMap := by
    ext p; simp [e, add_comm]
  rw [hcomp, absDet_comp_of_surjective _ _ e.surjective, absDet_linearIsometryEquiv, mul_one]

/-- Symmetry of `logDetEntropy` on `coprodMap`. -/
theorem logDetEntropy_coprodMap_comm [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) :
    logDetEntropy (coprodMap T S) = logDetEntropy (coprodMap S T) := by
  let e : WithLp 2 (K × L) ≃ₗᵢ[ℂ] WithLp 2 (L × K) :=
    LinearIsometryEquiv.withLpProdComm 2 ℂ K L
  have hcomp : coprodMap T S = (coprodMap S T).comp e.toLinearEquiv.toLinearMap := by
    ext p; simp [e, add_comm]
  rw [hcomp, logDetEntropy_comp_of_surjective _ _ e.surjective,
    logDetEntropy_linearIsometryEquiv, add_zero]

/-- Auxiliary unitriangular shear automorphism on `WithLp 2 (K × L)` has determinant `1`. -/
private theorem det_shear_eq_one [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (A : K →ₗ[ℂ] L) :
    LinearMap.det
      ((WithLp.linearEquiv 2 ℂ (K × L)).symm.toLinearMap ∘ₗ
        ((LinearMap.fst ℂ K L).prod (LinearMap.snd ℂ K L + A.comp (LinearMap.fst ℂ K L))) ∘ₗ
        (WithLp.linearEquiv 2 ℂ (K × L)).toLinearMap) = 1 := by
  let Φ : WithLp 2 (K × L) →ₗ[ℂ] WithLp 2 (K × L) :=
    (WithLp.linearEquiv 2 ℂ (K × L)).symm.toLinearMap ∘ₗ
      ((LinearMap.fst ℂ K L).prod (LinearMap.snd ℂ K L + A.comp (LinearMap.fst ℂ K L))) ∘ₗ
      (WithLp.linearEquiv 2 ℂ (K × L)).toLinearMap
  let bK := stdOrthonormalBasis ℂ K
  let bL := stdOrthonormalBasis ℂ L
  let b := bK.prod bL
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis Φ =
      Matrix.fromBlocks (1 : Matrix _ _ ℂ) 0
        (LinearMap.toMatrix bK.toBasis bL.toBasis A) (1 : Matrix _ _ ℂ) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
        simp [b, Φ, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply,
          Matrix.one_apply, orthonormal_iff_ite.mp bK.orthonormal i j]
      | inr j =>
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
        simp [b, Φ, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply]
    | inr i =>
      cases j with
      | inl j =>
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
        simp [b, Φ, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply,
          LinearMap.toMatrix_apply, bL.repr_apply_apply]
      | inr j =>
        rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
        simp [b, Φ, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply,
          Matrix.one_apply, orthonormal_iff_ite.mp bL.orthonormal i j]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]

/-- Chain Rule I at the level of `absDet`: the abstract absolute determinant of `coprodMap T S`
factors as `absDet S * absDet ((orthProjCompl (LinearMap.range S)).toLinearMap.comp T)`. -/
theorem absDet_coprodMap [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) :
    absDet (coprodMap T S) =
      absDet S * absDet ((orthProjCompl (LinearMap.range S)).toLinearMap.comp T) := by
  by_cases hS : Function.Injective S
  · let eS : L ≃ₗ[ℂ] LinearMap.range S := LinearEquiv.ofInjective S hS
    let P : H →ₗ[ℂ] LinearMap.range S := (LinearMap.range S).orthogonalProjectionOnto.toLinearMap
    let A : K →ₗ[ℂ] L := eS.symm.toLinearMap.comp (P.comp T)
    let Φ : WithLp 2 (K × L) →ₗ[ℂ] WithLp 2 (K × L) :=
      (WithLp.linearEquiv 2 ℂ (K × L)).symm.toLinearMap ∘ₗ
        ((LinearMap.fst ℂ K L).prod (LinearMap.snd ℂ K L + A.comp (LinearMap.fst ℂ K L))) ∘ₗ
        (WithLp.linearEquiv 2 ℂ (K × L)).toLinearMap
    have hΦ_apply : ∀ p : WithLp 2 (K × L),
        Φ p = WithLp.toLp 2 ((WithLp.ofLp p).1, (WithLp.ofLp p).2 + A (WithLp.ofLp p).1) :=
      fun _ => rfl
    have hΦ_surj : Function.Surjective Φ := fun p =>
      ⟨WithLp.toLp 2 ((WithLp.ofLp p).1, (WithLp.ofLp p).2 - A (WithLp.ofLp p).1), by
        apply WithLp.ofLp_injective
        rw [hΦ_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
        ext <;> simp⟩
    have hΦ_det : absDet Φ = 1 := by
      rw [absDet_eq_abs_det, det_shear_eq_one A, norm_one]
    let T' : K →ₗ[ℂ] H := (orthProjCompl (LinearMap.range S)).toLinearMap.comp T
    have hcomp : coprodMap T S = (coprodMap T' S).comp Φ := by
      ext p
      have hSA : S (A (WithLp.ofLp p).1) =
          (LinearMap.range S).starProjection (T (WithLp.ofLp p).1) := by
        dsimp only [A, P, LinearMap.comp_apply, LinearEquiv.coe_coe,
          ContinuousLinearMap.coe_coe]
        change (eS (eS.symm ((LinearMap.range S).orthogonalProjectionOnto
          (T (WithLp.ofLp p).1))) : H) = _
        rw [eS.apply_symm_apply, Submodule.starProjection_apply]
      rw [LinearMap.comp_apply, hΦ_apply, coprodMap_apply, coprodMap_apply]
      change T (WithLp.ofLp p).1 + S (WithLp.ofLp p).2 =
        orthProjCompl (LinearMap.range S) (T (WithLp.ofLp p).1) +
          S ((WithLp.ofLp p).2 + A (WithLp.ofLp p).1)
      rw [orthProjCompl_apply, map_add, hSA]
      abel
    have horth : ∀ (x : K) (y : L), ⟪T' x, S y⟫_ℂ = 0 := fun x y => by
      rw [inner_eq_zero_symm]
      exact (Submodule.mem_orthogonal (LinearMap.range S) _).mp
        (orthProjCompl_apply_mem_orthogonal (LinearMap.range S) (T x)) (S y) ⟨y, rfl⟩
    rw [hcomp, absDet_comp_of_surjective _ _ hΦ_surj, hΦ_det, mul_one,
      absDet_def, coprodMap_def, LinearMap.normDet_coprod_of_orthogonal T' S horth,
      mul_comm, ← absDet_def, ← absDet_def]
  · have hnot : ¬ Function.Injective (coprodMap T S) := fun hinj => hS fun y₁ y₂ hy => by
      have hpair : WithLp.toLp 2 ((0 : K), y₁) = WithLp.toLp 2 ((0 : K), y₂) :=
        hinj (by simp [hy])
      simpa using congrArg (fun p => (WithLp.ofLp p).2) hpair
    rw [(absDet_eq_zero_iff _).mpr hnot, (absDet_eq_zero_iff S).mpr hS, zero_mul]

/-- **Chain Rule I**: for any linear maps `T : K →ₗ[ℂ] H` and `S : L →ₗ[ℂ] H`, the
log-determinant entropy of their coproduct equals `logDetEntropy S + condLogDetEntropyMap T S`
in `EReal`. -/
theorem logDetEntropy_coprodMap [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (T : K →ₗ[ℂ] H) (S : L →ₗ[ℂ] H) :
    logDetEntropy (coprodMap T S) = logDetEntropy S + condLogDetEntropyMap T S := by
  let T' : K →ₗ[ℂ] H := (orthProjCompl (LinearMap.range S)).toLinearMap.comp T
  rw [condLogDetEntropyMap_def, condLogDetEntropy_def]
  change logDetEntropy (coprodMap T S) = logDetEntropy S + logDetEntropy T'
  by_cases hS : Function.Injective S
  · by_cases hT' : Function.Injective T'
    · have hcop : Function.Injective (coprodMap T S) := (absDet_pos_iff _).mp (by
        rw [absDet_coprodMap]
        exact mul_pos ((absDet_pos_iff S).mpr hS) ((absDet_pos_iff T').mpr hT'))
      rw [logDetEntropy_of_injective hcop, logDetEntropy_of_injective hS,
        logDetEntropy_of_injective hT', absDet_coprodMap,
        Real.log_mul ((absDet_pos_iff S).mpr hS).ne' ((absDet_pos_iff T').mpr hT').ne',
        EReal.coe_add]
    · have hcop : ¬ Function.Injective (coprodMap T S) := (absDet_eq_zero_iff _).mp (by
        rw [absDet_coprodMap, (absDet_eq_zero_iff T').mpr hT', mul_zero])
      rw [logDetEntropy_of_not_injective hcop, logDetEntropy_of_not_injective hT', EReal.add_bot]
  · have hcop : ¬ Function.Injective (coprodMap T S) := (absDet_eq_zero_iff _).mp (by
      rw [absDet_coprodMap, (absDet_eq_zero_iff S).mpr hS, zero_mul])
    rw [logDetEntropy_of_not_injective hcop, logDetEntropy_of_not_injective hS, EReal.bot_add]

end LogDetEntropy

/-! ### Section 3: Mutual Information, Chain Rule II, Symmetry, and Inequalities -/

section MutualInfo

variable {J K L H : Type*}
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The log-determinant mutual information between a finite-dimensional submodule `M` and a
submodule `N` admitting an orthogonal projection. -/
noncomputable def logDetMutualInfo (M N : Submodule ℂ H)
    [FiniteDimensional ℂ M] [N.HasOrthogonalProjection] : EReal :=
  - logDetEntropy ((orthProjCompl N).toLinearMap.comp M.subtype)

/-- Unfolding identity for `logDetMutualInfo`. -/
theorem logDetMutualInfo_def (M N : Submodule ℂ H)
    [FiniteDimensional ℂ M] [N.HasOrthogonalProjection] :
    logDetMutualInfo M N = - logDetEntropy ((orthProjCompl N).toLinearMap.comp M.subtype) := by rfl

/-- Congruence for `logDetMutualInfo` in both submodules. -/
theorem logDetMutualInfo_congr {M₁ M₂ N₁ N₂ : Submodule ℂ H}
    [FiniteDimensional ℂ M₁] [FiniteDimensional ℂ M₂]
    [N₁.HasOrthogonalProjection] [N₂.HasOrthogonalProjection]
    (hM : M₁ = M₂) (hN : N₁ = N₂) :
    logDetMutualInfo M₁ N₁ = logDetMutualInfo M₂ N₂ := by
  subst hM; subst hN; rfl

/-- The log-determinant mutual information between a linear map `T` and a submodule `N` admitting
an orthogonal projection, defined via `LinearMap.range T`. -/
noncomputable def logDetMutualInfoMap [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    (N : Submodule ℂ H) [N.HasOrthogonalProjection] : EReal :=
  logDetMutualInfo (LinearMap.range T) N

/-- Unfolding identity for `logDetMutualInfoMap`. -/
theorem logDetMutualInfoMap_def [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    (N : Submodule ℂ H) [N.HasOrthogonalProjection] :
    logDetMutualInfoMap T N = logDetMutualInfo (LinearMap.range T) N := by rfl

/-- `logDetMutualInfo` never takes the value `⊥`. -/
theorem logDetMutualInfo_ne_bot (M N : Submodule ℂ H)
    [FiniteDimensional ℂ M] [N.HasOrthogonalProjection] :
    logDetMutualInfo M N ≠ ⊥ := by
  rw [logDetMutualInfo_def]
  exact fun h => logDetEntropy_ne_top _ (EReal.neg_eq_bot_iff.mp h)

/-- Combined spectral characterization: projecting a finite-dimensional submodule `M` onto `Nᗮ`
satisfies `absDet ≤ 1`, with equality if and only if `M.IsOrtho N`. -/
private theorem absDet_orthProjCompl_subtype_le_one_and_eq_iff (M N : Submodule ℂ H)
    [FiniteDimensional ℂ M] [N.HasOrthogonalProjection] :
    absDet ((orthProjCompl N).toLinearMap.comp M.subtype) ≤ 1 ∧
      (absDet ((orthProjCompl N).toLinearMap.comp M.subtype) = 1 ↔ M.IsOrtho N) := by
  let A : M →ₗ[ℂ] H := (orthProjCompl N).toLinearMap.comp M.subtype
  let f : M →ₗ[ℂ] LinearMap.range A := A.rangeRestrict
  let B : M →ₗ[ℂ] M := f.adjoint ∘ₗ f
  have hB_symm : B.IsSymmetric := fun x y => by
    simp only [B, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have heig_eq : ∀ i : Fin (Module.finrank ℂ M),
      hB_symm.eigenvalues rfl i = ‖A (hB_symm.eigenvectorBasis rfl i)‖ ^ 2 := fun i => by
    let v : M := hB_symm.eigenvectorBasis rfl i
    have hv_norm : ‖v‖ = 1 := (hB_symm.eigenvectorBasis rfl).orthonormal.1 i
    have h1 : ⟪v, B v⟫_ℂ = ((‖A v‖ ^ 2 : ℝ) : ℂ) := by
      have : ⟪v, B v⟫_ℂ = ⟪f v, f v⟫_ℂ := by simp [B, LinearMap.adjoint_inner_right]
      rw [this, inner_self_eq_norm_sq_to_K, show ‖f v‖ = ‖A v‖ from rfl]
      push_cast; rfl
    have h2 : ⟪v, B v⟫_ℂ = (hB_symm.eigenvalues rfl i : ℂ) := by
      rw [hB_symm.apply_eigenvectorBasis rfl i, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hv_norm]
      simp
    exact Complex.ofReal_injective (h2.symm.trans h1)
  have heig_bounds : ∀ i : Fin (Module.finrank ℂ M),
      0 ≤ hB_symm.eigenvalues rfl i ∧ hB_symm.eigenvalues rfl i ≤ 1 := fun i => by
    rw [heig_eq i]
    have hle : ‖A (hB_symm.eigenvectorBasis rfl i)‖ ≤
        ‖((hB_symm.eigenvectorBasis rfl i : M) : H)‖ := norm_orthProjCompl_apply_le N _
    have hv1 : ‖((hB_symm.eigenvectorBasis rfl i : M) : H)‖ = 1 :=
      (hB_symm.eigenvectorBasis rfl).orthonormal.1 i
    rw [hv1] at hle
    exact ⟨sq_nonneg _, by nlinarith [norm_nonneg (A (hB_symm.eigenvectorBasis rfl i))]⟩
  have hsq_re : absDet A ^ 2 = ∏ i : Fin (Module.finrank ℂ M), hB_symm.eigenvalues rfl i := by
    have hre := congrArg Complex.re
      ((absDet_sq_eq_det_rangeRestrict_adjoint_comp A).trans (hB_symm.det_eq_prod_eigenvalues rfl))
    simpa [← Complex.ofReal_pow, ← Complex.ofReal_prod] using hre
  have hprod_le : ∏ i : Fin (Module.finrank ℂ M), hB_symm.eigenvalues rfl i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (heig_bounds i).1) (fun i _ => (heig_bounds i).2)
  refine ⟨by nlinarith [absDet_nonneg A, hsq_re, hprod_le], ?_, ?_⟩
  · intro hA
    have hprod_eq : ∏ i : Fin (Module.finrank ℂ M), hB_symm.eigenvalues rfl i = 1 := by
      rw [← hsq_re, hA, one_pow]
    have hall_one : ∀ i : Fin (Module.finrank ℂ M), hB_symm.eigenvalues rfl i = 1 := fun i => by
      by_contra hne
      have hlt : hB_symm.eigenvalues rfl i < 1 := lt_of_le_of_ne (heig_bounds i).2 hne
      have hsplit : ∏ j : Fin (Module.finrank ℂ M), hB_symm.eigenvalues rfl j =
          hB_symm.eigenvalues rfl i * ∏ j ∈ Finset.univ.erase i, hB_symm.eigenvalues rfl j :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      have hrest_le : ∏ j ∈ Finset.univ.erase i, hB_symm.eigenvalues rfl j ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => (heig_bounds j).1) (fun j _ => (heig_bounds j).2)
      have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, hB_symm.eigenvalues rfl j :=
        Finset.prod_nonneg (fun j _ => (heig_bounds j).1)
      nlinarith [(heig_bounds i).1]
    have hbasis_zero : ∀ i : Fin (Module.finrank ℂ M),
        N.starProjection ((hB_symm.eigenvectorBasis rfl i : M) : H) = 0 := fun i => by
      have hpyth := norm_sq_eq_norm_starProjection_sq_add_norm_orthProjCompl_sq N
        ((hB_symm.eigenvectorBasis rfl i : M) : H)
      have hv1 : ‖((hB_symm.eigenvectorBasis rfl i : M) : H)‖ = 1 :=
        (hB_symm.eigenvectorBasis rfl).orthonormal.1 i
      have hAv1 : ‖orthProjCompl N ((hB_symm.eigenvectorBasis rfl i : M) : H)‖ ^ 2 = 1 := by
        simpa [A, heig_eq i] using hall_one i
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hv1, one_pow, hAv1] at hpyth; linarith))
    intro x hx y hy
    let bM := (hB_symm.eigenvectorBasis rfl).toBasis
    have hx_eq : x = ∑ i, bM.repr ⟨x, hx⟩ i • ((hB_symm.eigenvectorBasis rfl i : M) : H) := by
      have hsum := congrArg M.subtype (bM.sum_repr ⟨x, hx⟩).symm
      simpa only [Submodule.coe_subtype, map_sum, map_smul, bM,
        OrthonormalBasis.coe_toBasis] using hsum
    have hprojx : N.starProjection x = 0 := by
      rw [hx_eq, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hbasis_zero i, smul_zero]
    exact (Submodule.mem_orthogonal N x).mp (starProjection_eq_zero_iff_mem_orth.mp hprojx) y hy
  · intro hMN
    have hA_eq : A = M.subtype := by
      ext ⟨x, hx⟩
      simpa [A] using orthProjCompl_apply_eq_self_of_mem_orthogonal (hMN hx)
    change absDet A = 1
    rw [hA_eq, absDet_subtype]

/-- **Nonnegativity of log-determinant mutual information**: `0 ≤ logDetMutualInfo M N`. -/
theorem logDetMutualInfo_nonneg (M N : Submodule ℂ H)
    [FiniteDimensional ℂ M] [N.HasOrthogonalProjection] :
    0 ≤ logDetMutualInfo M N := by
  rw [logDetMutualInfo_def]
  let A : M →ₗ[ℂ] H := (orthProjCompl N).toLinearMap.comp M.subtype
  by_cases hA : Function.Injective A
  · rw [logDetEntropy_of_injective hA, ← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hle : Real.log (absDet A) ≤ 0 :=
      Real.log_nonpos (absDet_nonneg A) (absDet_orthProjCompl_subtype_le_one_and_eq_iff M N).1
    linarith
  · rw [logDetEntropy_of_not_injective hA, EReal.neg_bot]; exact le_top

/-- **Zero characterization of log-determinant mutual information**: `logDetMutualInfo M N = 0`
if and only if `M` and `N` are orthogonal (`M.IsOrtho N`). -/
theorem logDetMutualInfo_eq_zero_iff (M N : Submodule ℂ H)
    [FiniteDimensional ℂ M] [N.HasOrthogonalProjection] :
    logDetMutualInfo M N = 0 ↔ M.IsOrtho N := by
  rw [logDetMutualInfo_def]
  let A : M →ₗ[ℂ] H := (orthProjCompl N).toLinearMap.comp M.subtype
  have heq := (absDet_orthProjCompl_subtype_le_one_and_eq_iff M N).2
  by_cases hA : Function.Injective A
  · rw [logDetEntropy_of_injective hA, ← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
      neg_eq_zero, Real.log_eq_zero]
    have hpos : 0 < absDet A := (absDet_pos_iff A).mpr hA
    exact ⟨fun h => heq.mp (by rcases h with h | h | h <;> linarith),
      fun horth => Or.inr (Or.inl (heq.mpr horth))⟩
  · rw [logDetEntropy_of_not_injective hA, EReal.neg_bot]
    exact ⟨fun h => absurd h EReal.top_ne_zero,
      fun horth => absurd ((absDet_pos_iff A).mp (by linarith [heq.mpr horth])) hA⟩

/-- Explicit inner-product form of `logDetMutualInfo_eq_zero_iff`. -/
theorem logDetMutualInfo_eq_zero_iff_inner (M N : Submodule ℂ H)
    [FiniteDimensional ℂ M] [N.HasOrthogonalProjection] :
    logDetMutualInfo M N = 0 ↔ ∀ x ∈ M, ∀ y ∈ N, ⟪x, y⟫_ℂ = 0 := by
  rw [logDetMutualInfo_eq_zero_iff, Submodule.isOrtho_iff_inner_eq]

/-- **Chain Rule II**: `logDetEntropy T - logDetMutualInfoMap T N = condLogDetEntropy T N` in
`EReal`. -/
theorem logDetEntropy_sub_mutualInfo [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    (N : Submodule ℂ H) [N.HasOrthogonalProjection] :
    logDetEntropy T - logDetMutualInfoMap T N = condLogDetEntropy T N := by
  rw [condLogDetEntropy_def, logDetEntropy_comp, logDetMutualInfoMap_def, logDetMutualInfo_def]
  change logDetEntropy T + - -logDetEntropy ((orthProjCompl N).toLinearMap.comp
    (LinearMap.range T).subtype) = _
  rw [neg_neg, add_comm]
  rfl

/-- Entropy-mutual-information decomposition of a coproduct map:
`logDetEntropy (coprodMap S T) = logDetEntropy S + logDetEntropy T -
  logDetMutualInfo (LinearMap.range S) (LinearMap.range T)`. -/
theorem logDetEntropy_coprodMap_sub_mutualInfo [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (S : K →ₗ[ℂ] H) (T : L →ₗ[ℂ] H) :
    logDetEntropy (coprodMap S T) =
      logDetEntropy S + logDetEntropy T -
        logDetMutualInfo (LinearMap.range S) (LinearMap.range T) := by
  rw [logDetEntropy_coprodMap, condLogDetEntropyMap_def, ← logDetEntropy_sub_mutualInfo,
    logDetMutualInfoMap_def]
  have hS := logDetEntropy_ne_top S
  have hT := logDetEntropy_ne_top T
  have hI := logDetMutualInfo_ne_bot (LinearMap.range S) (LinearMap.range T)
  generalize logDetEntropy S = a, logDetEntropy T = b,
    logDetMutualInfo (LinearMap.range S) (LinearMap.range T) = c at hS hT hI ⊢
  cases a <;> cases b <;> cases c <;> simp_all
  simp only [← EReal.coe_sub, ← EReal.coe_add]
  congr 1; ring

/-- **Symmetry of log-determinant mutual information**: for finite-dimensional submodules `M` and
`N`, `logDetMutualInfo M N = logDetMutualInfo N M`. -/
theorem logDetMutualInfo_symm (M N : Submodule ℂ H)
    [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] :
    logDetMutualInfo M N = logDetMutualInfo N M := by
  have h1 := logDetEntropy_coprodMap_sub_mutualInfo M.subtype N.subtype
  have h2 := logDetEntropy_coprodMap_sub_mutualInfo N.subtype M.subtype
  rw [logDetEntropy_subtype, logDetEntropy_subtype, zero_add, zero_sub,
    logDetMutualInfo_congr (Submodule.range_subtype M) (Submodule.range_subtype N)] at h1
  rw [logDetEntropy_subtype, logDetEntropy_subtype, zero_add, zero_sub,
    logDetMutualInfo_congr (Submodule.range_subtype N) (Submodule.range_subtype M)] at h2
  have hcomm := logDetEntropy_coprodMap_comm M.subtype N.subtype
  rw [h1, h2] at hcomm
  exact neg_inj.mp hcomm

/-- **Monotonicity (conditioning reduces entropy)**: `condLogDetEntropy T N ≤ logDetEntropy T`. -/
theorem condLogDetEntropy_le [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    (N : Submodule ℂ H) [N.HasOrthogonalProjection] :
    condLogDetEntropy T N ≤ logDetEntropy T := by
  rw [← logDetEntropy_sub_mutualInfo T N, logDetMutualInfoMap_def]
  simpa using EReal.sub_le_sub (le_refl (logDetEntropy T))
    (logDetMutualInfo_nonneg (LinearMap.range T) N)

/-- **Equality characterization for monotonicity**: conditioning preserves entropy if and only if
`logDetEntropy T = ⊥` or `LinearMap.range T` is orthogonal to `N`. -/
theorem condLogDetEntropy_eq_iff [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    (N : Submodule ℂ H) [N.HasOrthogonalProjection] :
    condLogDetEntropy T N = logDetEntropy T ↔
      logDetEntropy T = ⊥ ∨ ∀ x ∈ LinearMap.range T, ∀ y ∈ N, ⟪x, y⟫_ℂ = 0 := by
  rw [← logDetEntropy_sub_mutualInfo T N,
    ← logDetMutualInfo_eq_zero_iff_inner (LinearMap.range T) N]
  change logDetEntropy T - logDetMutualInfoMap T N = logDetEntropy T ↔
    logDetEntropy T = ⊥ ∨ logDetMutualInfoMap T N = 0
  have hT := logDetEntropy_ne_top T
  have hI := logDetMutualInfo_ne_bot (LinearMap.range T) N
  generalize logDetEntropy T = a, logDetMutualInfoMap T N = c at hT hI ⊢
  cases a <;> cases c <;> simp_all [← EReal.coe_sub, ← EReal.coe_zero]

/-- **Subadditivity of log-determinant entropy**:
`logDetEntropy (coprodMap S T) ≤ logDetEntropy S + logDetEntropy T`. -/
theorem logDetEntropy_coprodMap_le [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (S : K →ₗ[ℂ] H) (T : L →ₗ[ℂ] H) :
    logDetEntropy (coprodMap S T) ≤ logDetEntropy S + logDetEntropy T := by
  rw [logDetEntropy_coprodMap_sub_mutualInfo]
  simpa using EReal.sub_le_sub (le_refl (logDetEntropy S + logDetEntropy T))
    (logDetMutualInfo_nonneg (LinearMap.range S) (LinearMap.range T))

/-- **Equality characterization for subadditivity**: `logDetEntropy (coprodMap S T)` equals
`logDetEntropy S + logDetEntropy T` if and only if the sum is `⊥` or the ranges of `S` and `T`
are orthogonal. -/
theorem logDetEntropy_coprodMap_eq_add_iff [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (S : K →ₗ[ℂ] H) (T : L →ₗ[ℂ] H) :
    logDetEntropy (coprodMap S T) = logDetEntropy S + logDetEntropy T ↔
      logDetEntropy S + logDetEntropy T = ⊥ ∨
        ∀ x ∈ LinearMap.range S, ∀ y ∈ LinearMap.range T, ⟪x, y⟫_ℂ = 0 := by
  rw [logDetEntropy_coprodMap_sub_mutualInfo,
    ← logDetMutualInfo_eq_zero_iff_inner (LinearMap.range S) (LinearMap.range T)]
  have hsum_top : logDetEntropy S + logDetEntropy T ≠ ⊤ := by
    have hS := logDetEntropy_ne_top S
    have hT := logDetEntropy_ne_top T
    generalize logDetEntropy S = a, logDetEntropy T = b at hS hT ⊢
    cases a <;> cases b <;> simp_all [← EReal.coe_add]
  have hI := logDetMutualInfo_ne_bot (LinearMap.range S) (LinearMap.range T)
  generalize logDetEntropy S + logDetEntropy T = s,
    logDetMutualInfo (LinearMap.range S) (LinearMap.range T) = c at hsum_top hI ⊢
  cases s <;> cases c <;> simp_all [← EReal.coe_sub, ← EReal.coe_zero]

/-- **Strong subadditivity (Koteljanskii's inequality)** for log-determinant entropy:
`logDetEntropy (coprodMap R (coprodMap S T)) + logDetEntropy R ≤
  logDetEntropy (coprodMap R S) + logDetEntropy (coprodMap R T)`. -/
theorem logDetEntropy_strong_subadditivity
    [FiniteDimensional ℂ J] [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    (R : J →ₗ[ℂ] H) (S : K →ₗ[ℂ] H) (T : L →ₗ[ℂ] H) :
    logDetEntropy (coprodMap R (coprodMap S T)) + logDetEntropy R ≤
      logDetEntropy (coprodMap R S) + logDetEntropy (coprodMap R T) := by
  let P : H →ₗ[ℂ] H := (orthProjCompl (LinearMap.range R)).toLinearMap
  have hRS : logDetEntropy (coprodMap R S) = logDetEntropy R + logDetEntropy (P.comp S) := by
    rw [logDetEntropy_coprodMap_comm, logDetEntropy_coprodMap, condLogDetEntropyMap_def,
      condLogDetEntropy_def]
  have hRT : logDetEntropy (coprodMap R T) = logDetEntropy R + logDetEntropy (P.comp T) := by
    rw [logDetEntropy_coprodMap_comm, logDetEntropy_coprodMap, condLogDetEntropyMap_def,
      condLogDetEntropy_def]
  have hcomp : P.comp (coprodMap S T) = coprodMap (P.comp S) (P.comp T) := by
    ext p; simp [coprodMap_apply]
  have hRST : logDetEntropy (coprodMap R (coprodMap S T)) =
      logDetEntropy R + logDetEntropy (coprodMap (P.comp S) (P.comp T)) := by
    rw [logDetEntropy_coprodMap_comm, logDetEntropy_coprodMap, condLogDetEntropyMap_def,
      condLogDetEntropy_def, hcomp]
  rw [hRST, hRS, hRT]
  have hsub := logDetEntropy_coprodMap_le (P.comp S) (P.comp T)
  have hR := logDetEntropy_ne_top R
  have hS := logDetEntropy_ne_top (P.comp S)
  have hT := logDetEntropy_ne_top (P.comp T)
  have hST := logDetEntropy_ne_top (coprodMap (P.comp S) (P.comp T))
  generalize logDetEntropy R = r, logDetEntropy (P.comp S) = a,
    logDetEntropy (P.comp T) = b, logDetEntropy (coprodMap (P.comp S) (P.comp T)) = ab
    at hsub hR hS hT hST ⊢
  cases r <;> cases a <;> cases b <;> cases ab <;> simp_all [← EReal.coe_add]
  linarith

end MutualInfo

/-! ### Section 4: Conditional Mutual Information and Conditional Chain Rule -/

section CondMutualInfo

variable {K H : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The conditional log-determinant mutual information between finite-dimensional submodules `L`
and `J` given a submodule `M` admitting an orthogonal projection. -/
noncomputable def condLogDetMutualInfo (L J M : Submodule ℂ H)
    [FiniteDimensional ℂ L] [FiniteDimensional ℂ J] [M.HasOrthogonalProjection] : EReal :=
  logDetMutualInfo (L.map (orthProjCompl M).toLinearMap) (J.map (orthProjCompl M).toLinearMap)

/-- Unfolding identity for `condLogDetMutualInfo`. -/
theorem condLogDetMutualInfo_def (L J M : Submodule ℂ H)
    [FiniteDimensional ℂ L] [FiniteDimensional ℂ J] [M.HasOrthogonalProjection] :
    condLogDetMutualInfo L J M =
      logDetMutualInfo (L.map (orthProjCompl M).toLinearMap)
        (J.map (orthProjCompl M).toLinearMap) := by rfl

/-- Conditional log-determinant mutual information is nonnegative. -/
theorem condLogDetMutualInfo_nonneg (L J M : Submodule ℂ H)
    [FiniteDimensional ℂ L] [FiniteDimensional ℂ J] [M.HasOrthogonalProjection] :
    0 ≤ condLogDetMutualInfo L J M :=
  logDetMutualInfo_nonneg _ _

/-- Conditional log-determinant mutual information is symmetric in its first two arguments. -/
theorem condLogDetMutualInfo_symm (L J M : Submodule ℂ H)
    [FiniteDimensional ℂ L] [FiniteDimensional ℂ J] [M.HasOrthogonalProjection] :
    condLogDetMutualInfo L J M = condLogDetMutualInfo J L M :=
  logDetMutualInfo_symm _ _

/-- Conditional log-determinant mutual information vanishes if and only if the projected subspaces
are orthogonal. -/
theorem condLogDetMutualInfo_eq_zero_iff (L J M : Submodule ℂ H)
    [FiniteDimensional ℂ L] [FiniteDimensional ℂ J] [M.HasOrthogonalProjection] :
    condLogDetMutualInfo L J M = 0 ↔
      (L.map (orthProjCompl M).toLinearMap).IsOrtho (J.map (orthProjCompl M).toLinearMap) :=
  logDetMutualInfo_eq_zero_iff _ _

/-- **Conditional Chain Rule**: for a finite-dimensional submodule `L` and a submodule `M`
admitting an orthogonal projection,
`condLogDetEntropy T M - condLogDetMutualInfo (LinearMap.range T) L M =
  condLogDetEntropy T (L ⊔ M)`. -/
theorem condLogDetEntropy_sub_condMutualInfo [FiniteDimensional ℂ K] (T : K →ₗ[ℂ] H)
    (L M : Submodule ℂ H) [FiniteDimensional ℂ L] [M.HasOrthogonalProjection]
    [(L ⊔ M).HasOrthogonalProjection] :
    condLogDetEntropy T M - condLogDetMutualInfo (LinearMap.range T) L M =
      condLogDetEntropy T (L ⊔ M) := by
  let P := orthProjCompl M
  let L' : Submodule ℂ H := L.map P.toLinearMap
  have hML' : M.IsOrtho L' := by
    rintro x hx _ ⟨y, _, rfl⟩
    rw [inner_eq_zero_symm]
    exact (Submodule.mem_orthogonal M _).mp (orthProjCompl_apply_mem_orthogonal M y) x hx
  have hsup : L ⊔ M = M ⊔ L' := by
    apply le_antisymm
    · refine sup_le (fun x hx => ?_) le_sup_left
      rw [show x = M.starProjection x + P x by simp [P, orthProjCompl_apply]]
      exact Submodule.add_mem_sup (M.starProjection_apply_mem x) ⟨x, hx, rfl⟩
    · refine sup_le le_sup_right ?_
      rintro _ ⟨x, hx, rfl⟩
      change P x ∈ L ⊔ M
      rw [show P x = x - M.starProjection x from orthProjCompl_apply M x]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hx)
        (Submodule.mem_sup_right (M.starProjection_apply_mem x))
  have hproj : orthProjCompl (L ⊔ M) = (orthProjCompl L').comp P := by
    have : (M ⊔ L').HasOrthogonalProjection := by rwa [← hsup]
    have h1 := orthProjCompl_sup_of_ortho (M := M) (N := L') hML'
    simpa only [hsup] using h1
  let T' : K →ₗ[ℂ] H := P.toLinearMap.comp T
  have hrange : LinearMap.range T' = (LinearMap.range T).map P.toLinearMap :=
    LinearMap.range_comp T P.toLinearMap
  have hchain := logDetEntropy_sub_mutualInfo T' L'
  rw [logDetMutualInfoMap_def, logDetMutualInfo_congr hrange rfl] at hchain
  rw [condLogDetEntropy_def, condLogDetMutualInfo_def, condLogDetEntropy_def, hproj]
  simpa [T', P, L', condLogDetEntropy_def, LinearMap.comp_assoc] using hchain

end CondMutualInfo

/-! ### Section 5: Gram Matrix Entropy Relation and Non-Vacuity Witness -/

section GramMatrix

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Gram matrix relation (factor of 2 form)**: for `V : EuclideanSpace ℂ ι →ₗ[ℂ] H` and its
Gram matrix `Q i j = ⟪V (EuclideanSpace.single i 1), V (EuclideanSpace.single j 1)⟫_ℂ`,
`2 * logDetEntropy V = logDetEntropy Q.toEuclideanLin`. -/
theorem two_mul_logDetEntropy_eq_gram (V : EuclideanSpace ℂ ι →ₗ[ℂ] H) :
    (2 : EReal) * logDetEntropy V =
      logDetEntropy (Matrix.of fun i j =>
        ⟪V (EuclideanSpace.single i 1), V (EuclideanSpace.single j 1)⟫_ℂ).toEuclideanLin := by
  let Q : Matrix ι ι ℂ := Matrix.of fun i j =>
    ⟪V (EuclideanSpace.single i 1), V (EuclideanSpace.single j 1)⟫_ℂ
  have hQ_gram : Q = Matrix.gram ℂ (fun i => V (EuclideanSpace.basisFun ι ℂ i)) := by
    ext i j
    simp [Q, Matrix.gram_apply, EuclideanSpace.basisFun_apply]
  have hdet_sq : ((absDet V : ℂ) ^ 2) = Q.det := by
    rw [hQ_gram]
    exact absDet_sq_eq_det_gram V (EuclideanSpace.basisFun ι ℂ)
  have hdet_lin : LinearMap.det Q.toEuclideanLin = Q.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have habs_Q : absDet Q.toEuclideanLin = absDet V ^ 2 := by
    rw [absDet_eq_abs_det, hdet_lin, ← hdet_sq, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (absDet_nonneg V)]
  by_cases hV : Function.Injective V
  · have hposV : 0 < absDet V := (absDet_pos_iff V).mpr hV
    have hQ_inj : Function.Injective Q.toEuclideanLin :=
      (absDet_pos_iff _).mp (by rw [habs_Q]; positivity)
    rw [logDetEntropy_of_injective hV, logDetEntropy_of_injective hQ_inj, habs_Q,
      Real.log_pow, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
      show (2 : EReal) = ((2 : ℝ) : EReal) by rfl, ← EReal.coe_mul]
  · have hQ_not : ¬ Function.Injective Q.toEuclideanLin :=
      (absDet_eq_zero_iff _).mp (by rw [habs_Q, (absDet_eq_zero_iff V).mpr hV]; simp)
    rw [logDetEntropy_of_not_injective hV, logDetEntropy_of_not_injective hQ_not,
      EReal.mul_bot_of_pos (by norm_num : (0 : EReal) < 2)]

/-- **Gram matrix relation (half-factor form)**:
`logDetEntropy V = (1 / 2 : EReal) * logDetEntropy Q.toEuclideanLin`. -/
theorem logDetEntropy_eq_half_gram (V : EuclideanSpace ℂ ι →ₗ[ℂ] H) :
    logDetEntropy V =
      ((1 / 2 : ℝ) : EReal) * logDetEntropy (Matrix.of fun i j =>
        ⟪V (EuclideanSpace.single i 1), V (EuclideanSpace.single j 1)⟫_ℂ).toEuclideanLin := by
  rw [← two_mul_logDetEntropy_eq_gram V]
  have hne := logDetEntropy_ne_top V
  generalize logDetEntropy V = x at hne ⊢
  cases x with
  | bot =>
    rw [EReal.mul_bot_of_pos (by norm_num : (0 : EReal) < 2),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by norm_num))]
  | coe r =>
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) by rfl, ← EReal.coe_mul, ← EReal.coe_mul]
    congr 1; ring
  | top => exact absurd rfl hne

/-- The canonical isometric coordinate embedding `EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ ι`
associated with a finite subset of indices `A : Finset ι`. -/
noncomputable def gramSubsetEmbed (A : Finset ι) :
    EuclideanSpace ℂ A →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearMap :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if h : i ∈ A then x ⟨i, h⟩ else 0)
      map_add' := fun x y => by ext i; by_cases h : i ∈ A <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : i ∈ A <;> simp [h] }
  norm_map' := fun x => by
    have hsq : ‖WithLp.toLp 2 (fun i => if h : i ∈ A then x ⟨i, h⟩ else 0)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => by simp [hi]),
        ← Finset.sum_attach A]
      exact Finset.sum_congr rfl fun a _ => by simp [a.2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Unfolding identity for `gramSubsetEmbed`. -/
theorem gramSubsetEmbed_def (A : Finset ι) (x : EuclideanSpace ℂ A) (i : ι) :
    gramSubsetEmbed A x i = if h : i ∈ A then x ⟨i, h⟩ else 0 := by rfl

/-- Evaluation of `gramSubsetEmbed` on standard basis vectors. -/
@[simp]
theorem gramSubsetEmbed_single (A : Finset ι) (a : A) (c : ℂ) :
    gramSubsetEmbed A (EuclideanSpace.single a c) = EuclideanSpace.single a.1 c := by
  ext i
  rw [gramSubsetEmbed_def]
  by_cases hi : i ∈ A
  · simp only [hi, dite_true, PiLp.single_apply]
    by_cases hia : i = a.1
    · subst hia; simp
    · have hne : (⟨i, hi⟩ : A) ≠ a := fun h => hia (congrArg Subtype.val h)
      simp [hia, hne]
  · have hia : i ≠ a.1 := fun h => hi (h ▸ a.2)
    simp [hi, hia]

/-- The linear map realizing the principal submatrix of `Q` indexed by `A` via `CFC.sqrt Q`. -/
noncomputable def gramSqrtMap (Q : Matrix ι ι ℂ) (A : Finset ι) :
    EuclideanSpace ℂ A →ₗ[ℂ] EuclideanSpace ℂ ι :=
  (CFC.sqrt Q).toEuclideanLin.comp (gramSubsetEmbed A).toLinearMap

/-- Unfolding identity for `gramSqrtMap`. -/
theorem gramSqrtMap_def (Q : Matrix ι ι ℂ) (A : Finset ι) :
    gramSqrtMap Q A = (CFC.sqrt Q).toEuclideanLin.comp (gramSubsetEmbed A).toLinearMap := by rfl

/-- Evaluation of `gramSqrtMap` at a vector. -/
@[simp]
theorem gramSqrtMap_apply (Q : Matrix ι ι ℂ) (A : Finset ι) (x : EuclideanSpace ℂ A) :
    gramSqrtMap Q A x = (CFC.sqrt Q).toEuclideanLin (gramSubsetEmbed A x) := by rfl

/-- Gram-matrix log-determinant entropy on an index subset `A`, defined via `CFC.sqrt Q`. -/
noncomputable def gramLogDetEntropy (Q : Matrix ι ι ℂ) (A : Finset ι) : EReal :=
  logDetEntropy (gramSqrtMap Q A)

/-- Unfolding identity for `gramLogDetEntropy`. -/
theorem gramLogDetEntropy_def (Q : Matrix ι ι ℂ) (A : Finset ι) :
    gramLogDetEntropy Q A = logDetEntropy (gramSqrtMap Q A) := by rfl

/-- Gram-matrix conditional log-determinant entropy of `A` given `B`. -/
noncomputable def gramCondLogDetEntropy (Q : Matrix ι ι ℂ) (A B : Finset ι) : EReal :=
  condLogDetEntropyMap (gramSqrtMap Q A) (gramSqrtMap Q B)

/-- Unfolding identity for `gramCondLogDetEntropy`. -/
theorem gramCondLogDetEntropy_def (Q : Matrix ι ι ℂ) (A B : Finset ι) :
    gramCondLogDetEntropy Q A B =
      condLogDetEntropyMap (gramSqrtMap Q A) (gramSqrtMap Q B) := by rfl

/-- Gram-matrix log-determinant mutual information between index subsets `A` and `B`. -/
noncomputable def gramLogDetMutualInfo (Q : Matrix ι ι ℂ) (A B : Finset ι) : EReal :=
  logDetMutualInfo (LinearMap.range (gramSqrtMap Q A)) (LinearMap.range (gramSqrtMap Q B))

/-- Unfolding identity for `gramLogDetMutualInfo`. -/
theorem gramLogDetMutualInfo_def (Q : Matrix ι ι ℂ) (A B : Finset ι) :
    gramLogDetMutualInfo Q A B =
      logDetMutualInfo (LinearMap.range (gramSqrtMap Q A))
        (LinearMap.range (gramSqrtMap Q B)) := by rfl

/-- Gram-matrix conditional log-determinant mutual information between `A` and `B` given `C`. -/
noncomputable def gramCondLogDetMutualInfo (Q : Matrix ι ι ℂ) (A B C : Finset ι) : EReal :=
  condLogDetMutualInfo (LinearMap.range (gramSqrtMap Q A))
    (LinearMap.range (gramSqrtMap Q B)) (LinearMap.range (gramSqrtMap Q C))

/-- Unfolding identity for `gramCondLogDetMutualInfo`. -/
theorem gramCondLogDetMutualInfo_def (Q : Matrix ι ι ℂ) (A B C : Finset ι) :
    gramCondLogDetMutualInfo Q A B C =
      condLogDetMutualInfo (LinearMap.range (gramSqrtMap Q A))
        (LinearMap.range (gramSqrtMap Q B)) (LinearMap.range (gramSqrtMap Q C)) := by rfl

/-- For a positive-semidefinite matrix `Q`, the Gram-matrix entropy `gramLogDetEntropy Q A`
equals `(1 / 2) * logDetEntropy (Q.submatrix Subtype.val Subtype.val).toEuclideanLin`. -/
theorem gramLogDetEntropy_eq_half_det {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef) (A : Finset ι) :
    gramLogDetEntropy Q A =
      ((1 / 2 : ℝ) : EReal) *
        logDetEntropy (Q.submatrix ((↑) : A → ι) ((↑) : A → ι)).toEuclideanLin := by
  rw [gramLogDetEntropy_def, logDetEntropy_eq_half_gram (gramSqrtMap Q A)]
  have hmat : (Matrix.of fun a b : A =>
      ⟪gramSqrtMap Q A (EuclideanSpace.single a 1),
        gramSqrtMap Q A (EuclideanSpace.single b 1)⟫_ℂ) =
      Q.submatrix ((↑) : A → ι) ((↑) : A → ι) := by
    ext a b
    have hh : (CFC.sqrt Q).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Q)).isHermitian
    have hmul : (CFC.sqrt Q).conjTranspose * CFC.sqrt Q = Q := by
      rw [hh.eq, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
    simp only [Matrix.of_apply, Matrix.submatrix_apply, gramSqrtMap_apply, gramSubsetEmbed_single]
    rw [PiLp.inner_apply]
    conv_rhs => rw [← hmul]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.toEuclideanLin, Matrix.mulVec_single, mul_comm]
  rw [hmat]

/-- Auxiliary isometric equivalence `WithLp 2 (EuclideanSpace ℂ A × EuclideanSpace ℂ B) ≃ₗᵢ[ℂ]
EuclideanSpace ℂ (A ∪ B)` for disjoint finite index sets `A` and `B`. -/
private noncomputable def disjointUnionEquiv {A B : Finset ι} (hAB : Disjoint A B) :
    WithLp 2 (EuclideanSpace ℂ A × EuclideanSpace ℂ B) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (A ∪ B : Finset ι) where
  toFun p := WithLp.toLp 2 (fun c =>
    if hA : c.1 ∈ A then (WithLp.ofLp p).1 ⟨c.1, hA⟩
    else (WithLp.ofLp p).2 ⟨c.1, (Finset.mem_union.mp c.2).resolve_left hA⟩)
  invFun z := WithLp.toLp 2
    (WithLp.toLp 2 (fun a => z ⟨a.1, Finset.mem_union_left B a.2⟩),
     WithLp.toLp 2 (fun b => z ⟨b.1, Finset.mem_union_right A b.2⟩))
  map_add' p q := by ext c; by_cases hA : c.1 ∈ A <;> simp [hA]
  map_smul' r p := by ext c; by_cases hA : c.1 ∈ A <;> simp [hA]
  left_inv p := by
    apply WithLp.ofLp_injective
    ext a
    · simp [a.2]
    · simp [Finset.disjoint_right.mp hAB a.2]
  right_inv z := by ext c; by_cases hA : c.1 ∈ A <;> simp [hA]
  norm_map' p := by
    have hsq :
        ‖WithLp.toLp 2 (fun c : (A ∪ B : Finset ι) =>
          if hA : c.1 ∈ A then (WithLp.ofLp p).1 ⟨c.1, hA⟩
          else (WithLp.ofLp p).2 ⟨c.1, (Finset.mem_union.mp c.2).resolve_left hA⟩)‖ ^ 2 =
        ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsum :
          ∑ c : (A ∪ B : Finset ι),
            ‖if hA : c.1 ∈ A then (WithLp.ofLp p).1 ⟨c.1, hA⟩
             else (WithLp.ofLp p).2 ⟨c.1, (Finset.mem_union.mp c.2).resolve_left hA⟩‖ ^ 2 =
          ∑ i ∈ A ∪ B,
            if hA : i ∈ A then ‖(WithLp.ofLp p).1 ⟨i, hA⟩‖ ^ 2
            else if hB : i ∈ B then ‖(WithLp.ofLp p).2 ⟨i, hB⟩‖ ^ 2 else 0 := by
        rw [← Finset.sum_attach (A ∪ B)]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hA : c.1 ∈ A
        · simp [hA]
        · simp [hA, (Finset.mem_union.mp c.2).resolve_left hA]
      rw [hsum, Finset.sum_union hAB]
      congr 1
      · rw [← Finset.sum_attach A]
        exact Finset.sum_congr rfl fun a _ => by simp [a.2]
      · rw [← Finset.sum_attach B]
        exact Finset.sum_congr rfl fun b _ => by simp [Finset.disjoint_right.mp hAB b.2, b.2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Compatibility of `gramSqrtMap` with `coprodMap` on disjoint index subsets. -/
private theorem coprodMap_gramSqrtMap_eq {Q : Matrix ι ι ℂ} {A B : Finset ι}
    (hAB : Disjoint A B) :
    coprodMap (gramSqrtMap Q A) (gramSqrtMap Q B) =
      (gramSqrtMap Q (A ∪ B)).comp (disjointUnionEquiv hAB).toLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro p
  simp only [coprodMap_apply, gramSqrtMap_apply, LinearMap.comp_apply, ← map_add]
  congr 1
  ext i
  rw [PiLp.add_apply, gramSubsetEmbed_def, gramSubsetEmbed_def, gramSubsetEmbed_def]
  by_cases hA : i ∈ A
  · simp [hA, Finset.disjoint_left.mp hAB hA, Finset.mem_union_left B hA, disjointUnionEquiv]
  · by_cases hB : i ∈ B
    · simp [hA, hB, Finset.mem_union_right A hB, disjointUnionEquiv]
    · simp [hA, hB]

/-- Range identity for `gramSqrtMap` on unions of index sets. -/
theorem range_gramSqrtMap_union (Q : Matrix ι ι ℂ) (A B : Finset ι) :
    LinearMap.range (gramSqrtMap Q (A ∪ B)) =
      LinearMap.range (gramSqrtMap Q A) ⊔ LinearMap.range (gramSqrtMap Q B) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    let xA : EuclideanSpace ℂ A := WithLp.toLp 2 (fun a => x ⟨a.1, Finset.mem_union_left B a.2⟩)
    let xB : EuclideanSpace ℂ B := WithLp.toLp 2 (fun b =>
      if b.1 ∈ A then 0 else x ⟨b.1, Finset.mem_union_right A b.2⟩)
    have hsum : gramSubsetEmbed (A ∪ B) x = gramSubsetEmbed A xA + gramSubsetEmbed B xB := by
      ext i
      rw [PiLp.add_apply, gramSubsetEmbed_def, gramSubsetEmbed_def, gramSubsetEmbed_def]
      by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB, xA, xB]
    rw [gramSqrtMap_apply, hsum, map_add]
    exact Submodule.add_mem_sup ⟨xA, rfl⟩ ⟨xB, rfl⟩
  · refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨WithLp.toLp 2 (fun c : (A ∪ B : Finset ι) =>
        if hA : c.1 ∈ A then x ⟨c.1, hA⟩ else 0), ?_⟩
      simp only [gramSqrtMap_apply]; congr 1; ext i
      rw [gramSubsetEmbed_def, gramSubsetEmbed_def]
      by_cases hA : i ∈ A
      · simp [hA, Finset.mem_union_left B hA]
      · by_cases hU : i ∈ A ∪ B <;> simp [hA, hU]
    · rintro _ ⟨y, rfl⟩
      refine ⟨WithLp.toLp 2 (fun c : (A ∪ B : Finset ι) =>
        if hB : c.1 ∈ B then y ⟨c.1, hB⟩ else 0), ?_⟩
      simp only [gramSqrtMap_apply]; congr 1; ext i
      rw [gramSubsetEmbed_def, gramSubsetEmbed_def]
      by_cases hB : i ∈ B
      · simp [hB, Finset.mem_union_right A hB]
      · by_cases hU : i ∈ A ∪ B <;> simp [hB, hU]

/-- Chain rule for Gram-matrix log-determinant entropy on disjoint index sets. -/
theorem gramLogDetEntropy_union_of_disjoint (Q : Matrix ι ι ℂ) {A B : Finset ι}
    (hAB : Disjoint A B) :
    gramLogDetEntropy Q (A ∪ B) = gramLogDetEntropy Q B + gramCondLogDetEntropy Q A B := by
  have hcop : logDetEntropy (coprodMap (gramSqrtMap Q A) (gramSqrtMap Q B)) =
      gramLogDetEntropy Q (A ∪ B) := by
    rw [coprodMap_gramSqrtMap_eq hAB,
      logDetEntropy_comp_of_surjective _ _ (disjointUnionEquiv hAB).surjective,
      logDetEntropy_linearIsometryEquiv, add_zero, gramLogDetEntropy_def]
  rw [← hcop, logDetEntropy_coprodMap, gramLogDetEntropy_def, gramCondLogDetEntropy_def]

/-- Subadditivity (Fischer's inequality) for Gram-matrix log-determinant entropy on disjoint index
sets. -/
theorem gramLogDetEntropy_union_le_of_disjoint (Q : Matrix ι ι ℂ) {A B : Finset ι}
    (hAB : Disjoint A B) :
    gramLogDetEntropy Q (A ∪ B) ≤ gramLogDetEntropy Q A + gramLogDetEntropy Q B := by
  have hcop : logDetEntropy (coprodMap (gramSqrtMap Q A) (gramSqrtMap Q B)) =
      gramLogDetEntropy Q (A ∪ B) := by
    rw [coprodMap_gramSqrtMap_eq hAB,
      logDetEntropy_comp_of_surjective _ _ (disjointUnionEquiv hAB).surjective,
      logDetEntropy_linearIsometryEquiv, add_zero, gramLogDetEntropy_def]
  rw [← hcop]
  exact logDetEntropy_coprodMap_le (gramSqrtMap Q A) (gramSqrtMap Q B)

/-- Conditional chain rule for Gram-matrix log-determinant entropy. -/
theorem gramCondLogDetEntropy_sub_condMutualInfo (Q : Matrix ι ι ℂ) (A B C : Finset ι) :
    gramCondLogDetEntropy Q A C - gramCondLogDetMutualInfo Q A B C =
      gramCondLogDetEntropy Q A (B ∪ C) := by
  rw [gramCondLogDetEntropy_def, gramCondLogDetMutualInfo_def, gramCondLogDetEntropy_def,
    condLogDetEntropyMap_def, condLogDetEntropyMap_def,
    condLogDetEntropy_congr (gramSqrtMap Q A) (range_gramSqrtMap_union Q B C)]
  exact condLogDetEntropy_sub_condMutualInfo (gramSqrtMap Q A)
    (LinearMap.range (gramSqrtMap Q B)) (LinearMap.range (gramSqrtMap Q C))

/-- Strong subadditivity (Koteljanskii's inequality) for Gram-matrix log-determinant entropy on
pairwise disjoint index subsets. -/
theorem gramLogDetEntropy_strong_subadditivity (Q : Matrix ι ι ℂ) {A B C : Finset ι}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    gramLogDetEntropy Q (A ∪ (B ∪ C)) + gramLogDetEntropy Q A ≤
      gramLogDetEntropy Q (A ∪ B) + gramLogDetEntropy Q (A ∪ C) := by
  have hABC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  let eBC := disjointUnionEquiv hBC
  let eAll := disjointUnionEquiv hABC
  let f := LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ A)) eBC
  let e := f.trans eAll
  have h3 : coprodMap (gramSqrtMap Q A) (coprodMap (gramSqrtMap Q B) (gramSqrtMap Q C)) =
      (gramSqrtMap Q (A ∪ (B ∪ C))).comp e.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro p
    have hBC' := LinearMap.congr_fun (coprodMap_gramSqrtMap_eq (Q := Q) hBC) (WithLp.ofLp p).2
    have hAll' := LinearMap.congr_fun (coprodMap_gramSqrtMap_eq (Q := Q) hABC) (f p)
    rw [coprodMap_apply, hBC']
    simpa [coprodMap_apply, e, f, eBC, eAll] using hAll'
  have hLHS : logDetEntropy (coprodMap (gramSqrtMap Q A)
      (coprodMap (gramSqrtMap Q B) (gramSqrtMap Q C))) =
      gramLogDetEntropy Q (A ∪ (B ∪ C)) := by
    rw [h3, logDetEntropy_comp_of_surjective _ _ e.surjective,
      logDetEntropy_linearIsometryEquiv, add_zero, gramLogDetEntropy_def]
  have hAB' : logDetEntropy (coprodMap (gramSqrtMap Q A) (gramSqrtMap Q B)) =
      gramLogDetEntropy Q (A ∪ B) := by
    rw [coprodMap_gramSqrtMap_eq hAB,
      logDetEntropy_comp_of_surjective _ _ (disjointUnionEquiv hAB).surjective,
      logDetEntropy_linearIsometryEquiv, add_zero, gramLogDetEntropy_def]
  have hAC' : logDetEntropy (coprodMap (gramSqrtMap Q A) (gramSqrtMap Q C)) =
      gramLogDetEntropy Q (A ∪ C) := by
    rw [coprodMap_gramSqrtMap_eq hAC,
      logDetEntropy_comp_of_surjective _ _ (disjointUnionEquiv hAC).surjective,
      logDetEntropy_linearIsometryEquiv, add_zero, gramLogDetEntropy_def]
  rw [← hLHS, ← hAB', ← hAC', gramLogDetEntropy_def]
  exact logDetEntropy_strong_subadditivity
    (gramSqrtMap Q A) (gramSqrtMap Q B) (gramSqrtMap Q C)

/-- Non-vacuity witness: explicit non-orthogonal lines in `ℂ²` with strictly positive, finite
log-determinant mutual information `0 < logDetMutualInfo L J < ⊤`. -/
theorem exists_pos_lt_top_logDetMutualInfo :
    ∃ L J : Submodule ℂ (EuclideanSpace ℂ (Fin 2)),
      0 < logDetMutualInfo L J ∧ logDetMutualInfo L J < ⊤ := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let v : EuclideanSpace ℂ (Fin 2) := e0 + e1
  let L : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ℂ ∙ e0
  let J : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ℂ ∙ v
  refine ⟨L, J, lt_of_le_of_ne (logDetMutualInfo_nonneg L J) (Ne.symm fun h0 => ?_),
    lt_top_iff_ne_top.mpr fun htop => ?_⟩
  · have horth := (logDetMutualInfo_eq_zero_iff_inner L J).mp h0
    have hinner : ⟪e0, v⟫_ℂ = 0 :=
      horth e0 (Submodule.mem_span_singleton_self e0) v (Submodule.mem_span_singleton_self v)
    have hcalc : ⟪e0, v⟫_ℂ = 1 := by
      simp [e0, e1, v, inner_add_right, EuclideanSpace.inner_single_left]
    exact one_ne_zero (hcalc.symm.trans hinner)
  · rw [logDetMutualInfo_def] at htop
    have hbot : logDetEntropy ((orthProjCompl J).toLinearMap.comp L.subtype) = ⊥ := by
      simpa using congrArg Neg.neg htop
    refine (logDetEntropy_eq_bot_iff _).mp hbot fun x y hxy => ?_
    have hsub : orthProjCompl J ((x - y : L) : EuclideanSpace ℂ (Fin 2)) = 0 := by
      simpa [Submodule.coe_sub, map_sub, sub_eq_zero] using hxy
    have hmemJ : ((x - y : L) : EuclideanSpace ℂ (Fin 2)) ∈ J := by
      rw [show ((x - y : L) : EuclideanSpace ℂ (Fin 2)) =
        J.starProjection ((x - y : L) : EuclideanSpace ℂ (Fin 2)) from sub_eq_zero.mp hsub]
      exact J.starProjection_apply_mem _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (x - y).2
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hmemJ
    have hcd : c • e0 = d • v := hc.trans hd.symm
    have h1 : (0 : ℂ) = d := by
      simpa [e0, e1, v] using congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 1) hcd
    have h0 : c = 0 := by
      simpa [e0, e1, v, ← h1] using congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 0) hcd
    exact sub_eq_zero.mp (Subtype.ext (by simp [← hc, h0]))

end GramMatrix

end InformationTheory
