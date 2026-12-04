module

public import PaperLib.MeasureTheory.Integral.LinearCoarea
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.Instances.Matrix

/-!
# The Generalized Jacobian of Linear and Differentiable Maps

This module develops the coordinate-free theory of the generalized Jacobian of linear maps
`T : E →ₗ[ℝ] F` and differentiable maps `f : E → F` between finite-dimensional real inner product
spaces. It unifies the surjective (coarea) regime `Module.finrank ℝ F ≤ Module.finrank ℝ E`,
governed by `LinearMap.normalJacobian` (`√(det (T ∘ₗ T†))`), with the injective (area) regime
`Module.finrank ℝ E ≤ Module.finrank ℝ F`, governed by `LinearMap.normDet` (`√(det (T† ∘ₗ T))`).

When `Module.finrank ℝ E = Module.finrank ℝ F`, the two quantities coincide, yielding a single
canonical nonnegative invariant `LinearMap.generalizedJacobian` that is invariant under taking
adjoints, scales homogeneously by `|c| ^ min (finrank ℝ E) (finrank ℝ F)`, reduces to `|T.det|`
for endomorphisms, is strictly positive precisely on surjective maps (when `finrank F ≤ finrank E`)
or injective maps (when `finrank E ≤ finrank F`), admits explicit Euclidean Gram matrix formulas
`√(M * Mᵀ).det` and `√(Mᵀ * M).det`, and varies continuously on `E →L[ℝ] F`.

For maps `f : E → F`, `MeasureTheory.generalizedJacobian f x` is defined as the generalized
Jacobian of the Fréchet derivative `fderiv ℝ f x`, yielding continuity at `C¹` points, global
continuity for `C¹` maps, and locality under germs.

All results are proved under standard Lean axioms with zero `sorry`.

## Main declarations

- Linear generalized Jacobian: `LinearMap.generalizedJacobian`,
  `LinearMap.generalizedJacobian_def`, `LinearMap.normalJacobian_eq_normDet_of_finrank_eq`,
  `LinearMap.generalizedJacobian_of_le`, `LinearMap.generalizedJacobian_of_ge`,
  `LinearMap.generalizedJacobian_eq_abs_det`, `LinearMap.generalizedJacobian_nonneg`,
  `LinearMap.generalizedJacobian_id`, `LinearMap.generalizedJacobian_zero`,
  `LinearMap.generalizedJacobian_of_subsingleton_left`,
  `LinearMap.generalizedJacobian_of_subsingleton_right`,
  `LinearMap.generalizedJacobian_neg`, `LinearMap.generalizedJacobian_smul`,
  `LinearMap.generalizedJacobian_adjoint`.
- Squared determinant, rank characterization, matrices, and continuity:
  `LinearMap.generalizedJacobian_sq_of_le`, `LinearMap.generalizedJacobian_sq_of_ge`,
  `LinearMap.generalizedJacobian_pos_iff_surjective`,
  `LinearMap.generalizedJacobian_pos_iff_injective`,
  `LinearMap.generalizedJacobian_ne_zero_iff`,
  `LinearMap.generalizedJacobian_toEuclideanLin_of_le`,
  `LinearMap.generalizedJacobian_toEuclideanLin_of_ge`,
  `LinearMap.continuous_linearMap_generalizedJacobian`.
- Differentiable maps: `MeasureTheory.generalizedJacobian`,
  `MeasureTheory.generalizedJacobian_def`, `MeasureTheory.generalizedJacobian_nonneg`,
  `MeasureTheory.generalizedJacobian_of_le`, `MeasureTheory.generalizedJacobian_of_ge`,
  `MeasureTheory.generalizedJacobian_eq_abs_det`,
  `MeasureTheory.generalizedJacobian_continuousLinearMap`,
  `MeasureTheory.continuousAt_generalizedJacobian_of_contDiffAt`,
  `MeasureTheory.continuous_generalizedJacobian_of_contDiff`,
  `MeasureTheory.generalizedJacobian_congr_of_eventuallyEq`.
- Concrete witnesses: `LinearMap.witnessDiagFinTwo`, `LinearMap.witnessDiagFinTwo_def`,
  `LinearMap.generalizedJacobian_witnessSurjectiveFinTwoToOne`,
  `LinearMap.generalizedJacobian_witnessNonSurjectiveFinOneToTwo`,
  `LinearMap.generalizedJacobian_witnessDiagFinTwo`,
  `MeasureTheory.generalizedJacobian_witnessSurjectiveFinTwoToOne`,
  `MeasureTheory.generalizedJacobian_witnessNonSurjectiveFinOneToTwo`,
  `MeasureTheory.generalizedJacobian_witnessDiagFinTwo`.
-/

public section

open Filter Module
open scoped Matrix RealInnerProductSpace Topology

/-! ### Section 1: The Generalized Jacobian of a Linear Map -/

namespace LinearMap

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The generalized Jacobian of a linear map `T : E →ₗ[ℝ] F` between finite-dimensional real
inner product spaces, equal to `T.normalJacobian` when `finrank ℝ F ≤ finrank ℝ E` and to
`T.normDet` when `finrank ℝ E ≤ finrank ℝ F`. -/
noncomputable def generalizedJacobian (T : E →ₗ[ℝ] F) : ℝ :=
  if Module.finrank ℝ F ≤ Module.finrank ℝ E then T.normalJacobian else T.normDet

/-- Definitional unfolding of `LinearMap.generalizedJacobian`. -/
theorem generalizedJacobian_def (T : E →ₗ[ℝ] F) :
    T.generalizedJacobian =
      if Module.finrank ℝ F ≤ Module.finrank ℝ E then T.normalJacobian else T.normDet := by
  rfl

/-- When domain and codomain have equal dimension, `T.normalJacobian` coincides with
`T.normDet`. -/
theorem normalJacobian_eq_normDet_of_finrank_eq (T : E →ₗ[ℝ] F)
    (h : Module.finrank ℝ E = Module.finrank ℝ F) :
    T.normalJacobian = T.normDet := by
  let bE : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let bF : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ F :=
    (stdOrthonormalBasis ℝ F).reindex (finCongr h.symm)
  rw [T.normalJacobian_eq_normDet_adjoint,
    normDet_eq_norm_det_toMatrix T.adjoint bF bE,
    normDet_eq_norm_det_toMatrix T bE bF,
    toMatrix_adjoint bE bF, Matrix.det_conjTranspose, star_trivial]

/-- In the coarea regime `finrank ℝ F ≤ finrank ℝ E`, `T.generalizedJacobian` equals
`T.normalJacobian`. -/
theorem generalizedJacobian_of_le (T : E →ₗ[ℝ] F)
    (h : Module.finrank ℝ F ≤ Module.finrank ℝ E) :
    T.generalizedJacobian = T.normalJacobian := by
  rw [generalizedJacobian_def, ite_eq_left_iff]
  exact fun hn ↦ absurd h hn

/-- In the area regime `finrank ℝ E ≤ finrank ℝ F`, `T.generalizedJacobian` equals
`T.normDet`. -/
theorem generalizedJacobian_of_ge (T : E →ₗ[ℝ] F)
    (h : Module.finrank ℝ E ≤ Module.finrank ℝ F) :
    T.generalizedJacobian = T.normDet := by
  rw [generalizedJacobian_def]
  split_ifs with hle
  · exact T.normalJacobian_eq_normDet_of_finrank_eq (le_antisymm h hle)
  · rfl

/-- For an endomorphism `T : E →ₗ[ℝ] E`, `T.generalizedJacobian` equals `|T.det|`. -/
theorem generalizedJacobian_eq_abs_det (T : E →ₗ[ℝ] E) :
    T.generalizedJacobian = |T.det| := by
  rw [T.generalizedJacobian_of_ge le_rfl, T.normDet_eq_abs_det]

/-- `T.generalizedJacobian` is nonnegative. -/
theorem generalizedJacobian_nonneg (T : E →ₗ[ℝ] F) : 0 ≤ T.generalizedJacobian := by
  rw [generalizedJacobian_def]
  split_ifs
  · exact T.normalJacobian_nonneg
  · exact T.normDet_nonneg

/-- The generalized Jacobian of the identity map is `1`. -/
@[simp]
theorem generalizedJacobian_id : (LinearMap.id : E →ₗ[ℝ] E).generalizedJacobian = 1 := by
  rw [generalizedJacobian_of_ge _ le_rfl, normDet_id]

/-- The generalized Jacobian of the zero map is `0 ^ min (finrank ℝ E) (finrank ℝ F)`. -/
@[simp]
theorem generalizedJacobian_zero :
    (0 : E →ₗ[ℝ] F).generalizedJacobian =
      0 ^ min (Module.finrank ℝ E) (Module.finrank ℝ F) := by
  rw [generalizedJacobian_def]
  split_ifs with hle
  · rw [min_eq_right hle]
    rcases subsingleton_or_nontrivial F with _ | _
    · rw [normalJacobian_of_subsingleton, Module.finrank_zero_of_subsingleton, pow_zero]
    · rw [normalJacobian_zero, zero_pow Module.finrank_pos.ne']
  · rw [min_eq_left (le_of_not_ge hle), normDet_zero]

/-- On a trivial domain, every linear map has generalized Jacobian `1`. -/
@[simp]
theorem generalizedJacobian_of_subsingleton_left [Subsingleton E] (T : E →ₗ[ℝ] F) :
    T.generalizedJacobian = 1 := by
  have hle : Module.finrank ℝ E ≤ Module.finrank ℝ F := by
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  rw [T.generalizedJacobian_of_ge hle, T.normDet_of_subsingleton]

/-- Into a trivial codomain, every linear map has generalized Jacobian `1`. -/
@[simp]
theorem generalizedJacobian_of_subsingleton_right [Subsingleton F] (T : E →ₗ[ℝ] F) :
    T.generalizedJacobian = 1 := by
  have hle : Module.finrank ℝ F ≤ Module.finrank ℝ E := by
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  rw [T.generalizedJacobian_of_le hle, T.normalJacobian_of_subsingleton]

/-- Negation preserves `generalizedJacobian`. -/
@[simp]
theorem generalizedJacobian_neg (T : E →ₗ[ℝ] F) :
    (-T).generalizedJacobian = T.generalizedJacobian := by
  rw [generalizedJacobian_def, generalizedJacobian_def]
  split_ifs
  · exact T.normalJacobian_neg
  · exact T.normDet_neg

/-- Scalar multiplication scales `generalizedJacobian` by
`|c| ^ min (finrank ℝ E) (finrank ℝ F)`. -/
@[simp]
theorem generalizedJacobian_smul (c : ℝ) (T : E →ₗ[ℝ] F) :
    (c • T).generalizedJacobian =
      |c| ^ min (Module.finrank ℝ E) (Module.finrank ℝ F) * T.generalizedJacobian := by
  rw [generalizedJacobian_def, generalizedJacobian_def]
  split_ifs with hle
  · rw [min_eq_right hle, normalJacobian_smul]
  · rw [min_eq_left (le_of_not_ge hle), normDet_smul, Real.norm_eq_abs]

/-- Taking the Hilbert-space adjoint preserves `generalizedJacobian`. -/
@[simp]
theorem generalizedJacobian_adjoint (T : E →ₗ[ℝ] F) :
    T.adjoint.generalizedJacobian = T.generalizedJacobian := by
  rcases le_total (Module.finrank ℝ F) (Module.finrank ℝ E) with hle | hge
  · rw [T.generalizedJacobian_of_le hle, T.adjoint.generalizedJacobian_of_ge hle,
      T.normalJacobian_eq_normDet_adjoint]
  · rw [T.generalizedJacobian_of_ge hge, T.adjoint.generalizedJacobian_of_le hge,
      T.adjoint.normalJacobian_eq_normDet_adjoint, adjoint_adjoint]

/-- In the coarea regime `finrank ℝ F ≤ finrank ℝ E`, squaring `T.generalizedJacobian` yields
`LinearMap.det (T ∘ₗ T.adjoint)`. -/
theorem generalizedJacobian_sq_of_le (T : E →ₗ[ℝ] F)
    (h : Module.finrank ℝ F ≤ Module.finrank ℝ E) :
    T.generalizedJacobian ^ 2 = LinearMap.det (T ∘ₗ T.adjoint) := by
  rw [T.generalizedJacobian_of_le h, T.normalJacobian_sq]

/-- In the area regime `finrank ℝ E ≤ finrank ℝ F`, squaring `T.generalizedJacobian` yields
`LinearMap.det (T.adjoint ∘ₗ T)`. -/
theorem generalizedJacobian_sq_of_ge (T : E →ₗ[ℝ] F)
    (h : Module.finrank ℝ E ≤ Module.finrank ℝ F) :
    T.generalizedJacobian ^ 2 = LinearMap.det (T.adjoint ∘ₗ T) := by
  rw [T.generalizedJacobian_of_ge h]
  simpa using T.normDet_sq

/-- In the coarea regime `finrank ℝ F ≤ finrank ℝ E`, `0 < T.generalizedJacobian` if and only if
`T` is surjective. -/
theorem generalizedJacobian_pos_iff_surjective (T : E →ₗ[ℝ] F)
    (h : Module.finrank ℝ F ≤ Module.finrank ℝ E) :
    0 < T.generalizedJacobian ↔ Function.Surjective T := by
  rw [T.generalizedJacobian_of_le h, T.normalJacobian_pos_iff]

/-- In the area regime `finrank ℝ E ≤ finrank ℝ F`, `0 < T.generalizedJacobian` if and only if
`T` is injective. -/
theorem generalizedJacobian_pos_iff_injective (T : E →ₗ[ℝ] F)
    (h : Module.finrank ℝ E ≤ Module.finrank ℝ F) :
    0 < T.generalizedJacobian ↔ Function.Injective T := by
  rw [T.generalizedJacobian_of_ge h, lt_iff_le_and_ne, and_iff_right T.normDet_nonneg, ne_comm]
  exact T.normDet_ne_zero_tfae.out 1 5

/-- `T.generalizedJacobian ≠ 0` if and only if `T` has full rank, i.e., `T` is surjective when
`finrank ℝ F ≤ finrank ℝ E` or injective when `finrank ℝ E ≤ finrank ℝ F`. -/
theorem generalizedJacobian_ne_zero_iff (T : E →ₗ[ℝ] F) :
    T.generalizedJacobian ≠ 0 ↔
      (Module.finrank ℝ F ≤ Module.finrank ℝ E ∧ Function.Surjective T) ∨
        (Module.finrank ℝ E ≤ Module.finrank ℝ F ∧ Function.Injective T) := by
  have hpos : T.generalizedJacobian ≠ 0 ↔ 0 < T.generalizedJacobian := by
    rw [lt_iff_le_and_ne, and_iff_right T.generalizedJacobian_nonneg, ne_comm]
  rw [hpos]
  rcases le_total (Module.finrank ℝ F) (Module.finrank ℝ E) with hle | hge
  · rw [T.generalizedJacobian_pos_iff_surjective hle]
    constructor
    · intro hsurj
      exact Or.inl ⟨hle, hsurj⟩
    · rintro (⟨_, hsurj⟩ | ⟨hge, hinj⟩)
      · exact hsurj
      · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (le_antisymm hge hle)).mp hinj
  · rw [T.generalizedJacobian_pos_iff_injective hge]
    constructor
    · intro hinj
      exact Or.inr ⟨hge, hinj⟩
    · rintro (⟨hle, hsurj⟩ | ⟨_, hinj⟩)
      · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (le_antisymm hge hle)).mpr hsurj
      · exact hinj

end Basic

/-! ### Section 2: Euclidean Matrix Formulas and Continuity -/

section MatrixAndContinuity

/-- In the coarea regime `p ≤ d`, the generalized Jacobian of the Euclidean linear map induced
by a real `p × d` matrix `M` equals `√(M * Mᵀ).det`. -/
theorem generalizedJacobian_toEuclideanLin_of_le {d p : ℕ}
    (M : Matrix (Fin p) (Fin d) ℝ) (h : p ≤ d) :
    (Matrix.toEuclideanLin M :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).generalizedJacobian =
      √(M * Mᵀ).det := by
  rw [generalizedJacobian_of_le _ (by simpa [finrank_euclideanSpace_fin] using h),
    normalJacobian_toEuclideanLin]

/-- In the area regime `d ≤ p`, the generalized Jacobian of the Euclidean linear map induced
by a real `p × d` matrix `M` equals `√(Mᵀ * M).det`. -/
theorem generalizedJacobian_toEuclideanLin_of_ge {d p : ℕ}
    (M : Matrix (Fin p) (Fin d) ℝ) (h : d ≤ p) :
    (Matrix.toEuclideanLin M :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).generalizedJacobian =
      √(Mᵀ * M).det := by
  rw [← generalizedJacobian_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change (Matrix.toEuclideanLin Mᵀ :
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).generalizedJacobian = √(Mᵀ * M).det
  rw [generalizedJacobian_toEuclideanLin_of_le Mᵀ h, Matrix.transpose_transpose]

private theorem continuous_toMatrix_orthonormalBasis
    {ι κ E F : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (bE : OrthonormalBasis ι ℝ E) (bF : OrthonormalBasis κ ℝ F) :
    Continuous fun T : E →L[ℝ] F ↦ T.toLinearMap.toMatrix bE.toBasis bF.toBasis := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hentry : ∀ T : E →L[ℝ] F,
      T.toLinearMap.toMatrix bE.toBasis bF.toBasis i j = ⟪bF i, T (bE j)⟫ := by
    intro T
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  simp_rw [hentry]
  exact Continuous.inner continuous_const ((ContinuousLinearMap.apply ℝ F (bE j)).continuous)

private theorem continuous_normalJacobian
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    Continuous fun T : E →L[ℝ] F ↦ T.toLinearMap.normalJacobian := by
  let bE := stdOrthonormalBasis ℝ E
  let bF := stdOrthonormalBasis ℝ F
  have hM : Continuous fun T : E →L[ℝ] F ↦ T.toLinearMap.toMatrix bE.toBasis bF.toBasis :=
    continuous_toMatrix_orthonormalBasis bE bF
  have heq : (fun T : E →L[ℝ] F ↦ T.toLinearMap.normalJacobian) =
      fun T : E →L[ℝ] F ↦
        √((T.toLinearMap.toMatrix bE.toBasis bF.toBasis *
          (T.toLinearMap.toMatrix bE.toBasis bF.toBasis)ᵀ).det) := by
    ext T
    rw [normalJacobian_def, ← det_toMatrix bF.toBasis, toMatrix_normalGram _ bE bF]
  rw [heq]
  exact Real.continuous_sqrt.comp (Continuous.matrix_det (hM.matrix_mul hM.matrix_transpose))

/-- The generalized Jacobian varies continuously on the space `E →L[ℝ] F` of continuous linear
maps between finite-dimensional real inner product spaces. -/
theorem continuous_linearMap_generalizedJacobian
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    Continuous fun T : E →L[ℝ] F ↦ T.toLinearMap.generalizedJacobian := by
  rcases le_total (Module.finrank ℝ F) (Module.finrank ℝ E) with hle | hge
  · simpa only [generalizedJacobian_of_le _ hle] using (continuous_normalJacobian (E := E) (F := F))
  · have heq : (fun T : E →L[ℝ] F ↦ T.toLinearMap.generalizedJacobian) =
        fun T : E →L[ℝ] F ↦ (ContinuousLinearMap.adjoint T).toLinearMap.normalJacobian := by
      ext T
      rw [← generalizedJacobian_adjoint, generalizedJacobian_of_le _ hge]
      rfl
    rw [heq]
    exact (continuous_normalJacobian (E := F) (F := E)).comp
      ContinuousLinearMap.adjoint.continuous

end MatrixAndContinuity

end LinearMap

/-! ### Section 3: The Generalized Jacobian of a Differentiable Map -/

namespace MeasureTheory

section Differentiable

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The generalized Jacobian of a map `f : E → F` at `x : E`, defined as the linear generalized
Jacobian of its Fréchet derivative `fderiv ℝ f x`. -/
noncomputable def generalizedJacobian (f : E → F) (x : E) : ℝ :=
  (fderiv ℝ f x).toLinearMap.generalizedJacobian

/-- Definitional unfolding of `MeasureTheory.generalizedJacobian`. -/
theorem generalizedJacobian_def (f : E → F) (x : E) :
    generalizedJacobian f x = (fderiv ℝ f x).toLinearMap.generalizedJacobian := by
  rfl

/-- `MeasureTheory.generalizedJacobian f x` is nonnegative. -/
theorem generalizedJacobian_nonneg (f : E → F) (x : E) : 0 ≤ generalizedJacobian f x :=
  (fderiv ℝ f x).toLinearMap.generalizedJacobian_nonneg

/-- In the coarea regime `finrank ℝ F ≤ finrank ℝ E`, `MeasureTheory.generalizedJacobian f x`
equals `(fderiv ℝ f x).toLinearMap.normalJacobian`. -/
theorem generalizedJacobian_of_le (f : E → F) (x : E)
    (h : Module.finrank ℝ F ≤ Module.finrank ℝ E) :
    generalizedJacobian f x = (fderiv ℝ f x).toLinearMap.normalJacobian :=
  (fderiv ℝ f x).toLinearMap.generalizedJacobian_of_le h

/-- In the area regime `finrank ℝ E ≤ finrank ℝ F`, `MeasureTheory.generalizedJacobian f x`
equals `(fderiv ℝ f x).toLinearMap.normDet`. -/
theorem generalizedJacobian_of_ge (f : E → F) (x : E)
    (h : Module.finrank ℝ E ≤ Module.finrank ℝ F) :
    generalizedJacobian f x = (fderiv ℝ f x).toLinearMap.normDet :=
  (fderiv ℝ f x).toLinearMap.generalizedJacobian_of_ge h

/-- For a self-map `f : E → E`, `MeasureTheory.generalizedJacobian f x` equals
`|(fderiv ℝ f x).det|`. -/
theorem generalizedJacobian_eq_abs_det (f : E → E) (x : E) :
    generalizedJacobian f x = |(fderiv ℝ f x).det| :=
  (fderiv ℝ f x).toLinearMap.generalizedJacobian_eq_abs_det

/-- The generalized Jacobian of a continuous linear map is constant and equals its linear
generalized Jacobian. -/
@[simp]
theorem generalizedJacobian_continuousLinearMap (T : E →L[ℝ] F) (x : E) :
    generalizedJacobian T x = T.toLinearMap.generalizedJacobian := by
  rw [generalizedJacobian_def, T.fderiv]

/-- If `f : E → F` is `C¹` at `x`, then `MeasureTheory.generalizedJacobian f` is continuous
at `x`. -/
theorem continuousAt_generalizedJacobian_of_contDiffAt {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (generalizedJacobian f) x :=
  (LinearMap.continuous_linearMap_generalizedJacobian.continuousAt).comp
    (hf.continuousAt_fderiv one_ne_zero)

/-- If `f : E → F` is `C¹`, then `MeasureTheory.generalizedJacobian f` is continuous. -/
theorem continuous_generalizedJacobian_of_contDiff {f : E → F} (hf : ContDiff ℝ 1 f) :
    Continuous (generalizedJacobian f) :=
  LinearMap.continuous_linearMap_generalizedJacobian.comp (hf.continuous_fderiv one_ne_zero)

/-- Locality of `MeasureTheory.generalizedJacobian`: maps agreeing on a neighborhood of `x`
have the same generalized Jacobian at `x`. -/
theorem generalizedJacobian_congr_of_eventuallyEq {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) :
    generalizedJacobian f x = generalizedJacobian g x := by
  rw [generalizedJacobian_def, generalizedJacobian_def, h.fderiv_eq]

end Differentiable

end MeasureTheory

/-! ### Section 4: Concrete Witnesses Across Dimension Regimes -/

namespace LinearMap

/-- Concrete invertible endomorphism `(x₀, x₁) ↦ (2 x₀, -x₁)` on `EuclideanSpace ℝ (Fin 2)`
for testing the equidimensional regime `d = p = 2`. -/
noncomputable def witnessDiagFinTwo :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (2 : ℝ) else if i = 1 ∧ j = 1 then -1 else 0)

/-- Definitional unfolding of `LinearMap.witnessDiagFinTwo`. -/
theorem witnessDiagFinTwo_def :
    witnessDiagFinTwo =
      Matrix.toEuclideanLin (Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (2 : ℝ) else if i = 1 ∧ j = 1 then -1 else 0) := by
  rfl

/-- Coarea-regime witness (`Fin 2 → Fin 1`): `witnessSurjectiveFinTwoToOne` has generalized
Jacobian `√5`. -/
theorem generalizedJacobian_witnessSurjectiveFinTwoToOne :
    witnessSurjectiveFinTwoToOne.generalizedJacobian = √5 := by
  rw [witnessSurjectiveFinTwoToOne.generalizedJacobian_of_le (by simp),
    normalJacobian_witnessSurjectiveFinTwoToOne]

/-- Area-regime witness (`Fin 1 → Fin 2`): `witnessNonSurjectiveFinOneToTwo` has generalized
Jacobian `1` (even though its normal Jacobian vanishes). -/
theorem generalizedJacobian_witnessNonSurjectiveFinOneToTwo :
    witnessNonSurjectiveFinOneToTwo.generalizedJacobian = 1 := by
  let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  have hJ : witnessNonSurjectiveFinOneToTwo.generalizedJacobian = √(Mᵀ * M).det :=
    generalizedJacobian_toEuclideanLin_of_ge M (by omega)
  have hdet : (Mᵀ * M).det = 1 := by
    rw [Matrix.det_unique]
    simp [M, Matrix.mul_apply]
  rw [hJ, hdet, Real.sqrt_one]

/-- Equidimensional witness (`Fin 2 → Fin 2`): `witnessDiagFinTwo` has generalized Jacobian
`2`. -/
theorem generalizedJacobian_witnessDiagFinTwo :
    witnessDiagFinTwo.generalizedJacobian = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (2 : ℝ) else if i = 1 ∧ j = 1 then -1 else 0
  have hJ : witnessDiagFinTwo.generalizedJacobian = √(M * Mᵀ).det := by
    rw [witnessDiagFinTwo_def]
    exact generalizedJacobian_toEuclideanLin_of_le M le_rfl
  have hdet : (M * Mᵀ).det = 4 := by
    rw [Matrix.det_fin_two]
    simp [M, Matrix.mul_apply]
    norm_num
  rw [hJ, hdet, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end LinearMap

namespace MeasureTheory

/-- Differentiable-map witness in the coarea regime (`Fin 2 → Fin 1`). -/
theorem generalizedJacobian_witnessSurjectiveFinTwoToOne
    (x : EuclideanSpace ℝ (Fin 2)) :
    generalizedJacobian LinearMap.witnessSurjectiveFinTwoToOne x = √5 := by
  change generalizedJacobian
    (LinearMap.witnessSurjectiveFinTwoToOne.toContinuousLinearMap) x = √5
  rw [generalizedJacobian_continuousLinearMap]
  exact LinearMap.generalizedJacobian_witnessSurjectiveFinTwoToOne

/-- Differentiable-map witness in the area regime (`Fin 1 → Fin 2`). -/
theorem generalizedJacobian_witnessNonSurjectiveFinOneToTwo
    (x : EuclideanSpace ℝ (Fin 1)) :
    generalizedJacobian LinearMap.witnessNonSurjectiveFinOneToTwo x = 1 := by
  change generalizedJacobian
    (LinearMap.witnessNonSurjectiveFinOneToTwo.toContinuousLinearMap) x = 1
  rw [generalizedJacobian_continuousLinearMap]
  exact LinearMap.generalizedJacobian_witnessNonSurjectiveFinOneToTwo

/-- Differentiable-map witness in the equidimensional regime (`Fin 2 → Fin 2`). -/
theorem generalizedJacobian_witnessDiagFinTwo
    (x : EuclideanSpace ℝ (Fin 2)) :
    generalizedJacobian LinearMap.witnessDiagFinTwo x = 2 := by
  change generalizedJacobian
    (LinearMap.witnessDiagFinTwo.toContinuousLinearMap) x = 2
  rw [generalizedJacobian_continuousLinearMap]
  exact LinearMap.generalizedJacobian_witnessDiagFinTwo

end MeasureTheory
