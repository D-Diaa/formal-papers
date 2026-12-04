module

public import PaperLib.InformationTheory.FisherInformation.ExponentialMMSE.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Tweedie's Formula, Information-Density Gradient, and Moore–Penrose MMSE Representation

This module establishes the differential-geometric and spectral identities connecting the
observation-space score of a multivariate exponential family to the Bayesian estimation residual:

1. **Jacobian matrix, Euclidean operator, and minimum singular value**: for a map
   `T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)`, we define the denominator-layout
   (transpose) Jacobian `ExponentialMMSE.jacobianMatrix T y : Matrix (Fin k) (Fin d) ℝ` with
   `(i, j)`-entry `fderiv ℝ (fun z ↦ T z j) y (EuclideanSpace.single i 1)` and prove that when
   `T` is differentiable at `y`, `(jacobianMatrix T y).toEuclideanLin` equals the adjoint of
   `fderiv ℝ T y` (`ExponentialMMSE.toEuclideanLin_jacobianMatrix`) and maps `x` to
   `gradient (fun z ↦ ⟪x, T z⟫_ℝ) y`
   (`ExponentialMMSE.toEuclideanLin_jacobianMatrix_apply_eq_gradient`). We characterize
   injectivity of `A.toEuclideanLin` by full column rank `A.rank = d`
   (`ExponentialMMSE.injective_toEuclideanLin_iff_rank_eq`), and define the smallest singular
   value `ExponentialMMSE.minSingularValue`.
2. **Pseudoinverse singular-value range bound**: for any linear map `A : E →ₗ[ℝ] F` between
   finite-dimensional real inner product spaces and any `x : E`, we prove the sandwich inequality
   `minSingularValue A.moorePenroseInverse * ‖A x‖ ≤ ‖A.moorePenroseInverse (A x)‖ ≤ ‖x‖`
   (`ExponentialMMSE.norm_moorePenroseInverse_comp_self_sandwich`), together with its matrix
   specialization `ExponentialMMSE.norm_toEuclideanLin_moorePenroseInverse_sandwich`.
3. **Tweedie's formula and information-density gradient**: under the pointwise regularity
   predicate `ExponentialMMSE.ExpFamilyTweedieAt PX Yset h T φ y₀`, we differentiate the tilted
   partition function under the integral sign (`ExponentialMMSE.hasFDerivAt_expFamilyPartition`,
   `ExponentialMMSE.gradient_expFamilyPartition`) and derive Tweedie's identity
   `gradient (fun y ↦ Real.log (expFamilyMarginalPDF PX Yset h T φ y / h y)) y₀ =`
   `(jacobianMatrix T y₀).toEuclideanLin (expFamilyPosteriorMean PX T φ y₀)`
   (`ExponentialMMSE.tweedie_identity`) and the information-density score formula
   `gradient (fun y ↦ expFamilyInfoDensity PX Yset h T φ x₀ y) y₀ =`
   `(jacobianMatrix T y₀).toEuclideanLin (x₀ - expFamilyPosteriorMean PX T φ y₀)`
   (`ExponentialMMSE.gradient_expFamilyInfoDensity`).
4. **Moore–Penrose MMSE representation and Gaussian benchmark**: when `(X, Y)` follows an
   exponential-family joint law `PX ⊗ₘ κ` with `ExpFamilyTweedieAt` and full column rank
   `(jacobianMatrix T y₀).rank = d` almost surely under `P.map Y`, we prove
   `ExponentialMMSE.moorePenrose_mmse_rep`, and instantiate `ExponentialMMSE.ExpFamilyTweedieAt`
   and the representation on the isotropic Gaussian location family.

## Main declarations

All public declarations live in `PaperLib.InformationTheory.ExponentialMMSE`:

- `jacobianMatrix`, `jacobianMatrix_def`, `jacobianMatrix_apply`, `toEuclideanLin_jacobianMatrix`,
  `toEuclideanLin_jacobianMatrix_apply_eq_gradient`, `injective_toEuclideanLin_iff_rank_eq`,
  `minSingularValue`, `minSingularValue_def`, `minSingularValue_nonneg`:
  Jacobian operator identities, rank-injectivity equivalence, and minimum singular value.
- `singularValues_moorePenroseInverse_eq`, `norm_moorePenroseInverse_comp_self_sandwich`,
  `norm_toEuclideanLin_moorePenroseInverse_sandwich`:
  singular values of the Moore–Penrose pseudoinverse and its singular-value range bound.
- `ExpFamilyTweedieAt`, `expFamilyTweedieAt_iff`, `hasFDerivAt_expFamilyPartition`,
  `gradient_expFamilyPartition`, `tweedie_identity`, `gradient_expFamilyInfoDensity`:
  dominated partition differentiation, Tweedie's formula, and information-density gradient.
- `moorePenrose_mmse_rep`, `expFamilyTweedieAt_gaussianLocation`, `jacobianMatrix_id`,
  `tweedie_identity_gaussianLocation`, `moorePenrose_mmse_rep_gaussianLocation`:
  Moore–Penrose pseudoinverse MMSE representation and isotropic Gaussian location instantiation.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace PaperLib.InformationTheory.ExponentialMMSE

/-! ### 1. Jacobian Matrix, Euclidean Operator & Minimum Singular Value -/

section JacobianAndSingularValue

/-- Denominator-layout Jacobian (transpose Jacobian) matrix `J_y T(y) ∈ ℝ^{k × d}` of
`T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)` at `y`, whose `(i, j)`-entry is the
directional derivative `D(T_j)(y)(e_i)` along the `i`-th standard basis vector. Its columns are
the gradients of the coordinates of `T`, so when `T` is differentiable at `y`,
`(jacobianMatrix T y).toEuclideanLin` equals `LinearMap.adjoint (fderiv ℝ T y)` rather than the
standard numerator-layout `d × k` Jacobian matrix. -/
def jacobianMatrix {k d : ℕ} (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin d) ℝ :=
  fun i j ↦ fderiv ℝ (fun z ↦ T z j) y (EuclideanSpace.single i 1)

/-- Definitional unfolding of `jacobianMatrix`. -/
lemma jacobianMatrix_def {k d : ℕ} (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin k)) :
    jacobianMatrix T y =
      fun i j ↦ fderiv ℝ (fun z ↦ T z j) y (EuclideanSpace.single i 1) := by rfl

/-- Coordinate entry `(i, j)` of `jacobianMatrix T y`. -/
@[simp, grind =]
lemma jacobianMatrix_apply {k d : ℕ} (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin k)) (i : Fin k) (j : Fin d) :
    jacobianMatrix T y i j = fderiv ℝ (fun z ↦ T z j) y (EuclideanSpace.single i 1) := by rfl

/-- When `T` is differentiable at `y`, the Euclidean linear operator associated with
`jacobianMatrix T y` equals the adjoint of the Fréchet derivative `fderiv ℝ T y`. -/
theorem toEuclideanLin_jacobianMatrix {k d : ℕ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin k)} (hT : DifferentiableAt ℝ T y) :
    (jacobianMatrix T y).toEuclideanLin =
      LinearMap.adjoint
        (fderiv ℝ T y : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := fderiv ℝ T y
  refine LinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
  have hproj : ∀ j : Fin d,
      fderiv ℝ (fun z ↦ T z j) y =
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).comp (fderiv ℝ T y) := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).hasFDerivAt.comp y hT.hasFDerivAt).fderiv
  have hL : ((jacobianMatrix T y).toEuclideanLin x) i =
      ∑ j : Fin d, jacobianMatrix T y i j * x j := by
    rw [Matrix.toLpLin_apply]
    rfl
  have hR : (LinearMap.adjoint L x) i =
      ∑ j : Fin d, x j * (L (EuclideanSpace.single i (1 : ℝ))) j := by
    have h1 : (LinearMap.adjoint L x) i =
        ⟪EuclideanSpace.single i (1 : ℝ), LinearMap.adjoint L x⟫_ℝ := by
      rw [EuclideanSpace.inner_single_left]
      simp
    rw [h1, LinearMap.adjoint_inner_right, PiLp.inner_apply]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jacobianMatrix_apply, hproj j, ContinuousLinearMap.coe_comp, Function.comp_apply,
    mul_comm]
  rfl

private lemma hasFDerivAt_inner_comp {k d : ℕ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin k)} (hT : DifferentiableAt ℝ T y)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z ↦ ⟪x, T z⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        ((jacobianMatrix T y).toEuclideanLin x)) y := by
  have hcomp : HasFDerivAt (fun z ↦ ⟪x, T z⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x).comp (fderiv ℝ T y)) y := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x).hasFDerivAt.comp y hT.hasFDerivAt
  convert hcomp using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, toEuclideanLin_jacobianMatrix hT, LinearMap.adjoint_inner_left]
  rfl

/-- When `T` is differentiable at `y`, applying `(jacobianMatrix T y).toEuclideanLin` to `x`
yields the gradient `∇ (fun z ↦ ⟪x, T z⟫_ℝ) y`. -/
theorem toEuclideanLin_jacobianMatrix_apply_eq_gradient {k d : ℕ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin k)} (hT : DifferentiableAt ℝ T y)
    (x : EuclideanSpace ℝ (Fin d)) :
    (jacobianMatrix T y).toEuclideanLin x = gradient (fun z ↦ ⟪x, T z⟫_ℝ) y :=
  ((hasFDerivAt_inner_comp hT x).hasGradientAt.gradient.trans
    (LinearIsometryEquiv.symm_apply_apply _ _)).symm

/-- For a real `k × d` matrix `A`, the induced linear map `A.toEuclideanLin` is injective if and
only if `A` has full column rank `d`. -/
theorem injective_toEuclideanLin_iff_rank_eq {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) :
    Function.Injective A.toEuclideanLin ↔ A.rank = d := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [finrank_euclideanSpace_fin, ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hrn
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega

/-- Minimum singular value `σ_{\min}(M)` of a linear map `M : E →ₗ[ℝ] F` between
finite-dimensional real inner product spaces, defined as the `(min (dim E) (dim F) - 1)`-th
singular value of `M` when `min (dim E) (dim F) > 0`, and `0` otherwise. -/
def minSingularValue {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (M : E →ₗ[ℝ] F) : ℝ :=
  if min (Module.finrank ℝ E) (Module.finrank ℝ F) = 0 then 0
  else M.singularValues (min (Module.finrank ℝ E) (Module.finrank ℝ F) - 1)

/-- Definitional unfolding of `minSingularValue`. -/
lemma minSingularValue_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (M : E →ₗ[ℝ] F) :
    minSingularValue M =
      if min (Module.finrank ℝ E) (Module.finrank ℝ F) = 0 then 0
      else M.singularValues (min (Module.finrank ℝ E) (Module.finrank ℝ F) - 1) := by rfl

/-- Nonnegativity of `minSingularValue`. -/
theorem minSingularValue_nonneg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (M : E →ₗ[ℝ] F) :
    0 ≤ minSingularValue M := by
  rw [minSingularValue_def]
  split_ifs
  · exact le_rfl
  · exact M.singularValues_nonneg _

end JacobianAndSingularValue

/-! ### 2. Pseudoinverse Singular-Value Range Bound -/

section PseudoinverseBound

private lemma moorePenroseInverse_apply_eq_sum {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (y : F) :
    A.moorePenroseInverse y = ∑ i : Fin (Module.finrank ℝ E),
      ((A.singularValues i)⁻¹ * ⟪A.leftSingularVector i, y⟫_ℝ) • A.rightSingularBasis i := by
  rw [A.moorePenroseInverse_apply y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [A.apply_rightSingularBasis i, inner_smul_left, RCLike.conj_to_real, smul_smul]
  congr 1
  by_cases hσ : A.singularValues i = 0
  · simp [hσ]
  · simp only [RCLike.ofReal_real_eq_id, id_eq]
    field_simp

private lemma adjoint_moorePenroseInverse_apply_eq_sum {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (x : E) :
    LinearMap.adjoint A.moorePenroseInverse x = ∑ i : Fin (Module.finrank ℝ E),
      ((A.singularValues i)⁻¹ * ⟪A.rightSingularBasis i, x⟫_ℝ) • A.leftSingularVector i := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_left, moorePenroseInverse_apply_eq_sum, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm (A.rightSingularBasis i) x]
  ring

private lemma adjoint_comp_moorePenroseInverse_leftSingular {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) :
    ∃ w : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F,
      ∀ j : Fin (Module.finrank ℝ F),
        (LinearMap.adjoint A.moorePenroseInverse ∘ₗ A.moorePenroseInverse) (w j) =
          ((A.singularValues j)⁻¹ ^ 2) • w j := by
  obtain ⟨w, hw⟩ := A.exists_orthonormalBasis_apply_eq_leftSingularVector
  refine ⟨w, fun j ↦ ?_⟩
  rw [LinearMap.comp_apply]
  have hinner : ∀ i : Fin (Module.finrank ℝ E),
      (A.singularValues i)⁻¹ * ⟪A.leftSingularVector i, w j⟫_ℝ =
        if (i : ℕ) = (j : ℕ) then (A.singularValues j)⁻¹ else 0 := by
    intro i
    by_cases hσ : A.singularValues i = 0
    · split_ifs with hij
      · simp [hσ, ← hij]
      · simp [hσ]
    · have hin : (i : ℕ) < Module.finrank ℝ F :=
        lt_of_not_ge fun h ↦ hσ (A.singularValues_of_finrank_le_right h)
      have hu : A.leftSingularVector i = w ⟨i, hin⟩ := (hw i ⟨i, hin⟩ rfl hσ).symm
      rw [hu, orthonormal_iff_ite.mp w.orthonormal ⟨i, hin⟩ j]
      rcases eq_or_ne (⟨(i : ℕ), hin⟩ : Fin (Module.finrank ℝ F)) j with hij | hij
      · have hval : (i : ℕ) = (j : ℕ) := Fin.ext_iff.mp hij
        simp [hval]
      · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        simp [hij, hval]
  have hmp_wj : A.moorePenroseInverse (w j) =
      ∑ i : Fin (Module.finrank ℝ E),
        (if (i : ℕ) = (j : ℕ) then (A.singularValues j)⁻¹ else 0) •
          A.rightSingularBasis i := by
    rw [moorePenroseInverse_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hinner i]
  rw [hmp_wj, map_sum]
  simp only [map_smul, adjoint_moorePenroseInverse_apply_eq_sum]
  by_cases hj : (j : ℕ) < Module.finrank ℝ E
  · let i₀ : Fin (Module.finrank ℝ E) := ⟨j, hj⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hi (Fin.ext h)
      simp [hne]) (by simp)]
    simp only [i₀, ↓reduceIte]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
      have h0 : ⟪A.rightSingularBasis i, A.rightSingularBasis i₀⟫_ℝ = 0 := by
        rw [orthonormal_iff_ite.mp A.rightSingularBasis.orthonormal]
        split_ifs with heq
        · exact absurd heq hi
        · rfl
      rw [h0, mul_zero, zero_smul]) (by simp)]
    have h1 : ⟪A.rightSingularBasis i₀, A.rightSingularBasis i₀⟫_ℝ = 1 := by
      rw [orthonormal_iff_ite.mp A.rightSingularBasis.orthonormal]
      split_ifs with heq
      · rfl
      · exact absurd rfl heq
    rw [h1, mul_one, smul_smul]
    by_cases hσj : A.singularValues j = 0
    · simp [hσj]
    · have hu : A.leftSingularVector i₀ = w j := (hw i₀ j rfl hσj).symm
      rw [hu, sq]
  · rw [Finset.sum_eq_zero fun i _ ↦ by
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (h ▸ i.2)
      simp [hne]]
    have hσj : A.singularValues j = 0 := A.singularValues_of_finrank_le (not_lt.mp hj)
    simp [hσj]

/-- Singular values of the Moore–Penrose pseudoinverse `A.moorePenroseInverse`: the `r` nonzero
singular values of `A` (where `r = Module.finrank ℝ (LinearMap.range A)`) are inverted and
reversed in order, while all remaining singular values vanish. -/
theorem singularValues_moorePenroseInverse_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (k : Fin (Module.finrank ℝ F)) :
    let r := Module.finrank ℝ (LinearMap.range A)
    A.moorePenroseInverse.singularValues k =
      (A.singularValues (if (k : ℕ) < r then r - 1 - k else k))⁻¹ := by
  intro r
  have hrF : r ≤ Module.finrank ℝ F := Submodule.finrank_le (LinearMap.range A)
  let πFun : Fin (Module.finrank ℝ F) → Fin (Module.finrank ℝ F) := fun j ↦
    if h : (j : ℕ) < r then ⟨r - 1 - j, by omega⟩ else j
  have hπ_inv : Function.Involutive πFun := by
    intro j
    dsimp only [πFun]
    split_ifs with h1 h2
    · ext; dsimp; omega
    · dsimp at h2; omega
    · rfl
  let π : Equiv.Perm (Fin (Module.finrank ℝ F)) := ⟨πFun, πFun, hπ_inv, hπ_inv⟩
  have hπ_val : ∀ j : Fin (Module.finrank ℝ F),
      (π j : ℕ) = if (j : ℕ) < r then r - 1 - j else j := by
    intro j
    change (πFun j : ℕ) = _
    dsimp only [πFun]
    split_ifs <;> rfl
  obtain ⟨w, hw⟩ := adjoint_comp_moorePenroseInverse_leftSingular A
  let μ : Fin (Module.finrank ℝ F) → ℝ := fun j ↦ (A.singularValues (π j))⁻¹ ^ 2
  have hμ_anti : Antitone μ := by
    intro j₁ j₂ hj
    refine pow_le_pow_left₀ (inv_nonneg.mpr (A.singularValues_nonneg _)) ?_ 2
    rw [hπ_val j₁, hπ_val j₂]
    by_cases h1 : (j₁ : ℕ) < r <;> by_cases h2 : (j₂ : ℕ) < r
    · simp only [h1, ↓reduceIte, h2]
      have hle : r - 1 - j₂ ≤ r - 1 - j₁ := by omega
      have hpos : 0 < A.singularValues (r - 1 - j₁) := by
        have hne : A.singularValues (r - 1 - j₁) ≠ 0 := by
          rw [ne_eq, A.singularValues_eq_zero_iff_le_finrank_range]
          omega
        exact lt_of_le_of_ne (A.singularValues_nonneg _) hne.symm
      exact inv_anti₀ hpos (A.singularValues_antitone hle)
    · simp only [h1, ↓reduceIte, h2]
      have hzero : A.singularValues j₂ = 0 :=
        A.singularValues_eq_zero_iff_le_finrank_range.mpr (not_lt.mp h2)
      rw [hzero, inv_zero]
      exact inv_nonneg.mpr (A.singularValues_nonneg _)
    · omega
    · simp only [h1, ↓reduceIte, h2]
      have hz1 : A.singularValues j₁ = 0 :=
        A.singularValues_eq_zero_iff_le_finrank_range.mpr (not_lt.mp h1)
      have hz2 : A.singularValues j₂ = 0 :=
        A.singularValues_eq_zero_iff_le_finrank_range.mpr (not_lt.mp h2)
      rw [hz1, hz2]
  have he : ∀ j : Fin (Module.finrank ℝ F),
      (LinearMap.adjoint A.moorePenroseInverse ∘ₗ A.moorePenroseInverse)
        ((w.reindex π.symm) j) = (μ j : ℝ) • (w.reindex π.symm) j := by
    intro j
    simpa [OrthonormalBasis.reindex_apply, μ] using hw (π j)
  have hsq := A.moorePenroseInverse.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (w.reindex π.symm) hμ_anti he k
  have habs := (sq_eq_sq₀ (A.moorePenroseInverse.singularValues_nonneg k)
    (inv_nonneg.mpr (A.singularValues_nonneg _))).mp hsq
  rwa [hπ_val k] at habs

/-- **Pseudoinverse singular-value range bound**: for any linear map `A : E →ₗ[ℝ] F` between
finite-dimensional real inner product spaces and any `x : E`,
`minSingularValue A.moorePenroseInverse * ‖A x‖ ≤ ‖A.moorePenroseInverse (A x)‖ ≤ ‖x‖`. -/
theorem norm_moorePenroseInverse_comp_self_sandwich {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (x : E) :
    minSingularValue A.moorePenroseInverse * ‖A x‖ ≤ ‖A.moorePenroseInverse (A x)‖ ∧
      ‖A.moorePenroseInverse (A x)‖ ≤ ‖x‖ := by
  have hmp := A.isMoorePenroseInverse_moorePenroseInverse
  have hright : ‖A.moorePenroseInverse (A x)‖ ≤ ‖x‖ := by
    set P : E →ₗ[ℝ] E := A.moorePenroseInverse ∘ₗ A
    change ‖P x‖ ≤ ‖x‖
    have hP_idem : P (P x) = P x := by
      simp only [P, LinearMap.comp_apply]
      rw [hmp.apply_apply_apply x]
    have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ * ‖P x‖ := by
      calc ‖P x‖ ^ 2 = ⟪P x, P x⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪(A.moorePenroseInverse ∘ₗ A) x, P x⟫_ℝ := rfl
        _ = ⟪x, (A.moorePenroseInverse ∘ₗ A) (P x)⟫_ℝ := hmp.isSymmetric_comp' x (P x)
        _ = ⟪x, P (P x)⟫_ℝ := rfl
        _ = ⟪x, P x⟫_ℝ := by rw [hP_idem]
        _ ≤ ‖x‖ * ‖P x‖ := real_inner_le_norm x (P x)
    rcases eq_or_lt_of_le (norm_nonneg (P x)) with h0 | hpos
    · rw [← h0]
      exact norm_nonneg x
    · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
  refine ⟨?_, hright⟩
  rw [minSingularValue_def]
  set p := min (Module.finrank ℝ F) (Module.finrank ℝ E)
  split_ifs with hp
  · rw [zero_mul]
    exact norm_nonneg _
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    have hp_le : p ≤ Module.finrank ℝ F := min_le_left _ _
    have hpF : p - 1 < Module.finrank ℝ F := by omega
    let k₀ : Fin (Module.finrank ℝ F) := ⟨p - 1, hpF⟩
    change A.moorePenroseInverse.singularValues k₀ * ‖A x‖ ≤ ‖A.moorePenroseInverse (A x)‖
    rw [singularValues_moorePenroseInverse_eq A k₀]
    set r := Module.finrank ℝ (LinearMap.range A)
    have hr_le : r ≤ p := le_min (Submodule.finrank_le (LinearMap.range A)) A.finrank_range_le
    by_cases hrp : r < p
    · have hnot : ¬ (k₀ : ℕ) < r := by
        change ¬ (p - 1 < r)
        omega
      split_ifs
      have hzero : A.singularValues (k₀ : ℕ) = 0 :=
        A.singularValues_eq_zero_iff_le_finrank_range.mpr (not_lt.mp hnot)
      rw [hzero, inv_zero, zero_mul]
      exact norm_nonneg _
    · have hr_eq : r = p := le_antisymm hr_le (not_lt.mp hrp)
      have hlt : (k₀ : ℕ) < r := by
        change p - 1 < r
        omega
      have hidx : (if (k₀ : ℕ) < r then r - 1 - k₀ else (k₀ : ℕ)) = 0 := by
        split_ifs
        change r - 1 - (p - 1) = 0
        omega
      rw [hidx]
      have hσ₀_pos : 0 < A.singularValues 0 := by
        have hne : A.singularValues 0 ≠ 0 := by
          rw [ne_eq, A.singularValues_eq_zero_iff_le_finrank_range]
          omega
        exact lt_of_le_of_ne (A.singularValues_nonneg 0) hne.symm
      have hmem : A.moorePenroseInverse (A x) ∈
          A.rightSingularBasis.spanIndices {i | 0 ≤ (i : ℕ)} :=
        A.rightSingularBasis.mem_spanIndices_iff.mpr fun i hi ↦ (hi (Nat.zero_le _)).elim
      have hnorm : ‖A x‖ ≤ A.singularValues 0 * ‖A.moorePenroseInverse (A x)‖ := by
        simpa only [hmp.apply_apply_apply x] using A.norm_apply_le_singularValues_mul_norm hmem
      calc (A.singularValues 0)⁻¹ * ‖A x‖
          ≤ (A.singularValues 0)⁻¹ * (A.singularValues 0 * ‖A.moorePenroseInverse (A x)‖) :=
            mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hσ₀_pos.le)
        _ = ‖A.moorePenroseInverse (A x)‖ :=
            inv_mul_cancel_left₀ hσ₀_pos.ne' _

/-- Matrix specialization of `norm_moorePenroseInverse_comp_self_sandwich`: for every
`A : Matrix (Fin k) (Fin d) ℝ` and `v : EuclideanSpace ℝ (Fin d)`,
`minSingularValue A.toEuclideanLin.moorePenroseInverse * ‖A.toEuclideanLin v‖ ≤
‖A.toEuclideanLin.moorePenroseInverse (A.toEuclideanLin v)‖ ≤ ‖v‖`. -/
theorem norm_toEuclideanLin_moorePenroseInverse_sandwich {k d : ℕ}
    (A : Matrix (Fin k) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    minSingularValue A.toEuclideanLin.moorePenroseInverse * ‖A.toEuclideanLin v‖ ≤
      ‖A.toEuclideanLin.moorePenroseInverse (A.toEuclideanLin v)‖ ∧
      ‖A.toEuclideanLin.moorePenroseInverse (A.toEuclideanLin v)‖ ≤ ‖v‖ :=
  norm_moorePenroseInverse_comp_self_sandwich A.toEuclideanLin v

end PseudoinverseBound

/-! ### 3. Tweedie Regularity, Tweedie's Formula & Information-Density Gradient -/

section TweedieAndInfoGradient

/-- Pointwise regularity predicate `ExpFamilyTweedieAt PX Yset h T φ y₀` for Tweedie's identity
and information-density differentiation at `y₀`: `Yset` is open with `y₀ ∈ Yset`, `h y₀ > 0` and
`h` is differentiable at `y₀`, `φ` is measurable, both `x ↦ exp(⟪x, T y₀⟫ - φ x)` and
`x ↦ exp(⟪x, T y₀⟫ - φ x) • x` are `PX`-integrable, and there exist a neighborhood `U ⊆ Yset` of
`y₀` on which `T` is differentiable and a `PX`-integrable dominating function `B` such that
`‖x‖ * ‖fderiv ℝ T y‖ * exp(⟪x, T y⟫ - φ x) ≤ B x` for `PX`-almost every `x` and all `y ∈ U`. -/
def ExpFamilyTweedieAt {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (Yset : Set (EuclideanSpace ℝ (Fin k))) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y₀ : EuclideanSpace ℝ (Fin k)) : Prop :=
  IsOpen Yset ∧ y₀ ∈ Yset ∧ 0 < h y₀ ∧ DifferentiableAt ℝ h y₀ ∧ Measurable φ ∧
    Integrable (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x)) PX ∧
    Integrable (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x) • x) PX ∧
    ∃ U ∈ 𝓝 y₀, U ⊆ Yset ∧ (∀ y ∈ U, DifferentiableAt ℝ T y) ∧
      ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, Integrable B PX ∧
        ∀ᵐ x ∂PX, ∀ y ∈ U, ‖x‖ * ‖fderiv ℝ T y‖ * Real.exp (⟪x, T y⟫ - φ x) ≤ B x

/-- Characterization of `ExpFamilyTweedieAt` by its defining conjunction of regularity and
dominated-differentiation conditions. -/
lemma expFamilyTweedieAt_iff {k d : ℕ} (PX : Measure (EuclideanSpace ℝ (Fin d)))
    (Yset : Set (EuclideanSpace ℝ (Fin k))) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (y₀ : EuclideanSpace ℝ (Fin k)) :
    ExpFamilyTweedieAt PX Yset h T φ y₀ ↔
      IsOpen Yset ∧ y₀ ∈ Yset ∧ 0 < h y₀ ∧ DifferentiableAt ℝ h y₀ ∧ Measurable φ ∧
        Integrable (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x)) PX ∧
        Integrable (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x) • x) PX ∧
        ∃ U ∈ 𝓝 y₀, U ⊆ Yset ∧ (∀ y ∈ U, DifferentiableAt ℝ T y) ∧
          ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, Integrable B PX ∧
            ∀ᵐ x ∂PX, ∀ y ∈ U, ‖x‖ * ‖fderiv ℝ T y‖ * Real.exp (⟪x, T y⟫ - φ x) ≤ B x := by
  exact Iff.rfl

/-- Fréchet differentiability of the tilted partition function `expFamilyPartition PX T φ` at
`y₀` under dominated differentiation under the integral sign. -/
theorem hasFDerivAt_expFamilyPartition {k d : ℕ} {PX : Measure (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin k)}
    (hφ : Measurable φ)
    (hint₀ : Integrable (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x)) PX)
    (hint₁ : Integrable (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x) • x) PX)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U ∈ 𝓝 y₀)
    (hT : ∀ y ∈ U, DifferentiableAt ℝ T y)
    {B : EuclideanSpace ℝ (Fin d) → ℝ} (hB : Integrable B PX)
    (hdom : ∀ᵐ x ∂PX, ∀ y ∈ U, ‖x‖ * ‖fderiv ℝ T y‖ * Real.exp (⟪x, T y⟫ - φ x) ≤ B x) :
    HasFDerivAt (expFamilyPartition PX T φ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        ((jacobianMatrix T y₀).toEuclideanLin
          (∫ x, Real.exp (⟪x, T y₀⟫ - φ x) • x ∂PX))) y₀ := by
  let Ek := EuclideanSpace ℝ (Fin k)
  let Ed := EuclideanSpace ℝ (Fin d)
  let F : Ek → Ed → ℝ := fun y x ↦ Real.exp (⟪x, T y⟫ - φ x)
  let F' : Ek → Ed → Ek →L[ℝ] ℝ :=
    fun y x ↦ (InnerProductSpace.toDual ℝ Ed (F y x • x)).comp (fderiv ℝ T y)
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (F y) PX := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    exact ((continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable.sub
      hφ).exp.aestronglyMeasurable
  let Φ : Ed →L[ℝ] (Ek →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ Ek Ed ℝ).flip (fderiv ℝ T y₀)).comp
      (InnerProductSpace.toDual ℝ Ed).toContinuousLinearMap
  have hF'_eq : F' y₀ = fun x ↦ Φ (F y₀ x • x) := rfl
  have hF'_meas : AEStronglyMeasurable (F' y₀) PX := by
    rw [hF'_eq]
    exact Φ.continuous.comp_aestronglyMeasurable hint₁.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂PX, ∀ y ∈ U, ‖F' y x‖ ≤ B x := by
    filter_upwards [hdom] with x hx y hy
    calc ‖F' y x‖
        ≤ ‖InnerProductSpace.toDual ℝ Ed (F y x • x)‖ * ‖fderiv ℝ T y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖F y x • x‖ * ‖fderiv ℝ T y‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = (F y x * ‖x‖) * ‖fderiv ℝ T y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ = ‖x‖ * ‖fderiv ℝ T y‖ * F y x := by ring
      _ ≤ B x := hx y hy
  have h_diff : ∀ᵐ x ∂PX, ∀ y ∈ U, HasFDerivAt (fun z ↦ F z x) (F' y x) y := by
    refine ae_of_all PX fun x y hy ↦ ?_
    have hTy : DifferentiableAt ℝ T y := hT y hy
    have hin : HasFDerivAt (fun z ↦ ⟪x, T z⟫_ℝ - φ x)
        ((InnerProductSpace.toDual ℝ Ed x).comp (fderiv ℝ T y)) y :=
      ((InnerProductSpace.toDual ℝ Ed x).hasFDerivAt.comp y hTy.hasFDerivAt).sub_const (φ x)
    have hexp := (Real.hasDerivAt_exp (⟪x, T y⟫_ℝ - φ x)).comp_hasFDerivAt y hin
    change HasFDerivAt (fun z ↦ F z x) _ y at hexp
    have hderiv_eq : Real.exp (⟪x, T y⟫_ℝ - φ x) •
        ((InnerProductSpace.toDual ℝ Ed x).comp (fderiv ℝ T y)) = F' y x := by
      ext v
      simp only [F', F, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_smul_left,
        RCLike.conj_to_real]
    exact hderiv_eq ▸ hexp
  have hint_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le hU hF_meas hint₀ hF'_meas
    h_bound hB h_diff
  have hderiv_eq : (∫ x, F' y₀ x ∂PX) = InnerProductSpace.toDual ℝ Ek
      ((jacobianMatrix T y₀).toEuclideanLin
        (∫ x, Real.exp (⟪x, T y₀⟫_ℝ - φ x) • x ∂PX)) := by
    rw [hF'_eq, Φ.integral_comp_comm hint₁]
    have hTy₀ : DifferentiableAt ℝ T y₀ := hT y₀ (mem_of_mem_nhds hU)
    ext v
    simp only [Φ, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      InnerProductSpace.toDual_apply_apply, toEuclideanLin_jacobianMatrix hTy₀,
      LinearMap.adjoint_inner_left]
    rfl
  have hpart_eq : expFamilyPartition PX T φ = fun y ↦ ∫ x, F y x ∂PX :=
    funext fun y ↦ expFamilyPartition_def PX T φ y
  rw [hpart_eq, ← hderiv_eq]
  exact hint_deriv

/-- Gradient formula `∇_y Z(y₀) = Z(y₀) • J_y T(y₀) x̂(y₀)` for the tilted partition function
`expFamilyPartition PX T φ` at `y₀`. -/
theorem gradient_expFamilyPartition {k d : ℕ} {PX : Measure (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin k)}
    (hφ : Measurable φ)
    (hint₀ : Integrable (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x)) PX)
    (hint₁ : Integrable (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x) • x) PX)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U ∈ 𝓝 y₀)
    (hT : ∀ y ∈ U, DifferentiableAt ℝ T y)
    {B : EuclideanSpace ℝ (Fin d) → ℝ} (hB : Integrable B PX)
    (hdom : ∀ᵐ x ∂PX, ∀ y ∈ U, ‖x‖ * ‖fderiv ℝ T y‖ * Real.exp (⟪x, T y⟫ - φ x) ≤ B x) :
    gradient (expFamilyPartition PX T φ) y₀ =
      expFamilyPartition PX T φ y₀ •
        (jacobianMatrix T y₀).toEuclideanLin (expFamilyPosteriorMean PX T φ y₀) := by
  have hgrad : gradient (expFamilyPartition PX T φ) y₀ =
      (jacobianMatrix T y₀).toEuclideanLin (∫ x, Real.exp (⟪x, T y₀⟫_ℝ - φ x) • x ∂PX) :=
    (hasFDerivAt_expFamilyPartition hφ hint₀ hint₁ hU hT hB hdom).hasGradientAt.gradient.trans
      (LinearIsometryEquiv.symm_apply_apply _ _)
  rw [hgrad]
  by_cases hZ : expFamilyPartition PX T φ y₀ = 0
  · have hZ' : ∫ x, Real.exp (⟪x, T y₀⟫ - φ x) ∂PX = 0 := by
      rwa [← expFamilyPartition_def]
    have hae0 : (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x)) =ᵐ[PX] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint₀).mp hZ'
    have hPX0 : PX = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      have hsub : Set.univ ⊆ {x | Real.exp (⟪x, T y₀⟫ - φ x) ≠ 0} := fun x _ ↦
        (Real.exp_pos _).ne'
      exact measure_mono_null hsub (ae_iff.mp hae0)
    rw [hPX0, expFamilyPartition_def, integral_zero_measure, integral_zero_measure, zero_smul,
      map_zero]
  · rw [expFamilyPosteriorMean_def, ← map_smul, smul_inv_smul₀ hZ]

private lemma hasFDerivAt_log_expFamilyPartition {k d : ℕ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin k)}
    (hφ : Measurable φ)
    (hint₀ : Integrable (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x)) PX)
    (hint₁ : Integrable (fun x ↦ Real.exp (⟪x, T y₀⟫ - φ x) • x) PX)
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U ∈ 𝓝 y₀)
    (hT : ∀ y ∈ U, DifferentiableAt ℝ T y)
    {B : EuclideanSpace ℝ (Fin d) → ℝ} (hB : Integrable B PX)
    (hdom : ∀ᵐ x ∂PX, ∀ y ∈ U, ‖x‖ * ‖fderiv ℝ T y‖ * Real.exp (⟪x, T y⟫ - φ x) ≤ B x) :
    HasFDerivAt (fun y ↦ Real.log (expFamilyPartition PX T φ y))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        ((jacobianMatrix T y₀).toEuclideanLin (expFamilyPosteriorMean PX T φ y₀))) y₀ := by
  have hZ_pos : 0 < expFamilyPartition PX T φ y₀ := expFamilyPartition_pos hint₀
  have hZ_fderiv := hasFDerivAt_expFamilyPartition hφ hint₀ hint₁ hU hT hB hdom
  have hcomp := (Real.hasDerivAt_log hZ_pos.ne').comp_hasFDerivAt y₀ hZ_fderiv
  have hderiv_eq : (expFamilyPartition PX T φ y₀)⁻¹ •
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        ((jacobianMatrix T y₀).toEuclideanLin
          (∫ x, Real.exp (⟪x, T y₀⟫_ℝ - φ x) • x ∂PX)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        ((jacobianMatrix T y₀).toEuclideanLin (expFamilyPosteriorMean PX T φ y₀)) := by
    rw [← map_smul, ← map_smul, ← expFamilyPosteriorMean_def]
  exact hderiv_eq ▸ hcomp

/-- **Tweedie's identity**: under a probability prior `PX` and regularity `ExpFamilyTweedieAt` at
`y₀`, the gradient of the log marginal-to-base density ratio `y ↦ log (f_Y(y) / h(y))` at `y₀`
equals `J_y T(y₀) x̂(y₀)`. -/
theorem tweedie_identity {k d : ℕ} {PX : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure PX] {Yset : Set (EuclideanSpace ℝ (Fin k))}
    {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin k)}
    (hreg : ExpFamilyTweedieAt PX Yset h T φ y₀) :
    gradient (fun y ↦ Real.log (expFamilyMarginalPDF PX Yset h T φ y / h y)) y₀ =
      (jacobianMatrix T y₀).toEuclideanLin (expFamilyPosteriorMean PX T φ y₀) := by
  rcases hreg with
    ⟨hY_open, hy₀_mem, hhy₀_pos, hh_diff, hφ, hint₀, hint₁, U, hU, _, hT, B, hB, hdom⟩
  have hev : (fun y ↦ Real.log (expFamilyMarginalPDF PX Yset h T φ y / h y)) =ᶠ[𝓝 y₀]
      fun y ↦ Real.log (expFamilyPartition PX T φ y) := by
    filter_upwards [hY_open.mem_nhds hy₀_mem,
      hh_diff.continuousAt (isOpen_Ioi.mem_nhds hhy₀_pos)] with y hy hhy
    rw [expFamilyMarginalPDF_eq, Set.indicator_of_mem hy, mul_div_cancel_left₀ _ hhy.ne']
  rw [hev.gradient_eq]
  exact (hasFDerivAt_log_expFamilyPartition hφ hint₀ hint₁ hU hT hB
    hdom).hasGradientAt.gradient.trans (LinearIsometryEquiv.symm_apply_apply _ _)

/-- **Gradient of the information density**: under a probability prior `PX` and regularity
`ExpFamilyTweedieAt` at `y₀`, for every `x₀ : EuclideanSpace ℝ (Fin d)` the score
`∇_y ι_{P_{XY}}(x₀; y)` at `y₀` equals `J_y T(y₀) (x₀ - x̂(y₀))`. -/
theorem gradient_expFamilyInfoDensity {k d : ℕ} {PX : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure PX] {Yset : Set (EuclideanSpace ℝ (Fin k))}
    {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin k)}
    (hreg : ExpFamilyTweedieAt PX Yset h T φ y₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ expFamilyInfoDensity PX Yset h T φ x₀ y) y₀ =
      (jacobianMatrix T y₀).toEuclideanLin (x₀ - expFamilyPosteriorMean PX T φ y₀) := by
  rcases hreg with
    ⟨hY_open, hy₀_mem, hhy₀_pos, hh_diff, hφ, hint₀, hint₁, U, hU, _, hT, B, hB, hdom⟩
  have hZ_pos : 0 < expFamilyPartition PX T φ y₀ := expFamilyPartition_pos hint₀
  have hZ_cont : ContinuousAt (expFamilyPartition PX T φ) y₀ :=
    (hasFDerivAt_expFamilyPartition hφ hint₀ hint₁ hU hT hB hdom).continuousAt
  have hev : (fun y ↦ expFamilyInfoDensity PX Yset h T φ x₀ y) =ᶠ[𝓝 y₀]
      fun y ↦ ⟪x₀, T y⟫_ℝ - φ x₀ - Real.log (expFamilyPartition PX T φ y) := by
    filter_upwards [hY_open.mem_nhds hy₀_mem,
      hh_diff.continuousAt (isOpen_Ioi.mem_nhds hhy₀_pos),
      hZ_cont (isOpen_Ioi.mem_nhds hZ_pos)] with y hy hhy hZ
    exact expFamilyInfoDensity_eq_of_pos PX T φ x₀ hy hhy hZ
  rw [hev.gradient_eq]
  have h1 := (hasFDerivAt_inner_comp (hT y₀ (mem_of_mem_nhds hU)) x₀).sub_const (φ x₀)
  have h2 := hasFDerivAt_log_expFamilyPartition hφ hint₀ hint₁ hU hT hB hdom
  have hderiv_eq :
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        ((jacobianMatrix T y₀).toEuclideanLin x₀) -
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        ((jacobianMatrix T y₀).toEuclideanLin (expFamilyPosteriorMean PX T φ y₀)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin k))
        ((jacobianMatrix T y₀).toEuclideanLin (x₀ - expFamilyPosteriorMean PX T φ y₀)) := by
    rw [← map_sub, ← map_sub]
  exact (hderiv_eq ▸ h1.fun_sub h2).hasGradientAt.gradient.trans
    (LinearIsometryEquiv.symm_apply_apply _ _)

end TweedieAndInfoGradient

/-! ### 4. Moore–Penrose MMSE Representation and Gaussian Benchmark -/

section MoorePenroseMMSE

/-- **Moore–Penrose pseudoinverse representation of MMSE**: for a joint exponential-family pair
`(X, Y)` with law `PX ⊗ₘ κ`, integrable `X`, measurable `Y`, `ExpFamilyTweedieAt` regularity
`(P.map Y)`-almost surely, and full column rank `(jacobianMatrix T y₀).rank = d` `(P.map Y)`-almost
surely, the total MMSE equals `𝔼[‖(J_Y T(Y))⁺ ∇_Y ι_{P_{XY}}(X; Y)‖²]`. -/
theorem moorePenrose_mmse_rep {k d : ℕ}
    {Yset : Set (EuclideanSpace ℝ (Fin k))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {PX : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure PX]
    {κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin k))}
    [ProbabilityTheory.IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂PX, κ x = expFamilyCondMeasure Yset h T φ x)
    (hm : Measurable (Function.uncurry (expFamilyCondPDF Yset h T φ)))
    (hnn : ∀ x y, 0 ≤ expFamilyCondPDF Yset h T φ x y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (PX ⊗ₘ κ) P)
    (hX : Integrable X P) (hY : Measurable Y)
    (hreg : ∀ᵐ y₀ ∂(P.map Y), ExpFamilyTweedieAt PX Yset h T φ y₀)
    (hrank : ∀ᵐ y₀ ∂(P.map Y), (jacobianMatrix T y₀).rank = d) :
    totalMMSE P X Y =
      ∫ ω, ‖(jacobianMatrix T (Y ω)).toEuclideanLin.moorePenroseInverse
        (gradient (fun y ↦ expFamilyInfoDensity PX Yset h T φ (X ω) y) (Y ω))‖ ^ 2 ∂P := by
  have hce : P[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ expFamilyPosteriorMean PX T φ (Y ω) :=
    condExp_expFamily_posteriorMean_ae_eq hκ hm hnn hXY hX hY
  have hreg_P : ∀ᵐ ω ∂P, ExpFamilyTweedieAt PX Yset h T φ (Y ω) :=
    ae_of_ae_map hY.aemeasurable hreg
  have hrank_P : ∀ᵐ ω ∂P, (jacobianMatrix T (Y ω)).rank = d :=
    ae_of_ae_map hY.aemeasurable hrank
  rw [totalMMSE_def]
  refine integral_congr_ae ?_
  filter_upwards [hce, hreg_P, hrank_P] with ω hω_ce hω_reg hω_rank
  have hinj : Function.Injective (jacobianMatrix T (Y ω)).toEuclideanLin :=
    (injective_toEuclideanLin_iff_rank_eq _).mpr hω_rank
  have hleft : (jacobianMatrix T (Y ω)).toEuclideanLin.moorePenroseInverse ∘ₗ
      (jacobianMatrix T (Y ω)).toEuclideanLin = .id :=
    LinearMap.moorePenroseInverse_comp_of_injective _ hinj
  rw [gradient_expFamilyInfoDensity hω_reg (X ω), ← LinearMap.comp_apply, hleft,
    LinearMap.id_apply, hω_ce]

private lemma norm_mul_exp_neg_sq_div_two_le_one {E : Type*}
    [NormedAddCommGroup E] (u : E) :
    ‖u‖ * Real.exp (-‖u‖ ^ 2 / 2) ≤ 1 := by
  have h1 : ‖u‖ ≤ ‖u‖ ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (‖u‖ - 1)]
  have h2 : ‖u‖ ^ 2 / 2 + 1 ≤ Real.exp (‖u‖ ^ 2 / 2) := Real.add_one_le_exp _
  have h3 : ‖u‖ * Real.exp (-‖u‖ ^ 2 / 2) ≤
      Real.exp (‖u‖ ^ 2 / 2) * Real.exp (-‖u‖ ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
  have hadd : ‖u‖ ^ 2 / 2 + -‖u‖ ^ 2 / 2 = 0 := by ring
  rwa [← Real.exp_add, hadd, Real.exp_zero] at h3

private lemma inner_sub_norm_sq_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    ⟪x, y⟫_ℝ - ‖x‖ ^ 2 / 2 = ‖y‖ ^ 2 / 2 - ‖x - y‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, real_inner_comm]
  ring

/-- For any dimension `k : ℕ`, any probability prior `PX` on `EuclideanSpace ℝ (Fin k)`, and any
`y₀ : EuclideanSpace ℝ (Fin k)`, the standard isotropic Gaussian location exponential family
`(Set.univ, gaussianLocationBasePDF k, id, gaussianLocationLogPart k)` satisfies
`ExpFamilyTweedieAt` at `y₀`. -/
theorem expFamilyTweedieAt_gaussianLocation (k : ℕ)
    (PX : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure PX]
    (y₀ : EuclideanSpace ℝ (Fin k)) :
    ExpFamilyTweedieAt PX Set.univ (gaussianLocationBasePDF k) id
      (gaussianLocationLogPart k) y₀ := by
  have hh_eq : gaussianLocationBasePDF k =
      fun y ↦ (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) :=
    gaussianLocationBasePDF_def k
  have hφ_eq : gaussianLocationLogPart k = fun x ↦ ‖x‖ ^ 2 / 2 :=
    gaussianLocationLogPart_def k
  refine ⟨isOpen_univ, Set.mem_univ y₀, ?_, ?_, ?_, ?_, ?_,
    Metric.ball y₀ 1, Metric.ball_mem_nhds y₀ one_pos, Set.subset_univ _,
    fun y _ ↦ differentiableAt_id,
    fun _ ↦ (2 + ‖y₀‖) * Real.exp ((1 + ‖y₀‖) ^ 2 / 2), integrable_const _, ?_⟩
  · rw [hh_eq]
    exact mul_pos (Real.rpow_pos_of_pos Real.two_pi_pos _) (Real.exp_pos _)
  · rw [hh_eq]
    have hexp_diff : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin k) ↦ Real.exp (-‖y‖ ^ 2 / 2)) y₀ := by
      simpa only [div_eq_mul_inv] using
        ((hasStrictFDerivAt_norm_sq y₀).differentiableAt.fun_neg.mul_const (2⁻¹ : ℝ)).exp
    exact hexp_diff.const_mul _
  · rw [hφ_eq]
    fun_prop
  · rw [hφ_eq]
    refine Integrable.of_bound (by fun_prop) (Real.exp (‖y₀‖ ^ 2 / 2))
      (ae_of_all PX fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, id_eq, inner_sub_norm_sq_eq, Real.exp_sub]
    have hexp_le : (Real.exp (‖x - y₀‖ ^ 2 / 2))⁻¹ ≤ 1 := by
      rw [← Real.exp_neg]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc Real.exp (‖y₀‖ ^ 2 / 2) / Real.exp (‖x - y₀‖ ^ 2 / 2)
        = Real.exp (‖y₀‖ ^ 2 / 2) * (Real.exp (‖x - y₀‖ ^ 2 / 2))⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp (‖y₀‖ ^ 2 / 2) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = Real.exp (‖y₀‖ ^ 2 / 2) := mul_one _
  · rw [hφ_eq]
    refine Integrable.of_bound (by fun_prop) (Real.exp (‖y₀‖ ^ 2 / 2) * (1 + ‖y₀‖))
      (ae_of_all PX fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, id_eq, inner_sub_norm_sq_eq,
      sub_eq_add_neg, Real.exp_add]
    have htri : ‖x‖ ≤ ‖x - y₀‖ + ‖y₀‖ := norm_le_norm_sub_add x y₀
    have hexp1 : Real.exp (-‖x - y₀‖ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        zero_le_two)
    have hmul1 : ‖x - y₀‖ * Real.exp (-‖x - y₀‖ ^ 2 / 2) ≤ 1 :=
      norm_mul_exp_neg_sq_div_two_le_one (x - y₀)
    have hmul2 : ‖y₀‖ * Real.exp (-‖x - y₀‖ ^ 2 / 2) ≤ ‖y₀‖ := by
      simpa using mul_le_mul_of_nonneg_left hexp1 (norm_nonneg y₀)
    calc Real.exp (‖y₀‖ ^ 2 / 2) * Real.exp (-(‖x - y₀‖ ^ 2 / 2)) * ‖x‖
        ≤ Real.exp (‖y₀‖ ^ 2 / 2) * Real.exp (-‖x - y₀‖ ^ 2 / 2) * (‖x - y₀‖ + ‖y₀‖) := by
          rw [neg_div]
          exact mul_le_mul_of_nonneg_left htri (by positivity)
      _ = Real.exp (‖y₀‖ ^ 2 / 2) *
            (‖x - y₀‖ * Real.exp (-‖x - y₀‖ ^ 2 / 2) +
              ‖y₀‖ * Real.exp (-‖x - y₀‖ ^ 2 / 2)) := by ring
      _ ≤ Real.exp (‖y₀‖ ^ 2 / 2) * (1 + ‖y₀‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hmul1 hmul2) (Real.exp_pos _).le
  · rw [hφ_eq]
    refine ae_of_all PX fun x y hy ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hnorm_y : ‖y‖ ≤ 1 + ‖y₀‖ := by
      calc ‖y‖ ≤ ‖y - y₀‖ + ‖y₀‖ := norm_le_norm_sub_add y y₀
        _ ≤ 1 + ‖y₀‖ := add_le_add hy.le le_rfl
    have hnorm_x : ‖x‖ ≤ ‖x - y‖ + (1 + ‖y₀‖) := by
      calc ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
        _ ≤ ‖x - y‖ + (1 + ‖y₀‖) := add_le_add le_rfl hnorm_y
    have hfderiv : ‖fderiv ℝ (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) y‖ ≤ 1 := by
      rw [fderiv_id]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have hexp_y : Real.exp (‖y‖ ^ 2 / 2) ≤ Real.exp ((1 + ‖y₀‖) ^ 2 / 2) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg y) hnorm_y 2) zero_le_two)
    have hexp_xy : Real.exp (-‖x - y‖ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        zero_le_two)
    have hmul_xy : ‖x - y‖ * Real.exp (-‖x - y‖ ^ 2 / 2) ≤ 1 :=
      norm_mul_exp_neg_sq_div_two_le_one (x - y)
    rw [id_eq, inner_sub_norm_sq_eq, sub_eq_add_neg, Real.exp_add]
    calc ‖x‖ * ‖fderiv ℝ (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) y‖ *
          (Real.exp (‖y‖ ^ 2 / 2) * Real.exp (-(‖x - y‖ ^ 2 / 2)))
        ≤ (‖x - y‖ + (1 + ‖y₀‖)) * 1 *
            (Real.exp ((1 + ‖y₀‖) ^ 2 / 2) * Real.exp (-‖x - y‖ ^ 2 / 2)) := by
          rw [neg_div]
          refine mul_le_mul (mul_le_mul hnorm_x hfderiv (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right hexp_y (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ = Real.exp ((1 + ‖y₀‖) ^ 2 / 2) *
            (‖x - y‖ * Real.exp (-‖x - y‖ ^ 2 / 2) +
              (1 + ‖y₀‖) * Real.exp (-‖x - y‖ ^ 2 / 2)) := by ring
      _ ≤ Real.exp ((1 + ‖y₀‖) ^ 2 / 2) * (1 + (1 + ‖y₀‖) * 1) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hmul_xy (mul_le_mul_of_nonneg_left hexp_xy (by positivity)))
            (Real.exp_pos _).le
      _ = (2 + ‖y₀‖) * Real.exp ((1 + ‖y₀‖) ^ 2 / 2) := by ring

/-- The Jacobian matrix of the identity map `id` on `EuclideanSpace ℝ (Fin k)` is the `k × k`
identity matrix `1`. -/
@[simp]
theorem jacobianMatrix_id (k : ℕ) (y : EuclideanSpace ℝ (Fin k)) :
    jacobianMatrix (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) y = 1 := by
  ext i j
  rw [jacobianMatrix_apply]
  have hderiv : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin k) ↦ id z j) y =
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) j :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) j).hasFDerivAt.fderiv
  rw [hderiv]
  change (EuclideanSpace.single i (1 : ℝ)) j = (1 : Matrix (Fin k) (Fin k) ℝ) i j
  simp only [PiLp.single_apply, Matrix.one_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]

/-- Instantiation of `tweedie_identity` on the standard isotropic Gaussian location family:
`∇_y log (f_Y(y) / h(y)) = x̂(y)` everywhere on `EuclideanSpace ℝ (Fin k)`. -/
theorem tweedie_identity_gaussianLocation (k : ℕ)
    (PX : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure PX]
    (y₀ : EuclideanSpace ℝ (Fin k)) :
    gradient (fun y ↦ Real.log
      (expFamilyMarginalPDF PX Set.univ (gaussianLocationBasePDF k) id
        (gaussianLocationLogPart k) y / gaussianLocationBasePDF k y)) y₀ =
      expFamilyPosteriorMean PX id (gaussianLocationLogPart k) y₀ := by
  have h := tweedie_identity (expFamilyTweedieAt_gaussianLocation k PX y₀)
  have h1 : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin = LinearMap.id := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rwa [jacobianMatrix_id, h1, LinearMap.id_apply] at h

/-- Instantiation of `moorePenrose_mmse_rep` on the standard isotropic Gaussian location channel:
for any probability prior `PX` on `EuclideanSpace ℝ (Fin k)` and `(X, Y)` with joint law
`PX ⊗ₘ expFamilyKernel ...` and `Integrable X P`,
`totalMMSE P X Y = 𝔼[‖∇_Y ι_{P_{XY}}(X; Y)‖²]`. -/
theorem moorePenrose_mmse_rep_gaussianLocation (k : ℕ)
    (PX : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure PX]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → EuclideanSpace ℝ (Fin k)}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω))
      (PX ⊗ₘ expFamilyKernel Set.univ (gaussianLocationBasePDF k) id
        (gaussianLocationLogPart k) (measurable_uncurry_gaussianLocationCondPDF k)) P)
    (hX : Integrable X P) (hY : Measurable Y) :
    totalMMSE P X Y =
      ∫ ω, ‖gradient (fun y ↦ expFamilyInfoDensity PX Set.univ (gaussianLocationBasePDF k) id
        (gaussianLocationLogPart k) (X ω) y) (Y ω)‖ ^ 2 ∂P := by
  have hmk := isMarkovKernel_gaussianLocation k
  have hh_nn : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin k))),
      0 ≤ gaussianLocationBasePDF k y := fun y _ ↦ by
    rw [gaussianLocationBasePDF_apply]
    exact mul_nonneg (Real.rpow_pos_of_pos Real.two_pi_pos _).le (Real.exp_pos _).le
  have hrep := moorePenrose_mmse_rep
    (ae_of_all PX fun x ↦ expFamilyKernel_apply Set.univ (gaussianLocationBasePDF k) id
      (gaussianLocationLogPart k) (measurable_uncurry_gaussianLocationCondPDF k) x)
    (measurable_uncurry_gaussianLocationCondPDF k)
    (fun x y ↦ expFamilyCondPDF_nonneg Set.univ hh_nn id (gaussianLocationLogPart k) x y)
    hXY hX hY
    (ae_of_all (P.map Y) fun y₀ ↦ expFamilyTweedieAt_gaussianLocation k PX y₀)
    (ae_of_all (P.map Y) fun y₀ ↦ by rw [jacobianMatrix_id, Matrix.rank_one, Fintype.card_fin])
  rw [hrep]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have h1 : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin = LinearMap.id := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  have hid : (LinearMap.id : EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k)).moorePenroseInverse = LinearMap.id :=
    (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))).moorePenroseInverse_eq_symm
  rw [jacobianMatrix_id, h1, hid, LinearMap.id_apply]

end MoorePenroseMMSE

end PaperLib.InformationTheory.ExponentialMMSE
