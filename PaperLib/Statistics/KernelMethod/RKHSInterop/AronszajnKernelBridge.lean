module

public import TauCeti.Analysis.PositiveDefinite.Basic
public import TauCeti.Analysis.PositiveDefinite.Function.Closure
public import TauCeti.Analysis.PositiveDefinite.Function.Kernel
public import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.GaussianProcess.Calibration
public import PaperLib.Statistics.GaussianProcess.Defs
public import PaperLib.Statistics.GaussianProcess.Kernel
public import PaperLib.Statistics.KernelMethod.FiniteKernelRidge

/-!
# Positive-Definite Functions, Aronszajn Reproducing Kernels, and Gaussian Process Kernels

This module establishes the foundational cross-stack interoperability bridges among:
1. **Star-semigroup positive-definite functions (`TauCeti.IsPositiveDefinite`)** and Hermitian
   positive-semidefinite kernels (`Matrix.PosSemidef`).
2. **Gaussian-process covariance kernels (`ProbabilityTheory.IsCovarianceKernel`)**, infinite
   positive-semidefinite matrices, Moore–Aronszajn scalar reproducing kernel Hilbert spaces
   (`RKHS.OfKernel`), Kolmogorov feature maps (`Matrix.PosSemidef.KolmogorovSpace`), and centered
   Gaussian processes (`ProbabilityTheory.IsMeanCovGaussianProcess`).
3. **Evaluation-functional operator norms and reproducing identities** (`‖RKHS.eval H x‖ =
   √(re K(x, x))`, Cauchy–Schwarz pointwise bounds, and sharp attainment on kernel sections).
4. **Conic, Schur–Hadamard product, polynomial, power-series, and exponential closure** transferred
   uniformly across `TauCeti.IsPositiveDefinite`, `Matrix.PosSemidef`, and
   `ProbabilityTheory.IsCovarianceKernel`, including `RKHS.polyKernel`,
   `ProbabilityTheory.rbfKernel`, and `ProbabilityTheory.gaussianRBFKernel`.
5. **Kimeldorf–Wahba finite-dimensional representer equivalence for kernel ridge regression**,
   identically linking `RKHS.krrEstimator`, `PaperLib.RKHS.halfKrrObjective`,
   `PaperLib.Matrix.primalKrrObjective`, and the Gaussian-process posterior mean
   `ProbabilityTheory.gpRegMean`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `PaperLib.RKHS.RKHSInterop.isPosDefKernel_iff_tauCeti`: equivalence between `Matrix.PosSemidef`
  of `(x, y) ↦ F (x + star y)` and `TauCeti.IsPositiveDefinite F`.
* `PaperLib.RKHS.RKHSInterop.isCovarianceKernel_iff_posSemidef`: exact equivalence between
  `ProbabilityTheory.IsCovarianceKernel K` and `Matrix.PosSemidef K` on arbitrary index types.
* `PaperLib.RKHS.RKHSInterop.isCovarianceKernel_tfae`: five-way equivalence linking
  `ProbabilityTheory.IsCovarianceKernel`, `Matrix.PosSemidef`, operator-kernel positivity, scalar
  Aronszajn RKHS realization, and centered Gaussian-process realization.
* `PaperLib.RKHS.RKHSInterop.gpKernel_to_aronszajnRKHS`: canonical Moore–Aronszajn scalar RKHS
  realization and isometric uniqueness from a Gaussian-process covariance kernel.
* `PaperLib.RKHS.RKHSInterop.reproducingProperty_eval_norm_eq`: reproducing identity and exact
  operator norm `‖RKHS.eval H x‖ = √(K x x)` for scalar reproducing kernel Hilbert spaces.
* `PaperLib.RKHS.RKHSInterop.kernelClosure_schurProduct_bridge`: conic, Schur–Hadamard product,
  Hadamard power, polynomial, and exponential closure across GP covariance kernels and PSD matrices.
* `PaperLib.RKHS.RKHSInterop.representerTheorem_krr_equiv`: Kimeldorf–Wahba finite-dimensional
  representer equivalence for kernel ridge regression and exact identity with
  `ProbabilityTheory.gpRegMean`.
-/

public section

noncomputable section

open Matrix ProbabilityTheory MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace PaperLib.RKHS.RKHSInterop

/-! ### 1. Equivalence of positive-definite functions, PSD kernels, and GP covariance kernels -/

section PredicateEquivalences

universe u

/-- On any commutative additive monoid with involution `StarAddMonoid M`, positive semidefiniteness
of the two-argument kernel `(x, y) ↦ F (x + star y)` is equivalent to `TauCeti.IsPositiveDefinite F`
in the sense of star-semigroup harmonic analysis. -/
theorem isPosDefKernel_iff_tauCeti {M : Type u} [AddCommMonoid M] [StarAddMonoid M]
    (F : M → ℂ) :
    Matrix.PosSemidef (fun x y : M ↦ F (x + star y)) ↔ TauCeti.IsPositiveDefinite F :=
  TauCeti.isPositiveDefinite_iff_posSemidef.symm

/-- Real-valued specialization of `isPosDefKernel_iff_tauCeti`: a real kernel
`(x, y) ↦ f (x + star y)` is positive semidefinite over `ℝ` if and only if the complexified
function `x ↦ (f x : ℂ)` satisfies `TauCeti.IsPositiveDefinite`. -/
theorem isPosDefKernel_ofReal_iff_tauCeti {M : Type u} [AddCommMonoid M] [StarAddMonoid M]
    (f : M → ℝ) :
    Matrix.PosSemidef (fun x y : M ↦ f (x + star y)) ↔
      TauCeti.IsPositiveDefinite (fun x : M ↦ (f x : ℂ)) := by
  rw [← Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)]
  exact isPosDefKernel_iff_tauCeti (fun x : M ↦ (f x : ℂ))

/-- Exact universe-polymorphic equivalence between Gaussian-process finite-marginal positive
semidefiniteness (`ProbabilityTheory.IsCovarianceKernel`) and `Matrix.PosSemidef` on any index type
`X`. -/
@[grind =]
theorem isCovarianceKernel_iff_posSemidef {X : Type u} (K : X → X → ℝ) :
    ProbabilityTheory.IsCovarianceKernel K ↔ Matrix.PosSemidef K := by
  constructor
  · intro hK
    refine TauCeti.posSemidef_of_support_posSemidef K ?_ ?_
    · ext x y
      simpa only [conjTranspose_apply, star_trivial, of_apply] using hK.symm y x
    · intro v
      exact ProbabilityTheory.isCovarianceKernel_iff.mp hK v.support
  · intro hK
    rw [ProbabilityTheory.isCovarianceKernel_iff]
    intro I
    exact hK.submatrix (Subtype.val : I → X)

/-- Equivalence between `ProbabilityTheory.IsCovarianceKernel K` and operator-valued kernel
positivity `(TauCeti.positiveDefiniteKernelOperator K).PosSemidef` over `ℝ`. -/
theorem isCovarianceKernel_iff_posSemidef_operator {X : Type u} (K : X → X → ℝ) :
    ProbabilityTheory.IsCovarianceKernel K ↔
      (TauCeti.positiveDefiniteKernelOperator K).PosSemidef := by
  rw [isCovarianceKernel_iff_posSemidef]
  constructor
  · exact TauCeti.posSemidef_positiveDefiniteKernelOperator
  · intro hop
    let : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef := ⟨hop⟩
    let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)
    have hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y := fun x y ↦ by
      rw [RKHS.OfKernel.kernel_ofKernel]
      simp [TauCeti.positiveDefiniteKernelOperator_apply]
    exact (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1

/-- **Five-way cross-stack equivalence for real positive-definite kernels.**
For any domain `X : Type u` and kernel `K : X → X → ℝ`, the following are equivalent:
1. `ProbabilityTheory.IsCovarianceKernel K` (all finite principal submatrices are PSD);
2. `Matrix.PosSemidef K` (Finsupp-indexed Hermitian quadratic forms are nonnegative);
3. `(TauCeti.positiveDefiniteKernelOperator K).PosSemidef` (scalar multiplication operator kernel
   is PSD);
4. there exists a complete real scalar reproducing kernel Hilbert space `H` on `X` whose
   reproducing kernel satisfies `RKHS.kernel H x y 1 = K x y`;
5. there exists a probability space `(Ω, P)` and a centered Gaussian process `Z : X → Ω → ℝ`
   with covariance function `K` (`ProbabilityTheory.IsMeanCovGaussianProcess Z 0 K P`). -/
theorem isCovarianceKernel_tfae {X : Type u} (K : X → X → ℝ) :
    List.TFAE [
      ProbabilityTheory.IsCovarianceKernel K,
      Matrix.PosSemidef K,
      (TauCeti.positiveDefiniteKernelOperator K).PosSemidef,
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ), ∀ x y, RKHS.kernel H x y 1 = K x y,
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Z : X → Ω → ℝ), ProbabilityTheory.IsMeanCovGaussianProcess Z 0 K P] := by
  tfae_have 1 ↔ 2 := isCovarianceKernel_iff_posSemidef K
  tfae_have 1 ↔ 3 := isCovarianceKernel_iff_posSemidef_operator K
  tfae_have 3 → 4 := by
    intro hop
    let : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef := ⟨hop⟩
    refine ⟨RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K),
      inferInstance, inferInstance, inferInstance, inferInstance, fun x y ↦ ?_⟩
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp [TauCeti.positiveDefiniteKernelOperator_apply]
  tfae_have 4 → 2 := by
    rintro ⟨H, _, _, _, _, hker⟩
    exact (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1
  tfae_have 1 → 5 := by
    intro hK
    refine ⟨X → ℝ, inferInstance, ProbabilityTheory.gaussianProcessLaw 0 K hK, inferInstance,
      fun t ω ↦ ω t, ProbabilityTheory.isMeanCovGaussianProcess_gaussianProcessLaw 0 hK⟩
  tfae_have 5 → 1 := by
    rintro ⟨Ω, _, P, _, Z, hGP⟩
    exact hGP.isCovarianceKernel
  tfae_finish

end PredicateEquivalences

/-! ### 2. Canonical Moore–Aronszajn RKHS from a GP covariance kernel -/

section GPToAronszajn

universe u

/-- Operator-valued reproducing kernel `X → X → (ℝ →L[ℝ] ℝ)` canonically associated with a scalar
kernel `K : X → X → ℝ`. -/
def gpKernelOp {X : Type u} (K : X → X → ℝ) : Matrix X X (ℝ →L[ℝ] ℝ) :=
  TauCeti.positiveDefiniteKernelOperator K

/-- Pointwise action of `gpKernelOp K` on scalars. -/
@[simp, grind =]
theorem gpKernelOp_apply {X : Type u} (K : X → X → ℝ) (x y : X) (c : ℝ) :
    gpKernelOp K x y c = K x y * c :=
  TauCeti.positiveDefiniteKernelOperator_apply K x y c

/-- If `K` is a Gaussian-process covariance kernel, `gpKernelOp K` is positive semidefinite. -/
theorem posSemidef_gpKernelOp {X : Type u} {K : X → X → ℝ}
    (hK : ProbabilityTheory.IsCovarianceKernel K) :
    (gpKernelOp K).PosSemidef :=
  (isCovarianceKernel_iff_posSemidef_operator K).mp hK

/-- **Moore–Aronszajn RKHS realization for Gaussian-process covariance kernels.**
Every Gaussian-process covariance kernel `K : X → X → ℝ` canonically generates a complete real
scalar reproducing kernel Hilbert space `H` with `IsScalarIdKernel H K`, reproducing kernel
`RKHS.kernel H x y 1 = K x y`, and feature inner product
`⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = K x y`. -/
theorem gpKernel_to_aronszajnRKHS {X : Type u} {K : X → X → ℝ}
    (hK : ProbabilityTheory.IsCovarianceKernel K) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ),
      RKHS.IsScalarIdKernel H K ∧
      (∀ x y : X, RKHS.kernel H x y 1 = K x y) ∧
      (∀ x y : X, ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = K x y) := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨(isCovarianceKernel_iff_posSemidef_operator K).mp hK⟩
  let H := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator K)
  have hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y := fun x y ↦ by
    rw [RKHS.OfKernel.kernel_ofKernel]
    simp [TauCeti.positiveDefiniteKernelOperator_apply]
  have hsc : RKHS.IsScalarIdKernel H K := by
    rw [RKHS.isScalarIdKernel_iff]
    intro x y
    ext
    rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply]
    simp
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, hsc, hker, ?_⟩
  exact (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2

/-- Uniqueness up to function-preserving linear isometry equivalence of any two real scalar RKHS
realizations of the same Gaussian-process covariance kernel `K`. -/
theorem gpKernel_rkhs_isometric_unique {X : Type*} {K : X → X → ℝ}
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [RKHS ℝ H₁ X ℝ] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [RKHS ℝ H₂ X ℝ]
    (h₁ : ∀ x y : X, RKHS.kernel H₁ x y 1 = K x y)
    (h₂ : ∀ x y : X, RKHS.kernel H₂ x y 1 = K x y) :
    ∃ U : H₁ ≃ₗᵢ[ℝ] H₂, ∀ f : H₁, ∀ x : X, U f x = f x := by
  have heq : RKHS.kernel H₁ = RKHS.kernel H₂ := by
    ext x y
    rw [h₁ x y, h₂ x y]
  exact ⟨RKHS.equiv heq, fun f x ↦ congrFun (RKHS.coe_equiv heq f) x⟩

/-- Any scalar RKHS induces a Gaussian-process covariance kernel via `K(x, y) = kernel H x y 1`. -/
theorem isCovarianceKernel_of_scalarRKHS {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) :
    ProbabilityTheory.IsCovarianceKernel K :=
  (isCovarianceKernel_iff_posSemidef K).mpr (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1

/-- Isotropic squared-exponential kernel `ProbabilityTheory.rbfKernel c` (`c ≥ 0`) on any real
normed inner-product space is a Gaussian-process covariance kernel. -/
theorem isCovarianceKernel_rbfKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) :
    ProbabilityTheory.IsCovarianceKernel (ProbabilityTheory.rbfKernel (V := E) c) :=
  (isCovarianceKernel_iff_posSemidef _).mpr (ProbabilityTheory.posSemidef_rbfKernel (V := E) hc)

/-- Anisotropic Gaussian RBF kernel `ProbabilityTheory.gaussianRBFKernel φ` (`∀ j, 0 ≤ φ j`) is a
Gaussian-process covariance kernel. -/
theorem isCovarianceKernel_gaussianRBFKernel {ι : Type*} [Fintype ι] {φ : ι → ℝ}
    (hφ : ∀ j, 0 ≤ φ j) :
    ProbabilityTheory.IsCovarianceKernel (ProbabilityTheory.gaussianRBFKernel φ) :=
  (isCovarianceKernel_iff_posSemidef _).mpr (ProbabilityTheory.posSemidef_gaussianRBFKernel hφ)

end GPToAronszajn

/-! ### 3. Reproducing property and evaluation-functional operator norm -/

section EvaluationNorm

/-- Scalar reproducing property over `𝕜` (`ℝ` or `ℂ`): for every `f : H` and `x : X`,
`⟪RKHS.kerFun H x 1, f⟫_𝕜 = f x`. -/
theorem reproducingProperty_eval_apply {𝕜 X H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] (f : H) (x : X) :
    ⟪RKHS.kerFun H x 1, f⟫_𝕜 = f x := by
  simp

private lemma clm_scalar_norm_eq {𝕜 : Type*} [RCLike 𝕜] (L : 𝕜 →L[𝕜] 𝕜) :
    ‖L‖ = ‖L 1‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg (L 1)) fun c ↦ ?_
    have hc : L c = c * L 1 := by
      simpa only [smul_eq_mul, mul_one] using L.map_smul c (1 : 𝕜)
    rw [hc, norm_mul, mul_comm]
  · calc ‖L 1‖ ≤ ‖L‖ * ‖(1 : 𝕜)‖ := L.le_opNorm 1
      _ = ‖L‖ := by simp

/-- General `RCLike` evaluation-functional norm identity: if `RKHS.kernel H x y 1 = K x y` for all
`x, y`, then `‖RKHS.eval H x‖ = √(RCLike.re (K x x))`. -/
theorem norm_eval_eq_sqrt_re_kernel {𝕜 X H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] {K : X → X → 𝕜}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (x : X) :
    ‖RKHS.eval H x‖ = Real.sqrt (RCLike.re (K x x)) := by
  have hpsd : Matrix.PosSemidef K := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1
  have hdiag : 0 ≤ K x x := hpsd.diag_nonneg
  have hre_nonneg : 0 ≤ RCLike.re (K x x) := (RCLike.nonneg_iff.mp hdiag).1
  have hofReal : ((RCLike.re (K x x) : ℝ) : 𝕜) = K x x := by
    apply RCLike.ext
    · simp
    · simp [(RCLike.nonneg_iff.mp hdiag).2]
  have hnorm_val : ‖K x x‖ = RCLike.re (K x x) := by
    conv_lhs => rw [← hofReal]
    rw [RCLike.norm_ofReal, abs_of_nonneg hre_nonneg]
  have hnormK : ‖RKHS.kernel H x x‖ = RCLike.re (K x x) := by
    rw [clm_scalar_norm_eq (RKHS.kernel H x x), hker x x, hnorm_val]
  calc ‖RKHS.eval H x‖
      = ‖(RKHS.eval H x).adjoint‖ := (ContinuousLinearMap.adjoint.norm_map _).symm
    _ = ‖RKHS.kerFun H x‖ := by rw [← RKHS.kerFun_eq_adjoint_eval]
    _ = Real.sqrt ‖RKHS.kernel H x x‖ := RKHS.norm_kerFun_eq_sqrt_norm_kernel H x
    _ = Real.sqrt (RCLike.re (K x x)) := by rw [hnormK]

/-- **Reproducing property and evaluation-functional norm identity** for real scalar RKHS:
`RKHS.eval H x f = ⟪RKHS.kerFun H x 1, f⟫_ℝ` for all `f : H`, and
`‖RKHS.eval H x‖ = √(K x x)`. -/
theorem reproducingProperty_eval_norm_eq {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (x : X) :
    (∀ f : H, RKHS.eval H x f = ⟪RKHS.kerFun H x 1, f⟫_ℝ) ∧
      ‖RKHS.eval H x‖ = Real.sqrt (K x x) := by
  refine ⟨fun f ↦ ?_, ?_⟩
  · rw [RKHS.eval_apply, reproducingProperty_eval_apply]
  · simpa using norm_eval_eq_sqrt_re_kernel hker x

/-- Norm of the scalar kernel section `RKHS.kerFun H x 1` in a real scalar RKHS equals
`√(K x x)`. -/
theorem norm_kerFun_one_eq_sqrt {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (x : X) :
    ‖RKHS.kerFun H x 1‖ = Real.sqrt (K x x) := by
  have hsq : ‖RKHS.kerFun H x 1‖ ^ 2 = K x x := by
    rw [← real_inner_self_eq_norm_sq,
      (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2 x x]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Sharp Cauchy–Schwarz pointwise evaluation bound `|f x| ≤ √(K x x) * ‖f‖` in a real scalar
RKHS. -/
theorem abs_apply_le_sqrt_diag_mul_norm {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (f : H) (x : X) :
    |f x| ≤ Real.sqrt (K x x) * ‖f‖ := by
  calc |f x| = ‖RKHS.eval H x f‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖RKHS.eval H x‖ * ‖f‖ := (RKHS.eval H x).le_opNorm f
    _ = Real.sqrt (K x x) * ‖f‖ := by rw [(reproducingProperty_eval_norm_eq hker x).2]

/-- The operator-norm bound for `RKHS.eval H x` is attained on `RKHS.kerFun H x 1`:
`(RKHS.eval H x) (RKHS.kerFun H x 1) = K x x = √(K x x) * ‖RKHS.kerFun H x 1‖`. -/
theorem eval_norm_attained_on_kerFun {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {K : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y) (x : X) :
    RKHS.eval H x (RKHS.kerFun H x 1) = Real.sqrt (K x x) * ‖RKHS.kerFun H x 1‖ := by
  have hpsd : Matrix.PosSemidef K := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1
  have hdiag : 0 ≤ K x x := hpsd.diag_nonneg
  rw [RKHS.eval_apply, RKHS.kerFun_apply, hker x x, norm_kerFun_one_eq_sqrt hker x,
    Real.mul_self_sqrt hdiag]

end EvaluationNorm

/-! ### 4. Conic, Schur–Hadamard product, polynomial, and exponential kernel closure -/

section KernelClosure

/-- Pointwise Schur–Hadamard product of two positive-semidefinite kernels over `𝕜` is positive
semidefinite. -/
theorem posSemidef_schurMul {𝕜 X : Type*} [RCLike 𝕜] {K₁ K₂ : X → X → 𝕜}
    (h₁ : Matrix.PosSemidef K₁) (h₂ : Matrix.PosSemidef K₂) :
    Matrix.PosSemidef (fun x y : X ↦ K₁ x y * K₂ x y) := by
  let F : Fin 2 → X → X → 𝕜 := ![K₁, K₂]
  have hprod : Matrix.PosSemidef (fun x y : X ↦ ∏ i : Fin 2, F i x y) :=
    TauCeti.posSemidef_schur_finset_prod (s := Finset.univ) fun i _ ↦ by
      fin_cases i
      · exact h₁
      · exact h₂
  simpa [F, Fin.prod_univ_two] using hprod

/-- Schur–Hadamard product closure for `ProbabilityTheory.IsCovarianceKernel`. -/
theorem isCovarianceKernel_schurMul {X : Type*} {K₁ K₂ : X → X → ℝ}
    (h₁ : ProbabilityTheory.IsCovarianceKernel K₁)
    (h₂ : ProbabilityTheory.IsCovarianceKernel K₂) :
    ProbabilityTheory.IsCovarianceKernel (fun x y : X ↦ K₁ x y * K₂ x y) :=
  (isCovarianceKernel_iff_posSemidef _).mpr <|
    posSemidef_schurMul ((isCovarianceKernel_iff_posSemidef _).mp h₁)
      ((isCovarianceKernel_iff_posSemidef _).mp h₂)

/-- Entrywise natural-power (`Hadamard` power) closure for
`ProbabilityTheory.IsCovarianceKernel`. -/
theorem isCovarianceKernel_hadamardPow {X : Type*} {K : X → X → ℝ}
    (hK : ProbabilityTheory.IsCovarianceKernel K) (d : ℕ) :
    ProbabilityTheory.IsCovarianceKernel (fun x y : X ↦ K x y ^ d) :=
  (isCovarianceKernel_iff_posSemidef _).mpr <|
    ((isCovarianceKernel_iff_posSemidef _).mp hK).hadamard_pow d

/-- Nonnegative finite conic-combination closure for `ProbabilityTheory.IsCovarianceKernel`. -/
theorem isCovarianceKernel_finset_sum_smul {ι X : Type*} (s : Finset ι) {w : ι → ℝ}
    {K : ι → X → X → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hK : ∀ i ∈ s, ProbabilityTheory.IsCovarianceKernel (K i)) :
    ProbabilityTheory.IsCovarianceKernel (fun x y : X ↦ ∑ i ∈ s, w i * K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using ProbabilityTheory.isCovarianceKernel_zero (T := X)
  | @insert a s' ha ih =>
    have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a s')
    have hKa : ProbabilityTheory.IsCovarianceKernel (K a) := hK a (Finset.mem_insert_self a s')
    have hrest : ProbabilityTheory.IsCovarianceKernel (fun x y : X ↦ ∑ i ∈ s', w i * K i x y) :=
      ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))
    have hsum := (hKa.smul hwa).add hrest
    convert hsum using 1
    ext x y
    rw [Finset.sum_insert ha]

/-- Finite Schur–Hadamard product closure for `ProbabilityTheory.IsCovarianceKernel`. -/
theorem isCovarianceKernel_finset_prod {ι X : Type*} (s : Finset ι) {K : ι → X → X → ℝ}
    (hK : ∀ i ∈ s, ProbabilityTheory.IsCovarianceKernel (K i)) :
    ProbabilityTheory.IsCovarianceKernel (fun x y : X ↦ ∏ i ∈ s, K i x y) :=
  (isCovarianceKernel_iff_posSemidef _).mpr <|
    TauCeti.posSemidef_schur_finset_prod fun i hi ↦
      (isCovarianceKernel_iff_posSemidef _).mp (hK i hi)

/-- Polynomial inner-product kernel `RKHS.polyKernel γ c d` (`γ ≥ 0`, `c ≥ 0`) is a
Gaussian-process covariance kernel. -/
theorem isCovarianceKernel_polyKernel {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ c : ℝ} (hγ : 0 ≤ γ) (hc : 0 ≤ c) (d : ℕ) :
    ProbabilityTheory.IsCovarianceKernel (RKHS.polyKernel (E := E) γ c d) :=
  (isCovarianceKernel_iff_posSemidef _).mpr (RKHS.posSemidef_polyKernel hγ hc d)

/-- Composition of any Gaussian-process covariance kernel `K` with a polynomial having nonnegative
coefficients `a d ≥ 0` (`d ∈ s`) yields a Gaussian-process covariance kernel. -/
theorem isCovarianceKernel_polynomial_comp {X : Type*} {K : X → X → ℝ}
    (hK : ProbabilityTheory.IsCovarianceKernel K) (s : Finset ℕ) {a : ℕ → ℝ}
    (ha : ∀ d ∈ s, 0 ≤ a d) :
    ProbabilityTheory.IsCovarianceKernel (fun x y : X ↦ ∑ d ∈ s, a d * K x y ^ d) :=
  isCovarianceKernel_finset_sum_smul s ha fun d _ ↦ isCovarianceKernel_hadamardPow hK d

/-- Pointwise exponential closure `Real.exp (K x y)` for `ProbabilityTheory.IsCovarianceKernel`. -/
theorem isCovarianceKernel_exp {X : Type*} {K : X → X → ℝ}
    (hK : ProbabilityTheory.IsCovarianceKernel K) :
    ProbabilityTheory.IsCovarianceKernel (fun x y : X ↦ Real.exp (K x y)) :=
  (isCovarianceKernel_iff_posSemidef _).mpr ((isCovarianceKernel_iff_posSemidef _).mp hK).real_exp

/-- **Unified Schur–Hadamard, polynomial, and exponential closure bridge** across
`ProbabilityTheory.IsCovarianceKernel` and `Matrix.PosSemidef`. -/
theorem kernelClosure_schurProduct_bridge {X : Type*} {K₁ K₂ : X → X → ℝ}
    (h₁ : ProbabilityTheory.IsCovarianceKernel K₁)
    (h₂ : ProbabilityTheory.IsCovarianceKernel K₂)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (d : ℕ) :
    ProbabilityTheory.IsCovarianceKernel (fun x y ↦ c₁ * K₁ x y + c₂ * K₂ x y) ∧
      ProbabilityTheory.IsCovarianceKernel (fun x y ↦ K₁ x y * K₂ x y) ∧
      ProbabilityTheory.IsCovarianceKernel (fun x y ↦ (K₁ x y + c₁) ^ d) ∧
      ProbabilityTheory.IsCovarianceKernel (fun x y ↦ Real.exp (K₁ x y)) := by
  refine ⟨(h₁.smul hc₁).add (h₂.smul hc₂), isCovarianceKernel_schurMul h₁ h₂, ?_,
    isCovarianceKernel_exp h₁⟩
  exact isCovarianceKernel_hadamardPow (h₁.add (ProbabilityTheory.isCovarianceKernel_const hc₁)) d

end KernelClosure

/-! ### 5. Kimeldorf–Wahba finite-dimensional representer equivalence for KRR and GP mean -/

section RepresenterBridge

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

private lemma isScalarIdKernel_of_scalar_kernel_eq {k : X → X → ℝ}
    (hk : ∀ a b : X, RKHS.kernel H a b 1 = k a b) :
    RKHS.IsScalarIdKernel H k := by
  rw [RKHS.isScalarIdKernel_iff]
  intro a b
  apply ContinuousLinearMap.ext_ring
  simpa using hk a b

/-- Canonical finite-sample dual ridge weight vector `(K_{xx} + μ I)⁻¹ y` for positive ridge
parameter `μ > 0`. -/
def krrDualWeights (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (μ : ℝ) :
    Fin n → ℝ :=
  (ProbabilityTheory.nuggetMatrix (ProbabilityTheory.kernelGram k x x) μ)⁻¹ *ᵥ y

/-- Unfolding formula for `krrDualWeights`. -/
theorem krrDualWeights_def (k : X → X → ℝ) {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (μ : ℝ) :
    krrDualWeights k x y μ =
      (ProbabilityTheory.nuggetMatrix (ProbabilityTheory.kernelGram k x x) μ)⁻¹ *ᵥ y := by
  rw [krrDualWeights]

/-- When `k` is positive semidefinite and `μ > 0`, `krrDualWeights k x y μ` is the unique solution
of `(K_{xx} + μ I) w = y`. -/
theorem regGram_mulVec_krrDualWeights {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {n : ℕ}
    (x : Fin n → X) (y : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (ProbabilityTheory.kernelGram k x x + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
      krrDualWeights k x y μ = y := by
  have hpd : (ProbabilityTheory.nuggetMatrix (ProbabilityTheory.kernelGram k x x) μ).PosDef :=
    ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef
      (ProbabilityTheory.posSemidef_kernelGram hk x) hμ
  rw [krrDualWeights_def, ← ProbabilityTheory.nuggetMatrix_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hpd.det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- Uniqueness of solutions to the ridge-regularized Gram system `(K_{xx} + μ I) w = y` when `k`
is positive semidefinite and `μ > 0`. -/
theorem eq_krrDualWeights_of_linsys {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {n : ℕ}
    {x : Fin n → X} {y w : Fin n → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hw : (ProbabilityTheory.kernelGram k x x + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w = y) :
    w = krrDualWeights k x y μ := by
  have hpd : (ProbabilityTheory.nuggetMatrix (ProbabilityTheory.kernelGram k x x) μ).PosDef :=
    ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef
      (ProbabilityTheory.posSemidef_kernelGram hk x) hμ
  rw [← ProbabilityTheory.nuggetMatrix_def] at hw
  rw [krrDualWeights_def, ← hw, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hpd.det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- **Kimeldorf–Wahba finite-dimensional representer equivalence for kernel ridge regression.**
For any real scalar RKHS `H` with reproducing kernel `k`, sample size `n > 0`, inputs
`x : Fin n → X`, targets `y : Fin n → ℝ`, and ridge parameter `μ > 0`:
an element `f : H` globally minimizes the half-scaled KRR objective
`PaperLib.RKHS.halfKrrObjective H x y μ` if and only if `f = RKHS.krrEstimator H x y (μ / n)`, and
if and only if there exists a (necessarily unique) weight vector `w : Fin n → ℝ` satisfying both
`f = ∑ j, w j • RKHS.kerFun H (x j) 1` and `(K_{xx} + μ I) w = y`. -/
theorem representerTheorem_krr_equiv {k : X → X → ℝ}
    (hk : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (y : Fin n → ℝ) {μ : ℝ} (hμ : 0 < μ) (f : H) :
    (IsMinOn (PaperLib.RKHS.halfKrrObjective H x y μ) Set.univ f ↔
        f = RKHS.krrEstimator H x y (div_pos hμ (Nat.cast_pos.mpr hn))) ∧
      (IsMinOn (PaperLib.RKHS.halfKrrObjective H x y μ) Set.univ f ↔
        ∃! w : Fin n → ℝ,
          f = ∑ j : Fin n, w j • RKHS.kerFun H (x j) 1 ∧
            (ProbabilityTheory.kernelGram k x x +
              μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w = y) := by
  have hpsd : Matrix.PosSemidef k := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk).1
  have hsc : RKHS.IsScalarIdKernel H k := isScalarIdKernel_of_scalar_kernel_eq hk
  have hmin_iff := PaperLib.RKHS.isMinOn_halfKrrObjective_iff_eq_krrEstimator H hn x y hμ f
  refine ⟨hmin_iff, ?_⟩
  rw [hmin_iff]
  constructor
  · intro hf
    let wStar := krrDualWeights k x y μ
    have hw_sys :
        (ProbabilityTheory.kernelGram k x x +
          μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ wStar = y :=
      regGram_mulVec_krrDualWeights hpsd x y hμ
    have hw_rep :
        (∑ j : Fin n, RKHS.kerFun H (x j) (wStar j)) =
          RKHS.krrEstimator H x y (div_pos hμ (Nat.cast_pos.mpr hn)) :=
      PaperLib.Matrix.primalKrrObjective_representer_krrEstimator hsc hn x y hμ hw_sys
    have hker_smul :
        ∀ j : Fin n, wStar j • RKHS.kerFun H (x j) 1 = RKHS.kerFun H (x j) (wStar j) :=
      fun j ↦ by simpa using ((RKHS.kerFun H (x j)).map_smul (wStar j) 1).symm
    refine ⟨wStar, ⟨?_, hw_sys⟩, ?_⟩
    · rw [hf, ← hw_rep]
      exact Finset.sum_congr rfl fun j _ ↦ (hker_smul j).symm
    · rintro w ⟨_, hws⟩
      exact eq_krrDualWeights_of_linsys hpsd hμ hws
  · rintro ⟨w, ⟨hfw, hws⟩, _⟩
    have hw_rep :
        (∑ j : Fin n, RKHS.kerFun H (x j) (w j)) =
          RKHS.krrEstimator H x y (div_pos hμ (Nat.cast_pos.mpr hn)) :=
      PaperLib.Matrix.primalKrrObjective_representer_krrEstimator hsc hn x y hμ hws
    rw [hfw, ← hw_rep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa using ((RKHS.kerFun H (x j)).map_smul (w j) 1).symm

/-- Explicit dual-weight expansion of `RKHS.krrEstimator` at noise-matched regularization
`σ ^ 2 / n` (`σ ≠ 0`, `n > 0`):
`RKHS.krrEstimator H x y (σ ^ 2 / n) = ∑ j, ((regKernelGram k x σ)⁻¹ *ᵥ y) j • kerFun H (x j) 1`. -/
theorem krrEstimator_eq_sum_gpDualWeights {k : X → X → ℝ}
    (hk : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (y : Fin n → ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    RKHS.krrEstimator H x y (div_pos (sq_pos_of_ne_zero hσ) (Nat.cast_pos.mpr hn)) =
      ∑ j : Fin n,
        ((ProbabilityTheory.regKernelGram k x σ)⁻¹ *ᵥ y) j • RKHS.kerFun H (x j) 1 := by
  have hpsd : Matrix.PosSemidef k := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk).1
  have hsc : RKHS.IsScalarIdKernel H k := isScalarIdKernel_of_scalar_kernel_eq hk
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hw_sys :
      (ProbabilityTheory.kernelGram k x x + (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        ((ProbabilityTheory.regKernelGram k x σ)⁻¹ *ᵥ y) = y := by
    simpa [ProbabilityTheory.regKernelGram_def, ProbabilityTheory.nuggetMatrix_def,
      krrDualWeights_def] using regGram_mulVec_krrDualWeights hpsd x y hσ2
  have hw_rep := PaperLib.Matrix.primalKrrObjective_representer_krrEstimator hsc hn x y hσ2 hw_sys
  rw [← hw_rep]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simpa using (RKHS.kerFun H (x j)).map_smul (((ProbabilityTheory.regKernelGram k x σ)⁻¹ *ᵥ y) j) 1

/-- **Exact KRR–Gaussian-process posterior mean bridge**: for every real scalar RKHS `H` with
reproducing kernel `k`, sample size `n > 0`, design `x : Fin n → X`, observations `y : Fin n → ℝ`,
and noise level `σ ≠ 0`, pointwise evaluation of the KRR estimator at regularization `σ ^ 2 / n`
equals the Gaussian-process posterior predictive mean `ProbabilityTheory.gpRegMean k x σ y z`. -/
theorem krrEstimator_apply_eq_gpRegMean {k : X → X → ℝ}
    (hk : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (y : Fin n → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (z : X) :
    RKHS.krrEstimator H x y (div_pos (sq_pos_of_ne_zero hσ) (Nat.cast_pos.mpr hn)) z =
      ProbabilityTheory.gpRegMean k x σ y z := by
  have hpsd : Matrix.PosSemidef k := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk).1
  have hsymm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using hpsd.isHermitian.apply b a
  rw [krrEstimator_eq_sum_gpDualWeights hk hn x y hσ]
  have heval : (∑ j : Fin n,
      ((ProbabilityTheory.regKernelGram k x σ)⁻¹ *ᵥ y) j • RKHS.kerFun H (x j) 1) z =
      ∑ j : Fin n,
        ((ProbabilityTheory.regKernelGram k x σ)⁻¹ *ᵥ y) j * RKHS.kerFun H (x j) 1 z := by
    simp only [← RKHS.eval_apply, map_sum, map_smul, smul_eq_mul]
  rw [heval, ProbabilityTheory.gpRegMean_def, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RKHS.kerFun_apply, hk z (x j), ProbabilityTheory.kernelVec_apply, hsymm z (x j), mul_comm]

end RepresenterBridge

/-! ### 6. Non-vacuity and sharpness examples on two-point and Euclidean domains -/

section NonVacuityExamples

/-- Non-vacuity example on `Fin 2`: Kronecker identity kernel `K = 1` satisfies
`ProbabilityTheory.IsCovarianceKernel`, generates a complete real scalar Aronszajn RKHS with unit
evaluation norm `‖RKHS.eval H i‖ = 1`, and its ridge estimator on `x = id`, `y = ![2, -2]`,
`σ = 1` coincides pointwise with `ProbabilityTheory.gpRegMean` at `(1, -1)`. -/
private theorem aronszajn_gp_krr_finTwo_nonvacuity :
    let K : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    ProbabilityTheory.IsCovarianceKernel K ∧
      (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ),
        (∀ i j : Fin 2, RKHS.kernel H i j 1 = K i j) ∧
        (∀ i : Fin 2, ‖RKHS.eval H i‖ = 1) ∧
        RKHS.krrEstimator H id ![2, -2] (by norm_num : (0 : ℝ) < 1 ^ 2 / 2) 0 =
          ProbabilityTheory.gpRegMean K id 1 ![2, -2] 0 ∧
        ProbabilityTheory.gpRegMean K id 1 ![2, -2] 0 = 1) := by
  intro K
  have hK_eq : K = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp [K, Matrix.one_apply]
  have hpsd : Matrix.PosSemidef K := by
    rw [hK_eq]
    exact Matrix.PosSemidef.one
  have hcov : ProbabilityTheory.IsCovarianceKernel K :=
    (isCovarianceKernel_iff_posSemidef K).mpr hpsd
  refine ⟨hcov, ?_⟩
  obtain ⟨H, hN, hIP, hC, hR, _, hker, _⟩ := gpKernel_to_aronszajnRKHS hcov
  refine ⟨H, hN, hIP, hC, hR, hker, ?_, ?_, ?_⟩
  · intro i
    rw [(reproducingProperty_eval_norm_eq hker i).2]
    simp [K]
  · exact krrEstimator_apply_eq_gpRegMean hker (by decide : 0 < 2) id ![2, -2] one_ne_zero 0
  · have hreg : ProbabilityTheory.regKernelGram K id 1 =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ProbabilityTheory.regKernelGram_apply, K]
      all_goals norm_num
    have hmul : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
    have hinv : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      Matrix.inv_eq_right_inv hmul
    rw [ProbabilityTheory.gpRegMean_def, hreg, hinv]
    simp [ProbabilityTheory.kernelVec_apply, K, Fin.sum_univ_two, dotProduct, Matrix.mulVec]

/-- Sharpness example on `Fin 2`: the symmetric hollow off-diagonal kernel
`K(i, j) = if i = j then 0 else 1` is symmetric (`K i j = K j i`) yet fails both
`ProbabilityTheory.IsCovarianceKernel K` and `Matrix.PosSemidef K`. -/
theorem not_isCovarianceKernel_indefinite_finTwo :
    let K : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    (∀ i j : Fin 2, K i j = K j i) ∧
      ¬ ProbabilityTheory.IsCovarianceKernel K ∧
      ¬ Matrix.PosSemidef K := by
  intro K
  have hsymm : ∀ i j : Fin 2, K i j = K j i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hnot_cov : ¬ ProbabilityTheory.IsCovarianceKernel K := by
    intro hcov
    have hbound := hcov.sq_le_mul_diag 0 1
    simp [K] at hbound
    linarith
  have hnot_psd : ¬ Matrix.PosSemidef K := by
    rwa [← isCovarianceKernel_iff_posSemidef]
  exact ⟨hsymm, hnot_cov, hnot_psd⟩

end NonVacuityExamples

end PaperLib.RKHS.RKHSInterop
