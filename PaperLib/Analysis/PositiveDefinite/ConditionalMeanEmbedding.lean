module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Defs
public import PaperLib.Analysis.OperatorIdeal.OperatorPowers
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding

/-!
# Conditional Mean Embeddings and Kernel Covariance Operators in RKHS

This module develops conditional mean embeddings (CMEs), bounded and linear CME operator
predicates, population and empirical uncentered kernel covariance and cross-covariance operators,
and Tikhonov-regularized population and empirical CME operators on real reproducing kernel Hilbert
spaces (`RKHS ℝ H_K X ℝ` and `RKHS ℝ H_L Y ℝ`). All results are proved under standard Lean axioms.

## Main declarations

* Conditional mean embedding vector and operator predicates:
  `RKHS.condMeanEmbedding`, `RKHS.condMeanEmbedding_def`, `RKHS.inner_condMeanEmbedding`,
  `RKHS.norm_condMeanEmbedding_le`, `RKHS.IsCondMeanEmbeddingOp`,
  `RKHS.isCondMeanEmbeddingOp_def`, `RKHS.isCondMeanEmbeddingOp_iff`,
  `RKHS.IsCondMeanEmbeddingOp.apply_featureMap`,
  `RKHS.IsCondMeanEmbeddingOp.inner_apply_featureMap`,
  `RKHS.IsCondMeanEmbeddingOp.unique`, `RKHS.IsCondMeanEmbeddingLinearMap`,
  `RKHS.isCondMeanEmbeddingLinearMap_def`, `RKHS.isCondMeanEmbeddingLinearMap_iff`,
  `RKHS.isCondMeanEmbeddingOp_iff_toLinearMap`.
* Population kernel covariance and cross-covariance operators:
  `RKHS.kernelCovOp`, `RKHS.kernelCovOp_def`, `RKHS.kernelCovOp_isPositive`,
  `RKHS.inner_kernelCovOp_apply`, `RKHS.kernelCovOp_add_smul_isUnit`,
  `RKHS.kernelCrossCovOp`, `RKHS.kernelCrossCovOp_def`, `RKHS.inner_kernelCrossCovOp_apply`.
* Empirical kernel covariance and cross-covariance operators:
  `RKHS.empiricalKernelCovOp`, `RKHS.empiricalKernelCovOp_def`,
  `RKHS.empiricalKernelCovOp_apply`, `RKHS.inner_empiricalKernelCovOp_apply`,
  `RKHS.empiricalKernelCovOp_isPositive`, `RKHS.empiricalKernelCovOp_add_smul_isUnit`,
  `RKHS.empiricalKernelCrossCovOp`, `RKHS.empiricalKernelCrossCovOp_def`,
  `RKHS.empiricalKernelCrossCovOp_apply`, `RKHS.inner_empiricalKernelCrossCovOp_apply`.
* Regularized population and empirical CME operators and decomposition identities:
  `RKHS.regCondMeanEmbeddingOp`, `RKHS.regCondMeanEmbeddingOp_def`,
  `RKHS.regCondMeanEmbeddingOp_apply`, `RKHS.regCondMeanEmbedding`,
  `RKHS.regCondMeanEmbedding_def`, `RKHS.empCondMeanEmbeddingOp`,
  `RKHS.empCondMeanEmbeddingOp_def`, `RKHS.empCondMeanEmbeddingOp_apply`,
  `RKHS.empCondMeanEmbedding`, `RKHS.empCondMeanEmbedding_def`,
  `RKHS.regCondMeanEmbeddingOp_comp_covOp_add_smul`,
  `RKHS.empCrossCovOp_sub_regCME_comp_empCovOp_add_smul`,
  `RKHS.empCondMeanEmbeddingOp_sub_regCondMeanEmbeddingOp`.
* Non-vacuity witness: `RKHS.exists_condMeanEmbedding_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace RKHS

private lemma isPositive_rankOne_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : (InnerProductSpace.rankOne ℝ u u).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪InnerProductSpace.rankOne ℝ u u x, y⟫_ℝ = ⟪x, InnerProductSpace.rankOne ℝ u u y⟫_ℝ
    simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [real_inner_comm x u, mul_comm]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      InnerProductSpace.rankOne_apply, inner_smul_left, RCLike.conj_to_real]
    exact mul_self_nonneg ⟪u, x⟫_ℝ

/-! ### Section 1: Conditional Mean Embedding Vector and Operator Predicates -/

section CondMeanEmbedding

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (H_L : Type*) [NormedAddCommGroup H_L] [InnerProductSpace ℝ H_L] [CompleteSpace H_L]
  [RKHS ℝ H_L Y ℝ]

/-- The conditional mean embedding vector `μ_{Y | X = x} = ∫ y, featureMap H_L y ∂(κ x)`
associated with a kernel `κ : Kernel X Y` at `x : X`. -/
def condMeanEmbedding (κ : ProbabilityTheory.Kernel X Y) (x : X) : H_L :=
  RKHS.meanEmbedding H_L (κ x)

/-- Definitional equation for `RKHS.condMeanEmbedding`. -/
theorem condMeanEmbedding_def (κ : ProbabilityTheory.Kernel X Y) (x : X) :
    condMeanEmbedding H_L κ x = RKHS.meanEmbedding H_L (κ x) := by
  unfold condMeanEmbedding
  rfl

/-- Norm bound for the conditional mean embedding vector via Bochner's inequality. -/
theorem norm_condMeanEmbedding_le (κ : ProbabilityTheory.Kernel X Y) (x : X) :
    ‖condMeanEmbedding H_L κ x‖ ≤ ∫ y, ‖featureMap H_L y‖ ∂(κ x) := by
  rw [condMeanEmbedding_def, meanEmbedding_def]
  exact norm_integral_le_integral_norm _

variable {H_L}

/-- Reproducing conditional expectation formula:
`⟪g, condMeanEmbedding H_L κ x⟫_ℝ = ∫ y, g y ∂(κ x)` whenever `featureMap H_L` is integrable with
respect to `κ x`. -/
theorem inner_condMeanEmbedding (g : H_L) (κ : ProbabilityTheory.Kernel X Y) (x : X)
    (hInt : Integrable (featureMap H_L) (κ x)) :
    ⟪g, condMeanEmbedding H_L κ x⟫_ℝ = ∫ y, g y ∂(κ x) :=
  inner_meanEmbedding g hInt

end CondMeanEmbedding

section CondMeanEmbeddingOp

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (H_K : Type*) [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ]
variable (H_L : Type*) [NormedAddCommGroup H_L] [InnerProductSpace ℝ H_L] [CompleteSpace H_L]
  [RKHS ℝ H_L Y ℝ]

/-- Predicate asserting that a bounded linear operator `T : H_K →L[ℝ] H_L` is a conditional mean
embedding operator for `κ : Kernel X Y`, i.e., `T (featureMap H_K x) = condMeanEmbedding H_L κ x`
for every `x : X`. -/
def IsCondMeanEmbeddingOp (κ : ProbabilityTheory.Kernel X Y) (T : H_K →L[ℝ] H_L) : Prop :=
  ∀ x : X, T (featureMap H_K x) = condMeanEmbedding H_L κ x

/-- Predicate asserting that a (possibly unbounded) linear map `T : H_K →ₗ[ℝ] H_L` satisfies the
conditional mean embedding identity `T (featureMap H_K x) = condMeanEmbedding H_L κ x` for every
`x : X`. -/
def IsCondMeanEmbeddingLinearMap (κ : ProbabilityTheory.Kernel X Y) (T : H_K →ₗ[ℝ] H_L) : Prop :=
  ∀ x : X, T (featureMap H_K x) = condMeanEmbedding H_L κ x

variable {H_K H_L}

/-- Definitional equation for `RKHS.IsCondMeanEmbeddingOp`. -/
theorem isCondMeanEmbeddingOp_def (κ : ProbabilityTheory.Kernel X Y) (T : H_K →L[ℝ] H_L) :
    IsCondMeanEmbeddingOp H_K H_L κ T =
      (∀ x : X, T (featureMap H_K x) = condMeanEmbedding H_L κ x) := by
  unfold IsCondMeanEmbeddingOp
  rfl

/-- Characterization of `RKHS.IsCondMeanEmbeddingOp`. -/
@[simp]
theorem isCondMeanEmbeddingOp_iff (κ : ProbabilityTheory.Kernel X Y) (T : H_K →L[ℝ] H_L) :
    IsCondMeanEmbeddingOp H_K H_L κ T ↔
      ∀ x : X, T (featureMap H_K x) = condMeanEmbedding H_L κ x := by
  rw [isCondMeanEmbeddingOp_def]

/-- Action of a bounded CME operator on canonical feature vectors. -/
theorem IsCondMeanEmbeddingOp.apply_featureMap {κ : ProbabilityTheory.Kernel X Y}
    {T : H_K →L[ℝ] H_L} (hT : IsCondMeanEmbeddingOp H_K H_L κ T) (x : X) :
    T (featureMap H_K x) = condMeanEmbedding H_L κ x :=
  (isCondMeanEmbeddingOp_iff κ T).mp hT x

/-- Reproducing conditional expectation identity for a bounded CME operator. -/
theorem IsCondMeanEmbeddingOp.inner_apply_featureMap {κ : ProbabilityTheory.Kernel X Y}
    {T : H_K →L[ℝ] H_L} (hT : IsCondMeanEmbeddingOp H_K H_L κ T) (g : H_L) (x : X)
    (hInt : Integrable (featureMap H_L) (κ x)) :
    ⟪g, T (featureMap H_K x)⟫_ℝ = ∫ y, g y ∂(κ x) := by
  rw [hT.apply_featureMap x]
  exact inner_condMeanEmbedding g κ x hInt

/-- Uniqueness of bounded conditional mean embedding operators: two continuous linear operators
satisfying `IsCondMeanEmbeddingOp` coincide on all of `H_K` by density of the kernel span. -/
theorem IsCondMeanEmbeddingOp.unique {κ : ProbabilityTheory.Kernel X Y}
    {T₁ T₂ : H_K →L[ℝ] H_L} (h₁ : IsCondMeanEmbeddingOp H_K H_L κ T₁)
    (h₂ : IsCondMeanEmbeddingOp H_K H_L κ T₂) : T₁ = T₂ := by
  have hker : ∀ x : X, ∀ v : ℝ, T₁ (RKHS.kerFun H_K x v) = T₂ (RKHS.kerFun H_K x v) := by
    intro x v
    have hsmul : RKHS.kerFun H_K x v = v • featureMap H_K x := by
      rw [featureMap_def, ← map_smul, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, h₁.apply_featureMap x, h₂.apply_featureMap x]
  have hsub : Submodule.span ℝ {RKHS.kerFun H_K x v | (x : X) (v : ℝ)} ≤
      LinearMap.eqLocus T₁.toLinearMap T₂.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, v, rfl⟩
    exact hker x v
  have hclosed : IsClosed (LinearMap.eqLocus T₁.toLinearMap T₂.toLinearMap : Set H_K) :=
    isClosed_eq T₁.continuous T₂.continuous
  have hcl :
      (Submodule.span ℝ {RKHS.kerFun H_K x v | (x : X) (v : ℝ)}).topologicalClosure ≤
        LinearMap.eqLocus T₁.toLinearMap T₂.toLinearMap :=
    Submodule.topologicalClosure_minimal _ hsub hclosed
  rw [RKHS.kerFun_dense H_K] at hcl
  exact ContinuousLinearMap.ext fun f ↦ hcl (Submodule.mem_top (x := f))

/-- Definitional equation for `RKHS.IsCondMeanEmbeddingLinearMap`. -/
theorem isCondMeanEmbeddingLinearMap_def (κ : ProbabilityTheory.Kernel X Y) (T : H_K →ₗ[ℝ] H_L) :
    IsCondMeanEmbeddingLinearMap H_K H_L κ T =
      (∀ x : X, T (featureMap H_K x) = condMeanEmbedding H_L κ x) := by
  unfold IsCondMeanEmbeddingLinearMap
  rfl

/-- Characterization of `RKHS.IsCondMeanEmbeddingLinearMap`. -/
@[simp]
theorem isCondMeanEmbeddingLinearMap_iff (κ : ProbabilityTheory.Kernel X Y) (T : H_K →ₗ[ℝ] H_L) :
    IsCondMeanEmbeddingLinearMap H_K H_L κ T ↔
      ∀ x : X, T (featureMap H_K x) = condMeanEmbedding H_L κ x := by
  rw [isCondMeanEmbeddingLinearMap_def]

/-- A continuous linear operator satisfies `IsCondMeanEmbeddingOp` if and only if its underlying
linear map satisfies `IsCondMeanEmbeddingLinearMap`. -/
theorem isCondMeanEmbeddingOp_iff_toLinearMap (κ : ProbabilityTheory.Kernel X Y)
    (T : H_K →L[ℝ] H_L) :
    IsCondMeanEmbeddingOp H_K H_L κ T ↔ IsCondMeanEmbeddingLinearMap H_K H_L κ T.toLinearMap := by
  rw [isCondMeanEmbeddingOp_iff, isCondMeanEmbeddingLinearMap_iff]
  rfl

end CondMeanEmbeddingOp

/-! ### Section 2: Uncentered Population Kernel Covariance and Cross-Covariance Operators -/

section KernelCovOp

variable {X : Type*} [MeasurableSpace X]
variable (H_K : Type*) [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ]

/-- Uncentered population kernel covariance operator
`C_X = ∫ x, rankOne ℝ (featureMap H_K x) (featureMap H_K x) ∂ν`. -/
def kernelCovOp (ν : Measure X) : H_K →L[ℝ] H_K :=
  ∫ x, InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x) ∂ν

/-- Definitional equation for `RKHS.kernelCovOp`. -/
theorem kernelCovOp_def (ν : Measure X) :
    kernelCovOp H_K ν =
      ∫ x, InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x) ∂ν := by
  unfold kernelCovOp
  rfl

variable {H_K}

/-- The uncentered population kernel covariance operator is positive whenever the rank-one
integrand is Bochner integrable. -/
theorem kernelCovOp_isPositive {ν : Measure X}
    (hInt : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ν) :
    (kernelCovOp H_K ν).IsPositive := by
  rw [kernelCovOp_def]
  exact ContinuousLinearMap.isPositive_integral_of_ae hInt
    (Filter.Eventually.of_forall fun x ↦ isPositive_rankOne_self (featureMap H_K x))

/-- Bilinear form identity for the uncentered population kernel covariance operator:
`⟪f, kernelCovOp H_K ν g⟫_ℝ = ∫ x, f x * g x ∂ν`. -/
theorem inner_kernelCovOp_apply {ν : Measure X}
    (hInt : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ν)
    (f g : H_K) :
    ⟪f, kernelCovOp H_K ν g⟫_ℝ = ∫ x, f x * g x ∂ν := by
  rw [kernelCovOp_def]
  let L : (H_K →L[ℝ] H_K) →L[ℝ] ℝ := (innerSL ℝ f).comp (ContinuousLinearMap.apply ℝ H_K g)
  have hL : L (∫ x, InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x) ∂ν) =
      ∫ x, L (InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ∂ν :=
    (L.integral_comp_comm hInt).symm
  simpa only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
    featureMap_inner, inner_featureMap, mul_comm] using hL

/-- For every `lam > 0`, the shifted population kernel covariance operator
`kernelCovOp H_K ν + lam • id` is invertible under Bochner integrability. -/
theorem kernelCovOp_add_smul_isUnit {ν : Measure X}
    (hInt : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H_K x) (featureMap H_K x)) ν)
    {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (kernelCovOp H_K ν + lam • ContinuousLinearMap.id ℝ H_K) :=
  ContinuousLinearMap.isUnit_add_smul_id_of_isPositive (kernelCovOp_isPositive hInt) hlam

end KernelCovOp

section KernelCrossCovOp

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (H_K : Type*) [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ]
variable (H_L : Type*) [NormedAddCommGroup H_L] [InnerProductSpace ℝ H_L] [CompleteSpace H_L]
  [RKHS ℝ H_L Y ℝ]

/-- Uncentered population kernel cross-covariance operator
`C_{YX} = ∫ p, rankOne ℝ (featureMap H_L p.2) (featureMap H_K p.1) ∂P`. -/
def kernelCrossCovOp (P : Measure (X × Y)) : H_K →L[ℝ] H_L :=
  ∫ p, InnerProductSpace.rankOne ℝ (featureMap H_L p.2) (featureMap H_K p.1) ∂P

/-- Definitional equation for `RKHS.kernelCrossCovOp`. -/
theorem kernelCrossCovOp_def (P : Measure (X × Y)) :
    kernelCrossCovOp H_K H_L P =
      ∫ p, InnerProductSpace.rankOne ℝ (featureMap H_L p.2) (featureMap H_K p.1) ∂P := by
  unfold kernelCrossCovOp
  rfl

variable {H_K H_L}

/-- Bilinear form identity for the uncentered population kernel cross-covariance operator:
`⟪g, kernelCrossCovOp H_K H_L P f⟫_ℝ = ∫ p, f p.1 * g p.2 ∂P`. -/
theorem inner_kernelCrossCovOp_apply {P : Measure (X × Y)}
    (hInt : Integrable
      (fun p : X × Y ↦ InnerProductSpace.rankOne ℝ (featureMap H_L p.2) (featureMap H_K p.1)) P)
    (f : H_K) (g : H_L) :
    ⟪g, kernelCrossCovOp H_K H_L P f⟫_ℝ = ∫ p, f p.1 * g p.2 ∂P := by
  rw [kernelCrossCovOp_def]
  let L : (H_K →L[ℝ] H_L) →L[ℝ] ℝ := (innerSL ℝ g).comp (ContinuousLinearMap.apply ℝ H_L f)
  have hL : L (∫ p, InnerProductSpace.rankOne ℝ (featureMap H_L p.2) (featureMap H_K p.1) ∂P) =
      ∫ p, L (InnerProductSpace.rankOne ℝ (featureMap H_L p.2) (featureMap H_K p.1)) ∂P :=
    (L.integral_comp_comm hInt).symm
  simpa only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.apply_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
    featureMap_inner, inner_featureMap] using hL

end KernelCrossCovOp

/-! ### Section 3: Empirical Kernel Covariance and Cross-Covariance Operators -/

section EmpiricalKernelCovOp

variable {X : Type*}
variable (H_K : Type*) [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ]

/-- Empirical uncentered kernel covariance operator for a sample `x : Fin n → X`. -/
def empiricalKernelCovOp {n : ℕ} (x : Fin n → X) : H_K →L[ℝ] H_K :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    InnerProductSpace.rankOne ℝ (featureMap H_K (x i)) (featureMap H_K (x i))

/-- Definitional equation for `RKHS.empiricalKernelCovOp`. -/
theorem empiricalKernelCovOp_def {n : ℕ} (x : Fin n → X) :
    empiricalKernelCovOp H_K x =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        InnerProductSpace.rankOne ℝ (featureMap H_K (x i)) (featureMap H_K (x i)) := by
  unfold empiricalKernelCovOp
  rfl

/-- The empirical uncentered kernel covariance operator is positive for every sample size `n`. -/
theorem empiricalKernelCovOp_isPositive {n : ℕ} (x : Fin n → X) :
    (empiricalKernelCovOp H_K x).IsPositive := by
  rw [empiricalKernelCovOp_def]
  have hzero : (0 : H_K →L[ℝ] H_K).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp le_rfl
  have hsum :
      (∑ i : Fin n,
        InnerProductSpace.rankOne ℝ (featureMap H_K (x i)) (featureMap H_K (x i))).IsPositive := by
    refine Finset.sum_induction _ (fun A : H_K →L[ℝ] H_K ↦ A.IsPositive)
      (fun A B hA hB ↦ hA.add hB) hzero fun i _ ↦
        isPositive_rankOne_self (featureMap H_K (x i))
  exact hsum.smul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- For every `lam > 0`, the shifted empirical kernel covariance operator
`empiricalKernelCovOp H_K x + lam • id` is invertible. -/
theorem empiricalKernelCovOp_add_smul_isUnit {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (empiricalKernelCovOp H_K x + lam • ContinuousLinearMap.id ℝ H_K) :=
  ContinuousLinearMap.isUnit_add_smul_id_of_isPositive (empiricalKernelCovOp_isPositive H_K x) hlam

variable {H_K}

/-- Pointwise evaluation of `RKHS.empiricalKernelCovOp`. -/
@[simp]
theorem empiricalKernelCovOp_apply {n : ℕ} (x : Fin n → X) (f : H_K) :
    empiricalKernelCovOp H_K x f =
      (n : ℝ)⁻¹ • ∑ i : Fin n, f (x i) • featureMap H_K (x i) := by
  rw [empiricalKernelCovOp_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, InnerProductSpace.rankOne_apply, featureMap_inner]

/-- Bilinear form identity for `RKHS.empiricalKernelCovOp`. -/
theorem inner_empiricalKernelCovOp_apply {n : ℕ} (x : Fin n → X) (f g : H_K) :
    ⟪f, empiricalKernelCovOp H_K x g⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i) * g (x i) := by
  rw [empiricalKernelCovOp_apply, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, inner_featureMap, mul_comm]

end EmpiricalKernelCovOp

section EmpiricalKernelCrossCovOp

variable {X Y : Type*}
variable (H_K : Type*) [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ]
variable (H_L : Type*) [NormedAddCommGroup H_L] [InnerProductSpace ℝ H_L] [CompleteSpace H_L]
  [RKHS ℝ H_L Y ℝ]

/-- Empirical uncentered kernel cross-covariance operator for a paired sample
`z : Fin n → X × Y`. -/
def empiricalKernelCrossCovOp {n : ℕ} (z : Fin n → X × Y) : H_K →L[ℝ] H_L :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    InnerProductSpace.rankOne ℝ (featureMap H_L (z i).2) (featureMap H_K (z i).1)

/-- Definitional equation for `RKHS.empiricalKernelCrossCovOp`. -/
theorem empiricalKernelCrossCovOp_def {n : ℕ} (z : Fin n → X × Y) :
    empiricalKernelCrossCovOp H_K H_L z =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        InnerProductSpace.rankOne ℝ (featureMap H_L (z i).2) (featureMap H_K (z i).1) := by
  unfold empiricalKernelCrossCovOp
  rfl

/-- Regularized empirical conditional mean embedding operator
`Ê_λ = Ĉ_{YX} ∘ (Ĉ_X + λ I)⁻¹`. -/
def empCondMeanEmbeddingOp {n : ℕ} (z : Fin n → X × Y) (lam : ℝ) : H_K →L[ℝ] H_L :=
  empiricalKernelCrossCovOp H_K H_L z ∘L
    ContinuousLinearMap.posAddSmulInv (empiricalKernelCovOp H_K (Prod.fst ∘ z)) lam

/-- Definitional equation for `RKHS.empCondMeanEmbeddingOp`. -/
theorem empCondMeanEmbeddingOp_def {n : ℕ} (z : Fin n → X × Y) (lam : ℝ) :
    empCondMeanEmbeddingOp H_K H_L z lam =
      empiricalKernelCrossCovOp H_K H_L z ∘L
        ContinuousLinearMap.posAddSmulInv (empiricalKernelCovOp H_K (Prod.fst ∘ z)) lam := by
  unfold empCondMeanEmbeddingOp
  rfl

/-- Regularized empirical conditional mean embedding vector at `x : X`. -/
def empCondMeanEmbedding {n : ℕ} (z : Fin n → X × Y) (lam : ℝ) (x : X) : H_L :=
  empCondMeanEmbeddingOp H_K H_L z lam (featureMap H_K x)

/-- Definitional equation for `RKHS.empCondMeanEmbedding`. -/
theorem empCondMeanEmbedding_def {n : ℕ} (z : Fin n → X × Y) (lam : ℝ) (x : X) :
    empCondMeanEmbedding H_K H_L z lam x =
      empCondMeanEmbeddingOp H_K H_L z lam (featureMap H_K x) := by
  unfold empCondMeanEmbedding
  rfl

variable {H_K H_L}

/-- Pointwise evaluation of `RKHS.empiricalKernelCrossCovOp`. -/
@[simp]
theorem empiricalKernelCrossCovOp_apply {n : ℕ} (z : Fin n → X × Y) (f : H_K) :
    empiricalKernelCrossCovOp H_K H_L z f =
      (n : ℝ)⁻¹ • ∑ i : Fin n, f (z i).1 • featureMap H_L (z i).2 := by
  rw [empiricalKernelCrossCovOp_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, InnerProductSpace.rankOne_apply, featureMap_inner]

/-- Bilinear form identity for `RKHS.empiricalKernelCrossCovOp`. -/
theorem inner_empiricalKernelCrossCovOp_apply {n : ℕ} (z : Fin n → X × Y) (f : H_K) (g : H_L) :
    ⟪g, empiricalKernelCrossCovOp H_K H_L z f⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (z i).1 * g (z i).2 := by
  rw [empiricalKernelCrossCovOp_apply, inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, inner_featureMap]

/-- Pointwise evaluation of `RKHS.empCondMeanEmbeddingOp`. -/
@[simp]
theorem empCondMeanEmbeddingOp_apply {n : ℕ} (z : Fin n → X × Y) (lam : ℝ) (f : H_K) :
    empCondMeanEmbeddingOp H_K H_L z lam f =
      empiricalKernelCrossCovOp H_K H_L z
        (ContinuousLinearMap.posAddSmulInv (empiricalKernelCovOp H_K (Prod.fst ∘ z)) lam f) := by
  rw [empCondMeanEmbeddingOp_def, ContinuousLinearMap.comp_apply]

end EmpiricalKernelCrossCovOp

/-! ### Section 4: Regularized Population CME Operator and Decomposition Identities -/

section RegularizedCME

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (H_K : Type*) [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K]
  [RKHS ℝ H_K X ℝ]
variable (H_L : Type*) [NormedAddCommGroup H_L] [InnerProductSpace ℝ H_L] [CompleteSpace H_L]
  [RKHS ℝ H_L Y ℝ]

/-- Regularized population conditional mean embedding operator
`E_λ = C_{YX} ∘ (C_X + λ I)⁻¹`. -/
def regCondMeanEmbeddingOp (P : Measure (X × Y)) (ν : Measure X) (lam : ℝ) : H_K →L[ℝ] H_L :=
  kernelCrossCovOp H_K H_L P ∘L ContinuousLinearMap.posAddSmulInv (kernelCovOp H_K ν) lam

/-- Definitional equation for `RKHS.regCondMeanEmbeddingOp`. -/
theorem regCondMeanEmbeddingOp_def (P : Measure (X × Y)) (ν : Measure X) (lam : ℝ) :
    regCondMeanEmbeddingOp H_K H_L P ν lam =
      kernelCrossCovOp H_K H_L P ∘L
        ContinuousLinearMap.posAddSmulInv (kernelCovOp H_K ν) lam := by
  unfold regCondMeanEmbeddingOp
  rfl

/-- Regularized population conditional mean embedding vector at `x : X`. -/
def regCondMeanEmbedding (P : Measure (X × Y)) (ν : Measure X) (lam : ℝ) (x : X) : H_L :=
  regCondMeanEmbeddingOp H_K H_L P ν lam (featureMap H_K x)

/-- Definitional equation for `RKHS.regCondMeanEmbedding`. -/
theorem regCondMeanEmbedding_def (P : Measure (X × Y)) (ν : Measure X) (lam : ℝ) (x : X) :
    regCondMeanEmbedding H_K H_L P ν lam x =
      regCondMeanEmbeddingOp H_K H_L P ν lam (featureMap H_K x) := by
  unfold regCondMeanEmbedding
  rfl

/-- Right-cancellation identity: `E_λ ∘ (C_X + λ I) = C_{YX}` whenever `C_X ≥ 0` and `λ > 0`. -/
theorem regCondMeanEmbeddingOp_comp_covOp_add_smul (P : Measure (X × Y)) (ν : Measure X)
    {lam : ℝ} (hlam : 0 < lam) (hPos : (kernelCovOp H_K ν).IsPositive) :
    regCondMeanEmbeddingOp H_K H_L P ν lam ∘L
        (kernelCovOp H_K ν + lam • ContinuousLinearMap.id ℝ H_K) =
      kernelCrossCovOp H_K H_L P := by
  rw [regCondMeanEmbeddingOp_def, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.posAddSmulInv_comp_self hPos hlam, ContinuousLinearMap.comp_id]

/-- Centered residual decomposition for the empirical-versus-regularized CME operator difference:
`Ĉ_{YX} - E_λ (Ĉ_X + λ I) = (Ĉ_{YX} - E_λ Ĉ_X) - (C_{YX} - E_λ C_X)`. -/
theorem empCrossCovOp_sub_regCME_comp_empCovOp_add_smul (P : Measure (X × Y)) (ν : Measure X)
    {n : ℕ} (z : Fin n → X × Y) {lam : ℝ} (hlam : 0 < lam)
    (hPos : (kernelCovOp H_K ν).IsPositive) :
    empiricalKernelCrossCovOp H_K H_L z -
        regCondMeanEmbeddingOp H_K H_L P ν lam ∘L
          (empiricalKernelCovOp H_K (Prod.fst ∘ z) + lam • ContinuousLinearMap.id ℝ H_K) =
      (empiricalKernelCrossCovOp H_K H_L z -
        regCondMeanEmbeddingOp H_K H_L P ν lam ∘L empiricalKernelCovOp H_K (Prod.fst ∘ z)) -
      (kernelCrossCovOp H_K H_L P -
        regCondMeanEmbeddingOp H_K H_L P ν lam ∘L kernelCovOp H_K ν) := by
  have hcancel := regCondMeanEmbeddingOp_comp_covOp_add_smul H_K H_L P ν hlam hPos
  have hpop :
      kernelCrossCovOp H_K H_L P -
          regCondMeanEmbeddingOp H_K H_L P ν lam ∘L kernelCovOp H_K ν =
        regCondMeanEmbeddingOp H_K H_L P ν lam ∘L (lam • ContinuousLinearMap.id ℝ H_K) := by
    rw [← hcancel, ContinuousLinearMap.comp_add, add_sub_cancel_left]
  rw [hpop, ContinuousLinearMap.comp_add, sub_add_eq_sub_sub]

/-- Resolvent factorization for the difference between the empirical and population regularized
CME operators: `Ê_λ - E_λ = (Ĉ_{YX} - E_λ (Ĉ_X + λ I)) ∘ (Ĉ_X + λ I)⁻¹`. -/
theorem empCondMeanEmbeddingOp_sub_regCondMeanEmbeddingOp (P : Measure (X × Y)) (ν : Measure X)
    {n : ℕ} (z : Fin n → X × Y) {lam : ℝ} (hlam : 0 < lam) :
    empCondMeanEmbeddingOp H_K H_L z lam - regCondMeanEmbeddingOp H_K H_L P ν lam =
      (empiricalKernelCrossCovOp H_K H_L z -
        regCondMeanEmbeddingOp H_K H_L P ν lam ∘L
          (empiricalKernelCovOp H_K (Prod.fst ∘ z) + lam • ContinuousLinearMap.id ℝ H_K)) ∘L
      ContinuousLinearMap.posAddSmulInv (empiricalKernelCovOp H_K (Prod.fst ∘ z)) lam := by
  have hPosEmp : (empiricalKernelCovOp H_K (Prod.fst ∘ z)).IsPositive :=
    empiricalKernelCovOp_isPositive H_K (Prod.fst ∘ z)
  rw [empCondMeanEmbeddingOp_def, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.self_comp_posAddSmulInv hPosEmp hlam, ContinuousLinearMap.comp_id]

variable {H_K H_L}

/-- Pointwise evaluation of `RKHS.regCondMeanEmbeddingOp`. -/
@[simp]
theorem regCondMeanEmbeddingOp_apply (P : Measure (X × Y)) (ν : Measure X) (lam : ℝ) (f : H_K) :
    regCondMeanEmbeddingOp H_K H_L P ν lam f =
      kernelCrossCovOp H_K H_L P
        (ContinuousLinearMap.posAddSmulInv (kernelCovOp H_K ν) lam f) := by
  rw [regCondMeanEmbeddingOp_def, ContinuousLinearMap.comp_apply]

end RegularizedCME

/-! ### Section 5: Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness on the 2-dimensional RKHS `EuclideanSpace ℝ (Fin 2)` with the
identity Markov kernel on `Fin 2`: distinct feature vectors exist, the identity operator is a
bounded conditional mean embedding operator, and the empirical covariance operator on the full
two-point sample is positive and equals `(1 / 2) • id`. -/
theorem exists_condMeanEmbedding_witness :
    ∃ (_ : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ),
      featureMap (EuclideanSpace ℝ (Fin 2)) 0 ≠ featureMap (EuclideanSpace ℝ (Fin 2)) 1 ∧
      IsCondMeanEmbeddingOp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel (Fin 2) (Fin 2))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      (empiricalKernelCovOp (EuclideanSpace ℝ (Fin 2)) (id : Fin 2 → Fin 2)).IsPositive ∧
      empiricalKernelCovOp (EuclideanSpace ℝ (Fin 2)) (id : Fin 2 → Fin 2) =
        (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let inst : RKHS ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) ℝ :=
    { coeCLM := e.toContinuousLinearMap
      coeCLM_injective := e.injective }
  refine ⟨inst, ?_, ?_, empiricalKernelCovOp_isPositive _ _, ?_⟩
  · intro heq
    have hval := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ↦
      ⟪f, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ) heq
    have h0 : ⟪featureMap (EuclideanSpace ℝ (Fin 2)) 0,
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
      rw [featureMap_inner]
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1
      simp
    have h1 : ⟪featureMap (EuclideanSpace ℝ (Fin 2)) 1,
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 0 := by
      rw [featureMap_inner]
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 0
      simp
    rw [h0, h1] at hval
    norm_num at hval
  · intro x
    rw [ContinuousLinearMap.id_apply, condMeanEmbedding_def, ProbabilityTheory.Kernel.id_apply,
      meanEmbedding_dirac]
  · refine ContinuousLinearMap.ext fun f ↦ ?_
    ext i
    rw [empiricalKernelCovOp_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, id_eq]
    have hfeat (j : Fin 2) :
        featureMap (EuclideanSpace ℝ (Fin 2)) j = EuclideanSpace.single j (1 : ℝ) := by
      refine ext_inner_right ℝ fun g ↦ ?_
      rw [featureMap_inner, EuclideanSpace.inner_single_left]
      simp only [starRingEnd_apply, star_one, one_mul]
      rfl
    simp only [hfeat, Fin.sum_univ_two, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    fin_cases i <;> simp [EuclideanSpace.single] <;> rfl

end NonVacuity

end RKHS
