module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kernel Mean Embeddings and Maximum Mean Discrepancy

Canonical RKHS feature maps, scalar reproducing kernels, kernel mean embeddings, Maximum Mean
Discrepancy (MMD), characteristic kernels, integral probability metric (IPM) duality, finite-sample
V-statistic expansion, and uniform witness error bounds.

## Main declarations

- `ProbabilityTheory.kernelFeature`, `ProbabilityTheory.kernelFeature_def`,
  `ProbabilityTheory.scalarKernel`, `ProbabilityTheory.scalarKernel_def`,
  `ProbabilityTheory.kernelFeature_apply`, `ProbabilityTheory.inner_kernelFeature`,
  `ProbabilityTheory.kernelFeature_inner`, `ProbabilityTheory.inner_kernelFeature_kernelFeature`,
  `ProbabilityTheory.scalarKernel_symm`, `ProbabilityTheory.norm_kernelFeature_sq`,
  `ProbabilityTheory.norm_kernelFeature`, `ProbabilityTheory.scalarKernel_diag_nonneg`,
  `ProbabilityTheory.abs_scalarKernel_le`, `ProbabilityTheory.abs_apply_le_norm_mul_bound`,
  `ProbabilityTheory.abs_sub_apply_le`, `ProbabilityTheory.norm_kernelFeature_sub_sq`,
  `ProbabilityTheory.continuous_kernelFeature_iff`,
  `ProbabilityTheory.stronglyMeasurable_kernelFeature_of_continuous`: canonical feature map, scalar
  reproducing kernel, evaluation bounds, and continuity equivalence.
- `ProbabilityTheory.rkhsMeanMap`, `ProbabilityTheory.rkhsMeanMap_def`,
  `ProbabilityTheory.integrable_kernelFeature_of_stronglyMeasurable`,
  `ProbabilityTheory.integrable_kernelFeature_of_continuous`,
  `ProbabilityTheory.integrable_coe_of_integrable_kernelFeature`,
  `ProbabilityTheory.integral_apply_eq_inner_rkhsMeanMap`,
  `ProbabilityTheory.inner_rkhsMeanMap`, `ProbabilityTheory.rkhsMeanMap_inner`,
  `ProbabilityTheory.rkhsMeanMap_zero`, `ProbabilityTheory.rkhsMeanMap_dirac`,
  `ProbabilityTheory.norm_rkhsMeanMap_le`, `ProbabilityTheory.inner_rkhsMeanMap_rkhsMeanMap`,
  `ProbabilityTheory.rkhsMeanMap_empiricalMeasureOfFintype`,
  `ProbabilityTheory.rkhsMeanMap_empiricalMeasureOfFintype_of_measurableSingletonClass`: kernel mean
  embedding, inner-product reproducing identities, and empirical formulas.
- `ProbabilityTheory.kernelMmd`, `ProbabilityTheory.kernelMmd_def`,
  `ProbabilityTheory.kernelMmd_nonneg`, `ProbabilityTheory.kernelMmd_self`,
  `ProbabilityTheory.kernelMmd_comm`, `ProbabilityTheory.kernelMmd_triangle`,
  `ProbabilityTheory.kernelMmd_eq_zero_iff`, `ProbabilityTheory.kernelMmd_sq_eq`,
  `ProbabilityTheory.IsCharacteristicKernel`, `ProbabilityTheory.isCharacteristicKernel_iff`,
  `ProbabilityTheory.kernelMmd_eq_zero_iff_eq`, `ProbabilityTheory.kernelMmd_pos_of_ne`: Maximum
  Mean Discrepancy pseudometric, product integral expansion, and characteristic kernels.
- `ProbabilityTheory.rkhsWitness`, `ProbabilityTheory.rkhsWitness_def`,
  `ProbabilityTheory.rkhsWitness_self`, `ProbabilityTheory.norm_rkhsWitness_le_one`,
  `ProbabilityTheory.norm_rkhsWitness_eq_one`, `ProbabilityTheory.integral_rkhsWitness_sub`,
  `ProbabilityTheory.abs_integral_sub_integral_le_kernelMmd`,
  `ProbabilityTheory.kernelMmd_eq_sSup_unitBall`,
  `ProbabilityTheory.kernelMmd_eq_sSup_abs_unitBall`,
  `ProbabilityTheory.kernelMmd_empiricalMeasureOfFintype_sq`,
  `ProbabilityTheory.abs_rkhsMeanMap_apply_sub_le`,
  `ProbabilityTheory.abs_rkhsMeanMap_empirical_apply_sub_le`,
  `ProbabilityTheory.abs_rkhsWitness_sub_le`: canonical IPM witness, variational duality,
  V-statistic expansion, and uniform witness stability.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace

namespace ProbabilityTheory

/-! ### Canonical RKHS feature map and scalar reproducing kernel -/

section FeatureAndKernel

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Canonical RKHS feature map `x ↦ RKHS.kerFun H x 1`. -/
def kernelFeature (x : X) : H := RKHS.kerFun H x 1

/-- Definitional expansion of `kernelFeature`. -/
theorem kernelFeature_def (x : X) : kernelFeature H x = RKHS.kerFun H x 1 := by
  rw [kernelFeature]

/-- Scalar reproducing kernel `scalarKernel H x y := RKHS.kernel H x y 1`. -/
def scalarKernel (x y : X) : ℝ := RKHS.kernel H x y 1

/-- Definitional expansion of `scalarKernel`. -/
theorem scalarKernel_def (x y : X) : scalarKernel H x y = RKHS.kernel H x y 1 := by
  rw [scalarKernel]

variable {H}

/-- Evaluating the feature vector `kernelFeature H y` at `x` yields `scalarKernel H x y`. -/
@[simp, grind =]
theorem kernelFeature_apply (x y : X) : kernelFeature H y x = scalarKernel H x y := by
  rw [kernelFeature_def, scalarKernel_def, RKHS.kerFun_apply]

/-- Reproducing property for the canonical feature vector on the right. -/
@[simp, grind =]
theorem inner_kernelFeature (f : H) (x : X) : ⟪f, kernelFeature H x⟫_ℝ = f x := by
  rw [kernelFeature_def, RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]

/-- Reproducing property for the canonical feature vector on the left. -/
@[simp, grind =]
theorem kernelFeature_inner (x : X) (f : H) : ⟪kernelFeature H x, f⟫_ℝ = f x := by
  rw [kernelFeature_def, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]

/-- Inner product of two feature vectors equals `scalarKernel`. -/
@[grind =] theorem inner_kernelFeature_kernelFeature (x y : X) :
    ⟪kernelFeature H x, kernelFeature H y⟫_ℝ = scalarKernel H x y := by
  rw [kernelFeature_inner, kernelFeature_apply]

/-- Symmetry of the scalar reproducing kernel. -/
theorem scalarKernel_symm (x y : X) : scalarKernel H x y = scalarKernel H y x := by
  rw [← inner_kernelFeature_kernelFeature, real_inner_comm, inner_kernelFeature_kernelFeature]

/-- Squared norm of a feature vector equals the kernel diagonal. -/
@[simp, grind =] theorem norm_kernelFeature_sq (x : X) :
    ‖kernelFeature H x‖ ^ 2 = scalarKernel H x x := by
  rw [← real_inner_self_eq_norm_sq, inner_kernelFeature_kernelFeature]

/-- Norm of a feature vector equals the square root of the kernel diagonal. -/
theorem norm_kernelFeature (x : X) : ‖kernelFeature H x‖ = √(scalarKernel H x x) := by
  rw [← norm_kernelFeature_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Nonnegativity of diagonal values of `scalarKernel`. -/
theorem scalarKernel_diag_nonneg (x : X) : 0 ≤ scalarKernel H x x := by
  rw [← norm_kernelFeature_sq]; exact sq_nonneg _

/-- Cauchy–Schwarz bound `|scalarKernel H x y| ≤ ‖kernelFeature H x‖ * ‖kernelFeature H y‖`. -/
theorem abs_scalarKernel_le (x y : X) :
    |scalarKernel H x y| ≤ ‖kernelFeature H x‖ * ‖kernelFeature H y‖ := by
  rw [← inner_kernelFeature_kernelFeature]; exact abs_real_inner_le_norm _ _

/-- Pointwise evaluation bound in a bounded scalar RKHS. -/
theorem abs_apply_le_norm_mul_bound {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B)
    (f : H) (x : X) : |f x| ≤ ‖f‖ * B := by
  rw [← inner_kernelFeature]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg f))

/-- Difference bound `|f x - f y| ≤ ‖f‖ * ‖kernelFeature H x - kernelFeature H y‖`. -/
theorem abs_sub_apply_le (f : H) (x y : X) :
    |f x - f y| ≤ ‖f‖ * ‖kernelFeature H x - kernelFeature H y‖ := by
  rw [← inner_kernelFeature f x, ← inner_kernelFeature f y, ← inner_sub_right]
  exact abs_real_inner_le_norm _ _

/-- Squared feature distance expanded via `scalarKernel`. -/
theorem norm_kernelFeature_sub_sq (x y : X) : ‖kernelFeature H x - kernelFeature H y‖ ^ 2 =
    scalarKernel H x x - 2 * scalarKernel H x y + scalarKernel H y y := by
  rw [norm_sub_sq_real, norm_kernelFeature_sq, norm_kernelFeature_sq,
    inner_kernelFeature_kernelFeature]

private lemma kernel_eq_smul_id (x y : X) :
    RKHS.kernel H x y = scalarKernel H x y • ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  calc RKHS.kernel H x y v = RKHS.kernel H x y (v • (1 : ℝ)) := by simp
    _ = v • RKHS.kernel H x y 1 := (RKHS.kernel H x y).map_smul v 1
    _ = (scalarKernel H x y • ContinuousLinearMap.id ℝ ℝ) v := by
        simp [scalarKernel_def, smul_eq_mul, mul_comm]

/-- Joint continuity of `scalarKernel` is equivalent to continuity of `kernelFeature`. -/
theorem continuous_kernelFeature_iff [TopologicalSpace X] :
    Continuous (kernelFeature H) ↔ Continuous (fun p : X × X ↦ scalarKernel H p.1 p.2) := by
  have hkern : Continuous (fun p : X × X ↦ RKHS.kernel H p.1 p.2) ↔
      Continuous (fun p : X × X ↦ scalarKernel H p.1 p.2) := by
    refine ⟨fun h ↦ (ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp h, fun h ↦ ?_⟩
    rw [show (fun p : X × X ↦ RKHS.kernel H p.1 p.2) =
        fun p ↦ scalarKernel H p.1 p.2 • ContinuousLinearMap.id ℝ ℝ from
      funext fun p ↦ kernel_eq_smul_id p.1 p.2]
    exact h.smul continuous_const
  have hfeat : Continuous (RKHS.kerFun H) ↔ Continuous (kernelFeature H) := by
    refine ⟨fun h ↦ (ContinuousLinearMap.apply ℝ H 1).continuous.comp h, fun h ↦ ?_⟩
    rw [show RKHS.kerFun H = fun x ↦
        (ContinuousLinearMap.smulRightL ℝ ℝ H (1 : ℝ →L[ℝ] ℝ)) (kernelFeature H x) from by
      ext x v; simp [kernelFeature_def, ← map_smul]]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ H (1 : ℝ →L[ℝ] ℝ)).continuous.comp h
  exact hfeat.symm.trans (RKHS.continuous_kernel_iff_continuous_kerFun H).symm |>.trans hkern

/-- Continuity of `scalarKernel` on a second-countable open-measurable space implies strong
measurability of `kernelFeature`. -/
theorem stronglyMeasurable_kernelFeature_of_continuous [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    (hc : Continuous (fun p : X × X ↦ scalarKernel H p.1 p.2)) :
    StronglyMeasurable (kernelFeature H) :=
  (continuous_kernelFeature_iff.2 hc).stronglyMeasurable

end FeatureAndKernel

/-! ### Kernel mean embedding, MMD, characteristic kernels, and IPM witness -/

section MeanMapAndMmd

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ] [MeasurableSpace X]

/-- The RKHS kernel mean embedding `μ ↦ ∫ x, kernelFeature H x ∂μ`. -/
def rkhsMeanMap (μ : Measure X) : H := ∫ x, kernelFeature H x ∂μ

/-- Definitional expansion of `rkhsMeanMap`. -/
theorem rkhsMeanMap_def (μ : Measure X) : rkhsMeanMap H μ = ∫ x, kernelFeature H x ∂μ := by
  rw [rkhsMeanMap]

variable {H}

/-- A strongly measurable bounded feature map is Bochner integrable against any finite measure. -/
theorem integrable_kernelFeature_of_stronglyMeasurable {μ : Measure X} [IsFiniteMeasure μ]
    (hsm : StronglyMeasurable (kernelFeature H)) {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) :
    Integrable (kernelFeature H) μ := .of_bound hsm.aestronglyMeasurable B (ae_of_all _ hB)

/-- Bounded continuous `scalarKernel` on a second-countable open-measurable space yields an
integrable feature map against any finite measure. -/
theorem integrable_kernelFeature_of_continuous [TopologicalSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    (hc : Continuous (fun p : X × X ↦ scalarKernel H p.1 p.2))
    {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) : Integrable (kernelFeature H) μ :=
  integrable_kernelFeature_of_stronglyMeasurable
    (stronglyMeasurable_kernelFeature_of_continuous hc) hB

/-- If `kernelFeature H` is `μ`-integrable, then every `f : H` is `μ`-integrable. -/
theorem integrable_coe_of_integrable_kernelFeature {μ : Measure X}
    (hμ : Integrable (kernelFeature H) μ) (f : H) : Integrable (⇑f) μ :=
  (show (⇑f : X → ℝ) = fun x ↦ toDual ℝ H f (kernelFeature H x) by ext x; simp) ▸
    (toDual ℝ H f).integrable_comp hμ

/-- Bochner integral of `f : H` equals its inner product with `rkhsMeanMap H μ`. -/
theorem integral_apply_eq_inner_rkhsMeanMap {μ : Measure X}
    (hμ : Integrable (kernelFeature H) μ) (f : H) : ∫ x, f x ∂μ = ⟪f, rkhsMeanMap H μ⟫_ℝ := by
  rw [show (fun x ↦ f x) = fun x ↦ toDual ℝ H f (kernelFeature H x) by ext x; simp,
    (toDual ℝ H f).integral_comp_comm hμ]; simp [rkhsMeanMap_def]

/-- Inner product of `f : H` with `rkhsMeanMap H μ` equals `∫ x, f x ∂μ`. -/
@[simp, grind =]
theorem inner_rkhsMeanMap {μ : Measure X} (hμ : Integrable (kernelFeature H) μ) (f : H) :
    ⟪f, rkhsMeanMap H μ⟫_ℝ = ∫ x, f x ∂μ := (integral_apply_eq_inner_rkhsMeanMap hμ f).symm

/-- Inner product of `rkhsMeanMap H μ` with `f : H` equals `∫ x, f x ∂μ`. -/
@[simp, grind =]
theorem rkhsMeanMap_inner {μ : Measure X} (hμ : Integrable (kernelFeature H) μ) (f : H) :
    ⟪rkhsMeanMap H μ, f⟫_ℝ = ∫ x, f x ∂μ := by rw [real_inner_comm, inner_rkhsMeanMap hμ f]

/-- The kernel mean embedding of the zero measure is `0`. -/
@[simp, grind =]
theorem rkhsMeanMap_zero : rkhsMeanMap H (0 : Measure X) = 0 := by
  rw [rkhsMeanMap_def, integral_zero_measure]

/-- The kernel mean embedding of a Dirac mass `Measure.dirac x` is `kernelFeature H x`. -/
@[simp, grind =]
theorem rkhsMeanMap_dirac [MeasurableSingletonClass X] (x : X) :
    rkhsMeanMap H (Measure.dirac x) = kernelFeature H x := by rw [rkhsMeanMap_def, integral_dirac]

/-- Norm bound `‖rkhsMeanMap H μ‖ ≤ B` for a probability measure when `‖kernelFeature H ·‖ ≤ B`. -/
theorem norm_rkhsMeanMap_le {μ : Measure X} [IsProbabilityMeasure μ]
    {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) : ‖rkhsMeanMap H μ‖ ≤ B := by
  by_cases hμ : Integrable (kernelFeature H) μ
  · rw [rkhsMeanMap_def]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hμ.norm (integrable_const B) hB).trans (by simp))
  · have := nonempty_of_isProbabilityMeasure μ
    rw [rkhsMeanMap_def, integral_undef hμ, norm_zero]
    exact (norm_nonneg _).trans (hB (Classical.arbitrary X))

/-- Inner product of two kernel mean embeddings as a double kernel integral over `μ.prod ν`. -/
theorem inner_rkhsMeanMap_rkhsMeanMap {μ ν : Measure X} [SFinite μ] [SFinite ν]
    (hμ : Integrable (kernelFeature H) μ) (hν : Integrable (kernelFeature H) ν) :
    ⟪rkhsMeanMap H μ, rkhsMeanMap H ν⟫_ℝ = ∫ p : X × X, scalarKernel H p.1 p.2 ∂(μ.prod ν) := by
  have hint_prod : Integrable (fun p : X × X ↦ scalarKernel H p.1 p.2) (μ.prod ν) := by
    rw [show (fun p : X × X ↦ scalarKernel H p.1 p.2) =
        fun p ↦ ⟪kernelFeature H p.1, kernelFeature H p.2⟫_ℝ from
      funext fun p ↦ (inner_kernelFeature_kernelFeature p.1 p.2).symm]
    have hc : Continuous (fun p : H × H ↦ ⟪p.1, p.2⟫_ℝ) := continuous_inner
    refine (hμ.norm.mul_prod hν.norm).mono' (hc.comp_aestronglyMeasurable₂
      (hμ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      (hν.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  rw [integral_prod _ hint_prod]; dsimp only; rw [rkhsMeanMap_inner hμ]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [← inner_kernelFeature (rkhsMeanMap H ν) x, rkhsMeanMap_inner hν]
  simp_rw [kernelFeature_apply, scalarKernel_symm]

/-- Mean embedding of a finite empirical population for strongly measurable `kernelFeature`. -/
@[grind =]
theorem rkhsMeanMap_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ]
    (hsm : StronglyMeasurable (kernelFeature H)) (x : κ → X) :
    rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i : κ, kernelFeature H (x i) := by
  rw [rkhsMeanMap_def, TauCeti.Probability.integral_empiricalMeasureOfFintype hsm]

/-- Mean embedding of a finite empirical population on a measurable-singleton space. -/
theorem rkhsMeanMap_empiricalMeasureOfFintype_of_measurableSingletonClass
    [MeasurableSingletonClass X] {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → X) :
    rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i : κ, kernelFeature H (x i) := by
  rw [rkhsMeanMap_def, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]

variable (H) in
/-- Maximum Mean Discrepancy `kernelMmd H P Q := ‖rkhsMeanMap H P - rkhsMeanMap H Q‖`. -/
def kernelMmd (P Q : Measure X) : ℝ := ‖rkhsMeanMap H P - rkhsMeanMap H Q‖

/-- Definitional expansion of `kernelMmd`. -/
theorem kernelMmd_def (P Q : Measure X) :
    kernelMmd H P Q = ‖rkhsMeanMap H P - rkhsMeanMap H Q‖ := by
  rw [kernelMmd]

/-- Nonnegativity of `kernelMmd`. -/
theorem kernelMmd_nonneg (P Q : Measure X) : 0 ≤ kernelMmd H P Q := norm_nonneg _

/-- Self-MMD vanishes identically. -/
@[simp, grind =]
theorem kernelMmd_self (P : Measure X) : kernelMmd H P P = 0 := by
  rw [kernelMmd_def, sub_self, norm_zero]

/-- Symmetry of `kernelMmd`. -/
theorem kernelMmd_comm (P Q : Measure X) : kernelMmd H P Q = kernelMmd H Q P := by
  rw [kernelMmd_def, kernelMmd_def, norm_sub_rev]

/-- Triangle inequality for `kernelMmd`. -/
theorem kernelMmd_triangle (P Q R : Measure X) :
    kernelMmd H P R ≤ kernelMmd H P Q + kernelMmd H Q R := by
  simpa only [kernelMmd_def] using norm_sub_le_norm_sub_add_norm_sub _ (rkhsMeanMap H Q) _

/-- `kernelMmd H P Q` vanishes iff the kernel mean embeddings agree. -/
@[simp, grind =]
theorem kernelMmd_eq_zero_iff {P Q : Measure X} :
    kernelMmd H P Q = 0 ↔ rkhsMeanMap H P = rkhsMeanMap H Q := by
  rw [kernelMmd_def, norm_eq_zero, sub_eq_zero]

/-- Population MMD-squared identity over product measures. -/
theorem kernelMmd_sq_eq {P Q : Measure X} [SFinite P] [SFinite Q]
    (hP : Integrable (kernelFeature H) P) (hQ : Integrable (kernelFeature H) Q) :
    kernelMmd H P Q ^ 2 = ∫ p : X × X, scalarKernel H p.1 p.2 ∂(P.prod P) -
        2 * ∫ p : X × X, scalarKernel H p.1 p.2 ∂(P.prod Q) +
        ∫ p : X × X, scalarKernel H p.1 p.2 ∂(Q.prod Q) := by
  rw [kernelMmd_def, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_rkhsMeanMap_rkhsMeanMap hP hP,
    inner_rkhsMeanMap_rkhsMeanMap hP hQ, inner_rkhsMeanMap_rkhsMeanMap hQ hQ]

variable (H X) in
/-- Characteristic kernel predicate: `P ↦ rkhsMeanMap H P` is injective on
`ProbabilityMeasure X`. -/
class IsCharacteristicKernel : Prop where
  /-- Injectivity of the kernel mean embedding on probability measures. -/
  injective_rkhsMeanMap :
    Function.Injective (fun P : ProbabilityMeasure X ↦ rkhsMeanMap H (P : Measure X))

/-- Equivalence between `IsCharacteristicKernel H X` and injectivity of the mean map on
`ProbabilityMeasure X`. -/
@[simp, grind =]
theorem isCharacteristicKernel_iff : IsCharacteristicKernel H X ↔
    Function.Injective (fun P : ProbabilityMeasure X ↦ rkhsMeanMap H (P : Measure X)) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- For a characteristic kernel, MMD vanishes iff the probability measures agree. -/
theorem kernelMmd_eq_zero_iff_eq [IsCharacteristicKernel H X] (P Q : ProbabilityMeasure X) :
    kernelMmd H (P : Measure X) (Q : Measure X) = 0 ↔ P = Q := by
  rw [kernelMmd_eq_zero_iff]; exact IsCharacteristicKernel.injective_rkhsMeanMap.eq_iff

/-- Distinct probability measures have strictly positive MMD under a characteristic kernel. -/
theorem kernelMmd_pos_of_ne [IsCharacteristicKernel H X] {P Q : ProbabilityMeasure X} (h : P ≠ Q) :
    0 < kernelMmd H (P : Measure X) (Q : Measure X) :=
  (kernelMmd_nonneg _ _).lt_of_ne' (mt (kernelMmd_eq_zero_iff_eq P Q).1 h)

variable (H) in
/-- Canonical normalized IPM witness achieving the MMD supremum on the RKHS unit ball. -/
def rkhsWitness (P Q : Measure X) : H :=
  (kernelMmd H P Q)⁻¹ • (rkhsMeanMap H P - rkhsMeanMap H Q)

/-- Definitional expansion of `rkhsWitness`. -/
theorem rkhsWitness_def (P Q : Measure X) :
    rkhsWitness H P Q = (kernelMmd H P Q)⁻¹ • (rkhsMeanMap H P - rkhsMeanMap H Q) := by
  rw [rkhsWitness]

/-- The canonical witness between a measure and itself is `0`. -/
@[simp, grind =]
theorem rkhsWitness_self (P : Measure X) : rkhsWitness H P P = 0 := by simp [rkhsWitness_def]

/-- The canonical witness function always lies in the closed unit ball of `H`. -/
theorem norm_rkhsWitness_le_one (P Q : Measure X) : ‖rkhsWitness H P Q‖ ≤ 1 := by
  rw [rkhsWitness_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (kernelMmd_nonneg P Q)), ← kernelMmd_def]
  by_cases h0 : kernelMmd H P Q = 0
  · simp [h0]
  · rw [inv_mul_cancel₀ h0]

/-- When the mean embeddings differ, the canonical witness has norm `1`. -/
theorem norm_rkhsWitness_eq_one {P Q : Measure X} (h : rkhsMeanMap H P ≠ rkhsMeanMap H Q) :
    ‖rkhsWitness H P Q‖ = 1 := by
  have hne : kernelMmd H P Q ≠ 0 := mt kernelMmd_eq_zero_iff.1 h
  rw [rkhsWitness_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (kernelMmd_nonneg P Q)), ← kernelMmd_def, inv_mul_cancel₀ hne]

/-- The canonical witness attains `kernelMmd H P Q` in the IPM objective. -/
theorem integral_rkhsWitness_sub {P Q : Measure X}
    (hP : Integrable (kernelFeature H) P) (hQ : Integrable (kernelFeature H) Q) :
    ∫ x, rkhsWitness H P Q x ∂P - ∫ y, rkhsWitness H P Q y ∂Q = kernelMmd H P Q := by
  rw [← inner_rkhsMeanMap hP, ← inner_rkhsMeanMap hQ, ← inner_sub_right, rkhsWitness_def,
    real_inner_smul_left, real_inner_self_eq_norm_sq, ← kernelMmd_def]
  by_cases h0 : kernelMmd H P Q = 0
  · simp [h0]
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- Integral difference bound `|∫ f dP - ∫ f dQ| ≤ ‖f‖ * kernelMmd H P Q`. -/
theorem abs_integral_sub_integral_le_kernelMmd {P Q : Measure X}
    (hP : Integrable (kernelFeature H) P) (hQ : Integrable (kernelFeature H) Q) (f : H) :
    |∫ x, f x ∂P - ∫ y, f y ∂Q| ≤ ‖f‖ * kernelMmd H P Q := by
  rw [← inner_rkhsMeanMap hP, ← inner_rkhsMeanMap hQ, ← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [kernelMmd_def])

/-- Variational IPM characterization of `kernelMmd` over the RKHS unit ball. -/
theorem kernelMmd_eq_sSup_unitBall {P Q : Measure X}
    (hP : Integrable (kernelFeature H) P) (hQ : Integrable (kernelFeature H) Q) :
    kernelMmd H P Q = sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = ∫ x, f x ∂P - ∫ y, f y ∂Q} := by
  have hub : ∀ r ∈ {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = ∫ x, f x ∂P - ∫ y, f y ∂Q},
      r ≤ kernelMmd H P Q := fun r ⟨f, hf, hr⟩ ↦
    hr ▸ (le_abs_self _).trans ((abs_integral_sub_integral_le_kernelMmd hP hQ f).trans
      (mul_le_of_le_one_left (kernelMmd_nonneg P Q) hf))
  exact le_antisymm (le_csSup ⟨kernelMmd H P Q, hub⟩ ⟨rkhsWitness H P Q,
    norm_rkhsWitness_le_one P Q, (integral_rkhsWitness_sub hP hQ).symm⟩)
    (csSup_le ⟨0, 0, by simp, by simp⟩ hub)

/-- Symmetric absolute-value variational IPM characterization of `kernelMmd`. -/
theorem kernelMmd_eq_sSup_abs_unitBall {P Q : Measure X}
    (hP : Integrable (kernelFeature H) P) (hQ : Integrable (kernelFeature H) Q) :
    kernelMmd H P Q = sSup {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |∫ x, f x ∂P - ∫ y, f y ∂Q|} := by
  have hub : ∀ r ∈ {r : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ r = |∫ x, f x ∂P - ∫ y, f y ∂Q|},
      r ≤ kernelMmd H P Q := fun r ⟨f, hf, hr⟩ ↦
    hr ▸ (abs_integral_sub_integral_le_kernelMmd hP hQ f).trans
      (mul_le_of_le_one_left (kernelMmd_nonneg P Q) hf)
  exact le_antisymm (le_csSup ⟨kernelMmd H P Q, hub⟩ ⟨rkhsWitness H P Q,
    norm_rkhsWitness_le_one P Q, by
      rw [integral_rkhsWitness_sub hP hQ, abs_of_nonneg (kernelMmd_nonneg P Q)]⟩)
    (csSup_le ⟨0, 0, by simp, by simp⟩ hub)

/-- Finite-sample V-statistic expansion for empirical two-sample `kernelMmd ^ 2`. -/
theorem kernelMmd_empiricalMeasureOfFintype_sq {κ₁ κ₂ : Type*} [Fintype κ₁] [Nonempty κ₁]
    [Fintype κ₂] [Nonempty κ₂] (hsm : StronglyMeasurable (kernelFeature H))
    (x : κ₁ → X) (y : κ₂ → X) :
    kernelMmd H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure X) ^ 2 =
      ((Fintype.card κ₁ : ℕ) : ℝ)⁻¹ ^ 2 * ∑ i : κ₁, ∑ j : κ₁, scalarKernel H (x i) (x j) -
        2 * (((Fintype.card κ₁ : ℕ) : ℝ)⁻¹ * ((Fintype.card κ₂ : ℕ) : ℝ)⁻¹ *
          ∑ i : κ₁, ∑ j : κ₂, scalarKernel H (x i) (y j)) +
        ((Fintype.card κ₂ : ℕ) : ℝ)⁻¹ ^ 2 * ∑ i : κ₂, ∑ j : κ₂, scalarKernel H (y i) (y j) := by
  rw [kernelMmd_def, rkhsMeanMap_empiricalMeasureOfFintype hsm,
    rkhsMeanMap_empiricalMeasureOfFintype hsm, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_self_eq_norm_sq (∑ i : κ₁, kernelFeature H (x i)),
    ← real_inner_self_eq_norm_sq (∑ i : κ₂, kernelFeature H (y i))]
  simp only [sum_inner, inner_sum, inner_kernelFeature_kernelFeature]
  rw [Finset.sum_comm (f := fun i j ↦ scalarKernel H (x j) (x i)),
    Finset.sum_comm (f := fun i j ↦ scalarKernel H (y j) (y i)),
    Finset.sum_comm (f := fun i j ↦ scalarKernel H (x j) (y i))]
  ring

/-- Pointwise uniform error bound for the difference of two kernel mean embeddings. -/
theorem abs_rkhsMeanMap_apply_sub_le {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B)
    (P Q : Measure X) (z : X) :
    |(rkhsMeanMap H P) z - (rkhsMeanMap H Q) z| ≤ B * kernelMmd H P Q := by
  rw [← Pi.sub_apply, ← RKHS.coe_sub, kernelMmd_def, mul_comm]
  exact abs_apply_le_norm_mul_bound hB (rkhsMeanMap H P - rkhsMeanMap H Q) z

/-- Uniform sup-norm error bound between empirical and population mean embeddings. -/
theorem abs_rkhsMeanMap_empirical_apply_sub_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B) (P : Measure X) (x : κ → X) (z : X) :
    |(rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)) z -
        (rkhsMeanMap H P) z| ≤
      B * ‖rkhsMeanMap H (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) -
        rkhsMeanMap H P‖ :=
  abs_rkhsMeanMap_apply_sub_le hB _ P z

omit [CompleteSpace H] in
private lemma norm_inv_smul_sub_le {u v : H} (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  by_cases hu : u = 0
  · simp only [hu, norm_zero, inv_zero, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne', le_div_iff₀ hv_pos]
    linarith [hv_pos]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hsplit : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖v‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • u := by
      rw [smul_sub, sub_smul]; abel
    have ha : ‖‖v‖⁻¹ • (u - v)‖ = ‖u - v‖ / ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hv_pos.le), div_eq_inv_mul]
    have hb : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ = |‖v‖ - ‖u‖| / ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by field_simp [hu_pos.ne', hv_pos.ne'],
        abs_div, abs_of_pos (mul_pos hu_pos hv_pos),
        show |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) * ‖u‖ = |‖v‖ - ‖u‖| / ‖v‖ by
          field_simp [hu_pos.ne', hv_pos.ne']]
    calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ ‖‖v‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ :=
          hsplit ▸ norm_add_le _ _
      _ = (‖u - v‖ + |‖v‖ - ‖u‖|) / ‖v‖ := by rw [ha, hb, add_div]
      _ ≤ 2 * ‖u - v‖ / ‖v‖ := by
          have := abs_norm_sub_norm_le u v; rw [abs_sub_comm] at this; gcongr; linarith

/-- Pointwise uniform error bound for the normalized empirical witness versus the population
witness whenever the population MMD is nonzero. -/
theorem abs_rkhsWitness_sub_le {B : ℝ} (hB : ∀ x, ‖kernelFeature H x‖ ≤ B)
    {P' Q' P Q : Measure X} (hPQ : rkhsMeanMap H P ≠ rkhsMeanMap H Q) (z : X) :
    |(rkhsWitness H P' Q') z - (rkhsWitness H P Q) z| ≤
      2 * B * (kernelMmd H P' P + kernelMmd H Q' Q) / kernelMmd H P Q := by
  set u : H := rkhsMeanMap H P' - rkhsMeanMap H Q'
  set v : H := rkhsMeanMap H P - rkhsMeanMap H Q
  have hv : v ≠ 0 := sub_ne_zero.2 hPQ
  have hd_pos : 0 < kernelMmd H P Q := norm_pos_iff.2 hv
  have huv : ‖u - v‖ ≤ kernelMmd H P' P + kernelMmd H Q' Q := by
    have heq : u - v = (rkhsMeanMap H P' - rkhsMeanMap H P) -
        (rkhsMeanMap H Q' - rkhsMeanMap H Q) := by dsimp only [u, v]; abel
    exact heq ▸ norm_sub_le _ _
  have hwit : ‖rkhsWitness H P' Q' - rkhsWitness H P Q‖ ≤
      2 * (kernelMmd H P' P + kernelMmd H Q' Q) / kernelMmd H P Q :=
    (norm_inv_smul_sub_le hv).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left huv two_pos.le) hd_pos.le)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z)
  calc |(rkhsWitness H P' Q') z - (rkhsWitness H P Q) z|
      = |(rkhsWitness H P' Q' - rkhsWitness H P Q) z| := by simp
    _ ≤ ‖rkhsWitness H P' Q' - rkhsWitness H P Q‖ * B := abs_apply_le_norm_mul_bound hB _ z
    _ ≤ (2 * (kernelMmd H P' P + kernelMmd H Q' Q) / kernelMmd H P Q) * B :=
        mul_le_mul_of_nonneg_right hwit hB0
    _ = 2 * B * (kernelMmd H P' P + kernelMmd H Q' Q) / kernelMmd H P Q := by ring

end MeanMapAndMmd

end ProbabilityTheory
