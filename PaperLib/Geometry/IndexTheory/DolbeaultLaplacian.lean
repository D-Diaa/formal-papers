/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultAlgebra
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# Global `L²` Inner Product, Formal Adjoint `∂bar^*`, and Dolbeault Laplacian

On a compact complex manifold `M` equipped with a smooth Hermitian Riemannian metric, this file
builds the global `L²` Hermitian inner product on complex-valued smooth forms, the complex
codifferential `d*`, the formal adjoint `∂bar^*` of `∂bar` on `(0, q)`-forms, and the Dolbeault
Laplacian `Δ_q = ∂bar^* ∂bar + ∂bar ∂bar^*`.

We also establish the smooth cutoff Leibniz rules for both `∂bar` and `∂bar^*` (the latter by
pure `L²`-duality, without any Hodge-star computation) and the exact commutator energy identity
`‖[∂bar, θ] α‖² + ‖[∂bar^*, θ] α‖² = ½ ∫_M ‖∇θ‖² |α|² dV`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold TauCeti.ComplexManifold Topology

namespace TauCeti

open SmoothAlmostComplexStructure

private theorem hermitianFormInner_self_re {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    (hermitianFormInner V k α α).re = hermitianFormNormSq V k α := by
  rw [hermitianFormInner_self_eq_ofReal, Complex.ofReal_re]

/-! ### Global `L²` Hermitian pairing -/

section GlobalL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

variable (E M) in
/-- The Riemannian volume measure on a compact complex manifold equipped with a smooth Riemannian
metric, supplying the inferred real finite-dimensionality and continuity of the metric bundle. -/
def dolbeaultMeasure : Measure M :=
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
  riemannianVolume 𝓘(ℝ, E) M

theorem dolbeaultMeasure_def :
    let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
    dolbeaultMeasure E M = riemannianVolume 𝓘(ℝ, E) M := by
  rfl

theorem isOpenPosMeasure_dolbeaultMeasure :
    Measure.IsOpenPosMeasure (dolbeaultMeasure E M) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
  change Measure.IsOpenPosMeasure (riemannianVolume 𝓘(ℝ, E) M)
  infer_instance

theorem isLocallyFiniteMeasure_dolbeaultMeasure :
    IsLocallyFiniteMeasure (dolbeaultMeasure E M) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
  change IsLocallyFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M)
  infer_instance

theorem isFiniteMeasure_dolbeaultMeasure :
    IsFiniteMeasure (dolbeaultMeasure E M) := by
  let _ : IsLocallyFiniteMeasure (dolbeaultMeasure E M) := isLocallyFiniteMeasure_dolbeaultMeasure
  infer_instance

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The pointwise Hermitian inner product of two smooth complex `k`-forms is continuous. -/
theorem continuous_hermitianFormInner {k : ℕ} (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    Continuous (fun x : M ↦
      hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) k (α.1 x) (β.1 x)) :=
  (IsSmoothForm.contMDiff_hermitianFormInner (α := α) (β := β)).continuous

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The pointwise Hermitian squared norm of a smooth complex `k`-form is continuous. -/
theorem continuous_hermitianFormNormSq {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    Continuous (fun x : M ↦ hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) k (α.1 x)) := by
  have h := Complex.continuous_re.comp (continuous_hermitianFormInner α α)
  refine h.congr fun x ↦ ?_
  exact hermitianFormInner_self_re (α.1 x)

/-- The pointwise Hermitian inner product of two smooth complex `k`-forms is integrable against
`dolbeaultMeasure E M`. -/
theorem integrable_hermitianFormInner {k : ℕ} (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    Integrable (fun x : M ↦
      hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) k (α.1 x) (β.1 x))
      (dolbeaultMeasure E M) := by
  let _ : IsLocallyFiniteMeasure (dolbeaultMeasure E M) := isLocallyFiniteMeasure_dolbeaultMeasure
  exact (continuous_hermitianFormInner α β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The pointwise Hermitian squared norm of a smooth complex `k`-form is integrable against
`dolbeaultMeasure E M`. -/
theorem integrable_hermitianFormNormSq {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    Integrable (fun x : M ↦ hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) k (α.1 x))
      (dolbeaultMeasure E M) := by
  let _ : IsLocallyFiniteMeasure (dolbeaultMeasure E M) := isLocallyFiniteMeasure_dolbeaultMeasure
  exact (continuous_hermitianFormNormSq α).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Global `L²` Hermitian inner product on smooth complex `k`-forms (conjugate-linear in the
first argument, complex-linear in the second). -/
def dolbeaultL2Inner (k : ℕ) (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) : ℂ :=
  ∫ x, hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) k (α.1 x) (β.1 x) ∂dolbeaultMeasure E M

theorem dolbeaultL2Inner_eq_integral {k : ℕ} (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k α β =
      ∫ x, hermitianFormInner (TangentSpace 𝓘(ℝ, E) x) k (α.1 x) (β.1 x) ∂dolbeaultMeasure E M := by
  rfl

/-- Global `L²` squared norm on smooth complex `k`-forms. -/
def dolbeaultL2NormSq (k : ℕ) (α : SmoothForm 𝓘(ℝ, E) M ℂ k) : ℝ :=
  (dolbeaultL2Inner k α α).re

theorem dolbeaultL2NormSq_eq_integral {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2NormSq k α =
      ∫ x, hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) k (α.1 x) ∂dolbeaultMeasure E M := by
  rw [dolbeaultL2NormSq, dolbeaultL2Inner]
  have h := Complex.reCLM.integral_comp_comm (integrable_hermitianFormInner α α)
  simp only [Complex.reCLM_apply] at h
  rw [← h]
  congr 1; funext x
  exact hermitianFormInner_self_re (α.1 x)

theorem dolbeaultL2Inner_conj_symm {k : ℕ} (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    conj (dolbeaultL2Inner k α β) = dolbeaultL2Inner k β α := by
  rw [dolbeaultL2Inner, dolbeaultL2Inner, ← integral_conj]
  congr 1; funext x
  exact hermitianFormInner_conj_symm (α.1 x) (β.1 x)

@[simp]
theorem dolbeaultL2Inner_zero_left {k : ℕ} (β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k 0 β = 0 := by
  simp [dolbeaultL2Inner]

@[simp]
theorem dolbeaultL2Inner_zero_right {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k α 0 = 0 := by
  simp [dolbeaultL2Inner]

theorem dolbeaultL2Inner_add_left {k : ℕ} (α₁ α₂ β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k (α₁ + α₂) β = dolbeaultL2Inner k α₁ β + dolbeaultL2Inner k α₂ β := by
  rw [dolbeaultL2Inner, dolbeaultL2Inner, dolbeaultL2Inner,
    ← integral_add (integrable_hermitianFormInner α₁ β) (integrable_hermitianFormInner α₂ β)]
  congr 1; funext x
  exact hermitianFormInner_add_left (α₁.1 x) (α₂.1 x) (β.1 x)

theorem dolbeaultL2Inner_add_right {k : ℕ} (α β₁ β₂ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k α (β₁ + β₂) = dolbeaultL2Inner k α β₁ + dolbeaultL2Inner k α β₂ := by
  rw [dolbeaultL2Inner, dolbeaultL2Inner, dolbeaultL2Inner,
    ← integral_add (integrable_hermitianFormInner α β₁) (integrable_hermitianFormInner α β₂)]
  congr 1; funext x
  exact hermitianFormInner_add_right (α.1 x) (β₁.1 x) (β₂.1 x)

theorem dolbeaultL2Inner_smul_left {k : ℕ} (c : ℂ) (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k (c • α) β = conj c * dolbeaultL2Inner k α β := by
  rw [dolbeaultL2Inner, dolbeaultL2Inner, ← integral_const_mul]
  congr 1; funext x
  exact hermitianFormInner_smul_left c (α.1 x) (β.1 x)

theorem dolbeaultL2Inner_smul_right {k : ℕ} (c : ℂ) (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k α (c • β) = c * dolbeaultL2Inner k α β := by
  rw [dolbeaultL2Inner, dolbeaultL2Inner, ← integral_const_mul]
  congr 1; funext x
  exact hermitianFormInner_smul_right c (α.1 x) (β.1 x)

theorem dolbeaultL2Inner_neg_left {k : ℕ} (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k (-α) β = -dolbeaultL2Inner k α β := by
  rw [← neg_one_smul ℂ α, dolbeaultL2Inner_smul_left]
  simp

theorem dolbeaultL2Inner_neg_right {k : ℕ} (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k α (-β) = -dolbeaultL2Inner k α β := by
  rw [← neg_one_smul ℂ β, dolbeaultL2Inner_smul_right]
  simp

theorem dolbeaultL2Inner_sub_left {k : ℕ} (α₁ α₂ β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k (α₁ - α₂) β = dolbeaultL2Inner k α₁ β - dolbeaultL2Inner k α₂ β := by
  rw [sub_eq_add_neg, dolbeaultL2Inner_add_left, dolbeaultL2Inner_neg_left, ← sub_eq_add_neg]

theorem dolbeaultL2Inner_sub_right {k : ℕ} (α β₁ β₂ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k α (β₁ - β₂) = dolbeaultL2Inner k α β₁ - dolbeaultL2Inner k α β₂ := by
  rw [sub_eq_add_neg, dolbeaultL2Inner_add_right, dolbeaultL2Inner_neg_right, ← sub_eq_add_neg]

theorem dolbeaultL2Inner_self_im {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (dolbeaultL2Inner k α α).im = 0 := by
  rw [dolbeaultL2Inner]
  have h := Complex.imCLM.integral_comp_comm (integrable_hermitianFormInner α α)
  simp only [Complex.imCLM_apply] at h
  rw [← h]
  simp only [hermitianFormInner_self_im, integral_zero]

theorem dolbeaultL2Inner_self_eq_ofReal {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k α α = (dolbeaultL2NormSq k α : ℂ) := by
  apply Complex.ext
  · simp [dolbeaultL2NormSq]
  · rw [Complex.ofReal_im, dolbeaultL2Inner_self_im]

theorem dolbeaultL2NormSq_nonneg {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    0 ≤ dolbeaultL2NormSq k α := by
  rw [dolbeaultL2NormSq_eq_integral]
  exact integral_nonneg fun x ↦ hermitianFormNormSq_nonneg (α.1 x)

@[simp]
theorem dolbeaultL2NormSq_eq_zero {k : ℕ} {α : SmoothForm 𝓘(ℝ, E) M ℂ k} :
    dolbeaultL2NormSq k α = 0 ↔ α = 0 := by
  let _ : Measure.IsOpenPosMeasure (dolbeaultMeasure E M) := isOpenPosMeasure_dolbeaultMeasure
  rw [dolbeaultL2NormSq_eq_integral,
    integral_eq_zero_iff_of_nonneg (fun x ↦ hermitianFormNormSq_nonneg (α.1 x))
      (integrable_hermitianFormNormSq α)]
  constructor
  · intro hae
    have hzero : (fun x : M ↦ hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) k (α.1 x)) = 0 :=
      (continuous_hermitianFormNormSq α).ae_eq_iff_eq (dolbeaultMeasure E M) continuous_const
        |>.mp hae
    exact Subtype.ext <| funext fun x ↦
      hermitianFormNormSq_eq_zero.mp (congrFun hzero x)
  · rintro rfl
    exact Filter.Eventually.of_forall fun x ↦ by simp

@[simp]
theorem dolbeaultL2NormSq_zero {k : ℕ} :
    dolbeaultL2NormSq (E := E) (M := M) k 0 = 0 :=
  dolbeaultL2NormSq_eq_zero.mpr rfl

theorem dolbeaultL2NormSq_smul {k : ℕ} (c : ℂ) (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2NormSq k (c • α) = ‖c‖ ^ 2 * dolbeaultL2NormSq k α := by
  rw [dolbeaultL2NormSq_eq_integral, dolbeaultL2NormSq_eq_integral, ← integral_const_mul]
  congr 1; funext x
  exact hermitianFormNormSq_smul c (α.1 x)

/-- Real-part expansion of `dolbeaultL2Inner` via `SmoothForm.mapCoeff`. -/
theorem dolbeaultL2Inner_re {k : ℕ} (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (dolbeaultL2Inner k α β).re =
      (∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
          ((SmoothForm.mapCoeff Complex.reCLM α).1 x)
          ((SmoothForm.mapCoeff Complex.reCLM β).1 x) ∂dolbeaultMeasure E M) +
      (∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
          ((SmoothForm.mapCoeff Complex.imCLM α).1 x)
          ((SmoothForm.mapCoeff Complex.imCLM β).1 x) ∂dolbeaultMeasure E M) := by
  let _ : IsLocallyFiniteMeasure (dolbeaultMeasure E M) := isLocallyFiniteMeasure_dolbeaultMeasure
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hre : Integrable (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
      ((SmoothForm.mapCoeff Complex.reCLM α).1 x)
      ((SmoothForm.mapCoeff Complex.reCLM β).1 x)) (dolbeaultMeasure E M) :=
    (IsSmoothForm.contMDiff_alternatingFormInner (n := ∞)
      (SmoothForm.mapCoeff Complex.reCLM α).isSmoothForm
      (SmoothForm.mapCoeff Complex.reCLM β).isSmoothForm).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have him : Integrable (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
      ((SmoothForm.mapCoeff Complex.imCLM α).1 x)
      ((SmoothForm.mapCoeff Complex.imCLM β).1 x)) (dolbeaultMeasure E M) :=
    (IsSmoothForm.contMDiff_alternatingFormInner (n := ∞)
      (SmoothForm.mapCoeff Complex.imCLM α).isSmoothForm
      (SmoothForm.mapCoeff Complex.imCLM β).isSmoothForm).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [dolbeaultL2Inner]
  have h := Complex.reCLM.integral_comp_comm (integrable_hermitianFormInner α β)
  simp only [Complex.reCLM_apply] at h
  rw [← h, ← integral_add hre him]
  congr 1; funext x
  have har : (SmoothForm.mapCoeff Complex.reCLM α).1 x = reAlternating (α.1 x) := by
    ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hai : (SmoothForm.mapCoeff Complex.imCLM α).1 x = imAlternating (α.1 x) := by
    ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hbr : (SmoothForm.mapCoeff Complex.reCLM β).1 x = reAlternating (β.1 x) := by
    ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hbi : (SmoothForm.mapCoeff Complex.imCLM β).1 x = imAlternating (β.1 x) := by
    ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  simp [har, hai, hbr, hbi]

/-- Imaginary-part expansion of `dolbeaultL2Inner` via `SmoothForm.mapCoeff`. -/
theorem dolbeaultL2Inner_im {k : ℕ} (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (dolbeaultL2Inner k α β).im =
      (∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
          ((SmoothForm.mapCoeff Complex.reCLM α).1 x)
          ((SmoothForm.mapCoeff Complex.imCLM β).1 x) ∂dolbeaultMeasure E M) -
      (∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
          ((SmoothForm.mapCoeff Complex.imCLM α).1 x)
          ((SmoothForm.mapCoeff Complex.reCLM β).1 x) ∂dolbeaultMeasure E M) := by
  let _ : IsLocallyFiniteMeasure (dolbeaultMeasure E M) := isLocallyFiniteMeasure_dolbeaultMeasure
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hri : Integrable (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
      ((SmoothForm.mapCoeff Complex.reCLM α).1 x)
      ((SmoothForm.mapCoeff Complex.imCLM β).1 x)) (dolbeaultMeasure E M) :=
    (IsSmoothForm.contMDiff_alternatingFormInner (n := ∞)
      (SmoothForm.mapCoeff Complex.reCLM α).isSmoothForm
      (SmoothForm.mapCoeff Complex.imCLM β).isSmoothForm).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hir : Integrable (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
      ((SmoothForm.mapCoeff Complex.imCLM α).1 x)
      ((SmoothForm.mapCoeff Complex.reCLM β).1 x)) (dolbeaultMeasure E M) :=
    (IsSmoothForm.contMDiff_alternatingFormInner (n := ∞)
      (SmoothForm.mapCoeff Complex.imCLM α).isSmoothForm
      (SmoothForm.mapCoeff Complex.reCLM β).isSmoothForm).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [dolbeaultL2Inner]
  have h := Complex.imCLM.integral_comp_comm (integrable_hermitianFormInner α β)
  simp only [Complex.imCLM_apply] at h
  rw [← h, ← integral_sub hri hir]
  congr 1; funext x
  have har : (SmoothForm.mapCoeff Complex.reCLM α).1 x = reAlternating (α.1 x) := by
    ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hai : (SmoothForm.mapCoeff Complex.imCLM α).1 x = imAlternating (α.1 x) := by
    ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hbr : (SmoothForm.mapCoeff Complex.reCLM β).1 x = reAlternating (β.1 x) := by
    ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have hbi : (SmoothForm.mapCoeff Complex.imCLM β).1 x = imAlternating (β.1 x) := by
    ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  simp [har, hai, hbr, hbi]

/-- Type projections are self-adjoint for `dolbeaultL2Inner` under a Hermitian metric. -/
theorem dolbeaultL2Inner_typeProjection_left
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {k p q : ℕ} (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k ((ofComplexManifold E M).typeProjection p q α) β =
      dolbeaultL2Inner k α ((ofComplexManifold E M).typeProjection p q β) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [dolbeaultL2Inner, dolbeaultL2Inner]
  congr 1; funext x
  simpa only [SmoothAlmostComplexStructure.coe_typeProjection] using
    hermitianFormInner_typeProjection_left
      (fun v ↦ (ofComplexManifold E M).apply_apply x v) (hJ_iso x) p q (α.1 x) (β.1 x)

end GlobalL2

/-! ### Complex codifferential `d*` -/

section CodifferentialDef

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The real codifferential `d* : Ω^{k+1}(M, ℝ) →ₗ[ℝ] Ω^k(M, ℝ)`, extended by zero above the
dimension of `M`. -/
def codifferentialR (k : ℕ) :
    SmoothForm 𝓘(ℝ, E) M ℝ (k + 1) →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) M ℝ k :=
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  if h : k + 1 ≤ finrank ℝ E then
    SmoothForm.codifferential (Manifold.Orientation.mk (complexOrientationLift E M))
      (Nat.add_sub_of_le h)
  else 0

/-- The complex codifferential `d* : Ω^{k+1}(M, ℂ) →ₗ[ℂ] Ω^k(M, ℂ)`, acting componentwise on
real and imaginary parts. -/
def codifferentialC (k : ℕ) :
    SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ k where
  toFun β :=
    SmoothForm.mapCoeff Complex.ofRealCLM
        (codifferentialR k (SmoothForm.mapCoeff Complex.reCLM β)) +
      Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM
        (codifferentialR k (SmoothForm.mapCoeff Complex.imCLM β))
  map_add' β₁ β₂ := by
    simp only [map_add, smul_add]
    abel
  map_smul' c β := by
    have hre : SmoothForm.mapCoeff Complex.reCLM (c • β) =
        c.re • SmoothForm.mapCoeff Complex.reCLM β -
          c.im • SmoothForm.mapCoeff Complex.imCLM β := by
      refine Subtype.ext <| funext fun x ↦ ?_
      ext v
      simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.mul_re]
    have him : SmoothForm.mapCoeff Complex.imCLM (c • β) =
        c.re • SmoothForm.mapCoeff Complex.imCLM β +
          c.im • SmoothForm.mapCoeff Complex.reCLM β := by
      refine Subtype.ext <| funext fun x ↦ ?_
      ext v
      simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.mul_im]
    rw [hre, him]
    simp only [map_sub, map_add, map_smul, RingHom.id_apply]
    refine Subtype.ext <| funext fun x ↦ ?_
    ext v
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      Complex.real_smul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

@[simp]
theorem mapCoeff_re_codifferentialC {k : ℕ} (β : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    SmoothForm.mapCoeff Complex.reCLM (codifferentialC k β) =
      codifferentialR k (SmoothForm.mapCoeff Complex.reCLM β) := by
  refine Subtype.ext <| funext fun x ↦ ?_
  ext v
  simp [codifferentialC, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

@[simp]
theorem mapCoeff_im_codifferentialC {k : ℕ} (β : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    SmoothForm.mapCoeff Complex.imCLM (codifferentialC k β) =
      codifferentialR k (SmoothForm.mapCoeff Complex.imCLM β) := by
  refine Subtype.ext <| funext fun x ↦ ?_
  ext v
  simp [codifferentialC, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

/-- `codifferentialC` does not enlarge topological supports. -/
theorem tsupport_codifferentialC_subset {k : ℕ} (β : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) (codifferentialC k β).1 ⊆
      _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℂ) β.1 := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  have hts_codR (γ : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1)) :
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (codifferentialR k γ).1 ⊆
        _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ) γ.1 := by
    by_cases h : k + 1 ≤ finrank ℝ E
    · simpa [codifferentialR, h] using SmoothForm.tsupport_codifferential_subset
        (Manifold.Orientation.mk (complexOrientationLift E M)) (Nat.add_sub_of_le h) γ
    · exact closure_minimal (fun x hx ↦ (hx (by simp [codifferentialR, h]; rfl)).elim)
        (_root_.isClosed_tsupport _)
  have hts_re : _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (SmoothForm.mapCoeff Complex.reCLM β).1 ⊆
      _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℂ) β.1 :=
    closure_mono fun x hx hβx ↦ hx (by
      ext v
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hβx]
      rfl)
  have hts_im : _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (SmoothForm.mapCoeff Complex.imCLM β).1 ⊆
      _root_.tsupport (α := E [⋀^Fin (k + 1)]→L[ℝ] ℂ) β.1 :=
    closure_mono fun x hx hβx ↦ hx (by
      ext v
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hβx]
      rfl)
  have hsub : Function.support (M := E [⋀^Fin k]→L[ℝ] ℂ) (codifferentialC k β).1 ⊆
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
          (codifferentialR k (SmoothForm.mapCoeff Complex.reCLM β)).1 ∪
        _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
          (codifferentialR k (SmoothForm.mapCoeff Complex.imCLM β)).1 := by
    intro x hx
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have h1 : (codifferentialR k (SmoothForm.mapCoeff Complex.reCLM β)).1 x = 0 :=
      image_eq_zero_of_notMem_tsupport hnot.1
    have h2 : (codifferentialR k (SmoothForm.mapCoeff Complex.imCLM β)).1 x = 0 :=
      image_eq_zero_of_notMem_tsupport hnot.2
    refine hx ?_
    ext v
    simp [codifferentialC, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, h1, h2]
    rfl
  exact (closure_minimal hsub
    ((isClosed_tsupport _).union (isClosed_tsupport _))).trans
    (union_subset ((hts_codR _).trans hts_re) ((hts_codR _).trans hts_im))

end CodifferentialDef

section CodifferentialAdjoint

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Formal `L²`-adjointness of the real exterior derivative and `codifferentialR` for all
degrees `k`. -/
theorem integral_alternatingFormInner_mextDeriv_eq_codifferentialR {k : ℕ}
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) (β : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1)) :
    ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (k + 1)
        ((mextDerivₗ 𝓘(ℝ, E) k α).1 x) (β.1 x) ∂dolbeaultMeasure E M =
      ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
        (α.1 x) ((codifferentialR k β).1 x) ∂dolbeaultMeasure E M := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  by_cases h : k + 1 ≤ finrank ℝ E
  · have hcod : codifferentialR k β =
        SmoothForm.codifferential (Manifold.Orientation.mk (complexOrientationLift E M))
          (Nat.add_sub_of_le h) β := by
      simp [codifferentialR, h]
    rw [hcod]
    have hc1 : Continuous (fun x : M ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) (k + 1)
        ((mextDerivₗ 𝓘(ℝ, E) k α).1 x) (β.1 x)) :=
      (IsSmoothForm.contMDiff_alternatingFormInner (n := ∞)
        (mextDerivₗ 𝓘(ℝ, E) k α).isSmoothForm β.isSmoothForm).continuous
    have hc2 : Continuous (fun x : M ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, E) x) k
        (α.1 x) ((SmoothForm.codifferential (Manifold.Orientation.mk (complexOrientationLift E M))
          (Nat.add_sub_of_le h) β).1 x)) :=
      (IsSmoothForm.contMDiff_alternatingFormInner (n := ∞) α.isSmoothForm
        (SmoothForm.codifferential (Manifold.Orientation.mk (complexOrientationLift E M))
          (Nat.add_sub_of_le h) β).isSmoothForm).continuous
    dsimp only [dolbeaultMeasure]
    rw [← integralTopForm_smul_riemannianVolumeForm_eq_integral hc1,
      ← integralTopForm_smul_riemannianVolumeForm_eq_integral hc2]
    refine SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential
      (Manifold.Orientation.mk (complexOrientationLift E M)) (Nat.add_sub_of_le h) α β ?_
    left
    rw [mem_compactlySupportedForms]
    exact isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (subset_univ _)
  · have hlt : finrank ℝ E < k + 1 := Nat.lt_of_not_ge h
    have hβ : β = 0 := SmoothForm.eq_zero_of_finrank_lt hlt β
    subst hβ
    simp

/-- Formal `L²`-adjointness of the complex exterior derivative `d` and `codifferentialC`. -/
theorem dolbeaultL2Inner_mextDeriv_eq_codifferentialC {k : ℕ}
    (α : SmoothForm 𝓘(ℝ, E) M ℂ k) (β : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)) :
    dolbeaultL2Inner (k + 1) (mextDerivₗ 𝓘(ℝ, E) k α) β =
      dolbeaultL2Inner k α (codifferentialC k β) := by
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  apply Complex.ext
  · rw [dolbeaultL2Inner_re, dolbeaultL2Inner_re,
      ← SmoothForm.mextDerivₗ_mapCoeff, ← SmoothForm.mextDerivₗ_mapCoeff,
      mapCoeff_re_codifferentialC, mapCoeff_im_codifferentialC,
      integral_alternatingFormInner_mextDeriv_eq_codifferentialR,
      integral_alternatingFormInner_mextDeriv_eq_codifferentialR]
  · rw [dolbeaultL2Inner_im, dolbeaultL2Inner_im,
      ← SmoothForm.mextDerivₗ_mapCoeff, ← SmoothForm.mextDerivₗ_mapCoeff,
      mapCoeff_re_codifferentialC, mapCoeff_im_codifferentialC,
      integral_alternatingFormInner_mextDeriv_eq_codifferentialR,
      integral_alternatingFormInner_mextDeriv_eq_codifferentialR]

end CodifferentialAdjoint

/-! ### `∂bar^*` and the Dolbeault Laplacian `Δ_q` on `(0, q)`-forms -/

section DolbeaultLaplacianDef

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The formal `L²`-adjoint `∂bar^* : Ω^{0, q+1}(M) →ₗ[ℂ] Ω^{0, q}(M)`, obtained by projecting
`codifferentialC` onto type `(0, q)`. -/
def delBarAdj (q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1) →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) 0 q where
  toFun β :=
    ⟨(ofComplexManifold E M).typeProjection 0 q (codifferentialC (0 + q) β.1),
      ((ofComplexManifold E M).mem_typeForms 0 q _).mpr
        ((ofComplexManifold E M).isOfType_typeProjection rfl _)⟩
  map_add' β₁ β₂ := Subtype.ext (by simp)
  map_smul' c β := Subtype.ext (by simp)

@[simp]
theorem coe_delBarAdj (q : ℕ)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    (delBarAdj q β).1 =
      (ofComplexManifold E M).typeProjection 0 q (codifferentialC (0 + q) β.1) := by
  rfl

omit [FiniteDimensional ℂ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- `∂bar² = 0` on `(0, q)`-forms of a complex manifold. -/
@[simp]
theorem delBarType_delBarType_eq_zero {q : ℕ}
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    (ofComplexManifold E M).delBarType 0 (q + 1)
      ((ofComplexManifold E M).delBarType 0 q α) = 0 := by
  apply Subtype.ext
  simp [SmoothAlmostComplexStructure.delBar_delBar_ofComplexManifold]

/-- The Dolbeault Laplacian `Δ_q : Ω^{0, q}(M) →ₗ[ℂ] Ω^{0, q}(M)`, defined by `∂bar^* ∂bar` in
degree `0` and `∂bar^* ∂bar + ∂bar ∂bar^*` in degree `q + 1`. -/
def dolbeaultLaplacian : (q : ℕ) →
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) 0 q
  | 0 => (delBarAdj 0).comp ((ofComplexManifold E M).delBarType 0 0)
  | q + 1 =>
    (delBarAdj (q + 1)).comp ((ofComplexManifold E M).delBarType 0 (q + 1)) +
      ((ofComplexManifold E M).delBarType 0 q).comp (delBarAdj q)

@[simp]
theorem dolbeaultLaplacian_zero
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 0) :
    dolbeaultLaplacian 0 α =
      delBarAdj 0 ((ofComplexManifold E M).delBarType 0 0 α) := by
  rfl

@[simp]
theorem dolbeaultLaplacian_succ (q : ℕ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    dolbeaultLaplacian (q + 1) α =
      delBarAdj (q + 1) ((ofComplexManifold E M).delBarType 0 (q + 1) α) +
        (ofComplexManifold E M).delBarType 0 q (delBarAdj q α) := by
  rfl

/-- `∂bar` commutes with the Dolbeault Laplacian: `∂bar Δ_q = Δ_{q+1} ∂bar`. -/
theorem delBarType_dolbeaultLaplacian {q : ℕ}
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    (ofComplexManifold E M).delBarType 0 q (dolbeaultLaplacian q α) =
      dolbeaultLaplacian (q + 1) ((ofComplexManifold E M).delBarType 0 q α) := by
  cases q with
  | zero =>
    rw [dolbeaultLaplacian_zero, dolbeaultLaplacian_succ 0,
      delBarType_delBarType_eq_zero, map_zero]
    abel
  | succ q =>
    rw [dolbeaultLaplacian_succ, dolbeaultLaplacian_succ, map_add,
      delBarType_delBarType_eq_zero, delBarType_delBarType_eq_zero, map_zero]
    abel

omit [FiniteDimensional ℂ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- `∂bar` does not enlarge topological supports. -/
theorem tsupport_delBarType_subset {q : ℕ}
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    _root_.tsupport (α := E [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ)
        ((ofComplexManifold E M).delBarType 0 q α).1.1 ⊆
      _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ) α.1.1 := by
  have hα : α.1.IsOfType (ofComplexManifold E M) 0 q :=
    ((ofComplexManifold E M).mem_typeForms 0 q α.1).mp α.2
  rw [SmoothAlmostComplexStructure.coe_delBarType, hα.delBar_eq]
  have htp : _root_.tsupport (α := E [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ)
      ((ofComplexManifold E M).typeProjection 0 (q + 1)
        (mextDerivₗ 𝓘(ℝ, E) (0 + q) α.1)).1 ⊆
      _root_.tsupport (α := E [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ)
        (mextDerivₗ 𝓘(ℝ, E) (0 + q) α.1).1 :=
    closure_mono fun x hx h0 ↦ hx (by
      rw [SmoothAlmostComplexStructure.coe_typeProjection]
      have h0' : (mextDerivₗ 𝓘(ℝ, E) (0 + q) α.1).1 x =
          (0 : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ) := h0
      exact (congrArg (((ofComplexManifold E M).toEndomorphism x).typeProjection 0 (q + 1))
        h0').trans (map_zero _))
  refine htp.trans ?_
  rw [mextDerivₗ_apply]
  exact RoughForm.tsupport_mextDeriv_subset (I := 𝓘(ℝ, E))
    (α.1.1 : RoughForm 𝓘(ℝ, E) M ℂ (0 + q))

/-- `∂bar^*` does not enlarge topological supports. -/
theorem tsupport_delBarAdj_subset {q : ℕ}
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ) (delBarAdj q β).1.1 ⊆
      _root_.tsupport (α := E [⋀^Fin (0 + (q + 1))]→L[ℝ] ℂ) β.1.1 := by
  rw [coe_delBarAdj]
  have htp : _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ)
      ((ofComplexManifold E M).typeProjection 0 q
        (codifferentialC (0 + q) β.1)).1 ⊆
      _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ)
        (codifferentialC (0 + q) β.1).1 :=
    closure_mono fun x hx h0 ↦ hx (by
      rw [SmoothAlmostComplexStructure.coe_typeProjection]
      have h0' : (codifferentialC (0 + q) β.1).1 x =
          (0 : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (0 + q)]→L[ℝ] ℂ) := h0
      exact (congrArg (((ofComplexManifold E M).toEndomorphism x).typeProjection 0 q)
        h0').trans (map_zero _))
  exact htp.trans (tsupport_codifferentialC_subset β.1)

/-- The Dolbeault Laplacian `Δ_q` is a local operator: it does not enlarge topological supports. -/
theorem tsupport_dolbeaultLaplacian_subset {q : ℕ}
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ) (dolbeaultLaplacian q α).1.1 ⊆
      _root_.tsupport (α := E [⋀^Fin (0 + q)]→L[ℝ] ℂ) α.1.1 := by
  cases q with
  | zero =>
    rw [dolbeaultLaplacian_zero]
    exact (tsupport_delBarAdj_subset _).trans (tsupport_delBarType_subset _)
  | succ q =>
    rw [dolbeaultLaplacian_succ]
    have h1 := (tsupport_delBarAdj_subset ((ofComplexManifold E M).delBarType 0 (q + 1) α)).trans
      (tsupport_delBarType_subset α)
    have h2 := (tsupport_delBarType_subset (delBarAdj q α)).trans
      (tsupport_delBarAdj_subset α)
    exact (tsupport_add _ _).trans (union_subset h1 h2)

end DolbeaultLaplacianDef

section DolbeaultLaplacianAdjoint

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- `∂bar^*` is the exact formal `L²`-adjoint of `∂bar` on `(0, q)`-forms under a Hermitian
metric. -/
theorem dolbeaultL2Inner_delBarType_eq_delBarAdj
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    dolbeaultL2Inner (0 + (q + 1)) ((ofComplexManifold E M).delBarType 0 q α).1 β.1 =
      dolbeaultL2Inner (0 + q) α.1 (delBarAdj q β).1 := by
  have hα : α.1.IsOfType (ofComplexManifold E M) 0 q :=
    ((ofComplexManifold E M).mem_typeForms 0 q α.1).mp α.2
  have hβ : β.1.IsOfType (ofComplexManifold E M) 0 (q + 1) :=
    ((ofComplexManifold E M).mem_typeForms 0 (q + 1) β.1).mp β.2
  rw [SmoothAlmostComplexStructure.coe_delBarType, hα.delBar_eq,
    dolbeaultL2Inner_typeProjection_left hJ_iso, hβ.typeProjection_self]
  change dolbeaultL2Inner ((0 + q) + 1) (mextDerivₗ 𝓘(ℝ, E) (0 + q) α.1) β.1 = _
  rw [dolbeaultL2Inner_mextDeriv_eq_codifferentialC, coe_delBarAdj,
    ← dolbeaultL2Inner_typeProjection_left hJ_iso, hα.typeProjection_self]

/-- Conjugate form of `∂bar`/`∂bar^*` formal adjointness: `⟨α, ∂bar β⟩ = ⟨∂bar^* α, β⟩`. -/
theorem dolbeaultL2Inner_eq_delBarAdj_left
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1))
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    dolbeaultL2Inner (0 + (q + 1)) α.1 ((ofComplexManifold E M).delBarType 0 q β).1 =
      dolbeaultL2Inner (0 + q) (delBarAdj q α).1 β.1 := by
  rw [← dolbeaultL2Inner_conj_symm, dolbeaultL2Inner_delBarType_eq_delBarAdj hJ_iso,
    dolbeaultL2Inner_conj_symm]

/-- `(∂bar^*)² = 0` on `(0, q + 2)`-forms under a Hermitian metric. -/
theorem delBarAdj_delBarAdj_eq_zero
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 2)) :
    delBarAdj q (delBarAdj (q + 1) β) = 0 := by
  apply Subtype.ext
  rw [Submodule.coe_zero, ← dolbeaultL2NormSq_eq_zero]
  have hinner : dolbeaultL2Inner (0 + q)
      (delBarAdj q (delBarAdj (q + 1) β)).1 (delBarAdj q (delBarAdj (q + 1) β)).1 = 0 := by
    rw [← dolbeaultL2Inner_delBarType_eq_delBarAdj hJ_iso,
      ← dolbeaultL2Inner_delBarType_eq_delBarAdj hJ_iso,
      delBarType_delBarType_eq_zero]
    simp
  rw [dolbeaultL2NormSq, hinner, Complex.zero_re]

/-- Green's identity for `Δ_0`: `⟨α, Δ_0 β⟩ = ⟨∂bar α, ∂bar β⟩`. -/
theorem dolbeaultL2Inner_dolbeaultLaplacian_zero
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (α β : (ofComplexManifold E M).typeForms (F := ℂ) 0 0) :
    dolbeaultL2Inner (0 + 0) α.1 (dolbeaultLaplacian 0 β).1 =
      dolbeaultL2Inner (0 + 1) ((ofComplexManifold E M).delBarType 0 0 α).1
        ((ofComplexManifold E M).delBarType 0 0 β).1 := by
  rw [dolbeaultLaplacian_zero, ← dolbeaultL2Inner_delBarType_eq_delBarAdj hJ_iso]

/-- Green's identity for `Δ_{q+1}`: `⟨α, Δ_{q+1} β⟩ = ⟨∂bar α, ∂bar β⟩ + ⟨∂bar^* α, ∂bar^* β⟩`. -/
theorem dolbeaultL2Inner_dolbeaultLaplacian_succ
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (α β : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    dolbeaultL2Inner (0 + (q + 1)) α.1 (dolbeaultLaplacian (q + 1) β).1 =
      dolbeaultL2Inner (0 + (q + 2)) ((ofComplexManifold E M).delBarType 0 (q + 1) α).1
          ((ofComplexManifold E M).delBarType 0 (q + 1) β).1 +
        dolbeaultL2Inner (0 + q) (delBarAdj q α).1 (delBarAdj q β).1 := by
  rw [dolbeaultLaplacian_succ, Submodule.coe_add, dolbeaultL2Inner_add_right,
    ← dolbeaultL2Inner_delBarType_eq_delBarAdj hJ_iso,
    dolbeaultL2Inner_eq_delBarAdj_left hJ_iso α (delBarAdj q β)]

/-- `Δ_q` is formally self-adjoint for `dolbeaultL2Inner`. -/
theorem dolbeaultL2Inner_dolbeaultLaplacian_symm
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (α β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    dolbeaultL2Inner (0 + q) (dolbeaultLaplacian q α).1 β.1 =
      dolbeaultL2Inner (0 + q) α.1 (dolbeaultLaplacian q β).1 := by
  cases q with
  | zero =>
    rw [← dolbeaultL2Inner_conj_symm, dolbeaultL2Inner_dolbeaultLaplacian_zero hJ_iso,
      dolbeaultL2Inner_conj_symm, dolbeaultL2Inner_dolbeaultLaplacian_zero hJ_iso]
  | succ q =>
    rw [← dolbeaultL2Inner_conj_symm, dolbeaultL2Inner_dolbeaultLaplacian_succ hJ_iso,
      map_add, dolbeaultL2Inner_conj_symm, dolbeaultL2Inner_conj_symm,
      dolbeaultL2Inner_dolbeaultLaplacian_succ hJ_iso]

/-- Quadratic energy formula for `Δ_0`. -/
theorem dolbeaultL2Inner_dolbeaultLaplacian_self_zero
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 0) :
    (dolbeaultL2Inner (0 + 0) α.1 (dolbeaultLaplacian 0 α).1).re =
      dolbeaultL2NormSq (0 + 1) ((ofComplexManifold E M).delBarType 0 0 α).1 := by
  rw [dolbeaultL2Inner_dolbeaultLaplacian_zero hJ_iso, dolbeaultL2NormSq]

/-- Quadratic energy formula for `Δ_{q+1}`. -/
theorem dolbeaultL2Inner_dolbeaultLaplacian_self_succ
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    (dolbeaultL2Inner (0 + (q + 1)) α.1 (dolbeaultLaplacian (q + 1) α).1).re =
      dolbeaultL2NormSq (0 + (q + 2)) ((ofComplexManifold E M).delBarType 0 (q + 1) α).1 +
        dolbeaultL2NormSq (0 + q) (delBarAdj q α).1 := by
  rw [dolbeaultL2Inner_dolbeaultLaplacian_succ hJ_iso, Complex.add_re]
  rfl

/-- `Δ_q` is nonnegative on `L²`. -/
theorem dolbeaultL2Inner_dolbeaultLaplacian_self_nonneg
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    0 ≤ (dolbeaultL2Inner (0 + q) α.1 (dolbeaultLaplacian q α).1).re := by
  cases q with
  | zero =>
    rw [dolbeaultL2Inner_dolbeaultLaplacian_self_zero hJ_iso]
    exact dolbeaultL2NormSq_nonneg _
  | succ q =>
    rw [dolbeaultL2Inner_dolbeaultLaplacian_self_succ hJ_iso]
    exact add_nonneg (dolbeaultL2NormSq_nonneg _) (dolbeaultL2NormSq_nonneg _)

/-- Harmonic `(0, 0)`-forms are precisely the `∂bar`-closed ones. -/
theorem dolbeaultLaplacian_zero_eq_zero_iff
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 0) :
    dolbeaultLaplacian 0 α = 0 ↔ (ofComplexManifold E M).delBarType 0 0 α = 0 := by
  constructor
  · intro h
    have h0 : dolbeaultL2NormSq (0 + 1) ((ofComplexManifold E M).delBarType 0 0 α).1 = 0 := by
      rw [← dolbeaultL2Inner_dolbeaultLaplacian_self_zero hJ_iso, h]
      simp
    exact Subtype.ext (dolbeaultL2NormSq_eq_zero.mp h0)
  · intro h
    rw [dolbeaultLaplacian_zero, h, map_zero]

/-- Harmonic `(0, q+1)`-forms are precisely those annihilated by both `∂bar` and `∂bar^*`. -/
theorem dolbeaultLaplacian_succ_eq_zero_iff
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    dolbeaultLaplacian (q + 1) α = 0 ↔
      (ofComplexManifold E M).delBarType 0 (q + 1) α = 0 ∧ delBarAdj q α = 0 := by
  constructor
  · intro h
    have h0 : dolbeaultL2NormSq (0 + (q + 2)) ((ofComplexManifold E M).delBarType 0 (q + 1) α).1 +
        dolbeaultL2NormSq (0 + q) (delBarAdj q α).1 = 0 := by
      rw [← dolbeaultL2Inner_dolbeaultLaplacian_self_succ hJ_iso, h]
      simp
    rcases (add_eq_zero_iff_of_nonneg (dolbeaultL2NormSq_nonneg _)
        (dolbeaultL2NormSq_nonneg _)).mp h0 with ⟨h1, h2⟩
    exact ⟨Subtype.ext (dolbeaultL2NormSq_eq_zero.mp h1),
      Subtype.ext (dolbeaultL2NormSq_eq_zero.mp h2)⟩
  · rintro ⟨h1, h2⟩
    rw [dolbeaultLaplacian_succ, h1, h2, map_zero, map_zero, add_zero]

/-- `∂bar^*` commutes with the Dolbeault Laplacian: `∂bar^* Δ_{q+1} = Δ_q ∂bar^*`. -/
theorem delBarAdj_dolbeaultLaplacian
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    delBarAdj q (dolbeaultLaplacian (q + 1) α) =
      dolbeaultLaplacian q (delBarAdj q α) := by
  cases q with
  | zero =>
    rw [dolbeaultLaplacian_succ 0, map_add, delBarAdj_delBarAdj_eq_zero hJ_iso,
      dolbeaultLaplacian_zero]
    abel
  | succ q =>
    rw [dolbeaultLaplacian_succ, dolbeaultLaplacian_succ, map_add,
      delBarAdj_delBarAdj_eq_zero hJ_iso, delBarAdj_delBarAdj_eq_zero hJ_iso, map_zero]
    abel

end DolbeaultLaplacianAdjoint

/-! ### Smooth cutoffs, Leibniz rules, and commutator energy identity -/

section CutoffLeibnizDef

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Multiplication of a smooth complex `k`-form by a smooth real-valued function. -/
def smulFunForm {k : ℕ} (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) :
    SmoothForm 𝓘(ℝ, E) M ℂ k →ₗ[ℂ] SmoothForm 𝓘(ℝ, E) M ℂ k where
  toFun α := ⟨fun x ↦ θ x • α.1 x, (α.isSmoothForm.fun_smul hθ).mem_smoothBundleForms⟩
  map_add' α₁ α₂ := Subtype.ext <| funext fun x ↦ by simp [smul_add]
  map_smul' c α := Subtype.ext <| funext fun x ↦ smul_comm (θ x) c (α.1 x)

@[simp]
theorem coe_smulFunForm {k : ℕ} (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ)
    (α : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    (smulFunForm θ hθ α).1 x = θ x • α.1 x := by
  rfl

/-- Multiplication by a smooth real-valued function preserves `(0, q)`-forms. -/
def smulFunType {q : ℕ} (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 q →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) 0 q where
  toFun α := ⟨smulFunForm θ hθ α.1, by
    rw [SmoothAlmostComplexStructure.mem_typeForms, SmoothForm.isOfType_iff_forall]
    refine ⟨rfl, fun x ↦ ?_⟩
    have hαx := (((ofComplexManifold E M).mem_typeForms 0 q α.1).mp α.2).apply x
    rw [coe_smulFunForm, ← Complex.coe_smul]
    exact hαx.smul (θ x : ℂ)⟩
  map_add' α₁ α₂ := Subtype.ext (map_add _ _ _)
  map_smul' c α := Subtype.ext (map_smul _ _ _)

@[simp]
theorem coe_smulFunType {q : ℕ} (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    (smulFunType θ hθ α).1 = smulFunForm θ hθ α.1 := by
  rfl

end CutoffLeibnizDef

section CutoffLeibnizRiem

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Exterior derivative Leibniz rule for a smooth real cutoff `θ` times a complex `k`-form `α`:
`d(θ • α) = (∇θ)^♭ ∧ α + θ • dα`. -/
theorem mextDeriv_smulFunForm {k : ℕ} (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ)
    (α : SmoothForm 𝓘(ℝ, E) M ℂ k) (x : M) :
    (mextDerivₗ 𝓘(ℝ, E) k (smulFunForm θ hθ α)).1 x =
      wedgeLeftC (Manifold.mgradient 𝓘(ℝ, E) θ x) (α.1 x) +
        θ x • (mextDerivₗ 𝓘(ℝ, E) k α).1 x := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hreal (γ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
      mextDeriv (fun y ↦ θ y • γ.1 y) x =
        wedgeLeftR (Manifold.mgradient 𝓘(ℝ, E) θ x) (γ.1 x) + θ x • mextDeriv γ.1 x := by
    ext v
    have hleib := mextDeriv_fun_smul (I := 𝓘(ℝ, E)) (x := x)
      ((hθ x).mdifferentiableAt (by simp)) (γ.mdifferentiableAt x) v
    rw [hleib, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
    congr 1
    rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', mextDeriv_ofFunction]
    have hcast : (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) =
        (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) := by
      funext i; rfl
    rw [hcast]
    have halt := ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply
      (mvfderiv 𝓘(ℝ, E) θ x) (γ.1 x) v
    have hpw : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ (0 : Fin 1)
          (mvfderiv 𝓘(ℝ, E) θ x)) (γ.1 x) (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) =
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.lsmul ℝ ℝ)
          (ContinuousLinearMap.lsmul ℝ ℝ).continuous₂
          (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ (0 : Fin 1)
            (mvfderiv 𝓘(ℝ, E) θ x)) (γ.1 x) (v ∘ Fin.cast (show 1 + k = k + 1 by omega)) := by
      simp only [ContinuousAlternatingMap.pairedWedge_apply]
      congr 2
    rw [hpw, ← halt, ContinuousAlternatingMap.alternatizeUncurryFin_apply, wedgeLeftR_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
      zsmul_eq_mul, smul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Manifold.inner_mgradient]
    ring
  have hre_map : RoughForm.mapCoeff Complex.reCLM (smulFunForm θ hθ α).1 =
      fun y ↦ θ y • (SmoothForm.mapCoeff Complex.reCLM α).1 y := by
    funext y; ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  have him_map : RoughForm.mapCoeff Complex.imCLM (smulFunForm θ hθ α).1 =
      fun y ↦ θ y • (SmoothForm.mapCoeff Complex.imCLM α).1 y := by
    funext y; ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
  ext v
  apply Complex.ext
  · have h1 := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1) ↦ η.1 x v)
      (SmoothForm.mextDerivₗ_mapCoeff Complex.reCLM (smulFunForm θ hθ α))
    have h2 := congrArg (fun η ↦ η v) (hreal (SmoothForm.mapCoeff Complex.reCLM α))
    have h3 := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1) ↦ η.1 x v)
      (SmoothForm.mextDerivₗ_mapCoeff Complex.reCLM α)
    simp only [mextDerivₗ_apply, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply, Complex.reCLM_apply] at h1 h3
    rw [hre_map] at h1
    rw [mextDerivₗ_apply, mextDerivₗ_apply, ← h1, h2, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hare : (SmoothForm.mapCoeff Complex.reCLM α).1 x = reAlternating (α.1 x) := by
      ext w; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    rw [hare, SmoothForm.coe_mapCoeff, h3]
    simp [← reAlternating_apply]
  · have h1 := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1) ↦ η.1 x v)
      (SmoothForm.mextDerivₗ_mapCoeff Complex.imCLM (smulFunForm θ hθ α))
    have h2 := congrArg (fun η ↦ η v) (hreal (SmoothForm.mapCoeff Complex.imCLM α))
    have h3 := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℝ (k + 1) ↦ η.1 x v)
      (SmoothForm.mextDerivₗ_mapCoeff Complex.imCLM α)
    simp only [mextDerivₗ_apply, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply, Complex.imCLM_apply] at h1 h3
    rw [him_map] at h1
    rw [mextDerivₗ_apply, mextDerivₗ_apply, ← h1, h2, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have haim : (SmoothForm.mapCoeff Complex.imCLM α).1 x = imAlternating (α.1 x) := by
      ext w; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    rw [haim, SmoothForm.coe_mapCoeff, h3]
    simp [← imAlternating_apply]

/-- Pointwise formula for the commutator `[∂bar, θ] α = ∂bar(θ • α) - θ • ∂bar α`: it equals
`wedgeZeroOne (J x) (mgradient θ x) (α x)`. -/
theorem delBarType_smulFunType_sub_apply
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) (x : M) :
    ((ofComplexManifold E M).delBarType 0 q (smulFunType θ hθ α) -
      smulFunType θ hθ ((ofComplexManifold E M).delBarType 0 q α)).1.1 x =
      wedgeZeroOne ((ofComplexManifold E M).toEndomorphism x)
        (Manifold.mgradient 𝓘(ℝ, E) θ x) (α.1.1 x) := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hα : α.1.IsOfType (ofComplexManifold E M) 0 q :=
    ((ofComplexManifold E M).mem_typeForms 0 q α.1).mp α.2
  have hθα : (smulFunType θ hθ α).1.IsOfType (ofComplexManifold E M) 0 q :=
    ((ofComplexManifold E M).mem_typeForms 0 q _).mp (smulFunType θ hθ α).2
  have hsq : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (ofComplexManifold E M).toEndomorphism x
        ((ofComplexManifold E M).toEndomorphism x v) = -v :=
    fun v ↦ (ofComplexManifold E M).apply_apply x v
  rw [Submodule.coe_sub, Submodule.coe_sub, Pi.sub_apply,
    SmoothAlmostComplexStructure.coe_delBarType, hθα.delBar_eq,
    coe_smulFunType, coe_smulFunType, coe_smulFunForm,
    SmoothAlmostComplexStructure.coe_delBarType, hα.delBar_eq,
    SmoothAlmostComplexStructure.coe_typeProjection,
    SmoothAlmostComplexStructure.coe_typeProjection]
  dsimp only
  rw [mextDeriv_smulFunForm, map_add, ← Complex.coe_smul, map_smul, Complex.coe_smul,
    add_sub_cancel_right]
  have h0q : (α.1.1 x).IsOfType ((ofComplexManifold E M).toEndomorphism x) 0 (0 + q) := by
    simpa using hα.apply x
  have hw := wedgeZeroOne_eq_typeProjection hsq (hJ_iso x) h0q (Manifold.mgradient 𝓘(ℝ, E) θ x)
  simpa using hw.symm

/-- Smooth `(0, q)`-form obtained by pointwise `(0, 1)`-contraction with `mgradient θ`. -/
def interiorZeroOneType
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) (q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1) →ₗ[ℂ]
      (ofComplexManifold E M).typeForms (F := ℂ) 0 q where
  toFun β :=
    ⟨⟨fun x ↦ interiorZeroOne ((ofComplexManifold E M).toEndomorphism x)
        (Manifold.mgradient 𝓘(ℝ, E) θ x) (β.1.1 x), by
      let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
      let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
        simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
      have hgrad : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
          (fun y ↦ (⟨y, Manifold.mgradient 𝓘(ℝ, E) θ y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
        Manifold.contMDiff_mgradient (I := 𝓘(ℝ, E)) (n := ∞) (by simpa using hθ)
      have hJgrad : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞
          (fun y ↦ (⟨y, (ofComplexManifold E M) y (Manifold.mgradient 𝓘(ℝ, E) θ y)⟩ :
            TangentBundle 𝓘(ℝ, E) M)) :=
        (ofComplexManifold E M).contMDiff_apply hgrad
      let φ : RoughForm 𝓘(ℝ, E) M ℂ (0 + (q + 1)) := β.1.1
      have h1 : IsSmoothForm 𝓘(ℝ, E) ∞ (φ.interior (Manifold.mgradient 𝓘(ℝ, E) θ)) :=
        β.1.isSmoothForm.interior hgrad
      have h2 : IsSmoothForm 𝓘(ℝ, E) ∞
          (φ.interior (fun y ↦ (ofComplexManifold E M) y (Manifold.mgradient 𝓘(ℝ, E) θ y))) :=
        β.1.isSmoothForm.interior hJgrad
      have h2I : IsSmoothForm 𝓘(ℝ, E) ∞
          (RoughForm.mapCoeff (Complex.I • ContinuousLinearMap.id ℝ ℂ)
            (φ.interior (fun y ↦
              (ofComplexManifold E M) y (Manifold.mgradient 𝓘(ℝ, E) θ y)))) :=
        h2.mapCoeff _
      have hcomb := (h1.add h2I).smul (2 : ℝ)⁻¹
      have heq : (2 : ℝ)⁻¹ • (φ.interior (Manifold.mgradient 𝓘(ℝ, E) θ) +
          RoughForm.mapCoeff (Complex.I • ContinuousLinearMap.id ℝ ℂ)
            (φ.interior (fun y ↦
              (ofComplexManifold E M) y (Manifold.mgradient 𝓘(ℝ, E) θ y)))) =
          fun x ↦ interiorZeroOne ((ofComplexManifold E M).toEndomorphism x)
            (Manifold.mgradient 𝓘(ℝ, E) θ x) (β.1.1 x) := by
        funext x; ext v
        have hcons (u : TangentSpace 𝓘(ℝ, E) x) : Matrix.vecCons u v = Fin.cons u v :=
          funext fun i ↦ by cases i using Fin.cases <;> rfl
        simp [φ, interiorZeroOne_apply, interiorLeftC_apply, RoughForm.mapCoeff_apply,
          RoughForm.interior_apply, Complex.real_smul, hcons]
      exact (by rwa [← heq] : IsSmoothForm 𝓘(ℝ, E) ∞ _).mem_smoothBundleForms⟩, by
      let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
      rw [SmoothAlmostComplexStructure.mem_typeForms, SmoothForm.isOfType_iff_forall]
      refine ⟨rfl, fun x ↦ ?_⟩
      have hsq : ∀ v : TangentSpace 𝓘(ℝ, E) x,
          (ofComplexManifold E M).toEndomorphism x
            ((ofComplexManifold E M).toEndomorphism x v) = -v :=
        fun v ↦ (ofComplexManifold E M).apply_apply x v
      have hβx : (β.1.1 x).IsOfType ((ofComplexManifold E M).toEndomorphism x) 0 ((0 + q) + 1) := by
        simpa using (((ofComplexManifold E M).mem_typeForms 0 (q + 1) β.1).mp β.2).apply x
      simpa using isOfType_interiorZeroOne hsq (hJ_iso x) hβx (Manifold.mgradient 𝓘(ℝ, E) θ x)⟩
  map_add' β₁ β₂ := Subtype.ext <| Subtype.ext <| funext fun x ↦ map_add _ _ _
  map_smul' c β := Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
    exact map_smul _ c (β.1.1 x)

@[simp]
theorem coe_interiorZeroOneType
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) (q : ℕ)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) (x : M) :
    (interiorZeroOneType hJ_iso θ hθ q β).1.1 x =
      interiorZeroOne ((ofComplexManifold E M).toEndomorphism x)
        (Manifold.mgradient 𝓘(ℝ, E) θ x) (β.1.1 x) := by
  rfl

end CutoffLeibnizRiem

section CutoffLeibnizL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [T2Space M] in
/-- Multiplication by a smooth real-valued function is formally self-adjoint for `L²`. -/
theorem dolbeaultL2Inner_smulFunForm_left {k : ℕ} (θ : M → ℝ)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ) (α β : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    dolbeaultL2Inner k (smulFunForm θ hθ α) β = dolbeaultL2Inner k α (smulFunForm θ hθ β) := by
  rw [dolbeaultL2Inner, dolbeaultL2Inner]
  congr 1; funext x
  rw [coe_smulFunForm, coe_smulFunForm, ← Complex.coe_smul, ← Complex.coe_smul,
    hermitianFormInner_smul_left, hermitianFormInner_smul_right, Complex.conj_ofReal]

/-- Leibniz rule for `∂bar^*` by `L²`-duality:
`∂bar^*(θ • β) = θ • ∂bar^* β - interiorZeroOne (J) (∇θ) β`. -/
theorem delBarAdj_smulFunType
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    delBarAdj q (smulFunType θ hθ β) =
      smulFunType θ hθ (delBarAdj q β) - interiorZeroOneType hJ_iso θ hθ q β := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let δ : (ofComplexManifold E M).typeForms (F := ℂ) 0 q :=
    delBarAdj q (smulFunType θ hθ β) -
      (smulFunType θ hθ (delBarAdj q β) - interiorZeroOneType hJ_iso θ hθ q β)
  suffices hδ : δ = 0 from sub_eq_zero.mp hδ
  have horth : ∀ α : (ofComplexManifold E M).typeForms (F := ℂ) 0 q,
      dolbeaultL2Inner (0 + q) α.1 δ.1 = 0 := by
    intro α
    have h1 : dolbeaultL2Inner (0 + q) α.1
        (delBarAdj q (smulFunType θ hθ β) - smulFunType θ hθ (delBarAdj q β)).1 =
        -dolbeaultL2Inner (0 + (q + 1))
          ((ofComplexManifold E M).delBarType 0 q (smulFunType θ hθ α) -
            smulFunType θ hθ ((ofComplexManifold E M).delBarType 0 q α)).1 β.1 := by
      have ht1 : dolbeaultL2Inner (0 + q) α.1 (delBarAdj q (smulFunType θ hθ β)).1 =
          dolbeaultL2Inner (0 + (q + 1))
            (smulFunType θ hθ ((ofComplexManifold E M).delBarType 0 q α)).1 β.1 := by
        rw [← dolbeaultL2Inner_delBarType_eq_delBarAdj hJ_iso α (smulFunType θ hθ β),
          coe_smulFunType, ← dolbeaultL2Inner_smulFunForm_left, coe_smulFunType]
      have ht2 : dolbeaultL2Inner (0 + q) α.1 (smulFunType θ hθ (delBarAdj q β)).1 =
          dolbeaultL2Inner (0 + (q + 1))
            ((ofComplexManifold E M).delBarType 0 q (smulFunType θ hθ α)).1 β.1 := by
        rw [coe_smulFunType, ← dolbeaultL2Inner_smulFunForm_left,
          ← coe_smulFunType (α := α),
          ← dolbeaultL2Inner_delBarType_eq_delBarAdj hJ_iso (smulFunType θ hθ α) β]
      rw [Submodule.coe_sub, dolbeaultL2Inner_sub_right, Submodule.coe_sub,
        dolbeaultL2Inner_sub_left, ht1, ht2]
      ring
    have h2 : dolbeaultL2Inner (0 + (q + 1))
        ((ofComplexManifold E M).delBarType 0 q (smulFunType θ hθ α) -
          smulFunType θ hθ ((ofComplexManifold E M).delBarType 0 q α)).1 β.1 =
        dolbeaultL2Inner (0 + q) α.1 (interiorZeroOneType hJ_iso θ hθ q β).1 := by
      rw [dolbeaultL2Inner, dolbeaultL2Inner]
      congr 1; funext x
      rw [delBarType_smulFunType_sub_apply hJ_iso, coe_interiorZeroOneType]
      exact hermitianFormInner_wedgeZeroOne ((ofComplexManifold E M).toEndomorphism x)
        (Manifold.mgradient 𝓘(ℝ, E) θ x) (α.1.1 x) (β.1.1 x)
    have hδ_eq : δ = (delBarAdj q (smulFunType θ hθ β) - smulFunType θ hθ (delBarAdj q β)) +
        interiorZeroOneType hJ_iso θ hθ q β := by
      dsimp only [δ]; abel
    rw [hδ_eq, Submodule.coe_add, dolbeaultL2Inner_add_right, h1, h2, neg_add_cancel]
  apply Subtype.ext
  rw [Submodule.coe_zero, ← dolbeaultL2NormSq_eq_zero]
  simp [dolbeaultL2NormSq, horth δ]

omit [T2Space M] in
/-- Commutator `L²`-energy identity in degree `(0, 0)`:
`‖[∂bar, θ] α‖² = ½ ∫_M ‖∇θ‖² |α|² dV`. -/
theorem dolbeaultL2NormSq_commutator_zero
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 0) :
    dolbeaultL2NormSq (0 + 1)
        ((ofComplexManifold E M).delBarType 0 0 (smulFunType θ hθ α) -
          smulFunType θ hθ ((ofComplexManifold E M).delBarType 0 0 α)).1 =
      (2 : ℝ)⁻¹ * ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) θ x‖ ^ 2 *
        hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + 0) (α.1.1 x) ∂dolbeaultMeasure E M := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [dolbeaultL2NormSq_eq_integral, ← integral_const_mul]
  congr 1; funext x
  rw [delBarType_smulFunType_sub_apply hJ_iso,
    hermitianFormNormSq_wedgeZeroOne_zero
      (fun v ↦ (ofComplexManifold E M).apply_apply x v) (hJ_iso x), mul_assoc]

/-- Commutator `L²`-energy identity in degree `(0, q + 1)`:
`‖[∂bar, θ] α‖² + ‖[∂bar^*, θ] α‖² = ½ ∫_M ‖∇θ‖² |α|² dV`. -/
theorem dolbeaultL2NormSq_commutator_succ
    (hJ_iso : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {q : ℕ} (θ : M → ℝ) (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ θ)
    (α : (ofComplexManifold E M).typeForms (F := ℂ) 0 (q + 1)) :
    dolbeaultL2NormSq (0 + (q + 2))
        ((ofComplexManifold E M).delBarType 0 (q + 1) (smulFunType θ hθ α) -
          smulFunType θ hθ ((ofComplexManifold E M).delBarType 0 (q + 1) α)).1 +
      dolbeaultL2NormSq (0 + q)
        (delBarAdj q (smulFunType θ hθ α) - smulFunType θ hθ (delBarAdj q α)).1 =
      (2 : ℝ)⁻¹ * ∫ x, ‖Manifold.mgradient 𝓘(ℝ, E) θ x‖ ^ 2 *
        hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + (q + 1)) (α.1.1 x)
        ∂dolbeaultMeasure E M := by
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  rw [dolbeaultL2NormSq_eq_integral, dolbeaultL2NormSq_eq_integral,
    ← integral_add (integrable_hermitianFormNormSq _) (integrable_hermitianFormNormSq _),
    ← integral_const_mul]
  congr 1; funext x
  have hsub : delBarAdj q (smulFunType θ hθ α) - smulFunType θ hθ (delBarAdj q α) =
      -interiorZeroOneType hJ_iso θ hθ q α := by
    rw [delBarAdj_smulFunType hJ_iso]
    abel
  have hneg : hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q)
      ((delBarAdj q (smulFunType θ hθ α) - smulFunType θ hθ (delBarAdj q α)).1.1 x) =
      hermitianFormNormSq (TangentSpace 𝓘(ℝ, E) x) (0 + q)
        (interiorZeroOne ((ofComplexManifold E M).toEndomorphism x)
          (Manifold.mgradient 𝓘(ℝ, E) θ x) (α.1.1 x)) := by
    rw [hsub, Submodule.coe_neg, Submodule.coe_neg, Pi.neg_apply, ← neg_one_smul ℂ,
      hermitianFormNormSq_smul, norm_neg, norm_one, one_pow, one_mul, coe_interiorZeroOneType]
  rw [delBarType_smulFunType_sub_apply hJ_iso, hneg]
  have hkey := hermitianFormNormSq_wedgeZeroOne_add_interiorZeroOne (k := 0 + q)
    (fun v ↦ (ofComplexManifold E M).apply_apply x v) (hJ_iso x)
    (Manifold.mgradient 𝓘(ℝ, E) θ x) (α.1.1 x)
  rw [mul_assoc] at hkey
  exact hkey

end CutoffLeibnizL2

end TauCeti
