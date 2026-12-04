/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.CurveVelocity
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation

/-!
# Closed Measures and Weak Compactness on the Tangent Bundle

Differential lifts of $C^1$ test functions, Mañé's closed probability measures on the tangent
bundle of a Riemannian manifold, uniform and discounted occupational measures along absolutely
continuous and Lipschitz curves, and weak-* compactness of occupational measures with uniformly
bounded speed as interval length tends to infinity or discount factor tends to zero.

## Main declarations

- `Dynamics.isCompact_tangentBundle_norm_le`: compactness of the closed velocity-disc bundle over
  a compact manifold.
- `Dynamics.differentialLift`, `Dynamics.continuous_differentialLift`,
  `Dynamics.exists_abs_differentialLift_le_mul_norm`, `Dynamics.integrable_differentialLift`:
  the bundle lift $(x, v) \mapsto d_x\varphi(v)$ of a $C^1$ function, its continuity, linear
  fiber bound on compact manifolds, and integrability against finite-first-moment measures.
- `Dynamics.IsClosedMeasure`: closed probability measures on `TangentBundle I M`, closedness of
  zero-velocity Dirac masses, non-closedness of nonzero-velocity Dirac masses, and closure under
  convex combinations (`Dynamics.IsClosedMeasure.convexComb`).
- `Dynamics.curveOccupationalMeasure`, `Dynamics.integral_curveOccupationalMeasure`,
  `Dynamics.integral_differentialLift_curveOccupationalMeasure`,
  `Dynamics.isClosedMeasure_curveOccupationalMeasure`,
  `Dynamics.support_curveOccupationalMeasure_subset`: occupational probability measures of
  absolutely continuous curves, integration and Fundamental Theorem of Calculus identities,
  closedness for closed curves, and velocity/base support bounds for Lipschitz curves.
- `LipschitzOnWith.absolutelyContinuousOnInterval_Iic`,
  `Dynamics.discountedOccupationalMeasure`,
  `Dynamics.support_discountedOccupationalMeasure_subset_norm_le`,
  `Dynamics.support_discountedOccupationalMeasure_subset`,
  `Dynamics.integrable_norm_discountedOccupationalMeasure`,
  `Dynamics.integral_discountedOccupationalMeasure_of_continuous`,
  `Dynamics.integral_differentialLift_discountedOccupationalMeasure`: discounted occupational
  probability measures on `(-∞, 0]`, velocity/base support bounds, fiber-norm integrability,
  exponentially weighted integration formulas, and integration-by-parts identities for $C^1$
  test functions.
- `Dynamics.isCompact_probabilityMeasure_subset_compact`,
  `Dynamics.tendsto_integral_of_support_subset_isCompact`,
  `Dynamics.isClosedMeasure_of_tendsto_of_support_subset_isCompact`,
  `Dynamics.exists_subseq_tendsto_isClosedMeasure_of_lipschitz`,
  `Dynamics.isClosedMeasure_of_tendsto_discountedOccupationalMeasure`,
  `Dynamics.exists_subseq_tendsto_isClosedMeasure_discountedOccupationalMeasure`: weak-*
  compactness of compactly supported probability measures and closedness/sequential extraction of
  weak-* cluster points of uniform and discounted occupational measures.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti.Manifold Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold NNReal

noncomputable section

section LipschitzIic

/-- If a curve `γ` into a pseudometric space is `K`-Lipschitz on `(-∞, 0]`, then it is absolutely
continuous on `[-T, 0]` for every `T > 0`. -/
theorem LipschitzOnWith.absolutelyContinuousOnInterval_Iic
    {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0} {γ : ℝ → X}
    (hLip : LipschitzOnWith K γ (Iic (0 : ℝ))) :
    ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0 := fun _ hT ↦
  (hLip.mono
    ((uIcc_of_le (neg_nonpos.mpr hT.le)).trans_subset Icc_subset_Iic_self))
    |>.absolutelyContinuousOnInterval

end LipschitzIic

namespace Dynamics

section CompactBundle

/-- On a compact Riemannian manifold with finite-dimensional model space, the vectors of norm at
most `r` form a compact subset of `TangentBundle I M`. -/
theorem isCompact_tangentBundle_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (r : ℝ) :
    IsCompact {z : TangentBundle I M | ‖z.2‖ ≤ r} := by
  convert (isCompact_univ (X := M)).norm_le_bundle (F := E)
    (E := fun x : M ↦ TangentSpace I x) r using 1
  ext; simp

/-- Over a closed subset `S ⊆ M` of a compact Riemannian manifold, the vectors of norm at most `r`
form a compact subset of `TangentBundle I M`. -/
theorem isCompact_tangentBundle_norm_le_inter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (r : ℝ) {S : Set M} (hS : IsClosed S) :
    IsCompact {z : TangentBundle I M | ‖z.2‖ ≤ r ∧ z.1 ∈ S} := by
  have hclosed : IsClosed {z : TangentBundle I M | ‖z.2‖ ≤ r ∧ z.1 ∈ S} :=
    (isClosed_le (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x))
      continuous_const).inter (hS.preimage (FiberBundle.continuous_proj E (TangentSpace I)))
  exact (isCompact_tangentBundle_norm_le (I := I) (M := M) r).of_isClosed_subset hclosed
    fun _ hz ↦ hz.1

end CompactBundle

section DifferentialLift

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]

/-- The **differential lift** `(x, v) ↦ d_x φ(v)` of a function `φ : M → ℝ` to the tangent
bundle `TangentBundle I M`. -/
noncomputable def differentialLift (φ : M → ℝ) (z : TangentBundle I M) : ℝ :=
  mfderiv I 𝓘(ℝ) φ z.1 z.2

/-- Definitional equality for `Dynamics.differentialLift`. -/
lemma differentialLift_def (φ : M → ℝ) :
    differentialLift I φ = fun z : TangentBundle I M ↦ mfderiv I 𝓘(ℝ) φ z.1 z.2 := rfl

/-- Pointwise evaluation of `Dynamics.differentialLift`. -/
@[simp, grind =]
lemma differentialLift_apply (φ : M → ℝ) (z : TangentBundle I M) :
    differentialLift I φ z = mfderiv I 𝓘(ℝ) φ z.1 z.2 := rfl

variable {I}

/-- The differential lift of a `C¹` function `φ : M → ℝ` is continuous on `TangentBundle I M`.
-/
theorem continuous_differentialLift [IsManifold I 1 M] {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) : Continuous (differentialLift I φ) := by
  have hmap : Continuous (tangentMap I 𝓘(ℝ) φ) := hφ.continuous_tangentMap le_rfl
  exact (continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp hmap)).congr
    fun z ↦ by
      rw [Function.comp_apply, Function.comp_apply, tangentBundleModelSpaceHomeomorph_coe]
      rfl

/-- On a compact smooth Riemannian manifold, the differential lift of a `C¹` function
`φ : M → ℝ` grows at most linearly in the fiber norm: `|d_x φ(v)| ≤ C * ‖v‖`. -/
theorem exists_abs_differentialLift_le_mul_norm [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : TangentBundle I M, |differentialLift I φ z| ≤ C * ‖z.2‖ := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, le_rfl, fun z ↦ (hM.false z.1).elim⟩
  have hK : IsCompact {z : TangentBundle I M | ‖z.2‖ ≤ 1} :=
    isCompact_tangentBundle_norm_le (I := I) (M := M) 1
  have hcont : Continuous (fun z : TangentBundle I M ↦ |differentialLift I φ z|) :=
    (continuous_differentialLift hφ).abs
  obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn
    ⟨TotalSpace.mk' E x₀ 0, by simp⟩ hcont.continuousOn
  refine ⟨|differentialLift I φ z₀|, abs_nonneg _, fun z ↦ ?_⟩
  by_cases hv : ‖z.2‖ = 0
  · have hz2 : z.2 = 0 := norm_eq_zero.mp hv
    have h0 : differentialLift I φ z = 0 := by
      rw [differentialLift_apply, hz2]
      exact map_zero _
    rw [h0, hv, mul_zero, abs_zero]
  · have hv_pos : 0 < ‖z.2‖ := lt_of_le_of_ne (norm_nonneg z.2) (Ne.symm hv)
    let w : TangentBundle I M := TotalSpace.mk' E z.1 (‖z.2‖⁻¹ • z.2)
    have hw_mem : w ∈ {u : TangentBundle I M | ‖u.2‖ ≤ 1} := by
      change ‖‖z.2‖⁻¹ • z.2‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hw_le : |differentialLift I φ w| ≤ |differentialLift I φ z₀| := hz₀ hw_mem
    have hlin : differentialLift I φ z = ‖z.2‖ * differentialLift I φ w := by
      have hz_eq : z.2 = ‖z.2‖ • w.2 := by
        change z.2 = ‖z.2‖ • (‖z.2‖⁻¹ • z.2)
        rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      rw [differentialLift_apply, differentialLift_apply]
      have hmap :
          (mfderiv I 𝓘(ℝ) φ z.1) z.2 = ‖z.2‖ • (mfderiv I 𝓘(ℝ) φ z.1) w.2 := by
        nth_rw 1 [hz_eq]
        exact map_smul _ _ _
      exact hmap
    rw [hlin, abs_mul, abs_of_nonneg hv_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hw_le hv_pos.le

/-- On a compact Riemannian manifold, the differential lift of a `C¹` function is integrable
against any Borel measure with finite first fiber-norm moment. -/
theorem integrable_differentialLift [FiniteDimensional ℝ E] [IsManifold I 1 M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace (TangentBundle I M)] [OpensMeasurableSpace (TangentBundle I M)]
    {μ : Measure (TangentBundle I M)}
    (hμ : Integrable (fun z : TangentBundle I M ↦ ‖z.2‖) μ)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    Integrable (differentialLift I φ) μ := by
  obtain ⟨C, _, hC⟩ := exists_abs_differentialLift_le_mul_norm hφ
  refine (hμ.const_mul C).mono' (continuous_differentialLift hφ).aestronglyMeasurable ?_
  filter_upwards with z
  simpa only [Real.norm_eq_abs] using hC z

end DifferentialLift

section ClosedMeasure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace (TangentBundle I M)]

/-- A Borel probability measure `μ` on `TangentBundle I M` is **closed** (holonomic) if the
fiber norm `z ↦ ‖z.2‖` is `μ`-integrable and `∫ z, differentialLift I φ z ∂μ = 0` for
every `C¹` function `φ : M → ℝ`. -/
def IsClosedMeasure (μ : ProbabilityMeasure (TangentBundle I M)) : Prop :=
  Integrable (fun z : TangentBundle I M ↦ ‖z.2‖) (μ : Measure (TangentBundle I M)) ∧
    ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ →
      ∫ z, differentialLift I φ z ∂(μ : Measure (TangentBundle I M)) = 0

/-- Definitional equality for `Dynamics.IsClosedMeasure`. -/
lemma isClosedMeasure_def (μ : ProbabilityMeasure (TangentBundle I M)) :
    IsClosedMeasure I μ =
      (Integrable (fun z : TangentBundle I M ↦ ‖z.2‖) (μ : Measure (TangentBundle I M)) ∧
        ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ →
          ∫ z, differentialLift I φ z ∂(μ : Measure (TangentBundle I M)) = 0) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsClosedMeasure`. -/
@[simp, grind =]
lemma isClosedMeasure_iff {μ : ProbabilityMeasure (TangentBundle I M)} :
    IsClosedMeasure I μ ↔
      Integrable (fun z : TangentBundle I M ↦ ‖z.2‖) (μ : Measure (TangentBundle I M)) ∧
        ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ →
          ∫ z, differentialLift I φ z ∂(μ : Measure (TangentBundle I M)) = 0 :=
  Iff.rfl

variable {I}

/-- First-moment integrability of the fiber norm for a closed measure. -/
lemma IsClosedMeasure.integrable_norm {μ : ProbabilityMeasure (TangentBundle I M)}
    (hμ : IsClosedMeasure I μ) :
    Integrable (fun z : TangentBundle I M ↦ ‖z.2‖) (μ : Measure (TangentBundle I M)) :=
  hμ.1

/-- Annihilation of `C¹` differential lifts for a closed measure. -/
lemma IsClosedMeasure.integral_differentialLift_eq_zero
    {μ : ProbabilityMeasure (TangentBundle I M)} (hμ : IsClosedMeasure I μ)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    ∫ z, differentialLift I φ z ∂(μ : Measure (TangentBundle I M)) = 0 :=
  hμ.2 φ hφ

/-- **Positive witness:** the Dirac measure at any zero tangent vector `(x₀, 0)` is a closed
measure. -/
theorem isClosedMeasure_dirac_zero [IsManifold I 1 M] [T2Space M]
    [BorelSpace (TangentBundle I M)] (x₀ : M) :
    IsClosedMeasure I (diracProba (TotalSpace.mk' E x₀ (0 : TangentSpace I x₀))) := by
  have _ : T2Space (TangentBundle I M) := TauCeti.FiberBundle.t2Space_totalSpace
  refine ⟨?_, fun φ _ ↦ ?_⟩
  · change Integrable (fun z : TangentBundle I M ↦ ‖z.2‖)
      (Measure.dirac (TotalSpace.mk' E x₀ (0 : TangentSpace I x₀)))
    exact integrable_dirac (a := TotalSpace.mk' E x₀ (0 : TangentSpace I x₀))
      (by dsimp; simp)
  · change ∫ z, differentialLift I φ z
      ∂Measure.dirac (TotalSpace.mk' E x₀ (0 : TangentSpace I x₀)) = 0
    rw [integral_dirac, differentialLift_apply]
    exact map_zero _

/-- **Closure under convex combinations:** any convex combination of closed measures is closed. -/
theorem IsClosedMeasure.convexComb {a b : ℝ≥0∞} (hab : a + b = 1)
    {μ ν : ProbabilityMeasure (TangentBundle I M)}
    (hμ : IsClosedMeasure I μ) (hν : IsClosedMeasure I ν) :
    IsClosedMeasure I (ProbabilityMeasure.convexComb hab μ ν) := by
  have ha : a ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb : b ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  refine ⟨?_, fun φ hφ ↦ ?_⟩
  · rw [ProbabilityMeasure.toMeasure_convexComb]
    exact (hμ.integrable_norm.smul_measure ha).add_measure (hν.integrable_norm.smul_measure hb)
  · rw [ProbabilityMeasure.toMeasure_convexComb]
    rcases eq_or_ne a 0 with rfl | ha0
    · have hb1 : b = 1 := by simpa using hab
      subst hb1
      simpa using hν.integral_differentialLift_eq_zero hφ
    · rcases eq_or_ne b 0 with rfl | hb0
      · have ha1 : a = 1 := by simpa using hab
        subst ha1
        simpa using hμ.integral_differentialLift_eq_zero hφ
      · by_cases hi :
            Integrable (differentialLift I φ) (μ : Measure (TangentBundle I M)) ∧
              Integrable (differentialLift I φ) (ν : Measure (TangentBundle I M))
        · rw [integral_add_measure (hi.1.smul_measure ha) (hi.2.smul_measure hb),
            integral_smul_measure, integral_smul_measure,
            hμ.integral_differentialLift_eq_zero hφ,
            hν.integral_differentialLift_eq_zero hφ, smul_zero, smul_zero, add_zero]
        · refine integral_undef fun hint ↦ hi ⟨?_, ?_⟩
          · exact (integrable_smul_measure ha0 ha).mp hint.left_of_add_measure
          · exact (integrable_smul_measure hb0 hb).mp hint.right_of_add_measure

end ClosedMeasure

section ClosedMeasureNegativeWitness

/-- **Negative witness:** on a normed space with inner product structure over `ℝ`, a Dirac
measure at `(x₀, v₀)` with `v₀ ≠ 0` is not a closed measure. -/
theorem not_isClosedMeasure_dirac_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace (TangentBundle 𝓘(ℝ, E) E)] [BorelSpace (TangentBundle 𝓘(ℝ, E) E)]
    {x₀ : E} {v₀ : TangentSpace 𝓘(ℝ, E) x₀} (hv₀ : v₀ ≠ 0) :
    ¬ IsClosedMeasure 𝓘(ℝ, E) (diracProba (TotalSpace.mk' E x₀ v₀)) := by
  have _ : T2Space (TangentBundle 𝓘(ℝ, E) E) := TauCeti.FiberBundle.t2Space_totalSpace
  intro hclosed
  let v₀E : E := v₀
  have hv₀E : v₀E ≠ 0 := hv₀
  obtain ⟨ℓ, _, hℓapply⟩ := exists_dual_vector ℝ v₀E (norm_ne_zero_iff.mpr hv₀E)
  have hℓ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun x : E ↦ ℓ x) :=
    ℓ.contDiff.contMDiff.of_le le_top
  have hint := hclosed.integral_differentialLift_eq_zero hℓ
  change ∫ z, differentialLift 𝓘(ℝ, E) (fun x : E ↦ ℓ x) z
    ∂Measure.dirac (TotalSpace.mk' E x₀ v₀) = 0 at hint
  rw [integral_dirac] at hint
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ℓ x) x₀ = ℓ := by
    rw [mfderiv_eq_fderiv]
    exact ℓ.fderiv
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ℓ x) x₀ v₀ = 0 at hint
  rw [hmf] at hint
  have hpos : (0 : ℝ) < ‖v₀E‖ := norm_pos_iff.mpr hv₀E
  have hℓ0 : ℓ v₀E = 0 := hint
  rw [hℓ0] at hℓapply
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓapply
  linarith

/-- For any nontrivial inner product space `E`, there exist both a closed probability measure and a
non-closed probability measure on `TangentBundle 𝓘(ℝ, E) E`. -/
theorem exists_isClosedMeasure_and_not
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [MeasurableSpace (TangentBundle 𝓘(ℝ, E) E)] [BorelSpace (TangentBundle 𝓘(ℝ, E) E)] :
    (∃ μ : ProbabilityMeasure (TangentBundle 𝓘(ℝ, E) E),
      IsClosedMeasure 𝓘(ℝ, E) μ) ∧
      (∃ μ : ProbabilityMeasure (TangentBundle 𝓘(ℝ, E) E),
        ¬ IsClosedMeasure 𝓘(ℝ, E) μ) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  exact ⟨⟨diracProba (TotalSpace.mk' E (0 : E) 0), isClosedMeasure_dirac_zero 0⟩,
    ⟨diracProba (TotalSpace.mk' E (0 : E) v₀), not_isClosedMeasure_dirac_of_ne_zero hv₀⟩⟩

end ClosedMeasureNegativeWitness

private lemma secondCountableTopology_tangentBundle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M] [CompactSpace M] :
    SecondCountableTopology (TangentBundle I M) := by
  have := I.locallyCompactSpace
  have := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H_mod M
  exact TauCeti.FiberBundle.secondCountableTopology_totalSpace

private lemma metrizableSpace_tangentBundle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
    (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    [CompactSpace M] :
    TopologicalSpace.MetrizableSpace (TangentBundle I M) := by
  have := I.locallyCompactSpace
  have := I.tangent.locallyCompactSpace
  have : T2Space (TangentBundle I M) := TauCeti.FiberBundle.t2Space_totalSpace
  have : SecondCountableTopology (TangentBundle I M) :=
    secondCountableTopology_tangentBundle I M
  have : LocallyCompactSpace (TangentBundle I M) :=
    ChartedSpace.locallyCompactSpace (ModelProd H_mod E) (TangentBundle I M)
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable (TangentBundle I M)

section OccupationalMeasure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]

private lemma aemeasurable_curveVelocityLift {γ : ℝ → M} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AEMeasurable (curveVelocityLift I γ) (volume.restrict (Icc a b)) := by
  have : SecondCountableTopology (TangentBundle I M) :=
    secondCountableTopology_tangentBundle I M
  have : TopologicalSpace.MetrizableSpace (TangentBundle I M) :=
    metrizableSpace_tangentBundle I M
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact hγ.aestronglyMeasurable_curveVelocityLift.aemeasurable

/-- The **occupational probability measure** of an absolutely continuous curve `γ : ℝ → M` on a
nonempty closed interval `[a, b]`, defined as the normalized pushforward of Lebesgue measure
under the velocity lift `t ↦ (γ t, curveVelocity I γ t)`. -/
noncomputable def curveOccupationalMeasure (γ : ℝ → M) (a b : ℝ) (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ProbabilityMeasure (TangentBundle I M) :=
  ⟨(ENNReal.ofReal (b - a))⁻¹ •
      Measure.map (curveVelocityLift I γ) (volume.restrict (Icc a b)),
    ⟨by
      have hsub : 0 < b - a := sub_pos.mpr hab
      have hne0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr hsub).ne'
      have hnetop : ENNReal.ofReal (b - a) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply_of_aemeasurable (aemeasurable_curveVelocityLift I hγ) MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
      exact ENNReal.inv_mul_cancel hne0 hnetop⟩⟩

/-- Definitional equality for the underlying measure of `Dynamics.curveOccupationalMeasure`. -/
lemma curveOccupationalMeasure_def (γ : ℝ → M) (a b : ℝ) (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)) =
      (ENNReal.ofReal (b - a))⁻¹ •
        Measure.map (curveVelocityLift I γ) (volume.restrict (Icc a b)) := rfl

/-- Underlying measure of `Dynamics.curveOccupationalMeasure`. -/
@[simp]
lemma toMeasure_curveOccupationalMeasure (γ : ℝ → M) (a b : ℝ) (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)) =
      (ENNReal.ofReal (b - a))⁻¹ •
        Measure.map (curveVelocityLift I γ) (volume.restrict (Icc a b)) := rfl

variable {I}

/-- Integration against `Dynamics.curveOccupationalMeasure` for any a.e. strongly measurable
function. -/
theorem integral_curveOccupationalMeasure_of_aestronglyMeasurable
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    {f : TangentBundle I M → ℝ}
    (hf : AEStronglyMeasurable f
      (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M))) :
    ∫ z, f z ∂(curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)) =
      (b - a)⁻¹ * ∫ t in a..b, f (curveVelocityLift I γ t) := by
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hc0 : (ENNReal.ofReal (b - a))⁻¹ ≠ 0 := by simp
  rw [toMeasure_curveOccupationalMeasure, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hsub.le]
  have hf_map : AEStronglyMeasurable f
      (Measure.map (curveVelocityLift I γ) (volume.restrict (Icc a b))) := by
    rw [toMeasure_curveOccupationalMeasure] at hf
    obtain ⟨g, hg_sm, hfg⟩ := hf
    exact ⟨g, hg_sm,
      by simpa only [EventuallyEq, Measure.ae_ennreal_smul_measure_eq hc0] using hfg⟩
  rw [integral_map (aemeasurable_curveVelocityLift I hγ) hf_map,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab.le]

/-- Integration formula for `Dynamics.curveOccupationalMeasure` against any integrable function. -/
theorem integral_curveOccupationalMeasure
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    {f : TangentBundle I M → ℝ}
    (hf : Integrable f (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M))) :
    ∫ z, f z ∂(curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)) =
      (b - a)⁻¹ * ∫ t in a..b, f (curveVelocityLift I γ t) :=
  integral_curveOccupationalMeasure_of_aestronglyMeasurable hab hγ hf.aestronglyMeasurable

/-- Integration formula for `Dynamics.curveOccupationalMeasure` against any continuous function. -/
theorem integral_curveOccupationalMeasure_of_continuous
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    {f : TangentBundle I M → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂(curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)) =
      (b - a)⁻¹ * ∫ t in a..b, f (curveVelocityLift I γ t) :=
  integral_curveOccupationalMeasure_of_aestronglyMeasurable hab hγ hf.aestronglyMeasurable

/-- The fiber norm `z ↦ ‖z.2‖` is integrable with respect to the occupational measure of any
absolutely continuous curve. -/
theorem integrable_norm_curveOccupationalMeasure
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    Integrable (fun z : TangentBundle I M ↦ ‖z.2‖)
      (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hc_top : (ENNReal.ofReal (b - a))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  rw [toMeasure_curveOccupationalMeasure]
  refine Integrable.smul_measure ?_ hc_top
  refine (integrable_map_measure
    (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).aestronglyMeasurable
    (aemeasurable_curveVelocityLift I hγ)).mpr ?_
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hint : Integrable (fun t ↦ ‖curveVelocity I γ t‖) (volume.restrict (Ioc a b)) :=
    (hγ.intervalIntegrable_norm_curveVelocity (I := I)).1
  have heq :
      (fun t ↦ ‖(curveVelocityLift I γ t).2‖) = fun t ↦ ‖curveVelocity I γ t‖ := by
    funext t
    rw [curveVelocityLift_apply]
  simpa only [Function.comp_def, heq] using hint

/-- **Fundamental Theorem of Calculus for occupational measures:** for any `C¹` function
`φ : M → ℝ`, integrating `differentialLift I φ` against the occupational measure of `γ` on
`[a, b]` yields `(φ (γ b) - φ (γ a)) / (b - a)`. -/
theorem integral_differentialLift_curveOccupationalMeasure
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    ∫ z, differentialLift I φ z
        ∂(curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)) =
      (φ (γ b) - φ (γ a)) / (b - a) := by
  rw [integral_curveOccupationalMeasure_of_continuous hab hγ (continuous_differentialLift hφ)]
  have hftc := hγ.integral_mfderiv_curveVelocity_eq_sub (I := I) hφ
  have heq : (fun t ↦ differentialLift I φ (curveVelocityLift I γ t)) =
      fun t ↦ mfderiv I 𝓘(ℝ) φ (γ t) (curveVelocity I γ t) := by
    funext t
    rw [differentialLift_apply, curveVelocityLift_apply]
  rw [heq, hftc, div_eq_inv_mul]

/-- The occupational measure of a closed absolutely continuous curve (`γ a = γ b`) is a closed
measure. -/
theorem isClosedMeasure_curveOccupationalMeasure
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hloop : γ a = γ b) :
    IsClosedMeasure I (curveOccupationalMeasure I γ a b hab hγ) := by
  refine ⟨integrable_norm_curveOccupationalMeasure hab hγ, fun φ hφ ↦ ?_⟩
  rw [integral_differentialLift_curveOccupationalMeasure hab hγ hφ, hloop, sub_self, zero_div]

/-- If `γ` is `K`-Lipschitz on `[a, b]`, its occupational measure is supported in the compact
velocity-disc bundle `{z : TangentBundle I M | ‖z.2‖ ≤ K}`. -/
theorem support_curveOccupationalMeasure_subset_norm_le
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    {K : ℝ≥0} (hLip : LipschitzOnWith K γ (Icc a b)) :
    (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)).support ⊆
      {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ)} := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hclosed : IsClosed {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ)} :=
    isClosed_le (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)) continuous_const
  refine Measure.support_subset_of_isClosed hclosed ?_
  rw [mem_ae_iff]
  change (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M))
    {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ)}ᶜ = 0
  rw [toMeasure_curveOccupationalMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable (aemeasurable_curveVelocityLift I hγ)
      hclosed.isOpen_compl.measurableSet,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hnull : (volume.restrict (Ioc a b))
      ((curveVelocityLift I γ) ⁻¹'
        {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ)}ᶜ) = 0 := by
    rw [preimage_compl, ← mem_ae_iff]
    filter_upwards [hLip.ae_norm_curveVelocity_le (I := I)] with t ht
    change ‖(curveVelocityLift I γ t).2‖ ≤ (K : ℝ)
    rw [curveVelocityLift_apply]
    exact ht
  rw [hnull, mul_zero]

/-- If `γ` stays inside a closed set `S ⊆ M` on `[a, b]`, its occupational measure is supported
over `S`. -/
theorem support_curveOccupationalMeasure_subset_proj
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    {S : Set M} (hS : IsClosed S) (hγS : ∀ t ∈ Icc a b, γ t ∈ S) :
    (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)).support ⊆
      {z : TangentBundle I M | z.1 ∈ S} := by
  have hclosed : IsClosed {z : TangentBundle I M | z.1 ∈ S} :=
    hS.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  refine Measure.support_subset_of_isClosed hclosed ?_
  rw [mem_ae_iff]
  change (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M))
    {z : TangentBundle I M | z.1 ∈ S}ᶜ = 0
  rw [toMeasure_curveOccupationalMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply_of_aemeasurable (aemeasurable_curveVelocityLift I hγ)
      hclosed.isOpen_compl.measurableSet]
  have hnull : (volume.restrict (Icc a b))
      ((curveVelocityLift I γ) ⁻¹' {z : TangentBundle I M | z.1 ∈ S}ᶜ) = 0 := by
    rw [preimage_compl, ← mem_ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [curveVelocityLift_proj] using hγS t ht
  rw [hnull, mul_zero]

/-- Combined velocity and base-projection support bound for the occupational measure of a
`K`-Lipschitz curve staying in a closed set `S ⊆ M`. -/
theorem support_curveOccupationalMeasure_subset
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    {K : ℝ≥0} (hLip : LipschitzOnWith K γ (Icc a b))
    {S : Set M} (hS : IsClosed S) (hγS : ∀ t ∈ Icc a b, γ t ∈ S) :
    (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)).support ⊆
      {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ) ∧ z.1 ∈ S} := fun _ hz ↦
  ⟨support_curveOccupationalMeasure_subset_norm_le hab hγ hLip hz,
    support_curveOccupationalMeasure_subset_proj hab hγ hS hγS hz⟩

/-- Any continuous function `f : TangentBundle I M → ℝ` is integrable against the occupational
measure of a `K`-Lipschitz curve on `[a, b]`. -/
theorem integrable_of_continuous_curveOccupationalMeasure
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    {K : ℝ≥0} (hLip : LipschitzOnWith K γ (Icc a b))
    {f : TangentBundle I M → ℝ} (hf : Continuous f) :
    Integrable f (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hK : IsCompact {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ)} :=
    isCompact_tangentBundle_norm_le (I := I) (M := M) K
  have hbdd :
      ∃ C : ℝ, ∀ z ∈ {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ)}, |f z| ≤ C := by
    rcases ({z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ)}).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun z hz ↦ by simp [hemp] at hz⟩
    · obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hne hf.abs.continuousOn
      exact ⟨|f z₀|, fun z hz ↦ hz₀ hz⟩
  obtain ⟨C, hC⟩ := hbdd
  have hsupp := support_curveOccupationalMeasure_subset_norm_le (I := I) hab hγ hLip
  have : SecondCountableTopology (TangentBundle I M) :=
    secondCountableTopology_tangentBundle I M
  refine Integrable.of_mem_Icc (-C) C hf.aemeasurable ?_
  filter_upwards [Measure.support_mem_ae
    (μ := (curveOccupationalMeasure I γ a b hab hγ : Measure (TangentBundle I M)))] with z hz
  exact abs_le.mp (hC z (hsupp hz))

end OccupationalMeasure

section WeakCompactness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H_mod M] [IsManifold I 1 M]
  [CompactSpace M] [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]

/-- For any compact subset `K_set ⊆ TangentBundle I M`, the set of probability measures supported
inside `K_set` is compact for the weak topology on `ProbabilityMeasure (TangentBundle I M)`. -/
theorem isCompact_probabilityMeasure_subset_compact {K_set : Set (TangentBundle I M)}
    (hK : IsCompact K_set) :
    IsCompact {μ : ProbabilityMeasure (TangentBundle I M) |
      (μ : Measure (TangentBundle I M)).support ⊆ K_set} := by
  have : T2Space (TangentBundle I M) := TauCeti.FiberBundle.t2Space_totalSpace
  have : SecondCountableTopology (TangentBundle I M) :=
    secondCountableTopology_tangentBundle I M
  have hsub_eq :
      {μ : ProbabilityMeasure (TangentBundle I M) |
        (μ : Measure (TangentBundle I M)).support ⊆ K_set} =
      ProbabilityMeasure.toFiniteMeasure ⁻¹'
        ({ν : FiniteMeasure (TangentBundle I M) |
            ν.mass ≤ 1 ∧ (ν : Measure _) K_setᶜ = 0} ∩
          {ν : FiniteMeasure (TangentBundle I M) | ν.mass = (1 : ℝ≥0)}) := by
    ext μ
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, ProbabilityMeasure.mass_toFiniteMeasure,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
    constructor
    · intro hsupp
      refine ⟨⟨le_rfl, ?_⟩, trivial⟩
      have hcompl : K_setᶜ ⊆ ((μ : Measure (TangentBundle I M)).support)ᶜ :=
        compl_subset_compl.mpr hsupp
      exact measure_mono_null hcompl Measure.measure_compl_support
    · rintro ⟨⟨_, hnull⟩, _⟩
      exact Measure.support_subset_of_isClosed hK.isClosed hnull
  rw [hsub_eq]
  refine (ProbabilityMeasure.toFiniteMeasure_isEmbedding (TangentBundle I M)).isCompact_iff.mpr ?_
  have himage :
      ProbabilityMeasure.toFiniteMeasure ''
        (ProbabilityMeasure.toFiniteMeasure ⁻¹'
          ({ν : FiniteMeasure (TangentBundle I M) |
              ν.mass ≤ 1 ∧ (ν : Measure _) K_setᶜ = 0} ∩
            {ν : FiniteMeasure (TangentBundle I M) | ν.mass = (1 : ℝ≥0)})) =
        {ν : FiniteMeasure (TangentBundle I M) |
            ν.mass ≤ 1 ∧ (ν : Measure _) K_setᶜ = 0} ∩
          {ν : FiniteMeasure (TangentBundle I M) | ν.mass = (1 : ℝ≥0)} := by
    refine image_preimage_eq_iff.mpr ?_
    rintro ν ⟨_, hmass⟩
    have hmass1 : (ν : Measure (TangentBundle I M)) univ = 1 := by
      have h := congrArg (ENNReal.ofNNReal) hmass
      simpa [FiniteMeasure.ennreal_mass] using h
    exact ⟨⟨(ν : Measure _), ⟨hmass1⟩⟩, rfl⟩
  rw [himage]
  convert (isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 hK).inter_right
    (isClosed_eq FiniteMeasure.continuous_mass
      (continuous_const :
        Continuous fun _ : FiniteMeasure (TangentBundle I M) ↦ (1 : ℝ≥0))) using 2
  ext ν
  simp

private lemma exists_boundedClamp {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) :
    ∃ g : X →ᵇ ℝ, ∀ x ∈ K, g x = f x := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |f x| ≤ B := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hf.abs.continuousOn
      exact ⟨|f x₀|, abs_nonneg _, fun x hx ↦ hx₀ hx⟩
  let gfun : X → ℝ := fun x ↦ max (-B) (min B (f x))
  have hg_cont : Continuous gfun :=
    continuous_const.max (continuous_const.min hf)
  have hg_mem : ∀ x, gfun x ∈ Icc (-B) B := fun x ↦
    ⟨le_max_left _ _, max_le (by linarith [hB.1]) (min_le_left _ _)⟩
  let g : X →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨gfun, hg_cont⟩ (2 * B) fun x y ↦ by
      change |gfun x - gfun y| ≤ 2 * B
      have hx := hg_mem x
      have hy := hg_mem y
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  refine ⟨g, fun x hx ↦ ?_⟩
  have hfx := abs_le.mp (hB.2 x hx)
  change max (-B) (min B (f x)) = f x
  rw [min_eq_right hfx.2, max_eq_right hfx.1]

omit [T2Space M] in
/-- Any continuous function `f : TangentBundle I M → ℝ` is integrable against any probability
measure whose support lies in a compact set `K_set`. -/
theorem integrable_of_continuous_of_support_subset_isCompact {K_set : Set (TangentBundle I M)}
    (hK : IsCompact K_set) {μ : ProbabilityMeasure (TangentBundle I M)}
    (hsupp : (μ : Measure (TangentBundle I M)).support ⊆ K_set)
    {f : TangentBundle I M → ℝ} (hf : Continuous f) :
    Integrable f (μ : Measure (TangentBundle I M)) := by
  have : SecondCountableTopology (TangentBundle I M) :=
    secondCountableTopology_tangentBundle I M
  obtain ⟨g, hg⟩ := exists_boundedClamp hK hf
  refine (g.integrable (μ : Measure (TangentBundle I M))).congr ?_
  filter_upwards [Measure.support_mem_ae (μ := (μ : Measure (TangentBundle I M)))] with z hz
  exact hg z (hsupp hz)

/-- If a family of probability measures supported inside a fixed compact set `K_set` converges
weakly to `μ`, then `μ` is also supported inside `K_set` and integrals of every continuous
function `f : TangentBundle I M → ℝ` converge to the integral against `μ`. -/
theorem tendsto_integral_of_support_subset_isCompact {ι : Type*} {l : Filter ι} [l.NeBot]
    {K_set : Set (TangentBundle I M)} (hK : IsCompact K_set)
    {μs : ι → ProbabilityMeasure (TangentBundle I M)}
    {μ : ProbabilityMeasure (TangentBundle I M)} (htend : Tendsto μs l (𝓝 μ))
    (hsupp : ∀ᶠ i in l, (μs i : Measure (TangentBundle I M)).support ⊆ K_set) :
    (μ : Measure (TangentBundle I M)).support ⊆ K_set ∧
      ∀ {f : TangentBundle I M → ℝ}, Continuous f →
        Tendsto (fun i ↦ ∫ z, f z ∂(μs i : Measure (TangentBundle I M))) l
          (𝓝 (∫ z, f z ∂(μ : Measure (TangentBundle I M)))) := by
  have : TopologicalSpace.MetrizableSpace (TangentBundle I M) :=
    metrizableSpace_tangentBundle I M
  have : SecondCountableTopology (TangentBundle I M) :=
    secondCountableTopology_tangentBundle I M
  have hμ_supp : (μ : Measure (TangentBundle I M)).support ⊆ K_set :=
    (isCompact_probabilityMeasure_subset_compact hK).isClosed.mem_of_tendsto htend hsupp
  refine ⟨hμ_supp, fun {f} hf ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_boundedClamp hK hf
  have hlim : Tendsto (fun i ↦ ∫ z, g z ∂(μs i : Measure (TangentBundle I M))) l
      (𝓝 (∫ z, g z ∂(μ : Measure (TangentBundle I M)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) g
  have hμ_eq : ∫ z, g z ∂(μ : Measure (TangentBundle I M)) =
      ∫ z, f z ∂(μ : Measure (TangentBundle I M)) := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.support_mem_ae (μ := (μ : Measure (TangentBundle I M)))] with z hz
    exact hg z (hμ_supp hz)
  rw [hμ_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [hsupp] with i hi
  refine integral_congr_ae ?_
  filter_upwards [Measure.support_mem_ae (μ := (μs i : Measure (TangentBundle I M)))] with z hz
  exact hg z (hi hz)

/-- The weak limit of closed probability measures supported inside a fixed compact set `K_set`
is again a closed measure. -/
theorem isClosedMeasure_of_tendsto_of_support_subset_isCompact
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {K_set : Set (TangentBundle I M)} (hK : IsCompact K_set)
    {μs : ι → ProbabilityMeasure (TangentBundle I M)}
    {μ : ProbabilityMeasure (TangentBundle I M)} (htend : Tendsto μs l (𝓝 μ))
    (hsupp : ∀ᶠ i in l, (μs i : Measure (TangentBundle I M)).support ⊆ K_set)
    (hclosed : ∀ᶠ i in l, IsClosedMeasure I (μs i)) :
    IsClosedMeasure I μ := by
  obtain ⟨hμ_supp, htend_int⟩ :=
    tendsto_integral_of_support_subset_isCompact hK htend hsupp
  refine ⟨integrable_of_continuous_of_support_subset_isCompact hK hμ_supp
    (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)), fun φ hφ ↦ ?_⟩
  have hlim := htend_int (continuous_differentialLift hφ)
  have hzero : Tendsto
      (fun i ↦ ∫ z, differentialLift I φ z ∂(μs i : Measure (TangentBundle I M)))
      l (𝓝 0) :=
    tendsto_const_nhds.congr'
      (hclosed.mono fun i hi ↦ (hi.integral_differentialLift_eq_zero hφ).symm)
  exact tendsto_nhds_unique hlim hzero

end WeakCompactness

section DiscountedOccupationalMeasure

private lemma Iic_zero_eq_iUnion_Ioc :
    (Iic (0 : ℝ)) = ⋃ n : ℕ, Ioc (-((n : ℝ) + 1)) 0 := by
  ext s
  simp only [mem_Iic, mem_iUnion, mem_Ioc]
  exact ⟨fun hs ↦ let ⟨n, hn⟩ := exists_nat_gt (-s); ⟨n, by linarith, hs⟩,
    fun ⟨_, _, hs⟩ ↦ hs⟩

private lemma hasDerivAt_exp_mul_const (δ s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (δ * t)) (δ * Real.exp (δ * s)) s :=
  (((hasDerivAt_id s).const_mul δ).exp).congr_deriv (by dsimp; ring)

private lemma intervalIntegral_mul_exp_eq_one_sub (δ y : ℝ) :
    ∫ s in y..0, δ * Real.exp (δ * s) = 1 - Real.exp (δ * y) := by
  have he_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ Real.exp (δ * t)) y 0 :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
      (n := 1)).absolutelyContinuousOnInterval
  have hderiv : ∀ s : ℝ, deriv (fun t : ℝ ↦ Real.exp (δ * t)) s = δ * Real.exp (δ * s) :=
    fun s ↦ (hasDerivAt_exp_mul_const δ s).deriv
  simpa only [hderiv, mul_zero, Real.exp_zero] using he_ac.integral_deriv_eq_sub

private lemma integrableOn_mul_exp_Iic {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun s : ℝ ↦ δ * Real.exp (δ * s)) (Iic (0 : ℝ)) volume := by
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded 1 0
    (fun y ↦ ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable y 0).1)
    tendsto_id (Eventually.of_forall fun y ↦ ?_)
  have hnorm : (fun s : ℝ ↦ ‖δ * Real.exp (δ * s)‖) = fun s : ℝ ↦ δ * Real.exp (δ * s) := by
    ext s
    exact Real.norm_of_nonneg (mul_nonneg hδ.le (Real.exp_pos _).le)
  rw [hnorm, intervalIntegral_mul_exp_eq_one_sub]
  linarith [Real.exp_pos (δ * y)]

private lemma integral_mul_exp_Iic {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in Iic (0 : ℝ), δ * Real.exp (δ * s) = 1 := by
  have hlim1 := intervalIntegral_tendsto_integral_Iic 0 (integrableOn_mul_exp_Iic hδ)
    tendsto_neg_atTop_atBot
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp (δ * (-T))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hδ tendsto_neg_atTop_atBot)
  have hlim2 : Tendsto (fun T : ℝ ↦ 1 - Real.exp (δ * (-T))) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hexp
  exact tendsto_nhds_unique hlim1
    (hlim2.congr fun T ↦ (intervalIntegral_mul_exp_eq_one_sub δ (-T)).symm)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]

private lemma aemeasurable_curveVelocityLift_Iic {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0) :
    AEMeasurable (curveVelocityLift I γ) (volume.restrict (Iic (0 : ℝ))) := by
  have : SecondCountableTopology (TangentBundle I M) :=
    secondCountableTopology_tangentBundle I M
  have : TopologicalSpace.MetrizableSpace (TangentBundle I M) :=
    metrizableSpace_tangentBundle I M
  rw [Iic_zero_eq_iUnion_Ioc, aemeasurable_iUnion_iff]
  intro n
  exact (hγ ((n : ℝ) + 1) (by positivity)).aestronglyMeasurable_curveVelocityLift.aemeasurable

omit [CompactSpace M] [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)] in
private lemma ae_norm_curveVelocityLift_le_Iic
    {γ : ℝ → M} {K : ℝ≥0} (hLip : LipschitzOnWith K γ (Iic (0 : ℝ))) :
    ∀ᵐ s ∂(volume.restrict (Iic (0 : ℝ))), ‖(curveVelocityLift I γ s).2‖ ≤ (K : ℝ) := by
  rw [ae_iff, Iic_zero_eq_iUnion_Ioc,
    Measure.restrict_apply' (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc),
    inter_iUnion, measure_iUnion_null_iff]
  intro n
  rw [← Measure.restrict_apply' measurableSet_Ioc, ← ae_iff]
  filter_upwards [(hLip.mono Icc_subset_Iic_self).ae_norm_curveVelocity_le (I := I)] with s hs
  rw [curveVelocityLift_apply]
  exact hs

/-- The **discounted occupational probability measure** of a curve `γ : ℝ → M` that is absolutely
continuous on `[-T, 0]` for every `T > 0`, with discount rate `δ > 0`, defined as the pushforward
under `s ↦ (γ s, curveVelocity I γ s)` of the exponential probability measure
`δ * Real.exp (δ * s) ds` on `(-∞, 0]`. -/
noncomputable def discountedOccupationalMeasure {δ : ℝ} (hδ : 0 < δ) (γ : ℝ → M)
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0) :
    ProbabilityMeasure (TangentBundle I M) :=
  ⟨Measure.map (curveVelocityLift I γ)
      ((volume.restrict (Iic (0 : ℝ))).withDensity
        (fun s ↦ ENNReal.ofReal (δ * Real.exp (δ * s)))),
    ⟨by
      rw [Measure.map_apply_of_aemeasurable
          ((aemeasurable_curveVelocityLift_Iic I hγ).mono_ac
            (withDensity_absolutelyContinuous _ _))
          MeasurableSet.univ,
        preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_mul_exp_Iic hδ)
          (Eventually.of_forall fun _ ↦ mul_nonneg hδ.le (Real.exp_pos _).le),
        integral_mul_exp_Iic hδ, ENNReal.ofReal_one]⟩⟩

/-- Definitional equality for the underlying measure of
`Dynamics.discountedOccupationalMeasure`. -/
lemma discountedOccupationalMeasure_def {δ : ℝ} (hδ : 0 < δ) (γ : ℝ → M)
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0) :
    (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)) =
      Measure.map (curveVelocityLift I γ)
        ((volume.restrict (Iic (0 : ℝ))).withDensity
          (fun s ↦ ENNReal.ofReal (δ * Real.exp (δ * s)))) := rfl

/-- Underlying measure of `Dynamics.discountedOccupationalMeasure`. -/
@[simp]
lemma toMeasure_discountedOccupationalMeasure {δ : ℝ} (hδ : 0 < δ) (γ : ℝ → M)
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0) :
    (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)) =
      Measure.map (curveVelocityLift I γ)
        ((volume.restrict (Iic (0 : ℝ))).withDensity
          (fun s ↦ ENNReal.ofReal (δ * Real.exp (δ * s)))) := rfl

variable {I}

private lemma support_discountedOccupationalMeasure_subset_of_ae
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0)
    {C : Set (TangentBundle I M)} (hC : IsClosed C)
    (hae : ∀ᵐ s ∂(volume.restrict (Iic (0 : ℝ))), curveVelocityLift I γ s ∈ C) :
    (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)).support ⊆ C := by
  refine Measure.support_subset_of_isClosed hC ?_
  rw [mem_ae_iff]
  change (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)) Cᶜ = 0
  rw [toMeasure_discountedOccupationalMeasure,
    Measure.map_apply_of_aemeasurable
      ((aemeasurable_curveVelocityLift_Iic I hγ).mono_ac (withDensity_absolutelyContinuous _ _))
      hC.isOpen_compl.measurableSet]
  exact withDensity_absolutelyContinuous _ _ (by rwa [preimage_compl, ← mem_ae_iff])

/-- If `γ` is `K`-Lipschitz on `(-∞, 0]`, its discounted occupational measure is supported in the
compact velocity-disc bundle `{z : TangentBundle I M | ‖z.2‖ ≤ K}`. -/
theorem support_discountedOccupationalMeasure_subset_norm_le
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0)
    {K : ℝ≥0} (hLip : LipschitzOnWith K γ (Iic (0 : ℝ))) :
    (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)).support ⊆
      {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ)} := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  exact support_discountedOccupationalMeasure_subset_of_ae hδ hγ
    (isClosed_le (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x))
      continuous_const)
    (ae_norm_curveVelocityLift_le_Iic I hLip)

/-- If `γ` stays inside a closed set `S ⊆ M` on `(-∞, 0]`, its discounted occupational measure is
supported over `S`. -/
theorem support_discountedOccupationalMeasure_subset_proj
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0)
    {S : Set M} (hS : IsClosed S) (hγS : ∀ s ≤ 0, γ s ∈ S) :
    (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)).support ⊆
      {z : TangentBundle I M | z.1 ∈ S} := by
  refine support_discountedOccupationalMeasure_subset_of_ae hδ hγ
    (hS.preimage (FiberBundle.continuous_proj E (TangentSpace I))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  simpa [curveVelocityLift_proj] using hγS s hs

/-- Combined velocity and base-projection support bound for the discounted occupational measure of
a `K`-Lipschitz curve staying in a closed set `S ⊆ M` on `(-∞, 0]`. -/
theorem support_discountedOccupationalMeasure_subset
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0)
    {K : ℝ≥0} (hLip : LipschitzOnWith K γ (Iic (0 : ℝ)))
    {S : Set M} (hS : IsClosed S) (hγS : ∀ s ≤ 0, γ s ∈ S) :
    (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)).support ⊆
      {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ) ∧ z.1 ∈ S} := fun _ hz ↦
  ⟨support_discountedOccupationalMeasure_subset_norm_le hδ hγ hLip hz,
    support_discountedOccupationalMeasure_subset_proj hδ hγ hS hγS hz⟩

/-- Any continuous function `f : TangentBundle I M → ℝ` is integrable against the discounted
occupational measure of a `K`-Lipschitz curve on `(-∞, 0]`. -/
theorem integrable_of_continuous_discountedOccupationalMeasure
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0)
    {K : ℝ≥0} (hLip : LipschitzOnWith K γ (Iic (0 : ℝ)))
    {f : TangentBundle I M → ℝ} (hf : Continuous f) :
    Integrable f (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  exact integrable_of_continuous_of_support_subset_isCompact
    (isCompact_tangentBundle_norm_le (I := I) (M := M) K)
    (support_discountedOccupationalMeasure_subset_norm_le hδ hγ hLip) hf

/-- The fiber norm `z ↦ ‖z.2‖` is integrable with respect to the discounted occupational measure
of any `K`-Lipschitz curve on `(-∞, 0]`. -/
theorem integrable_norm_discountedOccupationalMeasure
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0)
    {K : ℝ≥0} (hLip : LipschitzOnWith K γ (Iic (0 : ℝ))) :
    Integrable (fun z : TangentBundle I M ↦ ‖z.2‖)
      (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  exact integrable_of_continuous_discountedOccupationalMeasure hδ hγ hLip
    (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x))

/-- Integration against `Dynamics.discountedOccupationalMeasure` for any a.e. strongly measurable
function. -/
theorem integral_discountedOccupationalMeasure_of_aestronglyMeasurable
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0)
    {f : TangentBundle I M → ℝ}
    (hf : AEStronglyMeasurable f
      (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M))) :
    ∫ z, f z ∂(discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)) =
      ∫ s in Iic (0 : ℝ), δ * Real.exp (δ * s) * f (curveVelocityLift I γ s) := by
  have hw_meas : Measurable (fun s : ℝ ↦ ENNReal.ofReal (δ * Real.exp (δ * s))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).measurable
  rw [toMeasure_discountedOccupationalMeasure] at hf ⊢
  rw [integral_map
      ((aemeasurable_curveVelocityLift_Iic I hγ).mono_ac (withDensity_absolutelyContinuous _ _))
      hf,
    integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg hδ.le (Real.exp_pos _).le), smul_eq_mul]

/-- Integration formula for `Dynamics.discountedOccupationalMeasure` against any integrable
function. -/
theorem integral_discountedOccupationalMeasure
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0)
    {f : TangentBundle I M → ℝ}
    (hf : Integrable f
      (discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M))) :
    ∫ z, f z ∂(discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)) =
      ∫ s in Iic (0 : ℝ), δ * Real.exp (δ * s) * f (curveVelocityLift I γ s) :=
  integral_discountedOccupationalMeasure_of_aestronglyMeasurable hδ hγ hf.aestronglyMeasurable

/-- For any `K`-Lipschitz curve `γ` on `(-∞, 0]` and continuous function
`f : TangentBundle I M → ℝ`, the exponentially weighted pullback
`s ↦ δ * Real.exp (δ * s) * f (curveVelocityLift I γ s)` is integrable on `(-∞, 0]` and its
integral equals the integral of `f` against `discountedOccupationalMeasure I hδ γ hγ`. -/
theorem integral_discountedOccupationalMeasure_of_continuous
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0)
    {K : ℝ≥0} (hLip : LipschitzOnWith K γ (Iic (0 : ℝ)))
    {f : TangentBundle I M → ℝ} (hf : Continuous f) :
    IntegrableOn (fun s ↦ δ * Real.exp (δ * s) * f (curveVelocityLift I γ s))
      (Iic (0 : ℝ)) volume ∧
    ∫ z, f z ∂(discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)) =
      ∫ s in Iic (0 : ℝ), δ * Real.exp (δ * s) * f (curveVelocityLift I γ s) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have : TopologicalSpace.MetrizableSpace (TangentBundle I M) :=
    metrizableSpace_tangentBundle I M
  have hS := isCompact_tangentBundle_norm_le (I := I) (M := M) K
  obtain ⟨z₀, _, hz₀⟩ := hS.exists_isMaxOn ⟨TotalSpace.mk' E (γ 0) 0, by simp⟩ hf.abs.continuousOn
  have hw_cont : Continuous (fun s : ℝ ↦ δ * Real.exp (δ * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint : IntegrableOn (fun s ↦ δ * Real.exp (δ * s) * f (curveVelocityLift I γ s))
      (Iic (0 : ℝ)) volume := by
    refine ((integrableOn_mul_exp_Iic hδ).mul_const |f z₀|).mono'
      (hw_cont.aestronglyMeasurable.mul
        (hf.comp_aestronglyMeasurable
          (aemeasurable_curveVelocityLift_Iic I hγ).aestronglyMeasurable)) ?_
    filter_upwards [ae_norm_curveVelocityLift_le_Iic I hLip] with s hs
    have hw_nn : 0 ≤ δ * Real.exp (δ * s) := mul_nonneg hδ.le (Real.exp_pos _).le
    rw [norm_mul, Real.norm_of_nonneg hw_nn, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hz₀ hs) hw_nn
  exact ⟨hint,
    integral_discountedOccupationalMeasure_of_aestronglyMeasurable hδ hγ hf.aestronglyMeasurable⟩

/-- **Integration by parts for discounted occupational measures:** for any `C¹` function
`φ : M → ℝ` and `K`-Lipschitz curve `γ` on `(-∞, 0]`, integrating `differentialLift I φ`
against `discountedOccupationalMeasure I hδ γ hγ` yields
`δ * (φ (γ 0) - ∫ z, φ z.1 ∂(discountedOccupationalMeasure I hδ γ hγ))`. -/
theorem integral_differentialLift_discountedOccupationalMeasure
    {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → M}
    (hγ : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval γ (-T) 0)
    {K : ℝ≥0} (hLip : LipschitzOnWith K γ (Iic (0 : ℝ)))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    ∫ z, differentialLift I φ z
        ∂(discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M)) =
      δ * (φ (γ 0) -
        ∫ z, φ z.1 ∂(discountedOccupationalMeasure I hδ γ hγ : Measure (TangentBundle I M))) := by
  obtain ⟨hint_lhs, heq_lhs⟩ := integral_discountedOccupationalMeasure_of_continuous
    hδ hγ hLip (continuous_differentialLift hφ)
  have hcont_φ : Continuous (fun z : TangentBundle I M ↦ φ z.1) :=
    hφ.continuous.comp (FiberBundle.continuous_proj E (TangentSpace I))
  obtain ⟨hint_rhs, heq_rhs⟩ :=
    integral_discountedOccupationalMeasure_of_continuous hδ hγ hLip hcont_φ
  simp only [curveVelocityLift_proj] at hint_rhs heq_rhs
  obtain ⟨K_φ, hK_φ⟩ := hφ.lipschitz_of_compact
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_univ (X := M)).exists_isMaxOn ⟨γ 0, mem_univ _⟩
    hφ.continuous.abs.continuousOn
  let w : ℝ → ℝ := fun s ↦ δ * Real.exp (δ * s)
  have hw_deriv : ∀ s : ℝ, deriv w s = δ * w s := fun s ↦
    ((hasDerivAt_exp_mul_const δ s).const_mul δ).deriv
  have hibp : ∀ᶠ T : ℝ in atTop,
      ∫ s in (-T)..0, w s * differentialLift I φ (curveVelocityLift I γ s) =
        δ * φ (γ 0) - w (-T) * φ (γ (-T)) - δ * ∫ s in (-T)..0, w s * φ (γ s) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hw_ac : AbsolutelyContinuousOnInterval w (-T) 0 :=
      ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffOn
        (n := 1)).absolutelyContinuousOnInterval
    have hg_ac : AbsolutelyContinuousOnInterval (φ ∘ γ) (-T) 0 :=
      hK_φ.comp_absolutelyContinuousOnInterval (hγ T hT)
    have hparts := hw_ac.integral_mul_deriv_eq_deriv_mul hg_ac
    have hlhs : ∫ s in (-T)..0, w s * differentialLift I φ (curveVelocityLift I γ s) =
        ∫ s in (-T)..0, w s * deriv (φ ∘ γ) s := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le (neg_nonpos.mpr hT.le)]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
        ((hγ T hT).ae_mdifferentiableAt (I := I))] with s hs hsIoc
      have hcd := TauCeti.Manifold.hasDerivAt_comp_curve
        ((hφ (γ s)).mdifferentiableAt one_ne_zero)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hs hsIoc))
      rw [hcd.deriv, differentialLift_apply, curveVelocityLift_apply]; rfl
    have hrhs : ∫ s in (-T)..0, deriv w s * (φ ∘ γ) s =
        δ * ∫ s in (-T)..0, w s * φ (γ s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [Function.comp_apply]
        rw [hw_deriv s, mul_assoc]
    have hw0 : w 0 * (φ ∘ γ) 0 = δ * φ (γ 0) := by simp [w]
    rw [hlhs, hparts, hw0, hrhs]
    rfl
  have hlim_bdry : Tendsto (fun T : ℝ ↦ w (-T) * φ (γ (-T))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun T : ℝ ↦ Real.exp (δ * (-T))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hδ tendsto_neg_atTop_atBot)
    have hexp0 : Tendsto (fun T : ℝ ↦ w (-T) * |φ x₀|) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hexp.const_mul δ).mul_const |φ x₀|
    refine squeeze_zero_norm (a := fun T ↦ w (-T) * |φ x₀|) (fun T ↦ ?_) hexp0
    have hw_nn : 0 ≤ w (-T) := mul_nonneg hδ.le (Real.exp_pos _).le
    rw [norm_mul, Real.norm_of_nonneg hw_nn, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hx₀ (mem_univ _)) hw_nn
  have hlim_lhs := intervalIntegral_tendsto_integral_Iic 0 hint_lhs tendsto_neg_atTop_atBot
  have hlim_rhs : Tendsto
      (fun T : ℝ ↦ δ * φ (γ 0) - w (-T) * φ (γ (-T)) - δ * ∫ s in (-T)..0, w s * φ (γ s))
      atTop (𝓝 (δ * φ (γ 0) - 0 - δ * ∫ s in Iic (0 : ℝ), w s * φ (γ s))) :=
    (tendsto_const_nhds.sub hlim_bdry).sub
      ((intervalIntegral_tendsto_integral_Iic 0 hint_rhs tendsto_neg_atTop_atBot).const_mul δ)
  have heq_Iic := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (hibp.mono fun _ h ↦ h.symm))
  rw [heq_lhs, heq_rhs]
  change ∫ s in Iic (0 : ℝ), w s * differentialLift I φ (curveVelocityLift I γ s) =
    δ * (φ (γ 0) - ∫ s in Iic (0 : ℝ), w s * φ (γ s))
  linarith

/-- **Closedness of weak-* cluster points of discounted occupational measures as `δ → 0⁺`:**
Along any `NeBot` filter `l`, if `0 < δ i`, `δ i → 0`, `γ i` are `K`-Lipschitz on `(-∞, 0]`, and
`discountedOccupationalMeasure I (hδ i) (γ i) (hγ i)` converges weakly along `l` to `μ`, then `μ`
is a closed measure supported in `{z : TangentBundle I M | ‖z.2‖ ≤ K}`. -/
theorem isClosedMeasure_of_tendsto_discountedOccupationalMeasure
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) (hδ_tend : Tendsto δ l (𝓝 0))
    {K : ℝ≥0} {γ : ι → ℝ → M}
    {hγ : ∀ i, ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval (γ i) (-T) 0}
    (hLip : ∀ i, LipschitzOnWith K (γ i) (Iic (0 : ℝ)))
    {μ : ProbabilityMeasure (TangentBundle I M)}
    (htend : Tendsto (fun i ↦ discountedOccupationalMeasure I (hδ i) (γ i) (hγ i)) l (𝓝 μ)) :
    IsClosedMeasure I μ ∧
      (μ : Measure (TangentBundle I M)).support ⊆ {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ)} := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hK : IsCompact {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ)} :=
    isCompact_tangentBundle_norm_le (I := I) (M := M) K
  obtain ⟨hμ_supp, htend_int⟩ := tendsto_integral_of_support_subset_isCompact hK htend
    (Eventually.of_forall fun i ↦
      support_discountedOccupationalMeasure_subset_norm_le (hδ i) (hγ i) (hLip i))
  refine ⟨⟨integrable_of_continuous_of_support_subset_isCompact hK hμ_supp
    (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)), fun ψ hψ ↦ ?_⟩, hμ_supp⟩
  have ⟨i₀⟩ := Filter.nonempty_of_neBot l
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_univ (X := M)).exists_isMaxOn ⟨γ i₀ 0, mem_univ _⟩
    hψ.continuous.abs.continuousOn
  set B := |ψ x₀|
  have hB : ∀ x : M, |ψ x| ≤ B := fun x ↦ hx₀ (mem_univ x)
  refine tendsto_nhds_unique (htend_int (continuous_differentialLift hψ))
    (squeeze_zero_norm (a := fun i ↦ δ i * (2 * B)) (fun i ↦ ?_)
      (by simpa only [zero_mul] using hδ_tend.mul_const (2 * B)))
  let νi : Measure (TangentBundle I M) := discountedOccupationalMeasure I (hδ i) (γ i) (hγ i)
  rw [Real.norm_eq_abs,
    integral_differentialLift_discountedOccupationalMeasure (hδ i) (hγ i) (hLip i) hψ,
    abs_mul, abs_of_pos (hδ i)]
  refine mul_le_mul_of_nonneg_left ?_ (hδ i).le
  have hint_bd : |∫ z, ψ z.1 ∂νi| ≤ B := by
    rw [← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := νi) (C := B)
        (Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hB z.1)
  calc |ψ (γ i 0) - ∫ z, ψ z.1 ∂νi|
      ≤ |ψ (γ i 0)| + |∫ z, ψ z.1 ∂νi| := abs_sub _ _
    _ ≤ B + B := add_le_add (hB _) hint_bd
    _ = 2 * B := by ring

/-- **Sequential weak-* compactness of discounted occupational measures as `δ_n → 0⁺`:**
Given `0 < δ n` with `δ n → 0` and `K`-Lipschitz curves `γ n` on `(-∞, 0]` staying in a closed
set `S ⊆ M`, there exist a strictly increasing subsequence `φ : ℕ → ℕ` and a closed probability
measure `μ` on `TangentBundle I M` supported in `{z | ‖z.2‖ ≤ K ∧ z.1 ∈ S}` such that the
discounted occupational measures along `φ` converge weakly to `μ`, and for every continuous
`f : TangentBundle I M → ℝ`,
`∫ s in Iic 0, δ (φ k) * Real.exp (δ (φ k) * s) * f (curveVelocityLift I (γ (φ k)) s)`
tends to `∫ z, f z ∂μ`. -/
theorem exists_subseq_tendsto_isClosedMeasure_discountedOccupationalMeasure
    {K : ℝ≥0} {S : Set M} (hS : IsClosed S)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ_tend : Tendsto δ atTop (𝓝 0))
    {γ : ℕ → ℝ → M} (hLip : ∀ n, LipschitzOnWith K (γ n) (Iic (0 : ℝ)))
    (hγS : ∀ n, ∀ s ≤ 0, γ n s ∈ S) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (TangentBundle I M)),
      StrictMono φ ∧
      (∀ hγ : ∀ n, ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval (γ n) (-T) 0,
        Tendsto (fun k ↦ discountedOccupationalMeasure I (hδ (φ k)) (γ (φ k)) (hγ (φ k)))
          atTop (𝓝 μ)) ∧
      IsClosedMeasure I μ ∧
      (μ : Measure (TangentBundle I M)).support ⊆
        {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ) ∧ z.1 ∈ S} ∧
      ∀ {f : TangentBundle I M → ℝ}, Continuous f →
        Tendsto (fun k ↦ ∫ s in Iic (0 : ℝ),
          δ (φ k) * Real.exp (δ (φ k) * s) * f (curveVelocityLift I (γ (φ k)) s))
          atTop (𝓝 (∫ z, f z ∂(μ : Measure (TangentBundle I M)))) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hγAC : ∀ n, ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval (γ n) (-T) 0 :=
    fun n ↦ (hLip n).absolutelyContinuousOnInterval_Iic
  let μn : ℕ → ProbabilityMeasure (TangentBundle I M) := fun n ↦
    discountedOccupationalMeasure I (hδ n) (γ n) (hγAC n)
  have hK := isCompact_tangentBundle_norm_le_inter (I := I) (M := M) K hS
  have hsupp_n : ∀ n, (μn n : Measure (TangentBundle I M)).support ⊆
      {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ) ∧ z.1 ∈ S} := fun n ↦
    support_discountedOccupationalMeasure_subset (hδ n) (hγAC n) (hLip n) hS (hγS n)
  have : TopologicalSpace.MetrizableSpace (TangentBundle I M) := metrizableSpace_tangentBundle I M
  obtain ⟨μ, -, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_probabilityMeasure_subset_compact hK).tendsto_subseq hsupp_n
  have hφ_tend' : Tendsto
      (fun k ↦ discountedOccupationalMeasure I (hδ (φ k)) (γ (φ k)) (hγAC (φ k)))
      atTop (𝓝 μ) := hφ_tend
  obtain ⟨hμ_supp, htend_int⟩ := tendsto_integral_of_support_subset_isCompact hK hφ_tend
    (Eventually.of_forall fun k ↦ hsupp_n (φ k))
  have hclosed_μ : IsClosedMeasure I μ :=
    (isClosedMeasure_of_tendsto_discountedOccupationalMeasure
      (fun k ↦ hδ (φ k)) (hδ_tend.comp hφ_mono.tendsto_atTop)
      (fun k ↦ hLip (φ k)) hφ_tend').1
  refine ⟨φ, μ, hφ_mono, fun _ ↦ hφ_tend', hclosed_μ, hμ_supp, fun {f} hf ↦
    (htend_int hf).congr fun k ↦
      (integral_discountedOccupationalMeasure_of_continuous
        (hδ (φ k)) (hγAC (φ k)) (hLip (φ k)) hf).2⟩

end DiscountedOccupationalMeasure

section SequentialOccupationCompactness

/-- **Weak-* compactness of occupational measures of equi-Lipschitz curves:**
Given a sequence of `K`-Lipschitz curves `γ n` on `[a n, b n]` staying in a closed set `S ⊆ M`
with `a n < b n` and `b n - a n → ∞`, there exist a strictly increasing subsequence
`φ : ℕ → ℕ` and a closed probability measure `μ` on `TangentBundle I M` supported in
`{z | ‖z.2‖ ≤ K ∧ z.1 ∈ S}` such that the occupational measures along `φ` converge weakly to
`μ`, and for every continuous `f : TangentBundle I M → ℝ`,
`(b (φ k) - a (φ k))⁻¹ * ∫ t in a (φ k)..b (φ k), f (curveVelocityLift I (γ (φ k)) t)`
tends to `∫ z, f z ∂μ`. -/
theorem exists_subseq_tendsto_isClosedMeasure_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]
    {K : ℝ≥0} {S : Set M} (hS : IsClosed S)
    {γ : ℕ → ℝ → M} {a b : ℕ → ℝ} (hab : ∀ n, a n < b n)
    (hLip : ∀ n, LipschitzOnWith K (γ n) (Icc (a n) (b n)))
    (hγS : ∀ n, ∀ t ∈ Icc (a n) (b n), γ n t ∈ S)
    (hlen : Tendsto (fun n ↦ b n - a n) atTop atTop) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (TangentBundle I M)),
      StrictMono φ ∧
      (∀ hγ : ∀ n, AbsolutelyContinuousOnInterval (γ n) (a n) (b n),
        Tendsto (fun k ↦ curveOccupationalMeasure I (γ (φ k)) (a (φ k)) (b (φ k))
          (hab (φ k)) (hγ (φ k))) atTop (𝓝 μ)) ∧
      IsClosedMeasure I μ ∧
      (μ : Measure (TangentBundle I M)).support ⊆
        {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ) ∧ z.1 ∈ S} ∧
      ∀ {f : TangentBundle I M → ℝ}, Continuous f →
        Tendsto (fun k ↦ (b (φ k) - a (φ k))⁻¹ *
          ∫ t in a (φ k)..b (φ k), f (curveVelocityLift I (γ (φ k)) t))
          atTop (𝓝 (∫ z, f z ∂(μ : Measure (TangentBundle I M)))) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hγAC : ∀ n, AbsolutelyContinuousOnInterval (γ n) (a n) (b n) := fun n ↦
    ((hLip n).mono (uIcc_of_le (hab n).le).subset).absolutelyContinuousOnInterval
  let μn : ℕ → ProbabilityMeasure (TangentBundle I M) := fun n ↦
    curveOccupationalMeasure I (γ n) (a n) (b n) (hab n) (hγAC n)
  let K_set : Set (TangentBundle I M) :=
    {z : TangentBundle I M | ‖z.2‖ ≤ (K : ℝ) ∧ z.1 ∈ S}
  have hK : IsCompact K_set := isCompact_tangentBundle_norm_le_inter (I := I) (M := M) K hS
  have hsupp_n : ∀ n, (μn n : Measure (TangentBundle I M)).support ⊆ K_set := fun n ↦
    support_curveOccupationalMeasure_subset (hab n) (hγAC n) (hLip n) hS (hγS n)
  have : TopologicalSpace.MetrizableSpace (TangentBundle I M) :=
    metrizableSpace_tangentBundle I M
  have hcomp_prob : IsCompact {ν : ProbabilityMeasure (TangentBundle I M) |
      (ν : Measure (TangentBundle I M)).support ⊆ K_set} :=
    isCompact_probabilityMeasure_subset_compact hK
  obtain ⟨μ, -, φ, hφ_mono, hφ_tend⟩ := hcomp_prob.tendsto_subseq hsupp_n
  obtain ⟨hμ_supp, htend_int⟩ := tendsto_integral_of_support_subset_isCompact hK hφ_tend
    (Eventually.of_forall fun k ↦ hsupp_n (φ k))
  have hclosed_μ : IsClosedMeasure I μ := by
    refine ⟨integrable_of_continuous_of_support_subset_isCompact hK hμ_supp
      (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)), fun ψ hψ ↦ ?_⟩
    have hlim1 := htend_int (continuous_differentialLift hψ)
    have hbdd_ψ : ∃ B : ℝ, ∀ x : M, |ψ x| ≤ B := by
      have hne : Nonempty M := ⟨γ 0 (a 0)⟩
      obtain ⟨x₀, _, hx₀⟩ :=
        (isCompact_univ (X := M)).exists_isMaxOn ⟨hne.some, mem_univ _⟩
          hψ.continuous.abs.continuousOn
      exact ⟨|ψ x₀|, fun x ↦ hx₀ (mem_univ x)⟩
    obtain ⟨B, hB⟩ := hbdd_ψ
    have hlim2 : Tendsto (fun k ↦ ∫ z, differentialLift I ψ z
        ∂(μn (φ k) : Measure (TangentBundle I M))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k ↦ (2 * B) / (b (φ k) - a (φ k))) ?_ ?_
      · intro k
        change |∫ z, differentialLift I ψ z ∂(μn (φ k) : Measure (TangentBundle I M))| ≤ _
        rw [integral_differentialLift_curveOccupationalMeasure (hab (φ k)) (hγAC (φ k)) hψ,
          abs_div, abs_of_pos (sub_pos.mpr (hab (φ k)))]
        refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr (hab (φ k))).le
        calc |ψ (γ (φ k) (b (φ k))) - ψ (γ (φ k) (a (φ k)))|
            ≤ |ψ (γ (φ k) (b (φ k)))| + |ψ (γ (φ k) (a (φ k)))| := abs_sub _ _
          _ ≤ B + B := add_le_add (hB _) (hB _)
          _ = 2 * B := by ring
      · exact tendsto_const_nhds.div_atTop (hlen.comp hφ_mono.tendsto_atTop)
    exact tendsto_nhds_unique hlim1 hlim2
  refine ⟨φ, μ, hφ_mono, fun _ ↦ hφ_tend, hclosed_μ, hμ_supp, fun {f} hf ↦ ?_⟩
  refine (htend_int hf).congr fun k ↦ ?_
  exact integral_curveOccupationalMeasure_of_continuous (hab (φ k)) (hγAC (φ k)) hf

end SequentialOccupationCompactness

section Witnesses

/-- Positive witness for `Dynamics.exists_subseq_tendsto_isClosedMeasure_of_lipschitz` on the
unit circle using constant curves `γ_n(t) = 1`. -/
theorem witness_circle_weakCompactness :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ∞ M) (_ : RiemannianBundle fun x : M ↦ TangentSpace (𝓡 1) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M) (_ : CompactSpace M)
      (_ : MeasurableSpace (TangentBundle (𝓡 1) M)) (_ : BorelSpace (TangentBundle (𝓡 1) M)),
      ∃ (γ : ℕ → ℝ → M) (a b : ℕ → ℝ) (hab : ∀ n, a n < b n) (φ : ℕ → ℕ)
        (μ : ProbabilityMeasure (TangentBundle (𝓡 1) M)),
        StrictMono φ ∧
        (∀ hγ : ∀ n, AbsolutelyContinuousOnInterval (γ n) (a n) (b n),
          Tendsto (fun k ↦ curveOccupationalMeasure (𝓡 1) (γ (φ k)) (a (φ k)) (b (φ k))
            (hab (φ k)) (hγ (φ k))) atTop (𝓝 μ)) ∧
        IsClosedMeasure (𝓡 1) μ := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      (IsConnected.isPreconnected (isConnected_sphere hrank (0 : ℂ) zero_le_one))
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let instM : MetricSpace (Metric.sphere (0 : ℂ) 1) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (Metric.sphere (0 : ℂ) 1)
  let _ : MeasurableSpace (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1)) :=
    borel (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1))
  have : BorelSpace (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1)) := ⟨rfl⟩
  let x₀ : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  let γ : ℕ → ℝ → Metric.sphere (0 : ℂ) 1 := fun _ _ ↦ x₀
  let a : ℕ → ℝ := fun _ ↦ 0
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hab : ∀ n, a n < b n := fun n ↦ by positivity
  have : IsManifold (𝓡 1) ∞ (Metric.sphere (0 : ℂ) 1) := IsManifold.of_le (n := ⊤) le_top
  have instContRiem : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le (by simp)
  have hLip : ∀ n, @LipschitzOnWith ℝ (Metric.sphere (0 : ℂ) 1) _
      instM.toPseudoEMetricSpace (0 : ℝ≥0) (γ n) (Icc (a n) (b n)) := by
    intro _ s _ t _
    simp only [γ, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero]
    rw [@edist_dist _ instM.toPseudoMetricSpace x₀ x₀,
      @dist_self _ instM.toPseudoMetricSpace x₀, ENNReal.ofReal_zero]
  have hlen : Tendsto (fun n ↦ b n - a n) atTop atTop := by
    simpa [a, b] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨φ, μ, hφ, htend, hclosed, -, -⟩ :=
    @exists_subseq_tendsto_isClosedMeasure_of_lipschitz
      _ _ _ _ _ _ _ _ (Metric.sphere (0 : ℂ) 1) instM _ _ _ _ instContRiem
      _ _ _ _ _ isClosed_univ _ _ _ hab hLip (fun _ _ _ ↦ mem_univ _) hlen
  exact ⟨Metric.sphere (0 : ℂ) 1, instM, inferInstance, inferInstance, inferInstance,
    instContRiem, inferInstance, inferInstance, inferInstance, inferInstance,
    γ, a, b, hab, φ, μ, hφ, htend, hclosed⟩

/-- Positive witness for
`Dynamics.exists_subseq_tendsto_isClosedMeasure_discountedOccupationalMeasure` on the unit circle
using non-constant oscillating curves and discount rates `δ_n = (n + 1)⁻¹ → 0`. -/
theorem witness_circle_discounted_weakCompactness :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ∞ M) (_ : RiemannianBundle fun x : M ↦ TangentSpace (𝓡 1) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M) (_ : CompactSpace M)
      (_ : MeasurableSpace (TangentBundle (𝓡 1) M)) (_ : BorelSpace (TangentBundle (𝓡 1) M)),
      ∃ (K : ℝ≥0) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (γ : ℕ → ℝ → M) (φ : ℕ → ℕ)
        (μ : ProbabilityMeasure (TangentBundle (𝓡 1) M)),
        (∀ n, γ n 0 ≠ γ n (-(Real.pi / 2))) ∧ Tendsto δ atTop (𝓝 0) ∧
        (∀ n, LipschitzOnWith K (γ n) (Iic (0 : ℝ))) ∧ StrictMono φ ∧
        (∀ hγ : ∀ n, ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval (γ n) (-T) 0,
          Tendsto (fun k ↦ discountedOccupationalMeasure (𝓡 1) (hδ (φ k)) (γ (φ k)) (hγ (φ k)))
            atTop (𝓝 μ)) ∧
        IsClosedMeasure (𝓡 1) μ := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      ((isConnected_sphere hrank (0 : ℂ) zero_le_one).isPreconnected)
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let instM : MetricSpace (Metric.sphere (0 : ℂ) 1) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (Metric.sphere (0 : ℂ) 1)
  let _ : MeasurableSpace (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1)) :=
    borel (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1))
  have : BorelSpace (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1)) := ⟨rfl⟩
  have : IsManifold (𝓡 1) ∞ (Metric.sphere (0 : ℂ) 1) := IsManifold.of_le (n := ∞) le_rfl
  have instContRiem : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le (by simp)
  let x₀ : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  obtain ⟨r, hr, C, htgt, hLip_symm⟩ := exists_lipschitzOnWith_extChartAt_symm (I := 𝓡 1) x₀
  obtain ⟨v₁, hv₁_norm⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 1)) (by positivity : 0 ≤ r / 2)
  let c : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ extChartAt (𝓡 1) x₀ x₀ + Real.sin s • v₁
  have hc_mem : ∀ s : ℝ, c s ∈ closedBall (extChartAt (𝓡 1) x₀ x₀) r := fun s ↦ by
    rw [mem_closedBall, dist_self_add_left, norm_smul, hv₁_norm, Real.norm_eq_abs]
    calc |Real.sin s| * (r / 2) ≤ 1 * (r / 2) :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one s) (by positivity)
      _ ≤ r := by linarith
  have hc_lip : LipschitzWith ⟨r / 2, by positivity⟩ c :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      dsimp only [c]
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv₁_norm, ← dist_eq_norm]
      change dist (Real.sin s) (Real.sin t) * (r / 2) ≤ (r / 2) * dist s t
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul s t)
        (by positivity)
  let γ₀ : ℝ → Metric.sphere (0 : ℂ) 1 := (extChartAt (𝓡 1) x₀).symm ∘ c
  have hγ₀_lip := @LipschitzOnWith.comp _ _ _ _ _ instM.toPseudoEMetricSpace
    _ (Iic (0 : ℝ)) _ _ _ _ hLip_symm hc_lip.lipschitzOnWith fun s _ ↦ hc_mem s
  have hγ₀_ne : γ₀ 0 ≠ γ₀ (-(Real.pi / 2)) := fun heq ↦ by
    have hinj := (extChartAt (𝓡 1) x₀).symm.injOn (htgt (hc_mem 0))
      (htgt (hc_mem (-(Real.pi / 2)))) heq
    have hv₁0 : v₁ = 0 := by simpa [c] using hinj
    rw [hv₁0, norm_zero] at hv₁_norm
    linarith
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ_tend : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨φ, μ, hφ, htend, hclosed, -, -⟩ :=
    @exists_subseq_tendsto_isClosedMeasure_discountedOccupationalMeasure
      _ _ _ _ _ _ _ _ (Metric.sphere (0 : ℂ) 1) instM _ _ _ _ instContRiem
      _ _ _ _ _ isClosed_univ δ hδ hδ_tend (fun _ ↦ γ₀) (fun _ ↦ hγ₀_lip)
      (fun _ _ _ ↦ mem_univ _)
  exact ⟨Metric.sphere (0 : ℂ) 1, instM, inferInstance, inferInstance, inferInstance,
    instContRiem, inferInstance, inferInstance, inferInstance, inferInstance,
    C * ⟨r / 2, by positivity⟩, δ, hδ, fun _ ↦ γ₀, φ, μ, fun _ ↦ hγ₀_ne, hδ_tend,
    fun _ ↦ hγ₀_lip, hφ, htend, hclosed⟩

end Witnesses

end Dynamics
