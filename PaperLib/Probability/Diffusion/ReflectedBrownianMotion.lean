/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import PaperLib.Probability.Diffusion.FellerDiffusion

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PaperLib.Probability.Diffusion.NeumannPathUniqueness
import PaperLib.Probability.Diffusion.SkorokhodWienerLaw

/-!
# Reflected Brownian Motion and the Skorokhod Problem on Smooth Domains

This module formulates the Stroock–Varadhan Neumann submartingale problem
(`IsReflectedBrownianPathLaw`) and the Lions–Sznitman Skorokhod stochastic differential equation
realization (`HasSkorokhodRealization`) on `EuclideanSpace ℝ (Fin d)`, establishes homogeneous
Neumann martingale consequences, translation invariance, flat-boundary coordinate Brownian
projections, and sharpness witnesses, proves the Stroock–Varadhan existence-and-uniqueness and
Lions–Sznitman Skorokhod realization theorems on uniformly $C^{2,\alpha}$ defining-function
domains, and derives the canonical selector `reflectedBrownianPathLaw` and its equivariance API.

## Main declarations

* `ProbabilityTheory.euclPathAddConst`, `ProbabilityTheory.euclPathCoord`,
  `ProbabilityTheory.IsReflectedBrownianPathLaw`,
  `ProbabilityTheory.isReflectedBrownianPathLaw_iff`,
  `ProbabilityTheory.IsReflectedBrownianPathLaw.martingale_of_neumann`,
  `ProbabilityTheory.IsReflectedBrownianPathLaw.integral_dynkin_eq_zero_of_neumann`,
  `ProbabilityTheory.IsReflectedBrownianPathLaw.shift`,
  `ProbabilityTheory.reflectedBrownianPathLaw`.
* `ProbabilityTheory.stieltjesOfMonotonePath`, `ProbabilityTheory.HasSkorokhodRealization`,
  `ProbabilityTheory.hasSkorokhodRealization_iff`,
  `ProbabilityTheory.HasSkorokhodRealization.map_coord_eq_wienerPathLaw_of_normal_zero`.
* `ProbabilityTheory.isReflectedBrownianPathLaw_empty`,
  `ProbabilityTheory.existsUnique_isReflectedBrownianPathLaw_empty`,
  `ProbabilityTheory.reflectedBrownianPathLaw_empty`,
  `ProbabilityTheory.realToFin1Path`, `ProbabilityTheory.fin1WienerPathLaw`,
  `ProbabilityTheory.isReflectedBrownianPathLaw_univ_fin1`,
  `ProbabilityTheory.hasSkorokhodRealization_univ_fin1`,
  `ProbabilityTheory.isReflectedBrownianPathLaw_constPathLaw_fin0`,
  `ProbabilityTheory.not_isReflectedBrownianPathLaw_constPathLaw_univ`,
  `ProbabilityTheory.not_isReflectedBrownianPathLaw_fin1WienerPathLaw_halfSpace`.
* `ProbabilityTheory.existsUnique_isReflectedBrownianPathLaw`,
  `ProbabilityTheory.hasSkorokhodRealization_of_isReflectedBrownianPathLaw`,
  `ProbabilityTheory.isReflectedBrownianPathLaw_reflectedBrownianPathLaw`,
  `ProbabilityTheory.eq_reflectedBrownianPathLaw_of_isReflectedBrownianPathLaw`,
  `ProbabilityTheory.eq_of_isReflectedBrownianPathLaw`,
  `ProbabilityTheory.hasSkorokhodRealization_reflectedBrownianPathLaw`,
  `ProbabilityTheory.reflectedBrownianPathLaw_image_add_right`,
  `ProbabilityTheory.reflectedBrownianPathLaw_add_eq_map`,
  `ProbabilityTheory.map_coord_reflectedBrownianPathLaw_eq_wienerPathLaw`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped ENNReal Gradient InnerProductSpace Laplacian NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Euclidean path translations, Stroock–Varadhan Neumann submartingale problem & selector -/

section SubmartingaleProblemAndSelector

/-- Translate a continuous Euclidean trajectory `ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))` spatially by
`v : EuclideanSpace ℝ (Fin d)`. -/
def euclPathAddConst {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  fun ω ↦ ⟨fun t ↦ ω t + v, ω.continuous.add continuous_const⟩

lemma euclPathAddConst_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    euclPathAddConst v ω = ⟨fun t ↦ ω t + v, ω.continuous.add continuous_const⟩ := rfl

@[simp, grind =]
theorem euclPathAddConst_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    euclPathAddConst v ω t = ω t + v := rfl

@[simp, grind =]
theorem euclPathAddConst_zero {d : ℕ} (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    euclPathAddConst 0 ω = ω := by ext t; simp

/-- Composing two spatial Euclidean path translations adds their shift vectors. -/
theorem euclPathAddConst_add {d : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin d))
    (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    euclPathAddConst v₁ (euclPathAddConst v₂ ω) = euclPathAddConst (v₁ + v₂) ω := by
  ext t; simp [add_assoc, add_comm]

/-- Spatial translation `euclPathAddConst v` is continuous in the compact-open topology. -/
theorem continuous_euclPathAddConst {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (euclPathAddConst v) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_eval.add continuous_const)

/-- Spatial translation `euclPathAddConst v` is Borel measurable on
`C(ℝ≥0, EuclideanSpace ℝ (Fin d))`. -/
theorem measurable_euclPathAddConst {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (euclPathAddConst v) :=
  (continuous_euclPathAddConst v).measurable

/-- Extract the `i`-th coordinate trajectory `t ↦ ω t i` of a continuous Euclidean path
`ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))`. -/
def euclPathCoord {d : ℕ} (i : Fin d)
    (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ ω t i, (EuclideanSpace.proj i).continuous.comp ω.continuous⟩

lemma euclPathCoord_def {d : ℕ} (i : Fin d) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    euclPathCoord i ω = ⟨fun t ↦ ω t i, (EuclideanSpace.proj i).continuous.comp ω.continuous⟩ :=
  rfl

@[simp, grind =]
theorem euclPathCoord_apply {d : ℕ} (i : Fin d)
    (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) :
    euclPathCoord i ω t = ω t i := rfl

/-- Coordinate path extraction `euclPathCoord i` is continuous in the compact-open topology. -/
theorem continuous_euclPathCoord {d : ℕ} (i : Fin d) : Continuous (euclPathCoord i) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((EuclideanSpace.proj i).continuous.comp continuous_eval)

/-- Coordinate path extraction `euclPathCoord i` is Borel measurable. -/
theorem measurable_euclPathCoord {d : ℕ} (i : Fin d) : Measurable (euclPathCoord i) :=
  (continuous_euclPathCoord i).measurable

private lemma comap_euclPathAddConst_pathFiltration {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    MeasurableSpace.comap (euclPathAddConst v)
        (pathFiltration (EuclideanSpace ℝ (Fin d)) t) =
      pathFiltration (EuclideanSpace ℝ (Fin d)) t := by
  have hle (u : EuclideanSpace ℝ (Fin d)) :
      MeasurableSpace.comap (euclPathAddConst u)
        (pathFiltration (EuclideanSpace ℝ (Fin d)) t) ≤
        pathFiltration (EuclideanSpace ℝ (Fin d)) t := by
    rw [pathFiltration_def]
    simp only [Filtration.natural, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro s hs; rw [MeasurableSpace.comap_comp]
    refine Measurable.comap_le ?_
    change Measurable[pathFiltration (EuclideanSpace ℝ (Fin d)) t, _]
      (fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ ω s + u)
    exact (continuous_id.add continuous_const).measurable.comp
      ((measurable_eval_pathFiltration s).mono
        ((pathFiltration (EuclideanSpace ℝ (Fin d))).mono hs) le_rfl)
  refine le_antisymm (hle v) fun A hA ↦
    ⟨euclPathAddConst (-v) ⁻¹' A, hle (-v) _ ⟨A, hA, rfl⟩,
      by ext ω; simp [euclPathAddConst_add]⟩

private lemma isMarkovPathLawFamily_map_comp
    {S₁ S₂ : Type*} [TopologicalSpace S₁] [MeasurableSpace S₁]
    [TopologicalSpace S₂] [MeasurableSpace S₂] [BorelSpace S₂] [MeasurableEq S₂]
    {P : S₁ → Measure C(ℝ≥0, S₁)} (hP : IsMarkovPathLawFamily P)
    {g : S₂ → S₁} (hg : Measurable g) {Φ : C(ℝ≥0, S₁) → C(ℝ≥0, S₂)} (hΦ : Measurable Φ)
    (hzero : ∀ z w, w 0 = g z → Φ w 0 = z)
    (hstop : ∀ s w, pathStop s (Φ w) = Φ (pathStop s w))
    (hsh : ∀ s w, pathShift s (Φ w) = Φ (pathShift s w))
    (hstate : ∀ s w, g (Φ w s) = w s) :
    IsMarkovPathLawFamily (fun z ↦ (P (g z)).map Φ) := by
  let Q : S₂ → Measure C(ℝ≥0, S₂) := fun z ↦ (P (g z)).map Φ
  have hprob (z : S₂) : IsProbabilityMeasure (Q z) := by
    have := hP.isProbabilityMeasure (g z)
    exact ⟨by rw [Measure.map_apply hΦ .univ, preimage_univ, measure_univ]⟩
  have hQ_meas : Measurable Q :=
    Measure.measurable_of_measurable_coe _ fun A hA ↦ by
      rw [show (fun z ↦ Q z A) = fun z ↦ P (g z) (Φ ⁻¹' A) from
        funext fun _ ↦ Measure.map_apply hΦ hA]
      exact (Measure.measurable_coe (hΦ hA)).comp (hP.measurable.comp hg)
  refine IsMarkovPathLawFamily.mk hprob (fun z ↦ ?_) hQ_meas
    fun s z G H M₁ M₂ hG hH hGb hHb ↦ ?_
  · rw [ae_map_iff hΦ.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    filter_upwards [hP.ae_eval_zero_eq (g z)] with w hw0; exact hzero z w hw0
  · have h1 := hP.markov_integral s (g z)
      (G := fun w ↦ G (Φ w)) (H := fun w ↦ H (Φ w))
      (hG.comp hΦ) (hH.comp hΦ) (fun _ ↦ hGb _) (fun _ ↦ hHb _)
    have hL_m : Measurable (fun ω : C(ℝ≥0, S₂) ↦ G (pathStop s ω) * H (pathShift s ω)) :=
      (hG.comp (measurable_pathStop s)).mul (hH.comp (measurable_pathShift s))
    let κ : Kernel S₂ C(ℝ≥0, S₂) := ⟨Q, hQ_meas⟩
    have : IsMarkovKernel κ := ⟨hprob⟩
    have hR_m : Measurable (fun ω : C(ℝ≥0, S₂) ↦ G (pathStop s ω) * ∫ ω', H ω' ∂Q (ω s)) :=
      (hG.comp (measurable_pathStop s)).mul
        ((hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
          (ContinuousMap.measurable_eval s))
    rw [integral_map hΦ.aemeasurable hL_m.aestronglyMeasurable,
      integral_map hΦ.aemeasurable hR_m.aestronglyMeasurable]
    simp_rw [hstop s, hsh s]
    refine h1.trans (integral_congr_ae (.of_forall fun w ↦ ?_))
    dsimp only [Q]; rw [hstate s w, integral_map hΦ.aemeasurable hH.aestronglyMeasurable]

private lemma submartingale_map_pathFiltration
    {S₁ S₂ : Type*} [TopologicalSpace S₁] [SecondCountableTopology S₁] [MetrizableSpace S₁]
    [MeasurableSpace S₁] [BorelSpace S₁]
    [TopologicalSpace S₂] [SecondCountableTopology S₂] [MetrizableSpace S₂]
    [MeasurableSpace S₂] [BorelSpace S₂]
    {μ : Measure C(ℝ≥0, S₁)} [IsProbabilityMeasure μ]
    {Φ : C(ℝ≥0, S₁) → C(ℝ≥0, S₂)} (hΦ : Measurable Φ)
    {Ψ : C(ℝ≥0, S₂) → C(ℝ≥0, S₁)}
    (hcomap : ∀ t, MeasurableSpace.comap Φ (pathFiltration S₂ t) = pathFiltration S₁ t)
    (hΨ : ∀ t, Measurable[pathFiltration S₂ t, pathFiltration S₁ t] Ψ)
    {M₁ : ℝ≥0 → C(ℝ≥0, S₁) → ℝ} {M₂ : ℝ≥0 → C(ℝ≥0, S₂) → ℝ}
    (hsub : Submartingale M₁ (pathFiltration S₁) μ)
    (hcomp : ∀ t w, M₂ t (Φ w) = M₁ t w) (hinv : ∀ t ω, M₂ t ω = M₁ t (Ψ ω)) :
    Submartingale M₂ (pathFiltration S₂) (μ.map Φ) := by
  have : IsProbabilityMeasure (μ.map Φ) :=
    ⟨by rw [Measure.map_apply hΦ .univ, preimage_univ, measure_univ]⟩
  have hM₂_adp : StronglyAdapted (pathFiltration S₂) M₂ := fun t ↦ by
    rw [show M₂ t = M₁ t ∘ Ψ from funext (hinv t)]
    exact (hsub.stronglyAdapted t).comp_measurable (hΨ t)
  have hM₂_int (t : ℝ≥0) : Integrable (M₂ t) (μ.map Φ) := by
    rw [integrable_map_measure ((hM₂_adp t).mono ((pathFiltration S₂).le t)).aestronglyMeasurable
      hΦ.aemeasurable]
    exact (hsub.integrable t).congr (.of_forall fun w ↦ (hcomp t w).symm)
  refine submartingale_of_setIntegral_le hM₂_adp hM₂_int fun s t hst A hA ↦ ?_
  have hA_pre : MeasurableSet[pathFiltration S₁ s] (Φ ⁻¹' A) := by
    rw [← hcomap s]; exact ⟨A, hA, rfl⟩
  have hA_m : MeasurableSet A := (pathFiltration S₂).le s A hA
  have heq_set (r : ℝ≥0) : ∫ ω in A, M₂ r ω ∂(μ.map Φ) = ∫ w in Φ ⁻¹' A, M₁ r w ∂μ := by
    rw [setIntegral_map hA_m ((hM₂_adp r).mono ((pathFiltration S₂).le r)).aestronglyMeasurable
      hΦ.aemeasurable]
    exact setIntegral_congr_fun (hΦ hA_m) fun w _ ↦ hcomp r w
  rw [heq_set s, heq_set t]; exact hsub.setIntegral_le hst hA_pre

/-- **Stroock–Varadhan reflected Brownian path-law predicate** on `Ω ⊆ ℝ^d`:
a family `P : ℝ^d → Measure C(ℝ≥0, ℝ^d)` is a reflected Brownian path-law family on `Ω` if
1. `P` is a Markov continuous-path law family (`IsMarkovPathLawFamily P`),
2. `P z = constPathLaw z` for every `z ∉ closure Ω`,
3. for every `z ∈ closure Ω`, sample paths under `P z` remain in `closure Ω` for all `t ≥ 0`
   almost surely,
4. `z ↦ ∫ ω, f ω ∂P z` is continuous on `closure Ω` for every bounded continuous functional `f`,
5. for every `z ∈ closure Ω` and every `φ ∈ C^2(ℝ^d)` with `φ` and `Δ φ` globally bounded and
   inward normal derivative `⟪∇φ(q), inwardUnitNormal Ω q⟫ ≥ 0` on `frontier Ω`, the Dynkin
   compensated process `φ(ω_t) - φ(ω_0) - (1/2) ∫_0^t Δφ(ω_s) ds` is a `pathFiltration`-
   submartingale under `P z`. -/
def IsReflectedBrownianPathLaw {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : Prop :=
  IsMarkovPathLawFamily P ∧
    (∀ z, z ∉ closure Ω → P z = constPathLaw z) ∧
    (∀ z ∈ closure Ω, ∀ᵐ ω ∂P z, ∀ t : ℝ≥0, ω t ∈ closure Ω) ∧
    (∀ f : BoundedContinuousFunction C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ℝ,
      ContinuousOn (fun z ↦ ∫ ω, f ω ∂P z) (closure Ω)) ∧
    ∀ z ∈ closure Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 φ →
      (∃ M₀, ∀ x, |φ x| ≤ M₀) →
      (∃ M₂, ∀ x, |Δ φ x| ≤ M₂) →
      (∀ q ∈ frontier Ω, 0 ≤ ⟪gradient φ q, inwardUnitNormal Ω q⟫_ℝ) →
      Submartingale
        (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦
          φ (ω t) - φ (ω 0) -
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s)))
        (pathFiltration (EuclideanSpace ℝ (Fin d))) (P z)

@[simp, grind =]
theorem isReflectedBrownianPathLaw_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    IsReflectedBrownianPathLaw Ω P ↔
      IsMarkovPathLawFamily P ∧
        (∀ z, z ∉ closure Ω → P z = constPathLaw z) ∧
        (∀ z ∈ closure Ω, ∀ᵐ ω ∂P z, ∀ t : ℝ≥0, ω t ∈ closure Ω) ∧
        (∀ f : BoundedContinuousFunction C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ℝ,
          ContinuousOn (fun z ↦ ∫ ω, f ω ∂P z) (closure Ω)) ∧
        ∀ z ∈ closure Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ 2 φ →
          (∃ M₀, ∀ x, |φ x| ≤ M₀) →
          (∃ M₂, ∀ x, |Δ φ x| ≤ M₂) →
          (∀ q ∈ frontier Ω, 0 ≤ ⟪gradient φ q, inwardUnitNormal Ω q⟫_ℝ) →
          Submartingale
            (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦
              φ (ω t) - φ (ω 0) -
                (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s)))
            (pathFiltration (EuclideanSpace ℝ (Fin d))) (P z) := Iff.rfl

namespace IsReflectedBrownianPathLaw

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}

/-- Every reflected Brownian path-law family is a Markov path-law family. -/
theorem isMarkovPathLawFamily (hP : IsReflectedBrownianPathLaw Ω P) :
    IsMarkovPathLawFamily P := hP.1

/-- Every member `P z` of a reflected Brownian path-law family is a probability measure. -/
theorem isProbabilityMeasure (hP : IsReflectedBrownianPathLaw Ω P)
    (z : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (P z) :=
  hP.1.isProbabilityMeasure z

/-- Sample paths under `P z` start at `z` almost surely. -/
theorem ae_eval_zero_eq (hP : IsReflectedBrownianPathLaw Ω P)
    (z : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂P z, ω 0 = z :=
  hP.1.ae_eval_zero_eq z

/-- Outside `closure Ω`, `P z` equals `constPathLaw z`. -/
theorem eq_constPathLaw_of_notMem_closure (hP : IsReflectedBrownianPathLaw Ω P)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ closure Ω) : P z = constPathLaw z :=
  hP.2.1 z hz

/-- For `z ∈ closure Ω`, sample paths under `P z` remain in `closure Ω` for all `t ≥ 0` a.s. -/
theorem ae_mem_closure (hP : IsReflectedBrownianPathLaw Ω P)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) :
    ∀ᵐ ω ∂P z, ∀ t : ℝ≥0, ω t ∈ closure Ω :=
  hP.2.2.1 z hz

/-- Feller weak continuity of bounded continuous path expectations on `closure Ω`. -/
theorem continuousOn_integral (hP : IsReflectedBrownianPathLaw Ω P)
    (f : BoundedContinuousFunction C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ℝ) :
    ContinuousOn (fun z ↦ ∫ ω, f ω ∂P z) (closure Ω) :=
  hP.2.2.2.1 f

/-- Stroock–Varadhan Neumann submartingale property for `φ ∈ C^2` with bounded `φ` and `Δ φ` and
nonnegative inward normal derivative on `frontier Ω`. -/
theorem submartingale (hP : IsReflectedBrownianPathLaw Ω P)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∃ M₀, ∀ x, |φ x| ≤ M₀) (hM₂ : ∃ M₂, ∀ x, |Δ φ x| ≤ M₂)
    (hbc : ∀ q ∈ frontier Ω, 0 ≤ ⟪gradient φ q, inwardUnitNormal Ω q⟫_ℝ) :
    Submartingale
      (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦
        φ (ω t) - φ (ω 0) -
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s)))
      (pathFiltration (EuclideanSpace ℝ (Fin d))) (P z) :=
  hP.2.2.2.2 z hz φ hφ hM₀ hM₂ hbc

/-- **Homogeneous Neumann martingale theorem**: if `φ ∈ C^2(ℝ^d)` has bounded `φ` and `Δ φ` and
satisfies the homogeneous Neumann boundary condition
`⟪gradient φ q, inwardUnitNormal Ω q⟫_ℝ = 0` at every `q ∈ frontier Ω`, then for every
`z ∈ closure Ω` the Dynkin compensated process of `φ` is a `Martingale` with respect to
`pathFiltration (EuclideanSpace ℝ (Fin d))` under `P z`. -/
theorem martingale_of_neumann (hP : IsReflectedBrownianPathLaw Ω P)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∃ M₀, ∀ x, |φ x| ≤ M₀) (hM₂ : ∃ M₂, ∀ x, |Δ φ x| ≤ M₂)
    (hneu : ∀ q ∈ frontier Ω, ⟪gradient φ q, inwardUnitNormal Ω q⟫_ℝ = 0) :
    Martingale
      (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦
        φ (ω t) - φ (ω 0) -
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s)))
      (pathFiltration (EuclideanSpace ℝ (Fin d))) (P z) := by
  obtain ⟨M₀, hM₀_le⟩ := hM₀; obtain ⟨M₂, hM₂_le⟩ := hM₂
  have hsub_pos := hP.submartingale hz hφ ⟨M₀, hM₀_le⟩ ⟨M₂, hM₂_le⟩ fun q hq ↦ (hneu q hq).ge
  have hgrad_neg (q : EuclideanSpace ℝ (Fin d)) : gradient (-φ) q = -gradient φ q := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, fderiv_neg, FunLike.coe_neg, Pi.neg_apply, inner_neg_left,
      inner_gradient_left]
  have hsub_neg := hP.submartingale hz (φ := -φ) hφ.neg
    ⟨M₀, fun x ↦ by simpa using hM₀_le x⟩
    ⟨M₂, fun x ↦ by rw [InnerProductSpace.laplacian_neg, Pi.neg_apply, abs_neg]; exact hM₂_le x⟩
    fun q hq ↦ by rw [hgrad_neg, inner_neg_left, hneu q hq, neg_zero]
  let Mproc : ℝ≥0 → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ := fun t ω ↦
    φ (ω t) - φ (ω 0) - (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s))
  have hneg_eq : (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦
      (-φ) (ω t) - (-φ) (ω 0) -
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ (-φ) (ω (Real.toNNReal s))) = -Mproc := by
    ext t ω
    simp only [Pi.neg_apply, InnerProductSpace.laplacian_neg, intervalIntegral.integral_neg, Mproc]
    ring
  rw [hneg_eq] at hsub_neg
  have hsup : Supermartingale Mproc (pathFiltration (EuclideanSpace ℝ (Fin d))) (P z) := by
    simpa only [neg_neg] using hsub_neg.neg
  exact martingale_iff.mpr ⟨hsup, hsub_pos⟩

/-- **Homogeneous Neumann Dynkin expectation identity**: under the hypotheses of
`IsReflectedBrownianPathLaw.martingale_of_neumann`, for every `z ∈ closure Ω` and `t : ℝ≥0`,
`∫ ω, (φ (ω t) - φ z - (1 / 2) * ∫ s in 0..t, Δ φ (ω s.toNNReal)) ∂P z = 0`. -/
theorem integral_dynkin_eq_zero_of_neumann (hP : IsReflectedBrownianPathLaw Ω P)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∃ M₀, ∀ x, |φ x| ≤ M₀) (hM₂ : ∃ M₂, ∀ x, |Δ φ x| ≤ M₂)
    (hneu : ∀ q ∈ frontier Ω, ⟪gradient φ q, inwardUnitNormal Ω q⟫_ℝ = 0) (t : ℝ≥0) :
    ∫ ω, (φ (ω t) - φ z -
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s))) ∂P z = 0 := by
  have := hP.isProbabilityMeasure z
  have hM := hP.martingale_of_neumann hz hφ hM₀ hM₂ hneu
  have h0 := hM.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  simp only [Measure.restrict_univ, sub_self, NNReal.coe_zero, intervalIntegral.integral_same,
    mul_zero, integral_zero] at h0
  have hae : (fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦
      φ (ω t) - φ z - (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s))) =ᵐ[P z]
      fun ω ↦ φ (ω t) - φ (ω 0) -
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s)) := by
    filter_upwards [hP.ae_eval_zero_eq z] with ω hω0; rw [hω0]
  rw [integral_congr_ae hae]; exact h0.symm

/-- **Spatial translation invariance of `IsReflectedBrownianPathLaw`**: if `P` is a reflected
Brownian path-law family on the shifted domain `(· + v) '' Ω`, then
`z ↦ (P (z + v)).map (euclPathAddConst (-v))` is a reflected Brownian path-law family on `Ω`. -/
theorem shift {v : EuclideanSpace ℝ (Fin d)}
    (hP : IsReflectedBrownianPathLaw ((· + v) '' Ω) P) :
    IsReflectedBrownianPathLaw Ω
      (fun z ↦ (P (z + v)).map (euclPathAddConst (-v))) := by
  let Q : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ (P (z + v)).map (euclPathAddConst (-v))
  have hcl_im : closure ((· + v) '' Ω) = (· + v) '' closure Ω :=
    ((Homeomorph.addRight v).image_closure Ω).symm
  have hfr_im : frontier ((· + v) '' Ω) = (· + v) '' frontier Ω :=
    ((Homeomorph.addRight v).image_frontier Ω).symm
  have hm := measurable_euclPathAddConst (-v)
  have hQ_markov : IsMarkovPathLawFamily Q :=
    isMarkovPathLawFamily_map_comp hP.isMarkovPathLawFamily
      (continuous_id.add continuous_const).measurable hm
      (fun z ω hω0 ↦ by simp [hω0]) (fun s ω ↦ by ext r; simp)
      (fun s ω ↦ by ext r; simp) (fun s ω ↦ by simp)
  refine ⟨hQ_markov, fun z hz ↦ ?_, fun z hz ↦ ?_, fun f ↦ ?_,
    fun z hz φ hφ hM₀ hM₂ hbc ↦ ?_⟩
  · have hzv : z + v ∉ closure ((· + v) '' Ω) := by
      rw [hcl_im]; rintro ⟨w, hw, hwv⟩; exact hz (add_right_cancel hwv ▸ hw)
    dsimp only [Q]
    rw [hP.eq_constPathLaw_of_notMem_closure hzv, constPathLaw_def, constPathLaw_def]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hm hA, Measure.dirac_apply' _ (hm hA), Measure.dirac_apply' _ hA]
    have hconst : euclPathAddConst (-v) (ContinuousMap.const ℝ≥0 (z + v)) =
        ContinuousMap.const ℝ≥0 z := by ext t; simp
    by_cases h : ContinuousMap.const ℝ≥0 z ∈ A <;> simp [Set.indicator, hconst, h]
  · have hzv : z + v ∈ closure ((· + v) '' Ω) := by rw [hcl_im]; exact ⟨z, hz, rfl⟩
    have hclosed : IsClosed {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) |
        ∀ t : ℝ≥0, ω t ∈ closure Ω} := by
      rw [show {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | ∀ t : ℝ≥0, ω t ∈ closure Ω} =
          ⋂ t : ℝ≥0, (fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ ω t) ⁻¹' closure Ω by
        ext ω; simp]
      exact isClosed_iInter fun t ↦ isClosed_closure.preimage (continuous_eval_const t)
    rw [ae_map_iff hm.aemeasurable hclosed.measurableSet]
    filter_upwards [hP.ae_mem_closure hzv] with ω hω t
    have ht := hω t; rw [hcl_im] at ht
    rcases ht with ⟨w, hw, hwv⟩; simpa [← hwv] using hw
  · let f' : BoundedContinuousFunction C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ℝ :=
      f.compContinuous ⟨euclPathAddConst (-v), continuous_euclPathAddConst (-v)⟩
    have heq : (fun z ↦ ∫ ω, f ω ∂Q z) = fun z ↦ ∫ ω, f' ω ∂P (z + v) := funext fun z ↦
      integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable
    rw [heq]
    exact (hP.continuousOn_integral f').comp (continuous_id.add continuous_const).continuousOn
      fun z hz ↦ by rw [hcl_im]; exact ⟨z, hz, rfl⟩
  · have := hP.isProbabilityMeasure (z + v)
    have hzv : z + v ∈ closure ((· + v) '' Ω) := by rw [hcl_im]; exact ⟨z, hz, rfl⟩
    obtain ⟨M₀, hM₀_le⟩ := hM₀; obtain ⟨M₂, hM₂_le⟩ := hM₂
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ (x - v)
    have hψ_cd : ContDiff ℝ 2 ψ := hφ.comp (contDiff_id.sub contDiff_const)
    have hΔ_ψ (x : EuclideanSpace ℝ (Fin d)) : Δ ψ x = Δ φ (x - v) := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
        InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      dsimp only [ψ]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedFDeriv_comp_sub 2 v x]
    have hgrad_ψ (x : EuclideanSpace ℝ (Fin d)) : gradient ψ x = gradient φ (x - v) := by
      have hdiff : DifferentiableAt ℝ φ (x - v) :=
        ((hφ.of_le one_le_two).differentiable one_ne_zero) (x - v)
      have hfd : HasFDerivAt ψ (fderiv ℝ φ (x - v)) x :=
        (hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const v)).congr_fderiv
          (ContinuousLinearMap.comp_id _)
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, hfd.fderiv, inner_gradient_left]
    have hsub' := hP.submartingale hzv hψ_cd ⟨M₀, fun x ↦ hM₀_le (x - v)⟩
      ⟨M₂, fun x ↦ by rw [hΔ_ψ]; exact hM₂_le (x - v)⟩ fun q' hq' ↦ by
        rw [hfr_im] at hq'; rcases hq' with ⟨q, hq, rfl⟩
        rw [hgrad_ψ, add_sub_cancel_right, inwardUnitNormal_image_add_right]; exact hbc q hq
    refine submartingale_map_pathFiltration (Ψ := euclPathAddConst v) hm
      (comap_euclPathAddConst_pathFiltration (-v))
      (fun t ↦ by rw [measurable_iff_comap_le, comap_euclPathAddConst_pathFiltration]) hsub'
      (fun t ω ↦ by simp only [ψ, hΔ_ψ, euclPathAddConst_apply, ← sub_eq_add_neg])
      (fun t ω ↦ by simp only [ψ, hΔ_ψ, euclPathAddConst_apply, add_sub_cancel_right])

end IsReflectedBrownianPathLaw

/-- **Canonical reflected Brownian path-law selector**: returns the unique continuous-path law
family `P : ℝ^d → Measure C(ℝ≥0, ℝ^d)` satisfying `IsReflectedBrownianPathLaw Ω P` whenever such a
law family exists uniquely, and defaults to `constPathLaw` otherwise. -/
noncomputable def reflectedBrownianPathLaw {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  @dite _ (∃! P, IsReflectedBrownianPathLaw Ω P) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ constPathLaw)

lemma reflectedBrownianPathLaw_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    reflectedBrownianPathLaw Ω =
      @dite _ (∃! P, IsReflectedBrownianPathLaw Ω P) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ constPathLaw) := rfl

/-- Standard Lean axioms specification of `reflectedBrownianPathLaw` given unique existence. -/
theorem isReflectedBrownianPathLaw_reflectedBrownianPathLaw_of_existsUnique {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∃! P, IsReflectedBrownianPathLaw Ω P) :
    IsReflectedBrownianPathLaw Ω (reflectedBrownianPathLaw Ω) := by
  simp only [reflectedBrownianPathLaw_def, h, ↓reduceDIte]
  exact h.choose_spec.1

/-- Standard Lean axioms uniqueness characterization of `reflectedBrownianPathLaw` given unique
  existence. -/
theorem eq_reflectedBrownianPathLaw_of_existsUnique {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∃! P, IsReflectedBrownianPathLaw Ω P)
    {P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hP : IsReflectedBrownianPathLaw Ω P) :
    P = reflectedBrownianPathLaw Ω := by
  simp only [reflectedBrownianPathLaw_def, h, ↓reduceDIte]
  exact h.choose_spec.2 P hP

/-- When no unique `IsReflectedBrownianPathLaw Ω` law family exists, `reflectedBrownianPathLaw Ω`
reduces to `constPathLaw`. -/
theorem reflectedBrownianPathLaw_of_not_existsUnique {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : ¬ ∃! P, IsReflectedBrownianPathLaw Ω P) :
    reflectedBrownianPathLaw Ω = constPathLaw := by
  simp only [reflectedBrownianPathLaw_def, h, ↓reduceDIte]

end SubmartingaleProblemAndSelector

/-! ### 2. Skorokhod SDE realization & standard Lean axioms tangential Brownian projection -/

section SkorokhodRealization

/-- Extend a monotone continuous path `L : C(ℝ≥0, ℝ)` by `L 0` on `(-∞, 0]` to a continuous
`StieltjesFunction ℝ` via `r ↦ L (Real.toNNReal r)`. -/
noncomputable def stieltjesOfMonotonePath (L : C(ℝ≥0, ℝ)) (hL : Monotone L) :
    StieltjesFunction ℝ where
  toFun r := L (Real.toNNReal r)
  mono' _ _ hab := hL (Real.toNNReal_mono hab)
  right_continuous' _ := (L.continuous.comp continuous_real_toNNReal).continuousWithinAt

lemma stieltjesOfMonotonePath_def (L : C(ℝ≥0, ℝ)) (hL : Monotone L) (r : ℝ) :
    stieltjesOfMonotonePath L hL r = L (Real.toNNReal r) := rfl

@[simp, grind =]
theorem stieltjesOfMonotonePath_apply (L : C(ℝ≥0, ℝ)) (hL : Monotone L) (r : ℝ) :
    stieltjesOfMonotonePath L hL r = L (Real.toNNReal r) := rfl

/-- Every `stieltjesOfMonotonePath L hL` is globally continuous on `ℝ`. -/
theorem continuous_stieltjesOfMonotonePath (L : C(ℝ≥0, ℝ)) (hL : Monotone L) :
    Continuous (stieltjesOfMonotonePath L hL) :=
  L.continuous.comp continuous_real_toNNReal

/-- **Skorokhod SDE realization predicate** (`HasSkorokhodRealization Ω z μ`):
on the canonical continuous-path triple space
`C(ℝ≥0, ℝ^d) × C(ℝ≥0, ℝ^d) × C(ℝ≥0, ℝ)` of trajectories `(Z, W, L)`, there exists a Borel
probability measure `Q` whose first marginal is `μ`, whose second marginal has independent standard
Wiener coordinate laws `Measure.pi (fun _ : Fin d ↦ wienerPathLaw 0)`, and under which `Q`-almost
surely `Z` remains in `closure Ω`, `L` is continuous and monotone with `L 0 = 0`, the Lebesgue–
Stieltjes measure of `L` on `(0, ∞)` is supported on `{s | Z_s ∈ frontier Ω}`, and the Lions–
Sznitman Skorokhod equation
`Z_t^i = z_i + W_t^i + ∫_{(0, t]} (inwardUnitNormal Ω (Z_s))_i dL_s`
holds for every coordinate `i : Fin d` and time `t : ℝ≥0`. -/
def HasSkorokhodRealization {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d))
    (μ : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ Q : Measure (C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
      C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, ℝ)),
    IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μ ∧
      (Q.map (fun p ↦ p.2.1)).map
          (fun w (i : Fin d) ↦ (⟨fun t ↦ w t i,
            (EuclideanSpace.proj i).continuous.comp w.continuous⟩ : C(ℝ≥0, ℝ))) =
        Measure.pi (fun _ : Fin d ↦ wienerPathLaw 0) ∧
      ∀ᵐ p ∂Q,
        (∀ t : ℝ≥0, p.1 t ∈ closure Ω) ∧
          p.2.2 0 = 0 ∧
          ∃ hL : Monotone p.2.2,
            (∀ᵐ s ∂(stieltjesOfMonotonePath p.2.2 hL).measure,
              0 < s → p.1 (Real.toNNReal s) ∈ frontier Ω) ∧
            ∀ (i : Fin d) (t : ℝ≥0),
              p.1 t i = z i + p.2.1 t i +
                ∫ s in Ioc (0 : ℝ) (t : ℝ),
                  (inwardUnitNormal Ω (p.1 (Real.toNNReal s))) i
                  ∂(stieltjesOfMonotonePath p.2.2 hL).measure

@[simp, grind =]
theorem hasSkorokhodRealization_iff {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d))
    (μ : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    HasSkorokhodRealization Ω z μ ↔
      ∃ Q : Measure (C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
          C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, ℝ)),
        IsProbabilityMeasure Q ∧
          Q.map Prod.fst = μ ∧
          (Q.map (fun p ↦ p.2.1)).map
              (fun w (i : Fin d) ↦ (⟨fun t ↦ w t i,
                (EuclideanSpace.proj i).continuous.comp w.continuous⟩ : C(ℝ≥0, ℝ))) =
            Measure.pi (fun _ : Fin d ↦ wienerPathLaw 0) ∧
          ∀ᵐ p ∂Q,
            (∀ t : ℝ≥0, p.1 t ∈ closure Ω) ∧
              p.2.2 0 = 0 ∧
              ∃ hL : Monotone p.2.2,
                (∀ᵐ s ∂(stieltjesOfMonotonePath p.2.2 hL).measure,
                  0 < s → p.1 (Real.toNNReal s) ∈ frontier Ω) ∧
                ∀ (i : Fin d) (t : ℝ≥0),
                  p.1 t i = z i + p.2.1 t i +
                    ∫ s in Ioc (0 : ℝ) (t : ℝ),
                      (inwardUnitNormal Ω (p.1 (Real.toNNReal s))) i
                      ∂(stieltjesOfMonotonePath p.2.2 hL).measure := Iff.rfl

private lemma map_pathAddConst_wienerPathLaw_zero (c : ℝ) :
    (wienerPathLaw 0).map (pathAddConst c) = wienerPathLaw c := by
  rw [wienerPathLaw_def, wienerPathLaw_def,
    Measure.map_map (measurable_pathAddConst c) (by fun_prop)]
  congr 1; ext ω t; simp [pathAddConst_apply, add_comm]

/-- **Flat-normal coordinate Wiener projection (under standard Lean axioms)**: if `μ` admits a
  Skorokhod realization on
`Ω` started at `z` and the `i`-th component of `inwardUnitNormal Ω` vanishes identically on
`frontier Ω`, then pushing `μ` forward under coordinate `i` yields the one-dimensional standard
Wiener law `wienerPathLaw (z i)`. -/
theorem HasSkorokhodRealization.map_coord_eq_wienerPathLaw_of_normal_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)}
    {μ : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hsk : HasSkorokhodRealization Ω z μ) {i : Fin d}
    (hnorm : ∀ q ∈ frontier Ω, (inwardUnitNormal Ω q) i = 0) :
    μ.map (euclPathCoord i) = wienerPathLaw (z i) := by
  obtain ⟨Q, _, hmarg1, hmarg2, hae⟩ := hsk
  let Φ : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → (Fin d → C(ℝ≥0, ℝ)) := fun w j ↦ euclPathCoord j w
  have hΦ_meas : Measurable Φ := Measurable.of_eval fun j ↦ measurable_euclPathCoord j
  have hp21_meas : Measurable (fun p : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ×
      C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, ℝ) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have heval_pi :
      (Measure.pi (fun _ : Fin d ↦ wienerPathLaw 0)).map (Function.eval i) = wienerPathLaw 0 :=
    (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin d ↦ wienerPathLaw 0) i).map_eq
  have hWi : Q.map (fun p ↦ euclPathCoord i p.2.1) = wienerPathLaw 0 := by
    have hcomp := congrArg (fun ν : Measure (Fin d → C(ℝ≥0, ℝ)) ↦ ν.map (Function.eval i)) hmarg2
    change (((Q.map (fun p ↦ p.2.1)).map Φ).map (Function.eval i)) = _ at hcomp
    rw [Measure.map_map (measurable_pi_apply i) hΦ_meas,
      Measure.map_map ((measurable_pi_apply i).comp hΦ_meas) hp21_meas, heval_pi] at hcomp
    exact hcomp
  have hW_shift :
      Q.map (fun p ↦ pathAddConst (z i) (euclPathCoord i p.2.1)) = wienerPathLaw (z i) := by
    rw [← map_pathAddConst_wienerPathLaw_zero (z i), ← hWi]
    exact (Measure.map_map (measurable_pathAddConst (z i))
      ((measurable_euclPathCoord i).comp hp21_meas)).symm
  have hae_eq : (fun p ↦ euclPathCoord i p.1) =ᵐ[Q]
      fun p ↦ pathAddConst (z i) (euclPathCoord i p.2.1) := by
    filter_upwards [hae] with p ⟨_, _, hL, hsupp, heq⟩
    ext t
    simp only [euclPathCoord_apply, pathAddConst_apply, heq i t]
    have hzero : ∫ s in Ioc (0 : ℝ) (t : ℝ),
        (inwardUnitNormal Ω (p.1 (Real.toNNReal s))) i
          ∂(stieltjesOfMonotonePath p.2.2 hL).measure = 0 := by
      refine integral_eq_zero_of_ae ?_
      change ∀ᵐ s ∂(stieltjesOfMonotonePath p.2.2 hL).measure.restrict (Ioc 0 ↑t),
        (inwardUnitNormal Ω (p.1 s.toNNReal)) i = 0
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hsupp] with s hs hsIoc
      exact hnorm _ (hs hsIoc.1)
    rw [hzero, add_zero, add_comm]
  rw [← hmarg1, Measure.map_map (measurable_euclPathCoord i) measurable_fst]
  exact (Measure.map_congr hae_eq).trans hW_shift

end SkorokhodRealization

/-! ### 3. Base-case (under standard Lean axioms) witnesses & hypothesis-sharpness counterexamples
-/

section StandardLeanAxiomsWitnesses

private lemma laplacian_comp_proj {d : ℕ} (i : Fin d) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y i)) x = deriv (deriv g) (x i) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y i)) = g ∘ L := rfl
  rw [hfun, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (g ∘ L) b]
  dsimp only
  rw [Finset.sum_eq_single i]
  · rw [L.iteratedFDeriv_comp_right hg x le_rfl]
    have hvec : (fun m : Fin 2 ↦ L (![b i, b i] m)) = fun _ ↦ (1 : ℝ) := by
      ext m; fin_cases m <;> simp [L, b]
    have hit : iteratedDeriv 2 g (L x) = iteratedFDeriv ℝ 2 g (L x) (fun _ ↦ (1 : ℝ)) :=
      iteratedDeriv_eq_iteratedFDeriv
    have hd2 : iteratedDeriv 2 g (L x) = deriv (deriv g) (x i) := by
      change iteratedDeriv 2 g (x i) = _
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hvec, ← hit] using hd2
  · intro j _ hji
    rw [L.iteratedFDeriv_comp_right hg x le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h0 : (fun m : Fin 2 ↦ L (![b j, b j] m)) 0 = 0 := by simp [L, b, hji.symm]
    exact ContinuousMultilinearMap.map_coord_zero _ 0 h0
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Base case (under standard Lean axioms) 1 (`Ω = ∅`)**: on the empty domain in `ℝ^d`,
  `constPathLaw` satisfies
`IsReflectedBrownianPathLaw`. -/
theorem isReflectedBrownianPathLaw_empty {d : ℕ} :
    IsReflectedBrownianPathLaw (∅ : Set (EuclideanSpace ℝ (Fin d))) constPathLaw :=
  ⟨isMarkovPathLawFamily_constPathLaw, fun _ _ ↦ rfl, fun _ hz ↦ by simp at hz,
    fun _ ↦ by rw [closure_empty]; exact continuousOn_empty _, fun _ hz ↦ by simp at hz⟩

/-- **Unique existence on `Ω = ∅` (under standard Lean axioms)**: `constPathLaw` is the unique
  reflected Brownian
path-law family on the empty domain in `ℝ^d`. -/
theorem existsUnique_isReflectedBrownianPathLaw_empty {d : ℕ} :
    ∃! P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)),
      IsReflectedBrownianPathLaw (∅ : Set (EuclideanSpace ℝ (Fin d))) P :=
  ⟨constPathLaw, isReflectedBrownianPathLaw_empty, fun _ hP ↦
    funext fun z ↦ hP.eq_constPathLaw_of_notMem_closure (by simp)⟩

/-- On the empty domain `∅`, `reflectedBrownianPathLaw ∅` evaluates under standard Lean axioms to
  `constPathLaw`.
-/
@[simp, grind =]
theorem reflectedBrownianPathLaw_empty {d : ℕ} :
    reflectedBrownianPathLaw (∅ : Set (EuclideanSpace ℝ (Fin d))) = constPathLaw :=
  (eq_reflectedBrownianPathLaw_of_existsUnique existsUnique_isReflectedBrownianPathLaw_empty
    isReflectedBrownianPathLaw_empty).symm

/-- Lift a scalar continuous trajectory `ω : C(ℝ≥0, ℝ)` to `C(ℝ≥0, EuclideanSpace ℝ (Fin 1))`. -/
def realToFin1Path (ω : C(ℝ≥0, ℝ)) : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) :=
  ⟨fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ω t),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ ω.continuous)⟩

lemma realToFin1Path_def (ω : C(ℝ≥0, ℝ)) :
    realToFin1Path ω = ⟨fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ω t),
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ ω.continuous)⟩ := rfl

@[simp, grind =]
theorem realToFin1Path_apply (ω : C(ℝ≥0, ℝ)) (t : ℝ≥0) (i : Fin 1) :
    realToFin1Path ω t i = ω t := rfl

/-- `realToFin1Path` is continuous in the compact-open topology. -/
theorem continuous_realToFin1Path : Continuous realToFin1Path :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_eval))

/-- `realToFin1Path` is Borel measurable. -/
theorem measurable_realToFin1Path : Measurable realToFin1Path :=
  continuous_realToFin1Path.measurable

private lemma euclPathCoord_zero_realToFin1Path (ω : C(ℝ≥0, ℝ)) :
    euclPathCoord 0 (realToFin1Path ω) = ω := by ext t; rfl

private lemma realToFin1Path_euclPathCoord_zero (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) :
    realToFin1Path (euclPathCoord 0 ω) = ω := by ext t i; rw [Fin.eq_zero i]; rfl

private lemma comap_realToFin1Path_pathFiltration (t : ℝ≥0) :
    MeasurableSpace.comap realToFin1Path
        (pathFiltration (EuclideanSpace ℝ (Fin 1)) t) = pathFiltration ℝ t := by
  have hle1 : MeasurableSpace.comap realToFin1Path
      (pathFiltration (EuclideanSpace ℝ (Fin 1)) t) ≤ pathFiltration ℝ t := by
    rw [pathFiltration_def]
    simp only [Filtration.natural, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro s hs; rw [MeasurableSpace.comap_comp]; refine Measurable.comap_le ?_
    change Measurable[pathFiltration ℝ t, _]
      (fun ω : C(ℝ≥0, ℝ) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ω s))
    have hc : Continuous (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
    exact hc.measurable.comp
      ((measurable_eval_pathFiltration s).mono ((pathFiltration ℝ).mono hs) le_rfl)
  have hle2 : MeasurableSpace.comap (euclPathCoord 0) (pathFiltration ℝ t) ≤
      pathFiltration (EuclideanSpace ℝ (Fin 1)) t := by
    rw [pathFiltration_def]
    simp only [Filtration.natural, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro s hs; rw [MeasurableSpace.comap_comp]; refine Measurable.comap_le ?_
    change Measurable[pathFiltration (EuclideanSpace ℝ (Fin 1)) t, _]
      (fun ω : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) ↦ ω s 0)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp
      ((measurable_eval_pathFiltration s).mono
        ((pathFiltration (EuclideanSpace ℝ (Fin 1))).mono hs) le_rfl)
  refine le_antisymm hle1 fun A hA ↦
    ⟨euclPathCoord 0 ⁻¹' A, hle2 _ ⟨A, hA, rfl⟩,
      by ext ω; simp [euclPathCoord_zero_realToFin1Path]⟩

/-- Translated standard Wiener path-law family lifted to `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def fin1WienerPathLaw (z : EuclideanSpace ℝ (Fin 1)) :
    Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) :=
  (wienerPathLaw (z 0)).map realToFin1Path

lemma fin1WienerPathLaw_def (z : EuclideanSpace ℝ (Fin 1)) :
    fin1WienerPathLaw z = (wienerPathLaw (z 0)).map realToFin1Path := rfl

/-- **Positive witness (`d = 1`, `Ω = Set.univ`) (under standard Lean axioms)**: the lifted Wiener
  path-law family
`fin1WienerPathLaw` satisfies `IsReflectedBrownianPathLaw Set.univ`. -/
theorem isReflectedBrownianPathLaw_univ_fin1 :
    IsReflectedBrownianPathLaw (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) fin1WienerPathLaw := by
  have hmarkov : IsMarkovPathLawFamily fin1WienerPathLaw :=
    isMarkovPathLawFamily_map_comp isMarkovPathLawFamily_wienerPathLaw
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable measurable_realToFin1Path
      (fun z w hw0 ↦ by ext i; rw [Fin.eq_zero i]; simp [hw0])
      (fun _ _ ↦ by ext _ _; rfl) (fun _ _ ↦ by ext _ _; rfl) (fun _ _ ↦ rfl)
  refine ⟨hmarkov, fun _ hz ↦ by simp at hz, fun _ _ ↦ .of_forall fun _ _ ↦ by simp,
    fun f ↦ ?_, fun z _ φ hφ hM₀ hM₂ _ ↦ ?_⟩
  · have heq : (fun z ↦ ∫ ω, f ω ∂fin1WienerPathLaw z) =
        fun z ↦ ∫ w, f (realToFin1Path w) ∂wienerPathLaw (z 0) := funext fun z ↦ by
      rw [fin1WienerPathLaw_def]
      exact integral_map measurable_realToFin1Path.aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    rw [heq]
    exact ((isFellerPathLawFamily_wienerPathLaw.continuous_integral (M := ‖f‖)
      (f.continuous.comp continuous_realToFin1Path)
      fun w ↦ (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm _)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).continuousOn
  · obtain ⟨M₀, hM₀_le⟩ := hM₀; obtain ⟨M₂, hM₂_le⟩ := hM₂
    let eL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
    have heL_apply (r : ℝ) (i : Fin 1) : eL r i = r := rfl
    have hφ_eq : φ = fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (eL (x 0)) := by
      funext x; congr 1; ext i; rw [Fin.eq_zero i]; rfl
    let g : ℝ → ℝ := fun r ↦ φ (eL r)
    have hg_cd : ContDiff ℝ 2 g := hφ.comp eL.contDiff
    have hΔ_eq (x : EuclideanSpace ℝ (Fin 1)) : Δ φ x = deriv (deriv g) (x 0) := by
      conv_lhs => rw [hφ_eq]
      exact laplacian_comp_proj 0 hg_cd x
    let h : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * deriv (deriv g) r
    have hh_cont : Continuous h := by
      have hd2 : deriv (deriv g) = iteratedDeriv 2 g := by
        ext r; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [show h = fun r ↦ (1 / 2 : ℝ) * iteratedDeriv 2 g r by simp [h, hd2]]
      exact continuous_const.mul (hg_cd.continuous_iteratedDeriv 2 le_rfl)
    have hfg : HasFellerGen StieltjesFunction.id ((2 : ℝ≥0) • StieltjesFunction.id) g h :=
      (hasFellerGen_id_two_id_iff hh_cont).mpr ⟨hg_cd, fun _ ↦ rfl⟩
    have hM1d := (isFellerDiffusion_wienerPathLaw.martingale (z 0) hfg hh_cont
      ⟨M₀, fun r ↦ hM₀_le (eL r)⟩
      ⟨(1 / 2 : ℝ) * M₂, fun r ↦ by
        have hbound : |deriv (deriv g) r| ≤ M₂ := by
          rw [← heL_apply r 0, ← hΔ_eq (eL r)]; exact hM₂_le (eL r)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left hbound (by norm_num)⟩).submartingale
    have hcomp (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
        φ (realToFin1Path w t) - φ (realToFin1Path w 0) -
          (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (realToFin1Path w (Real.toNNReal s)) =
        g (w t) - g (w 0) - ∫ s in (0 : ℝ)..(t : ℝ), h (w s.toNNReal) := by
      have hint_eq : (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ),
          Δ φ (realToFin1Path w (Real.toNNReal s)) =
          ∫ s in (0 : ℝ)..(t : ℝ), h (w s.toNNReal) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          dsimp [h]; rw [hΔ_eq, realToFin1Path_apply]
      rw [hint_eq]; rfl
    rw [fin1WienerPathLaw_def]
    refine submartingale_map_pathFiltration measurable_realToFin1Path
      comap_realToFin1Path_pathFiltration
      (fun t ↦ by
        rw [measurable_iff_comap_le, ← comap_realToFin1Path_pathFiltration,
          MeasurableSpace.comap_comp, show realToFin1Path ∘ euclPathCoord 0 = id from
            funext realToFin1Path_euclPathCoord_zero, MeasurableSpace.comap_id])
      hM1d hcomp (fun t ω ↦ by
        rw [← hcomp t (euclPathCoord 0 ω), realToFin1Path_euclPathCoord_zero])

/-- **Skorokhod realization witness (`d = 1`, `Ω = Set.univ`) (under standard Lean axioms)**: for
  every initial point
`z : EuclideanSpace ℝ (Fin 1)`, `fin1WienerPathLaw z` satisfies `HasSkorokhodRealization Set.univ z`
with zero boundary local time `L = 0`. -/
theorem hasSkorokhodRealization_univ_fin1 (z : EuclideanSpace ℝ (Fin 1)) :
    HasSkorokhodRealization (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) z
      (fin1WienerPathLaw z) := by
  let Ωsk := C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) ×
    C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) × C(ℝ≥0, ℝ)
  let Ψ : C(ℝ≥0, ℝ) → Ωsk := fun w ↦
    (realToFin1Path (pathAddConst (z 0) w), realToFin1Path w, 0)
  have hΨ_meas : Measurable Ψ :=
    (measurable_realToFin1Path.comp (measurable_pathAddConst (z 0))).prodMk
      (measurable_realToFin1Path.prodMk measurable_const)
  let Q : Measure Ωsk := (wienerPathLaw 0).map Ψ
  have hQ_prob : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply hΨ_meas .univ, preimage_univ, measure_univ]⟩
  refine ⟨Q, hQ_prob, ?_, ?_, ?_⟩
  · dsimp only [Q]
    rw [Measure.map_map measurable_fst hΨ_meas]
    have hcomp : Prod.fst ∘ Ψ = realToFin1Path ∘ pathAddConst (z 0) := rfl
    rw [hcomp, ← Measure.map_map measurable_realToFin1Path (measurable_pathAddConst (z 0)),
      map_pathAddConst_wienerPathLaw_zero (z 0), fin1WienerPathLaw_def]
  · let Φ : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → (Fin 1 → C(ℝ≥0, ℝ)) :=
      fun w i ↦ euclPathCoord i w
    have hΦ_meas : Measurable Φ := Measurable.of_eval fun i ↦ measurable_euclPathCoord i
    have hp21 : Measurable (fun p : Ωsk ↦ p.2.1) := measurable_fst.comp measurable_snd
    change ((Q.map (fun p : Ωsk ↦ p.2.1)).map Φ) = _
    dsimp only [Q]
    rw [Measure.map_map hΦ_meas hp21, Measure.map_map (hΦ_meas.comp hp21) hΨ_meas]
    have hcomp : ((Φ ∘ fun p : Ωsk ↦ p.2.1) ∘ Ψ) = fun w (_ : Fin 1) ↦ w := by ext w i t; rfl
    rw [hcomp]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply
      (Measurable.of_eval (f := fun (w : C(ℝ≥0, ℝ)) (_ : Fin 1) ↦ w) fun _ ↦ measurable_id)
      (MeasurableSet.univ_pi hs)]
    have hpre : (fun (w : C(ℝ≥0, ℝ)) (_ : Fin 1) ↦ w) ⁻¹' Set.univ.pi s = s 0 := by
      ext w; simp [Fin.forall_fin_one]
    rw [hpre]; simp
  · let G : Set Ωsk :=
      {p | p.1 = realToFin1Path (pathAddConst (z 0) (euclPathCoord 0 p.2.1)) ∧
        p.2.1 = realToFin1Path (euclPathCoord 0 p.2.1) ∧ p.2.2 = 0}
    have hG_meas : MeasurableSet G :=
      (measurableSet_eq_fun measurable_fst
        (measurable_realToFin1Path.comp ((measurable_pathAddConst (z 0)).comp
          ((measurable_euclPathCoord 0).comp (measurable_fst.comp measurable_snd))))).inter
        ((measurableSet_eq_fun (measurable_fst.comp measurable_snd)
          (measurable_realToFin1Path.comp
            ((measurable_euclPathCoord 0).comp (measurable_fst.comp measurable_snd)))).inter
          (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const))
    have hG_ae : ∀ᵐ p ∂Q, p ∈ G :=
      (ae_map_iff (p := (· ∈ G)) hΨ_meas.aemeasurable hG_meas).mpr <| .of_forall fun w ↦
        ⟨by simp [Ψ, euclPathCoord_zero_realToFin1Path],
          by simp [Ψ, euclPathCoord_zero_realToFin1Path], rfl⟩
    filter_upwards [hG_ae] with p ⟨hp1, _, hp3⟩
    have hst0 : stieltjesOfMonotonePath (0 : C(ℝ≥0, ℝ)) monotone_const =
        StieltjesFunction.const ℝ 0 := by ext r; rfl
    refine ⟨fun _ ↦ by simp, by simp [hp3], ?_⟩
    rw [hp3]
    refine ⟨monotone_const, ?_, fun i t ↦ ?_⟩
    · rw [hst0, StieltjesFunction.measure_const]; simp
    · rw [hst0, StieltjesFunction.measure_const, Measure.restrict_zero, integral_zero_measure,
        add_zero, hp1, Fin.eq_zero i]
      simp [add_comm]

/-- **Dimension-zero base case (under standard Lean axioms)**: in dimension `d = 0`, `constPathLaw`
  satisfies
`IsReflectedBrownianPathLaw Set.univ` (demonstrating sharpness of `1 ≤ d` in
`not_isReflectedBrownianPathLaw_constPathLaw_univ`). -/
theorem isReflectedBrownianPathLaw_constPathLaw_fin0 :
    IsReflectedBrownianPathLaw (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) constPathLaw := by
  refine ⟨isMarkovPathLawFamily_constPathLaw, fun _ hz ↦ by simp at hz,
    fun _ _ ↦ .of_forall fun _ _ ↦ by simp,
    fun f ↦ (f.continuous.comp
      (ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst)).continuousOn.congr
      fun z _ ↦ by rw [constPathLaw_def, integral_dirac]; rfl,
    fun z _ φ _ _ _ _ ↦ ?_⟩
  have hΔ0 : Δ φ = 0 := by
    ext x
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin 0) ℝ)]
  have hproc0 : (fun (t : ℝ≥0) (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin 0))) ↦
      φ (ω t) - φ (ω 0) -
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..(t : ℝ), Δ φ (ω (Real.toNNReal s))) = 0 := by
    ext t ω; simp [Subsingleton.elim (ω t) (ω 0), hΔ0]
  rw [hproc0]; exact (martingale_zero ℝ _ _).submartingale

/-- **Sharpness counterexample (under standard Lean axioms) 1**: in positive dimension `1 ≤ d`, the
  deterministic
constant-path family `constPathLaw` does NOT satisfy `IsReflectedBrownianPathLaw Set.univ`. -/
theorem not_isReflectedBrownianPathLaw_constPathLaw_univ {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsReflectedBrownianPathLaw (Set.univ : Set (EuclideanSpace ℝ (Fin d))) constPathLaw := by
  intro hP
  let i₀ : Fin d := ⟨0, hd⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -Real.cos (x i₀)
  have hφ_cd : ContDiff ℝ 2 φ :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff).neg
  have hΔ_φ (x : EuclideanSpace ℝ (Fin d)) : Δ φ x = Real.cos (x i₀) := by
    have hg : ContDiff ℝ 2 (fun r : ℝ ↦ -Real.cos r) := Real.contDiff_cos.neg
    rw [laplacian_comp_proj i₀ hg x]
    have hd1 : deriv (fun r : ℝ ↦ -Real.cos r) = Real.sin := by ext r; simp
    rw [hd1, Real.deriv_sin]
  have hsub := hP.submartingale (z := 0) (by simp) hφ_cd
    ⟨1, fun x ↦ by simpa [φ] using Real.abs_cos_le_one (x i₀)⟩
    ⟨1, fun x ↦ by rw [hΔ_φ]; exact Real.abs_cos_le_one (x i₀)⟩
    (fun _ hq ↦ by simp [frontier_univ] at hq)
  have hle := hsub.setIntegral_le (zero_le (a := (1 : ℝ≥0))) MeasurableSet.univ
  simp only [Measure.restrict_univ, sub_self, NNReal.coe_zero, NNReal.coe_one,
    intervalIntegral.integral_same, mul_zero, integral_zero] at hle
  rw [constPathLaw_def, integral_dirac] at hle
  simp only [ContinuousMap.const_apply, sub_self, zero_sub, hΔ_φ 0, PiLp.zero_apply,
    Real.cos_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
  linarith

/-- **Sharpness counterexample (under standard Lean axioms) 2 (boundary confinement sharpness)**:
  unconstrained
one-dimensional Brownian motion `fin1WienerPathLaw` does NOT satisfy `IsReflectedBrownianPathLaw`
on the open half-line `{x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}`, because Gaussian trajectories
started at `0 ∈ closure {x | 0 < x 0}` enter `(-∞, 0)` with positive probability. -/
theorem not_isReflectedBrownianPathLaw_fin1WienerPathLaw_halfSpace :
    ¬ IsReflectedBrownianPathLaw {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} fin1WienerPathLaw := by
  intro hP
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0}
  have h0_cl : (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ ε / 2), by simp [S, half_pos hε], ?_⟩
    rw [dist_zero_left, PiLp.norm_eq_of_L2]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, abs_of_pos (half_pos hε),
      Real.sqrt_sq (half_pos hε).le]
    linarith
  have hcl_sub : closure S ⊆ {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} :=
    closure_minimal (fun x (hx : 0 < x 0) ↦ hx.le)
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
  have hae_nonneg : ∀ᵐ ω ∂fin1WienerPathLaw 0, 0 ≤ ω 1 0 := by
    filter_upwards [hP.ae_mem_closure h0_cl] with ω hω; exact hcl_sub (hω 1)
  have hm_ev : MeasurableSet {ω : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) | 0 ≤ ω 1 0} :=
    measurableSet_Ici.preimage
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp
        (ContinuousMap.measurable_eval 1))
  rw [fin1WienerPathLaw_def, PiLp.zero_apply,
    ae_map_iff measurable_realToFin1Path.aemeasurable hm_ev] at hae_nonneg
  have hnull : wienerPathLaw 0 ((fun w : C(ℝ≥0, ℝ) ↦ w 1) ⁻¹' Iio (0 : ℝ)) = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.mp hae_nonneg)
    intro hge; simp only [realToFin1Path_apply] at hge
    exact not_le_of_gt hw hge
  have hmap1 : (wienerPathLaw 0).map (fun w : C(ℝ≥0, ℝ) ↦ w 1) = gaussianReal 0 1 :=
    (hasLaw_eval_wienerPathLaw 0 1).map_eq
  rw [← Measure.map_apply (ContinuousMap.measurable_eval 1) measurableSet_Iio, hmap1] at hnull
  have hac := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  exact absurd (hac hnull) (by simp)

end StandardLeanAxiomsWitnesses

/-! ### 4. Canonical Stroock–Varadhan & Lions–Sznitman theorems -/

section CanonicalTheorems

/-- **Stroock–Varadhan Existence and Uniqueness Theorem for Reflected Brownian Motion**:
for any open domain `Ω ⊆ ℝ^d` admitting a uniformly $C^{2,\alpha}$ defining-function boundary
(`HasCkHolderDefiningBoundary 2 α r₀ M Ω`, $0 < \alpha < 1$), there exists a unique continuous-path
law family `P : ℝ^d → Measure C(ℝ≥0, ℝ^d)` satisfying `IsReflectedBrownianPathLaw Ω P`.

References:
* D. W. Stroock and S. R. S. Varadhan, *Diffusion processes with boundary conditions*,
  Comm. Pure Appl. Math. **24** (1971), 147–225 (Theorems 5.6 & 5.8).
* P.-L. Lions and A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*, Comm. Pure Appl. Math. **37** (1984), 511–537 (Theorem 3.1 & Section 4).
* R. F. Bass and P. Hsu, *Some potential theory for reflecting Brownian motion in Hölder and
  Lipschitz domains*, Ann. Probab. **19** (1991), 486–508. -/
theorem existsUnique_isReflectedBrownianPathLaw {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1) :
    ∃! P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)),
      IsReflectedBrownianPathLaw Ω P := by
  have hSW : IsReflectedBrownianPathLaw Ω
      (_root_.PaperLib.ProbabilityTheory.skorokhodWienerPathLaw Ω) :=
    _root_.PaperLib.ProbabilityTheory.isReflectedBrownianLaw_skorokhodWienerPathLaw hΩ
  exact ⟨_, hSW, fun _ hQ ↦
    _root_.PaperLib.ProbabilityTheory.isNeumannSubmartingaleFamily_unique hΩ hα hQ hSW⟩

/-- **Lions–Sznitman Skorokhod Realization Theorem for Reflected Brownian Motion**:
for any open domain `Ω ⊆ ℝ^d` admitting a uniformly $C^{2,\alpha}$ defining-function boundary
(`HasCkHolderDefiningBoundary 2 α r₀ M Ω`, $0 < \alpha < 1$), any reflected Brownian path-law
family `P` on `Ω`, and any initial state `z ∈ closure Ω`, the law `P z` admits a pathwise
Skorokhod SDE realization `HasSkorokhodRealization Ω z (P z)` driven by $d$-dimensional standard
Brownian motion along `inwardUnitNormal Ω`.

References:
* P.-L. Lions and A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*, Comm. Pure Appl. Math. **37** (1984), 511–537 (Theorem 3.1 & Section 4).
* D. W. Stroock and S. R. S. Varadhan, *Diffusion processes with boundary conditions*,
  Comm. Pure Appl. Math. **24** (1971), 147–225 (Theorems 5.6 & 5.8).
* R. F. Bass and P. Hsu, *Some potential theory for reflecting Brownian motion in Hölder and
  Lipschitz domains*, Ann. Probab. **19** (1991), 486–508. -/
theorem hasSkorokhodRealization_of_isReflectedBrownianPathLaw {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    {P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hP : IsReflectedBrownianPathLaw Ω P) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure Ω) :
    HasSkorokhodRealization Ω z (P z) := by
  have hSW : IsReflectedBrownianPathLaw Ω
      (_root_.PaperLib.ProbabilityTheory.skorokhodWienerPathLaw Ω) :=
    _root_.PaperLib.ProbabilityTheory.isReflectedBrownianLaw_skorokhodWienerPathLaw hΩ
  have hP_eq : P = _root_.PaperLib.ProbabilityTheory.skorokhodWienerPathLaw Ω :=
    _root_.PaperLib.ProbabilityTheory.isNeumannSubmartingaleFamily_unique hΩ hα hP hSW
  rw [hP_eq]
  exact _root_.PaperLib.ProbabilityTheory.hasSkorokhodSDE_skorokhodWienerPathLaw hΩ hz

end CanonicalTheorems

/-! ### 5. Selector API, translation equivariance & flat-normal projection -/

section SelectorConsequences

/-- On any uniformly $C^{2,\alpha}$ defining-function domain (`0 < α < 1`), the canonical selector
`reflectedBrownianPathLaw Ω` satisfies `IsReflectedBrownianPathLaw Ω`. -/
theorem isReflectedBrownianPathLaw_reflectedBrownianPathLaw {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1) :
    IsReflectedBrownianPathLaw Ω (reflectedBrownianPathLaw Ω) :=
  isReflectedBrownianPathLaw_reflectedBrownianPathLaw_of_existsUnique
    (existsUnique_isReflectedBrownianPathLaw hΩ hα)

/-- On any uniformly $C^{2,\alpha}$ defining-function domain (`0 < α < 1`),
`reflectedBrownianPathLaw Ω` is a Markov continuous-path law family. -/
theorem isMarkovPathLawFamily_reflectedBrownianPathLaw {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1) :
    IsMarkovPathLawFamily (reflectedBrownianPathLaw Ω) :=
  (isReflectedBrownianPathLaw_reflectedBrownianPathLaw hΩ hα).isMarkovPathLawFamily

/-- On any uniformly $C^{2,\alpha}$ defining-function domain (`0 < α < 1`), every
`reflectedBrownianPathLaw Ω z` is a Borel probability measure on `C(ℝ≥0, ℝ^d)`. -/
theorem isProbabilityMeasure_reflectedBrownianPathLaw {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    (z : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (reflectedBrownianPathLaw Ω z) :=
  (isReflectedBrownianPathLaw_reflectedBrownianPathLaw hΩ hα).isProbabilityMeasure z

/-- **Uniqueness of the reflected Brownian path-law family**: on any uniformly $C^{2,\alpha}$
defining-function domain (`0 < α < 1`), every `P` satisfying `IsReflectedBrownianPathLaw Ω P`
coincides with `reflectedBrownianPathLaw Ω`. -/
theorem eq_reflectedBrownianPathLaw_of_isReflectedBrownianPathLaw {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    {P : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hP : IsReflectedBrownianPathLaw Ω P) :
    P = reflectedBrownianPathLaw Ω :=
  eq_reflectedBrownianPathLaw_of_existsUnique
    (existsUnique_isReflectedBrownianPathLaw hΩ hα) hP

/-- Any two reflected Brownian path-law families on the same uniformly $C^{2,\alpha}$
defining-function domain (`0 < α < 1`) are equal. -/
theorem eq_of_isReflectedBrownianPathLaw {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    {P₁ P₂ : EuclideanSpace ℝ (Fin d) → Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hP₁ : IsReflectedBrownianPathLaw Ω P₁) (hP₂ : IsReflectedBrownianPathLaw Ω P₂) :
    P₁ = P₂ :=
  (eq_reflectedBrownianPathLaw_of_isReflectedBrownianPathLaw hΩ hα hP₁).trans
    (eq_reflectedBrownianPathLaw_of_isReflectedBrownianPathLaw hΩ hα hP₂).symm

/-- **Skorokhod SDE realization of `reflectedBrownianPathLaw`**: on any uniformly $C^{2,\alpha}$
defining-function domain (`0 < α < 1`), `reflectedBrownianPathLaw Ω z` admits a Skorokhod SDE
realization for every `z ∈ closure Ω`. -/
theorem hasSkorokhodRealization_reflectedBrownianPathLaw {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) :
    HasSkorokhodRealization Ω z (reflectedBrownianPathLaw Ω z) :=
  hasSkorokhodRealization_of_isReflectedBrownianPathLaw hΩ hα
    (isReflectedBrownianPathLaw_reflectedBrownianPathLaw hΩ hα) hz

/-- **General spatial translation equivariance of `reflectedBrownianPathLaw`**: on any uniformly
$C^{2,\alpha}$ defining-function domain (`0 < α < 1`), shifting both the domain `Ω` and the initial
point `z` by `v` pushes `reflectedBrownianPathLaw Ω z` forward by `euclPathAddConst v`. -/
theorem reflectedBrownianPathLaw_image_add_right {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    (v z : EuclideanSpace ℝ (Fin d)) :
    reflectedBrownianPathLaw ((· + v) '' Ω) (z + v) =
      (reflectedBrownianPathLaw Ω z).map (euclPathAddConst v) := by
  let P' := reflectedBrownianPathLaw ((· + v) '' Ω)
  have hP' : IsReflectedBrownianPathLaw ((· + v) '' Ω) P' :=
    isReflectedBrownianPathLaw_reflectedBrownianPathLaw (hΩ.vadd v) hα
  have heq : (P' (z + v)).map (euclPathAddConst (-v)) = reflectedBrownianPathLaw Ω z :=
    congr_fun (eq_reflectedBrownianPathLaw_of_isReflectedBrownianPathLaw hΩ hα hP'.shift) z
  have hmap := congrArg
    (fun μ : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ μ.map (euclPathAddConst v)) heq.symm
  rw [Measure.map_map (measurable_euclPathAddConst v) (measurable_euclPathAddConst (-v)),
    show euclPathAddConst v ∘ euclPathAddConst (-v) = id by
      ext ω t; simp [euclPathAddConst_add],
    Measure.map_id] at hmap
  exact hmap.symm

/-- **Spatial periodicity equivariance of `reflectedBrownianPathLaw`**: if `Ω` is a uniformly
$C^{2,\alpha}$ defining-function domain (`0 < α < 1`) invariant under translation by `v`
(`(· + v) '' Ω = Ω`), then for every `z ∈ ℝ^d`,
`reflectedBrownianPathLaw Ω (z + v) = (reflectedBrownianPathLaw Ω z).map (euclPathAddConst v)`. -/
theorem reflectedBrownianPathLaw_add_eq_map {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    {v : EuclideanSpace ℝ (Fin d)} (hper : (· + v) '' Ω = Ω)
    (z : EuclideanSpace ℝ (Fin d)) :
    reflectedBrownianPathLaw Ω (z + v) =
      (reflectedBrownianPathLaw Ω z).map (euclPathAddConst v) := by
  simpa only [hper] using reflectedBrownianPathLaw_image_add_right hΩ hα v z

/-- **Flat-normal coordinate Wiener projection for `reflectedBrownianPathLaw`**: on any uniformly
$C^{2,\alpha}$ defining-function domain (`0 < α < 1`), if `z ∈ closure Ω` and the `i`-th component
of `inwardUnitNormal Ω` vanishes identically on `frontier Ω`, then pushing
`reflectedBrownianPathLaw Ω z` forward to coordinate `i` yields `wienerPathLaw (z i)`. -/
theorem map_coord_reflectedBrownianPathLaw_eq_wienerPathLaw {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 2 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) {i : Fin d}
    (hnorm : ∀ q ∈ frontier Ω, (inwardUnitNormal Ω q) i = 0) :
    (reflectedBrownianPathLaw Ω z).map (euclPathCoord i) = wienerPathLaw (z i) := by
  have hsk := hasSkorokhodRealization_reflectedBrownianPathLaw hΩ hα hz
  exact hsk.map_coord_eq_wienerPathLaw_of_normal_zero hnorm

end SelectorConsequences

end ProbabilityTheory
