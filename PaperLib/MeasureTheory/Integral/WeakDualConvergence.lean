/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.GelfandIntegral
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Narrow-to-Weak-$*$ Continuity and Pushforward Functoriality of Gelfand Integration

Given a real Banach space $E$ and its continuous dual $E^*$ equipped with the weak-$*$ topology
(`WeakDual ℝ E`), every continuous map $\theta : Z \to E^*_{\mathrm{w}^*}$ with bounded scalar
evaluations (in particular, every continuous map on a compact space $Z$) integrates against narrow
families of probability measures (`MeasureTheory.ProbabilityMeasure Z`) continuously into
`WeakDual ℝ E`.

This module develops functoriality, Dirac/discrete specialization, and narrow-to-weak-$*$
continuity for `MeasureTheory.gelfandIntegral`:

1. **Precomposition pushforward on `WeakDual ℝ E`**: `WeakDual.mapPrecomp L` pushes weak-$*$
   functionals along a continuous linear map `L : E₂ →L[ℝ] E₁` continuously in the weak-$*$
   topology and commutes with `MeasureTheory.gelfandIntegral`.
2. **Bounded continuous scalar evaluations & compact-domain integrability**: whenever each scalar
   evaluation `z ↦ θ z x` is bounded and continuous (automatically satisfied when `Z` is compact
   and `θ` is weak-$*$ continuous), `θ` is weak-$*$ scalarly integrable against every finite Borel
   measure `μ : Measure Z`.
3. **Dirac & measure-pushforward identities**: `gelfandIntegral_dirac` and `gelfandIntegral_map`.
4. **Narrow-to-weak-$*$ continuity**: `MeasureTheory.continuous_gelfandIntegral_probabilityMeasure`
   and `MeasureTheory.tendsto_gelfandIntegral_of_tendsto_probabilityMeasure`, establishing that
   narrow convergence $\mu_i \to \mu$ in `ProbabilityMeasure Z` implies weak-$*$ convergence
   $\int_Z \theta\,d\mu_i \to \int_Z \theta\,d\mu$ in `WeakDual ℝ E`.

## Main declarations

* `WeakDual.mapPrecomp`: continuous linear weak-$*$ pushforward
  `(E₂ →L[ℝ] E₁) → (WeakDual ℝ E₁ →L[ℝ] WeakDual ℝ E₂)`.
* `MeasureTheory.gelfandIntegral_mapPrecomp`: `mapPrecomp` commutes with `gelfandIntegral`.
* `MeasureTheory.isWeakStarScalarlyIntegrable_of_continuous_compact`: weak-$*$ continuous maps on
  compact spaces are scalarly integrable against every finite Borel measure.
* `MeasureTheory.gelfandIntegral_dirac`, `MeasureTheory.gelfandIntegral_map`: Dirac and measure
  pushforward formulas for `gelfandIntegral`.
* `MeasureTheory.continuous_gelfandIntegral_probabilityMeasure`,
  `MeasureTheory.tendsto_gelfandIntegral_of_tendsto_probabilityMeasure`: narrow-to-weak-$*$
  continuity of `ν ↦ gelfandIntegral (ν : Measure Z) θ`.
-/

public section

open Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace WeakDual

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Continuous linear pushforward of `WeakDual ℝ E₁` to `WeakDual ℝ E₂` by precomposition with a
continuous linear map `L : E₂ →L[ℝ] E₁`: `(mapPrecomp L T) x = T (L x)`. -/
noncomputable def mapPrecomp (L : E₂ →L[ℝ] E₁) : WeakDual ℝ E₁ →L[ℝ] WeakDual ℝ E₂ where
  toFun T := StrongDual.toWeakDual ((WeakDual.toStrongDual T).comp L)
  map_add' T₁ T₂ := by ext x; rfl
  map_smul' c T := by ext x; rfl
  cont := by
    have hemb : Topology.IsEmbedding (DFunLike.coe : WeakDual ℝ E₂ → E₂ → ℝ) :=
      DFunLike.coe_injective.isEmbedding_induced
    rw [hemb.continuous_iff, continuous_pi_iff]
    intro x
    exact (WeakDual.eval (L x)).continuous

theorem mapPrecomp_def (L : E₂ →L[ℝ] E₁) (T : WeakDual ℝ E₁) :
    mapPrecomp L T = StrongDual.toWeakDual ((WeakDual.toStrongDual T).comp L) := by rfl

@[simp]
theorem mapPrecomp_apply (L : E₂ →L[ℝ] E₁) (T : WeakDual ℝ E₁) (x : E₂) :
    mapPrecomp L T x = T (L x) := by rfl

@[simp]
theorem mapPrecomp_id :
    mapPrecomp (ContinuousLinearMap.id ℝ E₁) = ContinuousLinearMap.id ℝ (WeakDual ℝ E₁) := by
  ext T x
  rfl

theorem mapPrecomp_comp {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (L₁ : E₂ →L[ℝ] E₁) (L₂ : E₃ →L[ℝ] E₂) :
    mapPrecomp (L₁.comp L₂) = (mapPrecomp L₂).comp (mapPrecomp L₁) := by
  ext T x
  rfl

end WeakDual

namespace MeasureTheory

section Functoriality

variable {α β E E₁ E₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Weak-$*$ scalar integrability is preserved under `WeakDual.mapPrecomp L`. -/
theorem IsWeakStarScalarlyIntegrable.mapPrecomp {f : α → WeakDual ℝ E₁} {μ : Measure α}
    (hf : IsWeakStarScalarlyIntegrable f μ) (L : E₂ →L[ℝ] E₁) :
    IsWeakStarScalarlyIntegrable (fun t ↦ WeakDual.mapPrecomp L (f t)) μ :=
  fun x ↦ hf (L x)

/-- `WeakDual.mapPrecomp L` commutes with `MeasureTheory.gelfandIntegral`. -/
theorem gelfandIntegral_mapPrecomp {f : α → WeakDual ℝ E₁} {μ : Measure α}
    (hf : IsWeakStarScalarlyIntegrable f μ) (L : E₂ →L[ℝ] E₁) :
    WeakDual.mapPrecomp L (gelfandIntegral μ f) =
      gelfandIntegral μ (fun t ↦ WeakDual.mapPrecomp L (f t)) := by
  ext x
  rw [WeakDual.mapPrecomp_apply, gelfandIntegral_apply hf (L x),
    gelfandIntegral_apply (hf.mapPrecomp L) x]
  rfl

/-- Evaluating `gelfandIntegral` against a Dirac point mass `Measure.dirac a` returns `f a`. -/
@[simp]
theorem gelfandIntegral_dirac [MeasurableSingletonClass α] (a : α) (f : α → WeakDual ℝ E) :
    gelfandIntegral (Measure.dirac a) f = f a := by
  have hf : IsWeakStarScalarlyIntegrable f (Measure.dirac a) :=
    fun x ↦ integrable_dirac (by simp)
  ext x
  rw [gelfandIntegral_apply hf x, integral_dirac]

/-- Pushforward measure change-of-variables for `MeasureTheory.gelfandIntegral`. -/
theorem gelfandIntegral_map {μ : Measure α} {g : α → β} (hg : AEMeasurable g μ)
    {θ : β → WeakDual ℝ E} (hθ : IsWeakStarScalarlyIntegrable θ (μ.map g)) :
    gelfandIntegral (μ.map g) θ = gelfandIntegral μ (θ ∘ g) := by
  have hcomp : IsWeakStarScalarlyIntegrable (θ ∘ g) μ :=
    fun x ↦ (integrable_map_measure (hθ x).aestronglyMeasurable hg).mp (hθ x)
  ext x
  rw [gelfandIntegral_apply hθ x, gelfandIntegral_apply hcomp x]
  exact integral_map hg (hθ x).aestronglyMeasurable

end Functoriality

section NarrowConvergence

variable {Z E : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- If every scalar evaluation `z ↦ θ z x` is bounded and `θ : Z → WeakDual ℝ E` is weak-$*$
continuous, then `θ` is weak-$*$ scalarly integrable against every finite Borel measure on `Z`. -/
theorem isWeakStarScalarlyIntegrable_of_boundedContinuous {θ : Z → WeakDual ℝ E}
    (hθ : Continuous θ) (hbdd : ∀ x : E, ∃ C : ℝ, ∀ z : Z, |θ z x| ≤ C)
    (μ : Measure Z) [IsFiniteMeasure μ] :
    IsWeakStarScalarlyIntegrable θ μ := by
  intro x
  obtain ⟨C, hC⟩ := hbdd x
  have hcont : Continuous (fun z ↦ θ z x) := (WeakDual.eval x).continuous.comp hθ
  exact Integrable.of_bound hcont.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z ↦ by simpa only [Real.norm_eq_abs] using hC z)

omit [CompleteSpace E] in
/-- On a compact space `Z`, every weak-$*$ continuous map `θ : Z → WeakDual ℝ E` is weak-$*$
scalarly integrable against every finite Borel measure on `Z`. -/
theorem isWeakStarScalarlyIntegrable_of_continuous_compact [CompactSpace Z]
    {θ : Z → WeakDual ℝ E} (hθ : Continuous θ) (μ : Measure Z) [IsFiniteMeasure μ] :
    IsWeakStarScalarlyIntegrable θ μ := by
  intro x
  let fx : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z ↦ θ z x, (WeakDual.eval x).continuous.comp hθ⟩
  exact fx.integrable μ

/-- **Narrow-to-weak-$*$ convergence** for bounded weak-$*$ continuous maps: if probability measures
`μs i` converge narrowly to `μ` on `Z` and `θ : Z → WeakDual ℝ E` is continuous with bounded scalar
evaluations, then `gelfandIntegral (μs i) θ` converges to `gelfandIntegral μ θ` in
`WeakDual ℝ E`. -/
theorem tendsto_gelfandIntegral_of_boundedContinuous {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure Z} {μ : ProbabilityMeasure Z}
    (hμs : Tendsto μs l (𝓝 μ)) {θ : Z → WeakDual ℝ E} (hθ : Continuous θ)
    (hbdd : ∀ x : E, ∃ C : ℝ, ∀ z : Z, |θ z x| ≤ C) :
    Tendsto (fun i ↦ gelfandIntegral (μs i : Measure Z) θ) l
      (𝓝 (gelfandIntegral (μ : Measure Z) θ)) := by
  have hemb : Topology.IsEmbedding (DFunLike.coe : WeakDual ℝ E → E → ℝ) :=
    DFunLike.coe_injective.isEmbedding_induced
  rw [hemb.tendsto_nhds_iff, tendsto_pi_nhds]
  intro x
  obtain ⟨C, hC⟩ := hbdd x
  let fx : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ θ z x) ((WeakDual.eval x).continuous.comp hθ) C
    (fun z ↦ by simpa only [Real.norm_eq_abs] using hC z)
  have hlim :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction fx).continuousAt.tendsto.comp
      hμs
  have heq_i : ∀ i : ι, gelfandIntegral (μs i : Measure Z) θ x = ∫ z, fx z ∂(μs i : Measure Z) :=
    fun i ↦ gelfandIntegral_apply
      (isWeakStarScalarlyIntegrable_of_boundedContinuous hθ hbdd (μs i : Measure Z)) x
  have heq_μ : gelfandIntegral (μ : Measure Z) θ x = ∫ z, fx z ∂(μ : Measure Z) :=
    gelfandIntegral_apply
      (isWeakStarScalarlyIntegrable_of_boundedContinuous hθ hbdd (μ : Measure Z)) x
  simpa only [Function.comp_def, heq_i, heq_μ] using hlim

/-- On a compact space `Z`, the Gelfand barycenter map
`ν ↦ gelfandIntegral (ν : Measure Z) θ` is continuous from `ProbabilityMeasure Z` to `WeakDual ℝ E`
for every weak-$*$ continuous map `θ : Z → WeakDual ℝ E`. -/
theorem continuous_gelfandIntegral_probabilityMeasure [CompactSpace Z]
    {θ : Z → WeakDual ℝ E} (hθ : Continuous θ) :
    Continuous (fun ν : ProbabilityMeasure Z ↦ gelfandIntegral (ν : Measure Z) θ) := by
  have hemb : Topology.IsEmbedding (DFunLike.coe : WeakDual ℝ E → E → ℝ) :=
    DFunLike.coe_injective.isEmbedding_induced
  rw [hemb.continuous_iff, continuous_pi_iff]
  intro x
  dsimp only [Function.comp_def]
  let fx : C(Z, ℝ) := ⟨fun z ↦ θ z x, (WeakDual.eval x).continuous.comp hθ⟩
  have hcont : Continuous (fun ν : ProbabilityMeasure Z ↦ ∫ z, fx z ∂(ν : Measure Z)) :=
    ProbabilityMeasure.continuous_integral_continuousMap fx
  have heq : (fun ν : ProbabilityMeasure Z ↦ gelfandIntegral (ν : Measure Z) θ x) =
      fun ν : ProbabilityMeasure Z ↦ ∫ z, fx z ∂(ν : Measure Z) := by
    funext ν
    exact gelfandIntegral_apply
      (isWeakStarScalarlyIntegrable_of_continuous_compact hθ (ν : Measure Z)) x
  rwa [heq]

/-- **Narrow-to-weak-$*$ continuity on compact spaces**: if `Z` is compact, `θ : Z → WeakDual ℝ E`
is weak-$*$ continuous, and `μs → μ` narrowly in `ProbabilityMeasure Z`, then
`gelfandIntegral (μs i) θ → gelfandIntegral μ θ` in `WeakDual ℝ E`. -/
theorem tendsto_gelfandIntegral_of_tendsto_probabilityMeasure [CompactSpace Z]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure Z} {μ : ProbabilityMeasure Z}
    (hμs : Tendsto μs l (𝓝 μ)) {θ : Z → WeakDual ℝ E} (hθ : Continuous θ) :
    Tendsto (fun i ↦ gelfandIntegral (μs i : Measure Z) θ) l
      (𝓝 (gelfandIntegral (μ : Measure Z) θ)) :=
  (continuous_gelfandIntegral_probabilityMeasure hθ).continuousAt.tendsto.comp hμs

end NarrowConvergence

section Witnesses

/-- Concrete positive and negative witnesses on `[0, 1]`: for `θ(t) = t • id` in `WeakDual ℝ ℝ`,
the Dirac Gelfand integrals at `1 / (n + 1)` converge in `WeakDual ℝ ℝ` to `θ 0`, whereas the
discontinuous indicator functional at `0` fails to converge to its value at `0`. -/
theorem weakDual_narrow_convergence_witnesses :
    let idW : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
    let θ : Icc (0 : ℝ) 1 → WeakDual ℝ ℝ := fun t ↦ (t : ℝ) • idW
    Tendsto (fun n : ℕ ↦ gelfandIntegral
        (Measure.dirac ⟨1 / ((n : ℝ) + 1), ⟨by positivity, by
          rw [div_le_one (by positivity)]; linarith⟩⟩) θ)
      atTop (𝓝 (θ ⟨(0 : ℝ), by norm_num⟩)) ∧
    ¬ Tendsto (fun n : ℕ ↦ gelfandIntegral
        (Measure.dirac (1 / ((n : ℝ) + 1) : ℝ))
        (Set.indicator ({0} : Set ℝ) (fun _ ↦ idW)))
      atTop (𝓝 (Set.indicator ({0} : Set ℝ) (fun _ ↦ idW) 0)) := by
  dsimp only
  set idW : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)
  set θ : Icc (0 : ℝ) 1 → WeakDual ℝ ℝ := fun t ↦ (t : ℝ) • idW
  have hθ : Continuous θ := continuous_subtype_val.smul continuous_const
  let z0 : Icc (0 : ℝ) 1 := ⟨(0 : ℝ), by norm_num⟩
  refine ⟨?_, ?_⟩
  · let pt : ℕ → Icc (0 : ℝ) 1 := fun n ↦
      ⟨1 / ((n : ℝ) + 1), ⟨by positivity, by
        rw [div_le_one (by positivity)]
        linarith⟩⟩
    have hpt : Tendsto pt atTop (𝓝 z0) :=
      tendsto_subtype_rng.mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim := (hθ.tendsto z0).comp hpt
    have heq : (fun n : ℕ ↦ gelfandIntegral (Measure.dirac (pt n)) θ) = θ ∘ pt := by
      funext n
      exact gelfandIntegral_dirac (pt n) θ
    rwa [← heq] at hlim
  · intro hbad
    have heval := ((WeakDual.eval (1 : ℝ)).continuous.tendsto _).comp hbad
    have hzero : ∀ n : ℕ,
        WeakDual.eval (1 : ℝ) (gelfandIntegral (Measure.dirac (1 / ((n : ℝ) + 1) : ℝ))
          (Set.indicator ({0} : Set ℝ) (fun _ ↦ idW))) = 0 := by
      intro n
      have hne : (1 / ((n : ℝ) + 1) : ℝ) ∉ ({0} : Set ℝ) :=
        Set.notMem_singleton_iff.mpr (one_div_ne_zero (by positivity))
      rw [gelfandIntegral_dirac, Set.indicator_of_notMem hne]
      rfl
    have hone : WeakDual.eval (1 : ℝ)
        (Set.indicator ({0} : Set ℝ) (fun _ ↦ idW) 0) = 1 := by
      rw [Set.indicator_of_mem (Set.mem_singleton (0 : ℝ))]
      rfl
    simp only [Function.comp_def, hzero, hone] at heval
    exact one_ne_zero (tendsto_nhds_unique heval tendsto_const_nhds)

end Witnesses

end MeasureTheory
