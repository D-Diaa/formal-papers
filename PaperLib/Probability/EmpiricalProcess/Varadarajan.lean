/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Probability.StrongLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Probability.Independence.InfinitePi

/-!
# Varadarajan's Theorem and Sphere Subspace Layer Decomposition

This module proves (unconditionally under standard Lean axioms) Varadarajan's theorem for
empirical measures on compact second-countable locally compact spaces with open-measurable
$\sigma$-algebras (in particular, all compact metric Borel spaces), its restricted-measure and
measurable-set frequency corollaries, and a countable subspace layer decomposition theorem for
finite Borel measures on the unit sphere of a finite-dimensional real normed space.

## Main results

- `ProbabilityTheory.ae_tendsto_empiricalFiniteMeasure_restrict`: for any measurable set $A$, the
  $A$-restricted empirical measures of pairwise independent, identically distributed observations
  converge weakly almost surely to $P|_A$ in `FiniteMeasure α`.
- `ProbabilityTheory.ae_tendsto_empiricalMeasure`: **Varadarajan's theorem** on compact
  second-countable locally compact open-measurable spaces (in particular, compact metric Borel
  spaces): `TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n` converges weakly to $P$ in
  `ProbabilityMeasure α` for $\mu$-almost every $\omega$.
- `ProbabilityTheory.ae_tendsto_empiricalMeasure_real_set`: almost-sure convergence of empirical
  frequencies `(empiricalMeasure (fun i ↦ X i ω) n : Measure α).real A` to `(P : Measure α).real A`
  for any measurable set $A$ on an arbitrary measurable space.
- `MeasureTheory.exists_subspace_layer_decomposition_sphere`: every finite Borel measure $\mu$ on
  the unit sphere `Metric.sphere (0 : E) 1` of a nontrivial finite-dimensional real normed space
  admits a countable measurable partition $(A_m)_{m \in \mathbb{N}}$ (up to a $\mu$-null set)
  supported on subspaces $(W_m)_{m \in \mathbb{N}}$ with $\dim W_m \ge 1$ such that every proper
  subspace $W' < W_m$ has $\mu(A_m \cap W') = 0$.
- `ProbabilityTheory.exists_nontrivial_varadarajan_witness`,
  `MeasureTheory.exists_nontrivial_subspace_layer_decomposition_sphere_witness`: concrete
  `[Nontrivial]` non-vacuity witnesses on `Bool` and on the unit circle in
  `EuclideanSpace ℝ (Fin 2)`.

## References

- V. S. Varadarajan, *On the convergence of sample probability distributions*, Sankhyā **19**
  (1958), 23–26.
- N. Etemadi, *An elementary proof of the strong law of large numbers*, Z. Wahrsch. Verw. Gebiete
  **55** (1981), 119–122, doi:10.1007/BF01013465.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, New York, 1999,
  doi:10.1002/9780470316962, ISBN 0-471-19745-9.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

Varadarajan theorem, empirical measure, weak convergence, strong law of large numbers,
subspace decomposition
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Function NNReal Topology

namespace ProbabilityTheory

/-! ### Varadarajan's Theorem on Compact Second-Countable Spaces -/

private lemma ae_tendsto_integral_empiricalMeasure_of_bounded
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ProbabilityMeasure α) (X : ℕ → Ω → α)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hlaw : ∀ i, μ.map (X i) = (P : Measure α))
    {φ : α → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ a, ‖φ a‖ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ ∫ a, φ a ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure α))
      atTop (𝓝 (∫ a, φ a ∂(P : Measure α))) := by
  have hφ_int_P : Integrable φ (P : Measure α) :=
    (integrable_const C).mono' hφ.aestronglyMeasurable (Eventually.of_forall hC)
  have hφ_int_0 : Integrable (fun ω ↦ φ (X 0 ω)) μ :=
    (integrable_const C).mono' (hφ.comp (hmeas 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hC (X 0 ω))
  have hφ_indep : Pairwise fun i j ↦ IndepFun (fun ω ↦ φ (X i ω)) (fun ω ↦ φ (X j ω)) μ :=
    fun _ _ hij ↦ (hindep hij).comp hφ hφ
  have hφ_ident : ∀ i, IdentDistrib (fun ω ↦ φ (X i ω)) (fun ω ↦ φ (X 0 ω)) μ μ := fun i ↦
    { aemeasurable_fst := (hφ.comp (hmeas i)).aemeasurable
      aemeasurable_snd := (hφ.comp (hmeas 0)).aemeasurable
      map_eq := by
        change μ.map (φ ∘ X i) = μ.map (φ ∘ X 0)
        rw [← Measure.map_map hφ (hmeas i), ← Measure.map_map hφ (hmeas 0), hlaw i, hlaw 0] }
  have hφ_mean : ∫ ω, φ (X 0 ω) ∂μ = ∫ a, φ a ∂(P : Measure α) := by
    rw [← hlaw 0,
      integral_map (hmeas 0).aemeasurable ((hlaw 0).symm ▸ hφ_int_P.aestronglyMeasurable)]
  have hsl := strong_law_ae_real (fun i ω ↦ φ (X i ω)) hφ_int_0 hφ_indep hφ_ident
  filter_upwards [hsl] with ω hω
  rw [← hφ_mean]
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [TauCeti.Probability.integral_empiricalMeasure hφ.stronglyMeasurable, smul_eq_mul,
    ← div_eq_inv_mul]

private lemma abs_integral_restrict_sub_le {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {A : Set α} (f : α →ᵇ ℝ) (g : C(α, ℝ)) :
    |∫ a, f a ∂(ν.restrict A) - ∫ a, g a ∂(ν.restrict A)| ≤ dist g f.toContinuousMap := by
  have hf_int : Integrable (fun a ↦ f a) (ν.restrict A) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hg_int : Integrable (fun a ↦ g a) (ν.restrict A) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  rw [← integral_sub hf_int hg_int, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : ∫ a, ‖f a - g a‖ ∂(ν.restrict A) ≤
      ∫ _ : α, (dist g f.toContinuousMap : ℝ) ∂(ν.restrict A) := by
    refine integral_mono (hf_int.sub hg_int).norm (integrable_const _) fun a ↦ ?_
    have hda := ContinuousMap.dist_apply_le_dist (f := g) (g := f.toContinuousMap) a
    rw [dist_comm] at hda
    dsimp only
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact hda
  refine hmono.trans ?_
  rw [integral_const, smul_eq_mul]
  calc (ν.restrict A).real Set.univ * dist g f.toContinuousMap
      ≤ 1 * dist g f.toContinuousMap := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def]
        exact (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
    _ = dist g f.toContinuousMap := one_mul _

/-- **Varadarajan's theorem (restricted finite-measure form)**: for pairwise independent measurable
observations $X_i : \Omega \to \alpha$ with common law $P$ on a compact, second-countable,
locally compact, open-measurable space $\alpha$, and for any measurable subset $A \subseteq \alpha$,
the restricted empirical measures `(empiricalMeasure (fun i ↦ X i ω) n).toFiniteMeasure.restrict A`
converge weakly almost surely to `P.toFiniteMeasure.restrict A` in `FiniteMeasure α`. -/
theorem ae_tendsto_empiricalFiniteMeasure_restrict
    {α Ω : Type*} [TopologicalSpace α] [CompactSpace α] [SecondCountableTopology α]
    [LocallyCompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ProbabilityMeasure α) (X : ℕ → Ω → α)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hlaw : ∀ i, μ.map (X i) = (P : Measure α))
    {A : Set α} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n).toFiniteMeasure.restrict A)
      atTop (𝓝 (P.toFiniteMeasure.restrict A)) := by
  let D : ℕ → C(α, ℝ) := TopologicalSpace.denseSeq C(α, ℝ)
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq C(α, ℝ)
  have hae_k : ∀ k : ℕ, ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ ∫ a, D k a ∂((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure α).restrict A))
      atTop (𝓝 (∫ a, D k a ∂((P : Measure α).restrict A))) := by
    intro k
    have hbound : ∀ a, ‖A.indicator (D k) a‖ ≤ ‖D k‖ := fun a ↦ by
      by_cases ha : a ∈ A
      · simpa [ha] using (D k).norm_coe_le_norm a
      · simp [ha]
    have hsl := ae_tendsto_integral_empiricalMeasure_of_bounded P X hmeas hindep hlaw
      ((D k).continuous.measurable.indicator hA) hbound
    filter_upwards [hsl] with ω hω
    simpa only [integral_indicator hA] using hω
  filter_upwards [ae_all_iff.2 hae_k] with ω hω
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hD f.toContinuousMap (ε / 3) (by positivity)
  rw [dist_comm] at hk
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hω k) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let μₙ : Measure α := TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n
  have h1 := abs_integral_restrict_sub_le μₙ (A := A) f (D k)
  have h2 := hN n hn
  have h3 := abs_integral_restrict_sub_le (P : Measure α) (A := A) f (D k)
  simp only [FiniteMeasure.restrict_measure_eq,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
  refine (dist_triangle4 _ (∫ a, D k a ∂(μₙ.restrict A))
    (∫ a, D k a ∂((P : Measure α).restrict A)) _).trans_lt ?_
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
    abs_sub_comm (∫ a, D k a ∂((P : Measure α).restrict A))]
  rw [Real.dist_eq] at h2
  linarith

/-- **Varadarajan's theorem**: for pairwise independent measurable observations
$X_i : \Omega \to \alpha$ with common law $P$ on a compact, second-countable, locally compact,
open-measurable space $\alpha$ (in particular, any compact metric Borel space), the empirical
measures `TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n` converge weakly to $P$ in
`ProbabilityMeasure α` for $\mu$-almost every $\omega$. -/
theorem ae_tendsto_empiricalMeasure
    {α Ω : Type*} [TopologicalSpace α] [CompactSpace α] [SecondCountableTopology α]
    [LocallyCompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ProbabilityMeasure α) (X : ℕ → Ω → α)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hlaw : ∀ i, μ.map (X i) = (P : Measure α)) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n)
      atTop (𝓝 P) := by
  filter_upwards [ae_tendsto_empiricalFiniteMeasure_restrict P X hmeas hindep hlaw
    MeasurableSet.univ] with ω hω
  rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
  simpa only [Function.comp_def, FiniteMeasure.restrict_univ] using hω

/-- Almost-sure convergence of empirical set frequencies
`(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure α).real A` to
`(P : Measure α).real A` for any measurable set $A$ under pairwise independent identically
distributed observations. -/
theorem ae_tendsto_empiricalMeasure_real_set
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : ProbabilityMeasure α) (X : ℕ → Ω → α)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hlaw : ∀ i, μ.map (X i) = (P : Measure α))
    {A : Set α} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure α).real A)
      atTop (𝓝 ((P : Measure α).real A)) := by
  have hbound : ∀ a, ‖A.indicator (1 : α → ℝ) a‖ ≤ 1 := fun a ↦ by
    by_cases ha : a ∈ A <;> simp [ha]
  have hsl := ae_tendsto_integral_empiricalMeasure_of_bounded P X hmeas hindep hlaw
    (measurable_one.indicator hA) hbound
  filter_upwards [hsl] with ω hω
  simpa only [integral_indicator_one hA] using hω

/-- Concrete `[Nontrivial]` non-vacuity witness for Varadarajan's theorem and its restricted
finite-measure and set-frequency forms on `Bool` and on the unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem exists_nontrivial_varadarajan_witness :
    ∃ (μ : Measure (ℕ → Bool))
      (Q : ProbabilityMeasure Bool)
      (X : ℕ → (ℕ → Bool) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (P : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      Nontrivial Bool ∧ Nontrivial (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
        IsProbabilityMeasure μ ∧ Q {true} = 1 / 2 ∧ (P : Measure _) {p₀} = 1 / 2 ∧
        (∀ᵐ ω ∂μ, Tendsto
          (fun n ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n) atTop (𝓝 Q)) ∧
        (∀ᵐ ω ∂μ, Tendsto
          (fun n ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n) atTop (𝓝 P)) ∧
        (∀ᵐ ω ∂μ, Tendsto
          (fun n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n).toFiniteMeasure.restrict
            {p₀})
          atTop (𝓝 (P.toFiniteMeasure.restrict {p₀}))) ∧
        (∀ᵐ ω ∂μ, Tendsto
          (fun n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure _).real {p₀})
          atTop (𝓝 ((P : Measure _).real {p₀}))) := by
  classical
  let q : Measure Bool := ProbabilityTheory.uniformOn Set.univ
  let Q : ProbabilityMeasure Bool := ⟨q, inferInstance⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ q
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨WithLp.toLp 2 ![1, 0], by simp [PiLp.norm_eq_of_L2]⟩
  let p₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨WithLp.toLp 2 ![-1, 0], by simp [PiLp.norm_eq_of_L2]⟩
  have hp_ne : p₀ ≠ p₁ := by
    intro h
    have h0 := congrArg
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (x : EuclideanSpace ℝ (Fin 2)) 0) h
    norm_num [p₀, p₁] at h0
  let step : Bool → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun b ↦ if b then p₀ else p₁
  let X : ℕ → (ℕ → Bool) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun i ω ↦ step (ω i)
  let P : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨((1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁), by
      refine ⟨?_⟩
      simp [ENNReal.inv_two_add_inv_two]⟩
  have hq_true : q {true} = 1 / 2 := by
    dsimp only [q]
    rw [ProbabilityTheory.uniformOn_univ]
    simp [Measure.count_singleton']
  have hq_false : q {false} = 1 / 2 := by
    dsimp only [q]
    rw [ProbabilityTheory.uniformOn_univ]
    simp [Measure.count_singleton']
  have hQ_true : Q {true} = 1 / 2 := by
    rw [← ENNReal.coe_inj, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    simpa [Q] using hq_true
  have hQ_ae : ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ ω i) n) atTop (𝓝 Q) :=
    ae_tendsto_empiricalMeasure Q (fun i (ω : ℕ → Bool) ↦ ω i) (fun i ↦ measurable_pi_apply i)
      (fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ q)).indepFun hij)
      (fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).map_eq)
  have hstep_meas : Measurable step := measurable_of_countable step
  have hmeas : ∀ i, Measurable (X i) := fun i ↦ hstep_meas.comp (measurable_pi_apply i)
  have hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ := fun i j hij ↦
    ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ q)).indepFun hij).comp
      hstep_meas hstep_meas
  have hlaw : ∀ i, μ.map (X i) = (P : Measure _) := fun i ↦ by
    change μ.map (step ∘ fun ω : ℕ → Bool ↦ ω i) = (P : Measure _)
    rw [← Measure.map_map hstep_meas (measurable_pi_apply i),
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ q) i).map_eq]
    ext s hs
    rw [Measure.map_apply hstep_meas hs]
    have hpre : step ⁻¹' s =
        (if p₀ ∈ s then {true} else ∅) ∪ (if p₁ ∈ s then {false} else ∅) := by
      ext b
      cases b <;> simp [step]
    rw [hpre, measure_union]
    · by_cases h0 : p₀ ∈ s <;> by_cases h1 : p₁ ∈ s <;>
        simp [P, hs, h0, h1, hq_true, hq_false]
    · by_cases h0 : p₀ ∈ s <;> by_cases h1 : p₁ ∈ s <;> simp [h0, h1]
    · by_cases h1 : p₁ ∈ s <;> simp [h1]
  have hP_singleton : (P : Measure _) {p₀} = 1 / 2 := by
    simp [P, hp_ne]
  exact ⟨μ, Q, X, P, p₀, inferInstance, ⟨⟨p₀, p₁, hp_ne⟩⟩, inferInstance, hQ_true, hP_singleton,
    hQ_ae, ae_tendsto_empiricalMeasure P X hmeas hindep hlaw,
    ae_tendsto_empiricalFiniteMeasure_restrict P X hmeas hindep hlaw (measurableSet_singleton p₀),
    ae_tendsto_empiricalMeasure_real_set P X hmeas hindep hlaw (measurableSet_singleton p₀)⟩

end ProbabilityTheory

namespace MeasureTheory

/-! ### Finite-Dimensional Sphere Subspace Layer Decomposition -/

private lemma measurableSet_sphere_mem_submodule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (W : Submodule ℝ E) :
    MeasurableSet {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W} :=
  (Submodule.isClosed_of_finiteDimensional W).measurableSet.preimage measurable_subtype_coe

private noncomputable def subspaceLayerStep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure (Metric.sphere (0 : E) 1)) :
    ℕ → Set (Submodule ℝ E) × Set (Metric.sphere (0 : E) 1)
  | 0 => (∅, ∅)
  | k + 1 =>
    let B := (subspaceLayerStep μ k).2
    let C : Set (Submodule ℝ E) :=
      {W : Submodule ℝ E | Module.finrank ℝ W = k + 1 ∧
        0 < μ ({x : Metric.sphere (0 : E) 1 | (x : E) ∈ W} ∩ Bᶜ)}
    (C, B ∪ ⋃ W ∈ C, {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W})

private lemma subspaceLayerStep_spec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] (k : ℕ) :
    (subspaceLayerStep μ k).1.Countable ∧
      MeasurableSet (subspaceLayerStep μ k).2 ∧
      ∀ U : Submodule ℝ E, Module.finrank ℝ U ≤ k →
        μ ({x : Metric.sphere (0 : E) 1 | (x : E) ∈ U} ∩ (subspaceLayerStep μ k).2ᶜ) = 0 := by
  induction k with
  | zero =>
    refine ⟨Set.countable_empty, MeasurableSet.empty, fun U hU ↦ ?_⟩
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hU)
    have hempty : ({x : Metric.sphere (0 : E) 1 | (x : E) ∈ U} ∩
        (subspaceLayerStep μ 0).2ᶜ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
        subspaceLayerStep, Set.mem_empty_iff_false, not_false_eq_true, and_true,
        iff_false, hbot, Submodule.mem_bot]
      intro hx0
      have hx1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      simp [hx0] at hx1
    rw [hempty, measure_empty]
  | succ k ih =>
    rcases ih with ⟨_, ih_meas, ih_null⟩
    set B := (subspaceLayerStep μ k).2
    set C := (subspaceLayerStep μ (k + 1)).1
    let ι := {W : Submodule ℝ E // Module.finrank ℝ W = k + 1}
    let ν : Measure (Metric.sphere (0 : E) 1) := μ.restrict Bᶜ
    -- Step 1: Pairwise a.e.-disjointness of `(k + 1)`-subspace traces off `B` under `ν = μ|_{Bᶜ}`
    have hdisj : Pairwise (AEDisjoint ν on
        fun W : ι ↦ {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W.1}) := by
      intro W₁ W₂ hne
      let U₁ : Submodule ℝ E := W₁.1
      let U₂ : Submodule ℝ E := W₂.1
      have hlt : U₁ ⊓ U₂ < U₁ := by
        refine lt_of_le_of_ne inf_le_left fun hEq ↦ hne (Subtype.ext ?_)
        have hle : U₁ ≤ U₂ := le_of_eq_of_le hEq.symm inf_le_right
        exact Submodule.eq_of_le_of_finrank_eq hle (W₁.2.trans W₂.2.symm)
      have hrank : Module.finrank ℝ ↥(U₁ ⊓ U₂) ≤ k := by
        have hU₁ : Module.finrank ℝ ↥U₁ = k + 1 := W₁.2
        have hlt_rk := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      change ν ({x | (x : E) ∈ U₁} ∩ {x | (x : E) ∈ U₂}) = 0
      rw [Measure.restrict_apply ((measurableSet_sphere_mem_submodule U₁).inter
        (measurableSet_sphere_mem_submodule U₂))]
      exact ih_null (U₁ ⊓ U₂) hrank
    -- Step 2: Countability of `C` and measurability of `B_{k + 1}`
    have hcnt_sub : {W : ι | 0 < ν {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W.1}}.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion₀
        (fun W ↦ (measurableSet_sphere_mem_submodule W.1).nullMeasurableSet) hdisj
    have hC_eq : C = Subtype.val ''
        {W : ι | 0 < ν {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W.1}} := by
      ext W
      simp only [C, subspaceLayerStep, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨hrk, hpos⟩
        refine ⟨W, hrk, ?_, rfl⟩
        change 0 < (μ.restrict Bᶜ) {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W}
        rwa [Measure.restrict_apply (measurableSet_sphere_mem_submodule W)]
      · rintro ⟨W', hrk, hpos, rfl⟩
        refine ⟨hrk, ?_⟩
        change 0 < (μ.restrict Bᶜ) {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W'} at hpos
        rwa [Measure.restrict_apply (measurableSet_sphere_mem_submodule W')] at hpos
    have hC_cnt : C.Countable := hC_eq ▸ hcnt_sub.image Subtype.val
    have hB_meas : MeasurableSet (subspaceLayerStep μ (k + 1)).2 := by
      change MeasurableSet (B ∪ ⋃ W ∈ C, {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W})
      exact ih_meas.union (MeasurableSet.biUnion hC_cnt fun W _ ↦
        measurableSet_sphere_mem_submodule W)
    -- Step 3: Nullity off `B_{k + 1}` for all subspaces of dimension `≤ k + 1`
    refine ⟨hC_cnt, hB_meas, fun U hU ↦ ?_⟩
    have hB_sub : (subspaceLayerStep μ (k + 1)).2ᶜ ⊆ Bᶜ :=
      Set.compl_subset_compl.mpr Set.subset_union_left
    rcases Nat.lt_or_eq_of_le hU with hlt | heq
    · exact measure_mono_null (Set.inter_subset_inter_right _ hB_sub)
        (ih_null U (Nat.lt_succ_iff.mp hlt))
    · by_cases hUC : U ∈ C
      · have hsub : {x : Metric.sphere (0 : E) 1 | (x : E) ∈ U} ⊆
            (subspaceLayerStep μ (k + 1)).2 := by
          change {x : Metric.sphere (0 : E) 1 | (x : E) ∈ U} ⊆
            B ∪ ⋃ W ∈ C, {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W}
          exact Set.subset_union_of_subset_right
            (Set.subset_biUnion_of_mem (u := fun W ↦ {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W})
              hUC) B
        rw [Disjoint.inter_eq (Set.disjoint_compl_right_iff_subset.mpr hsub), measure_empty]
      · have h0 : μ ({x : Metric.sphere (0 : E) 1 | (x : E) ∈ U} ∩ Bᶜ) = 0 := by
          by_contra hne
          exact hUC ⟨heq, pos_iff_ne_zero.mpr hne⟩
        exact measure_mono_null (Set.inter_subset_inter_right _ hB_sub) h0

private lemma subspaceLayerStep_snd_eq_biUnion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure (Metric.sphere (0 : E) 1)) (k : ℕ) :
    (subspaceLayerStep μ k).2 =
      ⋃ j ∈ Finset.Icc 1 k, ⋃ W ∈ (subspaceLayerStep μ j).1,
        {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W} := by
  induction k with
  | zero => simp [subspaceLayerStep]
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) from by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
    simp only [Finset.set_biUnion_insert]
    rw [← ih, Set.union_comm]
    rfl

/-- **Finite-dimensional sphere subspace layer decomposition**: every finite Borel measure $\mu$ on
the unit sphere `Metric.sphere (0 : E) 1` of a nontrivial finite-dimensional real normed space $E$
admits a sequence of subspaces $(W_m)_{m \in \mathbb{N}}$ with $1 \le \dim W_m$ and pairwise
disjoint Borel sets $(A_m)_{m \in \mathbb{N}}$ such that $A_m \subseteq W_m \cap S$,
$\mu((\bigcup_m A_m)^c) = 0$, and $\mu(A_m \cap W') = 0$ for every proper subspace $W' < W_m$. -/
theorem exists_subspace_layer_decomposition_sphere
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure μ] :
    ∃ (W : ℕ → Submodule ℝ E) (A : ℕ → Set (Metric.sphere (0 : E) 1)),
      (∀ m, 1 ≤ Module.finrank ℝ (W m)) ∧
      (∀ m, MeasurableSet (A m)) ∧
      Pairwise (Disjoint on A) ∧
      (∀ m, A m ⊆ {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W m}) ∧
      μ (⋃ m, A m)ᶜ = 0 ∧
      ∀ m (W' : Submodule ℝ E), W' < W m → μ (A m ∩ {x | (x : E) ∈ W'}) = 0 := by
  classical
  -- Step 1: Exhaust the sphere up to a `μ`-null set at level `d = finrank ℝ E`
  let d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  let C_all : Set (Submodule ℝ E) :=
    ⋃ j ∈ Finset.Icc 1 d, (subspaceLayerStep μ j).1
  have hB_null : μ (subspaceLayerStep μ d).2ᶜ = 0 := by
    have htop := (subspaceLayerStep_spec μ d).2.2 (⊤ : Submodule ℝ E) (by simp [d])
    simpa [Set.univ_inter] using htop
  rcases C_all.eq_empty_or_nonempty with hC_empty | hC_ne
  · have hBd_empty : (subspaceLayerStep μ d).2 = ∅ := by
      rw [subspaceLayerStep_snd_eq_biUnion]
      ext x
      simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro j hj W hWj
      have hW_mem : W ∈ C_all := Set.mem_biUnion hj hWj
      rw [hC_empty] at hW_mem
      exact False.elim hW_mem
    have hμ_univ : μ Set.univ = 0 := by
      simpa [hBd_empty] using hB_null
    refine ⟨fun _ ↦ ⊤, fun _ ↦ ∅, fun _ ↦ by simpa [finrank_top] using hd_pos,
      fun _ ↦ MeasurableSet.empty, fun _ _ _ ↦ disjoint_empty _,
      fun _ ↦ Set.empty_subset _, ?_, fun _ _ _ ↦ by simp⟩
    exact measure_mono_null (Set.subset_univ _) hμ_univ
  · -- Step 2: Enumerate active subspaces `C_all` and disjointify their residual layers
    have hC_cnt : C_all.Countable :=
      (Finset.Icc 1 d).countable_toSet.biUnion fun j _ ↦ (subspaceLayerStep_spec μ j).1
    obtain ⟨W, hW_range⟩ := hC_cnt.exists_eq_range hC_ne
    let A₀ : ℕ → Set (Metric.sphere (0 : E) 1) :=
      fun m ↦ {x | (x : E) ∈ W m} ∩ (subspaceLayerStep μ (Module.finrank ℝ (W m) - 1)).2ᶜ
    let A : ℕ → Set (Metric.sphere (0 : E) 1) := disjointed A₀
    have hW_rank : ∀ m, 1 ≤ Module.finrank ℝ (W m) := by
      intro m
      have hm : W m ∈ C_all := hW_range ▸ Set.mem_range_self m
      simp only [C_all, Set.mem_iUnion, Finset.mem_Icc] at hm
      rcases hm with ⟨j, ⟨hj1, _⟩, hWmj⟩
      have hEq : Module.finrank ℝ (W m) = j := by
        rcases j with _ | j
        · omega
        · exact hWmj.1
      omega
    have hA₀_meas : ∀ m, MeasurableSet (A₀ m) := fun m ↦
      (measurableSet_sphere_mem_submodule (W m)).inter
        (subspaceLayerStep_spec μ _).2.1.compl
    have hA_meas : ∀ m, MeasurableSet (A m) := MeasurableSet.disjointed hA₀_meas
    have hA_disj : Pairwise (Disjoint on A) := disjoint_disjointed A₀
    have hA_sub : ∀ m, A m ⊆ {x : Metric.sphere (0 : E) 1 | (x : E) ∈ W m} := fun m ↦
      (disjointed_subset A₀ m).trans Set.inter_subset_left
    -- Step 3: Verify `μ`-full coverage and nullity on every proper subspace
    have hBd_sub : (subspaceLayerStep μ d).2 ⊆ ⋃ m, A m := by
      rw [iUnion_disjointed]
      intro x hx
      have hex : ∃ j, x ∈ (subspaceLayerStep μ j).2 := ⟨d, hx⟩
      let j := Nat.find hex
      have hj_mem : x ∈ (subspaceLayerStep μ j).2 := Nat.find_spec hex
      have hj_le : j ≤ d := Nat.find_min' hex hx
      rcases eq_or_ne j 0 with hj0 | hj_ne
      · simp [hj0, subspaceLayerStep] at hj_mem
      have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hj_ne
      have hj_prev : x ∉ (subspaceLayerStep μ (j - 1)).2 :=
        Nat.find_min hex (Nat.sub_lt hj_pos zero_lt_one)
      obtain ⟨j', hj_eq⟩ : ∃ j', j = j' + 1 := ⟨j - 1, (Nat.sub_add_cancel hj_pos).symm⟩
      rw [hj_eq] at hj_mem
      change x ∈ (subspaceLayerStep μ j').2 ∪
          ⋃ U ∈ (subspaceLayerStep μ (j' + 1)).1,
            {y : Metric.sphere (0 : E) 1 | (y : E) ∈ U} at hj_mem
      rcases hj_mem with hx_prev | hx_cur
      · have hj'_eq : j' = j - 1 := by omega
        rw [hj'_eq] at hx_prev
        exact (hj_prev hx_prev).elim
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx_cur
        rcases hx_cur with ⟨U, hU_mem, hxU⟩
        have hU_all : U ∈ C_all := by
          refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hj_pos, hj_le⟩) ?_
          simpa [hj_eq] using hU_mem
        rw [hW_range] at hU_all
        rcases hU_all with ⟨m, rfl⟩
        have hrk : Module.finrank ℝ (W m) = j' + 1 := hU_mem.1
        refine Set.mem_iUnion.mpr ⟨m, hxU, ?_⟩
        simpa [hrk, show j' + 1 - 1 = j - 1 from by omega] using hj_prev
    have hA_ae : μ (⋃ m, A m)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hBd_sub) hB_null
    refine ⟨W, A, hW_rank, hA_meas, hA_disj, hA_sub, hA_ae, fun m W' hW' ↦ ?_⟩
    have hlt_rk : Module.finrank ℝ W' < Module.finrank ℝ (W m) :=
      Submodule.finrank_lt_finrank_of_lt hW'
    have hle_rk : Module.finrank ℝ W' ≤ Module.finrank ℝ (W m) - 1 := by omega
    have hAm_compl : A m ⊆ (subspaceLayerStep μ (Module.finrank ℝ (W m) - 1)).2ᶜ :=
      (disjointed_subset A₀ m).trans Set.inter_subset_right
    refine measure_mono_null (Set.inter_subset_inter_left _ hAm_compl) ?_
    rw [Set.inter_comm]
    exact (subspaceLayerStep_spec μ _).2.2 W' hle_rk

/-- Concrete `[Nontrivial]` non-vacuity witness for `exists_subspace_layer_decomposition_sphere`
on the unit circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, showing that a balanced
two-point measure on orthogonal unit vectors forces positive mass on at least one layer while
annihilating every proper subspace below its assigned layer subspace. -/
theorem exists_nontrivial_subspace_layer_decomposition_sphere_witness :
    ∃ (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsProbabilityMeasure μ ∧
        ∃ (W : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
          (A : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)),
          (∀ m, 1 ≤ Module.finrank ℝ (W m)) ∧
          (∀ m, MeasurableSet (A m)) ∧
          Pairwise (Disjoint on A) ∧
          (∀ m, A m ⊆ {x | (x : EuclideanSpace ℝ (Fin 2)) ∈ W m}) ∧
          μ (⋃ m, A m)ᶜ = 0 ∧
          (∀ m (W' : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
            W' < W m → μ (A m ∩ {x | (x : EuclideanSpace ℝ (Fin 2)) ∈ W'}) = 0) ∧
          (∃ m, 0 < μ (A m)) := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨WithLp.toLp 2 ![1, 0], by simp [PiLp.norm_eq_of_L2]⟩
  let e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨WithLp.toLp 2 ![0, 1], by simp [PiLp.norm_eq_of_L2]⟩
  let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac e₁
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  obtain ⟨W, A, h1, h2, h3, h4, h5, h6⟩ := exists_subspace_layer_decomposition_sphere μ
  have hpos : ∃ m, 0 < μ (A m) := by
    by_contra hno
    push Not at hno
    have h0 : ∀ m, μ (A m) = 0 := fun m ↦ le_antisymm (hno m) bot_le
    have hUnion0 : μ (⋃ m, A m) = 0 := measure_iUnion_null h0
    have h1_eq : μ Set.univ = 0 := by
      have h := measure_union_null hUnion0 h5
      rwa [Set.union_compl_self] at h
    rw [measure_univ] at h1_eq
    exact one_ne_zero h1_eq
  exact ⟨μ, inferInstance, hμ_prob, W, A, h1, h2, h3, h4, h5, h6, hpos⟩

end MeasureTheory
