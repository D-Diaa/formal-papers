/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.SuspensionMeasure.Basic
public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential

import PaperLib.Dynamics.HyperbolicMarkovCoding.AbramovEntropy
import PaperLib.Dynamics.HyperbolicMarkovCoding.FiniteFactorEntropy

/-!
# Bowen Markov Suspension Coding, Roof-Potential Regularity, and Kac–Abramov Bridge

Measure-theoretic and thermodynamic bridge connecting continuous-time flows on metric spaces to
two-sided topological Markov shifts via Bowen Markov suspension codings: subset Hölder
measurability and integrability, roof potentials and pushforward flow measures, the canonical
`PaperLib.Dynamics.IsBowenMarkovCoding` predicate, flow-invariance and Abramov entropy transfer
for pushforward measures, roof-potential symbolic Hölder regularity with an explicit operator-norm
bound, Kac's expectation formula, the Bowen–Abramov free-energy identity, and centered flow-to-base
expectation transfer.

## Main declarations
- `PaperLib.Dynamics.measurable_indicator_of_continuousOn`,
  `PaperLib.Dynamics.ae_eq_indicator_of_measure_compl_eq_zero`,
  `PaperLib.Dynamics.integrable_of_isMetricHolderOn`,
  `PaperLib.Dynamics.abs_integral_le_metricSupNormOn`.
- `PaperLib.Dynamics.roofPotential`, `PaperLib.Dynamics.roofPotential_zero`,
  `PaperLib.Dynamics.roofPotential_const`, `PaperLib.Dynamics.roofPotential_add`,
  `PaperLib.Dynamics.roofPotential_sub`, `PaperLib.Dynamics.roofPotential_smul`,
  `PaperLib.Dynamics.pushforwardFlowMeasure`, `PaperLib.Dynamics.pushforwardFlowMeasure_apply`.
- `PaperLib.Dynamics.IsBowenMarkovCoding`, `PaperLib.Dynamics.isBowenMarkovCoding_iff`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.isProbabilityMeasure_pushforwardFlowMeasure`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.pushforwardFlowMeasure_compl_eq_zero`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.measurePreserving_pushforward`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.kolmogorovSinaiEntropy_pushforward`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.integral_roof_bounds`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.kolmogorovSinaiEntropy_flow_toReal_eq`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.isTwoSidedHolder_roofPotential`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.twoSidedHolderNorm_roofPotential_le`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.integral_pushforwardFlowMeasure_eq_div`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.bowenAbramov_freeEnergy_bridge`,
  `PaperLib.Dynamics.IsBowenMarkovCoding.abs_integral_sub_pushforward_le`,
  `PaperLib.Dynamics.not_isBowenMarkovCoding_swapRel`.

## References
- R. Bowen, *Symbolic Dynamics for Hyperbolic Flows*, Amer. J. Math. 95 (1973), 429–460.
- R. Bowen and D. Ruelle, *The Ergodic Theory of Axiom A Flows*, Invent. Math. 29 (1975),
  181–202.
- M. Kac, *On the notion of recurrence in discrete stochastic processes*, Bull. Amer. Math. Soc. 53
  (1947), 1002–1010.
- L. M. Abramov, *On the entropy of a flow*, Amer. Math. Soc. Transl. Ser. 2 49 (1966), 167–170
  (transl. of Dokl. Akad. Nauk SSSR 128 (1959), 873–875).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Dynamics Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Dynamics

/-! ### Measurability and Integrability of Subset Hölder Observables -/

section SubsetHolderIntegrability

/-- If `Λ ⊆ M` is measurable and `F : M → ℝ` is continuous on `Λ`, then `Λ.indicator F` is
globally Borel measurable on `M` without assuming measurability of `F` outside `Λ`. -/
theorem measurable_indicator_of_continuousOn {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {Λ : Set M} (hΛ : MeasurableSet Λ)
    {F : M → ℝ} (hF : ContinuousOn F Λ) : Measurable (Λ.indicator F) := by
  have : OpensMeasurableSpace Λ := ⟨MeasurableSpace.generateFrom_le fun U hU ↦ by
    rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
    exact measurable_subtype_coe hV.measurableSet⟩
  have hF_sub : Measurable (Λ.domRestrict F) :=
    (continuousOn_iff_continuous_domRestrict.mp hF).measurable
  intro s hs
  have himg : MeasurableSet (Subtype.val '' ((Λ.domRestrict F) ⁻¹' s)) :=
    MeasurableSet.subtype_image hΛ (hF_sub hs)
  by_cases h0 : (0 : ℝ) ∈ s
  · rw [show (Λ.indicator F) ⁻¹' s = Subtype.val '' ((Λ.domRestrict F) ⁻¹' s) ∪ Λᶜ by
      ext x; by_cases hx : x ∈ Λ <;> simp [hx, h0, Set.domRestrict]]
    exact himg.union hΛ.compl
  · rw [show (Λ.indicator F) ⁻¹' s = Subtype.val '' ((Λ.domRestrict F) ⁻¹' s) by
      ext x; by_cases hx : x ∈ Λ <;> simp [hx, h0, Set.domRestrict]]
    exact himg

/-- Any observable `F : M → ℝ` agrees `μ`-almost everywhere with `Λ.indicator F` whenever
`μ Λᶜ = 0`. -/
theorem ae_eq_indicator_of_measure_compl_eq_zero {M : Type*} [MeasurableSpace M] {Λ : Set M}
    {μ : Measure M} (hμ : μ Λᶜ = 0) (F : M → ℝ) : F =ᵐ[μ] Λ.indicator F :=
  (ae_iff.mpr hμ).mono fun _ hx ↦ (Set.indicator_of_mem hx F).symm

private lemma norm_indicator_le_metricSupNormOn {M : Type*} [MetricSpace M] {Λ : Set M}
    {α : ℝ} {F : M → ℝ} (hF : IsMetricHolderOn α Λ F) (x : M) :
    ‖Λ.indicator F x‖ ≤ metricSupNormOn Λ F := by
  by_cases hx : x ∈ Λ
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]; exact abs_apply_le_metricSupNormOn hF.2.2.1 hx
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact metricSupNormOn_nonneg Λ F

/-- Every observable `F` satisfying `IsMetricHolderOn α Λ F` is `μ`-integrable for any finite
Borel measure `μ` with `μ Λᶜ = 0` on measurable `Λ`. -/
theorem integrable_of_isMetricHolderOn {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {Λ : Set M} (hΛ : MeasurableSet Λ) {α : ℝ} {F : M → ℝ}
    (hF : IsMetricHolderOn α Λ F) {μ : Measure M} [IsFiniteMeasure μ] (hμ : μ Λᶜ = 0) :
    Integrable F μ :=
  (Integrable.of_bound
    (measurable_indicator_of_continuousOn hΛ hF.continuousOn).aestronglyMeasurable
    (metricSupNormOn Λ F) (Eventually.of_forall (norm_indicator_le_metricSupNormOn hF))).congr
    (ae_eq_indicator_of_measure_compl_eq_zero hμ F).symm

/-- For every observable `F` satisfying `IsMetricHolderOn α Λ F` and every probability measure `μ`
with `μ Λᶜ = 0`, `|∫ x, F x ∂μ| ≤ metricSupNormOn Λ F`. -/
theorem abs_integral_le_metricSupNormOn {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {Λ : Set M} {α : ℝ} {F : M → ℝ} (hF : IsMetricHolderOn α Λ F) {μ : Measure M}
    [IsProbabilityMeasure μ] (hμ : μ Λᶜ = 0) : |∫ x, F x ∂μ| ≤ metricSupNormOn Λ F := by
  rw [integral_congr_ae (ae_eq_indicator_of_measure_compl_eq_zero hμ F)]
  calc |∫ x, Λ.indicator F x ∂μ| = ‖∫ x, Λ.indicator F x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖Λ.indicator F x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, metricSupNormOn Λ F ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Eventually.of_forall (norm_indicator_le_metricSupNormOn hF))
    _ = metricSupNormOn Λ F := by rw [integral_const, probReal_univ, one_smul]

end SubsetHolderIntegrability

/-! ### Roof Potentials, Pushforward Flow Measures, and Bowen Markov Suspension Codings -/

section RoofPotential

variable {ι M : Type*} {T : ι → ι → Prop} (roof : TwoSidedMarkovSpace T → ℝ)
  (proj : TwoSidedMarkovSpace T × ℝ → M)

/-- Roof-integrated observable `w ↦ ∫ s in 0..roof w, F (proj (w, s))` induced by a roof function
`roof` and coding projection `proj`. -/
@[expose] noncomputable def roofPotential (F : M → ℝ) (w : TwoSidedMarkovSpace T) : ℝ :=
  ∫ s in (0 : ℝ)..roof w, F (proj (w, s))

/-- The roof potential of the zero observable vanishes identically. -/
@[simp, grind =] theorem roofPotential_zero (w : TwoSidedMarkovSpace T) :
    roofPotential roof proj 0 w = 0 := by simp [roofPotential]

/-- The roof potential of a constant observable `c` equals `roof w * c`. -/
@[simp] theorem roofPotential_const (c : ℝ) (w : TwoSidedMarkovSpace T) :
    roofPotential roof proj (fun _ ↦ c) w = roof w * c := by simp [roofPotential]

/-- Additivity of `PaperLib.Dynamics.roofPotential` for interval-integrable fiber compositions. -/
theorem roofPotential_add {F G : M → ℝ} {w : TwoSidedMarkovSpace T}
    (hF : IntervalIntegrable (fun s ↦ F (proj (w, s))) volume 0 (roof w))
    (hG : IntervalIntegrable (fun s ↦ G (proj (w, s))) volume 0 (roof w)) :
    roofPotential roof proj (F + G) w =
      roofPotential roof proj F w + roofPotential roof proj G w :=
  intervalIntegral.integral_add hF hG

/-- Subtractivity of `PaperLib.Dynamics.roofPotential` for interval-integrable fiber
compositions. -/
theorem roofPotential_sub {F G : M → ℝ} {w : TwoSidedMarkovSpace T}
    (hF : IntervalIntegrable (fun s ↦ F (proj (w, s))) volume 0 (roof w))
    (hG : IntervalIntegrable (fun s ↦ G (proj (w, s))) volume 0 (roof w)) :
    roofPotential roof proj (F - G) w =
      roofPotential roof proj F w - roofPotential roof proj G w :=
  intervalIntegral.integral_sub hF hG

/-- Homogeneity of `PaperLib.Dynamics.roofPotential` under real scalar multiplication. -/
theorem roofPotential_smul (c : ℝ) (F : M → ℝ) (w : TwoSidedMarkovSpace T) :
    roofPotential roof proj (c • F) w = c * roofPotential roof proj F w := by
  simp [roofPotential, smul_eq_mul]

end RoofPotential

section PushforwardMeasure

variable {ι M : Type*} [MeasurableSpace ι] [MeasurableSpace M] {T : ι → ι → Prop}

/-- Pushforward flow measure `Measure.map proj (MeasureTheory.suspensionMeasure νHat roof)` on `M`
associated to a base measure `νHat`, roof `roof`, and coding projection `proj`. -/
@[expose] noncomputable def pushforwardFlowMeasure (roof : TwoSidedMarkovSpace T → ℝ)
    (proj : TwoSidedMarkovSpace T × ℝ → M) (νHat : Measure (TwoSidedMarkovSpace T)) : Measure M :=
  Measure.map proj (suspensionMeasure νHat roof)

/-- Evaluation of `PaperLib.Dynamics.pushforwardFlowMeasure` on measurable sets when `proj` is
measurable. -/
theorem pushforwardFlowMeasure_apply {roof : TwoSidedMarkovSpace T → ℝ}
    {proj : TwoSidedMarkovSpace T × ℝ → M} (hproj : Measurable proj)
    (νHat : Measure (TwoSidedMarkovSpace T)) {s : Set M} (hs : MeasurableSet s) :
    pushforwardFlowMeasure roof proj νHat s = suspensionMeasure νHat roof (proj ⁻¹' s) :=
  Measure.map_apply hproj hs

end PushforwardMeasure

section BowenMarkovCoding

/-- Canonical structure asserting that `(T, roof, proj)` with quantitative constants
`(τMin, τMax, ρ₀, Cπ, Lf, K)` is a Bowen Markov suspension coding of the continuous flow `g` on
`Λ ⊆ M`: primitive transition relation, nonempty two-sided shift, bounded `ρ₀`-Hölder roof,
continuous flow group axioms for `g`, continuous finite-to-one surjection from
`specialPhaseSpace roof` onto `Λ` semiconjugating the special semiflow to `g`, vertical fiber flow
compatibility, exponential contraction on the base section, and local Lipschitz control of `g`. -/
structure IsBowenMarkovCoding {ι M : Type*}
    [Fintype ι] [DecidableEq ι] [TopologicalSpace ι] [DiscreteTopology ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MetricSpace M] [MeasurableSpace M]
    (g : ℝ → M → M) (Λ : Set M) (T : ι → ι → Prop)
    (roof : TwoSidedMarkovSpace T → ℝ) (τMin τMax ρ₀ Cπ Lf : ℝ) (K : ℕ)
    (proj : TwoSidedMarkovSpace T × ℝ → M) : Prop where
  isPrimitive : (Matrix.transitionMatrix ℝ T).IsPrimitive
  nonempty : Nonempty (TwoSidedMarkovSpace T)
  τMin_pos : 0 < τMin
  τMin_le_τMax : τMin ≤ τMax
  roof_bounds : ∀ w, τMin ≤ roof w ∧ roof w ≤ τMax
  ρ₀_pos : 0 < ρ₀
  ρ₀_lt_one : ρ₀ < 1
  isTwoSidedHolder_roof : IsTwoSidedHolder ρ₀ roof
  continuous_flow : ∀ t : ℝ, Continuous (g t)
  flow_zero : ∀ x : M, g 0 x = x
  flow_add : ∀ s t : ℝ, ∀ x : M, g (s + t) x = g s (g t x)
  continuous_proj : Continuous proj
  image_specialPhaseSpace : proj '' specialPhaseSpace roof = Λ
  K_pos : 0 < K
  fiber_encard_le : ∀ y ∈ Λ, Set.encard {p : TwoSidedMarkovSpace T × ℝ |
    p ∈ specialPhaseSpace roof ∧ proj p = y} ≤ K
  semiconj_specialSemiflow : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ specialPhaseSpace roof,
    proj (specialSemiflow (twoSidedMarkovShift T) roof t p) = g t (proj p)
  proj_eq_flow : ∀ w : TwoSidedMarkovSpace T, ∀ s ∈ Set.Icc (0 : ℝ) τMax,
    proj (w, s) = g s (proj (w, 0))
  Cπ_pos : 0 < Cπ
  dist_proj_zero_le : ∀ n : ℕ, ∀ w₁ w₂ : TwoSidedMarkovSpace T, TwoSidedAgreesUpTo n w₁ w₂ →
    dist (proj (w₁, 0)) (proj (w₂, 0)) ≤ Cπ * ρ₀ ^ n
  Lf_pos : 0 < Lf
  dist_flow_le : ∀ s ∈ Set.Icc (0 : ℝ) τMax, ∀ x ∈ Λ, ∀ y ∈ Λ,
    dist (g s x) (g s y) ≤ Lf * dist x y

section CodingAPI

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MetricSpace M] [MeasurableSpace M]
  {g : ℝ → M → M} {Λ : Set M} {T : ι → ι → Prop}
  {roof : TwoSidedMarkovSpace T → ℝ} {τMin τMax ρ₀ Cπ Lf : ℝ} {K : ℕ}
  {proj : TwoSidedMarkovSpace T × ℝ → M}

lemma isBowenMarkovCoding_iff :
    IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj ↔
      (Matrix.transitionMatrix ℝ T).IsPrimitive ∧ Nonempty (TwoSidedMarkovSpace T) ∧
      0 < τMin ∧ τMin ≤ τMax ∧ (∀ w, τMin ≤ roof w ∧ roof w ≤ τMax) ∧
      0 < ρ₀ ∧ ρ₀ < 1 ∧ IsTwoSidedHolder ρ₀ roof ∧
      (∀ t : ℝ, Continuous (g t)) ∧ (∀ x : M, g 0 x = x) ∧
      (∀ s t : ℝ, ∀ x : M, g (s + t) x = g s (g t x)) ∧
      Continuous proj ∧ proj '' specialPhaseSpace roof = Λ ∧
      0 < K ∧ (∀ y ∈ Λ, encard {p : TwoSidedMarkovSpace T × ℝ |
        p ∈ specialPhaseSpace roof ∧ proj p = y} ≤ K) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ p ∈ specialPhaseSpace roof,
        proj (specialSemiflow (twoSidedMarkovShift T) roof t p) = g t (proj p)) ∧
      (∀ w : TwoSidedMarkovSpace T, ∀ s ∈ Icc (0 : ℝ) τMax, proj (w, s) = g s (proj (w, 0))) ∧
      0 < Cπ ∧ (∀ n : ℕ, ∀ w₁ w₂ : TwoSidedMarkovSpace T, TwoSidedAgreesUpTo n w₁ w₂ →
        dist (proj (w₁, 0)) (proj (w₂, 0)) ≤ Cπ * ρ₀ ^ n) ∧
      0 < Lf ∧ (∀ s ∈ Icc (0 : ℝ) τMax, ∀ x ∈ Λ, ∀ y ∈ Λ, dist (g s x) (g s y) ≤ Lf * dist x y) :=
  ⟨fun h ↦ ⟨h.isPrimitive, h.nonempty, h.τMin_pos, h.τMin_le_τMax, h.roof_bounds,
      h.ρ₀_pos, h.ρ₀_lt_one, h.isTwoSidedHolder_roof, h.continuous_flow, h.flow_zero,
      h.flow_add, h.continuous_proj, h.image_specialPhaseSpace, h.K_pos, h.fiber_encard_le,
      h.semiconj_specialSemiflow, h.proj_eq_flow, h.Cπ_pos, h.dist_proj_zero_le, h.Lf_pos,
      h.dist_flow_le⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
        h20, h21⟩⟩

private lemma borelSpace_of_discrete {α : Type*} [Finite α] [TopologicalSpace α]
    [DiscreteTopology α] [MeasurableSpace α] [MeasurableSingletonClass α] : BorelSpace α :=
  ⟨(eq_top_iff.mpr fun s _ ↦ (Set.toFinite s).measurableSet).trans borel_eq_top_of_discrete.symm⟩

private lemma measurePreserving_of_leftInverse {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → X} (hf : MeasurePreserving f μ μ) (hg : Measurable g)
    (hinv : Function.LeftInverse g f) :
    MeasurePreserving g μ μ := by
  refine ⟨hg, ?_⟩
  calc Measure.map g μ = Measure.map g (Measure.map f μ) := by rw [hf.map_eq]
    _ = Measure.map (g ∘ f) μ := Measure.map_map hg hf.measurable
    _ = Measure.map id μ := by rw [hinv.comp_eq_id]
    _ = μ := Measure.map_id

section CodingProjections

variable (h : IsBowenMarkovCoding g Λ T roof τMin τMax ρ₀ Cπ Lf K proj)
include h

lemma IsBowenMarkovCoding.τMax_pos : 0 < τMax := lt_of_lt_of_le h.τMin_pos h.τMin_le_τMax

lemma IsBowenMarkovCoding.roof_pos (w : TwoSidedMarkovSpace T) : 0 < roof w :=
  lt_of_lt_of_le h.τMin_pos (h.roof_bounds w).1

lemma IsBowenMarkovCoding.roof_nonneg (w : TwoSidedMarkovSpace T) : 0 ≤ roof w := (h.roof_pos w).le

lemma IsBowenMarkovCoding.measurable_proj [BorelSpace M] : Measurable proj := by
  have : BorelSpace ι := borelSpace_of_discrete
  exact h.continuous_proj.measurable

lemma IsBowenMarkovCoding.zero_mem_specialPhaseSpace (w : TwoSidedMarkovSpace T) :
    (w, (0 : ℝ)) ∈ specialPhaseSpace roof := ⟨le_rfl, h.roof_pos w⟩

lemma IsBowenMarkovCoding.proj_zero_mem (w : TwoSidedMarkovSpace T) : proj (w, 0) ∈ Λ := by
  rw [← h.image_specialPhaseSpace]; exact ⟨(w, 0), h.zero_mem_specialPhaseSpace w, rfl⟩

lemma IsBowenMarkovCoding.proj_mem_of_mem_Icc (w : TwoSidedMarkovSpace T) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) τMax) : proj (w, s) ∈ Λ := by
  have hp0 := h.zero_mem_specialPhaseSpace w
  rw [h.proj_eq_flow w s hs, ← h.semiconj_specialSemiflow s hs.1 (w, 0) hp0,
    ← h.image_specialPhaseSpace]
  exact ⟨_, specialSemiflow_mem_specialPhaseSpace (twoSidedMarkovShift T) h.τMin_pos
    (fun y ↦ (h.roof_bounds y).1) hs.1 hp0, rfl⟩

lemma IsBowenMarkovCoding.measurable_roof : Measurable roof :=
  h.isTwoSidedHolder_roof.measurable h.ρ₀_lt_one

lemma IsBowenMarkovCoding.integrable_roof
    (νHat : Measure (TwoSidedMarkovSpace T)) [IsFiniteMeasure νHat] : Integrable roof νHat :=
  h.isTwoSidedHolder_roof.integrable h.ρ₀_lt_one νHat

/-- For any probability measure `νHat` on `TwoSidedMarkovSpace T`, the roof expectation lies in
`[τMin, τMax]`. -/
theorem IsBowenMarkovCoding.integral_roof_bounds
    (νHat : Measure (TwoSidedMarkovSpace T)) [IsProbabilityMeasure νHat] :
    τMin ≤ ∫ w, roof w ∂νHat ∧ ∫ w, roof w ∂νHat ≤ τMax := by
  refine ⟨?_, ?_⟩
  · simpa using integral_mono (integrable_const τMin) (h.integrable_roof νHat)
      fun w ↦ (h.roof_bounds w).1
  · simpa using integral_mono (h.integrable_roof νHat) (integrable_const τMax)
      fun w ↦ (h.roof_bounds w).2

lemma IsBowenMarkovCoding.integral_roof_pos
    (νHat : Measure (TwoSidedMarkovSpace T)) [IsProbabilityMeasure νHat] :
    0 < ∫ w, roof w ∂νHat := lt_of_lt_of_le h.τMin_pos (h.integral_roof_bounds νHat).1

/-- For any probability measure `νHat` on `TwoSidedMarkovSpace T`, the pushforward flow measure
`pushforwardFlowMeasure roof proj νHat` is a probability measure on `M`. -/
theorem IsBowenMarkovCoding.isProbabilityMeasure_pushforwardFlowMeasure [BorelSpace M]
    (νHat : Measure (TwoSidedMarkovSpace T)) [IsProbabilityMeasure νHat] :
    IsProbabilityMeasure (pushforwardFlowMeasure roof proj νHat) := by
  have : IsProbabilityMeasure (suspensionMeasure νHat roof) :=
    isProbabilityMeasure_suspensionMeasure νHat h.measurable_roof (h.integrable_roof νHat)
      (h.integral_roof_pos νHat) h.roof_nonneg
  exact ⟨by rw [pushforwardFlowMeasure_apply h.measurable_proj νHat MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- For any measurable `Λ` and base measure `νHat`, `pushforwardFlowMeasure roof proj νHat` assigns
zero measure to `Λᶜ`. -/
theorem IsBowenMarkovCoding.pushforwardFlowMeasure_compl_eq_zero [BorelSpace M]
    (hΛ : MeasurableSet Λ) (νHat : Measure (TwoSidedMarkovSpace T)) :
    pushforwardFlowMeasure roof proj νHat Λᶜ = 0 := by
  rw [pushforwardFlowMeasure_apply h.measurable_proj νHat hΛ.compl]
  have hsub : proj ⁻¹' Λᶜ ⊆ (specialPhaseSpace roof)ᶜ := fun p hp hpS ↦
    hp (h.image_specialPhaseSpace ▸ ⟨p, hpS, rfl⟩)
  refine measure_mono_null hsub ?_
  rw [suspensionMeasure_apply νHat h.measurable_roof (specialPhaseSpace roof)ᶜ,
    compl_inter_self, measure_empty, mul_zero]

/-- **Flow-Invariance of the Pushforward Measure**: for any `twoSidedMarkovShift T`-invariant
probability measure `νHat`, `pushforwardFlowMeasure roof proj νHat` is `g t`-invariant for every
`t : ℝ`. -/
theorem IsBowenMarkovCoding.measurePreserving_pushforward [BorelSpace M]
    {νHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure νHat]
    (hinv : MeasurePreserving (twoSidedMarkovShift T) νHat νHat) (t : ℝ) :
    MeasurePreserving (g t) (pushforwardFlowMeasure roof proj νHat)
      (pushforwardFlowMeasure roof proj νHat) := by
  let m := suspensionMeasure νHat roof
  have _ : IsProbabilityMeasure m :=
    isProbabilityMeasure_suspensionMeasure νHat h.measurable_roof (h.integrable_roof νHat)
      (h.integral_roof_pos νHat) h.roof_nonneg
  have hsp_full : m (specialPhaseSpace roof)ᶜ = 0 := by
    rw [suspensionMeasure_apply νHat h.measurable_roof, Set.compl_inter_self, measure_empty,
      mul_zero]
  have hmp_nonneg : ∀ s : ℝ, 0 ≤ s →
      MeasurePreserving (g s) (pushforwardFlowMeasure roof proj νHat)
        (pushforwardFlowMeasure roof proj νHat) := by
    intro s hs
    have hΦ := measurePreserving_specialSemiflow_suspensionMeasure hinv h.measurable_roof
      h.τMin_pos (fun w ↦ (h.roof_bounds w).1) hs
    refine ⟨(h.continuous_flow s).measurable, ?_⟩
    rw [pushforwardFlowMeasure, Measure.map_map (h.continuous_flow s).measurable h.measurable_proj]
    have hae : (g s ∘ proj) =ᵐ[m] (proj ∘ specialSemiflow (twoSidedMarkovShift T) roof s) :=
      (ae_iff.mpr hsp_full).mono fun p hp ↦ by
        have hpin : p ∈ specialPhaseSpace roof := by simpa using hp
        exact (h.semiconj_specialSemiflow s hs p hpin).symm
    rw [Measure.map_congr hae, ← Measure.map_map h.measurable_proj hΦ.measurable, hΦ.map_eq]
  by_cases ht : 0 ≤ t
  · exact hmp_nonneg t ht
  · refine measurePreserving_of_leftInverse (hmp_nonneg (-t) (neg_nonneg.mpr (le_of_not_ge ht)))
      (h.continuous_flow t).measurable fun x ↦ ?_
    rw [← h.flow_add t (-t) x, add_neg_cancel, h.flow_zero x]

/-- **Abramov Entropy Transfer**: for any `twoSidedMarkovShift T`-invariant probability measure
`νHat`, the Kolmogorov–Sinai entropy of the time-`1` flow on `pushforwardFlowMeasure roof proj νHat`
equals `kolmogorovSinaiEntropy (twoSidedMarkovShift T) νHat / ENNReal.ofReal (∫ w, roof w ∂νHat)`.
-/
theorem IsBowenMarkovCoding.kolmogorovSinaiEntropy_pushforward [BorelSpace M]
    {νHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure νHat]
    (hinv : MeasurePreserving (twoSidedMarkovShift T) νHat νHat) :
    kolmogorovSinaiEntropy (g 1) (pushforwardFlowMeasure roof proj νHat) =
      kolmogorovSinaiEntropy (twoSidedMarkovShift T) νHat / ENNReal.ofReal (∫ w, roof w ∂νHat) := by
  have : BorelSpace ι := borelSpace_of_discrete
  have _ : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (TwoSidedMarkovSpace T) := by
    let _ : MetricSpace (TwoSidedMarkovSpace T) := twoSidedMarkovMetricSpace T
    infer_instance
  let m := suspensionMeasure νHat roof
  have _ : IsProbabilityMeasure m :=
    isProbabilityMeasure_suspensionMeasure νHat h.measurable_roof (h.integrable_roof νHat)
      (h.integral_roof_pos νHat) h.roof_nonneg
  have hsp_meas : MeasurableSet (specialPhaseSpace roof) :=
    measurableSet_specialPhaseSpace h.measurable_roof
  have hsp_full : m (specialPhaseSpace roof)ᶜ = 0 := by
    rw [suspensionMeasure_apply νHat h.measurable_roof, Set.compl_inter_self, measure_empty,
      mul_zero]
  have _ : IsProbabilityMeasure (pushforwardFlowMeasure roof proj νHat) :=
    h.isProbabilityMeasure_pushforwardFlowMeasure νHat
  have hΦ1 := measurePreserving_specialSemiflow_suspensionMeasure hinv h.measurable_roof
    h.τMin_pos (fun w ↦ (h.roof_bounds w).1) zero_le_one
  have hproj_mp : MeasurePreserving proj m (pushforwardFlowMeasure roof proj νHat) :=
    ⟨h.measurable_proj, rfl⟩
  have hfib_all : ∀ y : M,
      {p : TwoSidedMarkovSpace T × ℝ | p ∈ specialPhaseSpace roof ∧ proj p = y}.encard ≤ K := by
    intro y
    by_cases hy : y ∈ Λ
    · exact h.fiber_encard_le y hy
    · have hempty : {p : TwoSidedMarkovSpace T × ℝ |
          p ∈ specialPhaseSpace roof ∧ proj p = y} = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hp hpy
        exact hy (h.image_specialPhaseSpace ▸ ⟨p, hp, hpy⟩)
      rw [hempty, Set.encard_empty]
      exact bot_le
  have hent_eq := kolmogorovSinaiEntropy_eq_of_finiteToOne_factor_on hsp_meas hsp_full hΦ1
    (fun _ hp ↦ specialSemiflow_mem_specialPhaseSpace (twoSidedMarkovShift T) h.τMin_pos
      (fun w ↦ (h.roof_bounds w).1) zero_le_one hp)
    (h.measurePreserving_pushforward hinv 1) hproj_mp
    (fun p hp ↦ h.semiconj_specialSemiflow 1 zero_le_one p hp)
    h.continuous_proj.continuousOn (Nat.succ_le_of_lt h.K_pos) hfib_all
  rw [← hent_eq]
  exact kolmogorovSinaiEntropy_specialSemiflow_one hinv h.measurable_roof h.τMin_pos h.roof_bounds

/-- Real-valued Abramov entropy identity: when `kolmogorovSinaiEntropy (twoSidedMarkovShift T) νHat`
is finite, the real time-`1` flow entropy equals the base shift entropy divided by
`∫ roof dνHat`. -/
theorem IsBowenMarkovCoding.kolmogorovSinaiEntropy_flow_toReal_eq [BorelSpace M]
    {νHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure νHat]
    (hinv : MeasurePreserving (twoSidedMarkovShift T) νHat νHat)
    (hfin : kolmogorovSinaiEntropy (twoSidedMarkovShift T) νHat < ⊤) :
    (kolmogorovSinaiEntropy (g 1) (pushforwardFlowMeasure roof proj νHat)).toReal =
      (kolmogorovSinaiEntropy (twoSidedMarkovShift T) νHat).toReal / ∫ w, roof w ∂νHat := by
  have hpos := h.integral_roof_pos νHat
  conv_lhs =>
    rw [h.kolmogorovSinaiEntropy_pushforward hinv, ← ENNReal.ofReal_toReal hfin.ne,
      ← ENNReal.ofReal_div_of_pos hpos,
      ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hpos.le)]

/-! ### Roof-Potential Hölder Regularity, Kac Formula, and Bowen–Abramov Free-Energy Bridge -/

/-- Interval integrability of `s ↦ F (proj (w, s))` on `[a, b] ⊆ [0, τMax]` for every
`IsMetricHolderOn α Λ F` on measurable `Λ`. -/
theorem IsBowenMarkovCoding.intervalIntegrable_proj_comp [BorelSpace M]
    (hΛ : MeasurableSet Λ) {α : ℝ} {F : M → ℝ} (hF : IsMetricHolderOn α Λ F)
    (w : TwoSidedMarkovSpace T) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) τMax)
    (hb : b ∈ Set.Icc (0 : ℝ) τMax) :
    IntervalIntegrable (fun s : ℝ ↦ F (proj (w, s))) volume a b := by
  have hind_meas : Measurable (fun s : ℝ ↦ Λ.indicator F (proj (w, s))) :=
    (measurable_indicator_of_continuousOn hΛ hF.continuousOn).comp
      (h.measurable_proj.comp (measurable_const.prodMk measurable_id))
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hint_ind : IntegrableOn (fun s : ℝ ↦ Λ.indicator F (proj (w, s))) (uIoc a b) volume :=
    Integrable.of_bound hind_meas.aestronglyMeasurable (metricSupNormOn Λ F)
      (Eventually.of_forall fun s ↦ norm_indicator_le_metricSupNormOn hF (proj (w, s)))
  rw [intervalIntegrable_iff]
  exact hint_ind.congr_fun
    (fun s hs ↦ Set.indicator_of_mem
      (h.proj_mem_of_mem_Icc w (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb) hs)) F)
    measurableSet_uIoc

private lemma IsBowenMarkovCoding.abs_intervalIntegral_proj_le {α : ℝ} {F : M → ℝ}
    (hF : IsMetricHolderOn α Λ F) (w : TwoSidedMarkovSpace T) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) τMax) (hb : b ∈ Set.Icc (0 : ℝ) τMax) :
    |∫ s in a..b, F (proj (w, s))| ≤ metricSupNormOn Λ F * |b - a| := by
  have hbound : ∀ s ∈ uIoc a b, ‖F (proj (w, s))‖ ≤ metricSupNormOn Λ F := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_metricSupNormOn hF.2.2.1
      (h.proj_mem_of_mem_Icc w (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb) hs))
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma IsBowenMarkovCoding.abs_roofPotential_le {α : ℝ} {F : M → ℝ}
    (hF : IsMetricHolderOn α Λ F) (w : TwoSidedMarkovSpace T) :
    |roofPotential roof proj F w| ≤ τMax * metricSupNormOn Λ F := by
  rw [roofPotential]
  have hrw : roof w ∈ Set.Icc (0 : ℝ) τMax := ⟨h.roof_nonneg w, (h.roof_bounds w).2⟩
  have hint_le := h.abs_intervalIntegral_proj_le hF w ⟨le_rfl, h.τMax_pos.le⟩ hrw
  rw [sub_zero, abs_of_nonneg hrw.1] at hint_le
  exact hint_le.trans
    ((mul_le_mul_of_nonneg_left hrw.2 (metricSupNormOn_nonneg Λ F)).trans_eq (mul_comm _ _))

private lemma IsBowenMarkovCoding.twoSidedVar_roofPotential_div_pow_le [BorelSpace M]
    (hΛ : MeasurableSet Λ) {α : ℝ} {F : M → ℝ} (hF : IsMetricHolderOn α Λ F) (n : ℕ) :
    twoSidedVar n (roofPotential roof proj F) / (ρ₀ ^ α) ^ n ≤
      twoSidedHolderSeminorm ρ₀ roof * metricSupNormOn Λ F +
        τMax * (Lf * Cπ) ^ α * metricHolderSeminormOn α Λ F := by
  have hrα0 : 0 < ρ₀ ^ α := Real.rpow_pos_of_pos h.ρ₀_pos α
  have hrate_le : ρ₀ ≤ ρ₀ ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge h.ρ₀_pos h.ρ₀_lt_one.le hF.2.1
  have hI0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) τMax := ⟨le_rfl, h.τMax_pos.le⟩
  have hIr : ∀ w, roof w ∈ Set.Icc (0 : ℝ) τMax := fun w ↦ ⟨h.roof_nonneg w, (h.roof_bounds w).2⟩
  rw [div_le_iff₀ (pow_pos hrα0 n)]
  refine Real.sSup_le (fun _ ⟨w₁, w₂, hagr, hr⟩ ↦ ?_) ?_
  · rw [hr]
    let m := min (roof w₁) (roof w₂)
    have hm_Icc : m ∈ Set.Icc (0 : ℝ) τMax :=
      ⟨le_min (hIr w₁).1 (hIr w₂).1, (min_le_left _ _).trans (hIr w₁).2⟩
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable_proj_comp hΛ hF w₁ hI0 hm_Icc)
      (h.intervalIntegrable_proj_comp hΛ hF w₁ hm_Icc (hIr w₁))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable_proj_comp hΛ hF w₂ hI0 hm_Icc)
      (h.intervalIntegrable_proj_comp hΛ hF w₂ hm_Icc (hIr w₂))).symm
    have hsub_int := (intervalIntegral.integral_sub
      (h.intervalIntegrable_proj_comp hΛ hF w₁ hI0 hm_Icc)
      (h.intervalIntegrable_proj_comp hΛ hF w₂ hI0 hm_Icc)).symm
    have hmain_diff : roofPotential roof proj F w₁ - roofPotential roof proj F w₂ =
        (∫ s in (0 : ℝ)..m, (F (proj (w₁, s)) - F (proj (w₂, s)))) +
          ((∫ s in m..roof w₁, F (proj (w₁, s))) - (∫ s in m..roof w₂, F (proj (w₂, s)))) := by
      rw [roofPotential, roofPotential, hsplit1, hsplit2, ← hsub_int]; ring
    have hcommon_le : |∫ s in (0 : ℝ)..m, (F (proj (w₁, s)) - F (proj (w₂, s)))| ≤
        τMax * (Lf * Cπ) ^ α * metricHolderSeminormOn α Λ F * (ρ₀ ^ α) ^ n := by
      have hpt_s : ∀ s ∈ uIoc (0 : ℝ) m,
          ‖F (proj (w₁, s)) - F (proj (w₂, s))‖ ≤
            metricHolderSeminormOn α Λ F * (Lf * Cπ) ^ α * (ρ₀ ^ α) ^ n := fun s hs ↦ by
        have hs_Icc : s ∈ Set.Icc (0 : ℝ) τMax :=
          uIoc_subset_uIcc.trans (uIcc_subset_Icc hI0 hm_Icc) hs
        have hdist : dist (proj (w₁, s)) (proj (w₂, s)) ≤ (Lf * Cπ) * ρ₀ ^ n := by
          rw [h.proj_eq_flow w₁ s hs_Icc, h.proj_eq_flow w₂ s hs_Icc]
          calc dist (g s (proj (w₁, 0))) (g s (proj (w₂, 0)))
              ≤ Lf * dist (proj (w₁, 0)) (proj (w₂, 0)) :=
                h.dist_flow_le s hs_Icc (proj (w₁, 0)) (h.proj_zero_mem w₁)
                  (proj (w₂, 0)) (h.proj_zero_mem w₂)
            _ ≤ Lf * (Cπ * ρ₀ ^ n) :=
                mul_le_mul_of_nonneg_left (h.dist_proj_zero_le n w₁ w₂ hagr) h.Lf_pos.le
            _ = (Lf * Cπ) * ρ₀ ^ n := by ring
        rw [Real.norm_eq_abs]
        have hrpow_le : dist (proj (w₁, s)) (proj (w₂, s)) ^ α ≤
            (Lf * Cπ) ^ α * (ρ₀ ^ α) ^ n := by
          calc dist (proj (w₁, s)) (proj (w₂, s)) ^ α
              ≤ ((Lf * Cπ) * ρ₀ ^ n) ^ α := Real.rpow_le_rpow dist_nonneg hdist hF.1.le
            _ = (Lf * Cπ) ^ α * (ρ₀ ^ n) ^ α :=
                Real.mul_rpow (mul_nonneg h.Lf_pos.le h.Cπ_pos.le) (pow_nonneg h.ρ₀_pos.le n)
            _ = (Lf * Cπ) ^ α * (ρ₀ ^ α) ^ n := by
                rw [← Real.rpow_natCast ρ₀ n, ← Real.rpow_mul h.ρ₀_pos.le,
                  mul_comm (n : ℝ) α, Real.rpow_mul h.ρ₀_pos.le, Real.rpow_natCast]
        exact (abs_sub_le_metricHolderSeminormOn_mul hF (h.proj_mem_of_mem_Icc w₁ hs_Icc)
          (h.proj_mem_of_mem_Icc w₂ hs_Icc)).trans ((mul_le_mul_of_nonneg_left hrpow_le
          (metricHolderSeminormOn_nonneg α Λ F)).trans_eq (by ring))
      have hlen := intervalIntegral.norm_integral_le_of_norm_le_const hpt_s
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hm_Icc.1] at hlen
      have := (Real.rpow_pos_of_pos (mul_pos h.Lf_pos h.Cπ_pos) α).le
      have := metricHolderSeminormOn_nonneg α Λ F
      exact hlen.trans ((mul_le_mul_of_nonneg_left hm_Icc.2 (by positivity)).trans_eq (by ring))
    have htail_le : |(∫ s in m..roof w₁, F (proj (w₁, s))) -
        (∫ s in m..roof w₂, F (proj (w₂, s)))| ≤
        twoSidedHolderSeminorm ρ₀ roof * metricSupNormOn Λ F * (ρ₀ ^ α) ^ n := by
      have hroof_diff : |roof w₁ - roof w₂| ≤ twoSidedHolderSeminorm ρ₀ roof * (ρ₀ ^ α) ^ n :=
        (abs_sub_le_twoSidedHolderSeminorm_mul_pow h.isTwoSidedHolder_roof hagr).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.ρ₀_pos.le hrate_le n)
            (twoSidedHolderSeminorm_nonneg h.ρ₀_pos roof))
      rcases le_total (roof w₁) (roof w₂) with hle | hle
      · rw [show m = roof w₁ from min_eq_left hle, intervalIntegral.integral_same, zero_sub,
          abs_neg]
        have hl := h.abs_intervalIntegral_proj_le hF w₂ (hIr w₁) (hIr w₂)
        rw [abs_sub_comm] at hl
        exact hl.trans
          ((mul_le_mul_of_nonneg_left hroof_diff (metricSupNormOn_nonneg Λ F)).trans_eq (by ring))
      · rw [show m = roof w₂ from min_eq_right hle, intervalIntegral.integral_same, sub_zero]
        exact (h.abs_intervalIntegral_proj_le hF w₁ (hIr w₂) (hIr w₁)).trans
          ((mul_le_mul_of_nonneg_left hroof_diff (metricSupNormOn_nonneg Λ F)).trans_eq (by ring))
    rw [hmain_diff]
    linarith [abs_add_le (∫ s in (0 : ℝ)..m, (F (proj (w₁, s)) - F (proj (w₂, s))))
      ((∫ s in m..roof w₁, F (proj (w₁, s))) - (∫ s in m..roof w₂, F (proj (w₂, s))))]
  · have := twoSidedHolderSeminorm_nonneg h.ρ₀_pos roof
    have := metricSupNormOn_nonneg Λ F; have := metricHolderSeminormOn_nonneg α Λ F
    have := h.τMax_pos; have := Real.rpow_pos_of_pos (mul_pos h.Lf_pos h.Cπ_pos) α
    positivity

/-- **Roof-Potential Symbolic Hölder Regularity**: for every `IsMetricHolderOn α Λ F` on measurable
`Λ`, the roof-integrated potential `roofPotential roof proj F` satisfies
`IsTwoSidedHolder (ρ₀ ^ α)`. -/
theorem IsBowenMarkovCoding.isTwoSidedHolder_roofPotential [BorelSpace M]
    (hΛ : MeasurableSet Λ) {α : ℝ} {F : M → ℝ} (hF : IsMetricHolderOn α Λ F) :
    IsTwoSidedHolder (ρ₀ ^ α) (roofPotential roof proj F) :=
  ⟨Real.rpow_pos_of_pos h.ρ₀_pos α,
    ⟨τMax * metricSupNormOn Λ F, fun _ ⟨w, hr⟩ ↦ by rw [← hr]; exact h.abs_roofPotential_le hF w⟩,
    ⟨_, fun _ ⟨n, hr⟩ ↦ by rw [← hr]; exact h.twoSidedVar_roofPotential_div_pow_le hΛ hF n⟩⟩

/-- **Roof-Potential Symbolic Hölder Operator Norm Bound**: for every `IsMetricHolderOn α Λ F` on
measurable `Λ`, `twoSidedHolderNorm (ρ₀ ^ α) (roofPotential roof proj F)` is bounded by an explicit
closed-form constant times `metricHolderNormOn α Λ F`. -/
theorem IsBowenMarkovCoding.twoSidedHolderNorm_roofPotential_le [BorelSpace M]
    (hΛ : MeasurableSet Λ) {α : ℝ} {F : M → ℝ} (hF : IsMetricHolderOn α Λ F) :
    twoSidedHolderNorm (ρ₀ ^ α) (roofPotential roof proj F) ≤
      (τMax + twoSidedHolderSeminorm ρ₀ roof + τMax * (Lf * Cπ) ^ α) *
        metricHolderNormOn α Λ F := by
  have hsemi_r_nn := twoSidedHolderSeminorm_nonneg h.ρ₀_pos roof
  have hsup_F_nn := metricSupNormOn_nonneg Λ F
  have hsemi_F_nn := metricHolderSeminormOn_nonneg α Λ F
  have hp_nn : 0 ≤ (Lf * Cπ) ^ α := (Real.rpow_pos_of_pos (mul_pos h.Lf_pos h.Cπ_pos) α).le
  have hsup_le : twoSidedSupNorm (roofPotential roof proj F) ≤ τMax * metricSupNormOn Λ F :=
    Real.sSup_le (fun _ ⟨w, hr⟩ ↦ by rw [← hr]; exact h.abs_roofPotential_le hF w)
      (mul_nonneg h.τMax_pos.le hsup_F_nn)
  have hsemi_le : twoSidedHolderSeminorm (ρ₀ ^ α) (roofPotential roof proj F) ≤
      twoSidedHolderSeminorm ρ₀ roof * metricSupNormOn Λ F +
        τMax * (Lf * Cπ) ^ α * metricHolderSeminormOn α Λ F :=
    Real.sSup_le
      (fun _ ⟨n, hr⟩ ↦ by rw [← hr]; exact h.twoSidedVar_roofPotential_div_pow_le hΛ hF n)
      (by have := h.τMax_pos; positivity)
  rw [twoSidedHolderNorm_def, metricHolderNormOn_def]
  linarith [mul_nonneg (mul_nonneg h.τMax_pos.le hp_nn) hsup_F_nn,
    mul_nonneg h.τMax_pos.le hsemi_F_nn, mul_nonneg hsemi_r_nn hsemi_F_nn]

/-- **Kac's Expectation Formula**: for every measurable `Λ`, `IsMetricHolderOn α Λ F`, and
probability measure `νHat` on `TwoSidedMarkovSpace T`, the expectation of `F` under
`pushforwardFlowMeasure roof proj νHat` equals `(∫ w, roofPotential roof proj F w ∂νHat) /
∫ w, roof w ∂νHat`. -/
theorem IsBowenMarkovCoding.integral_pushforwardFlowMeasure_eq_div [BorelSpace M]
    (hΛ : MeasurableSet Λ)
    (νHat : Measure (TwoSidedMarkovSpace T)) [IsProbabilityMeasure νHat]
    {α : ℝ} {F : M → ℝ} (hF : IsMetricHolderOn α Λ F) :
    ∫ x, F x ∂(pushforwardFlowMeasure roof proj νHat) =
      (∫ w, roofPotential roof proj F w ∂νHat) / ∫ w, roof w ∂νHat := by
  have hind_meas := measurable_indicator_of_continuousOn hΛ hF.continuousOn
  have hsub : specialPhaseSpace roof ⊆ Set.univ ×ˢ Set.Ico (0 : ℝ) τMax := fun p hp ↦
    ⟨Set.mem_univ p.1, hp.1, lt_of_lt_of_le hp.2 (h.roof_bounds p.1).2⟩
  have : IsFiniteMeasure ((νHat.prod volume).restrict (specialPhaseSpace roof)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hsub).trans_lt
          (by rw [Measure.prod_prod, measure_univ, one_mul]; exact measure_Ico_lt_top)⟩
  have hG_intOn : IntegrableOn (fun p ↦ Λ.indicator F (proj p)) (specialPhaseSpace roof)
      (νHat.prod volume) :=
    Integrable.of_bound (hind_meas.comp h.measurable_proj).aestronglyMeasurable
      (metricSupNormOn Λ F)
      (Eventually.of_forall fun p ↦ norm_indicator_le_metricSupNormOn hF (proj p))
  rw [integral_congr_ae (ae_eq_indicator_of_measure_compl_eq_zero
      (h.pushforwardFlowMeasure_compl_eq_zero hΛ νHat) F),
    pushforwardFlowMeasure,
    integral_map h.measurable_proj.aemeasurable hind_meas.aestronglyMeasurable,
    integral_suspensionMeasure νHat h.measurable_roof h.roof_nonneg
      (h.integrable_roof νHat) (h.integral_roof_pos νHat) hG_intOn]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  rw [roofPotential]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le (h.roof_nonneg w)] at hs
  exact Set.indicator_of_mem (h.proj_mem_of_mem_Icc w ⟨hs.1.le, hs.2.trans (h.roof_bounds w).2⟩) F

/-- **Bowen–Abramov Symbolic-to-Flow Free-Energy Bridge**: for every measurable `Λ`,
`IsMetricHolderOn α Λ ϕ`, `P : ℝ`, and shift-invariant probability measure `νHat` with finite
Kolmogorov–Sinai entropy,
`(∫ w, roof w ∂νHat) * (measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj νHat) - P) =
measureFreeEnergy (twoSidedMarkovShift T) (fun w ↦ roofPotential roof proj ϕ w - P * roof w) νHat`.
-/
theorem IsBowenMarkovCoding.bowenAbramov_freeEnergy_bridge [BorelSpace M]
    (hΛ : MeasurableSet Λ)
    {α : ℝ} {ϕ : M → ℝ} (hϕ : IsMetricHolderOn α Λ ϕ) (P : ℝ)
    {νHat : Measure (TwoSidedMarkovSpace T)} [IsProbabilityMeasure νHat]
    (hinv : MeasurePreserving (twoSidedMarkovShift T) νHat νHat)
    (hfin : kolmogorovSinaiEntropy (twoSidedMarkovShift T) νHat < ⊤) :
    (∫ w, roof w ∂νHat) *
        (measureFreeEnergy (g 1) ϕ (pushforwardFlowMeasure roof proj νHat) - P) =
      measureFreeEnergy (twoSidedMarkovShift T)
        (fun w ↦ roofPotential roof proj ϕ w - P * roof w) νHat := by
  have hrf_int : Integrable (roofPotential roof proj ϕ) νHat :=
    (h.isTwoSidedHolder_roofPotential hΛ hϕ).integrable
      (Real.rpow_lt_one h.ρ₀_pos.le h.ρ₀_lt_one hϕ.1) νHat
  have hr_ne := (h.integral_roof_pos νHat).ne'
  rw [measureFreeEnergy_def, measureFreeEnergy_def,
    h.kolmogorovSinaiEntropy_flow_toReal_eq hinv hfin,
    h.integral_pushforwardFlowMeasure_eq_div hΛ νHat hϕ,
    integral_sub hrf_int ((h.integrable_roof νHat).const_mul P), integral_const_mul]
  field_simp [hr_ne]; ring

/-- **Quantitative Flow-to-Base Expectation Transfer**: centering `F` by its expectation under the
second pushforward measure transfers flow expectation differences to symbolic base expectation
differences up to the factor `1 / τMin`. -/
theorem IsBowenMarkovCoding.abs_integral_sub_pushforward_le [BorelSpace M]
    (hΛ : MeasurableSet Λ)
    {α : ℝ} {F : M → ℝ} (hF : IsMetricHolderOn α Λ F)
    (νHat₁ νHat₂ : Measure (TwoSidedMarkovSpace T))
    [IsProbabilityMeasure νHat₁] [IsProbabilityMeasure νHat₂] :
    |∫ x, F x ∂(pushforwardFlowMeasure roof proj νHat₁) -
        ∫ x, F x ∂(pushforwardFlowMeasure roof proj νHat₂)| ≤
      (1 / τMin) *
        |∫ w, roofPotential roof proj
            (fun x ↦ F x - ∫ y, F y ∂(pushforwardFlowMeasure roof proj νHat₂)) w ∂νHat₁ -
          ∫ w, roofPotential roof proj
            (fun x ↦ F x - ∫ y, F y ∂(pushforwardFlowMeasure roof proj νHat₂)) w ∂νHat₂| := by
  let μ₁ := pushforwardFlowMeasure roof proj νHat₁; let μ₂ := pushforwardFlowMeasure roof proj νHat₂
  have : IsProbabilityMeasure μ₁ := h.isProbabilityMeasure_pushforwardFlowMeasure νHat₁
  have : IsProbabilityMeasure μ₂ := h.isProbabilityMeasure_pushforwardFlowMeasure νHat₂
  let c : ℝ := ∫ y, F y ∂μ₂; let F₀ : M → ℝ := fun x ↦ F x - c
  have hF₀ : IsMetricHolderOn α Λ F₀ := hF.sub_const c
  have hF_int₁ := integrable_of_isMetricHolderOn hΛ hF
    (h.pushforwardFlowMeasure_compl_eq_zero hΛ νHat₁)
  have hF_int₂ := integrable_of_isMetricHolderOn hΛ hF
    (h.pushforwardFlowMeasure_compl_eq_zero hΛ νHat₂)
  have hbase₂_zero : ∫ w, roofPotential roof proj F₀ w ∂νHat₂ = 0 := by
    have hkac₂ := h.integral_pushforwardFlowMeasure_eq_div hΛ νHat₂ hF₀
    have hzero : ∫ x, F₀ x ∂μ₂ = 0 := by
      rw [integral_sub hF_int₂ (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    change ∫ x, F₀ x ∂μ₂ = _ at hkac₂; rw [hzero] at hkac₂
    exact (div_eq_zero_iff.mp hkac₂.symm).resolve_right (h.integral_roof_pos νHat₂).ne'
  have hdiff : ∫ x, F x ∂μ₁ - ∫ x, F x ∂μ₂ =
      (∫ w, roofPotential roof proj F₀ w ∂νHat₁ - ∫ w, roofPotential roof proj F₀ w ∂νHat₂) /
        ∫ w, roof w ∂νHat₁ := by
    rw [hbase₂_zero, sub_zero, ← h.integral_pushforwardFlowMeasure_eq_div hΛ νHat₁ hF₀]
    change ∫ x, F x ∂μ₁ - c = ∫ x, F₀ x ∂μ₁
    rw [integral_sub hF_int₁ (integrable_const c), integral_const, probReal_univ, one_smul]
  change |∫ x, F x ∂μ₁ - ∫ x, F x ∂μ₂| ≤
    (1 / τMin) * |∫ w, roofPotential roof proj F₀ w ∂νHat₁ -
      ∫ w, roofPotential roof proj F₀ w ∂νHat₂|
  rw [hdiff, abs_div, abs_of_pos (h.integral_roof_pos νHat₁), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) h.τMin_pos (h.integral_roof_bounds νHat₁).1

end CodingProjections
end CodingAPI
end BowenMarkovCoding

/-! ### Non-Tautology Separation Witness -/

section SeparationWitness
/-- Because `SwapRel` on `Fin 2` has a non-primitive transition matrix, no roof or projection can
satisfy `IsBowenMarkovCoding` for `SwapRel` on `ℝ`. -/
theorem not_isBowenMarkovCoding_swapRel :
    ¬ IsBowenMarkovCoding (g := fun (_ : ℝ) (x : ℝ) ↦ x) Set.univ SwapRel
        (fun _ ↦ (1 : ℝ)) 1 1 (1 / 2) 1 1 1 (fun _ ↦ (0 : ℝ)) :=
  fun h ↦ not_isPrimitive_transitionMatrix_swapRel h.isPrimitive
end SeparationWitness

end PaperLib.Dynamics
