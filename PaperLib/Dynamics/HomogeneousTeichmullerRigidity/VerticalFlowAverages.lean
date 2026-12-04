module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.PeriodFormStokes
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.VerticalFlowBounds
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Normalized Flat Area Measures and Vertical Birkhoff Averages

Under standard Lean axioms, measure-theoretic infrastructure for vertical translation flows on a
compact connected
translation surface `(S₀, p₀, κ)`:

1. **Topology and compactness helpers**: second-countability, pseudometrizability, weak regularity
   of finite Borel measures, joint sequential compactness of pairs of probability measures on `S₀`,
   and support intersection with the regular locus `(Set.range p₀)ᶜ`.
2. **Normalized flat area measure** (`Dynamics.normAreaMeasure`): probability normalization of
   `areaMeasure`, invariance under unimodular deformations and marked diffeomorphisms, and weak-*
   continuity along continuous families (`Dynamics.tendsto_normAreaMeasure_of_continuousFamily`).
3. **Singularity non-concentration and invariant restrictions**
   (`Dynamics.limit_range_eq_zero_of_continuousFamily`,
   `Dynamics.isLocalVerticalFlowInvariant_restrict_ae_inv`).
4. **Continuous-time vertical Birkhoff averages** (`Dynamics.verticalAvg`): measurability,
   uniform bounds, time-shift stability, integer-floor comparison, and `L¹`-contraction
   (`Dynamics.integral_abs_verticalAvg_sub_le`).
-/

@[expose] public section

noncomputable section

open scoped Manifold Topology ENNReal
open Filter MeasureTheory Topology

namespace Dynamics

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {m : ℕ} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-! ### 1. Topology helpers, normalized area measure, and invariant restrictions -/

omit [T2Space S₀] [ConnectedSpace S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
private theorem secondCountable_surface : SecondCountableTopology S₀ :=
  ChartedSpace.secondCountable_of_sigmaCompact ℂ S₀

omit [ConnectedSpace S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Compact Hausdorff `ℂ`-manifold `S₀` is pseudometrizable. -/
theorem pseudoMetrizable_surface : TopologicalSpace.PseudoMetrizableSpace S₀ := by
  have : SecondCountableTopology S₀ := secondCountable_surface (S₀ := S₀)
  exact TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology S₀

omit [ConnectedSpace S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Every finite Borel measure on `S₀` is weakly regular. -/
theorem weaklyRegular_of_isFiniteMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (σ : Measure S₀) [IsFiniteMeasure σ] : σ.WeaklyRegular := by
  have : TopologicalSpace.PseudoMetrizableSpace S₀ := pseudoMetrizable_surface (S₀ := S₀)
  exact Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure (X := S₀) (μ := σ)

omit [ConnectedSpace S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Any pair of sequences of Borel probability measures on `S₀` admits a jointly weakly convergent
subsequence. -/
theorem seqCompact_probMeasure_pair [MeasurableSpace S₀] [BorelSpace S₀]
    (μ₁ μ₂ : ℕ → ProbabilityMeasure S₀) :
    ∃ (ν₁ ν₂ : ProbabilityMeasure S₀) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (μ₁ ∘ φ) atTop (𝓝 ν₁) ∧ Tendsto (μ₂ ∘ φ) atTop (𝓝 ν₂) := by
  have : SecondCountableTopology S₀ := secondCountable_surface (S₀ := S₀)
  have : TopologicalSpace.PseudoMetrizableSpace S₀ := pseudoMetrizable_surface (S₀ := S₀)
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure S₀) := inferInstance
  obtain ⟨⟨ν₁, ν₂⟩, _, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k ↦ (μ₁ k, μ₂ k)) (fun _ ↦ Set.mem_univ _)
  exact ⟨ν₁, ν₂, φ, hφ, (continuous_fst.tendsto _).comp hlim,
    (continuous_snd.tendsto _).comp hlim⟩

omit [T2Space S₀] [ConnectedSpace S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- Every Borel probability measure on `S₀` giving zero mass to `Set.range p₀` has a regular point
in its topological support. -/
theorem exists_mem_support_compl_range [MeasurableSpace S₀]
    (μ : Measure S₀) [IsProbabilityMeasure μ] (hsing : μ (Set.range p₀) = 0) :
    ∃ x₀ ∈ (Set.range p₀)ᶜ, x₀ ∈ μ.support := by
  have : SecondCountableTopology S₀ := secondCountable_surface (S₀ := S₀)
  by_contra hnot
  push Not at hnot
  have hsub : (Set.range p₀)ᶜ ⊆ μ.supportᶜ := fun x hx ↦ hnot x hx
  have h0 : μ (Set.range p₀)ᶜ = 0 :=
    measure_mono_null hsub Measure.measure_compl_support
  have h1 : μ Set.univ = 0 := by
    rw [← Set.union_compl_self (Set.range p₀)]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hsing, h0, add_zero])) bot_le
  exact one_ne_zero (measure_univ (μ := μ) ▸ h1)

/-- Measurable automorphism of `S₀` given by `verticalFlowTotal α s`. -/
def verticalFlowTotalEquiv [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (s : ℝ) : S₀ ≃ᵐ S₀ where
  toFun := verticalFlowTotal α s
  invFun := verticalFlowTotal α (-s)
  left_inv x := by rw [← verticalFlowTotal_add, neg_add_cancel, verticalFlowTotal_zero]
  right_inv x := by rw [← verticalFlowTotal_add, add_neg_cancel, verticalFlowTotal_zero]
  measurable_toFun :=
    (measurable_uncurry_verticalFlowTotal α).comp (measurable_const.prodMk measurable_id)
  measurable_invFun :=
    (measurable_uncurry_verticalFlowTotal α).comp (measurable_const.prodMk measurable_id)

/-- Evaluation of `verticalFlowTotalEquiv`. -/
@[simp]
theorem verticalFlowTotalEquiv_apply [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (s : ℝ) (x : S₀) :
    verticalFlowTotalEquiv α s x = verticalFlowTotal α s x := rfl

/-- Probability-normalized flat area measure `(ENNReal.ofReal (flatArea α))⁻¹ • areaMeasure α`. -/
def normAreaMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) : Measure S₀ :=
  (ENNReal.ofReal (flatArea α))⁻¹ • areaMeasure α

/-- Unfolding lemma for `normAreaMeasure`. -/
theorem normAreaMeasure_def [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    normAreaMeasure α = (ENNReal.ofReal (flatArea α))⁻¹ • areaMeasure α := rfl

/-- `normAreaMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_normAreaMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    IsProbabilityMeasure (normAreaMeasure α) := by
  constructor
  have : IsFiniteMeasure (areaMeasure α) := isFiniteMeasure_areaMeasure α
  have hpos : 0 < flatArea α := flatArea_pos α
  rw [normAreaMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_toReal (measure_ne_top (areaMeasure α) Set.univ), areaMeasure_univ]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- `normAreaMeasure α` packaged as a `ProbabilityMeasure S₀`. -/
def normAreaProbMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) : ProbabilityMeasure S₀ :=
  ⟨normAreaMeasure α, isProbabilityMeasure_normAreaMeasure α⟩

/-- Underlying measure of `normAreaProbMeasure α`. -/
@[simp]
theorem coe_normAreaProbMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    (normAreaProbMeasure α : Measure S₀) = normAreaMeasure α := rfl

/-- `normAreaMeasure α` is locally vertical-flow-invariant. -/
theorem isLocalVerticalFlowInvariant_normAreaMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    IsLocalVerticalFlowInvariant α (normAreaMeasure α) :=
  isLocalVerticalFlowInvariant_smul (isLocalVerticalFlowInvariant_areaMeasure α) _

/-- `normAreaMeasure α` gives zero measure to the marked set `Set.range p₀`. -/
@[simp]
theorem normAreaMeasure_range_eq_zero [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    normAreaMeasure α (Set.range p₀) = 0 := by
  rw [normAreaMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    areaMeasure_range_eq_zero α, mul_zero]

/-- `normAreaMeasure α` charges every nonempty open set. -/
theorem isOpenPosMeasure_normAreaMeasure [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) :
    (normAreaMeasure α).IsOpenPosMeasure := by
  have : (areaMeasure α).IsOpenPosMeasure := isOpenPosMeasure_areaMeasure α
  constructor
  intro U hUo hUne
  rw [normAreaMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (hUo.measure_ne_zero _ hUne)

/-- Unimodular linear deformation preserves `normAreaMeasure`. -/
theorem normAreaMeasure_of_linearDeform [MeasurableSpace S₀] [BorelSpace S₀]
    {α₁ α₂ : TranslationStructure S₀ p₀ κ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = 1) (hdef : α₁.IsLinearlyDeformedBy A α₂) :
    normAreaMeasure α₂ = normAreaMeasure α₁ := by
  have hpos : 0 < A.det := by rw [hdet]; exact zero_lt_one
  have hfa : flatArea α₂ = flatArea α₁ := by
    rw [flatArea_of_linearDeform hpos hdef, hdet, one_mul]
  have ham : areaMeasure α₂ = areaMeasure α₁ := by
    rw [areaMeasure_of_linearDeform hpos hdef, hdet, ENNReal.ofReal_one, one_smul]
  rw [normAreaMeasure, normAreaMeasure, hfa, ham]

/-- A marked `C^1` diffeomorphism pushes `normAreaMeasure α₁` forward to `normAreaMeasure α₂`. -/
theorem normAreaMeasure_map_diffeo [MeasurableSpace S₀] [BorelSpace S₀]
    {α₁ α₂ : TranslationStructure S₀ p₀ κ}
    (f : S₀ ≃ₘ^(1 : WithTop ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀)
    (hfω : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      α₂.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α₁.realCovector x v) :
    (normAreaMeasure α₁).map f = normAreaMeasure α₂ := by
  have hmp := measurePreserving_areaMeasure_of_diffeo f hfω
  have hfa := flatArea_eq_of_diffeo f hfω
  rw [normAreaMeasure, normAreaMeasure, Measure.map_smul, hmp.map_eq, hfa]
  exact hmp.measurable.aemeasurable

/-- Along a continuous family `β` and convergent parameters `τ k → t₀`, the normalized flat area
measures `normAreaMeasure (β (τ k))` converge weakly to `normAreaMeasure (β t₀)`. -/
theorem tendsto_normAreaMeasure_of_continuousFamily [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T]
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β)
    {τ : ℕ → T} {t₀ : T} (hτ : Tendsto τ atTop (𝓝 t₀)) :
    Tendsto (fun k ↦ normAreaProbMeasure (β (τ k))) atTop (𝓝 (normAreaProbMeasure (β t₀))) := by
  have : TopologicalSpace.PseudoMetrizableSpace S₀ := pseudoMetrizable_surface (S₀ := S₀)
  refine tendsto_of_forall_isClosed_limsup_le fun F hF ↦ ?_
  have hlim_real : Tendsto (fun k ↦ (normAreaMeasure (β (τ k)) F).toReal) atTop
      (𝓝 ((normAreaMeasure (β t₀) F).toReal)) := by
    have harea_lim : Tendsto (fun k ↦ (areaMeasure (β (τ k)) F).toReal) atTop
        (𝓝 ((areaMeasure (β t₀) F).toReal)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hev := hτ (tendsto_areaMeasure_totalVariation_of_continuousFamily hβ t₀ (half_pos hε))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hN k hk F hF.measurableSet).trans_lt (half_lt_self hε)
    have hfa_lim : Tendsto (fun k ↦ flatArea (β (τ k))) atTop (𝓝 (flatArea (β t₀))) :=
      ((continuous_flatArea_of_continuousFamily hβ).tendsto t₀).comp hτ
    have hfa_pos : 0 < flatArea (β t₀) := flatArea_pos (β t₀)
    have hreal_eq : ∀ t : T, (normAreaMeasure (β t) F).toReal =
        (flatArea (β t))⁻¹ * (areaMeasure (β t) F).toReal := fun t ↦ by
      rw [normAreaMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (flatArea_pos (β t)).le]
    simp_rw [hreal_eq]
    exact (hfa_lim.inv₀ hfa_pos.ne').mul harea_lim
  have hlim_nn : Tendsto (fun k ↦ (normAreaProbMeasure (β (τ k))) F) atTop
      (𝓝 ((normAreaProbMeasure (β t₀)) F)) := by
    have h1 := (continuous_real_toNNReal.tendsto _).comp hlim_real
    have heq : ∀ t : T, Real.toNNReal (normAreaMeasure (β t) F).toReal =
        (normAreaProbMeasure (β t)) F := fun t ↦ by
      apply NNReal.coe_injective
      have : IsProbabilityMeasure (normAreaMeasure (β t)) :=
        isProbabilityMeasure_normAreaMeasure (β t)
      rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
      rfl
    simpa only [Function.comp_def, heq] using h1
  exact hlim_nn.limsup_eq.le

/-- Any weak limit of locally vertical-flow-invariant probability measures for `β (τ k)`
(with `τ k → t₀` and zero mass on `Set.range p₀`) also gives zero mass to `Set.range p₀`. -/
theorem limit_range_eq_zero_of_continuousFamily [MeasurableSpace S₀] [BorelSpace S₀]
    {T : Type*} [TopologicalSpace T] (hp₀ : Function.Injective p₀)
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β)
    {τ : ℕ → T} {t₀ : T} (hτ : Tendsto τ atTop (𝓝 t₀))
    {ν : ℕ → ProbabilityMeasure S₀} {μLim : ProbabilityMeasure S₀}
    (hν_lim : Tendsto ν atTop (𝓝 μLim))
    (hν_inv : ∀ k, IsLocalVerticalFlowInvariant (β (τ k)) (ν k : Measure S₀))
    (hν_sing : ∀ k, (ν k : Measure S₀) (Set.range p₀) = 0) :
    (μLim : Measure S₀) (Set.range p₀) = 0 := by
  have : TopologicalSpace.PseudoMetrizableSpace S₀ := pseudoMetrizable_surface (S₀ := S₀)
  have hi_zero : ∀ i : Fin m, (μLim : Measure S₀) {p₀ i} = 0 := by
    intro i
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    obtain ⟨U_T, hU_T, ht₀U, V, hV_open, hiV, hbound⟩ :=
      exists_uniform_singularity_bound_of_continuousFamily hp₀ hβ t₀ i (NNReal.coe_pos.mpr hε)
    have hev : ∀ᶠ k in atTop, (ν k : Measure S₀) V ≤ ENNReal.ofReal (ε : ℝ) := by
      filter_upwards [hτ (hU_T.mem_nhds ht₀U)] with k hk
      simpa using hbound (τ k) hk (ν k : Measure S₀) (hν_inv k) (hν_sing k)
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν_lim hV_open
    have hle_liminf : (atTop.liminf fun k ↦ (ν k : Measure S₀) V) ≤ ENNReal.ofReal (ε : ℝ) :=
      Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦
        (hb.and hev).exists.elim fun _ h ↦ h.1.trans h.2
    calc (μLim : Measure S₀) {p₀ i}
        ≤ (μLim : Measure S₀) V := measure_mono (Set.singleton_subset_iff.mpr hiV)
      _ ≤ atTop.liminf fun k ↦ (ν k : Measure S₀) V := hliminf
      _ ≤ ENNReal.ofReal (ε : ℝ) := hle_liminf
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hrange : Set.range p₀ = ⋃ i : Fin m, {p₀ i} := by ext x; simp [eq_comm]
  rw [hrange]
  exact measure_iUnion_null hi_zero

/-- Restricting a locally vertical-flow-invariant measure with zero singularity mass to an a.e.
`verticalFlowTotal`-invariant measurable set preserves `IsLocalVerticalFlowInvariant`. -/
theorem isLocalVerticalFlowInvariant_restrict_ae_inv [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (hno : NoVerticalSaddleConnection α)
    {σ : Measure S₀} [IsFiniteMeasure σ] (hσ : IsLocalVerticalFlowInvariant α σ)
    (hsing : σ (Set.range p₀) = 0) {A : Set S₀} (hA_meas : MeasurableSet A)
    (hA_inv : ∀ s : ℝ, (verticalFlowTotal α s ⁻¹' A : Set S₀) =ᵐ[σ] A) :
    IsLocalVerticalFlowInvariant α (σ.restrict A) := by
  intro s E hE_meas hE_dom
  have hgood_null : σ (verticalGoodSet α)ᶜ = 0 :=
    measure_compl_verticalGoodSet_eq_zero_of_noSaddle hno hσ hsing
  have hmp : ∀ u : ℝ, MeasurePreserving (verticalFlowTotal α u) σ σ := fun u ↦
    measurePreserving_verticalFlowTotal_of_localFlowInvariant hσ hgood_null u
  let G : Set S₀ := verticalGoodSet α
  have hG_meas : MeasurableSet G := measurableSet_verticalGoodSet α
  have hgood_ae : ∀ᵐ y ∂σ, y ∈ G := ae_iff.mpr hgood_null
  have himg_ae : (verticalFlow α s '' E : Set S₀) =ᵐ[σ]
      (verticalFlowTotal α (-s) ⁻¹' (E ∩ G) : Set S₀) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [hgood_ae] with y hyG'
    constructor
    · rintro ⟨x, hxE, rfl⟩
      have hx_eq : verticalFlow α (-s) (verticalFlow α s x) = x :=
        verticalFlow_neg_verticalFlow α (hE_dom x hxE)
      have hxG : x ∈ G := hx_eq ▸ verticalFlow_mem_verticalGoodSet α hyG' (-s)
      simp only [Set.mem_preimage, verticalFlowTotal_of_mem α (-s) hyG', hx_eq]
      exact ⟨hxE, hxG⟩
    · rintro ⟨hxE, _⟩
      have hx_eq : verticalFlowTotal α (-s) y = verticalFlow α (-s) y :=
        verticalFlowTotal_of_mem α (-s) hyG'
      refine ⟨verticalFlow α (-s) y, hx_eq ▸ hxE, ?_⟩
      have hneg_dom : (-s, y) ∈ verticalFlowDomain α := hyG' (-s)
      simpa using verticalFlow_neg_verticalFlow α hneg_dom
  have hAE_inter : (((verticalFlow α s '' E) ∩ A : Set S₀) : Set S₀) =ᵐ[σ]
      (verticalFlowTotal α (-s) ⁻¹' ((E ∩ G) ∩ A) : Set S₀) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [Filter.eventuallyEqSet_iff.mp himg_ae,
      Filter.eventuallyEqSet_iff.mp (hA_inv (-s))] with y hy1 hy2
    simp only [Set.mem_inter_iff, Set.mem_preimage] at hy1 hy2 ⊢
    tauto
  have hEG_ae : ((E ∩ G) ∩ A : Set S₀) =ᵐ[σ] (E ∩ A : Set S₀) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [hgood_ae] with y hyG
    simp [hyG]
  rw [Measure.restrict_apply (measurableSet_image_verticalFlow α s hE_meas hE_dom),
    Measure.restrict_apply hE_meas, measure_congr hAE_inter,
    (hmp (-s)).measure_preimage ((hE_meas.inter hG_meas).inter hA_meas).nullMeasurableSet,
    measure_congr hEG_ae]

/-! ### 2. Continuous-time vertical Birkhoff averages -/

/-- Continuous-time vertical Birkhoff average of `g` along `verticalFlowTotal α` on `[0, L]`. -/
def verticalAvg (α : TranslationStructure S₀ p₀ κ) (L : ℝ) (g : S₀ → ℝ) (x : S₀) : ℝ :=
  (1 / L) * ∫ s in (0 : ℝ)..L, g (verticalFlowTotal α s x)

/-- Unfolding lemma for `verticalAvg`. -/
theorem verticalAvg_def (α : TranslationStructure S₀ p₀ κ) (L : ℝ) (g : S₀ → ℝ) (x : S₀) :
    verticalAvg α L g x = (1 / L) * ∫ s in (0 : ℝ)..L, g (verticalFlowTotal α s x) := rfl

/-- `verticalAvg α L g` is measurable whenever `g` is continuous. -/
theorem measurable_verticalAvg [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) (L : ℝ) {g : S₀ → ℝ} (hg : Continuous g) :
    Measurable (verticalAvg α L g) := by
  have hjoint : Measurable (fun p : ℝ × S₀ ↦ g (verticalFlowTotal α p.1 p.2)) :=
    hg.measurable.comp (measurable_uncurry_verticalFlowTotal α)
  have h1 : Measurable (fun x : S₀ ↦ ∫ s in Set.Ioc (0 : ℝ) L, g (verticalFlowTotal α s x)) :=
    (hjoint.stronglyMeasurable.integral_prod_left).measurable
  have h2 : Measurable (fun x : S₀ ↦ ∫ s in Set.Ioc L (0 : ℝ), g (verticalFlowTotal α s x)) :=
    (hjoint.stronglyMeasurable.integral_prod_left).measurable
  have heq : verticalAvg α L g = fun x ↦
      (1 / L) * ((∫ s in Set.Ioc (0 : ℝ) L, g (verticalFlowTotal α s x)) -
        ∫ s in Set.Ioc L (0 : ℝ), g (verticalFlowTotal α s x)) := by
    ext x; simp only [verticalAvg, intervalIntegral]
  rw [heq]
  exact measurable_const.mul (h1.sub h2)

/-- Uniform bound on `verticalAvg α L g` from a uniform bound on `g`. -/
theorem abs_verticalAvg_le (α : TranslationStructure S₀ p₀ κ) {L M : ℝ} (hL : 0 < L)
    {g : S₀ → ℝ} (hM : ∀ x, |g x| ≤ M) (x : S₀) :
    |verticalAvg α L g x| ≤ M := by
  rw [verticalAvg, abs_mul, abs_of_pos (one_div_pos.mpr hL)]
  have hint : |∫ s in (0 : ℝ)..L, g (verticalFlowTotal α s x)| ≤ M * |L - 0| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L)
        (f := fun s ↦ g (verticalFlowTotal α s x)) fun s _ ↦ hM _
  rw [sub_zero, abs_of_pos hL] at hint
  calc (1 / L) * |∫ s in (0 : ℝ)..L, g (verticalFlowTotal α s x)|
      ≤ (1 / L) * (M * L) := mul_le_mul_of_nonneg_left hint (one_div_pos.mpr hL).le
    _ = M := by field_simp [hL.ne']

/-- Boundedness and measurability of `s ↦ g (verticalFlowTotal α s x)` give interval
integrability. -/
theorem intervalIntegrable_verticalFlowTotal [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {g : S₀ → ℝ} (hg : Continuous g) (x : S₀) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ g (verticalFlowTotal α s x)) volume a b := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hmeas : Measurable (fun s : ℝ ↦ g (verticalFlowTotal α s x)) :=
    hg.measurable.comp ((measurable_uncurry_verticalFlowTotal α).comp
      (measurable_id.prodMk measurable_const))
  have hvol : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := ⟨by simp⟩
  exact intervalIntegrable_iff.mpr
    (MeasureTheory.integrable_of_le_of_le (μ := volume.restrict (Set.uIoc a b))
      (f := fun s : ℝ ↦ g (verticalFlowTotal α s x))
      (g₁ := fun _ ↦ -M) (g₂ := fun _ ↦ M) hmeas.aestronglyMeasurable
      (ae_of_all _ fun s ↦ neg_le_of_abs_le (hM _ (Set.mem_univ _)))
      (ae_of_all _ fun s ↦ le_of_abs_le (hM _ (Set.mem_univ _)))
      (integrable_const (-M)) (integrable_const M))

/-- Shifting a trajectory by vertical time `s` changes `verticalAvg α L g` by at most
`(2 * |s| / L) * M`. -/
theorem abs_verticalAvg_shift_sub_le [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {L M : ℝ} (hL : 0 < L)
    {g : S₀ → ℝ} (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) (s : ℝ) (x : S₀) :
    |verticalAvg α L g (verticalFlowTotal α s x) - verticalAvg α L g x| ≤
      (2 * |s| / L) * M := by
  have hint := fun a b ↦ intervalIntegrable_verticalFlowTotal α hg x a b
  have hshift : (∫ u in (0 : ℝ)..L, g (verticalFlowTotal α u (verticalFlowTotal α s x))) =
      ∫ u in s..(L + s), g (verticalFlowTotal α u x) := by
    have heq : (fun u : ℝ ↦ g (verticalFlowTotal α u (verticalFlowTotal α s x))) =
        fun u : ℝ ↦ g (verticalFlowTotal α (u + s) x) := by
      ext u; rw [verticalFlowTotal_add]
    rw [heq, intervalIntegral.integral_comp_add_right (fun u ↦ g (verticalFlowTotal α u x)) s,
      zero_add]
  have hdiff : (∫ u in s..(L + s), g (verticalFlowTotal α u x)) -
        (∫ u in (0 : ℝ)..L, g (verticalFlowTotal α u x)) =
      (∫ u in L..(L + s), g (verticalFlowTotal α u x)) -
        (∫ u in (0 : ℝ)..s, g (verticalFlowTotal α u x)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s (L + s))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 L) (hint L (L + s))
    linarith
  have hb1 : |∫ u in L..(L + s), g (verticalFlowTotal α u x)| ≤ M * |s| := by
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := L) (b := L + s)
        (f := fun u ↦ g (verticalFlowTotal α u x)) fun u _ ↦ hM _
  have hb2 : |∫ u in (0 : ℝ)..s, g (verticalFlowTotal α u x)| ≤ M * |s| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0)
      (b := s) (f := fun u ↦ g (verticalFlowTotal α u x)) fun u _ ↦ hM _
  rw [verticalAvg, verticalAvg, hshift, ← mul_sub, hdiff, abs_mul,
    abs_of_pos (one_div_pos.mpr hL)]
  calc (1 / L) * |(∫ u in L..(L + s), g (verticalFlowTotal α u x)) -
          ∫ u in (0 : ℝ)..s, g (verticalFlowTotal α u x)|
      ≤ (1 / L) * (|∫ u in L..(L + s), g (verticalFlowTotal α u x)| +
          |∫ u in (0 : ℝ)..s, g (verticalFlowTotal α u x)|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (one_div_pos.mpr hL).le
    _ ≤ (1 / L) * (M * |s| + M * |s|) :=
        mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (one_div_pos.mpr hL).le
    _ = (2 * |s| / L) * M := by ring

/-- Comparing `verticalAvg α L g` with its integer-floor counterpart `verticalAvg α ⌊L⌋ g`. -/
theorem abs_verticalAvg_sub_floor_le [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {L M : ℝ} (hL1 : 1 ≤ L)
    {g : S₀ → ℝ} (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) (x : S₀) :
    |verticalAvg α L g x - verticalAvg α (Nat.floor L : ℝ) g x| ≤ (2 / L) * M := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hN1 : 1 ≤ Nat.floor L := Nat.le_floor (by simpa using hL1)
  have hN : (0 : ℝ) < (Nat.floor L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hN_le : (Nat.floor L : ℝ) ≤ L := Nat.floor_le hL.le
  have hL_lt : L < (Nat.floor L : ℝ) + 1 := Nat.lt_floor_add_one L
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hint := fun a b ↦ intervalIntegrable_verticalFlowTotal α hg x a b
  have hsplit : (∫ u in (0 : ℝ)..L, g (verticalFlowTotal α u x)) =
      (∫ u in (0 : ℝ)..(Nat.floor L : ℝ), g (verticalFlowTotal α u x)) +
      (∫ u in (Nat.floor L : ℝ)..L, g (verticalFlowTotal α u x)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 (Nat.floor L : ℝ))
      (hint (Nat.floor L : ℝ) L)).symm
  have hrewrite : verticalAvg α L g x - verticalAvg α (Nat.floor L : ℝ) g x =
      (1 / L) * (∫ u in (Nat.floor L : ℝ)..L, g (verticalFlowTotal α u x)) +
      (1 / L - 1 / (Nat.floor L : ℝ)) *
        (∫ u in (0 : ℝ)..(Nat.floor L : ℝ), g (verticalFlowTotal α u x)) := by
    rw [verticalAvg, verticalAvg, hsplit]; ring
  have hb1 : |∫ u in (Nat.floor L : ℝ)..L, g (verticalFlowTotal α u x)| ≤
      M * (L - (Nat.floor L : ℝ)) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (Nat.floor L : ℝ)) (b := L)
      (f := fun u ↦ g (verticalFlowTotal α u x)) fun u _ ↦ hM _
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hN_le)] at h
  have hb2 : |∫ u in (0 : ℝ)..(Nat.floor L : ℝ), g (verticalFlowTotal α u x)| ≤
      M * (Nat.floor L : ℝ) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (Nat.floor L : ℝ))
      (f := fun u ↦ g (verticalFlowTotal α u x)) fun u _ ↦ hM _
    rwa [Real.norm_eq_abs, sub_zero, abs_of_pos hN] at h
  have hcoef :
      |1 / L - 1 / (Nat.floor L : ℝ)| = (L - (Nat.floor L : ℝ)) / (L * (Nat.floor L : ℝ)) := by
    have h1 : 1 / L - 1 / (Nat.floor L : ℝ) =
        -((L - (Nat.floor L : ℝ)) / (L * (Nat.floor L : ℝ))) := by
      field_simp [hL.ne', hN.ne']; ring
    rw [h1, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hN_le) (mul_pos hL hN).le)]
  rw [hrewrite]
  calc |(1 / L) * (∫ u in (Nat.floor L : ℝ)..L, g (verticalFlowTotal α u x)) +
          (1 / L - 1 / (Nat.floor L : ℝ)) *
            (∫ u in (0 : ℝ)..(Nat.floor L : ℝ), g (verticalFlowTotal α u x))|
      ≤ |(1 / L) * (∫ u in (Nat.floor L : ℝ)..L, g (verticalFlowTotal α u x))| +
          |(1 / L - 1 / (Nat.floor L : ℝ)) *
            (∫ u in (0 : ℝ)..(Nat.floor L : ℝ), g (verticalFlowTotal α u x))| := abs_add_le _ _
    _ = (1 / L) * |∫ u in (Nat.floor L : ℝ)..L, g (verticalFlowTotal α u x)| +
          |1 / L - 1 / (Nat.floor L : ℝ)| *
            |∫ u in (0 : ℝ)..(Nat.floor L : ℝ), g (verticalFlowTotal α u x)| := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hL)]
    _ ≤ (1 / L) * (M * (L - (Nat.floor L : ℝ))) +
          ((L - (Nat.floor L : ℝ)) / (L * (Nat.floor L : ℝ))) * (M * (Nat.floor L : ℝ)) := by
        rw [hcoef]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hb1 (one_div_pos.mpr hL).le)
          (mul_le_mul_of_nonneg_left hb2 (div_nonneg (sub_nonneg.mpr hN_le) (mul_pos hL hN).le))
    _ = (2 * (L - (Nat.floor L : ℝ)) / L) * M := by field_simp [hL.ne', hN.ne']; ring
    _ ≤ (2 / L) * M := by
        have hstep : 2 * (L - (Nat.floor L : ℝ)) / L ≤ 2 / L :=
          div_le_div_of_nonneg_right (by linarith) hL.le
        exact mul_le_mul_of_nonneg_right hstep hM0

/-- `L¹`-contraction of continuous-time vertical averages against any flow-invariant integrable
function `h`. -/
theorem integral_abs_verticalAvg_sub_le [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {σ : Measure S₀} [IsProbabilityMeasure σ]
    (hmp : ∀ s : ℝ, MeasurePreserving (verticalFlowTotal α s) σ σ)
    {L : ℝ} (hL : 0 < L) {g h : S₀ → ℝ} (hg : Continuous g) (hh : Integrable h σ)
    (hh_inv : ∀ s : ℝ, h ∘ verticalFlowTotal α s =ᵐ[σ] h) :
    (∫ x, |verticalAvg α L g x - h x| ∂σ) ≤ ∫ x, |g x - h x| ∂σ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hpt : ∀ x : S₀, |verticalAvg α L g x - h x| ≤
      (1 / L) * ∫ s in Set.Ioc (0 : ℝ) L, |g (verticalFlowTotal α s x) - h x| := by
    intro x
    have hconst : (1 / L) * ∫ _s in (0 : ℝ)..L, h x = h x := by
      simp [intervalIntegral.integral_const, hL.ne']
    have hsub : verticalAvg α L g x - h x =
        (1 / L) * ∫ s in (0 : ℝ)..L, (g (verticalFlowTotal α s x) - h x) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_verticalFlowTotal α hg x 0 L)
        intervalIntegrable_const, mul_sub, hconst, verticalAvg]
    rw [hsub, abs_mul, abs_of_pos (one_div_pos.mpr hL),
      intervalIntegral.integral_of_le hL.le]
    have hnorm := MeasureTheory.norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Ioc (0 : ℝ) L)) (fun s ↦ g (verticalFlowTotal α s x) - h x)
    simp only [Real.norm_eq_abs] at hnorm
    exact mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hL).le
  have hvol : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) L)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hprod_int : Integrable
      (Function.uncurry fun (x : S₀) (s : ℝ) ↦ |g (verticalFlowTotal α s x) - h x|)
      (σ.prod (volume.restrict (Set.Ioc (0 : ℝ) L))) := by
    have hmeas1 : AEStronglyMeasurable
        (Function.uncurry fun (x : S₀) (s : ℝ) ↦ g (verticalFlowTotal α s x))
        (σ.prod (volume.restrict (Set.Ioc (0 : ℝ) L))) :=
      (hg.measurable.comp ((measurable_uncurry_verticalFlowTotal α).comp
        measurable_swap)).aestronglyMeasurable
    have hmeas2 : AEStronglyMeasurable
        (Function.uncurry fun (x : S₀) (_s : ℝ) ↦ h x)
        (σ.prod (volume.restrict (Set.Ioc (0 : ℝ) L))) :=
      hh.aestronglyMeasurable.comp_fst
    have hbound : Integrable (fun p : S₀ × ℝ ↦ M + |h p.1|)
        (σ.prod (volume.restrict (Set.Ioc (0 : ℝ) L))) :=
      (integrable_const M).add (hh.norm.comp_fst (volume.restrict (Set.Ioc (0 : ℝ) L)))
    refine hbound.mono' (hmeas1.sub hmeas2).norm (ae_of_all _ fun ⟨x, s⟩ ↦ ?_)
    simp only [Real.norm_eq_abs, abs_abs, Function.uncurry]
    exact (abs_sub _ _).trans (add_le_add (hM _ (Set.mem_univ _)) le_rfl)
  have hint_lhs : Integrable (fun x ↦ |verticalAvg α L g x - h x|) σ := by
    have hmeas_avg : AEStronglyMeasurable (verticalAvg α L g) σ :=
      (measurable_verticalAvg α L hg).aestronglyMeasurable
    have hbound_avg : Integrable (fun x ↦ M + |h x|) σ := (integrable_const M).add hh.norm
    refine hbound_avg.mono' (hmeas_avg.sub hh.aestronglyMeasurable).norm (ae_of_all _ fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_verticalAvg_le α hL
      (fun y ↦ hM y (Set.mem_univ _)) x) le_rfl)
  have hint_rhs : Integrable
      (fun x ↦ (1 / L) * ∫ s in Set.Ioc (0 : ℝ) L, |g (verticalFlowTotal α s x) - h x|) σ :=
    (hprod_int.integral_prod_left).const_mul (1 / L)
  calc (∫ x, |verticalAvg α L g x - h x| ∂σ)
      ≤ ∫ x, (1 / L) * (∫ s in Set.Ioc (0 : ℝ) L, |g (verticalFlowTotal α s x) - h x|) ∂σ :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (1 / L) * ∫ x, (∫ s in Set.Ioc (0 : ℝ) L, |g (verticalFlowTotal α s x) - h x|) ∂σ :=
        integral_const_mul _ _
    _ = (1 / L) * ∫ s in Set.Ioc (0 : ℝ) L, (∫ x, |g (verticalFlowTotal α s x) - h x| ∂σ) := by
        rw [MeasureTheory.integral_integral_swap hprod_int]
    _ = (1 / L) * ∫ _s in Set.Ioc (0 : ℝ) L, (∫ x, |g x - h x| ∂σ) := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        have hae : (fun x ↦ |g (verticalFlowTotal α s x) - h x|) =ᵐ[σ]
            (fun x ↦ |g (verticalFlowTotal α s x) - h (verticalFlowTotal α s x)|) := by
          filter_upwards [hh_inv s] with x hx
          exact congrArg (fun r ↦ |g (verticalFlowTotal α s x) - r|) hx.symm
        rw [integral_congr_ae hae]
        exact (hmp s).integral_comp' (f := verticalFlowTotalEquiv α s) (g := fun y ↦ |g y - h y|)
    _ = ∫ x, |g x - h x| ∂σ := by
        simp [hL.le, hL.ne']

/-- The integral of `verticalAvg α L g` against a flow-invariant probability measure equals
`∫ g ∂σ`. -/
theorem integral_verticalAvg_eq [MeasurableSpace S₀] [BorelSpace S₀]
    (α : TranslationStructure S₀ p₀ κ) {σ : Measure S₀} [IsProbabilityMeasure σ]
    (hmp : ∀ s : ℝ, MeasurePreserving (verticalFlowTotal α s) σ σ)
    {L : ℝ} (hL : 0 < L) {g : S₀ → ℝ} (hg : Continuous g) :
    (∫ x, verticalAvg α L g x ∂σ) = ∫ x, g x ∂σ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hvol : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) L)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hprod_int : Integrable
      (Function.uncurry fun (x : S₀) (s : ℝ) ↦ g (verticalFlowTotal α s x))
      (σ.prod (volume.restrict (Set.Ioc (0 : ℝ) L))) :=
    (integrable_const M).mono'
      (hg.measurable.comp ((measurable_uncurry_verticalFlowTotal α).comp
        measurable_swap)).aestronglyMeasurable
      (ae_of_all _ fun ⟨x, s⟩ ↦ hM _ (Set.mem_univ _))
  calc (∫ x, verticalAvg α L g x ∂σ)
      = (1 / L) * ∫ x, (∫ s in Set.Ioc (0 : ℝ) L, g (verticalFlowTotal α s x)) ∂σ := by
        simp_rw [verticalAvg, intervalIntegral.integral_of_le hL.le]
        exact integral_const_mul _ _
    _ = (1 / L) * ∫ s in Set.Ioc (0 : ℝ) L, (∫ x, g (verticalFlowTotal α s x) ∂σ) := by
        rw [MeasureTheory.integral_integral_swap hprod_int]
    _ = (1 / L) * ∫ _s in Set.Ioc (0 : ℝ) L, (∫ x, g x ∂σ) := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        exact (hmp s).integral_comp' (f := verticalFlowTotalEquiv α s) (g := g)
    _ = ∫ x, g x ∂σ := by
        simp [hL.le, hL.ne']

end Dynamics

end
