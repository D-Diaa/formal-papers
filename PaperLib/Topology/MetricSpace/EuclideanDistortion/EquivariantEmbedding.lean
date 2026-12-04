module

public import PaperLib.Topology.MetricSpace.EuclideanDistortion.OrbitDistortion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.RepresentationTheory.Compact.Finite
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Equivariant $L^2$-Averaging Embeddings and Quotient Distortion Descent

This module develops Bochner $L^2$-space equivariant embeddings for isometric group actions and
distortion bounds under orbital quotient descent under standard Lean axioms:

1. **Bochner $L^2$ Hilbert structure and strong measurability**
   (`MeasureTheory.stronglyMeasurable_of_continuous_compact`,
   `MeasureTheory.memLp_of_continuous_compact`,
   `MeasureTheory.memLp_of_continuous_hasCompactSupport`,
   `MeasureTheory.memLp_two_of_measurable_separable`,
   `MeasureTheory.memLp_two_of_measurable_secondCountable`,
   `MeasureTheory.memLp_two_of_countable`): continuous maps on compact Borel spaces and
   compactly supported continuous maps into arbitrary real Hilbert spaces are strongly measurable
   without second-countability assumptions, and Borel-measurable maps into separable Hilbert spaces
   with square-integrable norm lie in `MeasureTheory.Lp H 2 μ`.
2. **Right-regular unitary representation on vector-valued $L^2(G, H)$**
   (`MeasureTheory.Measure.rightRegular`, `MeasureTheory.Measure.rightRegular_apply`,
   `MeasureTheory.Measure.coeFn_rightRegular`, `MeasureTheory.Measure.isUnitary_rightRegular`,
   `MeasureTheory.Measure.rightRegularToLinearIsometryEquiv`,
   `MeasureTheory.Measure.rightRegularToUnitary`,
   `MeasureTheory.Measure.continuous_rightRegular_apply`,
   `MeasureTheory.Measure.continuous_rightRegular_haarProb_apply`): for a right-invariant measure
   `μ` on a group `G`, right translation defines a unitary representation of `G` on `Lp H 2 μ`
   that is strongly continuous whenever `G` is an `R1Space` topological group and `μ` is locally
   finite and inner regular by compacts on finite-measure sets, and for finite discrete `G` and
   finite-dimensional `H` we identify `Lp H 2 (TauCeti.haarProb G)` isometrically with
   `EuclideanSpace ℝ (G × Fin (Module.finrank ℝ H))`.
3. **Symmetrization (first equivariant embedding lemma)** (`Metric.symmetrizeLp`,
   `Metric.symmetrizeLp_smul`, `Metric.hasSemimetricDistortion_symmetrizeLp`,
   `Metric.semimetricDistortion_symmetrizeLp_le`,
   `Metric.exists_equivariant_lp_semimetricDistortion_le`,
   `Metric.exists_equivariant_euclidean_semimetricDistortion_le`): averaging a map
   `φ : X → H` over a compact topological group `G` acting continuously and by isometries on `X`
   produces a `G`-equivariant embedding `ψ : X → Lp H 2 (TauCeti.haarProb G)` without increasing
   bi-Lipschitz or semimetric distortion, and when `G` and `X` are finite the image spans a
   finite-dimensional `G`-invariant Euclidean representation.
4. **Quotient distortion descent (second equivariant embedding lemma)** (`Metric.orbitMapQuotient`,
   `Metric.mul_dist_le_dist_orbitMapQuotient`, `Metric.lowerLipschitzConst_le_orbitMapQuotient`,
   `Metric.lipschitzWith_orbitMapQuotient`, `Metric.lipschitzSeminorm_orbitMapQuotient_le`,
   `Metric.lipschitzUpperConst_orbitMapQuotient_le`,
   `Metric.hasSemimetricDistortion_orbitMapQuotient`,
   `Metric.semimetricDistortion_orbitMapQuotient_le`): every `G`-equivariant map `f : X → Y`
   between isometric `G`-spaces descends to `orbitRel.Quotient G X → orbitRel.Quotient G Y` without
   decreasing `lowerLipschitzConst` or increasing `lipschitzUpperConst` or `semimetricDistortion`.
5. **Concrete positive and negative witnesses** (`Metric.symmetrizeLp_affine_units_int_real`,
   `Metric.semimetricDistortion_orbitMapQuotient_id_units_int_real`,
   `Metric.semimetricDistortion_orbitMapQuotient_zero_real`).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace MulAction NNReal Topology

universe u v w

/-! ### Strong Measurability and Bochner $L^2$ Membership -/

namespace MeasureTheory

section BochnerMeasurability

/-- A continuous map from a compact Borel space into any pseudometrizable topological space is
strongly measurable without requiring second countability of either space. -/
theorem stronglyMeasurable_of_continuous_compact {α : Type*} {β : Type*}
    [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [PseudoMetrizableSpace β] {f : α → β} (hf : Continuous f) :
    StronglyMeasurable f := by
  borelize β
  let _ : PseudoMetricSpace β := pseudoMetrizableSpacePseudoMetric β
  exact stronglyMeasurable_iff_measurable_separable.mpr
    ⟨hf.measurable, (isCompact_range hf).isSeparable⟩

/-- A continuous map from a compact Borel space into a pseudometrizable space is a.e. strongly
measurable with respect to any Borel measure. -/
theorem aestronglyMeasurable_of_continuous_compact {α : Type*} {β : Type*}
    [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [PseudoMetrizableSpace β] {μ : Measure α} {f : α → β}
    (hf : Continuous f) :
    AEStronglyMeasurable f μ :=
  (stronglyMeasurable_of_continuous_compact hf).aestronglyMeasurable

private lemma memLp_of_aestronglyMeasurable_bound {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {p : ℝ≥0∞} {f : α → E}
    (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ x : α, ‖f x‖ ≤ C) :
    MemLp f p μ := by
  change eLpNorm f p μ < ⊤
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x₀⟩⟩
  · exact (eLpNorm_mono_eNorm hf (g := fun _ : α ↦ (0 : ℝ))
      fun x ↦ hα.elim x).trans_lt (memLp_const (0 : ℝ)).eLpNorm_lt_top
  · have hC0 : 0 ≤ C := (norm_nonneg (f x₀)).trans (hC x₀)
    have hle : eLpNorm f p μ ≤ eLpNorm (fun _ : α ↦ C) p μ := by
      refine eLpNorm_mono_eNorm hf fun x ↦ ?_
      rw [← ofReal_norm, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC0]
      exact ENNReal.ofReal_le_ofReal (hC x)
    exact hle.trans_lt (memLp_const C).eLpNorm_lt_top

/-- Every continuous function on a compact Borel space with a finite measure into a seminormed
group belongs to `MemLp f p μ` for every `p : ℝ≥0∞`. -/
theorem memLp_of_continuous_compact {α : Type*} {E : Type*}
    [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [SeminormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} {f : α → E} (hf : Continuous f) :
    MemLp f p μ := by
  have hsm : AEStronglyMeasurable f μ := aestronglyMeasurable_of_continuous_compact hf
  rcases isEmpty_or_nonempty α with hα | hα
  · exact memLp_of_aestronglyMeasurable_bound hsm 0 fun x ↦ hα.elim x
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
    exact memLp_of_aestronglyMeasurable_bound hsm ‖f x₀‖ fun x ↦ hx₀ (Set.mem_univ x)

/-- Every continuous function with compact support on a Borel space equipped with a measure that is
finite on compact sets belongs to `MemLp f p μ` for every `p : ℝ≥0∞`. -/
theorem memLp_of_continuous_hasCompactSupport {α : Type*} {E : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [SeminormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} {f : α → E} (hf : Continuous f) (hsupp : HasCompactSupport f) :
    MemLp f p μ := by
  have hsm : StronglyMeasurable f := hf.stronglyMeasurable_of_hasCompactSupport hsupp
  rcases eq_empty_or_nonempty (tsupport f) with hemp | hne
  · have hf0 : f = 0 := by
      ext x
      by_contra hx
      have hmem : x ∈ tsupport f := subset_tsupport f hx
      rw [hemp] at hmem
      exact hmem
    rw [hf0]
    exact MemLp.zero
  · obtain ⟨x₀, -, hx₀⟩ := hsupp.isCompact.exists_isMaxOn hne hf.norm.continuousOn
    have hbound : ∀ x : α, ‖f x‖ ≤ ‖f x₀‖ := fun x ↦ by
      by_cases hx : x ∈ tsupport f
      · exact hx₀ hx
      · have hfx0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hfx0]
    have h_ind : (tsupport f).indicator f = f := by
      ext x
      by_cases hx : x ∈ tsupport f
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]
    have hfin : IsFiniteMeasure (μ.restrict (tsupport f)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hsupp.isCompact.measure_lt_top⟩
    have hmem_res : MemLp f p (μ.restrict (tsupport f)) :=
      memLp_of_aestronglyMeasurable_bound hsm.aestronglyMeasurable.restrict ‖f x₀‖ hbound
    change eLpNorm f p μ < ⊤
    rw [← h_ind, eLpNorm_indicator_eq_eLpNorm_restrict
      (isClosed_tsupport f).measurableSet.nullMeasurableSet]
    exact hmem_res.eLpNorm_lt_top

/-- Every Borel-measurable function with separable range and square-integrable squared norm belongs
to `MemLp f 2 μ`. -/
theorem memLp_two_of_measurable_separable {α : Type*} {E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf_meas : @Measurable α E _ (borel E) f)
    (hf_sep : IsSeparable (Set.range f))
    (hf_int : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    MemLp f 2 μ := by
  have hsm : StronglyMeasurable f := by
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    exact stronglyMeasurable_iff_measurable_separable.mpr ⟨hf_meas, hf_sep⟩
  exact (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).mpr hf_int

/-- Every Borel-measurable function into a second-countable normed group with square-integrable
squared norm belongs to `MemLp f 2 μ`. -/
theorem memLp_two_of_measurable_secondCountable {α : Type*} {E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [SecondCountableTopology E] {μ : Measure α}
    {f : α → E} (hf_meas : @Measurable α E _ (borel E) f)
    (hf_int : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    MemLp f 2 μ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  exact (memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable).mpr hf_int

/-- Over a countable discrete measurable space, any function with square-integrable squared norm
belongs to `MemLp f 2 μ`. -/
theorem memLp_two_of_countable {α : Type*} {E : Type*}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf_int : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm AEStronglyMeasurable.of_discrete).mpr hf_int

end BochnerMeasurability

/-! ### Right-Regular Representation on Vector-Valued $L^2(G, H)$ -/

namespace Measure

section RightRegular

variable {G 𝕜 E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [NormedRing 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  (μ : Measure G) [μ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]

variable (𝕜 E) in
/-- The **right-regular representation** of a group `G` on `Lp E p μ` for a right-invariant
measure `μ`, acting by `(rightRegular μ 𝕜 E p g f) h = f (h * g)`. -/
@[expose]
noncomputable def rightRegular : ContRepresentation 𝕜 G (Lp E p μ) :=
  .ofMonoidHom
    { toFun g := (Lp.compMeasurePreservingₗᵢ 𝕜 (· * g)
        (measurePreserving_mul_right μ g)).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun f ↦ by
        simp only [one_apply_eq_self, LinearIsometry.coe_toContinuousLinearMap,
          Lp.compMeasurePreservingₗᵢ_apply]
        have hid : MeasurePreserving (id : G → G) μ μ := MeasurePreserving.id μ
        have hcongr : Lp.compMeasurePreserving (E := E) (p := p) (· * (1 : G))
            (measurePreserving_mul_right μ 1) f =
            Lp.compMeasurePreserving id hid f := by
          refine Lp.ext ?_
          filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_right μ 1),
            Lp.coeFn_compMeasurePreserving f hid] with x hx1 hx2
          rw [hx1, hx2]
          simp
        rw [hcongr, Lp.compMeasurePreserving_id_apply]
      map_mul' g h := ContinuousLinearMap.ext fun f ↦ by
        have hfun : (fun x : G ↦ x * (g * h)) = (fun x : G ↦ x * h) ∘ (fun x : G ↦ x * g) :=
          funext fun x ↦ (mul_assoc x g h).symm
        simp only [mul_apply_eq_comp, LinearIsometry.coe_toContinuousLinearMap,
          Lp.compMeasurePreservingₗᵢ_apply, hfun]
        exact Lp.compMeasurePreserving_comp_apply f (measurePreserving_mul_right μ h)
          (measurePreserving_mul_right μ g) }

/-- Definitional unfolding of `MeasureTheory.Measure.rightRegular` on group elements. -/
theorem rightRegular_def (g : G) :
    μ.rightRegular 𝕜 E p g =
      (Lp.compMeasurePreservingₗᵢ 𝕜 (· * g)
        (measurePreserving_mul_right μ g)).toContinuousLinearMap := rfl

/-- Evaluation of `MeasureTheory.Measure.rightRegular` in terms of
`MeasureTheory.Lp.compMeasurePreserving`. -/
@[simp]
theorem rightRegular_apply (g : G) (f : Lp E p μ) :
    μ.rightRegular 𝕜 E p g f =
      Lp.compMeasurePreserving (· * g) (measurePreserving_mul_right μ g) f := rfl

/-- Almost-everywhere pointwise formula for `MeasureTheory.Measure.rightRegular`:
`(μ.rightRegular 𝕜 E p g f) x = f (x * g)` for `μ`-almost every `x`. -/
theorem coeFn_rightRegular (g : G) (f : Lp E p μ) :
    μ.rightRegular 𝕜 E p g f =ᵐ[μ] fun x ↦ f (x * g) := by
  rw [rightRegular_apply]
  exact Lp.coeFn_compMeasurePreserving f _

/-- Right translation preserves the `Lp` norm. -/
theorem norm_rightRegular_apply (g : G) (f : Lp E p μ) :
    ‖μ.rightRegular 𝕜 E p g f‖ = ‖f‖ := by
  rw [rightRegular_apply]
  exact Lp.norm_compMeasurePreserving f _

/-- The right-regular representation on `Lp H 2 μ` into an inner product space `H` is unitary. -/
theorem isUnitary_rightRegular {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] : (μ.rightRegular 𝕜 H 2).IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  exact norm_rightRegular_apply μ 2

section UnitaryGroupHom

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The right-regular representation on `Lp H 2 μ` packaged as a group homomorphism into linear
isometry equivalences `Lp H 2 μ ≃ₗᵢ[𝕜] Lp H 2 μ`. -/
@[expose]
noncomputable def rightRegularToLinearIsometryEquiv :
    G →* (Lp H 2 μ ≃ₗᵢ[𝕜] Lp H 2 μ) where
  toFun g := (isUnitary_rightRegular μ).toLinearIsometryEquiv g
  map_one' := by ext f; simp
  map_mul' g₁ g₂ := by ext f; simp

/-- Definitional unfolding of `MeasureTheory.Measure.rightRegularToLinearIsometryEquiv`. -/
theorem rightRegularToLinearIsometryEquiv_def :
    (μ.rightRegularToLinearIsometryEquiv (𝕜 := 𝕜) (H := H) :
        G → (Lp H 2 μ ≃ₗᵢ[𝕜] Lp H 2 μ)) =
      (isUnitary_rightRegular μ).toLinearIsometryEquiv := rfl

@[simp]
theorem rightRegularToLinearIsometryEquiv_apply (g : G) (f : Lp H 2 μ) :
    μ.rightRegularToLinearIsometryEquiv (𝕜 := 𝕜) (H := H) g f =
      μ.rightRegular 𝕜 H 2 g f := by
  simp [rightRegularToLinearIsometryEquiv]

/-- The right-regular representation on `Lp H 2 μ` packaged as a group homomorphism into
`unitary (Lp H 2 μ →L[𝕜] Lp H 2 μ)`. -/
@[expose]
noncomputable def rightRegularToUnitary [CompleteSpace H] :
    G →* unitary (Lp H 2 μ →L[𝕜] Lp H 2 μ) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    (μ.rightRegularToLinearIsometryEquiv (𝕜 := 𝕜) (H := H))

/-- Definitional unfolding of `MeasureTheory.Measure.rightRegularToUnitary`. -/
theorem rightRegularToUnitary_def [CompleteSpace H] :
    (μ.rightRegularToUnitary (𝕜 := 𝕜) (H := H) :
        G → unitary (Lp H 2 μ →L[𝕜] Lp H 2 μ)) =
      Unitary.linearIsometryEquiv.symm ∘
        μ.rightRegularToLinearIsometryEquiv (𝕜 := 𝕜) (H := H) := rfl

@[simp]
theorem rightRegularToUnitary_apply [CompleteSpace H] (g : G) (f : Lp H 2 μ) :
    (μ.rightRegularToUnitary (𝕜 := 𝕜) (H := H) g : Lp H 2 μ →L[𝕜] Lp H 2 μ) f =
      μ.rightRegular 𝕜 H 2 g f := by
  simp [rightRegularToUnitary, Unitary.linearIsometryEquiv]

end UnitaryGroupHom

/-- Strong continuity of the right-regular representation: for `1 ≤ p < ∞`, `R1Space G`, Borel
σ-algebra, and a locally finite inner-regular-by-compacts measure `μ`, every orbit `g ↦ ρ(g) f`
is continuous. -/
theorem continuous_rightRegular_apply [TopologicalSpace G] [IsTopologicalGroup G] [R1Space G]
    [BorelSpace G] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    (hp : p ≠ ∞) (f : Lp E p μ) :
    Continuous fun g : G ↦ μ.rightRegular 𝕜 E p g f := by
  have hg : Continuous fun g : G ↦ ContinuousMap.mulRight (X := G) g :=
    (ContinuousMap.curry
      ⟨fun q : G × G ↦ q.2 * q.1, continuous_snd.mul continuous_fst⟩).continuous
  simp only [rightRegular_apply]
  exact continuous_const.compMeasurePreservingLp hg _ hp

end RightRegular

/-- Strong continuity of the right-regular representation on `Lp E p (TauCeti.haarProb G)` for a
compact topological group `G`. -/
theorem continuous_rightRegular_haarProb_apply {G 𝕜 E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp E p (TauCeti.haarProb G)) :
    Continuous fun g : G ↦ (TauCeti.haarProb G).rightRegular 𝕜 E p g f :=
  continuous_rightRegular_apply (TauCeti.haarProb G) p hp f

end Measure

/-! ### Finite-Group Identification with Finite-Dimensional Euclidean Space -/

section FiniteHaarLp

/-- Isometric linear equivalence between `Lp H 2 (TauCeti.haarProb G)` and
`EuclideanSpace ℝ (G × Fin (Module.finrank ℝ H))` for a finite discrete group `G` and
finite-dimensional real Hilbert space `H`. -/
@[expose]
noncomputable def lpHaarProbEquivEuclidean
    (G : Type*) [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    Lp H 2 (TauCeti.haarProb G) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (G × Fin (Module.finrank ℝ H)) := by
  let b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H := stdOrthonormalBasis ℝ H
  have hcard_pos : (0 : ℝ) < (Nat.card G : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := (Nat.card G : ℝ) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hcard_pos _
  have hc_sq : c ^ 2 = (Nat.card G : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcard_pos.le]
    norm_num
    exact Real.rpow_neg_one _
  let toE : Lp H 2 (TauCeti.haarProb G) →ₗ[ℝ]
      EuclideanSpace ℝ (G × Fin (Module.finrank ℝ H)) :=
    { toFun := fun f ↦ WithLp.toLp 2 fun p ↦ c * (b.repr (f p.1)).ofLp p.2
      map_add' := fun f g ↦ by
        ext ⟨x, i⟩
        have hfg : ⇑(f + g) = ⇑f + ⇑g :=
          TauCeti.eq_of_ae_eq_haarProb G (Lp.coeFn_add f g)
        change c * (b.repr (⇑(f + g) x)).ofLp i =
          c * (b.repr (f x)).ofLp i + c * (b.repr (g x)).ofLp i
        rw [hfg, Pi.add_apply, map_add, PiLp.add_apply]
        ring
      map_smul' := fun r f ↦ by
        ext ⟨x, i⟩
        have hrf : ⇑(r • f) = r • ⇑f :=
          TauCeti.eq_of_ae_eq_haarProb G (Lp.coeFn_smul r f)
        change c * (b.repr (⇑(r • f) x)).ofLp i = r * (c * (b.repr (f x)).ofLp i)
        rw [hrf, Pi.smul_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
        ring }
  refine LinearIsometryEquiv.ofSurjective
    { toLinearMap := toE
      norm_map' := fun f ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        simp only [toE, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
        have hsum : (∑ x : G, ∑ i : Fin (Module.finrank ℝ H),
            (c * (b.repr (f x)).ofLp i) ^ 2) =
            c ^ 2 * ∑ x : G, ‖f x‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hfx : ∑ i : Fin (Module.finrank ℝ H), ((b.repr (f x)).ofLp i) ^ 2 = ‖f x‖ ^ 2 := by
            rw [← EuclideanSpace.real_norm_sq_eq, b.repr.norm_map]
          rw [← hfx, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hsum, hc_sq, ← real_inner_self_eq_norm_sq, L2.inner_def,
          ← TauCeti.integral_haarProb_eq_inv_mul_sum (𝕜 := ℝ) G fun x ↦ ‖f x‖ ^ 2]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp only [real_inner_self_eq_norm_sq]) }
    fun y ↦ ?_
  let g : G → H := fun x ↦ b.repr.symm (WithLp.toLp 2 fun i ↦ c⁻¹ * y (x, i))
  have hg_mem : MemLp g 2 (TauCeti.haarProb G) := memLp_two_of_countable Integrable.of_finite
  refine ⟨hg_mem.toLp g, ?_⟩
  ext ⟨x, i⟩
  have hg : ⇑(hg_mem.toLp g) = g :=
    TauCeti.eq_of_ae_eq_haarProb G (MemLp.coeFn_toLp hg_mem)
  change c * (b.repr (⇑(hg_mem.toLp g) x)).ofLp i = y (x, i)
  rw [hg]
  simp [g, hc_pos.ne']

/-- Finite-dimensionality of `Lp H 2 (TauCeti.haarProb G)` for a finite discrete group `G` and
finite-dimensional real Hilbert space `H`. -/
theorem finiteDimensional_lp_haarProb
    (G : Type*) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    FiniteDimensional ℝ (Lp H 2 (TauCeti.haarProb G)) := by
  have _ : Fintype G := Fintype.ofFinite G
  exact Module.Finite.equiv (lpHaarProbEquivEuclidean G H).symm.toLinearEquiv

end FiniteHaarLp

end MeasureTheory

/-! ### Symmetrization Lemma (First Equivariant Embedding Lemma) -/

namespace Metric

section EnforcingSymmetry

variable {G X H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (G) in
/-- Averaged orbit embedding `ψ : X → Lp H 2 (TauCeti.haarProb G)` sending `x` to the $L^2$
class of `g ↦ φ (g • x)` for a continuous map `φ : X → H`. -/
@[expose]
noncomputable def symmetrizeLp (φ : X → H) (hφ : Continuous φ) (x : X) :
    Lp H 2 (TauCeti.haarProb G) :=
  (memLp_of_continuous_compact (hφ.comp (continuous_id.smul continuous_const))).toLp
    fun g ↦ φ (g • x)

omit [IsIsometricSMul G X] [InnerProductSpace ℝ H] in
/-- Definitional unfolding of `Metric.symmetrizeLp`. -/
theorem symmetrizeLp_def (φ : X → H) (hφ : Continuous φ) (x : X) :
    symmetrizeLp G φ hφ x =
      (memLp_of_continuous_compact (hφ.comp (continuous_id.smul continuous_const))).toLp
        fun g ↦ φ (g • x) := rfl

omit [IsIsometricSMul G X] [InnerProductSpace ℝ H] in
/-- Almost-everywhere evaluation of `Metric.symmetrizeLp`: for each `x : X`,
`symmetrizeLp G φ hφ x g = φ (g • x)` for Haar-a.e. `g : G`. -/
theorem coeFn_symmetrizeLp (φ : X → H) (hφ : Continuous φ) (x : X) :
    symmetrizeLp G φ hφ x =ᵐ[TauCeti.haarProb G] fun g ↦ φ (g • x) :=
  MemLp.coeFn_toLp _

omit [IsIsometricSMul G X] in
/-- `Metric.symmetrizeLp` is `G`-equivariant with respect to the right-regular representation
`MeasureTheory.Measure.rightRegular` on `Lp H 2 (TauCeti.haarProb G)`. -/
@[simp]
theorem symmetrizeLp_smul (φ : X → H) (hφ : Continuous φ) (g : G) (x : X) :
    symmetrizeLp G φ hφ (g • x) =
      (TauCeti.haarProb G).rightRegular ℝ H 2 g (symmetrizeLp G φ hφ x) := by
  refine Lp.ext ?_
  have h1 : symmetrizeLp G φ hφ (g • x) =ᵐ[TauCeti.haarProb G] fun h ↦ φ (h • (g • x)) :=
    coeFn_symmetrizeLp φ hφ (g • x)
  have h2 : (TauCeti.haarProb G).rightRegular ℝ H 2 g (symmetrizeLp G φ hφ x) =ᵐ[TauCeti.haarProb G]
      fun h ↦ (symmetrizeLp G φ hφ x) (h * g) :=
    Measure.coeFn_rightRegular (TauCeti.haarProb G) 2 g (symmetrizeLp G φ hφ x)
  have h3 : (fun h ↦ (symmetrizeLp G φ hφ x) (h * g)) =ᵐ[TauCeti.haarProb G]
      fun h ↦ φ ((h * g) • x) :=
    (measurePreserving_mul_right (TauCeti.haarProb G) g).quasiMeasurePreserving.ae_eq_comp
      (coeFn_symmetrizeLp φ hφ x)
  filter_upwards [h1, h2, h3] with h hh1 hh2 hh3
  rw [hh1, hh2, hh3, mul_smul]

omit [IsIsometricSMul G X] in
/-- Exact $L^2$-distance formula for `Metric.symmetrizeLp`:
`dist (symmetrizeLp G φ hφ x) (symmetrizeLp G φ hφ y) ^ 2` equals the Haar integral of
`dist (φ (h • x)) (φ (h • y)) ^ 2`. -/
theorem dist_symmetrizeLp_sq_eq_integral (φ : X → H) (hφ : Continuous φ) (x y : X) :
    dist (symmetrizeLp G φ hφ x) (symmetrizeLp G φ hφ y) ^ 2 =
      ∫ h : G, dist (φ (h • x)) (φ (h • y)) ^ 2 ∂TauCeti.haarProb G := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  have hsub := Lp.coeFn_sub (symmetrizeLp G φ hφ x) (symmetrizeLp G φ hφ y)
  filter_upwards [hsub, coeFn_symmetrizeLp φ hφ x, coeFn_symmetrizeLp φ hφ y]
    with h hhsub hhx hhy
  rw [real_inner_self_eq_norm_sq, hhsub, Pi.sub_apply, hhx, hhy, dist_eq_norm]

/-- `Metric.symmetrizeLp` preserves any global lower Lipschitz bound
`a * dist x y ≤ dist (φ x) (φ y)` (`0 ≤ a`). -/
theorem mul_dist_le_dist_symmetrizeLp (φ : X → H) (hφ : Continuous φ) {a : ℝ} (ha : 0 ≤ a)
    (hlower : ∀ x y : X, a * dist x y ≤ dist (φ x) (φ y)) (x y : X) :
    a * dist x y ≤ dist (symmetrizeLp G φ hφ x) (symmetrizeLp G φ hφ y) := by
  refine (sq_le_sq₀ (mul_nonneg ha dist_nonneg) dist_nonneg).mp ?_
  rw [dist_symmetrizeLp_sq_eq_integral φ hφ x y]
  have hint : Integrable (fun h : G ↦ dist (φ (h • x)) (φ (h • y)) ^ 2) (TauCeti.haarProb G) := by
    have hcont : Continuous fun h : G ↦ dist (φ (h • x)) (φ (h • y)) ^ 2 :=
      ((hφ.comp (continuous_id.smul continuous_const)).dist
        (hφ.comp (continuous_id.smul continuous_const))).pow 2
    exact (memLp_of_continuous_compact hcont).integrable le_rfl
  have hle : ∀ h : G, (a * dist x y) ^ 2 ≤ dist (φ (h • x)) (φ (h • y)) ^ 2 := fun h ↦ by
    refine (sq_le_sq₀ (mul_nonneg ha dist_nonneg) dist_nonneg).mpr ?_
    simpa only [dist_smul] using hlower (h • x) (h • y)
  calc (a * dist x y) ^ 2
      = ∫ _ : G, (a * dist x y) ^ 2 ∂TauCeti.haarProb G := by simp
    _ ≤ ∫ h : G, dist (φ (h • x)) (φ (h • y)) ^ 2 ∂TauCeti.haarProb G :=
        integral_mono (integrable_const _) hint hle

/-- `Metric.symmetrizeLp` preserves any global upper Lipschitz bound
`dist (φ x) (φ y) ≤ b * dist x y` (`0 ≤ b`). -/
theorem dist_symmetrizeLp_le_mul (φ : X → H) (hφ : Continuous φ) {b : ℝ} (hb : 0 ≤ b)
    (hupper : ∀ x y : X, dist (φ x) (φ y) ≤ b * dist x y) (x y : X) :
    dist (symmetrizeLp G φ hφ x) (symmetrizeLp G φ hφ y) ≤ b * dist x y := by
  refine (sq_le_sq₀ dist_nonneg (mul_nonneg hb dist_nonneg)).mp ?_
  rw [dist_symmetrizeLp_sq_eq_integral φ hφ x y]
  have hint : Integrable (fun h : G ↦ dist (φ (h • x)) (φ (h • y)) ^ 2) (TauCeti.haarProb G) := by
    have hcont : Continuous fun h : G ↦ dist (φ (h • x)) (φ (h • y)) ^ 2 :=
      ((hφ.comp (continuous_id.smul continuous_const)).dist
        (hφ.comp (continuous_id.smul continuous_const))).pow 2
    exact (memLp_of_continuous_compact hcont).integrable le_rfl
  have hle : ∀ h : G, dist (φ (h • x)) (φ (h • y)) ^ 2 ≤ (b * dist x y) ^ 2 := fun h ↦ by
    refine (sq_le_sq₀ dist_nonneg (mul_nonneg hb dist_nonneg)).mpr ?_
    simpa only [dist_smul] using hupper (h • x) (h • y)
  calc ∫ h : G, dist (φ (h • x)) (φ (h • y)) ^ 2 ∂TauCeti.haarProb G
      ≤ ∫ _ : G, (b * dist x y) ^ 2 ∂TauCeti.haarProb G :=
        integral_mono hint (integrable_const _) hle
    _ = (b * dist x y) ^ 2 := by simp

/-- `Metric.symmetrizeLp` preserves `Metric.HasSemimetricDistortion` bounds. -/
theorem hasSemimetricDistortion_symmetrizeLp (φ : X → H) (hφ : Continuous φ) {C : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hdist : HasSemimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) C φ) :
    HasSemimetricDistortion (dist : X → X → ℝ)
      (dist : Lp H 2 (TauCeti.haarProb G) → Lp H 2 (TauCeti.haarProb G) → ℝ) C
      (symmetrizeLp G φ hφ) := by
  rw [hasSemimetricDistortion_iff] at hdist
  obtain ⟨s, hs, h⟩ := hdist
  refine hasSemimetricDistortion_iff.mpr ⟨s, hs, fun x y ↦ ?_⟩
  exact ⟨mul_dist_le_dist_symmetrizeLp φ hφ hs.le (fun u v ↦ (h u v).1) x y,
    dist_symmetrizeLp_le_mul φ hφ (mul_nonneg hs.le hC_nonneg) (fun u v ↦ (h u v).2) x y⟩

/-- `Metric.symmetrizeLp` does not increase semimetric distortion. -/
theorem semimetricDistortion_symmetrizeLp_le (φ : X → H) (hφ : Continuous φ) :
    semimetricDistortion (dist : X → X → ℝ)
        (dist : Lp H 2 (TauCeti.haarProb G) → Lp H 2 (TauCeti.haarProb G) → ℝ)
        (symmetrizeLp G φ hφ) ≤
      semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) φ := by
  by_cases htop : semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) φ = ⊤
  · simp [htop]
  · set C : ℝ := (semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) φ).toReal
    have hC1 : 1 ≤ C := by
      simpa only [C, ENNReal.toReal_one] using
        ENNReal.toReal_mono htop (one_le_semimetricDistortion _ _ φ)
    have hC0 : 0 ≤ C := zero_le_one.trans hC1
    have hofReal : ENNReal.ofReal C =
        semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) φ :=
      ENNReal.ofReal_toReal htop
    have hdist : HasSemimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) C φ :=
      hasSemimetricDistortion_of_semimetricDistortion_le (fun _ _ ↦ dist_nonneg)
        (fun _ _ ↦ dist_nonneg) hC1 hofReal.ge
    rw [← hofReal]
    exact semimetricDistortion_le_ofReal hC1
      (hasSemimetricDistortion_symmetrizeLp φ hφ hC0 hdist)

/-- **First equivariant embedding lemma**: given a continuous isometric action of a compact
topological group `G` on a pseudometric space `X` and any map `φ : X → H` into a real Hilbert
space `H`, there exists a map `ψ : X → Lp H 2 (TauCeti.haarProb G)` that is `G`-equivariant for the
right-regular representation and satisfies `semimetricDistortion dist dist ψ ≤ semimetricDistortion
dist dist φ`. -/
theorem exists_equivariant_lp_semimetricDistortion_le (φ : X → H) :
    ∃ ψ : X → Lp H 2 (TauCeti.haarProb G),
      (∀ (g : G) (x : X),
        ψ (g • x) = (TauCeti.haarProb G).rightRegular ℝ H 2 g (ψ x)) ∧
      semimetricDistortion (dist : X → X → ℝ)
          (dist : Lp H 2 (TauCeti.haarProb G) → Lp H 2 (TauCeti.haarProb G) → ℝ) ψ ≤
        semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) φ := by
  by_cases htop : semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) φ = ⊤
  · refine ⟨fun _ ↦ 0, fun g _ ↦ ?_, by simp [htop]⟩
    simp
  · have hdist : HasSemimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ)
        (semimetricDistortion (dist : X → X → ℝ) (dist : H → H → ℝ) φ).toReal φ :=
      hasSemimetricDistortion_toReal_semimetricDistortion
        (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_nonneg) htop
    have hcont : Continuous φ :=
      (hasSemimetricDistortion_dist_iff.mp hdist).continuous
    exact ⟨symmetrizeLp G φ hcont, fun g x ↦ symmetrizeLp_smul φ hcont g x,
      semimetricDistortion_symmetrizeLp_le φ hcont⟩

end EnforcingSymmetry

section FiniteSymmetrization

/-- Finite-dimensional equivariant embedding lemma: if a finite group `G` acts by isometries on a
finite pseudometric space `A` and `φ : A → H` maps into a real Hilbert space `H : Type v`, then
there exist `n : ℕ`, an orthogonal representation
`ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))`, and a `G`-equivariant map
`ψ : A → EuclideanSpace ℝ (Fin n)` with
`semimetricDistortion dist dist ψ ≤ semimetricDistortion dist dist φ`. -/
theorem exists_equivariant_euclidean_semimetricDistortion_le
    {G : Type*} [Group G] [Finite G] {A : Type*} [PseudoMetricSpace A] [Finite A]
    [MulAction G A] [IsIsometricSMul G A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : A → H) :
    ∃ (n : ℕ) (ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
      (ψ : A → EuclideanSpace ℝ (Fin n)),
      (∀ (g : G) (x : A), ψ (g • x) = ρ g (ψ x)) ∧
      semimetricDistortion (dist : A → A → ℝ)
          (dist : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) ψ ≤
        semimetricDistortion (dist : A → A → ℝ) (dist : H → H → ℝ) φ := by
  classical
  by_cases htop : semimetricDistortion (dist : A → A → ℝ) (dist : H → H → ℝ) φ = ⊤
  · refine ⟨0, 1, fun _ ↦ 0, fun _ _ ↦ by simp, by simp [htop]⟩
  · let _ : TopologicalSpace G := ⊥
    have _ : DiscreteTopology G := ⟨rfl⟩
    let _ : MeasurableSpace G := borel G
    have _ : BorelSpace G := ⟨rfl⟩
    have _ : CompactSpace G := Finite.compactSpace
    have _ : ContinuousSMul G A :=
      ⟨continuous_prod_of_discrete_left.mpr fun g ↦ (isometry_smul A g).continuous⟩
    have hdist : HasSemimetricDistortion (dist : A → A → ℝ) (dist : H → H → ℝ)
        (semimetricDistortion (dist : A → A → ℝ) (dist : H → H → ℝ) φ).toReal φ :=
      hasSemimetricDistortion_toReal_semimetricDistortion
        (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_nonneg) htop
    have hcont_φ : Continuous φ := (hasSemimetricDistortion_dist_iff.mp hdist).continuous
    let ψ₀ : A → Lp H 2 (TauCeti.haarProb G) := symmetrizeLp G φ hcont_φ
    let ρ₀ : G →* (Lp H 2 (TauCeti.haarProb G) ≃ₗᵢ[ℝ] Lp H 2 (TauCeti.haarProb G)) :=
      (TauCeti.haarProb G).rightRegularToLinearIsometryEquiv (𝕜 := ℝ) (H := H)
    have hψ₀_eq : ∀ (g : G) (x : A), ψ₀ (g • x) = ρ₀ g (ψ₀ x) := fun g x ↦ by
      simpa only [ψ₀, ρ₀, Measure.rightRegularToLinearIsometryEquiv_apply] using
        symmetrizeLp_smul φ hcont_φ g x
    let W : Submodule ℝ (Lp H 2 (TauCeti.haarProb G)) := Submodule.span ℝ (Set.range ψ₀)
    have _ : FiniteDimensional ℝ W :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ₀)
    have hW_inv : ∀ (g : G) (w : Lp H 2 (TauCeti.haarProb G)), w ∈ W → ρ₀ g w ∈ W := by
      intro g w hw
      refine Submodule.span_induction (p := fun u _ ↦ ρ₀ g u ∈ W) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨x, rfl⟩
        rw [← hψ₀_eq g x]
        exact Submodule.subset_span ⟨g • x, rfl⟩
      · simp
      · intro u v _ _ hu hv
        rw [map_add]
        exact W.add_mem hu hv
      · intro r u _ hu
        rw [map_smul]
        exact W.smul_mem r hu
    have hρ₀_inv : ∀ (g₁ g₂ : G) (w : Lp H 2 (TauCeti.haarProb G)),
        ρ₀ g₁ (ρ₀ g₂ w) = ρ₀ (g₁ * g₂) w := fun g₁ g₂ w ↦ by
      rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
    let ρW : G →* (W ≃ₗᵢ[ℝ] W) :=
      { toFun g :=
          { toFun := fun w ↦ ⟨ρ₀ g w.1, hW_inv g w.1 w.2⟩
            map_add' := fun u v ↦ Subtype.ext (map_add (ρ₀ g) u.1 v.1)
            map_smul' := fun r u ↦ Subtype.ext (map_smul (ρ₀ g) r u.1)
            invFun := fun w ↦ ⟨ρ₀ g⁻¹ w.1, hW_inv g⁻¹ w.1 w.2⟩
            left_inv := fun w ↦ Subtype.ext (by
              change ρ₀ g⁻¹ (ρ₀ g w.1) = w.1
              rw [hρ₀_inv, inv_mul_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq])
            right_inv := fun w ↦ Subtype.ext (by
              change ρ₀ g (ρ₀ g⁻¹ w.1) = w.1
              rw [hρ₀_inv, mul_inv_cancel, map_one, LinearIsometryEquiv.coe_one, id_eq])
            norm_map' := fun w ↦ (ρ₀ g).norm_map w.1 }
        map_one' := LinearIsometryEquiv.ext fun ⟨w, hw⟩ ↦ Subtype.ext (by
          change ρ₀ 1 w = w
          rw [map_one, LinearIsometryEquiv.coe_one, id_eq])
        map_mul' g₁ g₂ := LinearIsometryEquiv.ext fun ⟨w, hw⟩ ↦ Subtype.ext (by
          change ρ₀ (g₁ * g₂) w = ρ₀ g₁ (ρ₀ g₂ w)
          exact (hρ₀_inv g₁ g₂ w).symm) }
    let b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
    let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ W))
    let ρ : G →* (E ≃ₗᵢ[ℝ] E) :=
      { toFun g := (b.repr.symm.trans (ρW g)).trans b.repr
        map_one' := by ext v i; simp
        map_mul' g₁ g₂ := by ext v i; simp [map_mul] }
    let ψ : A → E := fun x ↦ b.repr ⟨ψ₀ x, Submodule.subset_span ⟨x, rfl⟩⟩
    refine ⟨Module.finrank ℝ W, ρ, ψ, fun g x ↦ ?_, ?_⟩
    · simp only [ψ, ρ, MonoidHom.coe_mk, OneHom.coe_mk, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.symm_apply_apply]
      congr 1
      exact Subtype.ext (hψ₀_eq g x)
    · have hdist_eq : ∀ x y : A, dist (ψ x) (ψ y) = dist (ψ₀ x) (ψ₀ y) := fun x y ↦ by
        rw [b.repr.isometry.dist_eq, Subtype.dist_eq]
      have hsem_eq : semimetricDistortion (dist : A → A → ℝ) (dist : E → E → ℝ) ψ =
          semimetricDistortion (dist : A → A → ℝ)
            (dist : Lp H 2 (TauCeti.haarProb G) → Lp H 2 (TauCeti.haarProb G) → ℝ) ψ₀ := by
        simp only [semimetricDistortion_def, hasSemimetricDistortion_def, hdist_eq]
      rw [hsem_eq]
      exact semimetricDistortion_symmetrizeLp_le φ hcont_φ

end FiniteSymmetrization

end Metric

/-! ### Quotient Descent Lemma (Second Equivariant Embedding Lemma) -/

namespace Metric

section OrbitMapQuotientDef

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- Descent of a `G`-equivariant map `f : X → Y` to the orbit quotients
`MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G Y`. -/
@[expose]
def orbitMapQuotient (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G Y :=
  orbitDescend (G := G) (fun x : X ↦ Quotient.mk (MulAction.orbitRel G Y) (f x))
    fun g x ↦ by
      rw [hf g x]
      exact Quotient.sound (s := MulAction.orbitRel G Y) ⟨g, rfl⟩

/-- Definitional unfolding of `Metric.orbitMapQuotient`. -/
theorem orbitMapQuotient_def (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    orbitMapQuotient f hf =
      orbitDescend (G := G) (fun x : X ↦ Quotient.mk (MulAction.orbitRel G Y) (f x))
        (fun g x ↦ by
          rw [hf g x]
          exact Quotient.sound (s := MulAction.orbitRel G Y) ⟨g, rfl⟩) := rfl

/-- Evaluation of `Metric.orbitMapQuotient` on an orbit class `[x]`. -/
@[simp]
theorem orbitMapQuotient_mk (f : X → Y) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) :
    orbitMapQuotient f hf (Quotient.mk (MulAction.orbitRel G X) x) =
      Quotient.mk (MulAction.orbitRel G Y) (f x) := rfl

end OrbitMapQuotientDef

section QuotientDescent

variable {G X Y : Type*} [Group G] [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MulAction G X] [MulAction G Y] [IsIsometricSMul G X] [IsIsometricSMul G Y]

open scoped MulAction

/-- Lower Lipschitz bounds pass from an equivariant map `f : X → Y` to `orbitMapQuotient f hf`
(under `PaperLib.MulAction.orbitRelQuotientPseudoMetricSpace`). -/
theorem mul_dist_le_dist_orbitMapQuotient {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) {a : ℝ}
    (ha : ∀ x₁ x₂ : X, a * dist x₁ x₂ ≤ dist (f x₁) (f x₂))
    (q₁ q₂ : MulAction.orbitRel.Quotient G X) :
    a * dist q₁ q₂ ≤ dist (orbitMapQuotient f hf q₁) (orbitMapQuotient f hf q₂) := by
  refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ ?_
  rw [orbitMapQuotient_mk, orbitMapQuotient_mk]
  change a * PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G X) x₁)
        (Quotient.mk (MulAction.orbitRel G X) x₂) ≤
      PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
        (Quotient.mk (MulAction.orbitRel G Y) (f x₂))
  rcases le_or_gt a 0 with ha0 | hapos
  · exact (mul_nonpos_of_nonpos_of_nonneg ha0 (PaperLib.MulAction.orbitDist_nonneg _ _)).trans
      (PaperLib.MulAction.orbitDist_nonneg _ _)
  · rw [PaperLib.MulAction.orbitDist_mk]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    calc a * PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G X) x₁)
          (Quotient.mk (MulAction.orbitRel G X) x₂)
        ≤ a * dist (g • x₁) x₂ :=
          mul_le_mul_of_nonneg_left
            (PaperLib.MulAction.orbitDist_mk_le_dist_smul g x₁ x₂) hapos.le
      _ ≤ dist (f (g • x₁)) (f x₂) := ha (g • x₁) x₂
      _ = dist (g • f x₁) (f x₂) := by rw [hf g x₁]

/-- When `MulAction.orbitRel.Quotient G X` contains a pair of points at positive orbital distance,
optimal lower Lipschitz constants satisfy
`lowerLipschitzConst f ≤ lowerLipschitzConst (orbitMapQuotient f hf)`. -/
theorem lowerLipschitzConst_le_orbitMapQuotient {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hpos : ∃ q₁ q₂ : MulAction.orbitRel.Quotient G X, 0 < dist q₁ q₂) :
    lowerLipschitzConst f ≤ lowerLipschitzConst (orbitMapQuotient f hf) := by
  obtain ⟨q₁, q₂, hq⟩ := hpos
  refine le_csSup ⟨dist (orbitMapQuotient f hf q₁) (orbitMapQuotient f hf q₂) / dist q₁ q₂,
    fun b hb ↦ (le_div_iff₀ hq).mpr (hb.2 q₁ q₂)⟩ ?_
  exact ⟨lowerLipschitzConst_nonneg f,
    mul_dist_le_dist_orbitMapQuotient hf (mul_dist_le_dist_of_lowerLipschitzConst f)⟩

/-- When every `G`-orbit in `X` is closed and `MulAction.orbitRel.Quotient G X` is nontrivial,
`lowerLipschitzConst f ≤ lowerLipschitzConst (orbitMapQuotient f hf)`. -/
theorem lowerLipschitzConst_le_orbitMapQuotient_of_closed
    (hX : ∀ x : X, IsClosed (MulAction.orbit G x))
    [Nontrivial (MulAction.orbitRel.Quotient G X)] {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    let _ := PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit G X hX
    lowerLipschitzConst f ≤ lowerLipschitzConst (orbitMapQuotient f hf) := by
  let mQ : MetricSpace (MulAction.orbitRel.Quotient G X) :=
    PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit G X hX
  obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne (MulAction.orbitRel.Quotient G X)
  have hpos : 0 < @dist _ mQ.toDist q₁ q₂ := (@dist_pos _ mQ _ _).mpr hne
  exact lowerLipschitzConst_le_orbitMapQuotient hf ⟨q₁, q₂, hpos⟩

/-- Upper Lipschitz bounds pass from an equivariant map `f : X → Y` to `orbitMapQuotient f hf`. -/
theorem dist_orbitMapQuotient_le_mul {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) {b : ℝ} (hb : 0 ≤ b)
    (hupper : ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ b * dist x₁ x₂)
    (q₁ q₂ : MulAction.orbitRel.Quotient G X) :
    dist (orbitMapQuotient f hf q₁) (orbitMapQuotient f hf q₂) ≤ b * dist q₁ q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ ?_
  rw [orbitMapQuotient_mk, orbitMapQuotient_mk]
  change PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
        (Quotient.mk (MulAction.orbitRel G Y) (f x₂)) ≤
      b * PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G X) x₁)
        (Quotient.mk (MulAction.orbitRel G X) x₂)
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · have h0 : PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
        (Quotient.mk (MulAction.orbitRel G Y) (f x₂)) ≤ 0 := by
      calc PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
            (Quotient.mk (MulAction.orbitRel G Y) (f x₂))
          ≤ dist (f x₁) (f x₂) := PaperLib.MulAction.orbitDist_mk_le_dist (f x₁) (f x₂)
        _ ≤ 0 * dist x₁ x₂ := hupper x₁ x₂
        _ = 0 := zero_mul _
    rw [zero_mul]
    exact h0
  · rw [PaperLib.MulAction.orbitDist_mk, mul_comm]
    refine (div_le_iff₀ hbpos).mp <| le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨g, rfl⟩
    refine (div_le_iff₀ hbpos).mpr ?_
    rw [mul_comm]
    calc PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
          (Quotient.mk (MulAction.orbitRel G Y) (f x₂))
        ≤ dist (g • f x₁) (f x₂) :=
          PaperLib.MulAction.orbitDist_mk_le_dist_smul g (f x₁) (f x₂)
      _ = dist (f (g • x₁)) (f x₂) := by rw [hf g x₁]
      _ ≤ b * dist (g • x₁) x₂ := hupper (g • x₁) x₂

/-- If an equivariant map `f : X → Y` is `LipschitzWith b`, then `orbitMapQuotient f hf` is also
`LipschitzWith b`. -/
theorem lipschitzWith_orbitMapQuotient {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) {b : ℝ≥0} (hlip : LipschitzWith b f) :
    LipschitzWith b (orbitMapQuotient f hf) :=
  LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦
    dist_orbitMapQuotient_le_mul hf b.coe_nonneg (fun x₁ x₂ ↦ hlip.dist_le_mul x₁ x₂) q₁ q₂

/-- Optimal Lipschitz seminorms satisfy
`lipschitzSeminorm (orbitMapQuotient f hf) ≤ lipschitzSeminorm f`. -/
theorem lipschitzSeminorm_orbitMapQuotient_le {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (hlip : IsLipschitz f) :
    lipschitzSeminorm (orbitMapQuotient f hf) ≤ lipschitzSeminorm f :=
  lipschitzSeminorm_le_of_forall (lipschitzSeminorm_nonneg f)
    (dist_orbitMapQuotient_le_mul hf (lipschitzSeminorm_nonneg f)
      (dist_le_lipschitzSeminorm_mul_dist hlip))

/-- Optimal extended-real upper Lipschitz constants satisfy
`lipschitzUpperConst (orbitMapQuotient f hf) ≤ lipschitzUpperConst f`. -/
theorem lipschitzUpperConst_orbitMapQuotient_le {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    lipschitzUpperConst (orbitMapQuotient f hf) ≤ lipschitzUpperConst f := by
  by_cases hlip : IsLipschitz f
  · have hq_lip : IsLipschitz (orbitMapQuotient f hf) :=
      isLipschitz_iff_exists_real.mpr ⟨lipschitzSeminorm f, lipschitzSeminorm_nonneg f,
        dist_orbitMapQuotient_le_mul hf (lipschitzSeminorm_nonneg f)
          (dist_le_lipschitzSeminorm_mul_dist hlip)⟩
    rw [lipschitzUpperConst_of_isLipschitz hq_lip, lipschitzUpperConst_of_isLipschitz hlip]
    exact ENNReal.ofReal_le_ofReal (lipschitzSeminorm_orbitMapQuotient_le hf hlip)
  · rw [lipschitzUpperConst_eq_top_of_not_isLipschitz hlip]
    exact le_top

/-- `Metric.HasSemimetricDistortion` bounds descend from `f` to `orbitMapQuotient f hf`. -/
theorem hasSemimetricDistortion_orbitMapQuotient {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) {C : ℝ}
    (hdist : HasSemimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) C f) :
    HasSemimetricDistortion
      (dist : MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G X → ℝ)
      (dist : MulAction.orbitRel.Quotient G Y → MulAction.orbitRel.Quotient G Y → ℝ)
      C (orbitMapQuotient f hf) := by
  rw [hasSemimetricDistortion_iff] at hdist
  obtain ⟨s, hs, h⟩ := hdist
  by_cases hC0 : 0 ≤ C
  · refine hasSemimetricDistortion_iff.mpr ⟨s, hs, fun q₁ q₂ ↦ ?_⟩
    exact ⟨mul_dist_le_dist_orbitMapQuotient hf (fun u v ↦ (h u v).1) q₁ q₂,
      dist_orbitMapQuotient_le_mul hf (mul_nonneg hs.le hC0) (fun u v ↦ (h u v).2) q₁ q₂⟩
  · push Not at hC0
    have hdx0 : ∀ x₁ x₂ : X, dist x₁ x₂ = 0 := fun x₁ x₂ ↦ by
      have h1 : s * dist x₁ x₂ ≤ s * C * dist x₁ x₂ := (h x₁ x₂).1.trans (h x₁ x₂).2
      have h2 : s * (1 - C) * dist x₁ x₂ ≤ 0 := by linarith
      have h3 : 0 < s * (1 - C) := mul_pos hs (by linarith)
      exact le_antisymm (nonpos_of_mul_nonpos_right h2 h3) dist_nonneg
    refine hasSemimetricDistortion_iff.mpr ⟨s, hs, fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂
        fun x₁ x₂ ↦ ?_⟩
    have hqX : PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G X) x₁)
        (Quotient.mk (MulAction.orbitRel G X) x₂) = 0 :=
      le_antisymm ((PaperLib.MulAction.orbitDist_mk_le_dist x₁ x₂).trans_eq (hdx0 x₁ x₂))
        (PaperLib.MulAction.orbitDist_nonneg _ _)
    have hfy0 : dist (f x₁) (f x₂) = 0 :=
      le_antisymm (by simpa [hdx0 x₁ x₂] using (h x₁ x₂).2) dist_nonneg
    have hqY : PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
        (Quotient.mk (MulAction.orbitRel G Y) (f x₂)) = 0 :=
      le_antisymm ((PaperLib.MulAction.orbitDist_mk_le_dist (f x₁) (f x₂)).trans_eq hfy0)
        (PaperLib.MulAction.orbitDist_nonneg _ _)
    change s * PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G X) x₁)
          (Quotient.mk (MulAction.orbitRel G X) x₂) ≤
        PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
          (Quotient.mk (MulAction.orbitRel G Y) (f x₂)) ∧
      PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G Y) (f x₁))
          (Quotient.mk (MulAction.orbitRel G Y) (f x₂)) ≤
        s * C * PaperLib.MulAction.orbitDist G (Quotient.mk (MulAction.orbitRel G X) x₁)
          (Quotient.mk (MulAction.orbitRel G X) x₂)
    simp [hqX, hqY]

/-- **Second equivariant embedding lemma**: for any `G`-equivariant map `f : X → Y` between
isometric `G`-spaces, `semimetricDistortion dist dist (orbitMapQuotient f hf) ≤
semimetricDistortion dist dist f`. -/
theorem semimetricDistortion_orbitMapQuotient_le {f : X → Y}
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    semimetricDistortion
        (dist : MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G X → ℝ)
        (dist : MulAction.orbitRel.Quotient G Y → MulAction.orbitRel.Quotient G Y → ℝ)
        (orbitMapQuotient f hf) ≤
      semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f := by
  rw [semimetricDistortion_def, semimetricDistortion_def]
  refine le_sInf ?_
  rintro _ ⟨c, hc, rfl, hcf⟩
  exact sInf_le ⟨c, hc, rfl, hasSemimetricDistortion_orbitMapQuotient hf hcf⟩

/-- Closed-orbit metric-space version of the second equivariant embedding lemma: when all orbits
in `X` and `Y` are closed, `orbitMapQuotient f hf` satisfies the exact same distortion bound for
`PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit`. -/
theorem semimetricDistortion_orbitMapQuotient_closedOrbits_le
    (hX : ∀ x : X, IsClosed (MulAction.orbit G x))
    (hY : ∀ y : Y, IsClosed (MulAction.orbit G y))
    {f : X → Y} (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    let _ := PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit G X hX
    let _ := PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit G Y hY
    semimetricDistortion
        (dist : MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G X → ℝ)
        (dist : MulAction.orbitRel.Quotient G Y → MulAction.orbitRel.Quotient G Y → ℝ)
        (orbitMapQuotient f hf) ≤
      semimetricDistortion (dist : X → X → ℝ) (dist : Y → Y → ℝ) f :=
  semimetricDistortion_orbitMapQuotient_le hf

end QuotientDescent

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

open scoped PaperLib.MulAction

/-- Positive symmetrization witness: the non-equivariant affine isometry `φ(x) = x + 1` on `ℝ`
under the sign action of `ℤˣ` symmetrizes via `Metric.symmetrizeLp` to an equivariant map into
`Lp ℝ 2 (TauCeti.haarProb ℤˣ)` with semimetric distortion `1`. -/
theorem symmetrizeLp_affine_units_int_real :
    let _ : TopologicalSpace ℤˣ := ⊥
    let _ : DiscreteTopology ℤˣ := ⟨rfl⟩
    let _ : MeasurableSpace ℤˣ := borel ℤˣ
    let _ : BorelSpace ℤˣ := ⟨rfl⟩
    let _ : ContinuousSMul ℤˣ ℝ :=
      ⟨continuous_prod_of_discrete_left.mpr fun u ↦ (isometry_smul ℝ u).continuous⟩
    let φ : ℝ → ℝ := fun x ↦ x + 1
    φ ((-1 : ℤˣ) • (1 : ℝ)) ≠ (-1 : ℤˣ) • φ (1 : ℝ) ∧
    (∀ (u : ℤˣ) (x : ℝ), symmetrizeLp ℤˣ φ (continuous_id.add continuous_const) (u • x) =
      (TauCeti.haarProb ℤˣ).rightRegular ℝ ℝ 2 u
        (symmetrizeLp ℤˣ φ (continuous_id.add continuous_const) x)) ∧
    semimetricDistortion (dist : ℝ → ℝ → ℝ)
        (dist : Lp ℝ 2 (TauCeti.haarProb ℤˣ) → Lp ℝ 2 (TauCeti.haarProb ℤˣ) → ℝ)
        (symmetrizeLp ℤˣ φ (continuous_id.add continuous_const)) = 1 := by
  let _ : TopologicalSpace ℤˣ := ⊥
  have _ : DiscreteTopology ℤˣ := ⟨rfl⟩
  let _ : MeasurableSpace ℤˣ := borel ℤˣ
  have _ : BorelSpace ℤˣ := ⟨rfl⟩
  have _ : CompactSpace ℤˣ := Finite.compactSpace
  have _ : ContinuousSMul ℤˣ ℝ :=
    ⟨continuous_prod_of_discrete_left.mpr fun u ↦ (isometry_smul ℝ u).continuous⟩
  let φ : ℝ → ℝ := fun x ↦ x + 1
  have hcont : Continuous φ := continuous_id.add continuous_const
  refine ⟨by norm_num [φ, Units.neg_smul], fun u x ↦ symmetrizeLp_smul φ hcont u x, ?_⟩
  refine le_antisymm ?_ (one_le_semimetricDistortion _ _ _)
  have hdist1 : semimetricDistortion (dist : ℝ → ℝ → ℝ) (dist : ℝ → ℝ → ℝ) φ ≤ 1 := by
    have hiso : Isometry φ := Isometry.of_dist_eq fun x y ↦ by simp [φ]
    simpa only [ENNReal.ofReal_one] using
      semimetricDistortion_le_ofReal le_rfl
        (hasSemimetricDistortion_dist_iff.mpr hiso.isBiLipschitzDistortion)
  exact (semimetricDistortion_symmetrizeLp_le φ hcont).trans hdist1

/-- Positive quotient-descent witness: `id : ℝ → ℝ` is `ℤˣ`-equivariant and descends to
`orbitMapQuotient id` on `orbitRel.Quotient ℤˣ ℝ` with semimetric distortion `1`. -/
theorem semimetricDistortion_orbitMapQuotient_id_units_int_real :
    semimetricDistortion
        (dist : MulAction.orbitRel.Quotient ℤˣ ℝ → MulAction.orbitRel.Quotient ℤˣ ℝ → ℝ)
        (dist : MulAction.orbitRel.Quotient ℤˣ ℝ → MulAction.orbitRel.Quotient ℤˣ ℝ → ℝ)
        (orbitMapQuotient (id : ℝ → ℝ) fun _ _ ↦ rfl) = 1 := by
  refine le_antisymm ?_ (one_le_semimetricDistortion _ _ _)
  have hid : semimetricDistortion (dist : ℝ → ℝ → ℝ) (dist : ℝ → ℝ → ℝ) (id : ℝ → ℝ) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using
      semimetricDistortion_le_ofReal le_rfl
        (hasSemimetricDistortion_dist_iff.mpr isBiLipschitzDistortion_id)
  exact (semimetricDistortion_orbitMapQuotient_le (G := ℤˣ) (X := ℝ) (Y := ℝ)
    (f := id) fun _ _ ↦ rfl).trans hid

/-- Negative quotient-descent witness: the constant zero map `0 : ℝ → ℝ` is `ℤˣ`-equivariant and
descends to a constant map on the nontrivial quotient `orbitRel.Quotient ℤˣ ℝ` with semimetric
distortion `⊤`. -/
theorem semimetricDistortion_orbitMapQuotient_zero_real :
    semimetricDistortion
        (dist : MulAction.orbitRel.Quotient ℤˣ ℝ → MulAction.orbitRel.Quotient ℤˣ ℝ → ℝ)
        (dist : MulAction.orbitRel.Quotient ℤˣ ℝ → MulAction.orbitRel.Quotient ℤˣ ℝ → ℝ)
        (orbitMapQuotient (0 : ℝ → ℝ) fun u _ ↦ by
          rcases Int.units_eq_one_or u with rfl | rfl <;> simp) = ⊤ := by
  let _ : Nontrivial (MulAction.orbitRel.Quotient ℤˣ ℝ) :=
    PaperLib.MulAction.instNontrivialOrbitRelQuotientUnitsIntReal
  have hclosed : ∀ x : ℝ, IsClosed (MulAction.orbit ℤˣ x) := fun x ↦ by
    suffices MulAction.orbit ℤˣ x = {x, -x} from this ▸ isClosed_singleton.union isClosed_singleton
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    · rintro _ (rfl | rfl); exacts [⟨1, by simp⟩, ⟨-1, by simp [Units.neg_smul]⟩]
  let mQ : MetricSpace (MulAction.orbitRel.Quotient ℤˣ ℝ) :=
    PaperLib.MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit ℤˣ ℝ hclosed
  have hzero_q : orbitMapQuotient (0 : ℝ → ℝ) (fun u _ ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp) =
      fun _ ↦ Quotient.mk (MulAction.orbitRel ℤˣ ℝ) (0 : ℝ) := by
    ext q
    refine Quotient.inductionOn q fun _ ↦ rfl
  rw [hzero_q]
  exact (@semimetricDistortion_dist_eq_lipschitzDistortion
      (MulAction.orbitRel.Quotient ℤˣ ℝ) (MulAction.orbitRel.Quotient ℤˣ ℝ) mQ _ _ _).trans <|
    @lipschitzDistortion_const (MulAction.orbitRel.Quotient ℤˣ ℝ)
      (MulAction.orbitRel.Quotient ℤˣ ℝ) mQ.toPseudoMetricSpace mQ.toPseudoMetricSpace _

end Witnesses

end Metric
