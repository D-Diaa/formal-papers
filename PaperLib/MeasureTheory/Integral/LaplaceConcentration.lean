module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Full Relative Support and Laplace Concentration on Compact Sets

This module develops full relative topological support (`MeasureTheory.HasRelOpenPosMeasure`),
sharp $L^\lambda$-norm limits on relatively open subsets of compact sets, and Laplace-type
unique-maximizer Dirac concentration for Banach-space-valued continuous observables.

A measure $\mu$ has *full relative support* on $M \subseteq X$ if every nonempty relatively open
subset $U \cap M$ has positive $\mu$-measure. This property is preserved under restriction,
closures, pushforwards, a.e.-positive densities, and the uniform surface measure on Euclidean
spheres (both intrinsically and pushed forward to the ambient space). On such sets, continuous
functions agreeing $\mu$-a.e. agree everywhere; in particular, a continuous nonnegative integrable
function with zero integral over $M$ vanishes identically on $M$.

For a continuous strictly positive function $f : X \to \mathbb{R}$ on a compact measurable set $M$
of finite $\mu$-measure with full relative support:
1. $\left(\int_{U \cap M} f^\lambda \, d\mu\right)^{1/\lambda} \to \sup_{U \cap M} f$ as
   $\lambda \to \infty$ for every open $U \subseteq X$ (whether $U \cap M$ is empty or nonempty).
2. Strict sublevel sets $\{x \in M \mid f(x) < f(s) - \varepsilon\}$ carry asymptotically
   negligible $f^\lambda$-mass relative to $M$.
3. If $s \in M$ is the unique maximizer of $f$ on $M$, then the normalized Laplace averages
   $\left(\int_M f^\lambda \, d\mu\right)^{-1} \int_M f^\lambda g \, d\mu$ converge to $g(s)$ for
   every continuous Banach-space-valued observable $g : X \to F$ (along both $\lambda \to \infty$
   and $n \to \infty$).

## Main declarations

- `MeasureTheory.HasRelOpenPosMeasure`, `MeasureTheory.hasRelOpenPosMeasure_def`,
  `MeasureTheory.hasRelOpenPosMeasure_iff`: full relative support predicate and characterizations.
- `MeasureTheory.HasRelOpenPosMeasure.measure_pos_of_nonempty`,
  `MeasureTheory.HasRelOpenPosMeasure.measureReal_inter_pos`,
  `MeasureTheory.HasRelOpenPosMeasure.measureReal_pos_of_nonempty`:
  extended and real measure positivity on nonempty relatively open subsets.
- `MeasureTheory.HasRelOpenPosMeasure.of_isOpenPosMeasure_closure`,
  `MeasureTheory.HasRelOpenPosMeasure.withDensity`,
  `MeasureTheory.HasRelOpenPosMeasure.restrict_withDensity_of_closure_isOpen`,
  `MeasureTheory.HasRelOpenPosMeasure.map`,
  `MeasureTheory.HasRelOpenPosMeasure.uniformSphereMeasure_closure`,
  `MeasureTheory.HasRelOpenPosMeasure.uniformSphereMeasure_map_closure_image`,
  `MeasureTheory.HasRelOpenPosMeasure.uniformSphereMeasure_map_closure_inter`,
  `MeasureTheory.HasRelOpenPosMeasure.uniformSphereMeasure_map_sphere`:
  closure, density, pushforward, and spherical uniform-measure constructors.
- `MeasureTheory.HasRelOpenPosMeasure.eq_on_of_ae_eq_of_continuousOn`,
  `MeasureTheory.HasRelOpenPosMeasure.eq_zero_of_ae_eq_zero_of_continuousOn`,
  `MeasureTheory.HasRelOpenPosMeasure.eq_zero_of_setIntegral_eq_zero_of_nonneg`,
  `MeasureTheory.HasRelOpenPosMeasure.setIntegral_pos_of_nonneg_of_exists_pos`:
  a.e.-to-everywhere rigidity and strict integral positivity for continuous functions.
- `MeasureTheory.hasRelOpenPosMeasure_volume_Icc_zero_one`,
  `MeasureTheory.not_hasRelOpenPosMeasure_dirac_zero_Icc_zero_one`:
  nontrivial positive and negative witnesses on $[0, 1] \subset \mathbb{R}$.
- `MeasureTheory.tendsto_setIntegral_rpow_inv_atTop_of_isOpen`,
  `MeasureTheory.tendsto_setIntegral_rpow_inv_atTop`,
  `MeasureTheory.tendsto_setIntegral_pow_inv_atTop_of_isOpen`,
  `MeasureTheory.tendsto_setIntegral_pow_inv_atTop`:
  sharp $L^\lambda$- and $L^n$-norm limits on relatively open subsets and compact sets.
- `MeasureTheory.tendsto_div_setIntegral_strictSublevel_atTop`,
  `MeasureTheory.tendsto_div_setIntegral_diff_atTop`,
  `MeasureTheory.tendsto_inv_setIntegral_rpow_smul_atTop`,
  `MeasureTheory.tendsto_setIntegral_mul_rpow_div_atTop`,
  `MeasureTheory.tendsto_inv_setIntegral_pow_smul_atTop`,
  `MeasureTheory.tendsto_setIntegral_mul_pow_div_atTop`:
  Laplace tail decay and Banach-space / scalar unique-maximizer Dirac concentration.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Full relative support -/

private theorem measure_le_restrict_apply_of_subset {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} (hts : t ⊆ s) : μ t ≤ (μ.restrict s) t := by
  let r := toMeasurable (μ.restrict s) t
  calc
    μ t ≤ μ (r ∩ s) := measure_mono (subset_inter (subset_toMeasurable _ _) hts)
    _ = (μ.restrict s) r := (Measure.restrict_apply (measurableSet_toMeasurable _ _)).symm
    _ = (μ.restrict s) t := measure_toMeasurable t

private theorem lintegral_pos_of_ae_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : 0 < μ S) {w : X → ℝ≥0∞} (hw_meas : AEMeasurable w (μ.restrict S))
    (hw_pos : ∀ᵐ x ∂(μ.restrict S), 0 < w x) : 0 < ∫⁻ x in S, w x ∂μ := by
  by_contra hle
  have hzero : ∫⁻ x in S, w x ∂μ = 0 := le_antisymm (not_lt.1 hle) bot_le
  have hwae : w =ᵐ[μ.restrict S] 0 := (lintegral_eq_zero_iff' hw_meas).1 hzero
  have hfalse : ∀ᵐ x ∂(μ.restrict S), False := by
    filter_upwards [hwae, hw_pos] with x hx0 hxpos
    exact hxpos.ne' hx0
  have hμ0 : μ S = 0 := by
    rw [← Measure.restrict_apply_univ S]
    exact measure_mono_null (fun _ _ ↦ by simp) (ae_iff.1 hfalse)
  exact hS.ne' hμ0

private theorem measure_ne_top_of_subset_restrict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {M S : Set X} [IsFiniteMeasure (μ.restrict M)] (hSM : S ⊆ M) : μ S ≠ ∞ :=
  ((measure_mono hSM).trans_lt
    (by simpa [Measure.restrict_apply_univ] using measure_lt_top (μ.restrict M) univ)).ne

section HasRelOpenPosMeasure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A measure `μ` has full relative support on a subset `M` of a topological measurable space if
every nonempty relatively open subset `U ∩ M` (with `U` open in `X`) has positive `μ`-measure. -/
def HasRelOpenPosMeasure (μ : Measure X) (M : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M)

/-- Definitional equality for `HasRelOpenPosMeasure`. -/
theorem hasRelOpenPosMeasure_def (μ : Measure X) (M : Set X) :
    HasRelOpenPosMeasure μ M =
      (∀ U : Set X, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M)) :=
  rfl

/-- Characterization of `HasRelOpenPosMeasure` by positivity on nonempty relatively open sets. -/
@[simp, grind =]
theorem hasRelOpenPosMeasure_iff (μ : Measure X) (M : Set X) :
    HasRelOpenPosMeasure μ M ↔
      ∀ U : Set X, IsOpen U → (U ∩ M).Nonempty → 0 < μ (U ∩ M) :=
  Iff.rfl

/-- Every measure vacuously has full relative support on the empty set. -/
theorem hasRelOpenPosMeasure_empty (μ : Measure X) : HasRelOpenPosMeasure μ ∅ := by
  intro _ _ hne
  simp at hne

/-- Full relative support is monotone in the measure. -/
theorem HasRelOpenPosMeasure.mono_measure {μ ν : Measure X} {M : Set X}
    (hpos : HasRelOpenPosMeasure μ M) (hμν : μ ≤ ν) : HasRelOpenPosMeasure ν M :=
  fun U hU hne ↦ (hpos U hU hne).trans_le (hμν _)

/-- Full relative support transfers along absolute continuity of measures. -/
theorem HasRelOpenPosMeasure.of_absolutelyContinuous {μ ν : Measure X} {M : Set X}
    (hpos : HasRelOpenPosMeasure μ M) (hμν : μ ≪ ν) : HasRelOpenPosMeasure ν M :=
  fun U hU hne ↦ hμν.pos_mono (hpos U hU hne)

/-- Scaling a measure by a nonzero extended nonnegative scalar preserves full relative support. -/
theorem HasRelOpenPosMeasure.smul {μ : Measure X} {M : Set X}
    (hpos : HasRelOpenPosMeasure μ M) {c : ℝ≥0∞} (hc : c ≠ 0) :
    HasRelOpenPosMeasure (c • μ) M := by
  intro U hU hne
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos hc (hpos U hU hne).ne'

/-- Full relative support passes to the restricted measure `μ.restrict M`. -/
theorem HasRelOpenPosMeasure.restrict {μ : Measure X} {M : Set X}
    (hpos : HasRelOpenPosMeasure μ M) : HasRelOpenPosMeasure (μ.restrict M) M :=
  fun U hU hne ↦ (hpos U hU hne).trans_le (measure_le_restrict_apply_of_subset inter_subset_right)

/-- Full relative support is preserved when enlarging `M` inside its topological closure. -/
theorem HasRelOpenPosMeasure.of_subset_closure {μ : Measure X} {M M' : Set X}
    (hpos : HasRelOpenPosMeasure μ M) (hMM' : M ⊆ M') (hM'c : M' ⊆ _root_.closure M) :
    HasRelOpenPosMeasure μ M' := by
  rintro U hU ⟨x, hxU, hxM'⟩
  have hne : (U ∩ M).Nonempty := mem_closure_iff.1 (hM'c hxM') U hU hxU
  exact (hpos U hU hne).trans_le (measure_mono (inter_subset_inter_right U hMM'))

/-- Full relative support on `M` implies full relative support on `closure M`. -/
theorem HasRelOpenPosMeasure.closure {μ : Measure X} {M : Set X}
    (hpos : HasRelOpenPosMeasure μ M) : HasRelOpenPosMeasure μ (_root_.closure M) :=
  hpos.of_subset_closure subset_closure Subset.rfl

/-- Full relative support is preserved by intersecting with an open set. -/
theorem HasRelOpenPosMeasure.inter_open {μ : Measure X} {M U : Set X}
    (hpos : HasRelOpenPosMeasure μ M) (hU : IsOpen U) : HasRelOpenPosMeasure μ (U ∩ M) := by
  intro V hV hne
  simpa [inter_assoc] using hpos (V ∩ U) (hV.inter hU) (by simpa [inter_assoc] using hne)

/-- Full relative support is preserved under finite unions of sets. -/
theorem HasRelOpenPosMeasure.union {μ : Measure X} {M₁ M₂ : Set X}
    (h₁ : HasRelOpenPosMeasure μ M₁) (h₂ : HasRelOpenPosMeasure μ M₂) :
    HasRelOpenPosMeasure μ (M₁ ∪ M₂) := by
  rintro U hU ⟨x, hxU, hx₁ | hx₂⟩
  · exact (h₁ U hU ⟨x, hxU, hx₁⟩).trans_le
      (measure_mono (inter_subset_inter_right U subset_union_left))
  · exact (h₂ U hU ⟨x, hxU, hx₂⟩).trans_le
      (measure_mono (inter_subset_inter_right U subset_union_right))

/-- If `μ` has full relative support on `M` and `M` is nonempty, then `0 < μ M`. -/
theorem HasRelOpenPosMeasure.measure_pos_of_nonempty {μ : Measure X} {M : Set X}
    (hpos : HasRelOpenPosMeasure μ M) (hM : M.Nonempty) : 0 < μ M := by
  simpa [univ_inter] using hpos univ isOpen_univ (by simpa [univ_inter] using hM)

/-- If `μ` has full relative support on `M` and `μ.restrict M` is finite, then every nonempty
relatively open subset `U ∩ M` has strictly positive real measure `μ.real (U ∩ M)`. -/
theorem HasRelOpenPosMeasure.measureReal_inter_pos {μ : Measure X} {M : Set X}
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M)
    {U : Set X} (hU : IsOpen U) (hne : (U ∩ M).Nonempty) : 0 < μ.real (U ∩ M) :=
  ENNReal.toReal_pos (hpos U hU hne).ne' (measure_ne_top_of_subset_restrict inter_subset_right)

/-- If `μ` has full relative support on nonempty `M` and `μ.restrict M` is finite, then
`0 < μ.real M`. -/
theorem HasRelOpenPosMeasure.measureReal_pos_of_nonempty {μ : Measure X} {M : Set X}
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M) (hM : M.Nonempty) :
    0 < μ.real M := by
  simpa [univ_inter] using hpos.measureReal_inter_pos isOpen_univ (by simpa [univ_inter] using hM)

/-- Any open-positive measure has full relative support on every open set. -/
theorem HasRelOpenPosMeasure.of_isOpenPosMeasure_open {μ : Measure X} [μ.IsOpenPosMeasure]
    {U : Set X} (hU : IsOpen U) : HasRelOpenPosMeasure μ U :=
  fun _ hV hne ↦ (hV.inter hU).measure_pos μ hne

/-- Any open-positive measure has full relative support on the closure of every open set. -/
theorem HasRelOpenPosMeasure.of_isOpenPosMeasure_closure {μ : Measure X} [μ.IsOpenPosMeasure]
    {U : Set X} (hU : IsOpen U) : HasRelOpenPosMeasure μ (_root_.closure U) :=
  (HasRelOpenPosMeasure.of_isOpenPosMeasure_open hU).closure

/-- A measure whose topological support is all of `X` has full relative support on every open
set. -/
theorem HasRelOpenPosMeasure.of_support_eq_univ_open {μ : Measure X}
    (hsupp : μ.support = univ) {U : Set X} (hU : IsOpen U) : HasRelOpenPosMeasure μ U := by
  rintro V hV ⟨x, hx⟩
  have hxsupp : x ∈ μ.support := hsupp ▸ mem_univ x
  exact (Measure.mem_support_iff_forall x).1 hxsupp (V ∩ U) ((hV.inter hU).mem_nhds hx)

/-- Pushing forward a measure with full relative support on `M` along a continuous a.e.-measurable
map yields full relative support on the image `f '' M`. -/
theorem HasRelOpenPosMeasure.map {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {M : Set X} (hpos : HasRelOpenPosMeasure μ M) {f : X → Y}
    (hf : Continuous f) (hf_meas : AEMeasurable f μ) :
    HasRelOpenPosMeasure (μ.map f) (f '' M) := by
  rintro V hV ⟨_, hyV, x, hxM, rfl⟩
  have hsub : f ⁻¹' V ∩ M ⊆ f ⁻¹' (V ∩ f '' M) := fun _ hz ↦ ⟨hz.1, mem_image_of_mem f hz.2⟩
  calc
    0 < μ (f ⁻¹' V ∩ M) := hpos (f ⁻¹' V) (hV.preimage hf) ⟨x, hyV, hxM⟩
    _ ≤ μ (f ⁻¹' (V ∩ f '' M)) := measure_mono hsub
    _ ≤ (μ.map f) (V ∩ f '' M) := Measure.le_map_apply hf_meas (V ∩ f '' M)

/-- Reweighting a measure having full relative support on a measurable set `M` by an a.e.-strictly
positive a.e.-measurable density on `M` preserves full relative support on `M`. -/
theorem HasRelOpenPosMeasure.withDensity [OpensMeasurableSpace X] {μ : Measure X} {M : Set X}
    (hpos : HasRelOpenPosMeasure μ M) (hM : MeasurableSet M) {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w (μ.restrict M)) (hw_pos : ∀ᵐ x ∂(μ.restrict M), 0 < w x) :
    HasRelOpenPosMeasure (μ.withDensity w) M := by
  intro U hU hne
  rw [withDensity_apply w (hU.measurableSet.inter hM)]
  exact lintegral_pos_of_ae_pos (hpos U hU hne)
    (hw_meas.mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right hw_pos)

/-- Restricting an open-positive measure to `closure U` (for open `U`) and weighting by a density
that is a.e.-measurable on `U` and strictly positive a.e. on `U` yields full relative support on
`closure U`, without requiring positivity on the boundary `closure U \ U`. -/
theorem HasRelOpenPosMeasure.restrict_withDensity_of_closure_isOpen [OpensMeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {U : Set X} (hU : IsOpen U) {w : X → ℝ≥0∞}
    (hw_meas : AEMeasurable w (μ.restrict U)) (hw_pos : ∀ᵐ x ∂μ, x ∈ U → 0 < w x) :
    HasRelOpenPosMeasure ((μ.restrict (_root_.closure U)).withDensity w) (_root_.closure U) := by
  rintro V hV ⟨x, hxV, hxcl⟩
  have hne : (V ∩ U).Nonempty := mem_closure_iff.1 hxcl V hV hxV
  have hVU_open : IsOpen (V ∩ U) := hV.inter hU
  have h_eq : ((μ.restrict (_root_.closure U)).withDensity w) (V ∩ U) =
      ∫⁻ y in V ∩ U, w y ∂μ := by
    rw [withDensity_apply w hVU_open.measurableSet,
      Measure.restrict_restrict hVU_open.measurableSet,
      inter_eq_left.2 (inter_subset_right.trans subset_closure)]
  have hpos_VU : 0 < ∫⁻ y in V ∩ U, w y ∂μ := by
    refine lintegral_pos_of_ae_pos (hVU_open.measure_pos μ hne)
      (hw_meas.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) ?_
    filter_upwards [ae_restrict_of_ae hw_pos, ae_restrict_mem hVU_open.measurableSet] with y hy hyVU
    exact hy hyVU.2
  exact hpos_VU.trans_le (h_eq ▸ measure_mono (inter_subset_inter_right V subset_closure))

/-- Two functions continuous on `M` into a Hausdorff space that agree `μ.restrict M`-a.e. agree
everywhere on `M`, provided `μ` has full relative support on `M`. -/
theorem HasRelOpenPosMeasure.eq_on_of_ae_eq_of_continuousOn {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {μ : Measure X} {M : Set X} (hpos : HasRelOpenPosMeasure μ M)
    {f g : X → Y} (hf : ContinuousOn f M) (hg : ContinuousOn g M) (h : f =ᵐ[μ.restrict M] g) :
    EqOn f g M := by
  intro x hxM
  by_contra hne
  obtain ⟨V₁, V₂, hV₁, hV₂, hfx, hgx, hdisj⟩ := t2_separation hne
  obtain ⟨U, hU_open, hxU, hU_sub⟩ :=
    mem_nhdsWithin.1 (Filter.inter_mem (hf x hxM (hV₁.mem_nhds hfx)) (hg x hxM (hV₂.mem_nhds hgx)))
  have hposU : 0 < μ (U ∩ M) := hpos U hU_open ⟨x, hxU, hxM⟩
  have hUM_sub : U ∩ M ⊆ {y | f y ≠ g y} := fun y hy heq ↦
    Set.disjoint_left.1 hdisj (hU_sub hy).1 (heq ▸ (hU_sub hy).2)
  have hnull : μ (U ∩ M) = 0 := by
    have hle : μ (U ∩ M) ≤ (μ.restrict M) {y | f y ≠ g y} :=
      (measure_le_restrict_apply_of_subset inter_subset_right).trans (measure_mono hUM_sub)
    exact le_antisymm (hle.trans (ae_iff.1 h).le) bot_le
  exact hposU.ne' hnull

/-- A continuous function on `M` into a Hausdorff space with `0` that vanishes `μ.restrict M`-a.e.
vanishes everywhere on `M`, provided `μ` has full relative support on `M`. -/
theorem HasRelOpenPosMeasure.eq_zero_of_ae_eq_zero_of_continuousOn {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [Zero Y] {μ : Measure X} {M : Set X} (hpos : HasRelOpenPosMeasure μ M)
    {f : X → Y} (hf : ContinuousOn f M) (h : f =ᵐ[μ.restrict M] 0) :
    ∀ x ∈ M, f x = 0 :=
  hpos.eq_on_of_ae_eq_of_continuousOn hf continuousOn_const h

/-- A continuous nonnegative integrable function on a measurable set `M` with full relative support
whose set integral over `M` vanishes must vanish everywhere on `M`. -/
theorem HasRelOpenPosMeasure.eq_zero_of_setIntegral_eq_zero_of_nonneg {μ : Measure X} {M : Set X}
    (hpos : HasRelOpenPosMeasure μ M) (hM : MeasurableSet M) {f : X → ℝ}
    (hf_int : IntegrableOn f M μ) (hf_cont : ContinuousOn f M) (hf_nonneg : ∀ x ∈ M, 0 ≤ f x)
    (hzero : ∫ x in M, f x ∂μ = 0) : ∀ x ∈ M, f x = 0 :=
  hpos.eq_zero_of_ae_eq_zero_of_continuousOn hf_cont
    ((integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem hM hf_nonneg) hf_int).1 hzero)

/-- A continuous nonnegative integrable function on a measurable set `M` with full relative support
that is strictly positive at some point of `M` has strictly positive set integral over `M`. -/
theorem HasRelOpenPosMeasure.setIntegral_pos_of_nonneg_of_exists_pos {μ : Measure X} {M : Set X}
    (hpos : HasRelOpenPosMeasure μ M) (hM : MeasurableSet M) {f : X → ℝ}
    (hf_int : IntegrableOn f M μ) (hf_cont : ContinuousOn f M) (hf_nonneg : ∀ x ∈ M, 0 ≤ f x)
    (hex : ∃ x ∈ M, 0 < f x) : 0 < ∫ x in M, f x ∂μ := by
  refine lt_of_le_of_ne (setIntegral_nonneg hM hf_nonneg) fun hzero ↦ ?_
  obtain ⟨x, hxM, hxpos⟩ := hex
  exact hxpos.ne' (hpos.eq_zero_of_setIntegral_eq_zero_of_nonneg hM hf_int hf_cont hf_nonneg
    hzero.symm x hxM)

end HasRelOpenPosMeasure

section UniformSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The uniform surface measure on the unit sphere of a finite-dimensional real inner product space
has full relative support on the closure of every open subset of the sphere. -/
theorem HasRelOpenPosMeasure.uniformSphereMeasure_closure {U : Set (Metric.sphere (0 : E) 1)}
    (hU : IsOpen U) :
    HasRelOpenPosMeasure (TauCeti.Probability.uniformSphereMeasure E) (_root_.closure U) :=
  (HasRelOpenPosMeasure.of_support_eq_univ_open
    (TauCeti.Probability.support_uniformSphereMeasure (E := E)) hU).closure

/-- The ambient pushforward of the uniform sphere measure along `Subtype.val` has full relative
support on the closure of the image of any open subset of the unit sphere. -/
theorem HasRelOpenPosMeasure.uniformSphereMeasure_map_closure_image
    {U : Set (Metric.sphere (0 : E) 1)} (hU : IsOpen U) :
    HasRelOpenPosMeasure
      ((TauCeti.Probability.uniformSphereMeasure E).map Subtype.val)
      (_root_.closure ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' U)) :=
  ((HasRelOpenPosMeasure.of_support_eq_univ_open
    (TauCeti.Probability.support_uniformSphereMeasure (E := E)) hU).map
    continuous_subtype_val measurable_subtype_coe.aemeasurable).closure

/-- The ambient pushforward of the uniform sphere measure along `Subtype.val` has full relative
support on the closure of any relatively open subset `U ∩ sphere 0 1` (with `U` open in `E`). -/
theorem HasRelOpenPosMeasure.uniformSphereMeasure_map_closure_inter {U : Set E} (hU : IsOpen U) :
    HasRelOpenPosMeasure
      ((TauCeti.Probability.uniformSphereMeasure E).map Subtype.val)
      (_root_.closure (U ∩ Metric.sphere (0 : E) 1)) := by
  have himg : (Subtype.val : Metric.sphere (0 : E) 1 → E) '' (Subtype.val ⁻¹' U) =
      U ∩ Metric.sphere (0 : E) 1 := by
    ext x
    simp [and_comm]
  simpa [himg] using HasRelOpenPosMeasure.uniformSphereMeasure_map_closure_image (E := E)
    (hU.preimage continuous_subtype_val)

/-- The ambient pushforward of the uniform sphere measure along `Subtype.val` has full relative
support on the entire unit sphere `Metric.sphere 0 1`. -/
theorem HasRelOpenPosMeasure.uniformSphereMeasure_map_sphere :
    HasRelOpenPosMeasure
      ((TauCeti.Probability.uniformSphereMeasure E).map Subtype.val)
      (Metric.sphere (0 : E) 1) := by
  simpa [univ_inter, Metric.isClosed_sphere.closure_eq] using
    HasRelOpenPosMeasure.uniformSphereMeasure_map_closure_inter (E := E) isOpen_univ

end UniformSphere

/-- Positive witness on the nontrivial carrier `ℝ`: Lebesgue measure has full relative support on
`Set.Icc (0 : ℝ) 1`. -/
theorem hasRelOpenPosMeasure_volume_Icc_zero_one :
    HasRelOpenPosMeasure (volume : Measure ℝ) (Icc (0 : ℝ) 1) := by
  rw [← closure_Ioo (a := (0 : ℝ)) (b := 1) zero_ne_one]
  exact HasRelOpenPosMeasure.of_isOpenPosMeasure_closure isOpen_Ioo

/-- Negative witness on the nontrivial carrier `ℝ`: the Dirac mass at `0` does not have full
relative support on `Set.Icc (0 : ℝ) 1`. -/
theorem not_hasRelOpenPosMeasure_dirac_zero_Icc_zero_one :
    ¬ HasRelOpenPosMeasure (Measure.dirac (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  intro hpos
  have hgt := hpos (Ioi (0 : ℝ)) isOpen_Ioi ⟨1, by norm_num, by norm_num⟩
  have hnotmem : (0 : ℝ) ∉ Ioi (0 : ℝ) ∩ Icc (0 : ℝ) 1 := by simp
  rw [Measure.dirac_apply' (0 : ℝ) (isOpen_Ioi.measurableSet.inter measurableSet_Icc),
    indicator_of_notMem hnotmem] at hgt
  exact lt_irrefl 0 hgt

/-! ### Sharp $L^\lambda$-norm limits on compact sets -/

section LpNormLimit

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {μ : Measure X} {M : Set X}

private theorem integrableOn_of_continuousOn_isCompact {F : Type*} [NormedAddCommGroup F]
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {h : X → F} (hh : ContinuousOn h M) : IntegrableOn h M μ := by
  obtain ⟨C, hC⟩ := hM.exists_bound_of_continuousOn hh
  refine Integrable.of_bound (hh.aestronglyMeasurable_of_isCompact hM hM_meas) C ?_
  filter_upwards [ae_restrict_mem hM_meas] with x hx
  exact hC x hx

private theorem integrableOn_rpow_of_continuousOn_pos (hM : IsCompact M)
    (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (hf_pos : ∀ x ∈ M, 0 < f x) (lam : ℝ) :
    IntegrableOn (fun x ↦ f x ^ lam) M μ :=
  integrableOn_of_continuousOn_isCompact hM hM_meas
    (hf_cont.rpow_const fun x hx ↦ Or.inl (hf_pos x hx).ne')

private theorem measurableSet_strictSublevel (hM_meas : MeasurableSet M)
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (r : ℝ) :
    MeasurableSet {x ∈ M | f x < r} := by
  obtain ⟨U, hU_open, hU_eq⟩ := (continuousOn_iff'.1 hf_cont) (Iio r) isOpen_Iio
  have h_eq : {x ∈ M | f x < r} = U ∩ M := by
    rw [← hU_eq]
    ext x
    simp [and_comm]
  rw [h_eq]
  exact hU_open.measurableSet.inter hM_meas

private theorem setIntegral_rpow_mono_set [IsFiniteMeasure (μ.restrict M)] (hM : IsCompact M)
    (hM_meas : MeasurableSet M) {f : X → ℝ} (hf_cont : ContinuousOn f M)
    (hf_pos : ∀ x ∈ M, 0 < f x) {S T : Set X} (hST : S ⊆ T) (hTM : T ⊆ M)
    (hT_meas : MeasurableSet T) (lam : ℝ) :
    ∫ x in S, f x ^ lam ∂μ ≤ ∫ x in T, f x ^ lam ∂μ := by
  refine setIntegral_mono_set
    ((integrableOn_rpow_of_continuousOn_pos hM hM_meas hf_cont hf_pos lam).mono_set hTM) ?_
    (Filter.Eventually.of_forall hST)
  filter_upwards [ae_restrict_mem hT_meas] with x hx
  exact (Real.rpow_pos_of_pos (hf_pos x (hTM hx)) lam).le

private theorem mul_rpow_le_setIntegral_rpow [IsFiniteMeasure (μ.restrict M)] (hM : IsCompact M)
    (hM_meas : MeasurableSet M) {f : X → ℝ} (hf_cont : ContinuousOn f M)
    (hf_pos : ∀ x ∈ M, 0 < f x) {S : Set X} (hSM : S ⊆ M) (hS_meas : MeasurableSet S)
    {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam) (hcf : ∀ x ∈ S, c ≤ f x) :
    μ.real S * c ^ lam ≤ ∫ x in S, f x ^ lam ∂μ := by
  calc
    μ.real S * c ^ lam = ∫ _ in S, c ^ lam ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in S, f x ^ lam ∂μ :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ne_top_of_subset_restrict hSM))
        ((integrableOn_rpow_of_continuousOn_pos hM hM_meas hf_cont hf_pos lam).mono_set hSM)
        hS_meas fun x hx ↦ Real.rpow_le_rpow hc (hcf x hx) hlam

private theorem setIntegral_rpow_le_mul_rpow [IsFiniteMeasure (μ.restrict M)] (hM : IsCompact M)
    (hM_meas : MeasurableSet M) {f : X → ℝ} (hf_cont : ContinuousOn f M)
    (hf_pos : ∀ x ∈ M, 0 < f x) {S : Set X} (hSM : S ⊆ M) (hS_meas : MeasurableSet S)
    {r lam : ℝ} (hlam : 0 ≤ lam) (hfr : ∀ x ∈ S, f x ≤ r) :
    ∫ x in S, f x ^ lam ∂μ ≤ μ.real S * r ^ lam := by
  calc
    ∫ x in S, f x ^ lam ∂μ ≤ ∫ _ in S, r ^ lam ∂μ :=
      setIntegral_mono_on
        ((integrableOn_rpow_of_continuousOn_pos hM hM_meas hf_cont hf_pos lam).mono_set hSM)
        (integrableOn_const (hs := measure_ne_top_of_subset_restrict hSM))
        hS_meas fun x hx ↦ Real.rpow_le_rpow (hf_pos x (hSM hx)).le (hfr x hx) hlam
    _ = μ.real S * r ^ lam := by rw [setIntegral_const, smul_eq_mul]

private theorem tendsto_const_rpow_inv_mul {c S : ℝ} (hc : 0 < c) :
    Tendsto (fun lam : ℝ ↦ c ^ lam⁻¹ * S) atTop (𝓝 S) := by
  have h1 : Tendsto (fun lam : ℝ ↦ c ^ lam⁻¹) atTop (𝓝 (c ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp tendsto_inv_atTop_zero
  simpa [Real.rpow_zero] using h1.mul_const S

/-- **Sharp $L^\lambda$-norm limit on relatively open subsets of a compact set.**
For a continuous strictly positive function `f` on a compact measurable set `M` of finite
`μ`-measure with full relative support, and any open set `U`, the `lam`-th root of the set integral
of `f ^ lam` over `U ∩ M` converges as `lam → ∞` to `sSup (f '' (U ∩ M))`. This holds
unconditionally whether `U ∩ M` is nonempty or empty. -/
theorem tendsto_setIntegral_rpow_inv_atTop_of_isOpen (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M)
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (hf_pos : ∀ x ∈ M, 0 < f x)
    {U : Set X} (hU : IsOpen U) :
    Tendsto (fun lam : ℝ ↦ (∫ x in U ∩ M, f x ^ lam ∂μ) ^ lam⁻¹) atTop
      (𝓝 (sSup (f '' (U ∩ M)))) := by
  rcases (U ∩ M).eq_empty_or_nonempty with hemp | hne
  · simp only [hemp, image_empty, Real.sSup_empty, setIntegral_empty]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (Real.zero_rpow (inv_ne_zero hlam.ne')).symm
  · let S : ℝ := sSup (f '' (U ∩ M))
    have hbdd_UM : BddAbove (f '' (U ∩ M)) :=
      (hM.image_of_continuousOn hf_cont).bddAbove.mono (image_mono inter_subset_right)
    have hS_pos : 0 < S := by
      obtain ⟨x₀, hx₀⟩ := hne
      exact (hf_pos x₀ hx₀.2).trans_le (le_csSup hbdd_UM (mem_image_of_mem f hx₀))
    have hUM_meas : MeasurableSet (U ∩ M) := hU.measurableSet.inter hM_meas
    have hμ_pos : 0 < μ.real (U ∩ M) := hpos.measureReal_inter_pos hU hne
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      let c : ℝ := (max a 0 + S) / 2
      have hmax_lt : max a 0 < S := max_lt ha hS_pos
      have hac : a < c := by dsimp only [c]; linarith [le_max_left a 0]
      have hc_pos : 0 < c := by dsimp only [c]; linarith [le_max_right a 0]
      have hcS : c < S := by dsimp only [c]; linarith
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hc_lt⟩ := exists_lt_of_lt_csSup (hne.image f) hcS
      obtain ⟨V, hV_open, hx₀V, hV_sub⟩ :=
        mem_nhdsWithin.1 (hf_cont x₀ hx₀.2 (isOpen_Ioi.mem_nhds hc_lt))
      let W : Set X := U ∩ V
      have hW_open : IsOpen W := hU.inter hV_open
      have hW_meas : MeasurableSet (W ∩ M) := hW_open.measurableSet.inter hM_meas
      have hW_sub_UM : W ∩ M ⊆ U ∩ M := inter_subset_inter_left M inter_subset_left
      have hμW_pos : 0 < μ.real (W ∩ M) :=
        hpos.measureReal_inter_pos hW_open ⟨x₀, ⟨hx₀.1, hx₀V⟩, hx₀.2⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_const_rpow_inv_mul (S := c) hμW_pos).eventually (lt_mem_nhds hac)] with
        lam hlam hgt
      have hlow1 : μ.real (W ∩ M) * c ^ lam ≤ ∫ x in W ∩ M, f x ^ lam ∂μ :=
        mul_rpow_le_setIntegral_rpow hM hM_meas hf_cont hf_pos inter_subset_right hW_meas
          hc_pos.le hlam.le fun x hx ↦ le_of_lt (hV_sub ⟨hx.1.2, hx.2⟩)
      have hlow2 : ∫ x in W ∩ M, f x ^ lam ∂μ ≤ ∫ x in U ∩ M, f x ^ lam ∂μ :=
        setIntegral_rpow_mono_set hM hM_meas hf_cont hf_pos hW_sub_UM inter_subset_right
          hUM_meas lam
      have hlow : μ.real (W ∩ M) ^ lam⁻¹ * c ≤ (∫ x in U ∩ M, f x ^ lam ∂μ) ^ lam⁻¹ := by
        calc
          μ.real (W ∩ M) ^ lam⁻¹ * c
              = μ.real (W ∩ M) ^ lam⁻¹ * (c ^ lam) ^ lam⁻¹ := by
                rw [Real.rpow_rpow_inv hc_pos.le hlam.ne']
          _ = (μ.real (W ∩ M) * c ^ lam) ^ lam⁻¹ :=
                (Real.mul_rpow hμW_pos.le (Real.rpow_pos_of_pos hc_pos lam).le).symm
          _ ≤ (∫ x in U ∩ M, f x ^ lam ∂μ) ^ lam⁻¹ :=
                Real.rpow_le_rpow (mul_nonneg hμW_pos.le (Real.rpow_pos_of_pos hc_pos lam).le)
                  (hlow1.trans hlow2) (inv_nonneg.2 hlam.le)
      exact hgt.trans_le hlow
    · intro b hb
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_const_rpow_inv_mul (S := S) hμ_pos).eventually (gt_mem_nhds hb)] with
        lam hlam hlt
      have hint_nonneg : 0 ≤ ∫ x in U ∩ M, f x ^ lam ∂μ :=
        setIntegral_nonneg hUM_meas fun x hx ↦ (Real.rpow_pos_of_pos (hf_pos x hx.2) lam).le
      have hup1 : ∫ x in U ∩ M, f x ^ lam ∂μ ≤ μ.real (U ∩ M) * S ^ lam :=
        setIntegral_rpow_le_mul_rpow hM hM_meas hf_cont hf_pos inter_subset_right hUM_meas
          hlam.le fun x hx ↦ le_csSup hbdd_UM (mem_image_of_mem f hx)
      have hup : (∫ x in U ∩ M, f x ^ lam ∂μ) ^ lam⁻¹ ≤ μ.real (U ∩ M) ^ lam⁻¹ * S := by
        calc
          (∫ x in U ∩ M, f x ^ lam ∂μ) ^ lam⁻¹
              ≤ (μ.real (U ∩ M) * S ^ lam) ^ lam⁻¹ :=
                Real.rpow_le_rpow hint_nonneg hup1 (inv_nonneg.2 hlam.le)
          _ = μ.real (U ∩ M) ^ lam⁻¹ * (S ^ lam) ^ lam⁻¹ :=
                Real.mul_rpow hμ_pos.le (Real.rpow_pos_of_pos hS_pos lam).le
          _ = μ.real (U ∩ M) ^ lam⁻¹ * S := by rw [Real.rpow_rpow_inv hS_pos.le hlam.ne']
      exact hup.trans_lt hlt

/-- **Sharp $L^\lambda$-norm limit on a compact set.**
For a continuous strictly positive function `f` on a compact measurable set `M` of finite
`μ`-measure with full relative support, `(∫ x in M, f x ^ lam ∂μ) ^ lam⁻¹` converges as `lam → ∞`
to `sSup (f '' M)`. -/
theorem tendsto_setIntegral_rpow_inv_atTop (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M)
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (hf_pos : ∀ x ∈ M, 0 < f x) :
    Tendsto (fun lam : ℝ ↦ (∫ x in M, f x ^ lam ∂μ) ^ lam⁻¹) atTop (𝓝 (sSup (f '' M))) := by
  simpa [univ_inter] using
    tendsto_setIntegral_rpow_inv_atTop_of_isOpen hM hM_meas hpos hf_cont hf_pos isOpen_univ

/-- Natural-number sequence version of `tendsto_setIntegral_rpow_inv_atTop_of_isOpen`. -/
theorem tendsto_setIntegral_pow_inv_atTop_of_isOpen (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M)
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (hf_pos : ∀ x ∈ M, 0 < f x)
    {U : Set X} (hU : IsOpen U) :
    Tendsto (fun n : ℕ ↦ (∫ x in U ∩ M, f x ^ n ∂μ) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (sSup (f '' (U ∩ M)))) := by
  simpa only [Function.comp_def, Real.rpow_natCast] using
    (tendsto_setIntegral_rpow_inv_atTop_of_isOpen hM hM_meas hpos hf_cont hf_pos hU).comp
      tendsto_natCast_atTop_atTop

/-- Natural-number sequence version of `tendsto_setIntegral_rpow_inv_atTop`. -/
theorem tendsto_setIntegral_pow_inv_atTop (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M)
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (hf_pos : ∀ x ∈ M, 0 < f x) :
    Tendsto (fun n : ℕ ↦ (∫ x in M, f x ^ n ∂μ) ^ (n : ℝ)⁻¹) atTop (𝓝 (sSup (f '' M))) := by
  simpa only [Function.comp_def, Real.rpow_natCast] using
    (tendsto_setIntegral_rpow_inv_atTop hM hM_meas hpos hf_cont hf_pos).comp
      tendsto_natCast_atTop_atTop

end LpNormLimit

/-! ### Laplace unique-maximizer Dirac concentration -/

section LaplaceDiracConcentration

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {μ : Measure X} {M : Set X}

private theorem setIntegral_rpow_pos (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M)
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (hf_pos : ∀ x ∈ M, 0 < f x)
    {s : X} (hs : s ∈ M) (lam : ℝ) : 0 < ∫ x in M, f x ^ lam ∂μ :=
  hpos.setIntegral_pos_of_nonneg_of_exists_pos hM_meas
    (integrableOn_rpow_of_continuousOn_pos hM hM_meas hf_cont hf_pos lam)
    (hf_cont.rpow_const fun x hx ↦ Or.inl (hf_pos x hx).ne')
    (fun x hx ↦ (Real.rpow_pos_of_pos (hf_pos x hx) lam).le)
    ⟨s, hs, Real.rpow_pos_of_pos (hf_pos s hs) lam⟩

/-- **Laplace strict-sublevel tail decay.**
For a continuous strictly positive function `f` on a compact measurable set `M` of finite
`μ`-measure with full relative support, any point `s ∈ M`, and any `ε > 0`, the ratio of the
`f ^ lam`-weighted integral over the strict sublevel set `{x ∈ M | f x < f s - ε}` to the full
integral over `M` tends to `0` as `lam → ∞`. -/
theorem tendsto_div_setIntegral_strictSublevel_atTop (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M)
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (hf_pos : ∀ x ∈ M, 0 < f x)
    {s : X} (hs : s ∈ M) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun lam : ℝ ↦
      (∫ x in {x ∈ M | f x < f s - ε}, f x ^ lam ∂μ) / (∫ x in M, f x ^ lam ∂μ))
      atTop (𝓝 0) := by
  let A : Set X := {x ∈ M | f x < f s - ε}
  rcases A.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀M, hx₀lt⟩
  · simp [A, hemp]
  · let r : ℝ := f s - ε
    have hr_pos : 0 < r := (hf_pos x₀ hx₀M).trans hx₀lt
    have hr_lt : r < f s := sub_lt_self (f s) hε
    let c : ℝ := (r + f s) / 2
    have hrc : r < c := by dsimp only [c]; linarith
    have hc_pos : 0 < c := hr_pos.trans hrc
    have hc_lt : c < f s := by dsimp only [c]; linarith
    have hA_sub : A ⊆ M := fun _ hx ↦ hx.1
    have hA_meas : MeasurableSet A := measurableSet_strictSublevel hM_meas hf_cont r
    obtain ⟨V, hV_open, hsV, hV_sub⟩ :=
      mem_nhdsWithin.1 (hf_cont s hs (isOpen_Ioi.mem_nhds hc_lt))
    have hV_meas : MeasurableSet (V ∩ M) := hV_open.measurableSet.inter hM_meas
    have hμV_pos : 0 < μ.real (V ∩ M) := hpos.measureReal_inter_pos hV_open ⟨s, hsV, hs⟩
    have hq_pos : 0 < r / c := div_pos hr_pos hc_pos
    have hq_lt_one : r / c < 1 := (div_lt_one hc_pos).2 hrc
    have hlim : Tendsto (fun lam : ℝ ↦ (μ.real A / μ.real (V ∩ M)) * (r / c) ^ lam)
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_atTop_of_base_lt_one (r / c) (by linarith) hq_lt_one).const_mul
        (μ.real A / μ.real (V ∩ M))
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      exact div_nonneg
        (setIntegral_nonneg hA_meas fun x hx ↦ (Real.rpow_pos_of_pos (hf_pos x hx.1) lam).le)
        (setIntegral_rpow_pos hM hM_meas hpos hf_cont hf_pos hs lam).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hnum : ∫ x in A, f x ^ lam ∂μ ≤ μ.real A * r ^ lam :=
        setIntegral_rpow_le_mul_rpow hM hM_meas hf_cont hf_pos hA_sub hA_meas hlam.le
          fun _ hx ↦ hx.2.le
      have hden : μ.real (V ∩ M) * c ^ lam ≤ ∫ x in M, f x ^ lam ∂μ :=
        (mul_rpow_le_setIntegral_rpow hM hM_meas hf_cont hf_pos inter_subset_right hV_meas
          hc_pos.le hlam.le fun _ hx ↦ le_of_lt (hV_sub hx)).trans
          (setIntegral_rpow_mono_set hM hM_meas hf_cont hf_pos inter_subset_right Subset.rfl
            hM_meas lam)
      calc
        (∫ x in A, f x ^ lam ∂μ) / (∫ x in M, f x ^ lam ∂μ)
            ≤ (μ.real A * r ^ lam) / (μ.real (V ∩ M) * c ^ lam) :=
              div_le_div₀ (mul_nonneg measureReal_nonneg (Real.rpow_pos_of_pos hr_pos lam).le)
                hnum (mul_pos hμV_pos (Real.rpow_pos_of_pos hc_pos lam)) hden
        _ = (μ.real A / μ.real (V ∩ M)) * (r / c) ^ lam := by
              rw [Real.div_rpow hr_pos.le hc_pos.le, mul_div_mul_comm]

/-- **Laplace neighborhood-complement tail decay.**
If `s ∈ M` is the unique maximizer of a continuous strictly positive function `f` on a compact
measurable set `M` of finite `μ`-measure with full relative support, then for every open
neighborhood `U` of `s`, the `f ^ lam`-weighted mass outside `U` divided by the total mass over `M`
tends to `0` as `lam → ∞`. -/
theorem tendsto_div_setIntegral_diff_atTop (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M)
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (hf_pos : ∀ x ∈ M, 0 < f x)
    {s : X} (hs : s ∈ M) (hmax : ∀ x ∈ M, x ≠ s → f x < f s)
    {U : Set X} (hU : IsOpen U) (hsU : s ∈ U) :
    Tendsto (fun lam : ℝ ↦ (∫ x in M \ U, f x ^ lam ∂μ) / (∫ x in M, f x ^ lam ∂μ))
      atTop (𝓝 0) := by
  rcases (M \ U).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨x₀, hx₀K, hx₀max⟩ := (hM.diff hU).exists_isMaxOn hne (hf_cont.mono sdiff_subset)
    have hlt : f x₀ < f s := hmax x₀ hx₀K.1 fun heq ↦ hx₀K.2 (heq ▸ hsU)
    let ε : ℝ := (f s - f x₀) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let A : Set X := {x ∈ M | f x < f s - ε}
    have hK_sub_A : M \ U ⊆ A := fun x hx ↦
      ⟨hx.1, by have hle : f x ≤ f x₀ := hx₀max hx; dsimp only [ε]; linarith⟩
    have hK_meas : MeasurableSet (M \ U) := hM_meas.diff hU.measurableSet
    have hA_meas : MeasurableSet A := measurableSet_strictSublevel hM_meas hf_cont (f s - ε)
    have hlim := tendsto_div_setIntegral_strictSublevel_atTop hM hM_meas hpos hf_cont hf_pos hs hε
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      exact div_nonneg
        (setIntegral_nonneg hK_meas fun x hx ↦ (Real.rpow_pos_of_pos (hf_pos x hx.1) lam).le)
        (setIntegral_rpow_pos hM hM_meas hpos hf_cont hf_pos hs lam).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
      exact div_le_div_of_nonneg_right
        (setIntegral_rpow_mono_set hM hM_meas hf_cont hf_pos hK_sub_A (fun _ hx ↦ hx.1)
          hA_meas lam)
        (setIntegral_rpow_pos hM hM_meas hpos hf_cont hf_pos hs lam).le

/-- **Laplace unique-maximizer Dirac concentration (Banach-space form).**
Let `M` be a compact measurable set of finite `μ`-measure with full relative support, and let
`f : X → ℝ` be continuous and strictly positive on `M` with unique maximizer `s ∈ M`. Then for
every real Banach space `F` and every observable `g : X → F` continuous on `M`, the `f ^ lam`-
weighted Bochner average of `g` over `M` converges to `g s` as `lam → ∞`. -/
theorem tendsto_inv_setIntegral_rpow_smul_atTop
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : HasRelOpenPosMeasure μ M) {f : X → ℝ} (hf_cont : ContinuousOn f M)
    (hf_pos : ∀ x ∈ M, 0 < f x) {s : X} (hs : s ∈ M)
    (hmax : ∀ x ∈ M, x ≠ s → f x < f s) {g : X → F} (hg_cont : ContinuousOn g M) :
    Tendsto (fun lam : ℝ ↦ (∫ x in M, f x ^ lam ∂μ)⁻¹ • ∫ x in M, f x ^ lam • g x ∂μ)
      atTop (𝓝 (g s)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hgs_cont : ContinuousOn (fun x ↦ g x - g s) M := hg_cont.sub continuousOn_const
  obtain ⟨C₀, hC₀⟩ := hM.exists_bound_of_continuousOn hgs_cont
  let C : ℝ := max C₀ 0
  have hC_bound : ∀ x ∈ M, ‖g x - g s‖ ≤ C := fun x hx ↦ (hC₀ x hx).trans (le_max_left C₀ 0)
  obtain ⟨U, hU_open, hsU, hU_sub⟩ :=
    mem_nhdsWithin.1 (hg_cont s hs (Metric.ball_mem_nhds (g s) (half_pos hδ)))
  have htail : Tendsto (fun lam : ℝ ↦
      C * ((∫ x in M \ U, f x ^ lam ∂μ) / (∫ x in M, f x ^ lam ∂μ))) atTop (𝓝 0) := by
    simpa using (tendsto_div_setIntegral_diff_atTop hM hM_meas hpos hf_cont hf_pos hs hmax
      hU_open hsU).const_mul C
  filter_upwards [eventually_gt_atTop (0 : ℝ), htail.eventually (gt_mem_nhds (half_pos hδ))] with
    lam _ htail_lt
  let Z : ℝ := ∫ x in M, f x ^ lam ∂μ
  have hZ_pos : 0 < Z := setIntegral_rpow_pos hM hM_meas hpos hf_cont hf_pos hs lam
  have hf_cont_lam : ContinuousOn (fun x ↦ f x ^ lam) M :=
    hf_cont.rpow_const fun x hx ↦ Or.inl (hf_pos x hx).ne'
  have hf_int : IntegrableOn (fun x ↦ f x ^ lam) M μ :=
    integrableOn_of_continuousOn_isCompact hM hM_meas hf_cont_lam
  have hfg_int : IntegrableOn (fun x ↦ f x ^ lam • g x) M μ :=
    integrableOn_of_continuousOn_isCompact hM hM_meas (hf_cont_lam.smul hg_cont)
  have hfgs_int : IntegrableOn (fun x ↦ f x ^ lam • g s) M μ :=
    integrableOn_of_continuousOn_isCompact hM hM_meas (hf_cont_lam.smul continuousOn_const)
  have hnorm_int : IntegrableOn (fun x ↦ f x ^ lam * ‖g x - g s‖) M μ :=
    integrableOn_of_continuousOn_isCompact hM hM_meas (hf_cont_lam.mul hgs_cont.norm)
  have hdiff_eq : Z⁻¹ • (∫ x in M, f x ^ lam • g x ∂μ) - g s =
      Z⁻¹ • ∫ x in M, f x ^ lam • (g x - g s) ∂μ := by
    have hsub : ∫ x in M, f x ^ lam • (g x - g s) ∂μ =
        (∫ x in M, f x ^ lam • g x ∂μ) - Z • g s := by
      simp_rw [smul_sub]
      rw [integral_sub hfg_int hfgs_int, integral_smul_const]
    rw [hsub, smul_sub, smul_smul, inv_mul_cancel₀ hZ_pos.ne', one_smul]
  have hsplit : ∫ x in M, f x ^ lam * ‖g x - g s‖ ∂μ =
      (∫ x in U ∩ M, f x ^ lam * ‖g x - g s‖ ∂μ) +
        ∫ x in M \ U, f x ^ lam * ‖g x - g s‖ ∂μ := by
    have hunion : (U ∩ M) ∪ (M \ U) = M := by
      ext x
      by_cases hxU : x ∈ U <;> simp [hxU]
    have hdisj : Disjoint (U ∩ M) (M \ U) := Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx2.2 hx1.1
    nth_rw 1 [← hunion]
    exact setIntegral_union hdisj (hM_meas.diff hU_open.measurableSet)
      (hnorm_int.mono_set inter_subset_right) (hnorm_int.mono_set sdiff_subset)
  have hpart1 : ∫ x in U ∩ M, f x ^ lam * ‖g x - g s‖ ∂μ ≤ (δ / 2) * Z := by
    calc
      ∫ x in U ∩ M, f x ^ lam * ‖g x - g s‖ ∂μ
          ≤ ∫ x in U ∩ M, (δ / 2) * f x ^ lam ∂μ := by
            refine setIntegral_mono_on (hnorm_int.mono_set inter_subset_right)
              ((hf_int.mono_set inter_subset_right).const_mul (δ / 2))
              (hU_open.measurableSet.inter hM_meas) fun x hx ↦ ?_
            have hdist : ‖g x - g s‖ < δ / 2 := by simpa [dist_eq_norm] using hU_sub hx
            rw [mul_comm (δ / 2)]
            exact mul_le_mul_of_nonneg_left hdist.le
              (Real.rpow_pos_of_pos (hf_pos x hx.2) lam).le
      _ = (δ / 2) * ∫ x in U ∩ M, f x ^ lam ∂μ := integral_const_mul (δ / 2) _
      _ ≤ (δ / 2) * Z := mul_le_mul_of_nonneg_left
            (setIntegral_rpow_mono_set hM hM_meas hf_cont hf_pos inter_subset_right Subset.rfl
              hM_meas lam)
            (half_pos hδ).le
  have hpart2 : ∫ x in M \ U, f x ^ lam * ‖g x - g s‖ ∂μ ≤ C * ∫ x in M \ U, f x ^ lam ∂μ := by
    calc
      ∫ x in M \ U, f x ^ lam * ‖g x - g s‖ ∂μ
          ≤ ∫ x in M \ U, C * f x ^ lam ∂μ := by
            refine setIntegral_mono_on (hnorm_int.mono_set sdiff_subset)
              ((hf_int.mono_set sdiff_subset).const_mul C)
              (hM_meas.diff hU_open.measurableSet) fun x hx ↦ ?_
            rw [mul_comm C]
            exact mul_le_mul_of_nonneg_left (hC_bound x hx.1)
              (Real.rpow_pos_of_pos (hf_pos x hx.1) lam).le
      _ = C * ∫ x in M \ U, f x ^ lam ∂μ := integral_const_mul C _
  have hnorm_le : ‖∫ x in M, f x ^ lam • (g x - g s) ∂μ‖ ≤
      ∫ x in M, f x ^ lam * ‖g x - g s‖ ∂μ := by
    calc
      ‖∫ x in M, f x ^ lam • (g x - g s) ∂μ‖
          ≤ ∫ x in M, ‖f x ^ lam • (g x - g s)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x in M, f x ^ lam * ‖g x - g s‖ ∂μ :=
            setIntegral_congr_fun hM_meas fun x hx ↦ by
              rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (hf_pos x hx) lam).le]
  rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hZ_pos.le)]
  have hbound : Z⁻¹ * ‖∫ x in M, f x ^ lam • (g x - g s) ∂μ‖ ≤
      δ / 2 + C * ((∫ x in M \ U, f x ^ lam ∂μ) / Z) := by
    calc
      Z⁻¹ * ‖∫ x in M, f x ^ lam • (g x - g s) ∂μ‖
          ≤ Z⁻¹ * ((δ / 2) * Z + C * ∫ x in M \ U, f x ^ lam ∂μ) :=
            mul_le_mul_of_nonneg_left (hnorm_le.trans (hsplit ▸ add_le_add hpart1 hpart2))
              (inv_nonneg.2 hZ_pos.le)
      _ = δ / 2 + C * ((∫ x in M \ U, f x ^ lam ∂μ) / Z) := by field_simp [hZ_pos.ne']
  linarith

/-- **Laplace unique-maximizer Dirac concentration (scalar form).**
For a continuous strictly positive function `f : X → ℝ` on a compact measurable set `M` of finite
`μ`-measure with full relative support and unique maximizer `s ∈ M`, and any continuous scalar
observable `g : X → ℝ` on `M`, the ratio `(∫ x in M, g x * f x ^ lam ∂μ) / (∫ x in M, f x ^ lam ∂μ)`
converges to `g s` as `lam → ∞`. -/
theorem tendsto_setIntegral_mul_rpow_div_atTop (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M)
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (hf_pos : ∀ x ∈ M, 0 < f x)
    {s : X} (hs : s ∈ M) (hmax : ∀ x ∈ M, x ≠ s → f x < f s)
    {g : X → ℝ} (hg_cont : ContinuousOn g M) :
    Tendsto (fun lam : ℝ ↦ (∫ x in M, g x * f x ^ lam ∂μ) / (∫ x in M, f x ^ lam ∂μ))
      atTop (𝓝 (g s)) := by
  refine (tendsto_inv_setIntegral_rpow_smul_atTop hM hM_meas hpos hf_cont hf_pos hs hmax
    hg_cont).congr fun lam ↦ ?_
  simp only [smul_eq_mul, div_eq_inv_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (f x ^ lam) (g x))

/-- Natural-number sequence version of `tendsto_inv_setIntegral_rpow_smul_atTop`. -/
theorem tendsto_inv_setIntegral_pow_smul_atTop
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hM : IsCompact M) (hM_meas : MeasurableSet M) [IsFiniteMeasure (μ.restrict M)]
    (hpos : HasRelOpenPosMeasure μ M) {f : X → ℝ} (hf_cont : ContinuousOn f M)
    (hf_pos : ∀ x ∈ M, 0 < f x) {s : X} (hs : s ∈ M)
    (hmax : ∀ x ∈ M, x ≠ s → f x < f s) {g : X → F} (hg_cont : ContinuousOn g M) :
    Tendsto (fun n : ℕ ↦ (∫ x in M, f x ^ n ∂μ)⁻¹ • ∫ x in M, f x ^ n • g x ∂μ)
      atTop (𝓝 (g s)) := by
  simpa only [Function.comp_def, Real.rpow_natCast] using
    (tendsto_inv_setIntegral_rpow_smul_atTop hM hM_meas hpos hf_cont hf_pos hs hmax hg_cont).comp
      tendsto_natCast_atTop_atTop

/-- Natural-number sequence version of `tendsto_setIntegral_mul_rpow_div_atTop`. -/
theorem tendsto_setIntegral_mul_pow_div_atTop (hM : IsCompact M) (hM_meas : MeasurableSet M)
    [IsFiniteMeasure (μ.restrict M)] (hpos : HasRelOpenPosMeasure μ M)
    {f : X → ℝ} (hf_cont : ContinuousOn f M) (hf_pos : ∀ x ∈ M, 0 < f x)
    {s : X} (hs : s ∈ M) (hmax : ∀ x ∈ M, x ≠ s → f x < f s)
    {g : X → ℝ} (hg_cont : ContinuousOn g M) :
    Tendsto (fun n : ℕ ↦ (∫ x in M, g x * f x ^ n ∂μ) / (∫ x in M, f x ^ n ∂μ))
      atTop (𝓝 (g s)) := by
  simpa only [Function.comp_def, Real.rpow_natCast] using
    (tendsto_setIntegral_mul_rpow_div_atTop hM hM_meas hpos hf_cont hf_pos hs hmax hg_cont).comp
      tendsto_natCast_atTop_atTop

end LaplaceDiracConcentration

end MeasureTheory
