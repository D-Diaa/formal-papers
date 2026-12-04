module

public import PaperLib.MeasureTheory.MeasurableSpace.UniversallyMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableLIntegral

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import PaperLib.MeasureTheory.Constructions.FilippovSelection
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding
import TauCeti.MeasureTheory.MeasurableSpace.Uniformization

/-!
# Universally Measurable Functions and Transition Kernels

This module develops universally measurable functions, universally measurable transition kernels,
slice measurability, parameterized pushforwards, independent kernel products, and mixed
Borel/universally-measurable kernel compositions across arbitrary measurable spaces:

- Measurability characterizations of `Measurable[universallyMeasurable α]` via
  `MeasureTheory.NullMeasurable` across all finite measures, almost-everywhere gluing,
  almost-everywhere measurability into countably generated spaces (`CountablyGenerated`, including
  `CountablyGenerated (ProbabilityMeasure α)` and `MeasurableEq (ProbabilityMeasure α)` via
  `TauCeti.MeasureTheory.probabilityMeasureCode`), and preservation of null sets, Lebesgue
  integrals, and pushforwards under `MeasureTheory.Measure.toUniversallyMeasurable`.
- Product and Pi lattice inclusions (`MeasurableSpace.prod_universallyMeasurable_le`,
  `MeasurableSpace.pi_universallyMeasurable_le`) and vertical/horizontal slice invariance for
  `MeasureTheory.UniversallyMeasurableSet`.
- Universally measurable Jankov–von Neumann uniformization
  (`MeasureTheory.AnalyticSet.exists_universallyMeasurable_uniformization`), Suslin's Borel graph
  theorem (`MeasureTheory.exists_measurable_of_singleValued_analyticSet`), and arbitrary-set
  pushforward evaluation on Polish Borel spaces (`MeasureTheory.Measure.map_apply_eq_of_polish`).
- Canonical universal extension `ProbabilityTheory.Kernel.toUniversallyMeasurable` of any
  $s$-finite universally measurable kernel `Kernel[universallyMeasurable α] α β` to
  `Kernel[universallyMeasurable α, universallyMeasurable β] α β`, preserving finiteness, Markov,
  and $s$-finiteness properties.
- Fubini slice measurability
  (`ProbabilityTheory.Kernel.measurable_universallyMeasurable_prodMk_apply`), parameterized
  pushforwards (`ProbabilityTheory.Kernel.mapUnivProd`), independent kernel products
  (`ProbabilityTheory.Kernel.univProd`), mixed Borel/universally-measurable kernel compositions
  (`ProbabilityTheory.Kernel.univCompKernel`, `ProbabilityTheory.Kernel.compUniv`), and
  universally measurable probability-measure kernels (`ProbabilityTheory.Kernel.ofUnivProba`).

## Main declarations

- `MeasureTheory.measurable_to_universallyMeasurable_iff`,
  `MeasureTheory.measurable_universallyMeasurable_iff_forall_nullMeasurable`,
  `MeasureTheory.measurable_universallyMeasurable_of_forall_ae_eq`,
  `MeasureTheory.aemeasurable_of_measurable_universallyMeasurable`,
  `MeasureTheory.ProbabilityMeasure.instCountablyGenerated`,
  `MeasureTheory.ProbabilityMeasure.instMeasurableEq`,
  `MeasureTheory.isSFinite_toUniversallyMeasurable`,
  `MeasureTheory.ae_toUniversallyMeasurable_iff`,
  `MeasureTheory.ae_eq_toUniversallyMeasurable_iff`,
  `MeasureTheory.lintegral_toUniversallyMeasurable_of_aemeasurable`,
  `MeasureTheory.lintegral_toUniversallyMeasurable`,
  `MeasureTheory.map_toUniversallyMeasurable_of_measurable`,
  `MeasureTheory.map_toUniversallyMeasurable`: measurability criteria, almost-everywhere
  measurability, and measure-extension calculus for universally measurable maps.
- `MeasureTheory.UniversallyMeasurableSet.prod_mk_left`,
  `MeasureTheory.UniversallyMeasurableSet.prod_mk_right`,
  `MeasurableSpace.prod_universallyMeasurable_le`,
  `MeasurableSpace.pi_universallyMeasurable_le`: product and Pi closure laws for universal
  $\sigma$-algebras.
- `MeasureTheory.AnalyticSet.exists_universallyMeasurable_uniformization`,
  `MeasureTheory.exists_measurable_of_singleValued_analyticSet`,
  `MeasureTheory.exists_measurable_of_singleValued_measurableSet`,
  `MeasureTheory.Measure.map_apply_eq_of_polish`: universally measurable uniformization, Suslin's
  Borel graph theorem, and arbitrary-set pushforward identity on Polish Borel spaces.
- `ProbabilityTheory.Kernel.toUniversallyMeasurable`,
  `ProbabilityTheory.Kernel.toUniversallyMeasurable_def`,
  `ProbabilityTheory.Kernel.toUniversallyMeasurable_apply`,
  `ProbabilityTheory.Kernel.toUniversallyMeasurable_apply_set`,
  `ProbabilityTheory.Kernel.trim_toUniversallyMeasurable`,
  `ProbabilityTheory.Kernel.measurable_universallyMeasurable_prodMk_apply`,
  `ProbabilityTheory.Kernel.mapUnivProd`, `ProbabilityTheory.Kernel.mapUnivProd_def`,
  `ProbabilityTheory.Kernel.mapUnivProd_apply`,
  `ProbabilityTheory.Kernel.mapUnivProd_apply_set`,
  `ProbabilityTheory.Kernel.lintegral_mapUnivProd`,
  `ProbabilityTheory.Kernel.lintegral_mapUnivProd_univ`,
  `ProbabilityTheory.Kernel.mapUnivProd_apply_eq_map`,
  `ProbabilityTheory.Kernel.univProd`, `ProbabilityTheory.Kernel.univProd_apply`,
  `ProbabilityTheory.Kernel.univCompKernel`, `ProbabilityTheory.Kernel.univCompKernel_apply`,
  `ProbabilityTheory.Kernel.lintegral_univCompKernel`,
  `ProbabilityTheory.Kernel.measurable_lintegral_univ_kernel`,
  `ProbabilityTheory.Kernel.measurable_lintegral_univ_kernel_univ`,
  `ProbabilityTheory.Kernel.compUniv`, `ProbabilityTheory.Kernel.compUniv_apply`,
  `ProbabilityTheory.Kernel.lintegral_compUniv`,
  `ProbabilityTheory.Kernel.lintegral_compUniv_univ`,
  `ProbabilityTheory.Kernel.ofUnivProba`, `ProbabilityTheory.Kernel.ofUnivProba_def`,
  `ProbabilityTheory.Kernel.ofUnivProba_apply`: universally measurable transition kernels, slice
  measurability, parameterized pushforwards, independent products, kernel compositions, and
  `ProbabilityMeasure`-valued kernels.
-/

@[expose] public section

open Filter MeasurableSpace MeasureTheory Preorder Set
open scoped ENNReal ProbabilityTheory symmDiff

/-! ### Universal measurability criteria and product $\sigma$-algebra inclusions -/

section UniversalMeasurabilityCriteria

namespace MeasureTheory

variable {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]

/-- A map $f : \alpha \to \beta$ is measurable from $(\alpha, \mathcal{M}_\alpha^{\mathrm{u}})$ to
$(\beta, \mathcal{M}_\beta^{\mathrm{u}})$ if and only if it is measurable from
$(\alpha, \mathcal{M}_\alpha^{\mathrm{u}})$ to $(\beta, \mathcal{M}_\beta)$. -/
theorem measurable_to_universallyMeasurable_iff {f : α → β} :
    @Measurable α β (universallyMeasurable α) (universallyMeasurable β) f ↔
      @Measurable α β (universallyMeasurable α) mβ f := by
  refine ⟨fun hf ↦ hf.mono le_rfl (le_universallyMeasurable β), fun hf ↦ ?_⟩
  have hf' := @Measurable.universallyMeasurable α β (universallyMeasurable α) mβ f hf
  rwa [universallyMeasurable_idem] at hf'

/-- A map $f : \alpha \to \beta$ is measurable with respect to the universal $\sigma$-algebra
`universallyMeasurable α` if and only if it is `NullMeasurable f μ` for every finite measure $\mu$
on $(\alpha, \mathcal{M}_\alpha)$. -/
theorem measurable_universallyMeasurable_iff_forall_nullMeasurable {f : α → β} :
    @Measurable α β (universallyMeasurable α) mβ f ↔
      ∀ (μ : Measure α) [IsFiniteMeasure μ], NullMeasurable f μ := by
  refine ⟨fun hf μ _ s hs ↦ hf hs μ, fun h s hs μ _ ↦ h μ hs⟩

/-- If $f : \alpha \to \beta$ agrees $\mu$-almost everywhere with a
`universallyMeasurable α`-measurable function for every finite measure $\mu$ on $\alpha$, then $f$
itself is `universallyMeasurable α`-measurable. -/
theorem measurable_universallyMeasurable_of_forall_ae_eq {f : α → β}
    (h : ∀ (μ : Measure α) [IsFiniteMeasure μ],
      ∃ g : α → β, @Measurable α β (universallyMeasurable α) mβ g ∧ f =ᵐ[μ] g) :
    @Measurable α β (universallyMeasurable α) mβ f := by
  rw [measurable_universallyMeasurable_iff_forall_nullMeasurable]
  intro μ _ s hs
  obtain ⟨g, hg, hfg⟩ := h μ
  refine (hg hs μ).congr ?_
  filter_upwards [hfg] with x hx
  simp only [Set.mem_preimage, hx]

/-- Every `universallyMeasurable α`-measurable map into a countably generated measurable space is
`AEMeasurable` with respect to any $s$-finite measure on $(\alpha, \mathcal{M}_\alpha)$. -/
theorem aemeasurable_of_measurable_universallyMeasurable [CountablyGenerated β] {f : α → β}
    (hf : @Measurable α β (universallyMeasurable α) mβ f) (μ : Measure α) [SFinite μ] :
    AEMeasurable f μ :=
  NullMeasurable.aemeasurable fun _ hs ↦ UniversallyMeasurableSet.nullMeasurableSet (hf hs) μ

/-- On any countably generated measurable space `α`, the Giry $\sigma$-algebra on
`ProbabilityMeasure α` is countably generated. -/
public scoped instance ProbabilityMeasure.instCountablyGenerated [CountablyGenerated α] :
    CountablyGenerated (ProbabilityMeasure α) := by
  have h : (inferInstance : MeasurableSpace (ProbabilityMeasure α)) =
      MeasurableSpace.comap
        (TauCeti.MeasureTheory.probabilityMeasureCode (α := α)) inferInstance :=
    TauCeti.MeasureTheory.measurableSpace_probabilityMeasure_eq_comap_probabilityMeasureCode
  have hcg := CountablyGenerated.comap (TauCeti.MeasureTheory.probabilityMeasureCode (α := α))
  obtain ⟨b, hb, hgen⟩ := hcg.isCountablyGenerated
  exact ⟨⟨b, hb, h.trans hgen⟩⟩

/-- On any countably generated measurable space `α`, `ProbabilityMeasure α` has a measurable
diagonal (`MeasurableEq`). -/
public scoped instance ProbabilityMeasure.instMeasurableEq [CountablyGenerated α] :
    MeasurableEq (ProbabilityMeasure α) where
  measurableSet_diagonal := by
    have hdiag : Set.diagonal (ProbabilityMeasure α) =
        ⋂ s : TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex α,
          {p : ProbabilityMeasure α × ProbabilityMeasure α |
            (p.1 : Measure α) s.1 = (p.2 : Measure α) s.1} := by
      ext ⟨P, Q⟩
      simp only [Set.mem_diagonal_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h s ↦ by rw [h], fun h ↦
        TauCeti.MeasureTheory.probabilityMeasureCode_injective
          (funext fun s ↦ by
            simpa only [TauCeti.MeasureTheory.probabilityMeasureCode_apply] using h s)⟩
    rw [hdiag]
    refine MeasurableSet.iInter fun s ↦ ?_
    exact measurableSet_eq_fun
      ((Measure.measurable_coe
        (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)).comp
        (measurable_subtype_coe.comp measurable_fst))
      ((Measure.measurable_coe
        (TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)).comp
        (measurable_subtype_coe.comp measurable_snd))

/-- If $\mu$ is an $s$-finite measure on $(\alpha, \mathcal{M}_\alpha)$, then
`μ.toUniversallyMeasurable` is $s$-finite on `(α, universallyMeasurable α)`. -/
instance isSFinite_toUniversallyMeasurable (μ : Measure α) [SFinite μ] :
    @SFinite α (universallyMeasurable α) μ.toUniversallyMeasurable := by
  let νs : ℕ → @Measure α (universallyMeasurable α) :=
    fun n ↦ (sfiniteSeq μ n).toUniversallyMeasurable
  have hfin : ∀ n, @IsFiniteMeasure α (universallyMeasurable α) (νs n) := fun n ↦
    isFiniteMeasure_toUniversallyMeasurable (sfiniteSeq μ n)
  refine ⟨νs, hfin, ?_⟩
  refine (eq_toUniversallyMeasurable_of_forall_measurableSet fun s hs ↦ ?_).symm
  rw [@Measure.sum_apply_of_countable α ℕ (universallyMeasurable α) _ _ s]
  simp only [νs, toUniversallyMeasurable_apply_of_measurableSet _ hs]
  rw [← @Measure.sum_apply_of_countable α ℕ mα _ _ s, sum_sfiniteSeq μ]

omit mβ in
/-- Almost-everywhere properties with respect to `μ.toUniversallyMeasurable` coincide with those
with respect to `μ`. -/
@[simp]
theorem ae_toUniversallyMeasurable_iff (μ : Measure α) [SFinite μ] (p : α → Prop) :
    (∀ᵐ a ∂μ.toUniversallyMeasurable, p a) ↔ ∀ᵐ a ∂μ, p a := by
  simp only [ae_iff, toUniversallyMeasurable_apply]

omit mβ in
/-- Almost-everywhere equality with respect to `μ.toUniversallyMeasurable` coincides with
almost-everywhere equality with respect to `μ`. -/
@[simp]
theorem ae_eq_toUniversallyMeasurable_iff (μ : Measure α) [SFinite μ] {f g : α → β} :
    f =ᵐ[μ.toUniversallyMeasurable] g ↔ f =ᵐ[μ] g :=
  ae_toUniversallyMeasurable_iff μ (fun a ↦ f a = g a)

omit mβ in
/-- Lebesgue integration against `μ.toUniversallyMeasurable` coincides with Lebesgue integration
against `μ` for every `μ`-almost everywhere measurable nonnegative function. -/
theorem lintegral_toUniversallyMeasurable_of_aemeasurable (μ : Measure α) [SFinite μ]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ a, f a ∂μ.toUniversallyMeasurable = ∫⁻ a, f a ∂μ := by
  have hfg : f =ᵐ[μ.toUniversallyMeasurable] hf.mk f :=
    (ae_eq_toUniversallyMeasurable_iff μ).mpr hf.ae_eq_mk
  rw [lintegral_congr_ae hfg, lintegral_congr_ae hf.ae_eq_mk]
  calc
    ∫⁻ a, hf.mk f a ∂μ.toUniversallyMeasurable
        = ∫⁻ a, hf.mk f a ∂(μ.toUniversallyMeasurable.trim (le_universallyMeasurable α)) :=
          (lintegral_trim (le_universallyMeasurable α) hf.measurable_mk).symm
    _ = ∫⁻ a, hf.mk f a ∂μ := by rw [trim_toUniversallyMeasurable]

omit mβ in
/-- Lebesgue integration of any `universallyMeasurable α`-measurable function against
`μ.toUniversallyMeasurable` coincides with Lebesgue integration against `μ`. -/
theorem lintegral_toUniversallyMeasurable (μ : Measure α) [SFinite μ] {f : α → ℝ≥0∞}
    (hf : @Measurable α ℝ≥0∞ (universallyMeasurable α) inferInstance f) :
    ∫⁻ a, f a ∂μ.toUniversallyMeasurable = ∫⁻ a, f a ∂μ :=
  lintegral_toUniversallyMeasurable_of_aemeasurable μ
    (aemeasurable_of_measurable_universallyMeasurable hf μ)

/-- Pushing forward `μ.toUniversallyMeasurable` along an ambient measurable map agrees with pushing
forward `μ`. -/
theorem map_toUniversallyMeasurable_of_measurable (μ : Measure α) [SFinite μ] {f : α → β}
    (hf : Measurable f) :
    @Measure.map α β (universallyMeasurable α) mβ f μ.toUniversallyMeasurable = μ.map f := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hf hs,
    @Measure.map_apply α β (universallyMeasurable α) mβ _ _
      (hf.mono (le_universallyMeasurable α) le_rfl) s hs,
    toUniversallyMeasurable_apply]

/-- Pushing forward `μ.toUniversallyMeasurable` along a `universallyMeasurable α`-measurable map
into a countably generated space agrees with pushing forward `μ`. -/
theorem map_toUniversallyMeasurable [CountablyGenerated β] (μ : Measure α) [SFinite μ]
    {f : α → β} (hf : @Measurable α β (universallyMeasurable α) mβ f) :
    @Measure.map α β (universallyMeasurable α) mβ f μ.toUniversallyMeasurable = μ.map f := by
  have hae : AEMeasurable f μ := aemeasurable_of_measurable_universallyMeasurable hf μ
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hae hs,
    @Measure.map_apply α β (universallyMeasurable α) mβ _ _ hf s hs,
    toUniversallyMeasurable_apply]

/-- Every vertical slice of a universally measurable subset of $\alpha \times \beta$ is universally
measurable in $\beta$. -/
theorem UniversallyMeasurableSet.prod_mk_left {s : Set (α × β)}
    (hs : UniversallyMeasurableSet s) (a : α) :
    UniversallyMeasurableSet {b : β | (a, b) ∈ s} :=
  hs.preimage measurable_prodMk_left

/-- Every horizontal slice of a universally measurable subset of $\alpha \times \beta$ is
universally measurable in $\alpha$. -/
theorem UniversallyMeasurableSet.prod_mk_right {s : Set (α × β)}
    (hs : UniversallyMeasurableSet s) (b : β) :
    UniversallyMeasurableSet {a : α | (a, b) ∈ s} :=
  hs.preimage measurable_prodMk_right

private lemma analyticSet_inter {X : Type*} [TopologicalSpace X] [T2Space X]
    {s t : Set X} (hs : AnalyticSet s) (ht : AnalyticSet t) :
    AnalyticSet (s ∩ t) := by
  have h : s ∩ t = ⋂ b : Bool, if b then s else t := by
    ext x
    simp only [mem_inter_iff, mem_iInter, Bool.forall_bool, ↓reduceIte, Bool.false_eq_true]
    exact and_comm
  rw [h]
  exact AnalyticSet.iInter fun b ↦ by split_ifs <;> assumption

/-- **Universally measurable Jankov–von Neumann uniformization**: every analytic relation
`R ⊆ X × Y` from a Hausdorff space `X` with `[OpensMeasurableSpace X]` into a nonempty Borel space
`Y` admits a uniformization `f : X → Y` measurable with respect to `universallyMeasurable X`. -/
theorem AnalyticSet.exists_universallyMeasurable_uniformization {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    {R : Set (X × Y)} (hR : AnalyticSet R) :
    ∃ f : X → Y, @Measurable X Y (universallyMeasurable X) _ f ∧
      ∀ x ∈ Prod.fst '' R, (x, f x) ∈ R := by
  obtain ⟨f, hf, hfR⟩ := hR.exists_measurable_uniformization
  exact ⟨f, hf.mono (generateFrom_analyticSet_le_universallyMeasurable X) le_rfl, hfR⟩

/-- **Suslin's Borel graph theorem** (analytic form): every single-valued analytic relation
`R ⊆ X × Y` between Polish Borel spaces is the graph of a Borel measurable map `r : X → Y`. -/
theorem exists_measurable_of_singleValued_analyticSet {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {R : Set (X × Y)} (hR : AnalyticSet R) (huniq : ∀ x, ∃! y, (x, y) ∈ R) :
    ∃ r : X → Y, Measurable r ∧ ∀ x y, (x, y) ∈ R ↔ r x = y := by
  classical
  let r : X → Y := fun x ↦ (huniq x).choose
  have hr_mem : ∀ x, (x, r x) ∈ R := fun x ↦ (huniq x).choose_spec.1
  have hr_iff : ∀ x y, (x, y) ∈ R ↔ r x = y := fun x y ↦
    ⟨fun hxy ↦ ((huniq x).choose_spec.2 y hxy).symm, fun heq ↦ heq ▸ hr_mem x⟩
  have hpre_ana : ∀ {B : Set Y}, MeasurableSet B → AnalyticSet (r ⁻¹' B) := by
    intro B hB
    have heq : r ⁻¹' B = Prod.fst '' (R ∩ Prod.snd ⁻¹' B) := by
      ext x
      refine ⟨fun hxB ↦ ⟨(x, r x), ⟨hr_mem x, hxB⟩, rfl⟩, ?_⟩
      rintro ⟨⟨x', y⟩, ⟨hxy, hyB⟩, rfl⟩
      exact (hr_iff x' y).mp hxy ▸ hyB
    rw [heq]
    exact (analyticSet_inter hR (measurable_snd hB).analyticSet).image_of_continuous continuous_fst
  refine ⟨r, fun B hB ↦ ?_, hr_iff⟩
  refine IsBiAnalyticSet.measurableSet ⟨hpre_ana hB, ?_⟩
  rw [← preimage_compl]
  exact hpre_ana hB.compl

/-- Every single-valued Borel measurable relation `R ⊆ X × Y` between Polish Borel spaces is the
graph of a Borel measurable map `r : X → Y`. -/
theorem exists_measurable_of_singleValued_measurableSet {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {R : Set (X × Y)} (hR : MeasurableSet R) (huniq : ∀ x, ∃! y, (x, y) ∈ R) :
    ∃ r : X → Y, Measurable r ∧ ∀ x y, (x, y) ∈ R ↔ r x = y :=
  exists_measurable_of_singleValued_analyticSet hR.analyticSet huniq

/-- For any Borel measurable map $f : X \to Y$ between Polish Borel spaces and any finite measure
$\mu$ on $X$, the pushforward outer measure $(\mu.\mathrm{map}\ f)(S)$ equals $\mu(f^{-1}(S))$
for every subset $S \subseteq Y$ (not assumed measurable). -/
theorem Measure.map_apply_eq_of_polish {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y} (hf : Measurable f) (S : Set Y) :
    (μ.map f) S = μ (f ⁻¹' S) := by
  refine le_antisymm ?_ ?_
  · let U : Set X := toMeasurable μ (f ⁻¹' S)
    have hU_meas : MeasurableSet U := measurableSet_toMeasurable μ (f ⁻¹' S)
    have hU_sub : f ⁻¹' S ⊆ U := subset_toMeasurable μ (f ⁻¹' S)
    have hU_eq : μ U = μ (f ⁻¹' S) := measure_toMeasurable (f ⁻¹' S)
    let G : Set (X × Y) := {p : X × Y | f p.1 = p.2}
    have hG_meas : MeasurableSet G :=
      measurableSet_diagonal.preimage ((hf.comp measurable_fst).prodMk measurable_snd)
    have hA : AnalyticSet (f '' Uᶜ) := by
      have himg : Prod.snd '' (G ∩ Uᶜ ×ˢ Set.univ) = f '' Uᶜ := by
        ext y
        refine ⟨?_, fun ⟨x, hxUc, hfx⟩ ↦ ⟨(x, y), ⟨hfx, hxUc, mem_univ _⟩, rfl⟩⟩
        rintro ⟨⟨x, y'⟩, ⟨hfx, hxUc, _⟩, rfl⟩
        exact ⟨x, hxUc, hfx⟩
      rw [← himg]
      exact (analyticSet_inter hG_meas.analyticSet
        (hU_meas.compl.prod MeasurableSet.univ).analyticSet).image_of_continuous continuous_snd
    let C : Set Y := (f '' Uᶜ)ᶜ
    have hC_coana : IsCoanalyticSet C := isCoanalyticSet_compl_of_analyticSet hA
    have hSC : S ⊆ C := fun y hyS ⟨x, hxUc, hfx⟩ ↦ hxUc (hU_sub (by simpa [hfx] using hyS))
    have hfCU : f ⁻¹' C ⊆ U := fun x hxC ↦ by
      by_contra hxUc
      exact hxC ⟨x, hxUc, rfl⟩
    have hC_null : NullMeasurableSet C (μ.map f) :=
      hC_coana.universallyMeasurableSet.nullMeasurableSet (μ.map f)
    obtain ⟨t, ht_meas, hst⟩ := hC_null
    let N : Set Y := toMeasurable (μ.map f) (C ∆ t)
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable (μ.map f) (C ∆ t)
    have hN_zero : (μ.map f) N = 0 := by
      rw [measure_toMeasurable, measure_symmDiff_eq_zero_iff]
      exact hst
    let B₁ : Set Y := t \ N
    let B₂ : Set Y := t ∪ N
    have hB₁_meas : MeasurableSet B₁ := ht_meas.diff hN_meas
    have hB₂_meas : MeasurableSet B₂ := ht_meas.union hN_meas
    have hsub_dt : C ∆ t ⊆ N := subset_toMeasurable (μ.map f) (C ∆ t)
    have hsub₁ : B₁ ⊆ C := fun y hy ↦ by
      by_contra hyC
      exact hy.2 (hsub_dt (Or.inr ⟨hy.1, hyC⟩))
    have hsub₂ : C ⊆ B₂ := fun y hyC ↦ by
      by_cases hyt : y ∈ t
      · exact Or.inl hyt
      · exact Or.inr (hsub_dt (Or.inl ⟨hyC, hyt⟩))
    have hdiff_sub : B₂ \ B₁ ⊆ N := fun y hy ↦ by
      rcases hy.1 with hyt | hyN
      · by_contra hyN
        exact hy.2 ⟨hyt, hyN⟩
      · exact hyN
    have hdiff_zero : μ (f ⁻¹' (B₂ \ B₁)) = 0 := by
      rw [← Measure.map_apply hf (hB₂_meas.diff hB₁_meas)]
      exact measure_mono_null hdiff_sub hN_zero
    have hpre_sub : f ⁻¹' B₂ ⊆ U ∪ f ⁻¹' (B₂ \ B₁) := fun x hx ↦ by
      by_cases hx₁ : x ∈ f ⁻¹' B₁
      · exact Or.inl (hfCU (hsub₁ hx₁))
      · exact Or.inr ⟨hx, hx₁⟩
    calc
      (μ.map f) S ≤ (μ.map f) B₂ := measure_mono (hSC.trans hsub₂)
      _ = μ (f ⁻¹' B₂) := Measure.map_apply hf hB₂_meas
      _ ≤ μ (U ∪ f ⁻¹' (B₂ \ B₁)) := measure_mono hpre_sub
      _ ≤ μ U + μ (f ⁻¹' (B₂ \ B₁)) := measure_union_le _ _
      _ = μ (f ⁻¹' S) := by rw [hdiff_zero, add_zero, hU_eq]
  · let T : Set Y := toMeasurable (μ.map f) S
    have hT_meas : MeasurableSet T := measurableSet_toMeasurable (μ.map f) S
    have hST : S ⊆ T := subset_toMeasurable (μ.map f) S
    calc
      μ (f ⁻¹' S) ≤ μ (f ⁻¹' T) := measure_mono (preimage_mono hST)
      _ = (μ.map f) T := (Measure.map_apply hf hT_meas).symm
      _ = (μ.map f) S := measure_toMeasurable S

end MeasureTheory

namespace MeasurableSpace

/-- The product $\sigma$-algebra of the universal $\sigma$-algebras on $\alpha$ and $\beta$ is
coarser than the universal $\sigma$-algebra of the product space $\alpha \times \beta$. -/
theorem prod_universallyMeasurable_le (α β : Type*) [mα : MeasurableSpace α]
    [mβ : MeasurableSpace β] :
    @MeasurableSpace.prod α β (universallyMeasurable α) (universallyMeasurable β) ≤
      universallyMeasurable (α × β) := by
  refine sup_le ?_ ?_
  · rw [comap_le_iff_le_map]
    intro s hs
    exact @UniversallyMeasurableSet.preimage (α × β) α _ _ s Prod.fst hs measurable_fst
  · rw [comap_le_iff_le_map]
    intro s hs
    exact @UniversallyMeasurableSet.preimage (α × β) β _ _ s Prod.snd hs measurable_snd

/-- The product $\sigma$-algebra of the universal $\sigma$-algebras on a family of measurable
spaces $(X_i)_{i \in \iota}$ is coarser than the universal $\sigma$-algebra on $\prod_i X_i$. -/
theorem pi_universallyMeasurable_le {ι : Type*} (X : ι → Type*) [∀ i, MeasurableSpace (X i)] :
    @MeasurableSpace.pi ι X (fun i ↦ universallyMeasurable (X i)) ≤
      universallyMeasurable (Π i, X i) := by
  refine iSup_le fun i s hs ↦ ?_
  rcases hs with ⟨t, ht, rfl⟩
  exact UniversallyMeasurableSet.preimage ht (measurable_pi_apply i)

end MeasurableSpace

end UniversalMeasurabilityCriteria

/-! ### Universally measurable transition kernels and parameterized pushforwards -/

section UniversallyMeasurableKernels

private lemma measurable_tsum_ennreal {X : Type*} [MeasurableSpace X]
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x ↦ ∑' n, f n x :=
  Measurable.tsum hf

namespace ProbabilityTheory.Kernel

section CoreExtension

variable {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]

/-- Canonical extension of an $s$-finite universally measurable kernel
`κ : Kernel[universallyMeasurable α] α β` to a kernel with `universallyMeasurable β` on the
codomain, sending `a` to `(κ a).toUniversallyMeasurable`. -/
noncomputable def toUniversallyMeasurable (κ : Kernel[universallyMeasurable α] α β)
    [IsSFiniteKernel κ] :
    Kernel[universallyMeasurable α, universallyMeasurable β] α β :=
  @Kernel.mk α β (universallyMeasurable α) (universallyMeasurable β)
    (fun a ↦ (κ a).toUniversallyMeasurable) <| by
    refine @Measure.measurable_of_measurable_coe β α (universallyMeasurable β)
      (universallyMeasurable α) (fun a ↦ (κ a).toUniversallyMeasurable) fun S hS ↦ ?_
    refine measurable_universallyMeasurable_of_forall_ae_eq fun μ _ ↦ ?_
    let μbar : @Measure α (universallyMeasurable α) := μ.toUniversallyMeasurable
    let ν : Measure β := @Measure.bind α β (universallyMeasurable α) mβ μbar κ
    obtain ⟨t, ht_meas, hst⟩ := UniversallyMeasurableSet.nullMeasurableSet hS ν
    let N : Set β := toMeasurable ν (S ∆ t)
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable ν (S ∆ t)
    have hN_zero : ν N = 0 := by
      rw [measure_toMeasurable, measure_symmDiff_eq_zero_iff]
      exact hst
    let B₁ : Set β := t \ N
    let B₂ : Set β := t ∪ N
    have hB₁_meas : MeasurableSet B₁ := ht_meas.diff hN_meas
    have hB₂_meas : MeasurableSet B₂ := ht_meas.union hN_meas
    have hsub_dt : S ∆ t ⊆ N := subset_toMeasurable ν (S ∆ t)
    have hsub₁ : B₁ ⊆ S := fun y hy ↦ by
      by_contra hyS
      exact hy.2 (hsub_dt (Or.inr ⟨hy.1, hyS⟩))
    have hsub₂ : S ⊆ B₂ := fun y hyS ↦ by
      by_cases hyt : y ∈ t
      · exact Or.inl hyt
      · exact Or.inr (hsub_dt (Or.inl ⟨hyS, hyt⟩))
    have hdiff_sub : B₂ \ B₁ ⊆ N := fun y hy ↦ by
      rcases hy.1 with hyt | hyN
      · by_contra hyN
        exact hy.2 ⟨hyt, hyN⟩
      · exact hyN
    have hν_diff : ν (B₂ \ B₁) = 0 := measure_mono_null hdiff_sub hN_zero
    have hlint_zero : ∫⁻ a, κ a (B₂ \ B₁) ∂μbar = 0 := by
      rwa [← @Measure.bind_apply α β (universallyMeasurable α) mβ _ _ _
        (hB₂_meas.diff hB₁_meas) κ.aemeasurable]
    have hae_bar : ∀ᵐ a ∂μbar, κ a (B₂ \ B₁) = 0 :=
      (lintegral_eq_zero_iff (κ.measurable_coe (hB₂_meas.diff hB₁_meas))).mp hlint_zero
    have hae : ∀ᵐ a ∂μ, κ a (B₂ \ B₁) = 0 :=
      (ae_toUniversallyMeasurable_iff μ _).mp hae_bar
    refine ⟨fun a ↦ κ a B₁, κ.measurable_coe hB₁_meas, ?_⟩
    filter_upwards [hae] with a ha
    have hκB₂ : κ a B₂ = κ a B₁ := by
      refine le_antisymm ?_ (measure_mono (fun y hy ↦ Or.inl hy.1))
      calc
        κ a B₂ ≤ κ a (B₁ ∪ (B₂ \ B₁)) :=
          measure_mono fun y hy ↦ by
            by_cases hy1 : y ∈ B₁
            · exact Or.inl hy1
            · exact Or.inr ⟨hy, hy1⟩
        _ ≤ κ a B₁ + κ a (B₂ \ B₁) := measure_union_le B₁ (B₂ \ B₁)
        _ = κ a B₁ := by rw [ha, add_zero]
    have hlo : κ a B₁ ≤ (κ a).toUniversallyMeasurable S := by
      rw [← toUniversallyMeasurable_apply_of_measurableSet (κ a) hB₁_meas]
      exact measure_mono (μ := (κ a).toUniversallyMeasurable) hsub₁
    have hhi : (κ a).toUniversallyMeasurable S ≤ κ a B₁ := by
      rw [← hκB₂, ← toUniversallyMeasurable_apply_of_measurableSet (κ a) hB₂_meas]
      exact measure_mono (μ := (κ a).toUniversallyMeasurable) hsub₂
    exact le_antisymm hhi hlo

/-- Definitional unfolding of `ProbabilityTheory.Kernel.toUniversallyMeasurable`. -/
theorem toUniversallyMeasurable_def (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ] :
    (κ.toUniversallyMeasurable : α → @Measure β (universallyMeasurable β)) =
      fun a ↦ (κ a).toUniversallyMeasurable :=
  rfl

/-- Evaluating `κ.toUniversallyMeasurable` at a point `a` gives `(κ a).toUniversallyMeasurable`. -/
@[simp]
theorem toUniversallyMeasurable_apply (κ : Kernel[universallyMeasurable α] α β)
    [IsSFiniteKernel κ] (a : α) :
    κ.toUniversallyMeasurable a = (κ a).toUniversallyMeasurable :=
  rfl

/-- Evaluating `κ.toUniversallyMeasurable a` on any subset `s : Set β` coincides with `κ a s`. -/
theorem toUniversallyMeasurable_apply_set (κ : Kernel[universallyMeasurable α] α β)
    [IsSFiniteKernel κ] (a : α) (s : Set β) :
    κ.toUniversallyMeasurable a s = κ a s :=
  MeasureTheory.toUniversallyMeasurable_apply _ _

/-- Trimming `κ.toUniversallyMeasurable a` back to the ambient $\sigma$-algebra on $\beta$
recovers `κ a`. -/
theorem trim_toUniversallyMeasurable (κ : Kernel[universallyMeasurable α] α β)
    [IsSFiniteKernel κ] (a : α) :
    (κ.toUniversallyMeasurable a).trim (le_universallyMeasurable β) = κ a :=
  MeasureTheory.trim_toUniversallyMeasurable (κ a)

instance instIsFiniteKernelToUniversallyMeasurable (κ : Kernel[universallyMeasurable α] α β)
    [IsFiniteKernel κ] :
    @IsFiniteKernel α β (universallyMeasurable α) (universallyMeasurable β)
      κ.toUniversallyMeasurable := by
  obtain ⟨C, hC, hle⟩ := ‹IsFiniteKernel κ›.exists_univ_le
  exact ⟨⟨C, hC, fun a ↦ by simpa using hle a⟩⟩

instance instIsMarkovKernelToUniversallyMeasurable (κ : Kernel[universallyMeasurable α] α β)
    [IsMarkovKernel κ] :
    @IsMarkovKernel α β (universallyMeasurable α) (universallyMeasurable β)
      κ.toUniversallyMeasurable :=
  ⟨fun a ↦ isProbabilityMeasure_toUniversallyMeasurable (κ a)⟩

instance instIsSFiniteKernelToUniversallyMeasurable (κ : Kernel[universallyMeasurable α] α β)
    [IsSFiniteKernel κ] :
    @IsSFiniteKernel α β (universallyMeasurable α) (universallyMeasurable β)
      κ.toUniversallyMeasurable := by
  refine ⟨⟨fun n ↦ (seq κ n).toUniversallyMeasurable, fun n ↦ inferInstance, ?_⟩⟩
  refine @Kernel.ext α β (universallyMeasurable α) (universallyMeasurable β) _ _ fun a ↦ ?_
  refine @Measure.ext β (universallyMeasurable β) _ _ fun s _ ↦ ?_
  rw [@Kernel.sum_apply α β ℕ (universallyMeasurable α) (universallyMeasurable β) _ _ a,
    @Measure.sum_apply_of_countable β ℕ (universallyMeasurable β) _ _ s]
  simp only [toUniversallyMeasurable_apply_set]
  rw [← @Measure.sum_apply_of_countable β ℕ mβ _ _ s, Kernel.measure_sum_seq κ]

end CoreExtension

section SliceMeasurabilityAndMapUnivProd

variable {α β γ : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
  [mγ : MeasurableSpace γ]

private lemma isFiniteMeasure_compProd_univ
    (μ : @Measure α (universallyMeasurable α)) [IsFiniteMeasure μ]
    (κ : Kernel[universallyMeasurable α] α β) [IsFiniteKernel κ] :
    @IsFiniteMeasure (α × β) (@MeasurableSpace.prod α β (universallyMeasurable α) mβ)
      (@Measure.compProd α β (universallyMeasurable α) mβ μ κ) := by
  refine ⟨?_⟩
  rw [@Measure.compProd_apply α β (universallyMeasurable α) mβ μ κ _ _ Set.univ
    (@MeasurableSet.univ (α × β) (@MeasurableSpace.prod α β (universallyMeasurable α) mβ))]
  obtain ⟨C, hC, hle⟩ := ‹IsFiniteKernel κ›.exists_univ_le
  calc
    ∫⁻ a, κ a (Prod.mk a ⁻¹' Set.univ) ∂μ
        ≤ ∫⁻ _, C ∂μ := lintegral_mono fun a ↦ by simpa using hle a
    _ = C * μ Set.univ := MeasureTheory.lintegral_const C
    _ < ⊤ := ENNReal.mul_lt_top hC (measure_lt_top μ Set.univ)

private lemma measurable_universallyMeasurable_prodMk_apply_of_finite
    (κ : Kernel[universallyMeasurable α] α β) [IsFiniteKernel κ]
    {s : Set (α × β)} (hs : UniversallyMeasurableSet s) :
    @Measurable α ℝ≥0∞ (universallyMeasurable α) inferInstance
      fun a ↦ κ a {b | (a, b) ∈ s} := by
  refine measurable_universallyMeasurable_of_forall_ae_eq fun μ _ ↦ ?_
  let μbar : @Measure α (universallyMeasurable α) := μ.toUniversallyMeasurable
  have hle : (Prod.instMeasurableSpace : MeasurableSpace (α × β)) ≤
      @MeasurableSpace.prod α β (universallyMeasurable α) mβ :=
    sup_le (le_sup_of_le_left (MeasurableSpace.comap_mono (le_universallyMeasurable α)))
      le_sup_right
  let ν : @Measure (α × β) (@MeasurableSpace.prod α β (universallyMeasurable α) mβ) :=
    @Measure.compProd α β (universallyMeasurable α) mβ μbar κ
  have hν_fin :
      @IsFiniteMeasure (α × β) (@MeasurableSpace.prod α β (universallyMeasurable α) mβ) ν :=
    isFiniteMeasure_compProd_univ μbar κ
  let ν₀ : Measure (α × β) := ν.trim hle
  have hν₀_fin : IsFiniteMeasure ν₀ :=
    @isFiniteMeasure_trim (α × β) Prod.instMeasurableSpace
      (@MeasurableSpace.prod α β (universallyMeasurable α) mβ) _ hle hν_fin
  obtain ⟨t, ht_meas, hst⟩ := hs.nullMeasurableSet ν₀
  let N : Set (α × β) := toMeasurable ν₀ (s ∆ t)
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable ν₀ (s ∆ t)
  have hN_zero₀ : ν₀ N = 0 := by
    rw [measure_toMeasurable, measure_symmDiff_eq_zero_iff]
    exact hst
  have hN_zero : ν N = 0 := by
    rwa [← @trim_measurableSet_eq (α × β) Prod.instMeasurableSpace
      (@MeasurableSpace.prod α β (universallyMeasurable α) mβ) ν N hle hN_meas]
  let B₁ : Set (α × β) := t \ N
  let B₂ : Set (α × β) := t ∪ N
  have hB₁_meas₀ : MeasurableSet B₁ := ht_meas.diff hN_meas
  have hB₂_meas₀ : MeasurableSet B₂ := ht_meas.union hN_meas
  have hB₁_meas :
      @MeasurableSet (α × β) (@MeasurableSpace.prod α β (universallyMeasurable α) mβ) B₁ :=
    hle _ hB₁_meas₀
  have hB₂_meas :
      @MeasurableSet (α × β) (@MeasurableSpace.prod α β (universallyMeasurable α) mβ) B₂ :=
    hle _ hB₂_meas₀
  have hsub_dt : s ∆ t ⊆ N := subset_toMeasurable ν₀ (s ∆ t)
  have hsub₁ : B₁ ⊆ s := fun p hp ↦ by
    by_contra hps
    exact hp.2 (hsub_dt (Or.inr ⟨hp.1, hps⟩))
  have hsub₂ : s ⊆ B₂ := fun p hps ↦ by
    by_cases hpt : p ∈ t
    · exact Or.inl hpt
    · exact Or.inr (hsub_dt (Or.inl ⟨hps, hpt⟩))
  have hdiff_sub : B₂ \ B₁ ⊆ N := fun p hp ↦ by
    rcases hp.1 with hpt | hpN
    · by_contra hpN
      exact hp.2 ⟨hpt, hpN⟩
    · exact hpN
  have hν_diff : ν (B₂ \ B₁) = 0 := measure_mono_null hdiff_sub hN_zero
  have hlint_zero : ∫⁻ a, κ a (Prod.mk a ⁻¹' (B₂ \ B₁)) ∂μbar = 0 := by
    rwa [← @Measure.compProd_apply α β (universallyMeasurable α) mβ μbar κ _ _ (B₂ \ B₁)
      (hB₂_meas.diff hB₁_meas)]
  have hm_diff : @Measurable α ℝ≥0∞ (universallyMeasurable α) inferInstance
      fun a ↦ κ a (Prod.mk a ⁻¹' (B₂ \ B₁)) :=
    @Kernel.measurable_kernel_prodMk_left α β (universallyMeasurable α) mβ κ _ (B₂ \ B₁)
      (hB₂_meas.diff hB₁_meas)
  have hae_bar : ∀ᵐ a ∂μbar, κ a (Prod.mk a ⁻¹' (B₂ \ B₁)) = 0 :=
    (lintegral_eq_zero_iff hm_diff).mp hlint_zero
  have hae : ∀ᵐ a ∂μ, κ a (Prod.mk a ⁻¹' (B₂ \ B₁)) = 0 :=
    (ae_toUniversallyMeasurable_iff μ _).mp hae_bar
  refine ⟨fun a ↦ κ a (Prod.mk a ⁻¹' B₁),
    @Kernel.measurable_kernel_prodMk_left α β (universallyMeasurable α) mβ κ _ B₁ hB₁_meas, ?_⟩
  filter_upwards [hae] with a ha
  have hκB₂ : κ a (Prod.mk a ⁻¹' B₂) = κ a (Prod.mk a ⁻¹' B₁) := by
    refine le_antisymm ?_ (measure_mono (fun b hb ↦ Or.inl hb.1))
    calc
      κ a (Prod.mk a ⁻¹' B₂)
          ≤ κ a (Prod.mk a ⁻¹' B₁ ∪ Prod.mk a ⁻¹' (B₂ \ B₁)) :=
            measure_mono (fun b hb ↦ by
              by_cases hb1 : (a, b) ∈ B₁
              · exact Or.inl hb1
              · exact Or.inr ⟨hb, hb1⟩)
      _ ≤ κ a (Prod.mk a ⁻¹' B₁) + κ a (Prod.mk a ⁻¹' (B₂ \ B₁)) := measure_union_le _ _
      _ = κ a (Prod.mk a ⁻¹' B₁) := by rw [ha, add_zero]
  have hlo : κ a (Prod.mk a ⁻¹' B₁) ≤ κ a {b | (a, b) ∈ s} :=
    measure_mono fun _ hb ↦ hsub₁ hb
  have hhi : κ a {b | (a, b) ∈ s} ≤ κ a (Prod.mk a ⁻¹' B₁) := by
    rw [← hκB₂]
    exact measure_mono fun _ hb ↦ hsub₂ hb
  exact le_antisymm hhi hlo

/-- **Universally measurable Fubini slice measurability**: for any $s$-finite universally measurable
kernel `κ : Kernel[universallyMeasurable α] α β` and any universally measurable subset
`s : Set (α × β)`, the section mass function `a ↦ κ a {b | (a, b) ∈ s}` is
`universallyMeasurable α`-measurable. -/
theorem measurable_universallyMeasurable_prodMk_apply
    (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    {s : Set (α × β)} (hs : UniversallyMeasurableSet s) :
    @Measurable α ℝ≥0∞ (universallyMeasurable α) inferInstance
      fun a ↦ κ a {b | (a, b) ∈ s} := by
  have hseq (a : α) : κ a {b | (a, b) ∈ s} = ∑' n, seq κ n a {b | (a, b) ∈ s} := by
    rw [← Kernel.measure_sum_seq κ a, Measure.sum_apply_of_countable]
  simp_rw [hseq]
  exact @measurable_tsum_ennreal α (universallyMeasurable α) _ fun n ↦
    measurable_universallyMeasurable_prodMk_apply_of_finite (seq κ n) hs

/-- Parameterized pushforward of an $s$-finite universally measurable kernel
`κ : Kernel[universallyMeasurable α] α β` along a `universallyMeasurable (α × β)`-measurable map
`f : α × β → γ`, sending `a` to
`@Measure.map β γ (universallyMeasurable β) inferInstance (fun b ↦ f (a, b))
(κ a).toUniversallyMeasurable`. -/
noncomputable def mapUnivProd (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    (f : α × β → γ) (hf : @Measurable (α × β) γ (universallyMeasurable (α × β)) mγ f) :
    Kernel[universallyMeasurable α] α γ :=
  @Kernel.mk α γ (universallyMeasurable α) mγ
    (fun a ↦ @Measure.map β γ (universallyMeasurable β) mγ (fun b ↦ f (a, b))
      (κ a).toUniversallyMeasurable) <| by
    refine @Measure.measurable_of_measurable_coe γ α mγ (universallyMeasurable α) _ fun T hT ↦ ?_
    have h_eq (a : α) :
        (@Measure.map β γ (universallyMeasurable β) mγ (fun b ↦ f (a, b))
          (κ a).toUniversallyMeasurable) T = κ a {b | (a, b) ∈ f ⁻¹' T} := by
      have hfa : @Measurable β γ (universallyMeasurable β) mγ (fun b ↦ f (a, b)) :=
        hf.comp ((@measurable_prodMk_left α β mα mβ a).universallyMeasurable)
      rw [@Measure.map_apply β γ (universallyMeasurable β) mγ _ _ hfa T hT,
        MeasureTheory.toUniversallyMeasurable_apply]
      rfl
    simp_rw [h_eq]
    exact measurable_universallyMeasurable_prodMk_apply κ (hf hT)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.mapUnivProd`. -/
theorem mapUnivProd_def (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    (f : α × β → γ) (hf : @Measurable (α × β) γ (universallyMeasurable (α × β)) mγ f) :
    (mapUnivProd κ f hf : α → Measure γ) =
      fun a ↦ @Measure.map β γ (universallyMeasurable β) mγ (fun b ↦ f (a, b))
        (κ a).toUniversallyMeasurable :=
  rfl

/-- Evaluating `mapUnivProd κ f hf` at `a` yields the pushforward of `(κ a).toUniversallyMeasurable`
along `fun b ↦ f (a, b)`. -/
theorem mapUnivProd_apply (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    (f : α × β → γ) (hf : @Measurable (α × β) γ (universallyMeasurable (α × β)) mγ f) (a : α) :
    mapUnivProd κ f hf a =
      @Measure.map β γ (universallyMeasurable β) mγ (fun b ↦ f (a, b))
        (κ a).toUniversallyMeasurable :=
  rfl

/-- Evaluating `mapUnivProd κ f hf a` on a measurable set `T : Set γ` yields
`κ a {b | f (a, b) ∈ T}`. -/
@[simp]
theorem mapUnivProd_apply_set (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    (f : α × β → γ) (hf : @Measurable (α × β) γ (universallyMeasurable (α × β)) mγ f)
    (a : α) {T : Set γ} (hT : MeasurableSet T) :
    mapUnivProd κ f hf a T = κ a {b | f (a, b) ∈ T} := by
  have hfa : @Measurable β γ (universallyMeasurable β) mγ (fun b ↦ f (a, b)) :=
    hf.comp ((@measurable_prodMk_left α β mα mβ a).universallyMeasurable)
  rw [mapUnivProd_apply, @Measure.map_apply β γ (universallyMeasurable β) mγ _ _ hfa T hT,
    MeasureTheory.toUniversallyMeasurable_apply]
  rfl

instance instIsFiniteKernelMapUnivProd (κ : Kernel[universallyMeasurable α] α β)
    [IsFiniteKernel κ] (f : α × β → γ)
    (hf : @Measurable (α × β) γ (universallyMeasurable (α × β)) mγ f) :
    @IsFiniteKernel α γ (universallyMeasurable α) mγ (mapUnivProd κ f hf) := by
  obtain ⟨C, hC, hle⟩ := ‹IsFiniteKernel κ›.exists_univ_le
  exact ⟨⟨C, hC, fun a ↦ by simpa [mapUnivProd_apply_set _ _ _ a MeasurableSet.univ] using hle a⟩⟩

instance instIsMarkovKernelMapUnivProd (κ : Kernel[universallyMeasurable α] α β)
    [IsMarkovKernel κ] (f : α × β → γ)
    (hf : @Measurable (α × β) γ (universallyMeasurable (α × β)) mγ f) :
    @IsMarkovKernel α γ (universallyMeasurable α) mγ (mapUnivProd κ f hf) :=
  ⟨fun a ↦ ⟨by rw [mapUnivProd_apply_set _ _ _ a MeasurableSet.univ]; exact measure_univ⟩⟩

instance instIsSFiniteKernelMapUnivProd (κ : Kernel[universallyMeasurable α] α β)
    [IsSFiniteKernel κ] (f : α × β → γ)
    (hf : @Measurable (α × β) γ (universallyMeasurable (α × β)) mγ f) :
    @IsSFiniteKernel α γ (universallyMeasurable α) mγ (mapUnivProd κ f hf) := by
  refine ⟨⟨fun n ↦ mapUnivProd (seq κ n) f hf, fun n ↦ inferInstance, ?_⟩⟩
  refine @Kernel.ext α γ (universallyMeasurable α) mγ _ _ fun a ↦ ?_
  refine Measure.ext fun s hs ↦ ?_
  rw [@Kernel.sum_apply' α γ ℕ (universallyMeasurable α) mγ _ _ a s hs]
  simp only [mapUnivProd_apply_set _ _ _ a hs]
  rw [← @Measure.sum_apply_of_countable β ℕ mβ _ _ {b | f (a, b) ∈ s}, Kernel.measure_sum_seq κ]

/-- Lebesgue integral against `mapUnivProd κ f hf a` reduces to the fiber integral against
`(κ a).toUniversallyMeasurable`. -/
theorem lintegral_mapUnivProd (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    (f : α × β → γ) (hf : @Measurable (α × β) γ (universallyMeasurable (α × β)) mγ f)
    (a : α) {g : γ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ c, g c ∂(mapUnivProd κ f hf a) = ∫⁻ b, g (f (a, b)) ∂(κ a).toUniversallyMeasurable := by
  have hfa : @Measurable β γ (universallyMeasurable β) mγ (fun b ↦ f (a, b)) :=
    hf.comp ((@measurable_prodMk_left α β mα mβ a).universallyMeasurable)
  rw [mapUnivProd_apply, @MeasureTheory.lintegral_map β γ (universallyMeasurable β) mγ _ _ _ hg hfa]

/-- Lebesgue integral of a `universallyMeasurable γ`-measurable function against
`(mapUnivProd κ f hf a).toUniversallyMeasurable` reduces to the fiber integral against
`(κ a).toUniversallyMeasurable`. -/
theorem lintegral_mapUnivProd_univ (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    (f : α × β → γ) (hf : @Measurable (α × β) γ (universallyMeasurable (α × β)) mγ f)
    (a : α) {g : γ → ℝ≥0∞}
    (hg : @Measurable γ ℝ≥0∞ (universallyMeasurable γ) inferInstance g) :
    ∫⁻ c, g c ∂(mapUnivProd κ f hf a).toUniversallyMeasurable =
      ∫⁻ b, g (f (a, b)) ∂(κ a).toUniversallyMeasurable := by
  have hfa : @Measurable β γ (universallyMeasurable β) mγ (fun b ↦ f (a, b)) :=
    hf.comp ((@measurable_prodMk_left α β mα mβ a).universallyMeasurable)
  have hfa' : @Measurable β γ (universallyMeasurable β) (universallyMeasurable γ)
      (fun b ↦ f (a, b)) :=
    measurable_to_universallyMeasurable_iff.mpr hfa
  refine @Measurable.ennreal_induction γ (universallyMeasurable γ)
    (motive := fun g ↦
      ∫⁻ c, g c ∂(mapUnivProd κ f hf a).toUniversallyMeasurable =
        ∫⁻ b, g (f (a, b)) ∂(κ a).toUniversallyMeasurable) ?_ ?_ ?_ g hg
  · intro c s hs
    have hcomp : (fun b : β ↦ s.indicator (fun _ ↦ c) (f (a, b))) =
        ((fun b : β ↦ f (a, b)) ⁻¹' s).indicator (fun _ ↦ c) := rfl
    have hpre_um : @MeasurableSet β (universallyMeasurable β) ((fun b : β ↦ f (a, b)) ⁻¹' s) :=
      hfa' hs
    rw [@lintegral_indicator γ (universallyMeasurable γ) _ _ hs,
      @MeasureTheory.setLIntegral_const γ (universallyMeasurable γ) _ s c,
      hcomp, @lintegral_indicator β (universallyMeasurable β) _ _ hpre_um,
      @MeasureTheory.setLIntegral_const β (universallyMeasurable β) _ _ c,
      MeasureTheory.toUniversallyMeasurable_apply, MeasureTheory.toUniversallyMeasurable_apply]
    let μ : Measure γ := mapUnivProd κ f hf a
    have hs_um : UniversallyMeasurableSet s := hs
    have hpre : μ s = κ a ((fun b ↦ f (a, b)) ⁻¹' s) := by
      have h_null : NullMeasurableSet s μ := hs_um.nullMeasurableSet μ
      obtain ⟨t, ht_meas, hst⟩ := h_null
      let N : Set γ := toMeasurable μ (s ∆ t)
      have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ (s ∆ t)
      have hN_zero : μ N = 0 := by
        rw [measure_toMeasurable, measure_symmDiff_eq_zero_iff]; exact hst
      let B₁ : Set γ := t \ N
      let B₂ : Set γ := t ∪ N
      have hB₁_meas : MeasurableSet B₁ := ht_meas.diff hN_meas
      have hB₂_meas : MeasurableSet B₂ := ht_meas.union hN_meas
      have hsub_dt : s ∆ t ⊆ N := subset_toMeasurable μ (s ∆ t)
      have hsub₁ : B₁ ⊆ s := fun y hy ↦ by
        by_contra hys; exact hy.2 (hsub_dt (Or.inr ⟨hy.1, hys⟩))
      have hsub₂ : s ⊆ B₂ := fun y hys ↦ by
        by_cases hyt : y ∈ t <;> [exact Or.inl hyt; exact Or.inr (hsub_dt (Or.inl ⟨hys, hyt⟩))]
      have hdiff_sub : B₂ \ B₁ ⊆ N := fun y hy ↦ by
        rcases hy.1 with hyt | hyN
        · by_contra hyN; exact hy.2 ⟨hyt, hyN⟩
        · exact hyN
      have hB₂_eq : μ B₂ = μ B₁ := by
        refine le_antisymm ?_ (measure_mono (fun _ hy ↦ Or.inl hy.1))
        calc
          μ B₂ ≤ μ (B₁ ∪ (B₂ \ B₁)) := measure_mono fun y hy ↦ by
            by_cases hy1 : y ∈ B₁ <;> [exact Or.inl hy1; exact Or.inr ⟨hy, hy1⟩]
          _ ≤ μ B₁ + μ (B₂ \ B₁) := measure_union_le B₁ (B₂ \ B₁)
          _ ≤ μ B₁ + μ N := add_le_add_right (measure_mono hdiff_sub) (μ B₁)
          _ = μ B₁ := by rw [hN_zero, add_zero]
      have hB₁_k : κ a ((fun b ↦ f (a, b)) ⁻¹' B₁) = μ B₁ :=
        (mapUnivProd_apply_set κ f hf a hB₁_meas).symm
      have hB₂_k : κ a ((fun b ↦ f (a, b)) ⁻¹' B₂) = μ B₂ :=
        (mapUnivProd_apply_set κ f hf a hB₂_meas).symm
      have hk1 : κ a ((fun b ↦ f (a, b)) ⁻¹' B₁) ≤ κ a ((fun b ↦ f (a, b)) ⁻¹' s) :=
        measure_mono (preimage_mono hsub₁)
      have hk2 : κ a ((fun b ↦ f (a, b)) ⁻¹' s) ≤ κ a ((fun b ↦ f (a, b)) ⁻¹' B₁) :=
        (measure_mono (preimage_mono hsub₂)).trans (by rw [hB₂_k, hB₂_eq, ← hB₁_k])
      rw [le_antisymm (hB₂_eq ▸ measure_mono hsub₂) (measure_mono hsub₁), ← hB₁_k,
        le_antisymm hk2 hk1]
    rw [hpre]
  · rintro g₁ g₂ - hg₁ hg₂ h1 h2
    simp only [Pi.add_apply]
    have hadd :
        ∫⁻ b, (g₁ (f (a, b)) + g₂ (f (a, b))) ∂(κ a).toUniversallyMeasurable =
          (∫⁻ b, g₁ (f (a, b)) ∂(κ a).toUniversallyMeasurable) +
            ∫⁻ b, g₂ (f (a, b)) ∂(κ a).toUniversallyMeasurable :=
      @lintegral_add_left β (universallyMeasurable β) _ _ (hg₁.comp hfa')
        (fun b ↦ g₂ (f (a, b)))
    rw [@lintegral_add_left γ (universallyMeasurable γ) _ _ hg₁, hadd, h1, h2]
  · intro gₙ hgₙ hmono ih
    have hmono' : Monotone fun n b ↦ gₙ n (f (a, b)) := fun i j hij b ↦ hmono hij (f (a, b))
    have hsup :
        ∫⁻ b, (⨆ n, gₙ n (f (a, b))) ∂(κ a).toUniversallyMeasurable =
          ⨆ n, ∫⁻ b, gₙ n (f (a, b)) ∂(κ a).toUniversallyMeasurable :=
      @lintegral_iSup β (universallyMeasurable β) (κ a).toUniversallyMeasurable _
        (fun n ↦ (hgₙ n).comp hfa') hmono'
    rw [@lintegral_iSup γ (universallyMeasurable γ) _ _ hgₙ hmono]
    change (⨆ n, _) = ∫⁻ b, (⨆ n, gₙ n (f (a, b))) ∂(κ a).toUniversallyMeasurable
    rw [hsup]
    exact iSup_congr ih

/-- When `γ` is countably generated, `mapUnivProd κ f hf a` agrees with
`(κ a).map (fun b ↦ f (a, b))`. -/
theorem mapUnivProd_apply_eq_map [CountablyGenerated γ]
    (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    (f : α × β → γ) (hf : @Measurable (α × β) γ (universallyMeasurable (α × β)) mγ f) (a : α) :
    mapUnivProd κ f hf a = (κ a).map (fun b ↦ f (a, b)) := by
  have hfa : @Measurable β γ (universallyMeasurable β) mγ (fun b ↦ f (a, b)) :=
    hf.comp ((@measurable_prodMk_left α β mα mβ a).universallyMeasurable)
  rw [mapUnivProd_apply]
  exact map_toUniversallyMeasurable (κ a) hfa

private lemma measurable_univProd_apply_of_finite
    (κ₁ : Kernel[universallyMeasurable α] α β) [IsFiniteKernel κ₁]
    (κ₂ : Kernel[universallyMeasurable α] α γ) [IsFiniteKernel κ₂]
    {s : Set (β × γ)} (hs : MeasurableSet s) :
    @Measurable α ℝ≥0∞ (universallyMeasurable α) inferInstance
      fun a ↦ ((κ₁ a).prod (κ₂ a)) s := by
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm
    isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hs
    simp_rw [Measure.prod_prod]
    exact (κ₁.measurable_coe hA).mul (κ₂.measurable_coe hB)
  | compl s hs ihs =>
    simp_rw [measure_compl hs (measure_ne_top _ _), ← Set.univ_prod_univ, Measure.prod_prod]
    exact ((κ₁.measurable_coe MeasurableSet.univ).mul
      (κ₂.measurable_coe MeasurableSet.univ)).sub ihs
  | iUnion f hfd hfm ihf =>
    simp_rw [measure_iUnion hfd hfm]
    exact @measurable_tsum_ennreal α (universallyMeasurable α) _ ihf

/-- Independent fiberwise product of two $s$-finite universally measurable kernels
`κ₁ : Kernel[universallyMeasurable α] α β` and `κ₂ : Kernel[universallyMeasurable α] α γ`,
sending `a` to `(κ₁ a).prod (κ₂ a)`. -/
noncomputable def univProd (κ₁ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ₁]
    (κ₂ : Kernel[universallyMeasurable α] α γ) [IsSFiniteKernel κ₂] :
    Kernel[universallyMeasurable α] α (β × γ) :=
  @Kernel.mk α (β × γ) (universallyMeasurable α) (mβ.prod mγ)
    (fun a ↦ (κ₁ a).prod (κ₂ a)) <| by
    refine @Measure.measurable_of_measurable_coe (β × γ) α (mβ.prod mγ)
      (universallyMeasurable α) _ fun s hs ↦ ?_
    have hsum (a : α) :
        ((κ₁ a).prod (κ₂ a)) s = ∑' i, ∑' j, ((seq κ₁ i a).prod (seq κ₂ j a)) s := by
      have (j : ℕ) : SFinite (seq κ₂ j a) := inferInstance
      rw [← Kernel.measure_sum_seq κ₁ a, ← Kernel.measure_sum_seq κ₂ a,
        Measure.prod_sum, Measure.sum_apply_of_countable]
      exact tsum_prod'
    simp_rw [hsum]
    exact @measurable_tsum_ennreal α (universallyMeasurable α) _ fun i ↦
      @measurable_tsum_ennreal α (universallyMeasurable α) _ fun j ↦
        measurable_univProd_apply_of_finite (seq κ₁ i) (seq κ₂ j) hs

/-- Evaluating `univProd κ₁ κ₂` at `a` gives `(κ₁ a).prod (κ₂ a)`. -/
@[simp]
theorem univProd_apply (κ₁ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ₁]
    (κ₂ : Kernel[universallyMeasurable α] α γ) [IsSFiniteKernel κ₂] (a : α) :
    univProd κ₁ κ₂ a = (κ₁ a).prod (κ₂ a) :=
  rfl

instance instIsFiniteKernelUnivProd (κ₁ : Kernel[universallyMeasurable α] α β) [IsFiniteKernel κ₁]
    (κ₂ : Kernel[universallyMeasurable α] α γ) [IsFiniteKernel κ₂] :
    @IsFiniteKernel α (β × γ) (universallyMeasurable α) (mβ.prod mγ) (univProd κ₁ κ₂) := by
  obtain ⟨C₁, hC₁, hle₁⟩ := ‹IsFiniteKernel κ₁›.exists_univ_le
  obtain ⟨C₂, hC₂, hle₂⟩ := ‹IsFiniteKernel κ₂›.exists_univ_le
  refine ⟨⟨C₁ * C₂, ENNReal.mul_lt_top hC₁ hC₂, fun a ↦ ?_⟩⟩
  have huniv : (Set.univ : Set (β × γ)) = Set.univ ×ˢ Set.univ := Set.univ_prod_univ.symm
  rw [univProd_apply, huniv, Measure.prod_prod]
  exact mul_le_mul' (hle₁ a) (hle₂ a)

instance instIsMarkovKernelUnivProd (κ₁ : Kernel[universallyMeasurable α] α β) [IsMarkovKernel κ₁]
    (κ₂ : Kernel[universallyMeasurable α] α γ) [IsMarkovKernel κ₂] :
    @IsMarkovKernel α (β × γ) (universallyMeasurable α) (mβ.prod mγ) (univProd κ₁ κ₂) :=
  ⟨fun a ↦ by rw [univProd_apply]; infer_instance⟩

instance instIsSFiniteKernelUnivProd (κ₁ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ₁]
    (κ₂ : Kernel[universallyMeasurable α] α γ) [IsSFiniteKernel κ₂] :
    @IsSFiniteKernel α (β × γ) (universallyMeasurable α) (mβ.prod mγ) (univProd κ₁ κ₂) := by
  refine ⟨⟨fun n ↦ univProd (seq κ₁ (Nat.unpair n).1) (seq κ₂ (Nat.unpair n).2),
    fun _ ↦ inferInstance, ?_⟩⟩
  refine @Kernel.ext α (β × γ) (universallyMeasurable α) (mβ.prod mγ) _ _ fun a ↦ ?_
  refine Measure.ext fun s _ ↦ ?_
  rw [@Kernel.sum_apply α (β × γ) ℕ (universallyMeasurable α) (mβ.prod mγ) _ _ a,
    Measure.sum_apply_of_countable]
  simp only [univProd_apply]
  have (j : ℕ) : SFinite (seq κ₂ j a) := inferInstance
  rw [← Kernel.measure_sum_seq κ₁ a, ← Kernel.measure_sum_seq κ₂ a,
    Measure.prod_sum, Measure.sum_apply_of_countable]
  exact (Nat.pairEquiv.symm.tsum_eq
    fun p : ℕ × ℕ ↦ ((seq κ₁ p.1 a).prod (seq κ₂ p.2 a)) s).symm

/-- Integrating a product-measurable nonnegative function against an $s$-finite universally
measurable kernel yields a `universallyMeasurable α`-measurable function. -/
theorem measurable_lintegral_univ_kernel
    (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    {g : α × β → ℝ≥0∞} (hg : Measurable g) :
    @Measurable α ℝ≥0∞ (universallyMeasurable α) inferInstance
      fun a ↦ ∫⁻ b, g (a, b) ∂(κ a) := by
  refine @Measurable.ennreal_induction (α × β) (mα.prod mβ)
    (motive := fun g ↦ @Measurable α ℝ≥0∞ (universallyMeasurable α) inferInstance
      fun a ↦ ∫⁻ b, g (a, b) ∂(κ a)) ?_ ?_ ?_ g hg
  · intro c s hs
    have h_eq (a : α) :
        (∫⁻ b, Set.indicator s (fun _ ↦ c) (a, b) ∂(κ a)) = c * κ a {b | (a, b) ∈ s} := by
      have heq : (fun b ↦ Set.indicator s (fun _ ↦ c) (a, b)) =
          (Prod.mk a ⁻¹' s).indicator (fun _ ↦ c) := rfl
      rw [heq, lintegral_indicator (measurable_prodMk_left hs),
        MeasureTheory.setLIntegral_const]
      rfl
    simp_rw [h_eq]
    exact (@measurable_universallyMeasurable_prodMk_apply α β mα mβ κ _ s
      hs.universallyMeasurableSet).const_mul c
  · rintro f g - hf - h2f h2g
    simp only [Pi.add_apply]
    have hadd (a : α) :
        ∫⁻ b, (f (a, b) + g (a, b)) ∂(κ a) =
          (∫⁻ b, f (a, b) ∂(κ a)) + ∫⁻ b, g (a, b) ∂(κ a) :=
      lintegral_add_left (hf.comp measurable_prodMk_left) (fun b ↦ g (a, b))
    simp_rw [hadd]
    exact h2f.add h2g
  · intro f hf h2f h3f
    have hmono : ∀ a, Monotone fun n b ↦ f n (a, b) := fun a i j hij b ↦ h2f hij (a, b)
    have hsup (a : α) :
        ∫⁻ b, (⨆ n, f n (a, b)) ∂(κ a) = ⨆ n, ∫⁻ b, f n (a, b) ∂(κ a) :=
      lintegral_iSup (fun n ↦ (hf n).comp measurable_prodMk_left) (hmono a)
    simp_rw [hsup]
    exact Measurable.iSup (mδ := universallyMeasurable α) h3f

/-- Integrating a `universallyMeasurable (α × β)`-measurable nonnegative function against an
$s$-finite universally measurable kernel yields a `universallyMeasurable α`-measurable function. -/
theorem measurable_lintegral_univ_kernel_univ
    (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    {g : α × β → ℝ≥0∞}
    (hg : @Measurable (α × β) ℝ≥0∞ (universallyMeasurable (α × β)) inferInstance g) :
    @Measurable α ℝ≥0∞ (universallyMeasurable α) inferInstance
      fun a ↦ ∫⁻ b, g (a, b) ∂(κ a).toUniversallyMeasurable := by
  refine @Measurable.ennreal_induction (α × β) (universallyMeasurable (α × β))
    (motive := fun g ↦ @Measurable α ℝ≥0∞ (universallyMeasurable α) inferInstance
      fun a ↦ ∫⁻ b, g (a, b) ∂(κ a).toUniversallyMeasurable) ?_ ?_ ?_ g hg
  · intro c s hs
    have h_eq (a : α) :
        (∫⁻ b, Set.indicator s (fun _ ↦ c) (a, b) ∂(κ a).toUniversallyMeasurable) =
          c * κ a {b | (a, b) ∈ s} := by
      have heq : (fun b ↦ Set.indicator s (fun _ ↦ c) (a, b)) =
          (Prod.mk a ⁻¹' s).indicator (fun _ ↦ c) := rfl
      have hs_slice : @MeasurableSet β (universallyMeasurable β) (Prod.mk a ⁻¹' s) :=
        ((@measurable_prodMk_left α β mα mβ a).universallyMeasurable) hs
      rw [heq, @lintegral_indicator β (universallyMeasurable β) _ _ hs_slice,
        @MeasureTheory.setLIntegral_const β (universallyMeasurable β) _ (Prod.mk a ⁻¹' s) c,
        MeasureTheory.toUniversallyMeasurable_apply]
      rfl
    simp_rw [h_eq]
    have hs_um : UniversallyMeasurableSet s := hs
    exact (@measurable_universallyMeasurable_prodMk_apply α β mα mβ κ _ s hs_um).const_mul c
  · rintro f g - hf - h2f h2g
    simp only [Pi.add_apply]
    have hadd (a : α) :
        ∫⁻ b, (f (a, b) + g (a, b)) ∂(κ a).toUniversallyMeasurable =
          (∫⁻ b, f (a, b) ∂(κ a).toUniversallyMeasurable) +
            ∫⁻ b, g (a, b) ∂(κ a).toUniversallyMeasurable :=
      @lintegral_add_left β (universallyMeasurable β) _ _
        (hf.comp ((@measurable_prodMk_left α β mα mβ a).universallyMeasurable))
        (fun b ↦ g (a, b))
    simp_rw [hadd]
    exact h2f.add h2g
  · intro f hf h2f h3f
    have hmono : ∀ a, Monotone fun n b ↦ f n (a, b) := fun a i j hij b ↦ h2f hij (a, b)
    have hsup (a : α) :
        ∫⁻ b, (⨆ n, f n (a, b)) ∂(κ a).toUniversallyMeasurable =
          ⨆ n, ∫⁻ b, f n (a, b) ∂(κ a).toUniversallyMeasurable :=
      @lintegral_iSup β (universallyMeasurable β) (κ a).toUniversallyMeasurable _
        (fun n ↦ (hf n).comp ((@measurable_prodMk_left α β mα mβ a).universallyMeasurable))
        (hmono a)
    simp_rw [hsup]
    exact Measurable.iSup (mδ := universallyMeasurable α) h3f

/-- Composition of an $s$-finite universally measurable kernel
`κ : Kernel[universallyMeasurable α] α β` with a standard kernel
`η : Kernel (α × β) γ`, yielding a `Kernel[universallyMeasurable α] α γ`. -/
noncomputable def univCompKernel (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    (η : Kernel (α × β) γ) :
    Kernel[universallyMeasurable α] α γ :=
  @Kernel.mk α γ (universallyMeasurable α) mγ
    (fun a ↦ (η.comap (fun b ↦ (a, b)) measurable_prodMk_left) ∘ₘ (κ a)) <| by
    refine @Measure.measurable_of_measurable_coe γ α mγ (universallyMeasurable α) _ fun C hC ↦ ?_
    have h_eq (a : α) :
        ((η.comap (fun b ↦ (a, b)) measurable_prodMk_left) ∘ₘ (κ a)) C =
          ∫⁻ b, η (a, b) C ∂(κ a) := by
      let η' := η.comap (fun b ↦ (a, b)) measurable_prodMk_left
      change (κ a).bind η' C = _
      rw [Measure.bind_apply hC η'.measurable.aemeasurable]
      exact lintegral_congr fun b ↦ by simp [η', Kernel.comap_apply]
    simp_rw [h_eq]
    exact measurable_lintegral_univ_kernel κ (η.measurable_coe hC)

/-- Evaluating `univCompKernel κ η` at `a` gives
`(η.comap (fun b ↦ (a, b)) measurable_prodMk_left) ∘ₘ (κ a)`. -/
@[simp]
theorem univCompKernel_apply (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    (η : Kernel (α × β) γ) (a : α) :
    univCompKernel κ η a = (η.comap (fun b ↦ (a, b)) measurable_prodMk_left) ∘ₘ (κ a) :=
  rfl

/-- Iterated Lebesgue integration against `univCompKernel κ η a`. -/
theorem lintegral_univCompKernel (κ : Kernel[universallyMeasurable α] α β) [IsSFiniteKernel κ]
    (η : Kernel (α × β) γ) (a : α) {f : γ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ c, f c ∂(univCompKernel κ η a) = ∫⁻ b, (∫⁻ c, f c ∂η (a, b)) ∂(κ a) := by
  let η' := η.comap (fun b ↦ (a, b)) measurable_prodMk_left
  change ∫⁻ c, f c ∂((κ a).bind η') = _
  rw [Measure.lintegral_bind η'.measurable.aemeasurable hf.aemeasurable]
  exact lintegral_congr fun b ↦ by simp [η', Kernel.comap_apply]

instance instIsFiniteKernelUnivCompKernel (κ : Kernel[universallyMeasurable α] α β)
    [IsFiniteKernel κ] (η : Kernel (α × β) γ) [IsFiniteKernel η] :
    @IsFiniteKernel α γ (universallyMeasurable α) mγ (univCompKernel κ η) := by
  obtain ⟨C₁, hC₁, hle₁⟩ := ‹IsFiniteKernel κ›.exists_univ_le
  obtain ⟨C₂, hC₂, hle₂⟩ := ‹IsFiniteKernel η›.exists_univ_le
  refine ⟨⟨C₁ * C₂, ENNReal.mul_lt_top hC₁ hC₂, fun a ↦ ?_⟩⟩
  let η' := η.comap (fun b ↦ (a, b)) measurable_prodMk_left
  change (κ a).bind η' Set.univ ≤ _
  rw [Measure.bind_apply MeasurableSet.univ η'.measurable.aemeasurable]
  calc
    ∫⁻ b, η' b Set.univ ∂(κ a)
      ≤ ∫⁻ _, C₂ ∂(κ a) := lintegral_mono fun b ↦ by
        simp only [η', Kernel.comap_apply]; exact hle₂ (a, b)
    _ = C₂ * κ a Set.univ := MeasureTheory.lintegral_const C₂
    _ ≤ C₂ * C₁ := mul_le_mul_of_nonneg_left (hle₁ a) zero_le
    _ = C₁ * C₂ := mul_comm C₂ C₁

instance instIsMarkovKernelUnivCompKernel (κ : Kernel[universallyMeasurable α] α β)
    [IsMarkovKernel κ] (η : Kernel (α × β) γ) [IsMarkovKernel η] :
    @IsMarkovKernel α γ (universallyMeasurable α) mγ (univCompKernel κ η) :=
  ⟨fun a ↦ by rw [univCompKernel_apply]; infer_instance⟩

instance instIsSFiniteKernelUnivCompKernel (κ : Kernel[universallyMeasurable α] α β)
    [IsSFiniteKernel κ] (η : Kernel (α × β) γ) [IsSFiniteKernel η] :
    @IsSFiniteKernel α γ (universallyMeasurable α) mγ (univCompKernel κ η) := by
  refine ⟨⟨fun n ↦ univCompKernel (seq κ (Nat.unpair n).1) (seq η (Nat.unpair n).2),
    fun _ ↦ inferInstance, ?_⟩⟩
  refine @Kernel.ext α γ (universallyMeasurable α) mγ _ _ fun a ↦ ?_
  refine Measure.ext fun s hs ↦ ?_
  rw [@Kernel.sum_apply' α γ ℕ (universallyMeasurable α) mγ _ _ a s hs]
  have hterm (n : ℕ) :
      univCompKernel (seq κ (Nat.unpair n).1) (seq η (Nat.unpair n).2) a s =
        ∫⁻ b, seq η (Nat.unpair n).2 (a, b) s ∂(seq κ (Nat.unpair n).1 a) := by
    let η' := (seq η (Nat.unpair n).2).comap (fun b ↦ (a, b)) measurable_prodMk_left
    change (seq κ (Nat.unpair n).1 a).bind η' s = _
    rw [Measure.bind_apply hs η'.measurable.aemeasurable]
    exact lintegral_congr fun b ↦ by simp [η', Kernel.comap_apply]
  simp_rw [hterm]
  have hfull :
      univCompKernel κ η a s = ∫⁻ b, η (a, b) s ∂(κ a) := by
    let η' := η.comap (fun b ↦ (a, b)) measurable_prodMk_left
    change (κ a).bind η' s = _
    rw [Measure.bind_apply hs η'.measurable.aemeasurable]
    exact lintegral_congr fun b ↦ by simp [η', Kernel.comap_apply]
  rw [hfull, ← Kernel.measure_sum_seq κ a, lintegral_sum_measure]
  have hinner (i : ℕ) :
      ∫⁻ b, η (a, b) s ∂(seq κ i a) = ∑' j, ∫⁻ b, seq η j (a, b) s ∂(seq κ i a) := by
    have heq : (fun b ↦ η (a, b) s) = fun b ↦ ∑' j, seq η j (a, b) s := by
      ext b
      rw [← Kernel.measure_sum_seq η (a, b), Measure.sum_apply_of_countable]
    have hmeas (j : ℕ) : Measurable fun b ↦ seq η j (a, b) s :=
      ((seq η j).measurable_coe hs).comp measurable_prodMk_left
    rw [heq, lintegral_tsum fun j ↦ (hmeas j).aemeasurable]
  simp_rw [hinner]
  exact (tsum_prod' (f := fun p : ℕ × ℕ ↦ ∫⁻ b, seq η p.2 (a, b) s ∂(seq κ p.1 a))).symm.trans
    (Nat.pairEquiv.symm.tsum_eq
      fun p : ℕ × ℕ ↦ ∫⁻ b, seq η p.2 (a, b) s ∂(seq κ p.1 a)).symm

/-- Composition of a standard $s$-finite kernel `η : Kernel α β` with a universally
measurable kernel `κ : Kernel[universallyMeasurable β] β γ`, yielding a
`Kernel[universallyMeasurable α] α γ`. -/
noncomputable def compUniv (η : Kernel α β) [IsSFiniteKernel η]
    (κ : Kernel[universallyMeasurable β] β γ) :
    Kernel[universallyMeasurable α] α γ :=
  @Kernel.mk α γ (universallyMeasurable α) mγ
    (fun a ↦ @Measure.bind β γ (universallyMeasurable β) mγ (η a).toUniversallyMeasurable κ) <| by
    refine @Measure.measurable_of_measurable_coe γ α mγ (universallyMeasurable α) _ fun C hC ↦ ?_
    have h_eq (a : α) :
        (@Measure.bind β γ (universallyMeasurable β) mγ (η a).toUniversallyMeasurable κ) C =
          ∫⁻ b, κ b C ∂(η a).toUniversallyMeasurable :=
      @Measure.bind_apply β γ (universallyMeasurable β) mγ
        _ _ _ hC κ.aemeasurable
    simp_rw [h_eq]
    refine measurable_universallyMeasurable_of_forall_ae_eq fun μ _ ↦ ?_
    let ν : Measure β := η ∘ₘ μ
    have hae : AEMeasurable (fun b ↦ κ b C) ν :=
      aemeasurable_of_measurable_universallyMeasurable (κ.measurable_coe hC) ν
    let f₀ : β → ℝ≥0∞ := hae.mk (fun b ↦ κ b C)
    have hf₀_meas : Measurable f₀ := hae.measurable_mk
    let N : Set β := toMeasurable ν {b | κ b C ≠ f₀ b}
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable ν _
    have hN_zero : ν N = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp hae.ae_eq_mk
    have hlint_N : ∫⁻ a, η a N ∂μ = 0 := by
      rwa [← Measure.bind_apply hN_meas η.aemeasurable]
    have hae_a : ∀ᵐ a ∂μ, η a N = 0 :=
      (lintegral_eq_zero_iff (η.measurable_coe hN_meas)).mp hlint_N
    refine ⟨fun a ↦ ∫⁻ b, f₀ b ∂(η a),
      (Measurable.lintegral_kernel_prod_right (κ := η) (f := fun _ b ↦ f₀ b)
        (hf₀_meas.comp measurable_snd)).mono (le_universallyMeasurable α) le_rfl, ?_⟩
    filter_upwards [hae_a] with a ha
    have hae_b : (fun b ↦ κ b C) =ᵐ[η a] f₀ := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (subset_toMeasurable ν _) ha
    rw [lintegral_congr_ae ((ae_eq_toUniversallyMeasurable_iff (η a)).mpr hae_b),
      lintegral_toUniversallyMeasurable_of_aemeasurable (η a) hf₀_meas.aemeasurable]

/-- Evaluating `compUniv η κ` at `a` gives
`@Measure.bind β γ (universallyMeasurable β) mγ (η a).toUniversallyMeasurable κ`. -/
@[simp]
theorem compUniv_apply (η : Kernel α β) [IsSFiniteKernel η]
    (κ : Kernel[universallyMeasurable β] β γ) (a : α) :
    compUniv η κ a =
      @Measure.bind β γ (universallyMeasurable β) mγ (η a).toUniversallyMeasurable κ :=
  rfl

/-- Iterated Lebesgue integration against `compUniv η κ a`. -/
theorem lintegral_compUniv (η : Kernel α β) [IsSFiniteKernel η]
    (κ : Kernel[universallyMeasurable β] β γ)
    (a : α) {f : γ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ c, f c ∂(compUniv η κ a) =
      ∫⁻ b, (∫⁻ c, f c ∂κ b) ∂(η a).toUniversallyMeasurable := by
  rw [compUniv_apply]
  exact @Measure.lintegral_bind β γ (universallyMeasurable β) mγ _ _ _
    κ.aemeasurable hf.aemeasurable

private lemma univ_sandwich (μ : Measure γ) {s : Set γ}
    (hs : UniversallyMeasurableSet s) [SFinite μ] :
    ∃ B₁ B₂ : Set γ, MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ B₁ ⊆ s ∧ s ⊆ B₂ ∧
      (∃ N : Set γ, MeasurableSet N ∧ μ N = 0 ∧ B₂ \ B₁ ⊆ N) ∧ μ B₂ = μ B₁ := by
  obtain ⟨t, ht_meas, hst⟩ := hs.nullMeasurableSet μ
  let N : Set γ := toMeasurable μ (s ∆ t)
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ (s ∆ t)
  have hN_zero : μ N = 0 := by rw [measure_toMeasurable, measure_symmDiff_eq_zero_iff]; exact hst
  have hsub_dt : s ∆ t ⊆ N := subset_toMeasurable μ (s ∆ t)
  have hdiff_sub : (t ∪ N) \ (t \ N) ⊆ N := fun y hy ↦ by
    rcases hy.1 with hyt | hyN
    · by_contra hyN; exact hy.2 ⟨hyt, hyN⟩
    · exact hyN
  refine ⟨t \ N, t ∪ N, ht_meas.diff hN_meas, ht_meas.union hN_meas, ?_, ?_,
    ⟨N, hN_meas, hN_zero, hdiff_sub⟩, ?_⟩
  · intro y hy; by_contra hys; exact hy.2 (hsub_dt (Or.inr ⟨hy.1, hys⟩))
  · intro y hys
    by_cases hyt : y ∈ t
    · exact Or.inl hyt
    · exact Or.inr (hsub_dt (Or.inl ⟨hys, hyt⟩))
  · refine le_antisymm ?_ (measure_mono (fun _ hy ↦ Or.inl hy.1))
    calc
      μ (t ∪ N) ≤ μ ((t \ N) ∪ ((t ∪ N) \ (t \ N))) := measure_mono fun y hy ↦ by
        by_cases hy1 : y ∈ t \ N <;> [exact Or.inl hy1; exact Or.inr ⟨hy, hy1⟩]
      _ ≤ μ (t \ N) + μ ((t ∪ N) \ (t \ N)) := measure_union_le _ _
      _ ≤ μ (t \ N) + μ N := add_le_add_right (measure_mono hdiff_sub) (μ (t \ N))
      _ = μ (t \ N) := by rw [hN_zero, add_zero]

instance instIsFiniteKernelCompUniv (η : Kernel α β) [IsFiniteKernel η]
    (κ : Kernel[universallyMeasurable β] β γ) [IsFiniteKernel κ] :
    @IsFiniteKernel α γ (universallyMeasurable α) mγ (compUniv η κ) := by
  obtain ⟨C₁, hC₁, hle₁⟩ := ‹IsFiniteKernel η›.exists_univ_le
  obtain ⟨C₂, hC₂, hle₂⟩ := ‹IsFiniteKernel κ›.exists_univ_le
  refine ⟨⟨C₁ * C₂, ENNReal.mul_lt_top hC₁ hC₂, fun a ↦ ?_⟩⟩
  rw [compUniv_apply, @Measure.bind_apply β γ (universallyMeasurable β) mγ _ _ _
    MeasurableSet.univ κ.aemeasurable]
  calc
    ∫⁻ b, κ b Set.univ ∂(η a).toUniversallyMeasurable
      ≤ ∫⁻ _, C₂ ∂(η a).toUniversallyMeasurable := lintegral_mono fun b ↦ hle₂ b
    _ = C₂ * (η a).toUniversallyMeasurable Set.univ := MeasureTheory.lintegral_const C₂
    _ ≤ C₂ * C₁ := mul_le_mul_of_nonneg_left (by simpa using hle₁ a) zero_le
    _ = C₁ * C₂ := mul_comm C₂ C₁

instance instIsMarkovKernelCompUniv (η : Kernel α β) [IsMarkovKernel η]
    (κ : Kernel[universallyMeasurable β] β γ) [IsMarkovKernel κ] :
    @IsMarkovKernel α γ (universallyMeasurable α) mγ (compUniv η κ) := by
  refine ⟨fun a ↦ ⟨?_⟩⟩
  rw [compUniv_apply, @Measure.bind_apply β γ (universallyMeasurable β) mγ _ _ _
    MeasurableSet.univ κ.aemeasurable]
  simp_rw [measure_univ, lintegral_one]
  exact measure_univ (μ := (η a).toUniversallyMeasurable)

instance instIsSFiniteKernelCompUniv (η : Kernel α β) [IsSFiniteKernel η]
    (κ : Kernel[universallyMeasurable β] β γ) [IsSFiniteKernel κ] :
    @IsSFiniteKernel α γ (universallyMeasurable α) mγ (compUniv η κ) := by
  refine ⟨⟨fun n ↦ compUniv (seq η (Nat.unpair n).1) (seq κ (Nat.unpair n).2),
    fun _ ↦ inferInstance, ?_⟩⟩
  refine @Kernel.ext α γ (universallyMeasurable α) mγ _ _ fun a ↦ ?_
  refine Measure.ext fun s hs ↦ ?_
  rw [@Kernel.sum_apply' α γ ℕ (universallyMeasurable α) mγ _ _ a s hs,
    compUniv_apply, @Measure.bind_apply β γ (universallyMeasurable β) mγ _ _ _ hs κ.aemeasurable]
  have hsum_eta :
      ((η a).toUniversallyMeasurable : @Measure β (universallyMeasurable β)) =
        @Measure.sum β ℕ (universallyMeasurable β)
          fun i ↦ (seq η i a).toUniversallyMeasurable := by
    refine (@eq_toUniversallyMeasurable_of_forall_measurableSet β mβ (η a) _
      (@Measure.sum β ℕ (universallyMeasurable β)
        fun i ↦ (seq η i a).toUniversallyMeasurable) fun t ht ↦ ?_).symm
    rw [@Measure.sum_apply_of_countable β ℕ (universallyMeasurable β) _ _ t]
    simp_rw [toUniversallyMeasurable_apply_of_measurableSet _ ht]
    rw [← @Measure.sum_apply_of_countable β ℕ mβ _ _ t, Kernel.measure_sum_seq η]
  rw [hsum_eta, lintegral_sum_measure]
  have hinner (i : ℕ) :
      ∫⁻ b, κ b s ∂(seq η i a).toUniversallyMeasurable =
        ∑' j, compUniv (seq η i) (seq κ j) a s := by
    have heq (b : β) : κ b s = ∑' j, seq κ j b s := by
      rw [← Kernel.measure_sum_seq κ b, Measure.sum_apply_of_countable]
    simp_rw [heq]
    rw [lintegral_tsum fun j ↦ ((seq κ j).measurable_coe hs).aemeasurable]
    refine tsum_congr fun j ↦ ?_
    rw [compUniv_apply, @Measure.bind_apply β γ (universallyMeasurable β) mγ _ _ _ hs
      (seq κ j).aemeasurable]
  simp_rw [hinner]
  exact (tsum_prod' (f := fun p : ℕ × ℕ ↦ compUniv (seq η p.1) (seq κ p.2) a s)).symm.trans
    (Nat.pairEquiv.symm.tsum_eq
      fun p : ℕ × ℕ ↦ compUniv (seq η p.1) (seq κ p.2) a s).symm

/-- Iterated Lebesgue integration of a `universallyMeasurable γ`-measurable nonnegative function
against `(compUniv η κ a).toUniversallyMeasurable`. -/
theorem lintegral_compUniv_univ (η : Kernel α β) [IsSFiniteKernel η]
    (κ : Kernel[universallyMeasurable β] β γ) [IsSFiniteKernel κ]
    (a : α) {f : γ → ℝ≥0∞}
    (hf : @Measurable γ ℝ≥0∞ (universallyMeasurable γ) inferInstance f) :
    ∫⁻ c, f c ∂(compUniv η κ a).toUniversallyMeasurable =
      ∫⁻ b, (∫⁻ c, f c ∂(κ b).toUniversallyMeasurable) ∂(η a).toUniversallyMeasurable := by
  refine @Measurable.ennreal_induction γ (universallyMeasurable γ)
    (motive := fun f ↦
      ∫⁻ c, f c ∂(compUniv η κ a).toUniversallyMeasurable =
        ∫⁻ b, (∫⁻ c, f c ∂(κ b).toUniversallyMeasurable) ∂(η a).toUniversallyMeasurable)
    ?_ ?_ ?_ f hf
  · intro c s hs
    have hs_um : UniversallyMeasurableSet s := hs
    let μ : Measure γ := compUniv η κ a
    obtain ⟨B₁, B₂, hB₁_meas, hB₂_meas, hsub₁, hsub₂, ⟨N, hN_meas, hN_zero, hdiff_sub⟩, hB₂_eq⟩ :=
      univ_sandwich μ hs_um
    have hμB₁ : μ B₁ = ∫⁻ b, κ b B₁ ∂(η a).toUniversallyMeasurable := by
      dsimp only [μ]
      rw [compUniv_apply, @Measure.bind_apply β γ (universallyMeasurable β) mγ _ _ _ hB₁_meas
        κ.aemeasurable]
    have hdiff_int : ∫⁻ b, (κ b B₂ - κ b B₁) ∂(η a).toUniversallyMeasurable = 0 := by
      have hdiff_le (b : β) : κ b B₂ - κ b B₁ ≤ κ b N := by
        refine tsub_le_iff_right.mpr ?_
        calc
          κ b B₂ ≤ κ b (B₁ ∪ (B₂ \ B₁)) := measure_mono fun y hy ↦ by
            by_cases hy1 : y ∈ B₁ <;> [exact Or.inl hy1; exact Or.inr ⟨hy, hy1⟩]
          _ ≤ κ b B₁ + κ b (B₂ \ B₁) := measure_union_le B₁ (B₂ \ B₁)
          _ ≤ κ b B₁ + κ b N := add_le_add_right (measure_mono hdiff_sub) (κ b B₁)
          _ = κ b N + κ b B₁ := add_comm _ _
      refine le_antisymm ?_ zero_le
      calc
        ∫⁻ b, (κ b B₂ - κ b B₁) ∂(η a).toUniversallyMeasurable
            ≤ ∫⁻ b, κ b N ∂(η a).toUniversallyMeasurable := lintegral_mono hdiff_le
        _ = μ N := by
            dsimp only [μ]
            rw [compUniv_apply, @Measure.bind_apply β γ (universallyMeasurable β) mγ _ _ _
              hN_meas κ.aemeasurable]
        _ = 0 := hN_zero
    have hae_diff : ∀ᵐ b ∂(η a).toUniversallyMeasurable, κ b B₂ - κ b B₁ = 0 :=
      (lintegral_eq_zero_iff
        ((κ.measurable_coe hB₂_meas).sub (κ.measurable_coe hB₁_meas))).mp hdiff_int
    have hae_B : ∀ᵐ b ∂(η a).toUniversallyMeasurable, κ b B₂ = κ b B₁ := by
      filter_upwards [hae_diff] with b hb
      exact le_antisymm (tsub_eq_zero_iff_le.mp hb)
        (measure_mono (hsub₁.trans hsub₂))
    have hae_s : ∀ᵐ b ∂(η a).toUniversallyMeasurable, κ b s = κ b B₁ := by
      filter_upwards [hae_B] with b hb
      exact le_antisymm (hb ▸ measure_mono hsub₂) (measure_mono hsub₁)
    have hind_const (b : β) :
        (∫⁻ z, s.indicator (fun _ ↦ c) z ∂(κ b).toUniversallyMeasurable) = c * κ b s := by
      rw [@lintegral_indicator γ (universallyMeasurable γ) _ _ hs,
        @MeasureTheory.setLIntegral_const γ (universallyMeasurable γ) _ s c,
        MeasureTheory.toUniversallyMeasurable_apply]
    simp_rw [hind_const]
    have hmul_s : (fun b ↦ c * κ b s) =ᵐ[(η a).toUniversallyMeasurable] fun b ↦ c * κ b B₁ := by
      filter_upwards [hae_s] with b hb; rw [hb]
    rw [@lintegral_indicator γ (universallyMeasurable γ) _ _ hs,
      @MeasureTheory.setLIntegral_const γ (universallyMeasurable γ) _ s c,
      MeasureTheory.toUniversallyMeasurable_apply, lintegral_congr_ae hmul_s,
      @lintegral_const_mul β (universallyMeasurable β) _ c
        (fun b ↦ κ b B₁) (κ.measurable_coe hB₁_meas),
      le_antisymm (hB₂_eq ▸ measure_mono hsub₂) (measure_mono hsub₁), hμB₁]
  · rintro g₁ g₂ - hg₁ hg₂ h1 h2
    simp only [Pi.add_apply]
    have hg_meas_left :
        @Measurable β ℝ≥0∞ (universallyMeasurable β) inferInstance
          fun b ↦ ∫⁻ c, g₁ c ∂(κ b).toUniversallyMeasurable := by
      let g' : β × γ → ℝ≥0∞ := fun p ↦ g₁ p.2
      exact measurable_lintegral_univ_kernel_univ κ (hg₁.comp measurable_snd.universallyMeasurable)
    have hadd_b (b : β) :
        (∫⁻ c, (g₁ c + g₂ c) ∂(κ b).toUniversallyMeasurable) =
          (∫⁻ c, g₁ c ∂(κ b).toUniversallyMeasurable) +
            ∫⁻ c, g₂ c ∂(κ b).toUniversallyMeasurable :=
      @lintegral_add_left γ (universallyMeasurable γ) _ _ hg₁ (fun c ↦ g₂ c)
    simp_rw [hadd_b]
    rw [@lintegral_add_left γ (universallyMeasurable γ) _ _ hg₁,
      @lintegral_add_left β (universallyMeasurable β) _ _ hg_meas_left, h1, h2]
  · intro gₙ hgₙ hmono ih
    have hg_meas (n : ℕ) :
        @Measurable β ℝ≥0∞ (universallyMeasurable β) inferInstance
          fun b ↦ ∫⁻ c, gₙ n c ∂(κ b).toUniversallyMeasurable :=
      measurable_lintegral_univ_kernel_univ κ ((hgₙ n).comp measurable_snd.universallyMeasurable)
    have hmono_int : Monotone fun n b ↦ ∫⁻ c, gₙ n c ∂(κ b).toUniversallyMeasurable :=
      fun i j hij b ↦ lintegral_mono (hmono hij)
    have hsup_b (b : β) :
        ∫⁻ c, (⨆ n, gₙ n c) ∂(κ b).toUniversallyMeasurable =
          ⨆ n, ∫⁻ c, gₙ n c ∂(κ b).toUniversallyMeasurable :=
      @lintegral_iSup γ (universallyMeasurable γ) _ _ hgₙ hmono
    simp_rw [hsup_b]
    rw [@lintegral_iSup γ (universallyMeasurable γ) _ _ hgₙ hmono,
      @lintegral_iSup β (universallyMeasurable β) _ _ hg_meas hmono_int]
    exact iSup_congr ih

end SliceMeasurabilityAndMapUnivProd

/-! ### `ProbabilityMeasure`-valued kernels -/

section KernelsAndCompProd

variable {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]

/-- Viewing a universally measurable Markov kernel `κ` as a `universallyMeasurable α`-measurable
map into `ProbabilityMeasure β`. -/
theorem measurable_universallyMeasurable_kernel_toProbabilityMeasure
    (κ : Kernel[universallyMeasurable α] α β) [IsMarkovKernel κ] :
    @Measurable α (ProbabilityMeasure β) (universallyMeasurable α) inferInstance
      fun a ↦ (⟨κ a, inferInstance⟩ : ProbabilityMeasure β) :=
  κ.measurable.subtype_mk

/-- Building a Markov `Kernel[universallyMeasurable α] α β` from a
`universallyMeasurable α`-measurable map `f : α → ProbabilityMeasure β`. -/
noncomputable def ofUnivProba (f : α → ProbabilityMeasure β)
    (hf : @Measurable α (ProbabilityMeasure β) (universallyMeasurable α) inferInstance f) :
    Kernel[universallyMeasurable α] α β :=
  @Kernel.mk α β (universallyMeasurable α) mβ (fun a ↦ (f a : Measure β))
    (measurable_subtype_coe.comp hf)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.ofUnivProba`. -/
theorem ofUnivProba_def (f : α → ProbabilityMeasure β)
    (hf : @Measurable α (ProbabilityMeasure β) (universallyMeasurable α) inferInstance f) :
    (ofUnivProba f hf : α → Measure β) = fun a ↦ (f a : Measure β) :=
  rfl

/-- Evaluating `ofUnivProba f hf` at `a` recovers `(f a : Measure β)`. -/
@[simp]
theorem ofUnivProba_apply (f : α → ProbabilityMeasure β)
    (hf : @Measurable α (ProbabilityMeasure β) (universallyMeasurable α) inferInstance f) (a : α) :
    ofUnivProba f hf a = (f a : Measure β) :=
  rfl

instance instIsMarkovKernelOfUnivProba (f : α → ProbabilityMeasure β)
    (hf : @Measurable α (ProbabilityMeasure β) (universallyMeasurable α) inferInstance f) :
    @IsMarkovKernel α β (universallyMeasurable α) mβ (ofUnivProba f hf) :=
  ⟨fun a ↦ (f a).prop⟩

end KernelsAndCompProd

end ProbabilityTheory.Kernel

end UniversallyMeasurableKernels

end
