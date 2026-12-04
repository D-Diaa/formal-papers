module

public import PaperLib.Dynamics.Surface.FlatTranslationSurface
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm

/-!
# Katok–Zemlyakov Wind-Tree Unfoldings and Directional Translation Flows

Canonical geometric and dynamical definitions and proved base-case/sharpness theorems for
directional translation flows on analytic translation surfaces and the canonical Katok–Zemlyakov
4-sheeted unfolding of periodic and random rectangular-obstacle billiard tables.

## Main definitions

* `PaperLib.Dynamics.IsFlatNullSet`: subsets whose image in every flat chart has 2D Lebesgue
  measure zero.
* `PaperLib.Dynamics.IsFlatChartAreaMeasure`: Borel measures assigning measure zero to
  `oneFormZeroSet S.form` and agreeing with 2D Lebesgue volume on every flat chart.
* `PaperLib.Dynamics.IsDirectionalTranslationFlow`: Borel-measurable directional translation flows
  obeying the flat-null-a.e. flow group law `Φ (s + t) x = Φ s (Φ t x)` and matching straight-line
  motion in every flat chart.
* `PaperLib.Dynamics.IsFiniteTypeTranslationSurface`,
  `PaperLib.Dynamics.HasConservativeNonErgodicFlow`,
  `PaperLib.Dynamics.HasMinimalErgodicDirectionFlow`.
* `PaperLib.Dynamics.WindTreeParam`, `PaperLib.Dynamics.windTreeHalfParam`,
  `PaperLib.Dynamics.windTreeConfigTable`, `PaperLib.Dynamics.WindTreeUnfoldingSpace`,
  `PaperLib.Dynamics.windTreeUnfoldingProj`: canonical 4-sheeted reflection-glued Katok–Zemlyakov
  unfolding space and branched covering projection.
* `PaperLib.Dynamics.IsKatokZemlyakovWindTreeUnfolding`,
  `PaperLib.Dynamics.IsWindTreeUnfoldingCover`,
  `PaperLib.Dynamics.IsRandomWindTreeUnfoldingCover`: rigid analytic unfolding predicates with
  order-`2` (`6π` cone angle) corner zeros and flat-chart pullback of `dz`, agreeing identically at
  `cfg ≡ true` and `a = b = 1 / 2`.

## Main results

* `PaperLib.Dynamics.IsFlatChartAreaMeasure.measure_eq_zero_of_isFlatNullSet`,
  `PaperLib.Dynamics.IsDirectionalTranslationFlow.ae_add`.
* `PaperLib.Dynamics.isDirectionalTranslationFlow_complexPlane`,
  `PaperLib.Dynamics.isDirectionalTranslationFlow_complexPlane_unique`,
  `PaperLib.Dynamics.not_conservative_complexPlaneTranslationSurface`,
  `PaperLib.Dynamics.isFlatChartAreaMeasure_complexPlane`,
  `PaperLib.Dynamics.not_exists_isDirectionalTranslationFlow_flatDisk`.
* `PaperLib.Dynamics.windTreeUnfoldingSpace_fiber_card`,
  `PaperLib.Dynamics.windTreeUnfoldingSpace_connected_of_exists_true`,
  `PaperLib.Dynamics.windTreeUnfoldingSpace_not_connected_allFalse`.
* `PaperLib.Dynamics.isRandomWindTreeUnfoldingCover_allTrue_iff`,
  `PaperLib.Dynamics.isKatokZemlyakovWindTreeUnfolding_unique`,
  `PaperLib.Dynamics.not_isKatokZemlyakovWindTreeUnfolding_allFalse`,
  `PaperLib.Dynamics.not_isRandomWindTreeUnfoldingCover_allFalse`,
  `PaperLib.Dynamics.not_isKatokZemlyakovWindTreeUnfolding_flatDisk`.

## References

* A. N. Zemlyakov and A. B. Katok, *Topological transitivity of billiards in polygons*,
  Mat. Zametki **18** (1975), no. 2, 291–300.
* S. Troubetzkoy, *Typical recurrence for the Ehrenfest wind-tree model*,
  J. Stat. Phys. **141** (2010), no. 1, 60–67.
* P. Hubert, S. Lelièvre, and S. Troubetzkoy, *The Ehrenfest wind-tree model: periodic directions,
  recurrence, diffusion*, J. Reine Angew. Math. **656** (2011), 223–244.
-/

public section

open scoped Manifold Topology MatrixGroups ComplexConjugate ContDiff ENNReal NNReal
open IsManifold TauCeti.RiemannSurface MeasureTheory Set Filter TopologicalSpace Metric Dynamics

namespace PaperLib.Dynamics

/-! ### 1. Flat-Area Measures and Directional Translation Flows -/

/-- `ℂ` carries `HasGroupoid ℂ translationGroupoid` via its identity atlas. -/
instance instHasGroupoidComplexTranslation : HasGroupoid ℂ translationGroupoid :=
  ⟨fun {e₁ e₂} he₁ he₂ ↦ by
    change e₁ = OpenPartialHomeomorph.refl ℂ at he₁
    change e₂ = OpenPartialHomeomorph.refl ℂ at he₂
    subst he₁; subst he₂
    simpa using translationGroupoid.id_mem⟩

/-- Canonical model `AnalyticTranslationSurface` structure `(ℂ, dz)` on the Euclidean plane. -/
noncomputable abbrev complexPlaneTranslationSurface : AnalyticTranslationSurface where
  Carrier := ℂ
  form := canonicalTranslationOneForm ℂ
  holomorphic x := (canonicalTranslationOneForm_holomorphicAt_and_ne_zero x).1
  form_ne_zero h0 :=
    (canonicalTranslationOneForm_holomorphicAt_and_ne_zero (0 : ℂ)).2 (by rw [h0]; rfl)

/-- Canonical Borel `MeasurableSpace` on an `AnalyticTranslationSurface`. -/
@[expose, reducible]
def analyticSurfaceMeasurableSpace (S : AnalyticTranslationSurface) :
    MeasurableSpace S.Carrier :=
  borel S.Carrier

theorem analyticSurfaceMeasurableSpace_def (S : AnalyticTranslationSurface) :
    analyticSurfaceMeasurableSpace S = borel S.Carrier := by rfl

/-- Flat-chart Lebesgue area coupling: `μ` assigns measure `0` to `oneFormZeroSet S.form` and
agrees with 2D Lebesgue `MeasureTheory.volume` on every flat chart of `S.form`. -/
def IsFlatChartAreaMeasure (S : AnalyticTranslationSurface)
    (μ : @Measure S.Carrier (analyticSurfaceMeasurableSpace S)) : Prop :=
  let _ : MeasurableSpace S.Carrier := analyticSurfaceMeasurableSpace S
  μ (oneFormZeroSet S.form) = 0 ∧
    ∀ (φ : OpenPartialHomeomorph S.Carrier ℂ), isFlatChart S.form φ →
      ∀ U ⊆ φ.target, MeasurableSet U → μ (φ.symm '' U) = MeasureTheory.volume U

theorem IsFlatChartAreaMeasure_def (S : AnalyticTranslationSurface)
    (μ : @Measure S.Carrier (analyticSurfaceMeasurableSpace S)) :
    IsFlatChartAreaMeasure S μ ↔
      let _ : MeasurableSpace S.Carrier := analyticSurfaceMeasurableSpace S
      μ (oneFormZeroSet S.form) = 0 ∧
        ∀ (φ : OpenPartialHomeomorph S.Carrier ℂ), isFlatChart S.form φ →
          ∀ U ⊆ φ.target, MeasurableSet U → μ (φ.symm '' U) = MeasureTheory.volume U := by
  rfl

/-- A subset `E ⊆ S.Carrier` is flat-null if its coordinate image in every flat chart of `S.form`
has 2-dimensional Lebesgue measure zero. -/
def IsFlatNullSet (S : AnalyticTranslationSurface) (E : Set S.Carrier) : Prop :=
  ∀ (φ : OpenPartialHomeomorph S.Carrier ℂ), isFlatChart S.form φ →
    MeasureTheory.volume (φ '' (E ∩ φ.source)) = 0

theorem IsFlatNullSet_def (S : AnalyticTranslationSurface) (E : Set S.Carrier) :
    IsFlatNullSet S E ↔
      ∀ (φ : OpenPartialHomeomorph S.Carrier ℂ), isFlatChart S.form φ →
        MeasureTheory.volume (φ '' (E ∩ φ.source)) = 0 := by
  rfl

/-- Every Borel-measurable flat-null set has measure zero under any flat-chart area measure `μ`. -/
theorem IsFlatChartAreaMeasure.measure_eq_zero_of_isFlatNullSet
    {S : AnalyticTranslationSurface}
    {μ : @Measure S.Carrier (analyticSurfaceMeasurableSpace S)}
    (hμ : IsFlatChartAreaMeasure S μ) {E : Set S.Carrier}
    (hEm : @MeasurableSet S.Carrier (analyticSurfaceMeasurableSpace S) E)
    (hEnull : IsFlatNullSet S E) :
    μ E = 0 := by
  let _ : MeasurableSpace S.Carrier := analyticSurfaceMeasurableSpace S
  have hborel : BorelSpace S.Carrier := ⟨rfl⟩
  let Reg : Set S.Carrier := (oneFormZeroSet S.form)ᶜ
  have hchart : ∀ x : Reg, ∃ φ : OpenPartialHomeomorph S.Carrier ℂ,
      isFlatChart S.form φ ∧ (x : S.Carrier) ∈ φ.source :=
    fun x ↦ exists_isFlatChart S.holomorphic x.2
  choose φ hφ_flat hφ_mem using hchart
  obtain ⟨T, hT_count, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : Reg ↦ (φ x).source)
      (fun x ↦ (φ x).open_source)
  have hreg_sub : Reg ⊆ ⋃ x ∈ T, (φ x).source := by
    intro y hy
    rw [hT_cov]
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hφ_mem ⟨y, hy⟩⟩
  have hE_sub : E ⊆ oneFormZeroSet S.form ∪ ⋃ x ∈ T, (E ∩ (φ x).source) := by
    intro y hy
    by_cases h0 : y ∈ oneFormZeroSet S.form
    · exact Or.inl h0
    · right
      obtain ⟨x, hxT, hyx⟩ := Set.mem_iUnion₂.mp (hreg_sub h0)
      exact Set.mem_iUnion₂.mpr ⟨x, hxT, hy, hyx⟩
  refine measure_mono_null hE_sub (measure_union_null hμ.1 ?_)
  refine (measure_biUnion_null_iff hT_count).mpr fun x _ ↦ ?_
  let ψ := φ x
  let U : Set ℂ := ψ '' (E ∩ ψ.source)
  have hU_sub : U ⊆ ψ.target := by
    rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
    exact ψ.map_source hy
  have hU_eq : U = ψ.target ∩ ψ.symm ⁻¹' (E ∩ ψ.source) := by
    ext z
    constructor
    · rintro ⟨y, ⟨hyE, hyS⟩, rfl⟩
      exact ⟨ψ.map_source hyS, by rwa [ψ.left_inv hyS], by rwa [ψ.left_inv hyS]⟩
    · rintro ⟨hzT, hyE, hyS⟩
      exact ⟨ψ.symm z, ⟨hyE, hyS⟩, ψ.right_inv hzT⟩
  have hU_meas : MeasurableSet U := by
    rw [hU_eq]
    have hcont : Continuous (fun z : ψ.target ↦ ψ.symm z) :=
      ψ.continuousOn_symm.comp_continuous continuous_subtype_val fun z ↦ z.2
    have hms : MeasurableSet (E ∩ ψ.source) := hEm.inter ψ.open_source.measurableSet
    have hpre : MeasurableSet ((fun z : ψ.target ↦ ψ.symm z) ⁻¹' (E ∩ ψ.source)) :=
      hcont.measurable hms
    have hval : Subtype.val '' ((fun z : ψ.target ↦ ψ.symm z) ⁻¹' (E ∩ ψ.source)) =
        ψ.target ∩ ψ.symm ⁻¹' (E ∩ ψ.source) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
      exact ⟨fun ⟨w, hwT, hwE, hEq⟩ ↦ hEq ▸ ⟨hwT, hwE⟩, fun ⟨hzT, hzE⟩ ↦ ⟨z, hzT, hzE, rfl⟩⟩
    rw [← hval]
    exact (MeasurableEmbedding.subtype_coe ψ.open_target.measurableSet).measurableSet_image.mpr hpre
  have hsymm_U : ψ.symm '' U = E ∩ ψ.source := by
    ext y
    constructor
    · rintro ⟨z, ⟨w, ⟨hwE, hwS⟩, rfl⟩, rfl⟩
      rw [ψ.left_inv hwS]
      exact ⟨hwE, hwS⟩
    · rintro ⟨hyE, hyS⟩
      exact ⟨ψ y, ⟨y, ⟨hyE, hyS⟩, rfl⟩, ψ.left_inv hyS⟩
  rw [← hsymm_U, hμ.2 ψ (hφ_flat x) U hU_sub hU_meas]
  exact hEnull ψ (hφ_flat x)

/-- Finite-type predicate on an `AnalyticTranslationSurface`: finite total flat area together with
a biholomorphic open embedding into a compact Riemann surface with finite complement. -/
def IsFiniteTypeTranslationSurface (S : AnalyticTranslationSurface) : Prop :=
  (∃ (Xbar : Type) (_ : TopologicalSpace Xbar) (_ : T2Space Xbar) (_ : CompactSpace Xbar)
      (_ : ChartedSpace ℂ Xbar) (_ : IsManifold 𝓘(ℂ) ω Xbar) (ι : S.Carrier → Xbar),
      Topology.IsOpenEmbedding ι ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ι ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (Function.invFun ι) (Set.range ι) ∧
      (Set.range ι)ᶜ.Finite) ∧
    ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ (φ : OpenPartialHomeomorph S.Carrier ℂ), isFlatChart S.form φ →
        MeasureTheory.volume φ.target ≤ B

theorem IsFiniteTypeTranslationSurface_def (S : AnalyticTranslationSurface) :
    IsFiniteTypeTranslationSurface S ↔
      (∃ (Xbar : Type) (_ : TopologicalSpace Xbar) (_ : T2Space Xbar) (_ : CompactSpace Xbar)
          (_ : ChartedSpace ℂ Xbar) (_ : IsManifold 𝓘(ℂ) ω Xbar) (ι : S.Carrier → Xbar),
          Topology.IsOpenEmbedding ι ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ι ∧
          ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (Function.invFun ι) (Set.range ι) ∧
          (Set.range ι)ᶜ.Finite) ∧
        ∃ B : ℝ≥0∞, B < ⊤ ∧
          ∀ (φ : OpenPartialHomeomorph S.Carrier ℂ), isFlatChart S.form φ →
            MeasureTheory.volume φ.target ≤ B :=
  Iff.rfl

/-- Concrete directional translation flow on an `AnalyticTranslationSurface` `(X, ω)` in angle `θ`:
1. `Φ 0 = id` and every time-`t` map `Φ t` is Borel measurable (`analyticSurfaceMeasurableSpace S`);
2. there exists a Borel-measurable flat-null singular-orbit set `E` (`IsFlatNullSet S E`,
   containing `oneFormZeroSet S.form`) whose complement is `Φ`-invariant and on which `Φ` obeys the
   additive flow group law `Φ (s + t) x = Φ s (Φ t x)` for all `s, t : ℝ`;
3. in every flat chart `φ` (`ω = φ^* dz`), whenever the straight segment from `φ x` to
   `φ x + t e^{iθ}` stays inside `φ.target`, `Φ t x ∈ φ.source` and
   `φ (Φ t x) = φ x + t e^{iθ}`. -/
def IsDirectionalTranslationFlow (S : AnalyticTranslationSurface) (θ : ℝ)
    (Φ : ℝ → S.Carrier → S.Carrier) : Prop :=
  let _ : MeasurableSpace S.Carrier := analyticSurfaceMeasurableSpace S
  (∀ x, Φ 0 x = x) ∧
    (∀ t : ℝ, Measurable (Φ t)) ∧
    (∃ E : Set S.Carrier,
      MeasurableSet E ∧
        IsFlatNullSet S E ∧
        oneFormZeroSet S.form ⊆ E ∧
        (∀ t : ℝ, ∀ x ∉ E, Φ t x ∉ E) ∧
        (∀ s t : ℝ, ∀ x ∉ E, Φ (s + t) x = Φ s (Φ t x))) ∧
    ∀ (φ : OpenPartialHomeomorph S.Carrier ℂ) (_ : isFlatChart S.form φ) (x : S.Carrier)
      (_ : x ∈ φ.source) (t : ℝ),
      segment ℝ (φ x) (φ x + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ⊆ φ.target →
      Φ t x ∈ φ.source ∧ φ (Φ t x) = φ x + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

theorem IsDirectionalTranslationFlow_def (S : AnalyticTranslationSurface) (θ : ℝ)
    (Φ : ℝ → S.Carrier → S.Carrier) :
    IsDirectionalTranslationFlow S θ Φ ↔
      let _ : MeasurableSpace S.Carrier := analyticSurfaceMeasurableSpace S
      (∀ x, Φ 0 x = x) ∧
        (∀ t : ℝ, Measurable (Φ t)) ∧
        (∃ E : Set S.Carrier,
          MeasurableSet E ∧
            IsFlatNullSet S E ∧
            oneFormZeroSet S.form ⊆ E ∧
            (∀ t : ℝ, ∀ x ∉ E, Φ t x ∉ E) ∧
            (∀ s t : ℝ, ∀ x ∉ E, Φ (s + t) x = Φ s (Φ t x))) ∧
        ∀ (φ : OpenPartialHomeomorph S.Carrier ℂ) (_ : isFlatChart S.form φ) (x : S.Carrier)
          (_ : x ∈ φ.source) (t : ℝ),
          segment ℝ (φ x) (φ x + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ⊆ φ.target →
          Φ t x ∈ φ.source ∧ φ (Φ t x) = φ x + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  Iff.rfl

/-- Every directional translation flow satisfies the a.e. semigroup law `Φ (s + t) =ᵐ[μ] Φ s ∘ Φ t`
with respect to any flat-chart area measure `μ`. -/
theorem IsDirectionalTranslationFlow.ae_add
    {S : AnalyticTranslationSurface} {θ : ℝ} {Φ : ℝ → S.Carrier → S.Carrier}
    (hΦ : IsDirectionalTranslationFlow S θ Φ)
    {μ : @Measure S.Carrier (analyticSurfaceMeasurableSpace S)}
    (hμ : IsFlatChartAreaMeasure S μ) (s t : ℝ) :
    ∀ᵐ x ∂μ, Φ (s + t) x = Φ s (Φ t x) := by
  let _ : MeasurableSpace S.Carrier := analyticSurfaceMeasurableSpace S
  obtain ⟨-, -, ⟨E, hEm, hEnull, -, -, hgroup⟩, -⟩ := hΦ
  have hμE : μ E = 0 := hμ.measure_eq_zero_of_isFlatNullSet hEm hEnull
  filter_upwards [compl_mem_ae_iff.mpr hμE] with x hx
  exact hgroup s t x hx

/-- Conservative and non-ergodic directional translation flow in angle `θ` with respect to `μ`. -/
def HasConservativeNonErgodicFlow (S : AnalyticTranslationSurface)
    (μ : @Measure S.Carrier (analyticSurfaceMeasurableSpace S)) (θ : ℝ) : Prop :=
  let _ : MeasurableSpace S.Carrier := analyticSurfaceMeasurableSpace S
  ∃ Φ : ℝ → S.Carrier → S.Carrier,
    IsDirectionalTranslationFlow S θ Φ ∧ Conservative (Φ 1) μ ∧ ¬ Ergodic (Φ 1) μ

theorem HasConservativeNonErgodicFlow_def (S : AnalyticTranslationSurface)
    (μ : @Measure S.Carrier (analyticSurfaceMeasurableSpace S)) (θ : ℝ) :
    HasConservativeNonErgodicFlow S μ θ ↔
      let _ : MeasurableSpace S.Carrier := analyticSurfaceMeasurableSpace S
      ∃ Φ : ℝ → S.Carrier → S.Carrier,
        IsDirectionalTranslationFlow S θ Φ ∧ Conservative (Φ 1) μ ∧ ¬ Ergodic (Φ 1) μ :=
  Iff.rfl

/-- Minimal and ergodic directional translation flow in angle `θ` with respect to `μ`. -/
def HasMinimalErgodicDirectionFlow (S : AnalyticTranslationSurface)
    (μ : @Measure S.Carrier (analyticSurfaceMeasurableSpace S)) (θ : ℝ) : Prop :=
  let _ : MeasurableSpace S.Carrier := analyticSurfaceMeasurableSpace S
  ∃ Φ : ℝ → S.Carrier → S.Carrier,
    IsDirectionalTranslationFlow S θ Φ ∧
      (∀ x : S.Carrier, Dense (Set.range fun t : ℝ ↦ Φ t x)) ∧ Ergodic (Φ 1) μ

theorem HasMinimalErgodicDirectionFlow_def (S : AnalyticTranslationSurface)
    (μ : @Measure S.Carrier (analyticSurfaceMeasurableSpace S)) (θ : ℝ) :
    HasMinimalErgodicDirectionFlow S μ θ ↔
      let _ : MeasurableSpace S.Carrier := analyticSurfaceMeasurableSpace S
      ∃ Φ : ℝ → S.Carrier → S.Carrier,
        IsDirectionalTranslationFlow S θ Φ ∧
          (∀ x : S.Carrier, Dense (Set.range fun t : ℝ ↦ Φ t x)) ∧ Ergodic (Φ 1) μ :=
  Iff.rfl

/-- On `(ℂ, dz)`, uniform linear translation `z ↦ z + t e^{iθ}` is a valid directional translation
flow for every angle `θ ∈ ℝ`. -/
theorem isDirectionalTranslationFlow_complexPlane (θ : ℝ) :
    IsDirectionalTranslationFlow complexPlaneTranslationSurface θ
      (fun t (z : ℂ) ↦ z + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let _ : MeasurableSpace ℂ := analyticSurfaceMeasurableSpace complexPlaneTranslationSurface
  have hborel : BorelSpace ℂ := ⟨rfl⟩
  refine ⟨fun z ↦ by simp, fun t ↦ (continuous_id.add continuous_const).measurable,
    ⟨∅, MeasurableSet.empty, fun φ _ ↦ by simp, fun z hz ↦
        (canonicalTranslationOneForm_holomorphicAt_and_ne_zero z).2 (mem_oneFormZeroSet_iff.mp hz),
      fun _ _ h ↦ h, fun s t z _ ↦ by push_cast; ring⟩, ?_⟩
  intro φ hφ (x : ℂ) hx t hseg
  have hid_flat : isFlatChart (canonicalTranslationOneForm ℂ) (chartAt ℂ (0 : ℂ)) := by
    rw [isFlatChart_iff]
    refine ⟨chart_mem_maximalAtlas (0 : ℂ), fun z hz ↦ ?_⟩
    exact canonicalTranslationOneForm_coeff
      (StructureGroupoid.subset_maximalAtlas translationGroupoid (chart_mem_atlas ℂ (0 : ℂ))) hz
  rw [isFlatChart_iff] at hφ
  have hφ_1 : φ ∈ maximalAtlas 𝓘(ℂ) 1 ℂ :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hφ.1
  have hid_1 : chartAt ℂ (0 : ℂ) ∈ maximalAtlas 𝓘(ℂ) 1 ℂ := chart_mem_maximalAtlas (0 : ℂ)
  let v : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let γ : ℝ → ℂ := fun s ↦ φ x + (s : ℂ) * v
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ φ.target := fun s hs ↦
    hseg ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, by
      simp only [γ, v, Complex.real_smul]; push_cast; ring⟩
  let g : ℝ → ℂ := fun s ↦ φ.symm (γ s) - (x + (s : ℂ) * v)
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 s := fun s hs ↦ by
    have hw : γ s ∈ φ.target := hγ_mem s hs
    have hy : φ.symm (γ s) ∈ φ.source := φ.map_target hw
    have hid_src : φ.symm (γ s) ∈ (chartAt ℂ (0 : ℂ)).source := trivial
    have han := TauCeti.analyticAt_symm_trans hφ_1 hid_1 hy hid_src; rw [φ.right_inv hw] at han
    have htr_d := OneForm.coeff_eq_coeff_mul_deriv (canonicalTranslationOneForm ℂ)
      hid_1 hφ_1 hid_src hy
    rw [φ.right_inv hw, hφ.2 (γ s) hw,
      (isFlatChart_iff _ _).mp hid_flat |>.2 _ ((chartAt ℂ 0).map_source hid_src),
      one_mul] at htr_d
    have h1 : HasDerivAt φ.symm 1 (γ s) :=
      (htr_d : 1 = deriv φ.symm (γ s)) ▸
        (han : AnalyticAt ℂ φ.symm (γ s)).differentiableAt.hasDerivAt
    have h1_real : HasFDerivAt φ.symm (ContinuousLinearMap.id ℝ ℂ) (γ s) := by
      have hf := h1.hasFDerivAt.restrictScalars ℝ
      rwa [show (ContinuousLinearMap.toSpanSingleton ℂ (1 : ℂ)).restrictScalars ℝ =
        ContinuousLinearMap.id ℝ ℂ by ext w; simp] at hf
    have hγ_d : HasDerivAt γ v s := by
      simpa [γ, one_mul] using (Complex.ofRealCLM.hasDerivAt.mul_const v).const_add (φ x)
    have hlin : HasDerivAt (fun r : ℝ ↦ x + (r : ℂ) * v) v s := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt.mul_const v).const_add x
    have hg_d : HasDerivAt g (v - v) s := HasDerivAt.sub (h1_real.comp_hasDerivAt s hγ_d) hlin
    rwa [sub_self] at hg_d
  have hg_const : g 1 = g 0 := by
    refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hd := hg_deriv s hs
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs)
      hd.differentiableAt, hd.hasFDerivAt.fderiv]; simp
  have hsymm1 : φ.symm (φ x + v) = x + v := by
    have h1 : g 1 = 0 := hg_const.trans (by dsimp [g, γ]; simp [φ.left_inv hx])
    dsimp [g, γ] at h1; simpa [sub_eq_zero] using h1
  have hmem_t : φ x + v ∈ φ.target := by simpa [γ] using hγ_mem 1 ⟨by norm_num, by norm_num⟩
  exact ⟨show x + v ∈ φ.source by rw [← hsymm1]; exact φ.map_target hmem_t,
    show φ (x + v) = φ x + v by rw [← hsymm1, φ.right_inv hmem_t]⟩

/-- Uniqueness of directional translation flows on `(ℂ, dz)`: every valid directional flow in angle
`θ` is identically `z ↦ z + t e^{iθ}`. -/
theorem isDirectionalTranslationFlow_complexPlane_unique (θ : ℝ)
    {Φ : ℝ → ℂ → ℂ} (hΦ : IsDirectionalTranslationFlow complexPlaneTranslationSurface θ Φ)
    (t : ℝ) (z : ℂ) :
    Φ t z = z + (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have hid_flat : isFlatChart complexPlaneTranslationSurface.form (chartAt ℂ (0 : ℂ)) := by
    rw [isFlatChart_iff]
    refine ⟨chart_mem_maximalAtlas (0 : ℂ), fun w hw ↦ ?_⟩
    exact canonicalTranslationOneForm_coeff
      (StructureGroupoid.subset_maximalAtlas translationGroupoid (chart_mem_atlas ℂ (0 : ℂ))) hw
  have hstep := (hΦ.2.2.2 (chartAt ℂ (0 : ℂ)) hid_flat z trivial t (subset_univ _)).2
  simpa using hstep

/-- **Sharpness (dissipativity on `(ℂ, dz)` / obstacle-free component)**: for every angle `θ ∈ ℝ`
and every directional translation flow `Φ` on `(ℂ, dz)`, the time-`1` map `Φ 1` is non-conservative
with respect to Lebesgue area measure. -/
theorem not_conservative_complexPlaneTranslationSurface (θ : ℝ)
    {Φ : ℝ → ℂ → ℂ} (hΦ : IsDirectionalTranslationFlow complexPlaneTranslationSurface θ Φ) :
    ¬ Conservative (Φ 1) (MeasureTheory.volume : Measure ℂ) := by
  intro hcons
  have hstep : ∀ z : ℂ, Φ 1 z = z + Complex.exp ((θ : ℂ) * Complex.I) := fun z ↦ by
    simpa using isDirectionalTranslationFlow_complexPlane_unique θ hΦ 1 z
  have hiter : ∀ (n : ℕ) (z : ℂ),
      (Φ 1)^[n] z = z + (n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    intro n; induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', ih, hstep]
      push_cast; ring
  let B : Set ℂ := Metric.ball (0 : ℂ) (1 / 4)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_pos : MeasureTheory.volume B ≠ 0 :=
    (Metric.measure_ball_pos MeasureTheory.volume (0 : ℂ) (by norm_num)).ne'
  obtain ⟨z, hzB, n, hn_ne, hzn⟩ :=
    hcons.exists_mem_iterate_mem hB_meas.nullMeasurableSet hB_pos
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn_ne
  have hnorm_e : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hdist_ge : (1 : ℝ) ≤ ‖(Φ 1)^[n] z - z‖ := by
    rw [hiter n z, add_sub_cancel_left, norm_mul, hnorm_e, mul_one, Complex.norm_natCast]
    exact_mod_cast hn_pos
  have hdist_lt : ‖(Φ 1)^[n] z - z‖ < 1 / 2 := by
    have hz1 : ‖z‖ < 1 / 4 := by simpa [B, dist_zero_right] using hzB
    have hz2 : ‖(Φ 1)^[n] z‖ < 1 / 4 := by simpa [B, dist_zero_right] using hzn
    calc
      ‖(Φ 1)^[n] z - z‖ ≤ ‖(Φ 1)^[n] z‖ + ‖z‖ := norm_sub_le _ _
      _ < 1 / 4 + 1 / 4 := add_lt_add hz2 hz1
      _ = 1 / 2 := by norm_num
  linarith

/-- Lebesgue area measure `MeasureTheory.volume` is a valid flat-chart area measure on `(ℂ, dz)`. -/
theorem isFlatChartAreaMeasure_complexPlane :
    IsFlatChartAreaMeasure complexPlaneTranslationSurface (MeasureTheory.volume : Measure ℂ) := by
  let _ : MeasurableSpace ℂ := analyticSurfaceMeasurableSpace complexPlaneTranslationSurface
  have hzero : oneFormZeroSet complexPlaneTranslationSurface.form = ∅ := by
    ext z
    simp only [mem_oneFormZeroSet_iff, mem_empty_iff_false, iff_false]
    exact (canonicalTranslationOneForm_holomorphicAt_and_ne_zero z).2
  refine ⟨by rw [hzero, measure_empty], fun φ hφ U hU_sub hU_meas ↦ ?_⟩
  by_cases hU_emp : U = ∅
  · subst hU_emp; simp
  have hid_flat : isFlatChart complexPlaneTranslationSurface.form (chartAt ℂ (0 : ℂ)) := by
    rw [isFlatChart_iff]
    refine ⟨chart_mem_maximalAtlas (0 : ℂ), fun w hw ↦ ?_⟩
    exact canonicalTranslationOneForm_coeff
      (StructureGroupoid.subset_maximalAtlas translationGroupoid (chart_mem_atlas ℂ (0 : ℂ))) hw
  have htr : φ.symm ≫ₕ chartAt ℂ (0 : ℂ) ∈ translationGroupoid :=
    flatChart_symm_trans_mem_translationGroupoid hφ hid_flat
  have hloc : ∀ z ∈ φ.target, ∃ (r : ℝ) (c : ℂ), 0 < r ∧
      Metric.ball z r ⊆ φ.target ∧ ∀ w ∈ Metric.ball z r, φ.symm w = w + c := by
    intro z hz
    have hz_src : z ∈ (φ.symm ≫ₕ chartAt ℂ (0 : ℂ)).source := by simp [hz]
    obtain ⟨c, hev⟩ := (mem_translationGroupoid_iff.mp htr) z hz_src
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem
      (φ.open_target.mem_nhds hz) hev)
    refine ⟨r, c, hr_pos, fun w hw ↦ (hr hw).1, fun w hw ↦ ?_⟩
    simpa using (hr hw).2
  choose r c hr_pos hball htrans using hloc
  obtain ⟨T, hT_count, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun z : φ.target ↦ Metric.ball z.1 (r z.1 z.2))
      (fun _ ↦ Metric.isOpen_ball)
  have hcov_tgt : φ.target ⊆ ⋃ z ∈ T, Metric.ball z.1 (r z.1 z.2) := by
    intro w hw
    rw [hT_cov]
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hr_pos w hw)⟩
  have hne_tgt : (φ.target).Nonempty := by
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hU_emp
    exact ⟨u, hU_sub hu⟩
  have hT_ne : T.Nonempty := by
    obtain ⟨w, hw⟩ := hne_tgt
    obtain ⟨z, hzT, _⟩ := Set.mem_iUnion₂.mp (hcov_tgt hw)
    exact ⟨z, hzT⟩
  obtain ⟨f, hf_surj⟩ := hT_count.exists_surjective hT_ne
  let B : ℕ → Set ℂ := fun n ↦ Metric.ball (f n).1.1 (r (f n).1.1 (f n).1.2)
  let D : ℕ → Set ℂ := disjointed B
  have hB_meas : ∀ n, MeasurableSet (B n) := fun _ ↦ Metric.isOpen_ball.measurableSet
  have hD_meas : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hB_meas
  have hD_sub : ∀ n, D n ⊆ B n := fun n ↦ disjointed_subset B n
  have hD_cov : U ⊆ ⋃ n, D n := by
    rw [iUnion_disjointed]
    intro w hw
    obtain ⟨z, hzT, hwz⟩ := Set.mem_iUnion₂.mp (hcov_tgt (hU_sub hw))
    obtain ⟨n, hn⟩ := hf_surj ⟨z, hzT⟩
    exact Set.mem_iUnion.mpr ⟨n, by simpa [B, hn] using hwz⟩
  have hU_eq : U = ⋃ n, (U ∩ D n) := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hD_cov hw)
      exact ⟨n, hw, hn⟩
    · rintro ⟨_, hw, _⟩
      exact hw
  have hU_disj : Pairwise fun i j ↦ Disjoint (U ∩ D i) (U ∩ D j) :=
    fun _ _ hij ↦ (disjoint_disjointed B hij).mono inter_subset_right inter_subset_right
  have himg_eq : φ.symm '' U = ⋃ n, (φ.symm '' (U ∩ D n)) := by
    conv_lhs => rw [hU_eq]
    exact Set.image_iUnion
  have himg_piece : ∀ n,
      φ.symm '' (U ∩ D n) = (fun w ↦ w + c (f n).1.1 (f n).1.2) '' (U ∩ D n) := by
    intro n; ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨w, ⟨hwU, hwD⟩, rfl⟩
      exact ⟨w, ⟨hwU, hwD⟩, (htrans _ _ w (hD_sub n hwD)).symm⟩
    · rintro ⟨w, ⟨hwU, hwD⟩, rfl⟩
      exact ⟨w, ⟨hwU, hwD⟩, htrans _ _ w (hD_sub n hwD)⟩
  have himg_meas : ∀ n, MeasurableSet (φ.symm '' (U ∩ D n)) := fun n ↦ by
    rw [himg_piece n, Set.image_add_right]
    exact (hU_meas.inter (hD_meas n)).preimage (measurable_id.add_const _)
  have himg_disj : Pairwise fun i j ↦ Disjoint (φ.symm '' (U ∩ D i)) (φ.symm '' (U ∩ D j)) :=
    fun _ _ hij ↦ by
      dsimp only
      rw [Set.disjoint_left]
      rintro _ ⟨w₁, ⟨hw₁U, hw₁D⟩, rfl⟩ ⟨w₂, ⟨hw₂U, hw₂D⟩, hEq⟩
      have hw_eq : w₁ = w₂ := φ.symm.injOn (hU_sub hw₁U) (hU_sub hw₂U) hEq.symm
      exact (disjoint_disjointed B hij).le_bot ⟨hw₁D, hw_eq ▸ hw₂D⟩
  have himg_vol : ∀ n, MeasureTheory.volume (φ.symm '' (U ∩ D n)) =
      MeasureTheory.volume (U ∩ D n) := fun n ↦ by
    rw [himg_piece n, Set.image_add_right]
    exact MeasureTheory.measure_preimage_add_right MeasureTheory.volume _ _
  rw [himg_eq, measure_iUnion himg_disj himg_meas]
  conv_rhs => rw [hU_eq, measure_iUnion hU_disj fun n ↦ hU_meas.inter (hD_meas n)]
  simp_rw [himg_vol]

/-- Every open subset of `ℂ` inherits `HasGroupoid U translationGroupoid` from `ℂ`. -/
instance instHasGroupoidOpensComplexTranslation (U : TopologicalSpace.Opens ℂ) :
    HasGroupoid U translationGroupoid := by
  refine ⟨fun {e₁ e₂} he₁ he₂ ↦ ?_⟩
  rw [mem_translationGroupoid_iff]
  intro z hz
  refine ⟨0, ?_⟩
  rcases he₁ with ⟨_, ⟨x₁, rfl⟩, rfl⟩
  rcases he₂ with ⟨_, ⟨x₂, rfl⟩, rfl⟩
  filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds hz] with w hw
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    OpenPartialHomeomorph.subtypeRestr, add_zero]
  have hwU : w ∈ (U : Set ℂ) := by
    simpa [OpenPartialHomeomorph.subtypeRestr] using hw.1
  have hri := (U.openPartialHomeomorphSubtypeCoe ⟨x₁⟩).right_inv (by simpa using hwU)
  simpa using hri

/-- Open Euclidean disk `(B(0, r), dz)` (`r > 0`) as an `AnalyticTranslationSurface`. -/
noncomputable abbrev flatDiskTranslationSurface (r : ℝ) (hr : 0 < r) :
    AnalyticTranslationSurface where
  Carrier := (⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens ℂ)
  instConnected :=
    isConnected_iff_connectedSpace.mp ((convex_ball (0 : ℂ) r).isConnected ⟨0, mem_ball_self hr⟩)
  form := canonicalTranslationOneForm
    (⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens ℂ)
  holomorphic x := (canonicalTranslationOneForm_holomorphicAt_and_ne_zero x).1
  form_ne_zero h0 :=
    (canonicalTranslationOneForm_holomorphicAt_and_ne_zero
      (⟨0, mem_ball_self hr⟩ :
        (⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩ : TopologicalSpace.Opens ℂ))).2
      (by rw [h0]; rfl)

/-- **Sharpness (no directional translation flow on a bounded open disk)**: for every `r > 0` and
every angle `θ ∈ ℝ`, no map `Φ` satisfies `IsDirectionalTranslationFlow (flatDiskTranslationSurface
r hr) θ Φ`, ruling out small-diameter escape via `Φ 1 = id`. -/
theorem not_exists_isDirectionalTranslationFlow_flatDisk {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ¬ ∃ Φ : ℝ → (flatDiskTranslationSurface r hr).Carrier →
        (flatDiskTranslationSurface r hr).Carrier,
      IsDirectionalTranslationFlow (flatDiskTranslationSurface r hr) θ Φ := by
  rintro ⟨Φ, h0, -, ⟨E, -, hEnull, -, hEinv, hgroup⟩, hflat⟩
  let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩
  let x_zero : U := ⟨0, mem_ball_self hr⟩
  let φ : OpenPartialHomeomorph U ℂ := chartAt ℂ x_zero
  have hφ_flat : isFlatChart (flatDiskTranslationSurface r hr).form φ := by
    rw [isFlatChart_iff]
    refine ⟨chart_mem_maximalAtlas x_zero, fun z hz ↦ ?_⟩
    exact canonicalTranslationOneForm_coeff
      (StructureGroupoid.subset_maximalAtlas translationGroupoid (chart_mem_atlas ℂ x_zero)) hz
  have hφ_src : φ.source = Set.univ := by
    ext x; simp [φ, Opens.chartAt_eq]
  have hφ_tgt : φ.target = Metric.ball (0 : ℂ) r := by
    ext z; simp [φ, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr, U]
  have hφ_apply : ∀ x : U, φ x = (x : ℂ) := fun x ↦ by
    simp [φ, Opens.chartAt_eq]
  have hE_ne_univ : ∃ x₀ : U, x₀ ∉ E := by
    by_contra hall
    push Not at hall
    have hvol0 : MeasureTheory.volume (Metric.ball (0 : ℂ) r) = 0 := by
      have himg : φ '' (E ∩ φ.source) = Metric.ball (0 : ℂ) r := by
        ext z
        constructor
        · rintro ⟨x, -, rfl⟩; rw [hφ_apply]; exact x.2
        · intro hz; exact ⟨⟨z, hz⟩, ⟨hall ⟨z, hz⟩, by rw [hφ_src]; trivial⟩, hφ_apply _⟩
      rw [← himg]
      exact hEnull φ hφ_flat
    exact (Metric.measure_ball_pos MeasureTheory.volume (0 : ℂ) hr).ne' hvol0
  obtain ⟨x₀, hx₀E⟩ := hE_ne_univ
  have hx₀_lt : ‖(x₀ : ℂ)‖ < r := by
    have h : dist (x₀ : ℂ) 0 < r := Metric.mem_ball.mp x₀.2
    rwa [dist_zero_right] at h
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let A : Set ℝ :=
    {t : ℝ | 0 ≤ t ∧ ∀ s ∈ Set.Icc (0 : ℝ) t, ((x₀ : ℂ) + (s : ℂ) * u) ∈ Metric.ball (0 : ℂ) r}
  have h0A : (0 : ℝ) ∈ A := ⟨le_rfl, fun s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0]; simp⟩
  have hbddA : BddAbove A := ⟨2 * r, fun t ht ↦ by
    by_contra hgt
    push Not at hgt
    have hmem : (x₀ : ℂ) + (t : ℂ) * u ∈ Metric.ball (0 : ℂ) r := ht.2 t ⟨ht.1, le_rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hrev : ‖(t : ℂ) * u‖ - ‖(x₀ : ℂ)‖ ≤ ‖(x₀ : ℂ) + (t : ℂ) * u‖ := by
      simpa [add_comm] using norm_sub_norm_le ((t : ℂ) * u) (-(x₀ : ℂ))
    have htu : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]
    linarith⟩
  let T : ℝ := sSup A
  have hT_pos : 0 < T := by
    let δ : ℝ := (r - ‖(x₀ : ℂ)‖) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδA : δ ∈ A := ⟨hδ_pos.le, fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      calc
        ‖(x₀ : ℂ) + (s : ℂ) * u‖ ≤ ‖(x₀ : ℂ)‖ + ‖(s : ℂ) * u‖ := norm_add_le _ _
        _ = ‖(x₀ : ℂ)‖ + s := by
          rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.1]
        _ ≤ ‖(x₀ : ℂ)‖ + δ := by linarith [hs.2]
        _ < r := by dsimp [δ]; linarith⟩
    exact hδ_pos.trans_le (le_csSup hbddA hδA)
  have hseg_lt : ∀ t ∈ Set.Ico (0 : ℝ) T,
      ∀ s ∈ Set.Icc (0 : ℝ) t, ((x₀ : ℂ) + (s : ℂ) * u) ∈ Metric.ball (0 : ℂ) r := by
    intro t ht s hs
    obtain ⟨t', ht'A, htt'⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ ht.2
    exact ht'A.2 s ⟨hs.1, hs.2.trans htt'.le⟩
  have hflow_lt : ∀ t ∈ Set.Ico (0 : ℝ) T, ((Φ t x₀ : U) : ℂ) = (x₀ : ℂ) + (t : ℂ) * u := by
    intro t ht
    have hseg : segment ℝ (φ x₀) (φ x₀ + (t : ℂ) * u) ⊆ φ.target := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      rw [hφ_tgt, hφ_apply]
      have hw : a • (x₀ : ℂ) + b • ((x₀ : ℂ) + (t : ℂ) * u) =
          (x₀ : ℂ) + ((b * t : ℝ) : ℂ) * u := by
        simp only [Complex.real_smul]; push_cast
        have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        calc
          (a : ℂ) * (x₀ : ℂ) + (b : ℂ) * ((x₀ : ℂ) + (t : ℂ) * u)
              = ((a : ℂ) + (b : ℂ)) * (x₀ : ℂ) + (b : ℂ) * (t : ℂ) * u := by ring
          _ = (x₀ : ℂ) + (b : ℂ) * (t : ℂ) * u := by rw [habC, one_mul]
      rw [hw]
      exact hseg_lt t ht (b * t) ⟨mul_nonneg hb ht.1, mul_le_of_le_one_left ht.1 (by linarith)⟩
    have hstep := (hflat φ hφ_flat x₀ (by rw [hφ_src]; trivial) t hseg).2
    simpa [hφ_apply, u] using hstep
  let y : U := Φ T x₀
  have hy_lt : ‖(y : ℂ)‖ < r := by
    have h : dist (y : ℂ) 0 < r := Metric.mem_ball.mp y.2
    rwa [dist_zero_right] at h
  let ε : ℝ := min ((r - ‖(y : ℂ)‖) / 2) (T / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_T : ε < T := (min_le_right _ _).trans_lt (by linarith)
  have hε_lt_d : ε < r - ‖(y : ℂ)‖ := (min_le_left _ _).trans_lt (by linarith)
  have hseg_back : segment ℝ (φ y) (φ y + ((-ε : ℝ) : ℂ) * u) ⊆ φ.target := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    rw [hφ_tgt, hφ_apply, Metric.mem_ball, dist_zero_right]
    have hw : a • (y : ℂ) + b • ((y : ℂ) + ((-ε : ℝ) : ℂ) * u) =
        (y : ℂ) + ((-(b * ε) : ℝ) : ℂ) * u := by
      simp only [Complex.real_smul]; push_cast
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      calc
        (a : ℂ) * (y : ℂ) + (b : ℂ) * ((y : ℂ) + (-(ε : ℂ)) * u)
            = ((a : ℂ) + (b : ℂ)) * (y : ℂ) + (-(b : ℂ) * (ε : ℂ)) * u := by ring
        _ = (y : ℂ) + (-((b : ℂ) * (ε : ℂ))) * u := by rw [habC, one_mul]; ring
    rw [hw]
    calc
      ‖(y : ℂ) + ((-(b * ε) : ℝ) : ℂ) * u‖
          ≤ ‖(y : ℂ)‖ + ‖((-(b * ε) : ℝ) : ℂ) * u‖ := norm_add_le _ _
      _ = ‖(y : ℂ)‖ + b * ε := by
        rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (mul_nonneg hb hε_pos.le)]
      _ ≤ ‖(y : ℂ)‖ + 1 * ε := by nlinarith
      _ < r := by linarith
  have hback : ((Φ (-ε) y : U) : ℂ) = (y : ℂ) + ((-ε : ℝ) : ℂ) * u := by
    have hstep := (hflat φ hφ_flat y (by rw [hφ_src]; trivial) (-ε) hseg_back).2
    simpa [hφ_apply, u] using hstep
  have hgroup_eq : Φ (-ε) y = Φ (T - ε) x₀ := by
    change Φ (-ε) (Φ T x₀) = Φ (T - ε) x₀
    rw [← hgroup (-ε) T x₀ hx₀E, neg_add_eq_sub]
  have hTeps : ((Φ (T - ε) x₀ : U) : ℂ) = (x₀ : ℂ) + ((T - ε : ℝ) : ℂ) * u :=
    hflow_lt (T - ε) ⟨by linarith, by linarith⟩
  have hy_eq : (y : ℂ) = (x₀ : ℂ) + (T : ℂ) * u := by
    have hc : (y : ℂ) + ((-ε : ℝ) : ℂ) * u = (x₀ : ℂ) + ((T - ε : ℝ) : ℂ) * u := by
      rw [← hback, hgroup_eq, hTeps]
    push_cast at hc
    linear_combination hc
  let η : ℝ := (r - ‖(y : ℂ)‖) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hTη_mem : T + η ∈ A := by
    refine ⟨by linarith, fun s hs ↦ ?_⟩
    by_cases hst : s < T
    · exact hseg_lt s ⟨hs.1, hst⟩ s ⟨hs.1, le_rfl⟩
    · push Not at hst
      rw [Metric.mem_ball, dist_zero_right]
      have hdecomp : (x₀ : ℂ) + (s : ℂ) * u = (y : ℂ) + ((s - T : ℝ) : ℂ) * u := by
        rw [hy_eq]; push_cast; ring
      rw [hdecomp]
      calc
        ‖(y : ℂ) + ((s - T : ℝ) : ℂ) * u‖
            ≤ ‖(y : ℂ)‖ + ‖((s - T : ℝ) : ℂ) * u‖ := norm_add_le _ _
        _ = ‖(y : ℂ)‖ + (s - T) := by
          rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        _ ≤ ‖(y : ℂ)‖ + η := by linarith [hs.2]
        _ < r := by dsimp [η]; linarith
  have hle : T + η ≤ T := le_csSup hbddA hTη_mem
  linarith

/-! ### 2. Canonical Katok–Zemlyakov 4-Sheeted Wind-Tree Unfolding -/

/-- Geometric parameter `(a, b) ∈ (0, 1)²` of the periodic Ehrenfest wind-tree billiard table. -/
structure WindTreeParam where
  /-- Horizontal obstacle side length `a ∈ (0, 1)`. -/
  a : ℝ
  /-- Vertical obstacle side length `b ∈ (0, 1)`. -/
  b : ℝ
  ha_pos : 0 < a
  ha_lt_one : a < 1
  hb_pos : 0 < b
  hb_lt_one : b < 1

/-- Standard half-size wind-tree parameter `a = b = 1 / 2` (obstacle half-side `1 / 4`). -/
noncomputable def windTreeHalfParam : WindTreeParam :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem windTreeHalfParam_def :
    windTreeHalfParam = ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩ := by
  rfl

/-- Open rectangular obstacle centered at `(m, n) ∈ ℤ²` of side lengths `(a, b)`. -/
def windTreeOpenObstacle (P : WindTreeParam) (m n : ℤ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |(x 0 - (m : ℝ))| < P.a / 2 ∧ |(x 1 - (n : ℝ))| < P.b / 2}

theorem windTreeOpenObstacle_def (P : WindTreeParam) (m n : ℤ) :
    windTreeOpenObstacle P m n =
      {x | |(x 0 - (m : ℝ))| < P.a / 2 ∧ |(x 1 - (n : ℝ))| < P.b / 2} := by
  rfl

/-- Periodic wind-tree billiard table `T_{a,b} = ℝ² \ ⋃_{(m, n) ∈ ℤ²} int(R_{m,n})`. -/
def windTreeTable (P : WindTreeParam) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ m : ℤ, ⋃ n : ℤ, windTreeOpenObstacle P m n)ᶜ

theorem windTreeTable_def (P : WindTreeParam) :
    windTreeTable P = (⋃ m : ℤ, ⋃ n : ℤ, windTreeOpenObstacle P m n)ᶜ := by
  rfl

/-- Rectangular-obstacle billiard table `T(P, cfg)` with obstacles placed at
`{p ∈ ℤ² | cfg p = true}` of side lengths `(P.a, P.b)`. -/
def windTreeConfigTable (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ p : ℤ × ℤ, cfg p = true → ¬(|x 0 - (p.1 : ℝ)| < P.a / 2 ∧ |x 1 - (p.2 : ℝ)| < P.b / 2)}

theorem windTreeConfigTable_def (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    windTreeConfigTable P cfg =
      {x | ∀ p : ℤ × ℤ, cfg p = true →
        ¬(|x 0 - (p.1 : ℝ)| < P.a / 2 ∧ |x 1 - (p.2 : ℝ)| < P.b / 2)} := by
  rfl

theorem windTreeConfigTable_allTrue (P : WindTreeParam) :
    windTreeConfigTable P (fun _ ↦ true) = windTreeTable P := by
  ext x
  simp [windTreeConfigTable, windTreeTable, windTreeOpenObstacle]

/-- Open interior of `windTreeConfigTable P cfg` (exterior of all active closed obstacles). -/
def windTreeConfigInterior (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ p : ℤ × ℤ, cfg p = true → ¬(|x 0 - (p.1 : ℝ)| ≤ P.a / 2 ∧ |x 1 - (p.2 : ℝ)| ≤ P.b / 2)}

theorem windTreeConfigInterior_def (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    windTreeConfigInterior P cfg =
      {x | ∀ p : ℤ × ℤ, cfg p = true →
        ¬(|x 0 - (p.1 : ℝ)| ≤ P.a / 2 ∧ |x 1 - (p.2 : ℝ)| ≤ P.b / 2)} := by
  rfl

/-- Corner locus of active obstacles in `windTreeConfigTable P cfg` (each corner unfolds to a `6π`
cone point, i.e., a zero of order `2` of the holomorphic `1`-form). -/
def windTreeConfigCorners (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ p : ℤ × ℤ, cfg p = true ∧ |x 0 - (p.1 : ℝ)| = P.a / 2 ∧ |x 1 - (p.2 : ℝ)| = P.b / 2}

theorem windTreeConfigCorners_def (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    windTreeConfigCorners P cfg =
      {x | ∃ p : ℤ × ℤ, cfg p = true ∧
        |x 0 - (p.1 : ℝ)| = P.a / 2 ∧ |x 1 - (p.2 : ℝ)| = P.b / 2} := by
  rfl

/-- Open vertical boundary edges of active obstacles in `windTreeConfigTable P cfg`. -/
def windTreeConfigVertEdges (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ p : ℤ × ℤ, cfg p = true ∧ |x 0 - (p.1 : ℝ)| = P.a / 2 ∧ |x 1 - (p.2 : ℝ)| < P.b / 2}

theorem windTreeConfigVertEdges_def (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    windTreeConfigVertEdges P cfg =
      {x | ∃ p : ℤ × ℤ, cfg p = true ∧
        |x 0 - (p.1 : ℝ)| = P.a / 2 ∧ |x 1 - (p.2 : ℝ)| < P.b / 2} := by
  rfl

/-- Open horizontal boundary edges of active obstacles in `windTreeConfigTable P cfg`. -/
def windTreeConfigHorizEdges (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ p : ℤ × ℤ, cfg p = true ∧ |x 0 - (p.1 : ℝ)| < P.a / 2 ∧ |x 1 - (p.2 : ℝ)| = P.b / 2}

theorem windTreeConfigHorizEdges_def (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    windTreeConfigHorizEdges P cfg =
      {x | ∃ p : ℤ × ℤ, cfg p = true ∧
        |x 0 - (p.1 : ℝ)| < P.a / 2 ∧ |x 1 - (p.2 : ℝ)| = P.b / 2} := by
  rfl

/-- Reflection sign `±1 ∈ ℝ` associated to a Boolean sheet flag (`false ↦ +1`, `true ↦ -1`). -/
def windTreeSheetSign (b : Bool) : ℝ :=
  if b then -1 else 1

theorem windTreeSheetSign_def (b : Bool) : windTreeSheetSign b = if b then -1 else 1 := by rfl

@[simp] theorem windTreeSheetSign_false : windTreeSheetSign false = 1 := by rfl
@[simp] theorem windTreeSheetSign_true : windTreeSheetSign true = -1 := by rfl

/-- Flat complex coordinate `(ε_x x_0) + i (ε_y x_1)` on sheet `s = (sx, sy) ∈ Bool × Bool` of the
Katok–Zemlyakov 4-sheeted unfolding of a rectangular-obstacle billiard table. -/
def windTreeSheetCoord (s : Bool × Bool) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨windTreeSheetSign s.1 * x 0, windTreeSheetSign s.2 * x 1⟩

theorem windTreeSheetCoord_def (s : Bool × Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    windTreeSheetCoord s x = ⟨windTreeSheetSign s.1 * x 0, windTreeSheetSign s.2 * x 1⟩ := by
  rfl

private lemma int_eq_of_abs_sub_lt_half {t : ℝ} {m k : ℤ}
    (hm : |t - (m : ℝ)| < 1 / 2) (hk : |t - (k : ℝ)| < 1 / 2) : m = k := by
  have hdiff : |((m : ℝ) - (k : ℝ))| < 1 := by
    have htri : |((m : ℝ) - (k : ℝ))| = |(t - (k : ℝ)) - (t - (m : ℝ))| := by ring_nf
    rw [htri]
    calc
      |(t - (k : ℝ)) - (t - (m : ℝ))| ≤ |t - (k : ℝ)| + |t - (m : ℝ)| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hk hm
      _ = 1 := by norm_num
  have hcast : ((|m - k| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hdiff
  have habs : |m - k| < 1 := by exact_mod_cast hcast
  have hlt := abs_lt.mp habs
  omega

private lemma windTree_vert_horiz_disjoint (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    {x : EuclideanSpace ℝ (Fin 2)} :
    ¬ (x ∈ windTreeConfigVertEdges P cfg ∧ x ∈ windTreeConfigHorizEdges P cfg) := by
  rintro ⟨⟨p, -, hp0, hp1⟩, ⟨q, -, hq0, hq1⟩⟩
  have h0 : p.1 = q.1 := int_eq_of_abs_sub_lt_half
    (by linarith [P.ha_lt_one]) (hq0.trans (by linarith [P.ha_lt_one]))
  rw [h0] at hp0
  linarith

private lemma windTree_vert_corner_disjoint (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    {x : EuclideanSpace ℝ (Fin 2)} :
    ¬ (x ∈ windTreeConfigVertEdges P cfg ∧ x ∈ windTreeConfigCorners P cfg) := by
  rintro ⟨⟨p, -, hp0, hp1⟩, ⟨q, -, hq0, hq1⟩⟩
  have h1 : p.2 = q.2 := int_eq_of_abs_sub_lt_half
    (hp1.trans (by linarith [P.hb_lt_one])) (by linarith [P.hb_lt_one])
  rw [h1] at hp1
  linarith

private lemma windTree_horiz_corner_disjoint (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    {x : EuclideanSpace ℝ (Fin 2)} :
    ¬ (x ∈ windTreeConfigHorizEdges P cfg ∧ x ∈ windTreeConfigCorners P cfg) := by
  rintro ⟨⟨p, -, hp0, hp1⟩, ⟨q, -, hq0, hq1⟩⟩
  have h0 : p.1 = q.1 := int_eq_of_abs_sub_lt_half
    (hp0.trans (by linarith [P.ha_lt_one])) (by linarith [P.ha_lt_one])
  rw [h0] at hp0
  linarith

/-- Equivalence relation defining the canonical Katok–Zemlyakov 4-sheeted unfolding of
`windTreeConfigTable P cfg`: along vertical obstacle edges, sheets `(sx, sy)` and `(!sx, sy)` are
identified; along horizontal obstacle edges, `(sx, sy)` and `(sx, !sy)` are identified; at obstacle
corners, all four sheets are identified. -/
def windTreeGluingRel (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (a b : windTreeConfigTable P cfg × (Bool × Bool)) : Prop :=
  a.1 = b.1 ∧
    (a.2 = b.2 ∨
      (a.1.1 ∈ windTreeConfigVertEdges P cfg ∧ a.2.2 = b.2.2) ∨
      (a.1.1 ∈ windTreeConfigHorizEdges P cfg ∧ a.2.1 = b.2.1) ∨
      a.1.1 ∈ windTreeConfigCorners P cfg)

theorem windTreeGluingRel_def (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (a b : windTreeConfigTable P cfg × (Bool × Bool)) :
    windTreeGluingRel P cfg a b ↔
      a.1 = b.1 ∧
        (a.2 = b.2 ∨
          (a.1.1 ∈ windTreeConfigVertEdges P cfg ∧ a.2.2 = b.2.2) ∨
          (a.1.1 ∈ windTreeConfigHorizEdges P cfg ∧ a.2.1 = b.2.1) ∨
          a.1.1 ∈ windTreeConfigCorners P cfg) :=
  Iff.rfl

/-- Canonical `Setoid` for the Katok–Zemlyakov 4-sheeted unfolding of
`windTreeConfigTable P cfg`. -/
def windTreeGluingSetoid (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    Setoid (windTreeConfigTable P cfg × (Bool × Bool)) where
  r := windTreeGluingRel P cfg
  iseqv :=
    { refl := fun _ ↦ ⟨rfl, Or.inl rfl⟩
      symm := by
        rintro ⟨x, s⟩ ⟨y, t⟩ ⟨rfl, h⟩
        refine ⟨rfl, ?_⟩
        rcases h with rfl | ⟨hv, h2⟩ | ⟨hh, h1⟩ | hc
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hv, h2.symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hh, h1.symm⟩))
        · exact Or.inr (Or.inr (Or.inr hc))
      trans := by
        rintro ⟨x, s⟩ ⟨y, t⟩ ⟨z, u⟩ ⟨rfl, h1⟩ ⟨rfl, h2⟩
        refine ⟨rfl, ?_⟩
        rcases h1 with rfl | ⟨hv1, hs1⟩ | ⟨hh1, hs1⟩ | hc1
        · exact h2
        · rcases h2 with rfl | ⟨_, hs2⟩ | ⟨hh2, _⟩ | hc2
          · exact Or.inr (Or.inl ⟨hv1, hs1⟩)
          · exact Or.inr (Or.inl ⟨hv1, hs1.trans hs2⟩)
          · exact False.elim (windTree_vert_horiz_disjoint P cfg ⟨hv1, hh2⟩)
          · exact False.elim (windTree_vert_corner_disjoint P cfg ⟨hv1, hc2⟩)
        · rcases h2 with rfl | ⟨hv2, _⟩ | ⟨_, hs2⟩ | hc2
          · exact Or.inr (Or.inr (Or.inl ⟨hh1, hs1⟩))
          · exact False.elim (windTree_vert_horiz_disjoint P cfg ⟨hv2, hh1⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hh1, hs1.trans hs2⟩))
          · exact False.elim (windTree_horiz_corner_disjoint P cfg ⟨hh1, hc2⟩)
        · exact Or.inr (Or.inr (Or.inr hc1)) }

theorem windTreeGluingSetoid_def (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (a b : windTreeConfigTable P cfg × (Bool × Bool)) :
    (windTreeGluingSetoid P cfg).r a b ↔ windTreeGluingRel P cfg a b :=
  Iff.rfl

/-- Canonical Katok–Zemlyakov 4-sheeted unfolding topological space of
`windTreeConfigTable P cfg`. -/
abbrev WindTreeUnfoldingSpace (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) : Type :=
  Quotient (windTreeGluingSetoid P cfg)

/-- Quotient projection
`windTreeConfigTable P cfg × (Bool × Bool) → WindTreeUnfoldingSpace P cfg`. -/
def windTreeUnfoldingMk (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (x : windTreeConfigTable P cfg) (s : Bool × Bool) : WindTreeUnfoldingSpace P cfg :=
  Quotient.mk (windTreeGluingSetoid P cfg) (x, s)

theorem windTreeUnfoldingMk_def (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (x : windTreeConfigTable P cfg) (s : Bool × Bool) :
    windTreeUnfoldingMk P cfg x s = Quotient.mk (windTreeGluingSetoid P cfg) (x, s) := by rfl

/-- Canonical continuous branched covering projection `WindTreeUnfoldingSpace P cfg → ℝ²` with range
`windTreeConfigTable P cfg`. -/
def windTreeUnfoldingProj (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    WindTreeUnfoldingSpace P cfg → EuclideanSpace ℝ (Fin 2) :=
  Quotient.lift (fun p ↦ p.1.1) fun _ _ h ↦ congrArg Subtype.val h.1

@[simp]
theorem windTreeUnfoldingProj_mk (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (x : windTreeConfigTable P cfg) (s : Bool × Bool) :
    windTreeUnfoldingProj P cfg (windTreeUnfoldingMk P cfg x s) = x.1 := by rfl

theorem continuous_windTreeUnfoldingProj (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    Continuous (windTreeUnfoldingProj P cfg) :=
  continuous_quot_lift _ (continuous_subtype_val.comp continuous_fst)

theorem windTreeUnfoldingProj_range (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    Set.range (windTreeUnfoldingProj P cfg) = windTreeConfigTable P cfg := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.exists_rep q
    exact y.2
  · intro hx
    exact ⟨windTreeUnfoldingMk P cfg ⟨x, hx⟩ (false, false), rfl⟩

/-- **Branched-covering fiber cardinalities of `windTreeUnfoldingProj`**:
`4` over interior points, `2` over open vertical or horizontal obstacle edges, and `1` over
obstacle corners. -/
theorem windTreeUnfoldingSpace_fiber_card (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (x : windTreeConfigTable P cfg) :
    (x.1 ∈ windTreeConfigInterior P cfg →
      Nat.card (windTreeUnfoldingProj P cfg ⁻¹' {x.1}) = 4) ∧
    (x.1 ∈ windTreeConfigVertEdges P cfg ∪ windTreeConfigHorizEdges P cfg →
      Nat.card (windTreeUnfoldingProj P cfg ⁻¹' {x.1}) = 2) ∧
    (x.1 ∈ windTreeConfigCorners P cfg →
      Nat.card (windTreeUnfoldingProj P cfg ⁻¹' {x.1}) = 1) := by
  refine ⟨fun hint ↦ ?_, fun hedge ↦ ?_, fun hcor ↦ ?_⟩
  · have hnv : x.1 ∉ windTreeConfigVertEdges P cfg := by
      rintro ⟨p, hcfg, h0, h1⟩; exact hint p hcfg ⟨h0.le, h1.le⟩
    have hnh : x.1 ∉ windTreeConfigHorizEdges P cfg := by
      rintro ⟨p, hcfg, h0, h1⟩; exact hint p hcfg ⟨h0.le, h1.le⟩
    have hnc : x.1 ∉ windTreeConfigCorners P cfg := by
      rintro ⟨p, hcfg, h0, h1⟩; exact hint p hcfg ⟨h0.le, h1.le⟩
    let e : (Bool × Bool) ≃ ↑(windTreeUnfoldingProj P cfg ⁻¹' {x.1}) :=
      Equiv.ofBijective (fun s ↦ ⟨windTreeUnfoldingMk P cfg x s, rfl⟩)
        ⟨fun s t hst ↦ by
          have hrel := Quotient.exact (congrArg Subtype.val hst)
          rcases hrel.2 with rfl | ⟨hv, _⟩ | ⟨hh, _⟩ | hc
          · rfl
          · exact (hnv hv).elim
          · exact (hnh hh).elim
          · exact (hnc hc).elim,
         fun ⟨q, hq⟩ ↦ by
          obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.exists_rep q
          have hyx : y = x := Subtype.ext hq
          subst hyx
          exact ⟨s, rfl⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  · rcases hedge with hv | hh
    · let e : Bool ≃ ↑(windTreeUnfoldingProj P cfg ⁻¹' {x.1}) :=
        Equiv.ofBijective (fun b ↦ ⟨windTreeUnfoldingMk P cfg x (false, b), rfl⟩)
          ⟨fun b₁ b₂ h ↦ by
            have hrel := Quotient.exact (congrArg Subtype.val h)
            rcases hrel.2 with hEq | ⟨_, h2⟩ | ⟨hh', _⟩ | hc
            · exact congrArg Prod.snd hEq
            · exact h2
            · exact (windTree_vert_horiz_disjoint P cfg ⟨hv, hh'⟩).elim
            · exact (windTree_vert_corner_disjoint P cfg ⟨hv, hc⟩).elim,
           fun ⟨q, hq⟩ ↦ by
            obtain ⟨⟨y, ⟨sx, sy⟩⟩, rfl⟩ := Quotient.exists_rep q
            have hyx : y = x := Subtype.ext hq
            subst hyx
            refine ⟨sy, Subtype.ext (Quotient.sound ⟨rfl, Or.inr (Or.inl ⟨hv, rfl⟩)⟩)⟩⟩
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
    · let e : Bool ≃ ↑(windTreeUnfoldingProj P cfg ⁻¹' {x.1}) :=
        Equiv.ofBijective (fun b ↦ ⟨windTreeUnfoldingMk P cfg x (b, false), rfl⟩)
          ⟨fun b₁ b₂ h ↦ by
            have hrel := Quotient.exact (congrArg Subtype.val h)
            rcases hrel.2 with hEq | ⟨hv', _⟩ | ⟨_, h1⟩ | hc
            · exact congrArg Prod.fst hEq
            · exact (windTree_vert_horiz_disjoint P cfg ⟨hv', hh⟩).elim
            · exact h1
            · exact (windTree_horiz_corner_disjoint P cfg ⟨hh, hc⟩).elim,
           fun ⟨q, hq⟩ ↦ by
            obtain ⟨⟨y, ⟨sx, sy⟩⟩, rfl⟩ := Quotient.exists_rep q
            have hyx : y = x := Subtype.ext hq
            subst hyx
            refine ⟨sx, Subtype.ext (Quotient.sound ⟨rfl, Or.inr (Or.inr (Or.inl ⟨hh, rfl⟩))⟩)⟩⟩
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  · let e : Unit ≃ ↑(windTreeUnfoldingProj P cfg ⁻¹' {x.1}) :=
      Equiv.ofBijective (fun _ ↦ ⟨windTreeUnfoldingMk P cfg x (false, false), rfl⟩)
        ⟨fun _ _ _ ↦ rfl, fun ⟨q, hq⟩ ↦ by
          obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.exists_rep q
          have hyx : y = x := Subtype.ext hq
          subst hyx
          exact ⟨(), Subtype.ext (Quotient.sound ⟨rfl, Or.inr (Or.inr (Or.inr hcor))⟩)⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide

private lemma half_int_mem_windTreeConfigTable_vert (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (m : ℤ) (y : ℝ) :
    (WithLp.toLp 2 ![((m : ℝ) + 1 / 2), y] : EuclideanSpace ℝ (Fin 2)) ∈
      windTreeConfigTable P cfg := by
  intro p _ hlt
  have h1 : |((m : ℝ) + 1 / 2) - (p.1 : ℝ)| < 1 / 2 := hlt.1.trans (by linarith [P.ha_lt_one])
  have h2 : |((m : ℝ) + 1 / 2) - (p.1 : ℝ)| = |((m - p.1 : ℤ) : ℝ) + 1 / 2| := by push_cast; ring_nf
  rw [h2] at h1
  rcases lt_or_ge (m - p.1) 0 with hneg | hnn
  · have hle : ((m - p.1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have := neg_le_abs (((m - p.1 : ℤ) : ℝ) + 1 / 2)
    linarith
  · have hge : (0 : ℝ) ≤ ((m - p.1 : ℤ) : ℝ) := by exact_mod_cast hnn
    have := le_abs_self (((m - p.1 : ℤ) : ℝ) + 1 / 2)
    linarith

private lemma half_int_mem_windTreeConfigTable_horiz (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (x : ℝ) (n : ℤ) :
    (WithLp.toLp 2 ![x, ((n : ℝ) + 1 / 2)] : EuclideanSpace ℝ (Fin 2)) ∈
      windTreeConfigTable P cfg := by
  intro p _ hlt
  have h1 : |((n : ℝ) + 1 / 2) - (p.2 : ℝ)| < 1 / 2 := hlt.2.trans (by linarith [P.hb_lt_one])
  have h2 : |((n : ℝ) + 1 / 2) - (p.2 : ℝ)| = |((n - p.2 : ℤ) : ℝ) + 1 / 2| := by push_cast; ring_nf
  rw [h2] at h1
  rcases lt_or_ge (n - p.2) 0 with hneg | hnn
  · have hle : ((n - p.2 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have := neg_le_abs (((n - p.2 : ℤ) : ℝ) + 1 / 2)
    linarith
  · have hge : (0 : ℝ) ≤ ((n - p.2 : ℤ) : ℝ) := by exact_mod_cast hnn
    have := le_abs_self (((n - p.2 : ℤ) : ℝ) + 1 / 2)
    linarith

private lemma isPreconnected_windTreeConfigTable (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool) :
    IsPreconnected (windTreeConfigTable P cfg) := by
  let pBase : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 2 : ℝ)]
  have hpBase : pBase ∈ windTreeConfigTable P cfg := by
    simpa [pBase] using half_int_mem_windTreeConfigTable_vert P cfg 0 (1 / 2)
  have hlineV : ∀ m : ℤ,
      IsPreconnected (Set.range fun y : ℝ ↦
        (WithLp.toLp 2 ![((m : ℝ) + 1 / 2), y] : EuclideanSpace ℝ (Fin 2))) := fun m ↦ by
    refine isPreconnected_range ?_
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id])
  have hlineH : ∀ n : ℤ,
      IsPreconnected (Set.range fun x : ℝ ↦
        (WithLp.toLp 2 ![x, ((n : ℝ) + 1 / 2)] : EuclideanSpace ℝ (Fin 2))) := fun n ↦ by
    refine isPreconnected_range ?_
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const])
  have hjoin : ∀ x ∈ windTreeConfigTable P cfg,
      ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
        IsPreconnected C ∧ C ⊆ windTreeConfigTable P cfg ∧ pBase ∈ C ∧ x ∈ C := by
    intro x hx
    let m : ℤ := round (x 0)
    let n : ℤ := round (x 1)
    have hm : |x 0 - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (x 0)
    have hn : |x 1 - (n : ℝ)| ≤ 1 / 2 := abs_sub_round (x 1)
    let Lv : Set (EuclideanSpace ℝ (Fin 2)) :=
      Set.range fun y : ℝ ↦ WithLp.toLp 2 ![((0 : ℤ) : ℝ) + 1 / 2, y]
    have hLv_sub : Lv ⊆ windTreeConfigTable P cfg := by
      rintro _ ⟨y, rfl⟩; exact half_int_mem_windTreeConfigTable_vert P cfg 0 y
    have hpBase_Lv : pBase ∈ Lv := ⟨1 / 2, by simp [pBase]⟩
    let Hn : Set (EuclideanSpace ℝ (Fin 2)) :=
      Set.range fun u : ℝ ↦ WithLp.toLp 2 ![u, (n : ℝ) + 1 / 2]
    have hHn_sub : Hn ⊆ windTreeConfigTable P cfg := by
      rintro _ ⟨u, rfl⟩; exact half_int_mem_windTreeConfigTable_horiz P cfg u n
    have hLv_Hn : (Lv ∩ Hn).Nonempty :=
      ⟨WithLp.toLp 2 ![((0 : ℤ) : ℝ) + 1 / 2, (n : ℝ) + 1 / 2], ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    have hG_pre : IsPreconnected (Lv ∪ Hn) := (hlineV 0).union' hLv_Hn (hlineH n)
    have hG_sub : Lv ∪ Hn ⊆ windTreeConfigTable P cfg := Set.union_subset hLv_sub hHn_sub
    by_cases hcond : cfg (m, n) = false ∨ P.a / 2 ≤ |x 0 - (m : ℝ)|
    · let seg : Set (EuclideanSpace ℝ (Fin 2)) :=
        (fun t : ℝ ↦ WithLp.toLp 2 ![x 0, (1 - t) * x 1 + t * ((n : ℝ) + 1 / 2)]) '' Set.Icc 0 1
      have hseg_pre : IsPreconnected seg :=
        isPreconnected_Icc.image _ ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).continuousOn
      have hseg_sub : seg ⊆ windTreeConfigTable P cfg := by
        rintro _ ⟨t, ht, rfl⟩ p hcfg hlt
        have hlt0 : |x 0 - (p.1 : ℝ)| < P.a / 2 := hlt.1
        have hlt1 : |((1 - t) * x 1 + t * ((n : ℝ) + 1 / 2)) - (p.2 : ℝ)| < P.b / 2 := hlt.2
        have hp1 : p.1 = m := by
          by_contra hne
          have hge1 : (1 : ℝ) ≤ |((m : ℝ) - (p.1 : ℝ))| := by
            have h1 : (1 : ℤ) ≤ |m - p.1| := by
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · rw [abs_of_pos (by omega)]; omega
              · rw [abs_of_neg (by omega)]; omega
            have : ((1 : ℤ) : ℝ) ≤ ((|m - p.1| : ℤ) : ℝ) := by exact_mod_cast h1
            simpa [Int.cast_abs] using this
          have htri : |((m : ℝ) - (p.1 : ℝ))| ≤ |x 0 - (p.1 : ℝ)| + |x 0 - (m : ℝ)| := by
            have : (m : ℝ) - (p.1 : ℝ) = (x 0 - (p.1 : ℝ)) - (x 0 - (m : ℝ)) := by ring
            rw [this]; exact abs_sub _ _
          linarith [P.ha_lt_one]
        have hp2 : p.2 = n := by
          have hy_b : |((1 - t) * x 1 + t * ((n : ℝ) + 1 / 2)) - (n : ℝ)| ≤ 1 / 2 := by
            have heq : ((1 - t) * x 1 + t * ((n : ℝ) + 1 / 2)) - (n : ℝ) =
                (1 - t) * (x 1 - (n : ℝ)) + t * (1 / 2) := by ring
            rw [heq]
            calc
              |(1 - t) * (x 1 - (n : ℝ)) + t * (1 / 2)|
                  ≤ |(1 - t) * (x 1 - (n : ℝ))| + |t * (1 / 2)| := abs_add_le _ _
              _ = (1 - t) * |x 1 - (n : ℝ)| + t * (1 / 2) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2),
                  abs_of_nonneg ht.1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              _ ≤ (1 - t) * (1 / 2) + t * (1 / 2) := by nlinarith [ht.2]
              _ = 1 / 2 := by ring
          by_contra hne
          have hge1 : (1 : ℝ) ≤ |((n : ℝ) - (p.2 : ℝ))| := by
            have h1 : (1 : ℤ) ≤ |n - p.2| := by
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · rw [abs_of_pos (by omega)]; omega
              · rw [abs_of_neg (by omega)]; omega
            have : ((1 : ℤ) : ℝ) ≤ ((|n - p.2| : ℤ) : ℝ) := by exact_mod_cast h1
            simpa [Int.cast_abs] using this
          have htri : |((n : ℝ) - (p.2 : ℝ))| ≤
              |((1 - t) * x 1 + t * ((n : ℝ) + 1 / 2)) - (p.2 : ℝ)| +
                |((1 - t) * x 1 + t * ((n : ℝ) + 1 / 2)) - (n : ℝ)| := by
            have : (n : ℝ) - (p.2 : ℝ) =
                (((1 - t) * x 1 + t * ((n : ℝ) + 1 / 2)) - (p.2 : ℝ)) -
                  (((1 - t) * x 1 + t * ((n : ℝ) + 1 / 2)) - (n : ℝ)) := by ring
            rw [this]; exact abs_sub _ _
          linarith [P.hb_lt_one]
        have hp_eq : p = (m, n) := Prod.ext hp1 hp2
        subst hp_eq
        rcases hcond with hfalse | hge
        · simp [hfalse] at hcfg
        · linarith
      have hx_seg : x ∈ seg := ⟨0, ⟨le_rfl, by norm_num⟩, by
        ext i; fin_cases i <;> simp⟩
      have hG_seg : ((Lv ∪ Hn) ∩ seg).Nonempty :=
        ⟨WithLp.toLp 2 ![x 0, (n : ℝ) + 1 / 2],
          Or.inr ⟨x 0, rfl⟩, ⟨1, ⟨by norm_num, le_rfl⟩, by ext i; fin_cases i <;> simp⟩⟩
      exact ⟨(Lv ∪ Hn) ∪ seg, hG_pre.union' hG_seg hseg_pre,
        Set.union_subset hG_sub hseg_sub, Or.inl (Or.inl hpBase_Lv), Or.inr hx_seg⟩
    · push Not at hcond
      have hcfg_t : cfg (m, n) = true := Bool.eq_true_of_not_eq_false hcond.1
      have hge1 : P.b / 2 ≤ |x 1 - (n : ℝ)| := by
        by_contra hlt1; push Not at hlt1
        exact hx (m, n) hcfg_t ⟨hcond.2, hlt1⟩
      let Lm : Set (EuclideanSpace ℝ (Fin 2)) :=
        Set.range fun y : ℝ ↦ WithLp.toLp 2 ![(m : ℝ) + 1 / 2, y]
      have hLm_sub : Lm ⊆ windTreeConfigTable P cfg := by
        rintro _ ⟨y, rfl⟩; exact half_int_mem_windTreeConfigTable_vert P cfg m y
      have hG_Lm : ((Lv ∪ Hn) ∩ Lm).Nonempty :=
        ⟨WithLp.toLp 2 ![(m : ℝ) + 1 / 2, (n : ℝ) + 1 / 2],
          Or.inr ⟨_, rfl⟩, ⟨_, rfl⟩⟩
      have hG2_pre : IsPreconnected ((Lv ∪ Hn) ∪ Lm) := hG_pre.union' hG_Lm (hlineV m)
      let seg : Set (EuclideanSpace ℝ (Fin 2)) :=
        (fun t : ℝ ↦ WithLp.toLp 2 ![(1 - t) * x 0 + t * ((m : ℝ) + 1 / 2), x 1]) '' Set.Icc 0 1
      have hseg_pre : IsPreconnected seg :=
        isPreconnected_Icc.image _ ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)).continuousOn
      have hseg_sub : seg ⊆ windTreeConfigTable P cfg := by
        rintro _ ⟨t, ht, rfl⟩ p _ hlt
        have hlt1 : |x 1 - (p.2 : ℝ)| < P.b / 2 := hlt.2
        have hp2 : p.2 = n := by
          by_contra hne
          have hge_n : (1 : ℝ) ≤ |((n : ℝ) - (p.2 : ℝ))| := by
            have h1 : (1 : ℤ) ≤ |n - p.2| := by
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · rw [abs_of_pos (by omega)]; omega
              · rw [abs_of_neg (by omega)]; omega
            have : ((1 : ℤ) : ℝ) ≤ ((|n - p.2| : ℤ) : ℝ) := by exact_mod_cast h1
            simpa [Int.cast_abs] using this
          have htri : |((n : ℝ) - (p.2 : ℝ))| ≤ |x 1 - (p.2 : ℝ)| + |x 1 - (n : ℝ)| := by
            have : (n : ℝ) - (p.2 : ℝ) = (x 1 - (p.2 : ℝ)) - (x 1 - (n : ℝ)) := by ring
            rw [this]; exact abs_sub _ _
          linarith [P.hb_lt_one]
        rw [hp2] at hlt1
        linarith
      have hx_seg : x ∈ seg := ⟨0, ⟨le_rfl, by norm_num⟩, by ext i; fin_cases i <;> simp⟩
      have hG2_seg : (((Lv ∪ Hn) ∪ Lm) ∩ seg).Nonempty :=
        ⟨WithLp.toLp 2 ![(m : ℝ) + 1 / 2, x 1],
          Or.inr ⟨x 1, rfl⟩, ⟨1, ⟨by norm_num, le_rfl⟩, by ext i; fin_cases i <;> simp⟩⟩
      exact ⟨((Lv ∪ Hn) ∪ Lm) ∪ seg, hG2_pre.union' hG2_seg hseg_pre,
        Set.union_subset (Set.union_subset hG_sub hLm_sub) hseg_sub,
        Or.inl (Or.inl (Or.inl hpBase_Lv)), Or.inr hx_seg⟩
  intro U V hU hV hcov ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  rcases hcov hpBase with hpU | hpV
  · obtain ⟨C, hC_pre, hC_sub, hpC, hyC⟩ := hjoin y hy
    obtain ⟨w, hwC, hwUV⟩ := hC_pre U V hU hV (hC_sub.trans hcov) ⟨pBase, hpC, hpU⟩ ⟨y, hyC, hyV⟩
    exact ⟨w, hC_sub hwC, hwUV⟩
  · obtain ⟨C, hC_pre, hC_sub, hpC, hxC⟩ := hjoin x hx
    obtain ⟨w, hwC, hwUV⟩ := hC_pre U V hU hV (hC_sub.trans hcov) ⟨x, hxC, hxU⟩ ⟨pBase, hpC, hpV⟩
    exact ⟨w, hC_sub hwC, hwUV⟩

/-- **Non-vacuity / connectedness of the Katok–Zemlyakov unfolding**: whenever at least one
obstacle is active (`∃ p, cfg p = true`), the 4-sheeted unfolding `WindTreeUnfoldingSpace P cfg` is
connected (all four sheets glue along the obstacle boundary and corners). -/
theorem windTreeUnfoldingSpace_connected_of_exists_true (P : WindTreeParam)
    (cfg : (ℤ × ℤ) → Bool) (h : ∃ p : ℤ × ℤ, cfg p = true) :
    ConnectedSpace (WindTreeUnfoldingSpace P cfg) := by
  obtain ⟨p₀, hp₀⟩ := h
  let c₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(p₀.1 : ℝ) + P.a / 2, (p₀.2 : ℝ) + P.b / 2]
  have hc₀_cor : c₀ ∈ windTreeConfigCorners P cfg := by
    refine ⟨p₀, hp₀, ?_, ?_⟩
    · simp [c₀, abs_of_pos (half_pos P.ha_pos)]
    · simp [c₀, abs_of_pos (half_pos P.hb_pos)]
  have hc₀_tab : c₀ ∈ windTreeConfigTable P cfg := by
    intro q _ hlt
    have hq1 : q.1 = p₀.1 := int_eq_of_abs_sub_lt_half
      (hlt.1.trans (by linarith [P.ha_lt_one]))
      (by simp [c₀, abs_of_pos (half_pos P.ha_pos)]; linarith [P.ha_lt_one])
    rw [hq1] at hlt
    have h0 : |c₀ 0 - (p₀.1 : ℝ)| = P.a / 2 := by simp [c₀, abs_of_pos (half_pos P.ha_pos)]
    linarith [hlt.1]
  have : PreconnectedSpace (windTreeConfigTable P cfg) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_windTreeConfigTable P cfg)
  let sheetImg (s : Bool × Bool) : Set (WindTreeUnfoldingSpace P cfg) :=
    Set.range (fun x : windTreeConfigTable P cfg ↦ windTreeUnfoldingMk P cfg x s)
  have hsheet_pre : ∀ s, IsPreconnected (sheetImg s) := fun s ↦
    isPreconnected_range (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const))
  let q₀ : WindTreeUnfoldingSpace P cfg := windTreeUnfoldingMk P cfg ⟨c₀, hc₀_tab⟩ (false, false)
  have hq₀_mem : ∀ s : Bool × Bool, q₀ ∈ sheetImg s := fun s ↦
    ⟨⟨c₀, hc₀_tab⟩, Quotient.sound ⟨rfl, Or.inr (Or.inr (Or.inr hc₀_cor))⟩⟩
  have huniv : (Set.univ : Set (WindTreeUnfoldingSpace P cfg)) = ⋃ s : Bool × Bool, sheetImg s := by
    ext q
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    obtain ⟨⟨x, s⟩, rfl⟩ := Quotient.exists_rep q
    exact ⟨s, x, rfl⟩
  refine { toNonempty := ⟨q₀⟩, isPreconnected_univ := ?_ }
  rw [huniv, ← Set.sUnion_range]
  exact isPreconnected_sUnion q₀ (Set.range sheetImg)
    (by rintro _ ⟨s, rfl⟩; exact hq₀_mem s)
    (by rintro _ ⟨s, rfl⟩; exact hsheet_pre s)

/-- **Sharpness (disconnectedness of `cfg ≡ false`)**: with no obstacles, the 4-sheeted
Katok–Zemlyakov unfolding splits into 4 clopen copies of `ℝ²` and is therefore disconnected. -/
theorem windTreeUnfoldingSpace_not_connected_allFalse (P : WindTreeParam) :
    ¬ ConnectedSpace (WindTreeUnfoldingSpace P (fun _ ↦ false)) := by
  intro hconn
  let sheetOf : WindTreeUnfoldingSpace P (fun _ ↦ false) → Bool × Bool :=
    Quotient.lift (fun p ↦ p.2) fun a b h ↦ by
      rcases h.2 with hEq | ⟨⟨p, hcfg, _⟩, _⟩ | ⟨⟨p, hcfg, _⟩, _⟩ | ⟨p, hcfg, _⟩
      · exact hEq
      · simp at hcfg
      · simp at hcfg
      · simp at hcfg
  have hcont : Continuous sheetOf := continuous_quot_lift _ continuous_snd
  have hsurj : Function.Surjective sheetOf := fun s ↦
    ⟨windTreeUnfoldingMk P (fun _ ↦ false) ⟨0, fun _ h ↦ by simp at h⟩ s, rfl⟩
  have hpre : IsPreconnected (Set.univ : Set (Bool × Bool)) := by
    rw [← hsurj.range_eq]
    exact isPreconnected_range hcont
  let U : Set (Bool × Bool) := {(false, false)}
  let V : Set (Bool × Bool) := Uᶜ
  have hU_open : IsOpen U := isOpen_discrete U
  have hV_open : IsOpen V := isOpen_discrete V
  obtain ⟨w, _, hwU, hwV⟩ := hpre U V hU_open hV_open (fun s _ ↦ em (s ∈ U))
    ⟨(false, false), trivial, rfl⟩ ⟨(true, false), trivial, by decide⟩
  exact hwV hwU

/-- **Canonical Katok–Zemlyakov 4-sheeted unfolding predicate** for a rectangular-obstacle billiard
table `windTreeConfigTable P cfg`: `W` is homeomorphic via `h` to `WindTreeUnfoldingSpace P cfg`
such that (1) the zeros of `W.form` are precisely the obstacle corners, (2) every corner is a zero
of order `2` (cone angle `6π`), and (3) on every sheet over the table interior, every flat chart of
`W.form` locally agrees with `windTreeSheetCoord s ∘ π` up to an additive constant (pullback of
`dz` with local Euclidean isometry). -/
def IsKatokZemlyakovWindTreeUnfolding (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (W : AnalyticTranslationSurface) : Prop :=
  ∃ h : W.Carrier ≃ₜ WindTreeUnfoldingSpace P cfg,
    let π := windTreeUnfoldingProj P cfg ∘ h
    oneFormZeroSet W.form = π ⁻¹' windTreeConfigCorners P cfg ∧
      (∀ p ∈ oneFormZeroSet W.form, W.form.order p = (2 : ℤ)) ∧
      ∀ (x : windTreeConfigTable P cfg), x.1 ∈ windTreeConfigInterior P cfg →
        ∀ (s : Bool × Bool) (φ : OpenPartialHomeomorph W.Carrier ℂ),
          isFlatChart W.form φ →
          h.symm (windTreeUnfoldingMk P cfg x s) ∈ φ.source →
          ∀ᶠ q in 𝓝 (h.symm (windTreeUnfoldingMk P cfg x s)),
            φ q - φ (h.symm (windTreeUnfoldingMk P cfg x s)) =
              windTreeSheetCoord s (π q) - windTreeSheetCoord s x.1

theorem IsKatokZemlyakovWindTreeUnfolding_def (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    (W : AnalyticTranslationSurface) :
    IsKatokZemlyakovWindTreeUnfolding P cfg W ↔
      ∃ h : W.Carrier ≃ₜ WindTreeUnfoldingSpace P cfg,
        let π := windTreeUnfoldingProj P cfg ∘ h
        oneFormZeroSet W.form = π ⁻¹' windTreeConfigCorners P cfg ∧
          (∀ p ∈ oneFormZeroSet W.form, W.form.order p = (2 : ℤ)) ∧
          ∀ (x : windTreeConfigTable P cfg), x.1 ∈ windTreeConfigInterior P cfg →
            ∀ (s : Bool × Bool) (φ : OpenPartialHomeomorph W.Carrier ℂ),
              isFlatChart W.form φ →
              h.symm (windTreeUnfoldingMk P cfg x s) ∈ φ.source →
              ∀ᶠ q in 𝓝 (h.symm (windTreeUnfoldingMk P cfg x s)),
                φ q - φ (h.symm (windTreeUnfoldingMk P cfg x s)) =
                  windTreeSheetCoord s (π q) - windTreeSheetCoord s x.1 :=
  Iff.rfl

/-- Canonical Katok–Zemlyakov unfolding cover `W_{a,b}` of the periodic wind-tree table
`windTreeTable P` (specialization of `IsKatokZemlyakovWindTreeUnfolding` at `cfg ≡ true`). -/
def IsWindTreeUnfoldingCover (P : WindTreeParam) (W : AnalyticTranslationSurface) : Prop :=
  IsKatokZemlyakovWindTreeUnfolding P (fun _ ↦ true) W

theorem IsWindTreeUnfoldingCover_def (P : WindTreeParam) (W : AnalyticTranslationSurface) :
    IsWindTreeUnfoldingCover P W ↔ IsKatokZemlyakovWindTreeUnfolding P (fun _ ↦ true) W :=
  Iff.rfl

/-- Canonical Katok–Zemlyakov unfolding cover `W(cfg)` of the random wind-tree obstacle table
`T(cfg)` with half-size obstacles `a = b = 1 / 2` (radius `1 / 4`). -/
def IsRandomWindTreeUnfoldingCover (cfg : (ℤ × ℤ) → Bool)
    (W : AnalyticTranslationSurface) : Prop :=
  IsKatokZemlyakovWindTreeUnfolding windTreeHalfParam cfg W

theorem IsRandomWindTreeUnfoldingCover_def (cfg : (ℤ × ℤ) → Bool)
    (W : AnalyticTranslationSurface) :
    IsRandomWindTreeUnfoldingCover cfg W ↔
      IsKatokZemlyakovWindTreeUnfolding windTreeHalfParam cfg W :=
  Iff.rfl

/-- Exact agreement between `IsRandomWindTreeUnfoldingCover` at `cfg ≡ true` and
`IsWindTreeUnfoldingCover` at `a = b = 1 / 2`. -/
@[simp]
theorem isRandomWindTreeUnfoldingCover_allTrue_iff (W : AnalyticTranslationSurface) :
    IsRandomWindTreeUnfoldingCover (fun _ ↦ true) W ↔
      IsWindTreeUnfoldingCover windTreeHalfParam W :=
  Iff.rfl

/-- Every Katok–Zemlyakov unfolding admits a continuous surjection onto
`windTreeConfigTable P cfg`. -/
theorem IsKatokZemlyakovWindTreeUnfolding.exists_continuous_proj
    {P : WindTreeParam} {cfg : (ℤ × ℤ) → Bool} {W : AnalyticTranslationSurface}
    (hW : IsKatokZemlyakovWindTreeUnfolding P cfg W) :
    ∃ π : W.Carrier → EuclideanSpace ℝ (Fin 2),
      Continuous π ∧ Set.range π = windTreeConfigTable P cfg := by
  obtain ⟨h, -⟩ := hW
  refine ⟨windTreeUnfoldingProj P cfg ∘ h,
    (continuous_windTreeUnfoldingProj P cfg).comp h.continuous, ?_⟩
  rw [Set.range_comp, h.surjective.range_eq, Set.image_univ, windTreeUnfoldingProj_range]

/-- **Sharpness (`cfg ≡ false` has no connected 4-sheeted unfolding)**: no
`AnalyticTranslationSurface` satisfies `IsKatokZemlyakovWindTreeUnfolding P (fun _ ↦ false)`. -/
theorem not_isKatokZemlyakovWindTreeUnfolding_allFalse (P : WindTreeParam)
    (W : AnalyticTranslationSurface) :
    ¬ IsKatokZemlyakovWindTreeUnfolding P (fun _ ↦ false) W := by
  rintro ⟨h, -⟩
  exact windTreeUnfoldingSpace_not_connected_allFalse P (h.surjective.connectedSpace h.continuous)

/-- Specialization of `not_isKatokZemlyakovWindTreeUnfolding_allFalse` to
`IsRandomWindTreeUnfoldingCover (fun _ ↦ false)`. -/
theorem not_isRandomWindTreeUnfoldingCover_allFalse (W : AnalyticTranslationSurface) :
    ¬ IsRandomWindTreeUnfoldingCover (fun _ ↦ false) W :=
  not_isKatokZemlyakovWindTreeUnfolding_allFalse windTreeHalfParam W

/-- **Sharpness (degenerate flat disk rejection)**: for EVERY `P`, EVERY configuration `cfg`, and
EVERY radius `r > 0`, the bounded open disk `flatDiskTranslationSurface r hr` fails
`IsKatokZemlyakovWindTreeUnfolding P cfg`. -/
theorem not_isKatokZemlyakovWindTreeUnfolding_flatDisk (P : WindTreeParam)
    (cfg : (ℤ × ℤ) → Bool) {r : ℝ} (hr : 0 < r) :
    ¬ IsKatokZemlyakovWindTreeUnfolding P cfg (flatDiskTranslationSurface r hr) := by
  by_cases hex : ∃ p : ℤ × ℤ, cfg p = true
  · rintro ⟨h, hzeros, -⟩
    obtain ⟨p₀, hp₀⟩ := hex
    let c₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(p₀.1 : ℝ) + P.a / 2, (p₀.2 : ℝ) + P.b / 2]
    have hc₀_cor : c₀ ∈ windTreeConfigCorners P cfg :=
      ⟨p₀, hp₀, by simp [c₀, abs_of_pos (half_pos P.ha_pos)],
        by simp [c₀, abs_of_pos (half_pos P.hb_pos)]⟩
    have hc₀_tab : c₀ ∈ windTreeConfigTable P cfg := by
      intro q _ hlt
      have hq1 : q.1 = p₀.1 := int_eq_of_abs_sub_lt_half
        (hlt.1.trans (by linarith [P.ha_lt_one]))
        (by simp [c₀, abs_of_pos (half_pos P.ha_pos)]; linarith [P.ha_lt_one])
      rw [hq1] at hlt
      have h0 : |c₀ 0 - (p₀.1 : ℝ)| = P.a / 2 := by simp [c₀, abs_of_pos (half_pos P.ha_pos)]
      linarith [hlt.1]
    let pW : (flatDiskTranslationSurface r hr).Carrier :=
      h.symm (windTreeUnfoldingMk P cfg ⟨c₀, hc₀_tab⟩ (false, false))
    have hpW_zero : pW ∈ oneFormZeroSet (flatDiskTranslationSurface r hr).form := by
      rw [hzeros]
      change windTreeUnfoldingProj P cfg (h pW) ∈ windTreeConfigCorners P cfg
      simpa [pW] using hc₀_cor
    exact (canonicalTranslationOneForm_holomorphicAt_and_ne_zero pW).2
      (mem_oneFormZeroSet_iff.mp hpW_zero)
  · push Not at hex
    have hcfg : cfg = fun _ ↦ false := funext fun p ↦ Bool.eq_false_iff.mpr (hex p)
    rw [hcfg]
    exact not_isKatokZemlyakovWindTreeUnfolding_allFalse P (flatDiskTranslationSurface r hr)

/-- **Canonical uniqueness of Katok–Zemlyakov unfoldings up to translation isomorphism**: any two
`AnalyticTranslationSurface`s satisfying `IsKatokZemlyakovWindTreeUnfolding P cfg` are linked by a
homeomorphism preserving zeros and pulling back flat charts by pure translations on every interior
sheet. -/
theorem isKatokZemlyakovWindTreeUnfolding_unique (P : WindTreeParam) (cfg : (ℤ × ℤ) → Bool)
    {W₁ W₂ : AnalyticTranslationSurface}
    (h₁ : IsKatokZemlyakovWindTreeUnfolding P cfg W₁)
    (h₂ : IsKatokZemlyakovWindTreeUnfolding P cfg W₂) :
    ∃ (f : W₁.Carrier ≃ₜ W₂.Carrier)
      (e₁ : W₁.Carrier ≃ₜ WindTreeUnfoldingSpace P cfg)
      (e₂ : W₂.Carrier ≃ₜ WindTreeUnfoldingSpace P cfg),
      (∀ q : W₁.Carrier, e₂ (f q) = e₁ q) ∧
        f ⁻¹' oneFormZeroSet W₂.form = oneFormZeroSet W₁.form ∧
        ∀ (x : windTreeConfigTable P cfg), x.1 ∈ windTreeConfigInterior P cfg →
          ∀ (s : Bool × Bool) (φ₁ : OpenPartialHomeomorph W₁.Carrier ℂ)
            (φ₂ : OpenPartialHomeomorph W₂.Carrier ℂ),
            isFlatChart W₁.form φ₁ → isFlatChart W₂.form φ₂ →
            e₁.symm (windTreeUnfoldingMk P cfg x s) ∈ φ₁.source →
            e₂.symm (windTreeUnfoldingMk P cfg x s) ∈ φ₂.source →
            ∃ c : ℂ, ∀ᶠ q in 𝓝 (e₁.symm (windTreeUnfoldingMk P cfg x s)),
              φ₂ (f q) = φ₁ q + c := by
  obtain ⟨e₁, hz₁, -, hfl₁⟩ := h₁
  obtain ⟨e₂, hz₂, -, hfl₂⟩ := h₂
  let f : W₁.Carrier ≃ₜ W₂.Carrier := e₁.trans e₂.symm
  have he_eq : ∀ q : W₁.Carrier, e₂ (f q) = e₁ q := fun q ↦ by simp [f]
  refine ⟨f, e₁, e₂, he_eq, ?_, fun x hx s φ₁ φ₂ hφ₁ hφ₂ hp₁ hp₂ ↦ ?_⟩
  · ext q
    simp only [Set.mem_preimage, hz₁, hz₂, Function.comp_apply, he_eq]
  · let p : W₁.Carrier := e₁.symm (windTreeUnfoldingMk P cfg x s)
    refine ⟨φ₂ (f p) - φ₁ p, ?_⟩
    have hfp : f p = e₂.symm (windTreeUnfoldingMk P cfg x s) := by simp [f, p]
    have hev₁ := hfl₁ x hx s φ₁ hφ₁ hp₁
    have hev₂ := hfl₂ x hx s φ₂ hφ₂ hp₂
    have hev₂' : ∀ᶠ q in 𝓝 p,
        φ₂ (f q) - φ₂ (f p) =
          windTreeSheetCoord s (windTreeUnfoldingProj P cfg (e₂ (f q))) -
            windTreeSheetCoord s x.1 :=
      f.continuous.continuousAt.tendsto.eventually (hfp ▸ hev₂)
    filter_upwards [hev₁, hev₂'] with q hq₁ hq₂
    dsimp only [Function.comp_apply] at hq₁
    rw [he_eq q] at hq₂
    linear_combination hq₂ - hq₁

end PaperLib.Dynamics
