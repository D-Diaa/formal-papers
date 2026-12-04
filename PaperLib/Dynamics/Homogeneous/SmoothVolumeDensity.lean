module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Smooth Positive Chart Volume Densities and Higher-Rank Lattice Action Carriers

This module develops the smooth ($C^1$) positive chart volume-density interface, Zimmer
dimension cutoffs, and bundled $C^2$ higher-rank lattice actions used for higher-rank lattice
actions and Zimmer rigidity theorems, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Zimmer dimension cutoffs and $C^2$ action carrier**:
   `zimmerGeneralCutoff n = n - 1`, `zimmerVolumePreservingCutoff n = n`, and bundled
   `HigherRankLatticeAction` carriers.
2. **Smooth ($C^1$) positive chart volume densities**:
   `HasSmoothPositiveVolumeDensity`, proving non-atomicity in positive dimension
   (`HasSmoothPositiveVolumeDensity.measure_singleton_eq_zero`) and open-positivity on
   boundaryless manifolds (`HasSmoothPositiveVolumeDensity.isOpenPosMeasure`).

## Main definitions

- `PaperLib.Dynamics.Zimmer.zimmerGeneralCutoff`
- `PaperLib.Dynamics.Zimmer.zimmerVolumePreservingCutoff`
- `PaperLib.Dynamics.Zimmer.HigherRankLatticeAction`
- `PaperLib.Dynamics.Zimmer.HasSmoothPositiveVolumeDensity`
- `PaperLib.Dynamics.Zimmer.SmoothVolumeForm`

## Main results

- `PaperLib.Dynamics.Zimmer.HasSmoothPositiveVolumeDensity.measure_singleton_eq_zero`
- `PaperLib.Dynamics.Zimmer.HasSmoothPositiveVolumeDensity.isOpenPosMeasure`
- `PaperLib.Dynamics.Zimmer.SmoothVolumeForm.measure_singleton_eq_zero`
- `PaperLib.Dynamics.Zimmer.SmoothVolumeForm.isOpenPosMeasure`

## References

* A. Brown, D. Fisher, and S. Hurtado,
  *Zimmer's conjecture for actions of $\mathrm{SL}(m, \mathbb{Z})$*,
  Invent. Math. 221 (2020), no. 3, 1001–1060.
* A. Brown, D. Fisher, and S. Hurtado, *Zimmer's conjecture: Subexponential growth, measure
  rigidity, and strong property (T)*, Ann. of Math. (2) 196 (2022), no. 3, 891–940.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace PaperLib.Dynamics.Zimmer

/-! ### 1. Zimmer Dimension Cutoffs and $C^2$ Lattice Action Carrier -/

section ZimmerCarrier

/-- Optimal Zimmer dimension threshold $n - 1$ for general $C^2$ actions of higher-rank lattices
in $\mathrm{SL}_n(\mathbb{R})$ ($n \ge 3$). -/
@[expose] def zimmerGeneralCutoff (n : ℕ) : ℕ := n - 1

/-- Optimal Zimmer dimension threshold $n$ for volume-preserving $C^2$ actions of higher-rank
lattices in $\mathrm{SL}_n(\mathbb{R})$ ($n \ge 3$). -/
@[expose] def zimmerVolumePreservingCutoff (n : ℕ) : ℕ := n

/-- Bundled $C^2$ action of a group $\Gamma$ by diffeomorphisms of a manifold $M$. -/
@[ext]
structure HigherRankLatticeAction (Γ : Type*) (M : Type*) [Group Γ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] where
  /-- Homomorphism into the permutation group of $M$. -/
  toHom : Γ →* Equiv.Perm M
  /-- Forward $C^2$ smoothness of every group element. -/
  contMDiff_apply : ∀ γ : Γ, ContMDiff I I 2 (toHom γ)
  /-- Inverse $C^2$ smoothness of every group element. -/
  contMDiff_symm : ∀ γ : Γ, ContMDiff I I 2 (toHom γ).symm

end ZimmerCarrier

/-! ### 2. Smooth Positive Chart Volume Densities on Manifolds -/

section SmoothVolumeDensity

/-- A Borel measure `vol` on a manifold `M` modeled on `(E, H, I)` has a **smooth ($C^1$)
positive chart volume density** with respect to an additive Haar measure `μE` on `E` if around
every point `α : M` there exists a $C^1$ strictly positive coordinate density `ρ : E → ℝ` on
`(extChartAt I α).target` representing `vol` on measurable subsets of `(chartAt H α).source`. -/
def HasSmoothPositiveVolumeDensity {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
    (μE : Measure E) (vol : Measure M) : Prop :=
  ∀ α : M, ∃ ρ : E → ℝ,
    ContDiffOn ℝ 1 ρ (extChartAt I α).target ∧
    (∀ u ∈ (extChartAt I α).target, 0 < ρ u) ∧
    ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt H α).source →
      vol s = ∫⁻ u in (extChartAt I α) '' s, ENNReal.ofReal (ρ u) ∂μE

/-- Characterization of `HasSmoothPositiveVolumeDensity`. -/
theorem hasSmoothPositiveVolumeDensity_iff {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
    {μE : Measure E} {vol : Measure M} :
    HasSmoothPositiveVolumeDensity I μE vol ↔
      ∀ α : M, ∃ ρ : E → ℝ,
        ContDiffOn ℝ 1 ρ (extChartAt I α).target ∧
        (∀ u ∈ (extChartAt I α).target, 0 < ρ u) ∧
        ∀ ⦃s : Set M⦄, MeasurableSet s → s ⊆ (chartAt H α).source →
          vol s = ∫⁻ u in (extChartAt I α) '' s, ENNReal.ofReal (ρ u) ∂μE := by rfl

private lemma addHaar_singleton_eq_zero_of_nontrivial {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μE : Measure E) [μE.IsAddHaarMeasure] [Nontrivial E] (u : E) :
    μE {u} = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let f : ℕ → E := fun k ↦ u + (((k + 1 : ℕ) : ℝ)⁻¹ • v)
  have hfinj : Function.Injective f := by
    intro k₁ k₂ hEq
    have hsmul : (((k₁ + 1 : ℕ) : ℝ)⁻¹ • v) = (((k₂ + 1 : ℕ) : ℝ)⁻¹ • v) :=
      add_left_cancel hEq
    have hinv : (((k₁ + 1 : ℕ) : ℝ))⁻¹ = (((k₂ + 1 : ℕ) : ℝ))⁻¹ :=
      smul_left_injective ℝ hv hsmul
    have hnat : k₁ + 1 = k₂ + 1 := Nat.cast_injective (inv_injective hinv)
    omega
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ ({f k} : Set E)) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_singleton]
    exact fun h ↦ hne (hfinj h)
  have hmeas : ∀ k : ℕ, MeasurableSet ({f k} : Set E) := fun _ ↦ MeasurableSet.singleton _
  have hsub : (⋃ k : ℕ, ({f k} : Set E)) ⊆ Metric.closedBall u ‖v‖ := by
    rintro y hy
    obtain ⟨k, rfl⟩ := Set.mem_iUnion.mp hy
    rw [Metric.mem_closedBall, dist_eq_norm, show f k - u = (((k + 1 : ℕ) : ℝ)⁻¹ • v) by
      simp [f], norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle1 : (((k + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      exact_mod_cast Nat.succ_pos k
    exact mul_le_of_le_one_left (norm_nonneg v) hle1
  have hlt_top : μE (⋃ k : ℕ, ({f k} : Set E)) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall u ‖v‖).measure_lt_top
  rw [measure_iUnion hdisj hmeas] at hlt_top
  have hconst : ∀ k : ℕ, μE ({f k} : Set E) = μE {u} := fun k ↦ by
    have hpre : (fun x : E ↦ (((k + 1 : ℕ) : ℝ)⁻¹ • v) + x) ⁻¹' ({f k} : Set E) = {u} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
      constructor
      · intro h; rw [add_comm] at h; exact add_right_cancel h
      · rintro rfl; exact add_comm _ _
    rw [← hpre, measure_preimage_add]
  simp_rw [hconst] at hlt_top
  by_contra hne
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hlt_top
  exact lt_irrefl ⊤ hlt_top

/-- On any positive-dimensional manifold, a measure with a smooth positive chart volume density
assigns measure zero to every singleton, strictly ruling out atomic or point-mass measures. -/
theorem HasSmoothPositiveVolumeDensity.measure_singleton_eq_zero {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [MeasurableSingletonClass M]
    {μE : Measure E} [μE.IsAddHaarMeasure] {vol : Measure M}
    (hvol : HasSmoothPositiveVolumeDensity I μE vol)
    (hdim : 1 ≤ Module.finrank ℝ E) (x : M) :
    vol {x} = 0 := by
  have hnt : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨ρ, _, _, hrep⟩ := hvol x
  have hsub : ({x} : Set M) ⊆ (chartAt H x).source :=
    Set.singleton_subset_iff.mpr (mem_chart_source H x)
  rw [hrep (MeasurableSet.singleton x) hsub, Set.image_singleton]
  exact setLIntegral_measure_zero _ _ (addHaar_singleton_eq_zero_of_nontrivial μE _)

/-- Every smooth positive chart volume density on a boundaryless manifold is open-positive. -/
theorem HasSmoothPositiveVolumeDensity.isOpenPosMeasure {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μE : Measure E} [μE.IsAddHaarMeasure] {vol : Measure M}
    (hvol : HasSmoothPositiveVolumeDensity I μE vol) :
    vol.IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ρ, hρsmooth, hρpos, hrep⟩ := hvol x
  let V : Set M := U ∩ (chartAt H x).source
  have hVopen : IsOpen V := hU.inter (chartAt H x).open_source
  have hxV : x ∈ V := ⟨hx, mem_chart_source H x⟩
  have hVsub : V ⊆ (chartAt H x).source := Set.inter_subset_right
  have hVeq : vol V = ∫⁻ u in (extChartAt I x) '' V, ENNReal.ofReal (ρ u) ∂μE :=
    hrep hVopen.measurableSet hVsub
  have hImgEq : (extChartAt I x) '' V =
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V := by
    have hVsub_ext : V ⊆ (extChartAt I x).source := by
      simpa [extChartAt_source] using hVsub
    ext u
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(extChartAt I x).map_source (hVsub_ext hy), ?_⟩
      rw [Set.mem_preimage, (extChartAt I x).left_inv (hVsub_ext hy)]
      exact hy
    · rintro ⟨hu1, hu2⟩
      exact ⟨(extChartAt I x).symm u, hu2, (extChartAt I x).right_inv hu1⟩
  have hImgOpen : IsOpen ((extChartAt I x) '' V) := by
    rw [hImgEq]
    exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage
      (isOpen_extChartAt_target x) hVopen
  have hImgSub : (extChartAt I x) '' V ⊆ (extChartAt I x).target := by
    rintro u ⟨y, hy, rfl⟩
    exact (extChartAt I x).map_source (by simpa [extChartAt_source] using hVsub hy)
  let u₀ : E := extChartAt I x x
  have hu₀_mem : u₀ ∈ (extChartAt I x) '' V := ⟨x, hxV, rfl⟩
  have hρ₀_pos : 0 < ρ u₀ := hρpos u₀ (hImgSub hu₀_mem)
  have hcont_at : ContinuousAt ρ u₀ :=
    hρsmooth.continuousOn.continuousAt (Filter.mem_of_superset (hImgOpen.mem_nhds hu₀_mem) hImgSub)
  have hW_nhds : {u : E | ρ u₀ / 2 < ρ u} ∈ 𝓝 u₀ :=
    hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds (half_lt_self hρ₀_pos))
  obtain ⟨W, hW_sub, hW_open, hu₀_W⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hImgOpen.mem_nhds hu₀_mem) hW_nhds)
  have hW_pos : 0 < μE W := hW_open.measure_pos μE ⟨u₀, hu₀_W⟩
  have hvolV_pos : 0 < vol V := by
    rw [hVeq]
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ρ u₀ / 2) :=
      ENNReal.ofReal_pos.mpr (half_pos hρ₀_pos)
    calc (0 : ℝ≥0∞)
        < ENNReal.ofReal (ρ u₀ / 2) * μE W := ENNReal.mul_pos hc_pos.ne' hW_pos.ne'
      _ = ∫⁻ _ in W, ENNReal.ofReal (ρ u₀ / 2) ∂μE := by rw [setLIntegral_const]
      _ ≤ ∫⁻ u in W, ENNReal.ofReal (ρ u) ∂μE :=
          setLIntegral_mono' hW_open.measurableSet fun u hu ↦
            ENNReal.ofReal_le_ofReal (le_of_lt (hW_sub hu).2)
      _ ≤ ∫⁻ u in (extChartAt I x) '' V, ENNReal.ofReal (ρ u) ∂μE :=
          lintegral_mono_set (fun u hu ↦ (hW_sub hu).1)
  exact (lt_of_lt_of_le hvolV_pos (measure_mono Set.inter_subset_left)).ne'

/-- Bundled smooth ($C^1$) positive volume form / volume density on a manifold `M` modeled on
`(E, H, I)` with respect to an additive Haar measure `μE` on `E`, carrying its underlying Borel
measure `toMeasure` together with the smooth positive chart volume-density property. -/
@[ext]
structure SmoothVolumeForm {E H : Type*} (M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
    (μE : Measure E) where
  /-- Underlying Borel measure on `M`. -/
  toMeasure : Measure M
  /-- Smooth ($C^1$) positive chart volume-density certificate. -/
  hasSmoothPositiveVolumeDensity : HasSmoothPositiveVolumeDensity I μE toMeasure

/-- Every smooth positive volume form on a positive-dimensional manifold assigns measure zero to
every singleton. -/
theorem SmoothVolumeForm.measure_singleton_eq_zero {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [MeasurableSingletonClass M]
    {μE : Measure E} [μE.IsAddHaarMeasure] (vol : SmoothVolumeForm M I μE)
    (hdim : 1 ≤ Module.finrank ℝ E) (x : M) :
    vol.toMeasure {x} = 0 :=
  vol.hasSmoothPositiveVolumeDensity.measure_singleton_eq_zero hdim x

/-- Every smooth positive volume form on a boundaryless manifold is open-positive. -/
theorem SmoothVolumeForm.isOpenPosMeasure {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μE : Measure E} [μE.IsAddHaarMeasure] (vol : SmoothVolumeForm M I μE) :
    vol.toMeasure.IsOpenPosMeasure :=
  vol.hasSmoothPositiveVolumeDensity.isOpenPosMeasure

end SmoothVolumeDensity

example (μE : Measure ℝ) [μE.IsAddHaarMeasure] :
    ∃ (vol : SmoothVolumeForm ℝ 𝓘(ℝ) μE),
      vol.toMeasure = μE ∧
      vol.toMeasure.IsOpenPosMeasure ∧
      ∀ x : ℝ, vol.toMeasure {x} = 0 := by
  have hdens : HasSmoothPositiveVolumeDensity 𝓘(ℝ) μE μE := by
    rw [hasSmoothPositiveVolumeDensity_iff]
    intro _
    refine ⟨fun _ ↦ 1, contDiffOn_const, fun _ _ ↦ zero_lt_one, fun s _ _ ↦ ?_⟩
    simp [extChartAt]
  let form : SmoothVolumeForm ℝ 𝓘(ℝ) μE := ⟨μE, hdens⟩
  exact ⟨form, rfl, form.isOpenPosMeasure, fun x ↦
    form.measure_singleton_eq_zero (by rw [Module.finrank_self]) x⟩

end PaperLib.Dynamics.Zimmer
