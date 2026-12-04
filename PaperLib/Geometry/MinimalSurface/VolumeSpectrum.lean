/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
public import TauCeti.MeasureTheory.Covering.EssentialBoundary

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Topology
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Almgren–Pitts–Marques–Neves Volume Spectrum, Bumpiness, Weyl Law, and Equidistribution

Whitney $C^\infty$ metric topology, smooth two-sidedness, White's bumpiness (for both embedded and
smoothly immersed closed minimal hypersurfaces, including finite and orientable double covers),
Morse index, Euclidean-normalized Riemannian Hausdorff measure
($\mathcal{H}^d_g = (\omega_d / 2^d)\,\mu_H[d]$), mod-$2$ flat boundary cycles
(`TauCeti.essentialBoundary`), sweepout $p$-widths on `Set M`, strict volume and $p$-width
monotonicity, base-case witnesses, sharpness counterexamples, equidistribution-to-density bridge,
and canonical Weyl law and equidistribution megatheorems with `@[megatheorem_corollary]`
consequences.

## Main definitions

- Whitney $C^\infty$ topology & two-sidedness: `coordMetricRepr`, `IsCInfOpenMetricSet`,
  `IsCInfDenseMetricSet`, `IsCInfGenericMetricSet`, `IsTwoSidedHypersurface`.
- Area, bumpiness, Morse index & widths: `immersionVolume`, `riemannianHausdorffMeasure`,
  `riemannianArea`, `IsBumpyRiemannianMetric`, `minimalHypersurfaceMorseIndex`, `riemannianBall`,
  `essentialFrontier`, `IsModTwoFlatCycle`, `modTwoFlatDist`, `cubicalSubcomplex`, `simplexEdge`,
  `IsAdmissibleSweepoutAt`, `IsAdmissibleSweepout`, `almgrenPittsWidth`,
  `HasVolumeSpectrumWeylLawAt`, `volumeSpectrumWeylConstant`.

## Main results

- Topology & monotonicity (standard Lean axioms): `IsCInfOpenMetricSet.inter`,
  `isCInfOpenMetricSet_iff_isOpen_chartCInfty`, `isCInfDenseMetricSet_iff_dense_chartCInfty`,
  `riemannianHausdorffMeasure_natCast`, `riemannianTotalVolume_lt_of_metric_le_of_ne`,
  `almgrenPittsWidth_mono_of_metric_le`, `dense_minimal_hypersurfaces_of_equidistributed`.
- Base-case witnesses & sharpness (standard Lean axioms): `isTwoSidedHypersurface_equator`,
  `not_isTwoSidedHypersurface_univ_real`, `riemannianTotalVolume_sphere_lt_rescale_two`,
  `not_isBumpyRiemannianMetric_real`, `not_isCInfDenseMetricSet_empty_euclidean`,
  `not_isCInfGenericMetricSet_empty_euclidean`, `not_isCInfOpenMetricSet_singleton_euclidean`.
- Atomic published `megatheorem`s: `liokumovich_marques_neves_weyl_law`,
  `marques_neves_song_equidistribution`.
- `@[megatheorem_corollary]` consequences: `volumeSpectrumWeylConstant_spec`,
  `irie_marques_neves_generic_density`, `liokumovich_marques_neves_weyl_and_equidistribution`,
  `generic_dense_and_equidistributed_minimal_hypersurfaces`,
  `spectral_metric_rigidity_of_almgrenPittsWidth`.

## References

- J. T. Pitts, *Existence and Regularity of Minimal Surfaces on Riemannian Manifolds*, Princeton
  Univ. Press, 1981, `doi:10.1515/9781400856459`.
- B. White, *"On the bumpy metrics theorem for minimal submanifolds"*, Amer. J. Math. **139**
  (2017), 1149–1155, `doi:10.1353/ajm.2017.0029`.
- Y. Liokumovich, F. C. Marques, and A. Neves, *"Weyl law for the volume spectrum"*, Ann. of Math.
  (2) **187** (2018), no. 3, 933–961, `doi:10.4007/annals.2018.187.3.7`.
- K. Irie, F. C. Marques, and A. Neves, *"Density of minimal hypersurfaces for generic metrics"*,
  Ann. of Math. (2) **187** (2018), no. 3, 963–972, `doi:10.4007/annals.2018.187.3.8`.
- F. C. Marques, A. Neves, and A. Song, *"Equidistribution of minimal hypersurfaces for generic
  metrics"*, Invent. Math. **216** (2019), 421–443, `doi:10.1007/s00222-018-00850-5`.
- X. Zhou, *"On the Multiplicity One Conjecture in min-max theory"*, Ann. of Math. (2) **192**
  (2020), no. 3, 767–820, `doi:10.4007/annals.2020.192.3.3`.
- A. Song, *"Existence of infinitely many minimal hypersurfaces in closed manifolds"*, Ann. of Math.
  (2) **197** (2023), no. 3, 859–895, `doi:10.4007/annals.2023.197.3.1`.
-/

public section
universe u

open Bundle ContinuousLinearMap Convexity Filter Function Manifold MeasureTheory Metric Set Topology
open PaperLib.Geometry.Riemannian
open ContMDiffRiemannianMetric (ofLE_inner rescale_inner)
open LinearMap.BilinForm (toMatrix toMatrix_apply toMatrix_mul_basis_toMatrix)
open Riemannian.Tensor (chartGramMatrix chartGramMatrix_apply chartGramMatrix_det_nonneg
  chartLocalFrame_apply_of_mem_chart_source)
open TauCeti TauCeti.Manifold
open TauCeti.WithMetric (toWithMetric ofWithMetric)
open scoped Bundle ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold NNReal TauCeti
  Topology

noncomputable section
namespace PaperLib.Geometry.MinimalSurface.VolumeSpectrum

/-! ### 1. Whitney $C^\infty$ metric topology and smooth two-sidedness -/

section WhitneyTopology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Coordinate bilinear-form representation of a smooth Riemannian metric `g` near `x₀ : M`. -/
def coordMetricRepr (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x₀ : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let L := (trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z)
  (ContinuousLinearMap.precomp ℝ L).comp ((g.inner ((extChartAt I x₀).symm z)).comp L)
theorem coordMetricRepr_def (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x₀ : M) (z : E) : coordMetricRepr g x₀ z =
      let L := (trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z)
      (ContinuousLinearMap.precomp ℝ L).comp ((g.inner ((extChartAt I x₀).symm z)).comp L) := by rfl

/-- Openness of a family of smooth Riemannian metrics in the $C^\infty$ topology (with per-point
chart ball radii, coinciding with `chartCInftyTopology` on compact boundaryless manifolds). -/
def IsCInfOpenMetricSet
    (U : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))) : Prop :=
  ∀ g ∈ U, ∃ (k : ℕ) (pts : Finset M) (r : M → ℝ) (ε : ℝ), 0 < ε ∧
    (∀ x₀ ∈ pts, 0 < r x₀ ∧ closedBall (extChartAt I x₀ x₀) (r x₀) ⊆ (extChartAt I x₀).target) ∧
    ∀ g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      (∀ x₀ ∈ pts, ∀ j ≤ k, ∀ z ∈ closedBall (extChartAt I x₀ x₀) (r x₀),
        ‖iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g x₀) z‖ < ε) → g' ∈ U
@[grind =] theorem isCInfOpenMetricSet_iff
    {U : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))} :
    IsCInfOpenMetricSet U ↔ ∀ g ∈ U, ∃ (k : ℕ) (pts : Finset M) (r : M → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ x₀ ∈ pts, 0 < r x₀ ∧ closedBall (extChartAt I x₀ x₀) (r x₀) ⊆ (extChartAt I x₀).target) ∧
      ∀ g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        (∀ x₀ ∈ pts, ∀ j ≤ k, ∀ z ∈ closedBall (extChartAt I x₀ x₀) (r x₀),
          ‖iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g x₀) z‖ < ε) → g' ∈ U :=
  Iff.rfl

/-- Density of a family of smooth Riemannian metrics in the $C^\infty$ topology. -/
def IsCInfDenseMetricSet
    (D : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))) : Prop :=
  ∀ (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (k : ℕ) (pts : Finset M) (r : M → ℝ) (ε : ℝ), 0 < ε →
    (∀ x₀ ∈ pts, 0 < r x₀ ∧ closedBall (extChartAt I x₀ x₀) (r x₀) ⊆ (extChartAt I x₀).target) →
    ∃ g' ∈ D, ∀ x₀ ∈ pts, ∀ j ≤ k, ∀ z ∈ closedBall (extChartAt I x₀ x₀) (r x₀),
      ‖iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g x₀) z‖ < ε
@[grind =] theorem isCInfDenseMetricSet_iff
    {D : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))} :
    IsCInfDenseMetricSet D ↔ ∀ (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (k : ℕ) (pts : Finset M) (r : M → ℝ) (ε : ℝ), 0 < ε →
      (∀ x₀ ∈ pts, 0 < r x₀ ∧ closedBall (extChartAt I x₀ x₀) (r x₀) ⊆ (extChartAt I x₀).target) →
      ∃ g' ∈ D, ∀ x₀ ∈ pts, ∀ j ≤ k, ∀ z ∈ closedBall (extChartAt I x₀ x₀) (r x₀),
        ‖iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g x₀) z‖ < ε := Iff.rfl

/-- Residual Baire-genericity in the $C^\infty$ space of smooth Riemannian metrics on `M`. -/
def IsCInfGenericMetricSet
    (G : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))) : Prop :=
  ∃ U : ℕ → Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)),
    (∀ m : ℕ, IsCInfOpenMetricSet (U m) ∧ IsCInfDenseMetricSet (U m)) ∧
    IsCInfDenseMetricSet (⋂ m : ℕ, U m) ∧ (⋂ m : ℕ, U m) ⊆ G
@[grind =] theorem isCInfGenericMetricSet_iff
    {G : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))} :
    IsCInfGenericMetricSet G ↔
      ∃ U : ℕ → Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)),
        (∀ m : ℕ, IsCInfOpenMetricSet (U m) ∧ IsCInfDenseMetricSet (U m)) ∧
        IsCInfDenseMetricSet (⋂ m : ℕ, U m) ∧ (⋂ m : ℕ, U m) ⊆ G := Iff.rfl

/-- `Set.univ` is open in the Whitney $C^\infty$ metric topology on every smooth manifold. -/
theorem isCInfOpenMetricSet_univ : IsCInfOpenMetricSet
    (univ : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))) :=
  fun _ _ ↦ ⟨0, ∅, fun _ ↦ 1, 1, zero_lt_one, by simp, fun _ _ ↦ mem_univ _⟩
/-- `Set.univ` is dense in the Whitney $C^\infty$ metric topology on every smooth manifold. -/
theorem isCInfDenseMetricSet_univ : IsCInfDenseMetricSet
    (univ : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))) :=
  fun g _ _ _ _ hε _ ↦ ⟨g, mem_univ g, fun _ _ _ _ _ _ ↦ by simp [hε]⟩
/-- Positive witness: `Set.univ` is $C^\infty$-generic on every smooth manifold. -/
theorem isCInfGenericMetricSet_univ : IsCInfGenericMetricSet
    (univ : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))) :=
  ⟨fun _ ↦ univ, fun _ ↦ ⟨isCInfOpenMetricSet_univ, isCInfDenseMetricSet_univ⟩,
    by rw [iInter_const]; exact isCInfDenseMetricSet_univ, subset_univ _⟩

variable {G G₁ G₂ D : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))}

/-- Every $C^\infty$-generic set of smooth Riemannian metrics is $C^\infty$-dense. -/
theorem IsCInfGenericMetricSet.isCInfDenseMetricSet (hG : IsCInfGenericMetricSet G) :
    IsCInfDenseMetricSet G :=
  let ⟨_, _, hd, hs⟩ := hG; fun g k pts r ε hε hp ↦
    let ⟨g', hg', hj⟩ := hd g k pts r ε hε hp; ⟨g', hs hg', hj⟩
/-- Any superset of a $C^\infty$-generic set of smooth Riemannian metrics is $C^\infty$-generic. -/
theorem IsCInfGenericMetricSet.mono (hG₁ : IsCInfGenericMetricSet G₁) (hsub : G₁ ⊆ G₂) :
    IsCInfGenericMetricSet G₂ :=
  let ⟨U, hU, hd, hs⟩ := hG₁; ⟨U, hU, hd, hs.trans hsub⟩
/-- A $C^\infty$-dense set of smooth Riemannian metrics is nonempty whenever a metric exists. -/
theorem IsCInfDenseMetricSet.nonempty_of_metric (hD : IsCInfDenseMetricSet D)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : D.Nonempty :=
  let ⟨g', hg', _⟩ := hD g 0 ∅ (fun _ ↦ 1) 1 zero_lt_one (by simp); ⟨g', hg'⟩

/-- Finite intersections of $C^\infty$-open metric sets are $C^\infty$-open. -/
theorem IsCInfOpenMetricSet.inter
    {U₁ U₂ : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))}
    (h₁ : IsCInfOpenMetricSet U₁) (h₂ : IsCInfOpenMetricSet U₂) :
    IsCInfOpenMetricSet (U₁ ∩ U₂) := by
  classical
  intro g ⟨hg₁, hg₂⟩
  obtain ⟨k₁, pts₁, r₁, ε₁, hε₁, hb₁, hsub₁⟩ := h₁ g hg₁
  obtain ⟨k₂, pts₂, r₂, ε₂, hε₂, hb₂, hsub₂⟩ := h₂ g hg₂
  let r : M → ℝ := fun x₀ ↦
    if x₀ ∈ pts₁ then (if x₀ ∈ pts₂ then max (r₁ x₀) (r₂ x₀) else r₁ x₀) else r₂ x₀
  refine ⟨max k₁ k₂, pts₁ ∪ pts₂, r, min ε₁ ε₂, lt_min hε₁ hε₂, fun x₀ hx₀ ↦ ?_,
    fun g' hg' ↦ ⟨hsub₁ g' fun x₀ hx₀ j hj z hz ↦ ?_, hsub₂ g' fun x₀ hx₀ j hj z hz ↦ ?_⟩⟩
  · have hboth (h1 : x₀ ∈ pts₁) (h2 : x₀ ∈ pts₂) : 0 < max (r₁ x₀) (r₂ x₀) ∧
        closedBall (extChartAt I x₀ x₀) (max (r₁ x₀) (r₂ x₀)) ⊆ (extChartAt I x₀).target :=
      ⟨lt_max_of_lt_left (hb₁ x₀ h1).1, by
        rcases le_total (r₁ x₀) (r₂ x₀) with hle | hle
        · exact (max_eq_right hle).symm ▸ (hb₂ x₀ h2).2
        · exact (max_eq_left hle).symm ▸ (hb₁ x₀ h1).2⟩
    rcases Finset.mem_union.mp hx₀ with h1 | h2
    · by_cases h2' : x₀ ∈ pts₂ <;> [simpa only [r, h1, h2', ↓reduceIte] using hboth h1 h2';
        simpa only [r, h1, h2', ↓reduceIte] using hb₁ x₀ h1]
    · by_cases h1' : x₀ ∈ pts₁ <;> [simpa only [r, h1', h2, ↓reduceIte] using hboth h1' h2;
        simpa only [r, h1', h2, ↓reduceIte] using hb₂ x₀ h2]
  · exact (hg' x₀ (Finset.mem_union_left _ hx₀) j (hj.trans (le_max_left _ _)) z
      (closedBall_subset_closedBall (by by_cases h2 : x₀ ∈ pts₂ <;> simp [r, hx₀, h2])
        hz)).trans_le (min_le_left _ _)
  · exact (hg' x₀ (Finset.mem_union_right _ hx₀) j (hj.trans (le_max_right _ _)) z
      (closedBall_subset_closedBall (by by_cases h1 : x₀ ∈ pts₁ <;> simp [r, hx₀, h1])
        hz)).trans_le (min_le_right _ _)

section ChartCInftyEquiv
private local instance instVolSpecDualNACG : NormedAddCommGroup (E →L[ℝ] ℝ) := toNormedAddCommGroup
private local instance instVolSpecDualNS : NormedSpace ℝ (E →L[ℝ] ℝ) := toNormedSpace
private local instance instVolSpecBilinNACG :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := toNormedAddCommGroup
private local instance instVolSpecBilinNS : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := toNormedSpace

private theorem iteratedFDeriv_coordMetricRepr_sub [I.Boundaryless]
    (g' g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x₀ : M) (j : ℕ) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g x₀) z =
      iteratedFDeriv ℝ j (g'.toNondegenerateMetric.chartMetric x₀) z -
        iteratedFDeriv ℝ j (g.toNondegenerateMetric.chartMetric x₀) z := by
  have heq (h : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
      coordMetricRepr h x₀ =ᶠ[𝓝 z] h.toNondegenerateMetric.chartMetric x₀ := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x₀).mem_nhds hz] with w hw
    ext u v; rw [h.toNondegenerateMetric.chartMetric_apply hw]
    have hmem : (extChartAt I x₀).symm w ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using
        (extChartAt I x₀).map_target hw
    simp only [coordMetricRepr, coe_comp, Function.comp_apply, precomp_apply,
      ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      (trivializationAt E (TangentSpace I) x₀).symmL_apply hmem]
  have hsub : coordMetricRepr g' x₀ - coordMetricRepr g x₀ =ᶠ[𝓝 z] (fun w ↦
      g'.toNondegenerateMetric.chartMetric x₀ w - g.toNondegenerateMetric.chartMetric x₀ w) :=
    (heq g').mp ((heq g).mono fun _ h2 h1 ↦ by simp only [Pi.sub_apply, h1, h2])
  rw [(hsub.iteratedFDeriv ℝ j).eq_of_nhds]
  have ho := (isOpen_extChartAt_target x₀).mem_nhds hz
  exact iteratedFDeriv_sub_apply
    (((g'.toNondegenerateMetric.contDiffOn_chartMetric x₀).contDiffAt ho).of_le (by simp))
    (((g.toNondegenerateMetric.contDiffOn_chartMetric x₀).contDiffAt ho).of_le (by simp))

/-- On a compact boundaryless finite-dimensional smooth manifold, `IsCInfOpenMetricSet` coincides
exactly with openness in TauCeti's canonical `chartCInftyTopology`. -/
theorem isCInfOpenMetricSet_iff_isOpen_chartCInfty [FiniteDimensional ℝ E] [I.Boundaryless]
    [CompactSpace M] (U : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))) :
    IsCInfOpenMetricSet U ↔
      @IsOpen _ (ContMDiffRiemannianMetric.chartCInftyTopology (I := I) (M := M)) U := by
  let _ := ContMDiffRiemannianMetric.chartCInftyTopology (I := I) (M := M)
  refine ⟨fun hU ↦ isOpen_iff_mem_nhds.mpr fun g hg ↦ ?_, fun hU g hg ↦ ?_⟩
  · obtain ⟨k, pts, r, ε, hε, hball, hsub⟩ := hU g hg
    have hmem_all : ⋂ x₀ ∈ pts, ⋂ j ∈ Finset.Iic k,
        {g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) |
          ∀ z ∈ closedBall (extChartAt I x₀ x₀) (r x₀),
            ‖iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g x₀) z‖ < ε} ∈ 𝓝 g :=
      (Filter.biInter_finset_mem pts).mpr fun x₀ hx₀ ↦
        (Filter.biInter_finset_mem (Finset.Iic k)).mpr fun j _ ↦ by
          have htend := (ContMDiffRiemannianMetric.tendsto_chartCk_iff (I := I) (M := M) ⊤
            (l := 𝓝 g) (g := id) (g₀ := g)).mp tendsto_id x₀ j le_top _
            (hball x₀ hx₀).2 (isCompact_closedBall _ _)
          filter_upwards [Metric.tendstoUniformlyOn_iff.mp htend ε hε] with g' hg' z hz
          rw [iteratedFDeriv_coordMetricRepr_sub g' g x₀ j ((hball x₀ hx₀).2 hz)]
          have hdist := hg' z hz; rwa [dist_eq_norm, norm_sub_rev] at hdist
    refine Filter.mem_of_superset hmem_all fun g' hg' ↦ hsub g' fun x₀ hx₀ j hj z hz ↦ ?_
    simp only [mem_iInter, mem_ofPred_eq, Finset.mem_Iic] at hg'; exact hg' x₀ hx₀ j hj z hz
  · choose r hr_pos hr_sub using fun y : M ↦ show ∃ r > 0,
        closedBall (extChartAt I y y) r ⊆ (extChartAt I y).target by
      obtain ⟨ρ, hρ, hs⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := I) y)
        (extChartAt I y y) (mem_extChartAt_target y)
      exact ⟨ρ / 2, half_pos hρ, (closedBall_subset_ball (half_lt_self hρ)).trans hs⟩
    obtain ⟨pts, hcov⟩ := isCompact_univ.elim_finite_subcover
      (fun y : M ↦ (extChartAt I y).source ∩ extChartAt I y ⁻¹' ball (extChartAt I y y) (r y))
      (fun y ↦ (continuousOn_extChartAt y).isOpen_inter_preimage
        (isOpen_extChartAt_source y) isOpen_ball)
      (fun y _ ↦ mem_iUnion.mpr ⟨y, mem_extChartAt_source y, Metric.mem_ball_self (hr_pos y)⟩)
    have hcover (y : M) : ∃ i : pts, y ∈ (extChartAt I (i : M)).source ∧
        closedBall (extChartAt I (i : M) (i : M)) (r i) ∈ 𝓝 (extChartAt I (i : M) y) :=
      let ⟨x₀, hx₀, hy⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
      ⟨⟨x₀, hx₀⟩, hy.1, Filter.mem_of_superset (isOpen_ball.mem_nhds hy.2) ball_subset_closedBall⟩
    let B (k : ℕ) (ε : ℝ) : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :=
      {g' | ∀ x₀ ∈ pts, ∀ j ≤ k, ∀ z ∈ closedBall (extChartAt I x₀ x₀) (r x₀),
        ‖iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g x₀) z‖ < ε}
    let l : Filter (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :=
      ⨅ (k : ℕ) (ε : {ε : ℝ // 0 < ε}), 𝓟 (B k ε.1)
    have hl_le : l ≤ 𝓝 g :=
      (ContMDiffRiemannianMetric.tendsto_chartCk_iff_of_forall_mem_nhds (I := I) (M := M) ⊤
        (c := fun i : pts ↦ (i : M))
        (K := fun i : pts ↦ closedBall (extChartAt I (i : M) (i : M)) (r i))
        (fun _ ↦ isCompact_closedBall _ _) (fun i ↦ hr_sub i) hcover
        (l := l) (g := id) (g₀ := g)).mpr fun i m _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
          Filter.mem_iInf_of_mem m (Filter.mem_iInf_of_mem ⟨ε, hε⟩ fun g' hg' z hz ↦ by
            have h1 := hg' i i.2 m le_rfl z hz
            rw [iteratedFDeriv_coordMetricRepr_sub g' g i m (hr_sub i hz)] at h1
            rwa [dist_eq_norm, norm_sub_rev])
    have hdir : Directed (· ≥ ·) fun (p : ℕ × {ε : ℝ // 0 < ε}) ↦ 𝓟 (B p.1 p.2.1) :=
      fun ⟨k₁, ε₁, hε₁⟩ ⟨k₂, ε₂, hε₂⟩ ↦ ⟨⟨max k₁ k₂, ⟨min ε₁ ε₂, lt_min hε₁ hε₂⟩⟩,
        Filter.principal_mono.mpr fun _ h x hx j hj z hz ↦
          (h x hx j (hj.trans (le_max_left _ _)) z hz).trans_le (min_le_left _ _),
        Filter.principal_mono.mpr fun _ h x hx j hj z hz ↦
          (h x hx j (hj.trans (le_max_right _ _)) z hz).trans_le (min_le_right _ _)⟩
    have hmem : U ∈ ⨅ p : ℕ × {ε : ℝ // 0 < ε}, 𝓟 (B p.1 p.2.1) := by
      simpa only [l, iInf_prod] using hl_le (hU.mem_nhds hg)
    obtain ⟨⟨k, ε, hε⟩, hsub⟩ := (Filter.mem_iInf_of_directed hdir U).mp hmem
    exact ⟨k, pts, r, ε, hε, fun x₀ _ ↦ ⟨hr_pos x₀, hr_sub x₀⟩, fun g' hg' ↦ hsub hg'⟩

/-- On a compact boundaryless finite-dimensional smooth manifold, `IsCInfDenseMetricSet` coincides
exactly with density in TauCeti's canonical `chartCInftyTopology`. -/
theorem isCInfDenseMetricSet_iff_dense_chartCInfty [FiniteDimensional ℝ E] [I.Boundaryless]
    [CompactSpace M] (D : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))) :
    IsCInfDenseMetricSet D ↔
      @Dense _ (ContMDiffRiemannianMetric.chartCInftyTopology (I := I) (M := M)) D := by
  let _ := ContMDiffRiemannianMetric.chartCInftyTopology (I := I) (M := M)
  rw [dense_iff_inter_open]; refine ⟨fun hD U hU ⟨g, hg⟩ ↦ ?_, fun hD g k pts r ε hε hb ↦ ?_⟩
  · obtain ⟨k, pts, r, ε, hε, hb, hsub⟩ :=
      (isCInfOpenMetricSet_iff_isOpen_chartCInfty U).mpr hU g hg
    obtain ⟨g', hg'D, hg'ball⟩ := hD g k pts r ε hε hb; exact ⟨g', hsub g' hg'ball, hg'D⟩
  · let B : Set (ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :=
      {g' | ∀ x₀ ∈ pts, ∀ j ≤ k, ∀ z ∈ closedBall (extChartAt I x₀ x₀) (r x₀),
        ‖iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g x₀) z‖ < ε}
    have hB_open : IsOpen B := (isCInfOpenMetricSet_iff_isOpen_chartCInfty B).mp fun g₁ hg₁ ↦ by
      by_cases hpts : pts.Nonempty
      · choose M' hM'_lt hM'_le using fun p : {x // x ∈ pts} × Fin (k + 1) ↦ show ∃ M' < ε,
            ∀ z ∈ closedBall (extChartAt I p.1.1 p.1.1) (r p.1.1),
              ‖iteratedFDeriv ℝ p.2.val (coordMetricRepr g₁ p.1.1 -
                coordMetricRepr g p.1.1) z‖ ≤ M' by
          have hcd : ContDiffOn ℝ ∞ (g₁.toNondegenerateMetric.chartMetric p.1.1 -
              g.toNondegenerateMetric.chartMetric p.1.1) (extChartAt I p.1.1).target :=
            (g₁.toNondegenerateMetric.contDiffOn_chartMetric p.1.1).sub
              (g.toNondegenerateMetric.contDiffOn_chartMetric p.1.1)
          have hcont : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ p.2.val (coordMetricRepr g₁ p.1.1 -
              coordMetricRepr g p.1.1) z‖) (closedBall (extChartAt I p.1.1 p.1.1) (r p.1.1)) :=
            (((hcd.continuousOn_iteratedFDerivWithin (m := p.2.val) (by simp)
              (isOpen_extChartAt_target p.1.1).uniqueDiffOn).mono (hb p.1.1 p.1.2).2).norm).congr
              fun z hz ↦ by
                have hz' := (hb p.1.1 p.1.2).2 hz
                have ho := (isOpen_extChartAt_target (I := I) p.1.1).mem_nhds hz'; dsimp only
                rw [iteratedFDerivWithin_of_isOpen p.2.val (isOpen_extChartAt_target p.1.1) hz',
                  iteratedFDeriv_sub_apply
                    (((g₁.toNondegenerateMetric.contDiffOn_chartMetric p.1.1).contDiffAt ho).of_le
                      (by simp))
                    (((g.toNondegenerateMetric.contDiffOn_chartMetric p.1.1).contDiffAt ho).of_le
                      (by simp)),
                  iteratedFDeriv_coordMetricRepr_sub g₁ g p.1.1 p.2.val hz']
          obtain ⟨z₀, hz₀, hm⟩ := (isCompact_closedBall (extChartAt I p.1.1 p.1.1)
            (r p.1.1)).exists_isMaxOn
            ⟨extChartAt I p.1.1 p.1.1, mem_closedBall_self (hb p.1.1 p.1.2).1.le⟩ hcont
          exact ⟨_, hg₁ p.1.1 p.1.2 p.2.val (Nat.le_of_lt_succ p.2.2) z₀ hz₀, fun z hz ↦ hm hz⟩
        obtain ⟨x₀, hx₀⟩ := hpts
        let S : Finset ℝ := Finset.univ.image fun p ↦ ε - M' p
        have hS_ne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _
          (Finset.mem_univ (⟨x₀, hx₀⟩, ⟨0, Nat.zero_lt_succ k⟩))⟩
        refine ⟨k, pts, r, S.min' hS_ne, (Finset.lt_min'_iff S hS_ne).mpr fun _ hmem ↦ ?_, hb,
          fun g' hg' x₀ hx₀ j hj z hz ↦ ?_⟩
        · rcases Finset.mem_image.mp hmem with ⟨p, _, rfl⟩; exact sub_pos.mpr (hM'_lt p)
        · have hz' := (hb x₀ hx₀).2 hz
          have htri : iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g x₀) z =
              iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g₁ x₀) z +
              iteratedFDeriv ℝ j (coordMetricRepr g₁ x₀ - coordMetricRepr g x₀) z := by
            rw [iteratedFDeriv_coordMetricRepr_sub g' g x₀ j hz',
              iteratedFDeriv_coordMetricRepr_sub g' g₁ x₀ j hz',
              iteratedFDeriv_coordMetricRepr_sub g₁ g x₀ j hz', sub_add_sub_cancel]
          have h1 := (hg' x₀ hx₀ j hj z hz).trans_le (Finset.min'_le S _
            (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨x₀, hx₀⟩, ⟨j, Nat.lt_succ_of_le hj⟩))))
          have h2 := hM'_le (⟨x₀, hx₀⟩, ⟨j, Nat.lt_succ_of_le hj⟩) z hz
          rw [htri]; linarith [norm_add_le
            (iteratedFDeriv ℝ j (coordMetricRepr g' x₀ - coordMetricRepr g₁ x₀) z)
            (iteratedFDeriv ℝ j (coordMetricRepr g₁ x₀ - coordMetricRepr g x₀) z)]
      · rw [Finset.not_nonempty_iff_eq_empty] at hpts
        exact ⟨0, ∅, fun _ ↦ 1, 1, zero_lt_one, by simp, fun _ _ x₀ hx₀ ↦
          absurd (hpts ▸ hx₀) (Finset.notMem_empty _)⟩
    obtain ⟨g', hg'B, hg'D⟩ := hD B hB_open ⟨g, fun _ _ _ _ _ _ ↦ by simp [hε]⟩
    exact ⟨g', hg'D, hg'B⟩
end ChartCInftyEquiv

/-- Smooth two-sidedness of `S ⊆ M` for `g`: a smooth unit normal vector field on an open
neighborhood of `S` that is `g`-orthogonal to every smooth curve in `S`. -/
def IsTwoSidedHypersurface
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (S : Set M) : Prop :=
  S.Nonempty ∧ ∃ (O : Set M) (ν : ∀ x : M, TangentSpace I x), IsOpen O ∧ S ⊆ O ∧
    ContMDiffOn I I.tangent ∞ (fun x ↦ (⟨x, ν x⟩ : TangentBundle I M)) O ∧
    (∀ x ∈ S, g.inner x (ν x) (ν x) = 1) ∧
    ∀ x ∈ S, ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → range γ ⊆ S → γ 0 = x →
      g.inner x (ν x) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = 0
@[grind =] theorem isTwoSidedHypersurface_iff
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {S : Set M} :
    IsTwoSidedHypersurface g S ↔
      S.Nonempty ∧ ∃ (O : Set M) (ν : ∀ x : M, TangentSpace I x), IsOpen O ∧ S ⊆ O ∧
        ContMDiffOn I I.tangent ∞ (fun x ↦ (⟨x, ν x⟩ : TangentBundle I M)) O ∧
        (∀ x ∈ S, g.inner x (ν x) (ν x) = 1) ∧
        ∀ x ∈ S, ∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → range γ ⊆ S → γ 0 = x →
          g.inner x (ν x) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = 0 := Iff.rfl
end WhitneyTopology

/-- Sharpness witness: `∅` is not $C^\infty$-dense on `EuclideanSpace ℝ (Fin n)`. -/
theorem not_isCInfDenseMetricSet_empty_euclidean (n : ℕ) : ¬ IsCInfDenseMetricSet
    (∅ : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x))) := fun h ↦
  notMem_empty _ (h.nonempty_of_metric
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top)).choose_spec
/-- Sharpness witness: `∅` is not $C^\infty$-generic on `EuclideanSpace ℝ (Fin n)`. -/
theorem not_isCInfGenericMetricSet_empty_euclidean (n : ℕ) : ¬ IsCInfGenericMetricSet
    (∅ : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x))) :=
  fun h ↦ not_isCInfDenseMetricSet_empty_euclidean n h.isCInfDenseMetricSet
/-- Sharpness witness: the singleton of the flat Euclidean metric is not $C^\infty$-open on
`EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
theorem not_isCInfOpenMetricSet_singleton_euclidean {n : ℕ} (hn : 1 ≤ n) : ¬ IsCInfOpenMetricSet
    ({(riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top} :
      Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x))) := fun hopen ↦ by
  let g₀ := (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top
  obtain ⟨k, pts, r, ε, hε, _, hball⟩ := hopen g₀ (mem_singleton _)
  let B₀ := coordMetricRepr g₀ 0 0; let c : ℝ := 1 + ε / (2 * (‖B₀‖ + 1))
  have hc : 1 < c := by linarith [div_pos hε (by positivity : 0 < 2 * (‖B₀‖ + 1))]
  let g₁ := g₀.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ zero_lt_one.trans hc)
  have hdiff (x₀) : coordMetricRepr g₁ x₀ - coordMetricRepr g₀ x₀ = fun _ ↦ (c - 1) • B₀ := by
    ext z v w
    have hL (a b u : EuclideanSpace ℝ (Fin n)) : (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n)) a).symmL ℝ b u = (u : TangentSpace (𝓡 n) b) := by
      rw [TangentBundle.symmL_trivializationAt (by simp)]; simp; rfl
    simp only [Pi.sub_apply, sub_apply, smul_apply, smul_eq_mul, coordMetricRepr, B₀, g₁, g₀,
      rescale_inner, ofLE_inner, coe_comp, comp_apply, precomp_apply]
    rw [hL, hL, hL, hL]; change c * inner ℝ v w - inner ℝ v w = (c - 1) * inner ℝ v w; ring
  have hmem := hball g₁ fun x₀ _ j _ z _ ↦ by
    rw [hdiff x₀]; rcases eq_or_ne j 0 with rfl | hj
    · rw [iteratedFDeriv_zero_eq_comp]; simp only [comp_apply, LinearIsometryEquiv.norm_map,
        norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hc)]
      have : (c - 1) * ‖B₀‖ ≤ ε / 2 := by dsimp only [c]; rw [add_sub_cancel_left,
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [norm_nonneg B₀]
      linarith
    · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]; exact hε
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  let v₀ : TangentSpace (𝓡 n) (0 : EuclideanSpace ℝ (Fin n)) := e₀
  have hpos := g₀.pos 0 v₀ fun h0 ↦ by
    have hn1 : ‖e₀‖ = 1 := by simp [e₀]
    rw [show e₀ = 0 from h0, norm_zero] at hn1; norm_num at hn1
  have hval := congrArg (fun m ↦ m.inner 0 v₀ v₀) (mem_singleton_iff.mp hmem)
  dsimp only [g₁] at hval; rw [rescale_inner] at hval; nlinarith

/-! ### 2. Riemannian Hausdorff area, bumpiness, Morse index, and Almgren–Pitts $p$-widths -/

section AreaBumpyWidth
open TauCeti.WithMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section ImmersionVol
variable (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
/-- Total Riemannian volume of a compact smooth `k`-manifold `X` under the pullback metric
`h^* g` (or `0` if `h : X → M` is not a smooth immersion). -/
def immersionVolume (k : ℕ) {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) X] [IsManifold (𝓡 k) ∞ X] (h : X → M) : ℝ := by
  classical
  exact if hh : ContMDiff (𝓡 k) I ∞ h ∧ ∀ x, Injective (mfderiv (𝓡 k) I h x) then
    riemannianTotalVolume (𝓡 k)
      (WithMetric (g.pullback (I := 𝓡 k) (J := I) h (by simpa using hh.1) hh.2))
  else 0
theorem immersionVolume_def (k : ℕ) {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) X] [IsManifold (𝓡 k) ∞ X] (h : X → M) :
    immersionVolume g k h = by
      classical
      exact if hh : ContMDiff (𝓡 k) I ∞ h ∧ ∀ x, Injective (mfderiv (𝓡 k) I h x) then
        riemannianTotalVolume (𝓡 k)
          (WithMetric (g.pullback (I := 𝓡 k) (J := I) h (by simpa using hh.1) hh.2))
      else 0 := by rfl
/-- Evaluation of `immersionVolume` on a smooth immersion `h : X → M`. -/
theorem immersionVolume_of_contMDiff_injective (k : ℕ) {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin k)) X] [IsManifold (𝓡 k) ∞ X]
    {h : X → M} (hs : ContMDiff (𝓡 k) I ∞ h) (hi : ∀ x, Injective (mfderiv (𝓡 k) I h x)) :
    immersionVolume g k h = riemannianTotalVolume (𝓡 k)
      (WithMetric (g.pullback (I := 𝓡 k) (J := I) h (by simpa using hs) hi)) := by
  unfold immersionVolume; exact dite_eq_left ⟨hs, hi⟩
/-- Pullback volume of a smooth immersion is nonnegative. -/
theorem immersionVolume_nonneg (k : ℕ) {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) X] [IsManifold (𝓡 k) ∞ X] (h : X → M) :
    0 ≤ immersionVolume g k h := by
  unfold immersionVolume; split_ifs; exacts [riemannianTotalVolume_nonneg, le_rfl]
/-- Pullback volume of a nonempty compact smooth immersion is strictly positive. -/
theorem immersionVolume_pos (k : ℕ) {X : Type u} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) X] [IsManifold (𝓡 k) ∞ X] {h : X → M}
    (hs : ContMDiff (𝓡 k) I ∞ h) (hi : ∀ x, Injective (mfderiv (𝓡 k) I h x)) :
    0 < immersionVolume g k h := by
  rw [immersionVolume_of_contMDiff_injective g k hs hi]
  let _ : Nonempty (WithMetric (g.pullback (I := 𝓡 k) (J := I) h (by simpa using hs) hi)) :=
    ⟨toWithMetric _ (Classical.arbitrary X)⟩
  exact riemannianTotalVolume_pos
end ImmersionVol

variable [FiniteDimensional ℝ E]

section MetricDefs
variable [T3Space M] [PreconnectedSpace M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

private abbrev withMetricMetricSpace : MetricSpace (WithMetric g) :=
  let _ : T3Space (WithMetric g) := (homeomorph g).symm.t3Space
  let _ : PreconnectedSpace (WithMetric g) :=
    ⟨(homeomorph g).symm.surjective.range_eq ▸ isPreconnected_range (homeomorph g).symm.continuous⟩
  MetricSpace.ofRiemannianMetric I (WithMetric g)

/-- The Euclidean-normalized `d`-dimensional Riemannian Hausdorff measure
$\mathcal{H}^d_g = (\omega_d / 2^d)\,\mu_H[d]$ on `WithMetric g`. -/
def riemannianHausdorffMeasure (d : ℝ) : Measure (WithMetric g) :=
  let _ : MetricSpace (WithMetric g) := withMetricMetricSpace g
  ENNReal.ofReal (Real.pi ^ (d / 2) / (Real.Gamma (d / 2 + 1) * (2 : ℝ) ^ d)) •
    Measure.hausdorffMeasure d
theorem riemannianHausdorffMeasure_def (d : ℝ) : riemannianHausdorffMeasure g d =
    let _ : T3Space (WithMetric g) := (homeomorph g).symm.t3Space
    let _ : PreconnectedSpace (WithMetric g) := ⟨(homeomorph g).symm.surjective.range_eq ▸
      isPreconnected_range (homeomorph g).symm.continuous⟩
    let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric I (WithMetric g)
    ENNReal.ofReal (Real.pi ^ (d / 2) / (Real.Gamma (d / 2 + 1) * (2 : ℝ) ^ d)) •
      Measure.hausdorffMeasure d := by rfl

/-- At integer dimension `k : ℕ`, `riemannianHausdorffMeasure g k` coincides with Mathlib's
Euclidean Hausdorff measure `μHE[k]`. -/
theorem riemannianHausdorffMeasure_natCast (k : ℕ) : riemannianHausdorffMeasure g (k : ℝ) =
    let _ : T3Space (WithMetric g) := (homeomorph g).symm.t3Space
    let _ : PreconnectedSpace (WithMetric g) := ⟨(homeomorph g).symm.surjective.range_eq ▸
      isPreconnected_range (homeomorph g).symm.continuous⟩
    let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric I (WithMetric g)
    Measure.euclideanHausdorffMeasure k := by
  let _ : MetricSpace (WithMetric g) := withMetricMetricSpace g
  rw [riemannianHausdorffMeasure_def, TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure]
  dsimp only; congr 1; rcases eq_or_ne k 0 with rfl | hk
  · have hb : ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = {0} :=
      Set.ext fun x ↦ by simp [Subsingleton.elim x 0]
    rw [hb, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
    norm_num [Real.Gamma_one]
  · have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hk)
    have hsqrt : √Real.pi ^ k = Real.pi ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; ring_nf
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, hsqrt,
      Real.rpow_natCast, ← div_div, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- The codimension-one Riemannian area $\mathcal{H}^{n-1}_g(S)$ of `S : Set M`. -/
def riemannianArea (S : Set M) : ℝ :=
  (riemannianHausdorffMeasure g ((Module.finrank ℝ E : ℝ) - 1) (toWithMetric g '' S)).toReal
theorem riemannianArea_def (S : Set M) : riemannianArea g S =
    (riemannianHausdorffMeasure g ((Module.finrank ℝ E : ℝ) - 1)
      (toWithMetric g '' S)).toReal := by rfl
/-- Codimension-one Riemannian area is nonnegative. -/
theorem riemannianArea_nonneg (S : Set M) : 0 ≤ riemannianArea g S := ENNReal.toReal_nonneg
@[simp] theorem riemannianArea_empty : riemannianArea g ∅ = 0 := by
  simp [riemannianArea, riemannianHausdorffMeasure]

/-- **White's $C^\infty$-bumpiness**: no closed smoothly embedded minimal hypersurface `S ⊆ M`
admits a smooth ambient isotopy in the second-variation nullspace of `riemannianArea`, and no
closed smoothly immersed minimal hypersurface `f : X → WithMetric g` (including finite covers,
orientable double covers of one-sided hypersurfaces, and self-intersecting immersions) admits a
smooth variation in the second-variation nullspace of the pullback volume `immersionVolume` with
nonvanishing normal velocity. -/
def IsBumpyRiemannianMetric : Prop :=
  (∀ S : Set M, IsClosedMinimalSubmanifold I (WithMetric g) (Module.finrank ℝ E - 1)
      (toWithMetric g '' S) →
    ∀ Φ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry Φ) →
      (∀ x, Φ 0 x = x) → (∀ t, Bijective (Φ t)) →
      (∀ Ψ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry Ψ) →
        (∀ x, Ψ 0 x = x) → (∀ s, Bijective (Ψ s)) →
        deriv (fun t ↦ deriv (fun s ↦ riemannianArea g (Ψ s '' (Φ t '' S))) 0) 0 = 0) →
      ∀ x ∈ S, ∀ ν : TangentSpace I x,
        (∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → range γ ⊆ S → γ 0 = x →
          g.inner x ν (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = 0) →
        g.inner x ν (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ Φ t x) 0 (1 : ℝ)) = 0) ∧
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) X]
    [IsManifold (𝓡 (Module.finrank ℝ E - 1)) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (Module.finrank ℝ E - 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (Module.finrank ℝ E - 1)) ∞
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))
      (fun x : X ↦ TangentSpace (𝓡 (Module.finrank ℝ E - 1)) x)] (f : X → WithMetric g),
    IsIsometricImmersion (𝓡 (Module.finrank ℝ E - 1)) I ∞ f →
    (∀ x : X, immersionMeanCurvature (𝓡 (Module.finrank ℝ E - 1)) I f x = 0) →
    ∀ Φ : ℝ → X → M, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (Module.finrank ℝ E - 1))) I ∞ (uncurry Φ) →
      (∀ x : X, Φ 0 x = (f x).ofWithMetric) →
      (∀ G : ℝ → ℝ → X → M, ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod
          (𝓡 (Module.finrank ℝ E - 1))) I ∞ (fun p : (ℝ × ℝ) × X ↦ G p.1.1 p.1.2 p.2) →
        (∀ t x, G t 0 x = Φ t x) → deriv (fun t ↦ deriv (fun s ↦
          immersionVolume g (Module.finrank ℝ E - 1) (G t s)) 0) 0 = 0) →
      ∀ x : X, ∀ ν : TangentSpace I (f x).ofWithMetric,
        (∀ w : TangentSpace (𝓡 (Module.finrank ℝ E - 1)) x, g.inner (f x).ofWithMetric ν
          (mfderiv (𝓡 (Module.finrank ℝ E - 1)) I (ofWithMetric ∘ f) x w) = 0) →
        g.inner (f x).ofWithMetric ν (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ Φ t x) 0 (1 : ℝ)) = 0
@[grind =] theorem isBumpyRiemannianMetric_iff :
    IsBumpyRiemannianMetric g ↔
      (∀ S : Set M, IsClosedMinimalSubmanifold I (WithMetric g) (Module.finrank ℝ E - 1)
          (toWithMetric g '' S) →
        ∀ Φ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry Φ) →
          (∀ x, Φ 0 x = x) → (∀ t, Bijective (Φ t)) →
          (∀ Ψ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (uncurry Ψ) →
            (∀ x, Ψ 0 x = x) → (∀ s, Bijective (Ψ s)) →
            deriv (fun t ↦ deriv (fun s ↦ riemannianArea g (Ψ s '' (Φ t '' S))) 0) 0 = 0) →
          ∀ x ∈ S, ∀ ν : TangentSpace I x,
            (∀ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ → range γ ⊆ S → γ 0 = x →
              g.inner x ν (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = 0) →
            g.inner x ν (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ Φ t x) 0 (1 : ℝ)) = 0) ∧
      ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
        [ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) X]
        [IsManifold (𝓡 (Module.finrank ℝ E - 1)) ∞ X]
        [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 (Module.finrank ℝ E - 1)) x)]
        [IsContMDiffRiemannianBundle (𝓡 (Module.finrank ℝ E - 1)) ∞
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))
          (fun x : X ↦ TangentSpace (𝓡 (Module.finrank ℝ E - 1)) x)] (f : X → WithMetric g),
        IsIsometricImmersion (𝓡 (Module.finrank ℝ E - 1)) I ∞ f →
        (∀ x : X, immersionMeanCurvature (𝓡 (Module.finrank ℝ E - 1)) I f x = 0) →
        ∀ Φ : ℝ → X → M, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (Module.finrank ℝ E - 1))) I ∞ (uncurry Φ) →
          (∀ x : X, Φ 0 x = (f x).ofWithMetric) →
          (∀ G : ℝ → ℝ → X → M, ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod
              (𝓡 (Module.finrank ℝ E - 1))) I ∞ (fun p : (ℝ × ℝ) × X ↦ G p.1.1 p.1.2 p.2) →
            (∀ t x, G t 0 x = Φ t x) → deriv (fun t ↦ deriv (fun s ↦
              immersionVolume g (Module.finrank ℝ E - 1) (G t s)) 0) 0 = 0) →
          ∀ x : X, ∀ ν : TangentSpace I (f x).ofWithMetric,
            (∀ w : TangentSpace (𝓡 (Module.finrank ℝ E - 1)) x, g.inner (f x).ofWithMetric ν
              (mfderiv (𝓡 (Module.finrank ℝ E - 1)) I (ofWithMetric ∘ f) x w) = 0) →
            g.inner (f x).ofWithMetric ν (mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ Φ t x) 0 (1 : ℝ)) = 0 :=
  Iff.rfl

/-- **Morse index** of a minimal hypersurface `S ⊆ M` for `g`: maximal dimension of a smooth
area-stationary ambient deformation family on which the second variation of `riemannianArea g` is
negative definite. -/
def minimalHypersurfaceMorseIndex (S : Set M) : ℕ :=
  sSup {d : ℕ | ∃ F : (Fin d → ℝ) → M → M, ContMDiff (𝓘(ℝ, Fin d → ℝ).prod I) I ∞ (uncurry F) ∧
    (∀ x, F 0 x = x) ∧
    (∀ v : Fin d → ℝ, HasDerivAt (fun s : ℝ ↦ riemannianArea g (F (s • v) '' S)) 0 0) ∧
    ∀ v : Fin d → ℝ, v ≠ 0 →
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ riemannianArea g (F (s • v) '' S)) t) 0 < 0}
theorem minimalHypersurfaceMorseIndex_def (S : Set M) : minimalHypersurfaceMorseIndex g S =
    sSup {d : ℕ | ∃ F : (Fin d → ℝ) → M → M, ContMDiff (𝓘(ℝ, Fin d → ℝ).prod I) I ∞ (uncurry F) ∧
      (∀ x, F 0 x = x) ∧
      (∀ v : Fin d → ℝ, HasDerivAt (fun s : ℝ ↦ riemannianArea g (F (s • v) '' S)) 0 0) ∧
      ∀ v : Fin d → ℝ, v ≠ 0 →
        deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ riemannianArea g (F (s • v) '' S)) t) 0 < 0} := by rfl
@[simp] theorem minimalHypersurfaceMorseIndex_empty : minimalHypersurfaceMorseIndex g ∅ = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le' fun d ⟨_, _, _, _, hneg⟩ ↦ by_contra fun h0 ↦ ?_)
  have hlt := hneg (fun i : Fin d ↦ if i.val = 0 then (1 : ℝ) else 0) fun h ↦ by
    simpa using congrFun h ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  simp at hlt

/-- Open Riemannian ball of radius `r` centered at `q : M` for `g`. -/
def riemannianBall (q : M) (r : ℝ) : Set M :=
  let _ : MetricSpace (WithMetric g) := withMetricMetricSpace g
  ofWithMetric '' Metric.ball (toWithMetric g q) r
theorem riemannianBall_def (q : M) (r : ℝ) : riemannianBall g q r =
    let _ : T3Space (WithMetric g) := (homeomorph g).symm.t3Space
    let _ : PreconnectedSpace (WithMetric g) := ⟨(homeomorph g).symm.surjective.range_eq ▸
      isPreconnected_range (homeomorph g).symm.continuous⟩
    let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric I (WithMetric g)
    ofWithMetric '' Metric.ball (toWithMetric g q) r := by rfl

/-- Measure-theoretic essential boundary $\partial^e \Omega \subseteq M$ of `Ω` with respect to
the Riemannian volume measure `riemannianVolume I (WithMetric g)`. -/
def essentialFrontier [LindelofSpace M] (Ω : Set M) : Set M :=
  let _ : MetricSpace (WithMetric g) := withMetricMetricSpace g
  ofWithMetric '' TauCeti.essentialBoundary (riemannianVolume I (WithMetric g))
    (toWithMetric g '' Ω)
theorem essentialFrontier_def [LindelofSpace M] (Ω : Set M) : essentialFrontier g Ω =
    let _ : T3Space (WithMetric g) := (homeomorph g).symm.t3Space
    let _ : PreconnectedSpace (WithMetric g) := ⟨(homeomorph g).symm.surjective.range_eq ▸
      isPreconnected_range (homeomorph g).symm.continuous⟩
    let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric I (WithMetric g)
    ofWithMetric '' TauCeti.essentialBoundary (riemannianVolume I (WithMetric g))
      (toWithMetric g '' Ω) := by rfl

/-- Mod-$2$ flat codimension-one boundary cycle ($S \in \mathcal{B}_{n-1}(M; \mathbb{Z}_2) =
\mathcal{Z}_{n-1}(M, 0; \mathbb{Z}_2)$) directly on `Set M` for `g`: `S` agrees up to an
$\mathcal{H}^{n-1}$-null set with the essential boundary $\partial^e \Omega$ of a Borel
measurable finite-perimeter region $\Omega \subseteq M$. -/
def IsModTwoFlatCycle [LindelofSpace M] (S : Set M) : Prop :=
  MeasurableSet (toWithMetric g '' S) ∧
    (∃ Ω : Set M, MeasurableSet (toWithMetric g '' Ω) ∧
      riemannianHausdorffMeasure g ((Module.finrank ℝ E : ℝ) - 1)
        (toWithMetric g '' symmDiff S (essentialFrontier g Ω)) = 0) ∧
    riemannianHausdorffMeasure g ((Module.finrank ℝ E : ℝ) - 1) (toWithMetric g '' S) < ⊤
@[grind =] theorem isModTwoFlatCycle_iff [LindelofSpace M] {S : Set M} :
    IsModTwoFlatCycle g S ↔ MeasurableSet (toWithMetric g '' S) ∧
      (∃ Ω : Set M, MeasurableSet (toWithMetric g '' Ω) ∧
        riemannianHausdorffMeasure g ((Module.finrank ℝ E : ℝ) - 1)
          (toWithMetric g '' symmDiff S (essentialFrontier g Ω)) = 0) ∧
      riemannianHausdorffMeasure g ((Module.finrank ℝ E : ℝ) - 1) (toWithMetric g '' S) < ⊤ :=
  Iff.rfl

/-- Mod-$2$ flat pseudometric $\mathcal{F}_g(S, T)$ directly on `Set M`, infimizing over Borel
measurable finite-perimeter regions $\Omega \subseteq M$ via their essential boundary
$\partial^e \Omega$. -/
def modTwoFlatDist [LindelofSpace M] (S T : Set M) : ℝ :=
  sInf {r : ℝ | ∃ Ω : Set M, MeasurableSet (toWithMetric g '' Ω) ∧
    riemannianVolume I (WithMetric g) (toWithMetric g '' Ω) < ⊤ ∧
    riemannianHausdorffMeasure g ((Module.finrank ℝ E : ℝ) - 1)
      (toWithMetric g '' essentialFrontier g Ω) < ⊤ ∧
    r = riemannianArea g (symmDiff (symmDiff S T) (essentialFrontier g Ω)) +
      (riemannianVolume I (WithMetric g)).real (toWithMetric g '' Ω)}
theorem modTwoFlatDist_def [LindelofSpace M] (S T : Set M) : modTwoFlatDist g S T =
    sInf {r : ℝ | ∃ Ω : Set M, MeasurableSet (toWithMetric g '' Ω) ∧
      riemannianVolume I (WithMetric g) (toWithMetric g '' Ω) < ⊤ ∧
      riemannianHausdorffMeasure g ((Module.finrank ℝ E : ℝ) - 1)
        (toWithMetric g '' essentialFrontier g Ω) < ⊤ ∧
      r = riemannianArea g (symmDiff (symmDiff S T) (essentialFrontier g Ω)) +
        (riemannianVolume I (WithMetric g)).real (toWithMetric g '' Ω)} := by rfl

/-- Geometric realization of a finite cubical subcomplex in $[0, 1]^m$. -/
def cubicalSubcomplex {m : ℕ} (cells : Finset (Fin m → Fin 3)) : Set (Fin m → ℝ) :=
  ⋃ c ∈ cells, {x | ∀ i : Fin m, match (c i).val with
    | 0 => x i = 0 | 1 => x i = 1 | _ => x i ∈ Icc 0 1}
theorem cubicalSubcomplex_def {m : ℕ} (cells : Finset (Fin m → Fin 3)) : cubicalSubcomplex cells =
    ⋃ c ∈ cells, {x : Fin m → ℝ | ∀ i : Fin m, match (c i).val with
      | 0 => x i = 0 | 1 => x i = 1 | _ => x i ∈ Icc 0 1} := by rfl

/-- Canonical edge `[0, 1] → StdSimplex ℝ (Fin (p + 1))` connecting vertex `a` to vertex `b`. -/
def simplexEdge {p : ℕ} (a b : Fin (p + 1)) (t : unitInterval) : StdSimplex ℝ (Fin (p + 1)) :=
  StdSimplex.duple a b (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1)
theorem simplexEdge_def {p : ℕ} (a b : Fin (p + 1)) (t : unitInterval) : simplexEdge a b t =
    StdSimplex.duple a b (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 t.1) := by rfl

/-- Admissibility of a $p$-sweepout `Φ : (Fin m → ℝ) → Set M` with respect to `g`. -/
def IsAdmissibleSweepoutAt [LindelofSpace M]
    (p m : ℕ) (cells : Finset (Fin m → Fin 3)) (Φ : (Fin m → ℝ) → Set M) : Prop :=
  0 < (riemannianVolume I (WithMetric g)).real univ ∧ riemannianVolume I (WithMetric g) univ < ⊤ ∧
    (∀ x ∈ cubicalSubcomplex cells, IsModTwoFlatCycle g (Φ x)) ∧ (∀ x ∈ cubicalSubcomplex cells,
      ∀ ε > 0, ∃ U ∈ 𝓝 x, ∀ y ∈ cubicalSubcomplex cells ∩ U, modTwoFlatDist g (Φ y) (Φ x) < ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ r, 0 < r → r < δ → ∀ x ∈ cubicalSubcomplex cells, ∀ q : M,
      riemannianArea g (Φ x ∩ riemannianBall g q r) < ε) ∧ ∃ (lam : (unitInterval → Set M) → ZMod 2)
      (z : Finset C(StdSimplex ℝ (Fin (p + 1)), Fin m → ℝ)), lam (fun _ ↦ ∅) = 0 ∧
      (∀ τ : StdSimplex ℝ (Fin 3) → Set M, (∀ w, IsModTwoFlatCycle g (τ w)) →
        (∀ w, ∀ ε > 0, ∃ U ∈ 𝓝 w, ∀ w' ∈ U, modTwoFlatDist g (τ w') (τ w) < ε) →
        lam (fun t ↦ τ (simplexEdge 1 2 t)) - lam (fun t ↦ τ (simplexEdge 0 2 t)) +
          lam (fun t ↦ τ (simplexEdge 0 1 t)) = 0) ∧
      (∀ Ω : unitInterval → Set M, Ω 0 = ∅ → Ω 1 = univ → (∀ t, MeasurableSet
        (toWithMetric g '' Ω t) ∧ IsModTwoFlatCycle g (essentialFrontier g (Ω t))) →
        (∀ t, ∀ ε > 0, ∃ U ∈ 𝓝 t, ∀ s ∈ U, (riemannianVolume I (WithMetric g)).real
          (toWithMetric g '' symmDiff (Ω s) (Ω t)) < ε) →
        lam (fun t ↦ essentialFrontier g (Ω t)) = 1) ∧ (∀ σ ∈ z, range σ ⊆ cubicalSubcomplex cells)
      ∧ (∀ (q : ℕ) (hpq : p = q + 1) (τ : C(StdSimplex ℝ (Fin (q + 1)), Fin m → ℝ)),
        (by classical exact ∑ σ ∈ z, ∑ i : Fin (q + 2), if (fun x ↦ σ (StdSimplex.map
            (fun k : Fin (q + 1) ↦ (i.succAbove k).cast (congrArg (· + 1) hpq.symm)) x)) =
            (τ : StdSimplex ℝ (Fin (q + 1)) → Fin m → ℝ) then (1 : ZMod 2) else (0 : ZMod 2)) =
          (0 : ZMod 2)) ∧
      (∑ σ ∈ z, ∏ j : Fin p, lam (fun t ↦ Φ (σ (simplexEdge j.castSucc j.succ t)))) ≠ 0
@[grind =] theorem isAdmissibleSweepoutAt_iff [LindelofSpace M]
    {p m : ℕ} {cells : Finset (Fin m → Fin 3)} {Φ : (Fin m → ℝ) → Set M} :
    IsAdmissibleSweepoutAt g p m cells Φ ↔ 0 < (riemannianVolume I (WithMetric g)).real univ ∧
      riemannianVolume I (WithMetric g) univ < ⊤ ∧ (∀ x ∈ cubicalSubcomplex cells,
        IsModTwoFlatCycle g (Φ x)) ∧ (∀ x ∈ cubicalSubcomplex cells, ∀ ε > 0, ∃ U ∈ 𝓝 x,
        ∀ y ∈ cubicalSubcomplex cells ∩ U, modTwoFlatDist g (Φ y) (Φ x) < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ r, 0 < r → r < δ → ∀ x ∈ cubicalSubcomplex cells, ∀ q : M,
        riemannianArea g (Φ x ∩ riemannianBall g q r) < ε) ∧
        ∃ (lam : (unitInterval → Set M) → ZMod 2)
        (z : Finset C(StdSimplex ℝ (Fin (p + 1)), Fin m → ℝ)), lam (fun _ ↦ ∅) = 0 ∧
        (∀ τ : StdSimplex ℝ (Fin 3) → Set M, (∀ w, IsModTwoFlatCycle g (τ w)) →
          (∀ w, ∀ ε > 0, ∃ U ∈ 𝓝 w, ∀ w' ∈ U, modTwoFlatDist g (τ w') (τ w) < ε) →
          lam (fun t ↦ τ (simplexEdge 1 2 t)) - lam (fun t ↦ τ (simplexEdge 0 2 t)) +
            lam (fun t ↦ τ (simplexEdge 0 1 t)) = 0) ∧
        (∀ Ω : unitInterval → Set M, Ω 0 = ∅ → Ω 1 = univ → (∀ t, MeasurableSet
          (toWithMetric g '' Ω t) ∧ IsModTwoFlatCycle g (essentialFrontier g (Ω t))) →
          (∀ t, ∀ ε > 0, ∃ U ∈ 𝓝 t, ∀ s ∈ U, (riemannianVolume I (WithMetric g)).real
            (toWithMetric g '' symmDiff (Ω s) (Ω t)) < ε) →
          lam (fun t ↦ essentialFrontier g (Ω t)) = 1) ∧
        (∀ σ ∈ z, range σ ⊆ cubicalSubcomplex cells) ∧
        (∀ (q : ℕ) (hpq : p = q + 1) (τ : C(StdSimplex ℝ (Fin (q + 1)), Fin m → ℝ)),
          (by classical exact ∑ σ ∈ z, ∑ i : Fin (q + 2), if (fun x ↦ σ (StdSimplex.map
              (fun k : Fin (q + 1) ↦ (i.succAbove k).cast (congrArg (· + 1) hpq.symm)) x)) =
              (τ : StdSimplex ℝ (Fin (q + 1)) → Fin m → ℝ) then (1 : ZMod 2) else (0 : ZMod 2)) =
            (0 : ZMod 2)) ∧
        (∑ σ ∈ z, ∏ j : Fin p, lam (fun t ↦ Φ (σ (simplexEdge j.castSucc j.succ t)))) ≠ 0 :=
  Iff.rfl

variable (I M) in
/-- Metric-independent class $\mathcal{P}_p(M)$ of admissible Almgren–Pitts $p$-sweepouts. -/
def IsAdmissibleSweepout [LindelofSpace M]
    (p m : ℕ) (cells : Finset (Fin m → Fin 3)) (Φ : (Fin m → ℝ) → Set M) : Prop :=
  1 ≤ p ∧ cells.Nonempty ∧ ∀ g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
    IsAdmissibleSweepoutAt g' p m cells Φ
@[grind =] theorem isAdmissibleSweepout_iff [LindelofSpace M]
    {p m : ℕ} {cells : Finset (Fin m → Fin 3)} {Φ : (Fin m → ℝ) → Set M} :
    IsAdmissibleSweepout I M p m cells Φ ↔ 1 ≤ p ∧ cells.Nonempty ∧
      ∀ g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        IsAdmissibleSweepoutAt g' p m cells Φ := Iff.rfl

/-- The **$p$-th Almgren–Pitts width** $\omega_p(M, g)$ of `(M, g)` (with $\omega_0 = 0$). -/
def almgrenPittsWidth [LindelofSpace M] (p : ℕ) : ℝ :=
  sInf {w : ℝ | ∃ (m : ℕ) (cells : Finset (Fin m → Fin 3)) (Φ : (Fin m → ℝ) → Set M),
    IsAdmissibleSweepout I M p m cells Φ ∧
    w = sSup ((fun x ↦ riemannianArea g (Φ x)) '' cubicalSubcomplex cells)}
theorem almgrenPittsWidth_def [LindelofSpace M] (p : ℕ) : almgrenPittsWidth g p =
    sInf {w : ℝ | ∃ (m : ℕ) (cells : Finset (Fin m → Fin 3)) (Φ : (Fin m → ℝ) → Set M),
      IsAdmissibleSweepout I M p m cells Φ ∧
      w = sSup ((fun x ↦ riemannianArea g (Φ x)) '' cubicalSubcomplex cells)} := by rfl
/-- **Zero-index sharpness witness:** `ω_0(M, g) = 0`. -/
@[simp] theorem almgrenPittsWidth_zero [LindelofSpace M] : almgrenPittsWidth g 0 = 0 := by
  rw [almgrenPittsWidth_def, show {w : ℝ | ∃ (m : ℕ) (cells : Finset (Fin m → Fin 3))
      (Φ : (Fin m → ℝ) → Set M), IsAdmissibleSweepout I M 0 m cells Φ ∧
      w = sSup ((fun x ↦ riemannianArea g (Φ x)) '' cubicalSubcomplex cells)} = ∅ from
    eq_empty_of_forall_notMem fun _ ⟨_, _, _, hΦ, _⟩ ↦ absurd hΦ.1 (by omega), Real.sInf_empty]
/-- Every Almgren–Pitts $p$-width is nonnegative. -/
theorem almgrenPittsWidth_nonneg [LindelofSpace M] (p : ℕ) : 0 ≤ almgrenPittsWidth g p :=
  Real.sInf_nonneg fun _ ⟨_, _, _, _, hw⟩ ↦
    hw ▸ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ riemannianArea_nonneg g _
end MetricDefs

/-! #### Strict volume monotonicity and $p$-width metric monotonicity -/

private theorem det_toMatrix_le_of_bilin_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB_symm : ∀ u v, B u v = B v u) (hB_le : ∀ v, inner ℝ v v ≤ B v v) :
    (toMatrix b (innerₗ V)).det ≤ (toMatrix b B).det ∧
      ((∃ v, inner ℝ v v < B v v) → (toMatrix b (innerₗ V)).det < (toMatrix b B).det) := by
  let T : V →ₗ[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toLinearMap.comp
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B)
  have hT (u v) : inner ℝ (T u) v = B u v := by
    change InnerProductSpace.toDual ℝ V (T u) v = B u v; simp [T]
  have hTs : T.IsSymmetric := fun u v ↦ by rw [hT, hB_symm, ← hT, real_inner_comm]
  have hd : Module.finrank ℝ V = d := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin d)
  let e := hTs.eigenvectorBasis hd; let μ := hTs.eigenvalues hd
  have hTe (i) : T (e i) = μ i • e i := by simp [e, μ]
  have hμ (i) : 1 ≤ μ i := by
    have h1 : inner ℝ (e i) (e i) = 1 := by rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i]; simp
    linarith [hB_le (e i), show B (e i) (e i) = μ i from by
      rw [← hT, hTe i, real_inner_smul_left, h1, mul_one]]
  have h1p (s : Finset (Fin d)) : 1 ≤ ∏ i ∈ s, μ i := Finset.induction_on s (by simp) fun a s h ih ↦
    by rw [Finset.prod_insert h]; exact one_le_mul_of_one_le_of_one_le (hμ a) ih
  have hdet₁ : (toMatrix e.toBasis (innerₗ V)).det = 1 := by
    rw [show toMatrix e.toBasis (innerₗ V) = 1 from by ext i j; simp [toMatrix_apply,
      Matrix.one_apply, orthonormal_iff_ite.mp e.orthonormal i j], Matrix.det_one]
  have hdet₂ : (toMatrix e.toBasis B).det = ∏ i, μ i := by
    rw [show toMatrix e.toBasis B = Matrix.diagonal μ from by
      ext i j; rw [toMatrix_apply, OrthonormalBasis.coe_toBasis, ← hT, hTe i, real_inner_smul_left,
        orthonormal_iff_ite.mp e.orthonormal i j, Matrix.diagonal_apply]; split_ifs <;> ring,
      Matrix.det_diagonal]
  have hchg (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : (toMatrix b F).det =
      (e.toBasis.toMatrix b).det ^ 2 * (toMatrix e.toBasis F).det := by
    rw [← toMatrix_mul_basis_toMatrix e.toBasis b F]
    simp only [Matrix.det_mul, Matrix.det_transpose]; ring
  have hP : 0 < (e.toBasis.toMatrix b).det ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by
    have hm := congrArg Matrix.det (e.toBasis.toMatrix_mul_toMatrix_flip b)
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hm; exact zero_ne_one hm
  refine ⟨by rw [hchg _, hchg B, hdet₁, hdet₂, mul_one]; exact le_mul_of_one_le_right hP.le (h1p _),
    fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, 1 < μ i₀ := by
    by_contra hall; push Not at hall
    have hTid : T = LinearMap.id := e.toBasis.ext fun i ↦ by
      rw [OrthonormalBasis.coe_toBasis, hTe i, le_antisymm (hall i) (hμ i), one_smul]; rfl
    linarith [show B v v = inner ℝ v v from by rw [← hT, hTid, LinearMap.id_apply]]
  rw [hchg _, hchg B, hdet₁, hdet₂, mul_one]; refine lt_mul_of_one_lt_right hP ?_
  nlinarith [Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i₀), h1p (Finset.univ.erase i₀)]

omit [FiniteDimensional ℝ E] in
private theorem toWithMetric_image_eq_preimage
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (A : Set M) :
    toWithMetric g '' A = ofWithMetric ⁻¹' A :=
  Set.ext fun y ↦ ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy ↦ ⟨y.ofWithMetric, hy, rfl⟩⟩

section ChartVolume
attribute [local instance] TauCeti.extChartAtMeasurableSpaceE TauCeti.extChartAtBorelSpaceE

private theorem riemannianVolume_eq_lintegral_chart [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (α : M) {A : Set M}
    (hsub : A ⊆ (chartAt H α).source) (hm : MeasurableSet (toWithMetric g '' A)) :
    riemannianVolume I (WithMetric g) (toWithMetric g '' A) =
      ∫⁻ y in extChartAt I α '' A, ENNReal.ofReal (chartVolumeDensity (I := I)
        (toWithMetric g α) (toWithMetric g ((extChartAt I α).symm y)))
        ∂(Module.finBasis ℝ E).addHaar := by
  have h := setLIntegral_riemannianVolume_of_subset (I := I) (α := toWithMetric g α)
    (by rintro _ ⟨x, hx, rfl⟩; exact (mem_chartAt_source_iff _ _).2 (hsub hx)) hm (fun _ ↦ 1)
  simp only [setLIntegral_one, mul_one] at h; rw [h,
    show extChartAt I (toWithMetric g α) '' (toWithMetric g '' A) = extChartAt I α '' A from by
      ext y; simp only [mem_image, exists_exists_and_eq_and, extChartAt_apply]]
  simp_rw [extChartAt_symm_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem measurableSet_extChartAt_image [MeasurableSpace M] [BorelSpace M]
    (α : M) {A : Set M} (hsub : A ⊆ (chartAt H α).source) (hm : MeasurableSet A) :
    MeasurableSet (extChartAt I α '' A) := by
  rw [show extChartAt I α '' A = (extChartAt I α).source.domRestrict (extChartAt I α) ''
    (Subtype.val ⁻¹' A) by rw [image_domRestrict, extChartAt_source, inter_eq_left.mpr hsub]]
  exact (measurableEmbedding_extChartAt_restrict (I := I) α).measurableSet_image.mpr
    (hm.preimage measurable_subtype_coe)

section MetricLe
variable {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  (hle : ∀ x : M, ∀ v : TangentSpace I x, g₁.inner x v v ≤ g₂.inner x v v)
include hle

private theorem chartVolumeDensity_le_of_metric_le (α : M) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartVolumeDensity (I := I) (toWithMetric g₁ α) (toWithMetric g₁ x) ≤
      chartVolumeDensity (I := I) (toWithMetric g₂ α) (toWithMetric g₂ x) ∧
      (g₁.inner x ≠ g₂.inner x →
        chartVolumeDensity (I := I) (toWithMetric g₁ α) (toWithMetric g₁ x) <
          chartVolumeDensity (I := I) (toWithMetric g₂ α) (toWithMetric g₂ x)) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₁.toRiemannianMetric⟩
  let b := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (g₂.inner x u).toLinearMap, map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  let RM := ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
  have hG (g' : RM) (F : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
      (hF : ∀ u v, g'.inner x u v = F u v) :
      chartGramMatrix (I := I) (toWithMetric g' α) (toWithMetric g' x) = toMatrix b F := by
    ext i j; rw [chartGramMatrix_apply, inner_def, mfderiv_ofWithMetric_chartLocalFrame,
      mfderiv_ofWithMetric_chartLocalFrame, toMatrix_apply,
      chartLocalFrame_apply_of_mem_chart_source α hx,
      chartLocalFrame_apply_of_mem_chart_source α hx, hF]
  have hG₁ := hG g₁ (innerₗ _) fun _ _ ↦ rfl; have hG₂ := hG g₂ B fun _ _ ↦ rfl
  have hdet := det_toMatrix_le_of_bilin_le b B (fun u v ↦ g₂.symm x u v) (fun v ↦ hle x v)
  rw [chartVolumeDensity_def, chartVolumeDensity_def, hG₁, hG₂]
  refine ⟨Real.sqrt_le_sqrt hdet.1,
    fun hne ↦ Real.sqrt_lt_sqrt (hG₁ ▸ chartGramMatrix_det_nonneg _ _) (hdet.2 ?_)⟩
  by_contra hall; push Not at hall; apply hne; ext u w
  have h1 := le_antisymm (hle x (u + w)) (hall (u + w))
  have h2 := le_antisymm (hle x (u - w)) (hall (u - w))
  simp only [map_add, map_sub, add_apply, sub_apply, g₁.symm x w u, g₂.symm x w u] at h1 h2
  linarith

private theorem riemannianVolume_map_le_of_metric_le [LindelofSpace M] (s : Set M) :
    riemannianVolume I (WithMetric g₁) (toWithMetric g₁ '' s) ≤
      riemannianVolume I (WithMetric g₂) (toWithMetric g₂ '' s) := by
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let RM := ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
  let μ (g' : RM) : Measure M := (riemannianVolume I (WithMetric g')).map ofWithMetric
  have hmap (g' : RM) (A : Set M) :
      μ g' A = riemannianVolume I (WithMetric g') (toWithMetric g' '' A) := by
    have hemb : MeasurableEmbedding (ofWithMetric : WithMetric g' → M) := by
      simpa only [coe_homeomorph] using (homeomorph g').measurableEmbedding
    rw [show μ g' A = _ from hemb.map_apply _ A, toWithMetric_image_eq_preimage]
  rw [← hmap g₁, ← hmap g₂]; refine Measure.le_iff.mpr (fun t ht ↦ ?_) s
  obtain ⟨c, hc_cnt, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  obtain rfl | hc_ne := c.eq_empty_or_nonempty
  · have : IsEmpty M := univ_eq_empty_iff.mp (by simpa [eq_comm] using hcov)
    simp [eq_empty_of_isEmpty t]
  obtain ⟨f, rfl⟩ := hc_cnt.exists_eq_range hc_ne
  let d := disjointed fun k ↦ (chartAt H (f k)).source
  have hdm (k) := MeasurableSet.disjointed (fun k ↦ (chartAt H (f k)).open_source.measurableSet) k
  have hdd : Pairwise (Disjoint on fun k ↦ t ∩ d k) :=
    (disjoint_disjointed _).mono fun _ _ h ↦ h.mono inter_subset_right inter_subset_right
  rw [show t = ⋃ k, t ∩ d k from by rw [← inter_iUnion, iUnion_disjointed,
      show ⋃ k, (chartAt H (f k)).source = univ from by simpa only [biUnion_range] using hcov,
      inter_univ],
    measure_iUnion hdd fun k ↦ ht.inter (hdm k), measure_iUnion hdd fun k ↦ ht.inter (hdm k)]
  refine tsum_le_tsum fun k ↦ ?_; rw [hmap g₁, hmap g₂]
  have hsub : t ∩ d k ⊆ (chartAt H (f k)).source := inter_subset_right.trans (disjointed_subset _ k)
  have hmg (g' : RM) : MeasurableSet (toWithMetric g' '' (t ∩ d k)) := by
    rw [toWithMetric_image_eq_preimage]; exact continuous_ofWithMetric.measurable (ht.inter (hdm k))
  rw [riemannianVolume_eq_lintegral_chart g₁ (f k) hsub (hmg g₁),
    riemannianVolume_eq_lintegral_chart g₂ (f k) hsub (hmg g₂)]
  refine setLIntegral_mono_ae' (measurableSet_extChartAt_image (I := I) (f k) hsub
    (ht.inter (hdm k))) (ae_of_all _ fun y ⟨x, hx, hy⟩ ↦ ?_)
  subst hy; rw [(extChartAt I (f k)).left_inv (by rw [extChartAt_source]; exact hsub hx)]
  exact ENNReal.ofReal_le_ofReal (chartVolumeDensity_le_of_metric_le hle (f k) (hsub hx)).1

private theorem riemannianHausdorffMeasure_le_of_le [T3Space M] [PreconnectedSpace M]
    {d : ℝ} (hd : 0 ≤ d) (s : Set M) :
    riemannianHausdorffMeasure g₁ d (toWithMetric g₁ '' s) ≤
      riemannianHausdorffMeasure g₂ d (toWithMetric g₂ '' s) := by
  let _ : MetricSpace (WithMetric g₁) := withMetricMetricSpace g₁
  let _ : MetricSpace (WithMetric g₂) := withMetricMetricSpace g₂
  let φ : WithMetric g₂ → WithMetric g₁ := fun x ↦ toWithMetric g₁ x.ofWithMetric
  have hlip : LipschitzWith 1 φ := fun x y ↦ by
    change Manifold.riemannianEDist I (φ x) (φ y) ≤ 1 * Manifold.riemannianEDist I x y
    rw [one_mul]; by_contra hgt; push Not at hgt
    obtain ⟨γ, hγ0, hγ1, hγs, hγl⟩ := exists_lt_of_riemannianEDist_lt hgt
    have hφs : ContMDiff I I 1 φ := contMDiff_toWithMetric.comp contMDiff_ofWithMetric
    have hlen : pathELength I (φ ∘ γ) 0 1 ≤ pathELength I γ 0 1 := by
      rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
      refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
      have hφm : mfderiv I I φ (γ t) = ContinuousLinearMap.id ℝ (TangentSpace I (γ t)) := by
        have h := mfderiv_diffeomorphWithMetric (g := g₂) g₁ ∞ (γ t)
        rwa [show (⇑(diffeomorphWithMetric g₂ g₁ ∞)) = φ from
          funext fun z ↦ diffeomorphWithMetric_apply g₁ ∞ z] at h
      have hv : mfderiv 𝓘(ℝ, ℝ) I (φ ∘ γ) t (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
        rw [mfderiv_comp t ((hφs (γ t)).mdifferentiableAt one_ne_zero)
          (((hγs t (Ioo_subset_Icc_self ht)).contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
            one_ne_zero), hφm]; rfl
      have hsq : ‖mfderiv 𝓘(ℝ, ℝ) I (φ ∘ γ) t (1 : ℝ)‖ ^ 2 ≤
          ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_def, inner_def,
          mfderiv_ofWithMetric_apply, mfderiv_ofWithMetric_apply, hv]; exact hle _ _
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq)
    exact ((Manifold.riemannianEDist_le_pathELength (fun t ht ↦
      (hφs (γ t)).comp_contMDiffWithinAt t (hγs t ht)) (congrArg φ hγ0) (congrArg φ hγ1)
      zero_le_one).trans hlen).not_gt hγl
  have h := hlip.hausdorffMeasure_image_le hd (toWithMetric g₂ '' s)
  rw [show φ '' (toWithMetric g₂ '' s) = toWithMetric g₁ '' s from by
    ext y; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩,
    ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h
  rw [riemannianHausdorffMeasure_def, riemannianHausdorffMeasure_def, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]; gcongr
end MetricLe

/-- **Strict global volume monotonicity:** on a compact smooth manifold `M`, pointwise `g₁ ≤ g₂`
and `g₁ ≠ g₂` imply `Vol(M, g₁) < Vol(M, g₂)`. -/
theorem riemannianTotalVolume_lt_of_metric_le_of_ne [CompactSpace M]
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hle : ∀ x : M, ∀ v : TangentSpace I x, g₁.inner x v v ≤ g₂.inner x v v) (hne : g₁ ≠ g₂) :
    riemannianTotalVolume I (WithMetric g₁) < riemannianTotalVolume I (WithMetric g₂) := by
  let _ : MeasurableSpace M := borel M; have _ : BorelSpace M := ⟨rfl⟩
  let RM := ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, g₁.inner x₀ ≠ g₂.inner x₀ := by
    by_contra! hall; exact hne (ContMDiffRiemannianMetric.ext fun x _ _ ↦ by rw [hall x])
  have hx₀_s : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  let ρ (g' : RM) (y : M) := chartVolumeDensity (I := I) (toWithMetric g' x₀) (toWithMetric g' y)
  have hρ₁ : 0 < ρ g₁ x₀ := chartVolumeDensity_pos _ (by
    simpa only [TangentBundle.trivializationAt_baseSet] using (mem_chartAt_source_iff _ _).2 hx₀_s)
  have hρlt : ρ g₁ x₀ < ρ g₂ x₀ := (chartVolumeDensity_le_of_metric_le hle x₀ hx₀_s).2 hx₀
  let c : ℝ := (ρ g₂ x₀ / ρ g₁ x₀ + 1) / 2
  have hc_gt : 1 < c := by dsimp only [c]; linarith [(one_lt_div hρ₁).mpr hρlt]
  have hc_lt : c * ρ g₁ x₀ < ρ g₂ x₀ := by dsimp only [c]; field_simp [hρ₁.ne']; linarith
  have hcont (g' : RM) : ContinuousAt (ρ g') x₀ := by
    have _ : IsManifold I ((0 : ℕ∞ω) + 1) (WithMetric g') := by
      simpa using (inferInstance : IsManifold I 1 (WithMetric g'))
    exact ((contMDiffOn_chartVolumeDensity (I := I) (n := 0) _).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace I) _).open_baseSet.mem_nhds (by
        simpa only [TangentBundle.trivializationAt_baseSet] using
          (mem_chartAt_source_iff _ _).2 hx₀_s))).comp continuous_toWithMetric.continuousAt
  obtain ⟨U, ⟨hx₀U, hUo⟩, hUs⟩ := (nhds_basis_opens x₀).mem_iff.mp
    (inter_mem ((continuousAt_const.mul (hcont g₁)).eventually_lt (hcont g₂) hc_lt)
      ((chartAt H x₀).open_source.mem_nhds hx₀_s))
  have hUc : U ⊆ (chartAt H x₀).source := fun _ hy ↦ (hUs hy).2
  have hUog (g' : RM) : IsOpen (toWithMetric g' '' U) :=
    (toWithMetric_image_eq_preimage g' U).symm ▸ hUo.preimage continuous_ofWithMetric
  let vol (g' : RM) := riemannianVolume I (WithMetric g')
  have hU_mul : ENNReal.ofReal c * vol g₁ (toWithMetric g₁ '' U) ≤
      vol g₂ (toWithMetric g₂ '' U) := by
    rw [riemannianVolume_eq_lintegral_chart g₁ x₀ hUc (hUog g₁).measurableSet,
      riemannianVolume_eq_lintegral_chart g₂ x₀ hUc (hUog g₂).measurableSet,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' (measurableSet_extChartAt_image (I := I) x₀ hUc hUo.measurableSet)
      (ae_of_all _ fun y ⟨x, hx, hy⟩ ↦ ?_)
    subst hy; rw [(extChartAt I x₀).left_inv (by rw [extChartAt_source]; exact hUc hx),
      ← ENNReal.ofReal_mul (zero_lt_one.trans hc_gt).le]
    exact ENNReal.ofReal_le_ofReal (hUs hx).1.le
  have hU_lt : vol g₁ (toWithMetric g₁ '' U) < vol g₂ (toWithMetric g₂ '' U) := lt_of_lt_of_le (by
    have hpos := (hUog g₁).measure_pos (vol g₁) ⟨toWithMetric g₁ x₀, mem_image_of_mem _ hx₀U⟩
    rw [mul_comm]; nth_rw 1 [← mul_one (vol g₁ _)]
    exact ENNReal.mul_lt_mul_right hpos.ne' (measure_lt_top _ _).ne
      (ENNReal.one_lt_ofReal.mpr hc_gt)) hU_mul
  have hsplit (g' : RM) :
      vol g' univ = vol g' (toWithMetric g' '' U) + vol g' (toWithMetric g' '' Uᶜ) := by
    rw [show toWithMetric g' '' Uᶜ = (toWithMetric g' '' U)ᶜ from by
      rw [toWithMetric_image_eq_preimage, toWithMetric_image_eq_preimage, preimage_compl],
      ← measure_union disjoint_compl_right (hUog g').measurableSet.compl, union_compl_self]
  rw [riemannianTotalVolume_def, riemannianTotalVolume_def, Measure.real_def, Measure.real_def]
  exact ENNReal.toReal_strict_mono (measure_lt_top _ _).ne (by
    rw [show riemannianVolume I (WithMetric g₁) univ = _ from hsplit g₁,
      show riemannianVolume I (WithMetric g₂) univ = _ from hsplit g₂]
    exact ENNReal.add_lt_add_of_lt_of_le (measure_lt_top _ _).ne hU_lt
      (riemannianVolume_map_le_of_metric_le hle Uᶜ))

/-- **Metric monotonicity of Almgren–Pitts $p$-widths:** on a compact preconnected Hausdorff smooth
manifold `M` (`dim ≥ 1`), pointwise `g₁ ≤ g₂` implies `ω_p(g₁) ≤ ω_p(g₂)`. -/
theorem almgrenPittsWidth_mono_of_metric_le [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    {g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hle : ∀ x : M, ∀ v : TangentSpace I x, g₁.inner x v v ≤ g₂.inner x v v)
    (hd : 1 ≤ Module.finrank ℝ E) (p : ℕ) : almgrenPittsWidth g₁ p ≤ almgrenPittsWidth g₂ p := by
  have hd0 : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hd)
  let RM := ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
  let W (g' : RM) : Set ℝ :=
    {w : ℝ | ∃ (m : ℕ) (cells : Finset (Fin m → Fin 3)) (Φ : (Fin m → ℝ) → Set M),
      IsAdmissibleSweepout I M p m cells Φ ∧
      w = sSup ((fun x ↦ riemannianArea g' (Φ x)) '' cubicalSubcomplex cells)}
  rw [almgrenPittsWidth_def, almgrenPittsWidth_def]; change sInf (W g₁) ≤ sInf (W g₂)
  by_cases hne : ∃ (m : ℕ) (cells : Finset (Fin m → Fin 3)) (Φ : (Fin m → ℝ) → Set M),
      IsAdmissibleSweepout I M p m cells Φ
  · have hW₁_bdd : BddBelow (W g₁) := ⟨0, fun _ ⟨_, _, _, _, hw⟩ ↦
      hw ▸ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ riemannianArea_nonneg _ _⟩
    rcases hne with ⟨m₀, cells₀, Φ₀, hΦ₀⟩
    refine le_csInf ⟨_, m₀, cells₀, Φ₀, hΦ₀, rfl⟩ ?_; rintro _ ⟨m, cells, Φ, hΦ, rfl⟩
    refine (csInf_le hW₁_bdd ⟨m, cells, Φ, hΦ, rfl⟩).trans ?_
    have hX : (cubicalSubcomplex cells).Nonempty := by
      obtain ⟨c, hc⟩ := hΦ.2.1
      refine ⟨fun i ↦ if (c i).val = 1 then 1 else 0, mem_biUnion hc fun i ↦ ?_⟩
      match c i with | ⟨0, _⟩ | ⟨1, _⟩ => norm_num | ⟨2, _⟩ => exact ⟨by norm_num, by norm_num⟩
    have hΦ₂ := hΦ.2.2 g₂
    have hbdd₂ : BddAbove ((fun x ↦ riemannianArea g₂ (Φ x)) '' cubicalSubcomplex cells) := by
      obtain ⟨δ, hδ, hsmall⟩ := hΦ₂.2.2.2.2.1 1 zero_lt_one
      let _ : MetricSpace (WithMetric g₂) := withMetricMetricSpace g₂
      let B (q : M) := riemannianBall g₂ q (δ / 2)
      let μH := riemannianHausdorffMeasure g₂ ((Module.finrank ℝ E : ℝ) - 1)
      obtain ⟨t, _, hcov⟩ := isCompact_univ.elim_nhds_subcover B fun q _ ↦
        (show IsOpen (B q) by
          rw [show B q = toWithMetric g₂ ⁻¹' Metric.ball (toWithMetric g₂ q) (δ / 2) from
            by ext y; exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hy ↦ ⟨_, hy, rfl⟩⟩]
          exact Metric.isOpen_ball.preimage continuous_toWithMetric).mem_nhds
          ⟨toWithMetric g₂ q, Metric.mem_ball_self (half_pos hδ), rfl⟩
      refine ⟨t.card, ?_⟩; rintro _ ⟨x, hx, rfl⟩
      have hfin : ∀ q ∈ t, μH (toWithMetric g₂ '' (Φ x ∩ B q)) ≠ ⊤ := fun q _ ↦
        ((measure_mono (image_mono inter_subset_left)).trans_lt (hΦ₂.2.2.1 x hx).2.2).ne
      have hsub : toWithMetric g₂ '' Φ x ⊆ ⋃ q ∈ t, toWithMetric g₂ '' (Φ x ∩ B q) := by
        rintro _ ⟨y, hy, rfl⟩; obtain ⟨q, hqt, hyq⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
        exact mem_iUnion₂.mpr ⟨q, hqt, y, ⟨hy, hyq⟩, rfl⟩
      calc riemannianArea g₂ (Φ x)
          ≤ (∑ q ∈ t, μH (toWithMetric g₂ '' (Φ x ∩ B q))).toReal := ENNReal.toReal_mono
            (ENNReal.sum_lt_top.mpr fun q hq ↦ (hfin q hq).lt_top).ne
            ((measure_mono hsub).trans (measure_biUnion_finset_le (μ := μH) t _))
        _ = ∑ q ∈ t, riemannianArea g₂ (Φ x ∩ B q) := ENNReal.toReal_sum hfin
        _ ≤ t.card := by simpa using Finset.sum_le_card_nsmul t _ (1 : ℝ) fun q _ ↦
            (hsmall (δ / 2) (half_pos hδ) (half_lt_self hδ) x hx q).le
    refine csSup_le (hX.image _) ?_; rintro _ ⟨x, hx, rfl⟩
    exact (ENNReal.toReal_mono (hΦ₂.2.2.1 x hx).2.2.ne
      (riemannianHausdorffMeasure_le_of_le hle hd0 (Φ x))).trans
      (le_csSup hbdd₂ (mem_image_of_mem _ hx))
  · have hempty (g' : RM) : W g' = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨m, cells, Φ, hΦ, _⟩ ↦ hne ⟨m, cells, Φ, hΦ⟩
    rw [hempty g₁, hempty g₂]
end ChartVolume

/-- Pointwise Weyl law $\lim_{p \to \infty} \omega_p(M, g)\,p^{-1/n} =
a\,\mathrm{Vol}_g(M)^{(n-1)/n}$ for the Almgren–Pitts volume spectrum of `(M, g)`. -/
def HasVolumeSpectrumWeylLawAt [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (a : ℝ) (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : Prop :=
  Tendsto (fun p : ℕ ↦ almgrenPittsWidth g p * (p : ℝ) ^ (-(1 : ℝ) / (Module.finrank ℝ E : ℝ)))
    atTop (𝓝 (a * riemannianTotalVolume I (WithMetric g) ^
      (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ))))
/-- Definitional unfolding of `HasVolumeSpectrumWeylLawAt`. -/
@[grind =] theorem hasVolumeSpectrumWeylLawAt_iff [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] {a : ℝ}
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} :
    HasVolumeSpectrumWeylLawAt a g ↔
      Tendsto (fun p : ℕ ↦ almgrenPittsWidth g p * (p : ℝ) ^ (-(1 : ℝ) / (Module.finrank ℝ E : ℝ)))
        atTop (𝓝 (a * riemannianTotalVolume I (WithMetric g) ^
          (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)))) := Iff.rfl
end AreaBumpyWidth

/-- Universal dimensional Weyl constant $a(n)$ of the Almgren–Pitts volume spectrum. -/
def volumeSpectrumWeylConstant (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ a : ℕ → ℝ, (∀ k, 2 ≤ k → 0 < a k) ∧ ∀ (k : ℕ), 2 ≤ k →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
        [IsManifold (𝓡 k) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (g : ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
          (fun x : M ↦ TangentSpace (𝓡 k) x)), HasVolumeSpectrumWeylLawAt (a k) g
    then Classical.choose h n else 0

/-! ### 3. Base-case witnesses and sharpness counterexamples (under standard Lean axioms) -/

/-- **Base-case witness (two-sidedness):** every equatorial hypersphere `equatorSet v ⊆ S^{n+1}`
(`n ≥ 1`, `‖v‖ = 1`) is a smooth two-sided hypersurface for the round sphere metric. -/
theorem isTwoSidedHypersurface_equator {n : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin (n + 2))} (hv : ‖v‖ = 1) : IsTwoSidedHypersurface
      ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 2))) (n := n + 1)).ofLE (m := ∞) le_top)
      (equatorSet v) := by
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let hfun : Metric.sphere (0 : E) 1 → ℝ := fun q ↦ inner ℝ v (q : E)
  have hsm : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ hfun := by
    rw [show hfun = (innerSL ℝ v) ∘ ((↑) : Metric.sphere (0 : E) 1 → E) from
      funext fun q ↦ (innerSL_apply_apply ℝ v _).symm]
    exact ((innerSL ℝ v).contDiff.of_le le_top).comp_contMDiff (contMDiff_coe_sphere.of_le le_top)
  have hne := (isClosedConnectedMinimalSubmanifold_equatorSet hn hv).isClosedMinimalSubmanifold
  refine ⟨hne.nonempty, univ, mgradient (𝓡 (n + 1)) hfun, isOpen_univ, subset_univ _,
    (contMDiff_mgradient (I := 𝓡 (n + 1)) (n := ∞) (by simpa using hsm)).contMDiffOn, fun p hp ↦ by
      rw [ofLE_inner, sphereRoundMetric_inner, ← inner_tangentSpace_sphere,
        real_inner_self_eq_norm_sq, norm_mgradient_inner_coe_sphere_sq v p, hv,
        show inner ℝ v (p : E) = 0 from by rw [real_inner_comm]; exact mem_equatorSet_iff.mp hp]
      norm_num, fun p _ γ hγ hrng hγ0 ↦ by
      let e₁ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
      let w : TangentSpace (𝓡 (n + 1)) p := mfderiv 𝓘(ℝ, ℝ) (𝓡 (n + 1)) γ 0 e₁
      change ((sphereRoundMetric (E := E) (n := n + 1)).ofLE (m := ∞) le_top).inner p
        (mgradient (𝓡 (n + 1)) hfun p) w = 0
      rw [ofLE_inner, sphereRoundMetric_inner, ← inner_tangentSpace_sphere, inner_mgradient,
        mvfderiv_inner_coe_sphere]
      have hd := mvfderiv_comp_apply 0 (hsm.mdifferentiableAt (by simp))
        (hγ.mdifferentiableAt (by simp)) e₁; rw [hγ0, mvfderiv_inner_coe_sphere] at hd
      exact hd.symm.trans (by rw [show hfun ∘ γ = fun _ : ℝ ↦ (0 : ℝ) from funext fun t ↦ by
        change inner ℝ v (γ t : E) = 0; rw [real_inner_comm]
        exact mem_equatorSet_iff.mp (hrng (mem_range_self t))]; simp)⟩
/-- Negative witness: `Set.univ` is never a smooth two-sided hypersurface of `ℝ`. -/
theorem not_isTwoSidedHypersurface_univ_real
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x)) :
    ¬ IsTwoSidedHypersurface g (univ : Set ℝ) := by
  rintro ⟨_, _, ν, -, -, -, hunit, horth⟩
  let e₁ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ); let c : ℝ := ν 0
  have h0 : g.inner 0 (ν 0) e₁ = 0 := by
    have h := horth 0 (mem_univ 0) id contMDiff_id (by simp) rfl
    rwa [show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (0 : ℝ) (1 : ℝ) = e₁ from by rw [mfderiv_id]; rfl] at h
  have hu := hunit 0 (mem_univ 0)
  conv_lhs at hu => arg 2; rw [show ν 0 = c • e₁ from (mul_one c).symm]
  rw [map_smul, smul_eq_mul, h0, mul_zero] at hu; exact zero_ne_one hu
/-- **Base-case witness (strict volume growth on $S^3$):** `Vol(S³, g) < Vol(S³, 2 • g)`. -/
theorem riemannianTotalVolume_sphere_lt_rescale_two :
    riemannianTotalVolume (𝓡 3) (WithMetric
      ((sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE (m := ∞) le_top)) <
    riemannianTotalVolume (𝓡 3) (WithMetric
      (((sphereRoundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).ofLE (m := ∞)
        le_top).rescale (fun _ ↦ 2) contMDiff_const (fun _ ↦ two_pos))) := by
  let E := EuclideanSpace ℝ (Fin 4)
  let g := (sphereRoundMetric (E := E) (n := 3)).ofLE (m := ∞) le_top
  refine riemannianTotalVolume_lt_of_metric_le_of_ne (g₁ := g) (fun x v ↦ by
    rw [rescale_inner]
    have : 0 ≤ g.inner x v v := by by_cases hv : v = 0 <;> [simp [hv]; exact (g.pos x v hv).le]
    linarith) fun heq ↦ ?_
  let p₀ : Metric.sphere (0 : E) 1 :=
    ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp [E]⟩
  let v₀ : TangentSpace (𝓡 3) p₀ := (sphereTangentEquiv p₀).symm
    ⟨EuclideanSpace.single (1 : Fin 4) (1 : ℝ), by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simpa [p₀] using orthonormal_iff_ite.mp
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)) 0 1⟩
  have hpos := g.pos p₀ v₀ fun h0 ↦ by
    have h1 := congrArg (fun u ↦ (sphereTangentEquiv p₀ u : E)) h0
    simp only [v₀, LinearIsometryEquiv.apply_symm_apply, map_zero, ZeroMemClass.coe_zero] at h1
    have hn : ‖EuclideanSpace.single (1 : Fin 4) (1 : ℝ)‖ = 1 := by simp
    rw [h1, norm_zero] at hn; norm_num at hn
  have hval := congrArg (fun m ↦ m.inner p₀ v₀ v₀) heq; rw [rescale_inner] at hval; linarith
/-- **Sharpness counterexample (bumpiness):** no smooth Riemannian metric on `ℝ` is bumpy. -/
theorem not_isBumpyRiemannianMetric_real
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x)) :
    ¬ IsBumpyRiemannianMetric g := fun hbumpy ↦ by
  have _ : T2Space (WithMetric g) := (WithMetric.homeomorph g).symm.t2Space
  let f : EuclideanSpace ℝ (Fin 0) → WithMetric g := fun _ ↦ toWithMetric g 0
  have hS : IsClosedMinimalSubmanifold 𝓘(ℝ, ℝ) (WithMetric g) (Module.finrank ℝ ℝ - 1)
      (toWithMetric g '' ({0} : Set ℝ)) := by
    rw [show Module.finrank ℝ ℝ - 1 = 0 by simp]
    refine isClosedMinimalSubmanifold_of_isIsometricEmbedding (f := f)
      (isIsometricEmbedding_of_isIsometricImmersion_of_injective
        ((isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).2 ⟨contMDiff_const,
          fun x v _ ↦ by
            have hv : v = (0 : TangentSpace (𝓡 0) x) :=
              Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v 0
            subst hv; simp [inner_zero_left]⟩)
        fun x y _ ↦ Subsingleton.elim x y) (by ext y; simp [f]) fun x ↦ by
        rw [immersionMeanCurvature_def]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have h := i.2; change i.1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) at h; simp at h
  have harea (x : ℝ) : riemannianArea g ({x} : Set ℝ) = 1 := by
    rw [riemannianArea_def, show (Module.finrank ℝ ℝ : ℝ) - 1 = ((0 : ℕ) : ℝ) by simp,
      riemannianHausdorffMeasure_natCast, image_singleton]
    let _ : MetricSpace (WithMetric g) := withMetricMetricSpace g
    simp [Measure.euclideanHausdorffMeasure_zero]
  let e₁ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  have hjac := hbumpy.1 {(0 : ℝ)} hS (fun t x ↦ x + t) (contMDiff_snd.add contMDiff_fst)
    (fun x ↦ add_zero x) (fun t ↦ ⟨fun _ _ h ↦ by linarith, fun y ↦ ⟨y - t, sub_add_cancel y t⟩⟩)
    (fun Ψ _ _ _ ↦ by
      rw [show (fun t : ℝ ↦ deriv (fun s : ℝ ↦ riemannianArea g (Ψ s '' ((fun x ↦ x + t) ''
          {(0 : ℝ)}))) 0) = fun _ ↦ 0 from funext fun t ↦ by rw [show (fun s : ℝ ↦ riemannianArea g
            (Ψ s '' ((fun x ↦ x + t) '' {(0 : ℝ)}))) = fun _ ↦ 1 from funext fun s ↦ by
            simp only [image_singleton, harea], deriv_const], deriv_const])
    0 (mem_singleton 0) e₁ (fun γ _ hrng _ ↦ by
      have hw : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) γ 0 (1 : ℝ) = (0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) := by
        rw [show γ = fun _ ↦ (0 : ℝ) from funext fun t ↦
          mem_singleton_iff.mp (hrng (mem_range_self t)), mfderiv_const]; rfl
      exact (congrArg (g.inner 0 e₁) hw).trans (g.inner 0 e₁).map_zero)
  rw [show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ (0 : ℝ) + t) 0 (1 : ℝ) = e₁ from by
    rw [show (fun t : ℝ ↦ (0 : ℝ) + t) = id from funext fun t ↦ zero_add t, mfderiv_id]; rfl]
    at hjac; exact (g.pos 0 e₁ (one_ne_zero : (1 : ℝ) ≠ 0)).ne' hjac

/-- **Equidistribution implies density:** any equidistributed sequence `(surf k)` of positive-area
sets (in particular, closed connected minimal hypersurfaces) on a closed connected smooth
`n`-manifold `(M, g)` has dense union `⋃ k, surf k` in `M` (proved under standard Lean axioms). -/
theorem dense_minimal_hypersurfaces_of_equidistributed {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)} {surf : ℕ → Set M}
    (hpos : ∀ k, 0 < riemannianArea g (surf k))
    (hequi : ∀ f : C(M, ℝ), Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (N + 1),
        ∫ x in toWithMetric g '' surf k, f x.ofWithMetric
          ∂riemannianHausdorffMeasure g ((n : ℝ) - 1)) /
        (∑ k ∈ Finset.range (N + 1), riemannianArea g (surf k))) atTop
      (𝓝 ((∫ x : WithMetric g, f x.ofWithMetric ∂riemannianVolume (𝓡 n) (WithMetric g)) /
        riemannianTotalVolume (𝓡 n) (WithMetric g)))) :
    Dense (⋃ k, surf k) := by
  classical
  rw [dense_iff_inter_open]; intro U hU ⟨x₀, hx₀⟩
  have _ : Nonempty (WithMetric g) := ⟨toWithMetric g x₀⟩
  obtain ⟨f, hfU, hfx₀, hf01⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    isClosed_singleton (disjoint_compl_left_iff_subset.mpr (singleton_subset_iff.mpr hx₀))
  let μ := riemannianVolume (𝓡 n) (WithMetric g)
  have hfc : Continuous (fun x : WithMetric g ↦ f x.ofWithMetric) :=
    f.continuous.comp TauCeti.WithMetric.continuous_ofWithMetric
  have hfi : Integrable (fun x : WithMetric g ↦ f x.ofWithMetric) μ := Integrable.of_bound
    hfc.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hf01 _).1]; exact (hf01 _).2)
  let V : Set (WithMetric g) := (fun x : WithMetric g ↦ f x.ofWithMetric) ⁻¹' Ioi (1 / 2 : ℝ)
  have hVo : IsOpen V := isOpen_Ioi.preimage hfc
  have hleV : (1 / 2 : ℝ) * μ.real V ≤ ∫ x in V, f x.ofWithMetric ∂μ := by
    simpa [Measure.real_def, smul_eq_mul, mul_comm] using setIntegral_mono_on
      (integrableOn_const (hs := (measure_lt_top μ V).ne)) hfi.integrableOn hVo.measurableSet
      fun x (hx : (1 / 2 : ℝ) < f x.ofWithMetric) ↦ hx.le
  have hint : 0 < ∫ x : WithMetric g, f x.ofWithMetric ∂μ := lt_of_lt_of_le (mul_pos (by norm_num)
      (ENNReal.toReal_pos (hVo.measure_pos μ ⟨toWithMetric g x₀, by
        change (1 / 2 : ℝ) < f x₀; rw [hfx₀ (mem_singleton x₀)]; norm_num⟩).ne'
        (measure_lt_top μ V).ne))
    (hleV.trans (setIntegral_le_integral hfi (ae_of_all _ fun x ↦ (hf01 _).1)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hequi f).eventually (isOpen_Ioi.mem_nhds
    (div_pos hint riemannianTotalVolume_pos)))
  have hnum : 0 < ∑ k ∈ Finset.range (N + 1), ∫ x in toWithMetric g '' surf k, f x.ofWithMetric
      ∂riemannianHausdorffMeasure g ((n : ℝ) - 1) := by
    by_contra! hle; exact (div_nonpos_of_nonpos_of_nonneg hle (Finset.sum_pos (fun k _ ↦ hpos k)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩).le).not_gt (hN N le_rfl)
  obtain ⟨k, _, hk⟩ : ∃ k ∈ Finset.range (N + 1), 0 < ∫ x in toWithMetric g '' surf k,
      f x.ofWithMetric ∂riemannianHausdorffMeasure g ((n : ℝ) - 1) := by
    by_contra! hle; exact (Finset.sum_nonpos fun k hk ↦ hle k hk).not_gt hnum
  by_contra! hdisj
  exact hk.ne' (setIntegral_eq_zero_of_forall_eq_zero fun x ⟨y, hy, hx⟩ ↦ hx ▸ hfU fun hyU ↦
    notMem_empty y (hdisj ▸ ⟨hyU, mem_iUnion.mpr ⟨k, hy⟩⟩))

/-! ### 4. Canonical megatheorems and `@[megatheorem_corollary]` consequences -/

/-- **Liokumovich–Marques–Neves Weyl Law for the Volume Spectrum**
(Liokumovich–Marques–Neves, *Ann. of Math.* **187** (2018), 933–961, Thm. 1.1,
`doi:10.4007/annals.2018.187.3.7`): universal $a(n) > 0$ ($n \ge 2$) satisfy the Weyl law.
Justification: Requires >5,000 LOC of absent Almgren–Pitts min-max theory (pull-tight, Almgren
isomorphism, Lusternik–Schnirelmann bounds, Pitts regularity, curvature and Gromov–Guth bounds). -/
megatheorem liokumovich_marques_neves_weyl_law :
    ∃ a : ℕ → ℝ, (∀ n, 2 ≤ n → 0 < a n) ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M ↦ TangentSpace (𝓡 n) x)), HasVolumeSpectrumWeylLawAt (a n) g

/-- **Marques–Neves–Song Equidistribution of Minimal Hypersurfaces for Generic Metrics**
(Marques–Neves–Song, *Invent. Math.* **216** (2019), 421–443, Thm. 1.1,
`doi:10.1007/s00222-018-00850-5`): for $3 \le n \le 7$, generic metrics admit an equidistributed
sequence of closed connected smooth minimal hypersurfaces.
Justification: Requires >5,000 LOC of absent Almgren–Pitts min-max, Schoen–Simon regularity
($3 \le n \le 7$), White's bumpy-metric genericity, Morse-index bounds, and Weyl-law variation. -/
megatheorem marques_neves_song_equidistribution :
    ∀ (n : ℕ), 3 ≤ n → n ≤ 7 →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M],
        ∃ G : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M ↦ TangentSpace (𝓡 n) x)), IsCInfGenericMetricSet G ∧
          ∀ g ∈ G, ∃ surf : ℕ → Set M, (∀ k, IsClosedConnectedMinimalSubmanifold (𝓡 n)
            (WithMetric g) (n - 1) (toWithMetric g '' surf k)) ∧
            (∀ k, 0 < riemannianArea g (surf k)) ∧ (∀ k, riemannianHausdorffMeasure g ((n : ℝ) - 1)
              (toWithMetric g '' surf k) < ⊤) ∧ ∀ f : C(M, ℝ), Tendsto (fun N : ℕ ↦
              (∑ k ∈ Finset.range (N + 1), ∫ x in toWithMetric g '' surf k, f x.ofWithMetric
                ∂riemannianHausdorffMeasure g ((n : ℝ) - 1)) / (∑ k ∈ Finset.range (N + 1),
                  riemannianArea g (surf k))) atTop (𝓝 ((∫ x : WithMetric g, f x.ofWithMetric
                    ∂riemannianVolume (𝓡 n) (WithMetric g)) /
                  riemannianTotalVolume (𝓡 n) (WithMetric g)))

section MegatheoremCorollaries

/-- Positivity and universal Weyl law characterization of `volumeSpectrumWeylConstant`. -/
@[megatheorem_corollary] theorem volumeSpectrumWeylConstant_spec :
    (∀ n, 2 ≤ n → 0 < volumeSpectrumWeylConstant.{u} n) ∧ ∀ (n : ℕ), 2 ≤ n →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
          [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
          (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
            (fun x : M ↦ TangentSpace (𝓡 n) x)),
          HasVolumeSpectrumWeylLawAt (volumeSpectrumWeylConstant.{u} n) g := by
  have hex := liokumovich_marques_neves_weyl_law.{u}
  rw [show volumeSpectrumWeylConstant.{u} = Classical.choose hex from funext fun _ ↦
    dite_eq_left hex]; exact Classical.choose_spec hex

/-- **Irie–Marques–Neves Generic Density of Minimal Hypersurfaces**
(Irie–Marques–Neves, *Ann. of Math.* **187** (2018), 963–972, Thm. 1.1,
`doi:10.4007/annals.2018.187.3.8`): derived from `marques_neves_song_equidistribution`. -/
@[megatheorem_corollary] theorem irie_marques_neves_generic_density :
    ∀ (n : ℕ), 3 ≤ n → n ≤ 7 →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M],
        ∃ G : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M ↦ TangentSpace (𝓡 n) x)), IsCInfGenericMetricSet G ∧
          ∀ g ∈ G, Dense (⋃₀ {S : Set M | IsClosedConnectedMinimalSubmanifold (𝓡 n) (WithMetric g)
              (n - 1) (toWithMetric g '' S)}) := fun n hn_lo hn_hi M _ _ _ _ _ _ ↦
  let ⟨G, hG, hseq⟩ := marques_neves_song_equidistribution.{u} n hn_lo hn_hi M
  ⟨G, hG, fun g hg ↦ let ⟨_, hmin, hpos, _, hequi⟩ := hseq g hg
    (dense_minimal_hypersurfaces_of_equidistributed hpos hequi).mono
      (iUnion_subset fun k ↦ subset_sUnion_of_mem (hmin k))⟩

/-- Combined Weyl law, generic density, and equidistribution derived from
`liokumovich_marques_neves_weyl_law`, `marques_neves_song_equidistribution`, and
`dense_minimal_hypersurfaces_of_equidistributed`. -/
@[megatheorem_corollary] theorem liokumovich_marques_neves_weyl_and_equidistribution :
    (∃ a : ℕ → ℝ, (∀ n, 2 ≤ n → 0 < a n) ∧ ∀ (n : ℕ), 2 ≤ n →
        ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
          [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
          (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
            (fun x : M ↦ TangentSpace (𝓡 n) x)), HasVolumeSpectrumWeylLawAt (a n) g) ∧
    ∀ (n : ℕ), 3 ≤ n → n ≤ 7 →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M],
        ∃ G : Set (ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M ↦ TangentSpace (𝓡 n) x)), IsCInfGenericMetricSet G ∧ ∀ g ∈ G,
          Dense (⋃₀ {S : Set M | IsClosedConnectedMinimalSubmanifold (𝓡 n) (WithMetric g) (n - 1)
            (toWithMetric g '' S)}) ∧ ∃ surf : ℕ → Set M, (∀ k, IsClosedConnectedMinimalSubmanifold
              (𝓡 n) (WithMetric g) (n - 1) (toWithMetric g '' surf k)) ∧
            (∀ k, 0 < riemannianArea g (surf k)) ∧ (∀ k, riemannianHausdorffMeasure g ((n : ℝ) - 1)
              (toWithMetric g '' surf k) < ⊤) ∧ ∀ f : C(M, ℝ), Tendsto (fun N : ℕ ↦
              (∑ k ∈ Finset.range (N + 1), ∫ x in toWithMetric g '' surf k, f x.ofWithMetric
                ∂riemannianHausdorffMeasure g ((n : ℝ) - 1)) / (∑ k ∈ Finset.range (N + 1),
                  riemannianArea g (surf k))) atTop (𝓝 ((∫ x : WithMetric g, f x.ofWithMetric
                    ∂riemannianVolume (𝓡 n) (WithMetric g)) /
                  riemannianTotalVolume (𝓡 n) (WithMetric g))) :=
  ⟨liokumovich_marques_neves_weyl_law.{u}, fun n hn_lo hn_hi M _ _ _ _ _ _ ↦
    let ⟨G, hG, hseq⟩ := marques_neves_song_equidistribution.{u} n hn_lo hn_hi M
    ⟨G, hG, fun g hg ↦ let ⟨surf, hmin, hpos, htop, hequi⟩ := hseq g hg
      ⟨(dense_minimal_hypersurfaces_of_equidistributed hpos hequi).mono
        (iUnion_subset fun k ↦ subset_sUnion_of_mem (hmin k)), surf, hmin, hpos, htop, hequi⟩⟩⟩

variable {n : ℕ} (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
private theorem nonempty_of_generic {G : Set (ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M ↦ TangentSpace (𝓡 n) x))}
    (hG : IsCInfGenericMetricSet G) : G.Nonempty :=
  let ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓡 n) (n := (⊤ : ℕ∞))
    (F := EuclideanSpace ℝ (Fin n)) (E := fun x : M ↦ TangentSpace (𝓡 n) x)
  hG.isCInfDenseMetricSet.nonempty_of_metric g₀

/-- Combined Irie–Marques–Neves generic density and Marques–Neves–Song equidistribution on closed
connected smooth `n`-manifolds (`3 ≤ n ≤ 7`). -/
@[megatheorem_corollary] theorem generic_dense_and_equidistributed_minimal_hypersurfaces
    (hn_lo : 3 ≤ n) (hn_hi : n ≤ 7) :
    IsCInfGenericMetricSet {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x) | Dense (⋃₀ {S : Set M |
          IsClosedConnectedMinimalSubmanifold (𝓡 n) (WithMetric g) (n - 1)
            (toWithMetric g '' S)})} ∧
    (∃ g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x), Dense (⋃₀ {S : Set M |
          IsClosedConnectedMinimalSubmanifold (𝓡 n) (WithMetric g) (n - 1)
            (toWithMetric g '' S)})) ∧
    (∃ (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x)) (surf : ℕ → Set M),
      (∀ k, IsClosedConnectedMinimalSubmanifold (𝓡 n) (WithMetric g) (n - 1)
        (toWithMetric g '' surf k)) ∧ (∀ k, 0 < riemannianArea g (surf k)) ∧
      (∀ k, riemannianHausdorffMeasure g ((n : ℝ) - 1) (toWithMetric g '' surf k) < ⊤) ∧
      ∀ f : C(M, ℝ), Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (N + 1), ∫ x in toWithMetric g ''
          surf k, f x.ofWithMetric ∂riemannianHausdorffMeasure g ((n : ℝ) - 1)) /
        (∑ k ∈ Finset.range (N + 1), riemannianArea g (surf k))) atTop (𝓝 ((∫ x : WithMetric g,
          f x.ofWithMetric ∂riemannianVolume (𝓡 n) (WithMetric g)) /
        riemannianTotalVolume (𝓡 n) (WithMetric g)))) :=
  let ⟨G, hG, hseq⟩ := marques_neves_song_equidistribution.{u} n hn_lo hn_hi M
  let ⟨g, hg⟩ := nonempty_of_generic M hG
  let ⟨surf, hmin, hpos, htop, hequi⟩ := hseq g hg
  have hdense (g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)) (hg' : g' ∈ G) :
      Dense (⋃₀ {S : Set M | IsClosedConnectedMinimalSubmanifold (𝓡 n) (WithMetric g') (n - 1)
        (toWithMetric g' '' S)}) :=
    let ⟨_, hmin', hpos', _, hequi'⟩ := hseq g' hg'
    (dense_minimal_hypersurfaces_of_equidistributed hpos' hequi').mono
      (iUnion_subset fun k ↦ subset_sUnion_of_mem (hmin' k))
  ⟨hG.mono hdense, ⟨g, hdense g hg⟩, g, surf, hmin, hpos, htop, hequi⟩

/-- **Irie–Marques–Neves volume-spectrum strictness and metric rigidity:** on a closed connected
smooth `n`-manifold (`2 ≤ n`), pointwise `g₁ ≤ g₂` with `g₁ ≠ g₂` forces
$\omega_p(M, g_1) < \omega_p(M, g_2)$ eventually, and equality along `(p_k)` forces `g₁ = g₂`. -/
@[megatheorem_corollary] theorem spectral_metric_rigidity_of_almgrenPittsWidth (hn2 : 2 ≤ n)
    {g₁ g₂ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)}
    (hle : ∀ x : M, ∀ v : TangentSpace (𝓡 n) x, g₁.inner x v v ≤ g₂.inner x v v) :
    (g₁ ≠ g₂ → ∃ Pstar : ℕ, 1 ≤ Pstar ∧ ∀ p : ℕ, Pstar ≤ p →
      almgrenPittsWidth g₁ p < almgrenPittsWidth g₂ p) ∧ (∀ seq : ℕ → ℕ, StrictMono seq →
      (∀ k : ℕ, almgrenPittsWidth g₁ (seq k) = almgrenPittsWidth g₂ (seq k)) → g₁ = g₂) := by
  have hstrict (hne : g₁ ≠ g₂) : ∃ Pstar : ℕ, 1 ≤ Pstar ∧
      ∀ p : ℕ, Pstar ≤ p → almgrenPittsWidth g₁ p < almgrenPittsWidth g₂ p := by
    have _ : Nonempty (WithMetric g₁) := ⟨toWithMetric g₁ (Classical.arbitrary M)⟩
    let a := volumeSpectrumWeylConstant.{u} n
    have hW1 := volumeSpectrumWeylConstant_spec.{u}.2 n hn2 M g₁
    have hW2 := volumeSpectrumWeylConstant_spec.{u}.2 n hn2 M g₂
    rw [hasVolumeSpectrumWeylLawAt_iff, finrank_euclideanSpace_fin] at hW1 hW2
    let V₁ := riemannianTotalVolume (𝓡 n) (WithMetric g₁) ^ (((n : ℝ) - 1) / (n : ℝ))
    let V₂ := riemannianTotalVolume (𝓡 n) (WithMetric g₂) ^ (((n : ℝ) - 1) / (n : ℝ))
    have hrp : V₁ < V₂ := Real.rpow_lt_rpow riemannianTotalVolume_pos.le
      (riemannianTotalVolume_lt_of_metric_le_of_ne hle hne) (div_pos (by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2; linarith) (by positivity))
    obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp ((hW2.sub hW1).eventually (isOpen_Ioi.mem_nhds
      (by nlinarith [volumeSpectrumWeylConstant_spec.{u}.1 n hn2] : 0 < a * V₂ - a * V₁)))
    refine ⟨max 1 P₀, le_max_left _ _, fun p hp ↦ ?_⟩
    have hpos := hP₀ p ((le_max_right 1 P₀).trans hp); rw [← sub_mul] at hpos
    linarith [pos_of_mul_pos_left hpos (Real.rpow_pos_of_pos (by exact_mod_cast
      ((le_max_left 1 P₀).trans hp) : (0 : ℝ) < p) (-(1 : ℝ) / (n : ℝ))).le]
  exact ⟨hstrict, fun seq hseq heq ↦ by
    by_contra hne; obtain ⟨P, _, hP⟩ := hstrict hne; linarith [hP (seq P) (hseq.id_le P), heq P]⟩
end MegatheoremCorollaries
end PaperLib.Geometry.MinimalSurface.VolumeSpectrum
end
