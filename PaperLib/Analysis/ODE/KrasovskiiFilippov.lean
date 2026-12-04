/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Krasovskii and Filippov Set-Valued Regularizations and Measurable Selection Equivalence

This module develops the Krasovskii and Filippov set-valued regularizations of possibly
discontinuous vector fields and proves the Buckdahn–Ouknine–Quincampoix measurable regularization
theorem together with Lebesgue-point inclusion:

1. **Krasovskii set-valued regularization** (`ODE.krasovskiiMap`): intersection of closed convex
   hulls on shrinking open balls, pointwise inclusion `f x ∈ krasovskiiMap f x`, nonemptiness,
   closedness, convexity, closed graph, local boundedness and Marchaud regularity for locally
   bounded maps, singleton collapse at continuity points, and linear-growth preservation.
2. **Filippov set-valued regularization** (`ODE.filippovMap`): intersection over shrinking open
   balls modulo `μ`-null sets, inclusion in `ODE.krasovskiiMap`, `μ`-almost-everywhere congruence,
   closedness, convexity, closed graph, local boundedness, singleton collapse at continuity points
   for open-positive measures, and `μ`-almost-everywhere linear-growth preservation.
3. **Buckdahn–Ouknine–Quincampoix regularization theorem** (`ODE.filippovNullSet`,
   `ODE.ae_mem_filippovMap`, `ODE.isMarchaudMap_filippovMap`, `ODE.filippovMap_subset_of_ae_mem`,
   `ODE.exists_measurable_ae_eq_krasovskiiMap_eq_filippovMap`): universal countable-basis null-set
   representation, almost-everywhere membership `f x ∈ filippovMap μ f x`, Effros measurability of
   closed-graph maps on proper spaces, Marchaud regularity and minimality of `ODE.filippovMap`, and
   existence of a Borel-measurable `μ`-almost-everywhere modification `f_tilde` whose Krasovskii
   map coincides everywhere with `filippovMap μ f`.
4. **Lebesgue-point inclusion and separating witnesses**
   (`ODE.mem_filippovMap_of_integrableAtFilter_tendsto_average_norm_sub`,
   `ODE.mem_filippovMap_of_tendsto_average_norm_sub`,
   `ODE.filippovMap_indicator_singleton_zero_and_krasovskiiMap`,
   `ODE.filippovMap_planar_switching_and_krasovskiiMap`,
   `ODE.not_isLocallyBoundedSetValued_krasovskiiMap_and_filippovMap_inv`): inclusion
   `f x ∈ filippovMap μ f x` at Lebesgue points of locally integrable fields, one-dimensional and
   planar separating witnesses between `ODE.filippovMap` and `ODE.krasovskiiMap`, and sharpness of
   local boundedness.

## Main declarations

- `ODE.krasovskiiMap`, `ODE.self_mem_krasovskiiMap`, `ODE.krasovskiiMap_nonempty`,
  `ODE.isClosed_krasovskiiMap`, `ODE.convex_krasovskiiMap`,
  `ODE.hasClosedGraphSetValued_krasovskiiMap`, `ODE.isLocallyBoundedSetValued_krasovskiiMap`,
  `ODE.isMarchaudMap_krasovskiiMap`, `ODE.krasovskiiMap_eq_singleton_of_continuousAt`,
  `ODE.norm_le_of_mem_krasovskiiMap`.
- `ODE.filippovMap`, `ODE.filippovMap_subset_krasovskiiMap`, `ODE.filippovMap_congr_ae`,
  `ODE.isClosed_filippovMap`, `ODE.convex_filippovMap`,
  `ODE.hasClosedGraphSetValued_filippovMap`, `ODE.isLocallyBoundedSetValued_filippovMap`,
  `ODE.filippovMap_eq_singleton_of_continuousAt`, `ODE.norm_le_of_mem_filippovMap`.
- `ODE.HasClosedGraphSetValued.isEffrosMeasurable`, `ODE.filippovNullSet`,
  `ODE.measurableSet_filippovNullSet`, `ODE.measure_filippovNullSet`,
  `ODE.filippovMap_eq_iInter_filippovNullSet`, `ODE.exists_measurableSet_null_filippovMap_eq`,
  `ODE.ae_mem_filippovMap`, `ODE.filippovMap_nonempty`, `ODE.isMarchaudMap_filippovMap`,
  `ODE.filippovMap_subset_of_ae_mem`,
  `ODE.exists_measurable_ae_eq_krasovskiiMap_eq_filippovMap`.
- `ODE.mem_filippovMap_of_integrableAtFilter_tendsto_average_norm_sub`,
  `ODE.mem_filippovMap_of_tendsto_average_norm_sub`,
  `ODE.filippovMap_indicator_singleton_zero_and_krasovskiiMap`,
  `ODE.filippovMap_planar_switching_and_krasovskiiMap`,
  `ODE.not_isLocallyBoundedSetValued_krasovskiiMap_and_filippovMap_inv`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ODE

/-! ## 1. Krasovskii Set-Valued Regularization -/

section KrasovskiiBasic

variable {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]

/-- The *Krasovskii set-valued regularization* of `f : E → F` at `x : E`: the intersection over all
radii `δ > 0` of the closed `ℝ`-convex hull of `f '' Metric.ball x δ`. -/
def krasovskiiMap (f : E → F) (x : E) : Set F :=
  ⋂ δ > (0 : ℝ), closure (convexHull ℝ (f '' Metric.ball x δ))

/-- Definitional unfolding of `ODE.krasovskiiMap`. -/
theorem krasovskiiMap_def (f : E → F) (x : E) :
    krasovskiiMap f x = ⋂ δ > (0 : ℝ), closure (convexHull ℝ (f '' Metric.ball x δ)) :=
  rfl

@[simp, grind =]
theorem mem_krasovskiiMap_iff {f : E → F} {x : E} {z : F} :
    z ∈ krasovskiiMap f x ↔
      ∀ δ > (0 : ℝ), z ∈ closure (convexHull ℝ (f '' Metric.ball x δ)) := by
  simp [krasovskiiMap]

/-- Every point `x : E` satisfies `f x ∈ krasovskiiMap f x`. -/
theorem self_mem_krasovskiiMap (f : E → F) (x : E) : f x ∈ krasovskiiMap f x :=
  mem_krasovskiiMap_iff.mpr fun _ hδ ↦
    subset_closure (subset_convexHull ℝ _ (mem_image_of_mem f (mem_ball_self hδ)))

/-- Every fiber `krasovskiiMap f x` is nonempty. -/
theorem krasovskiiMap_nonempty (f : E → F) (x : E) : (krasovskiiMap f x).Nonempty :=
  ⟨f x, self_mem_krasovskiiMap f x⟩

/-- Every fiber `krasovskiiMap f x` is closed. -/
theorem isClosed_krasovskiiMap (f : E → F) (x : E) : IsClosed (krasovskiiMap f x) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

end KrasovskiiBasic

section KrasovskiiConvex

variable {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
  [ContinuousAdd F] [ContinuousConstSMul ℝ F]

private lemma convex_closure_of_convex {s : Set F} (hs : Convex ℝ s) : Convex ℝ (closure s) :=
  fun _ hx _ hy a b ha hb hab ↦
    map_mem_closure₂ (f := fun x' y' ↦ a • x' + b • y')
      ((continuous_fst.const_smul a).add (continuous_snd.const_smul b))
      hx hy fun _ hx' _ hy' ↦ hs hx' hy' ha hb hab

/-- When addition and scalar multiplication on `F` are continuous, every fiber `krasovskiiMap f x`
is convex. -/
theorem convex_krasovskiiMap (f : E → F) (x : E) : Convex ℝ (krasovskiiMap f x) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closure_of_convex (convex_convexHull ℝ _)

end KrasovskiiConvex

section KrasovskiiNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any map `f : E → E` on a real normed space, `krasovskiiMap f` has a closed graph. -/
theorem hasClosedGraphSetValued_krasovskiiMap (f : E → E) :
    HasClosedGraphSetValued (krasovskiiMap f) := by
  rw [hasClosedGraphSetValued_iff, ← closure_subset_iff_isClosed]
  rintro ⟨x, z⟩ hcl
  rw [Set.mem_ofPred_eq, mem_krasovskiiMap_iff]
  intro δ hδ; rw [Metric.mem_closure_iff]; intro ε hε
  have hopen : IsOpen (Metric.ball x (δ / 2) ×ˢ Metric.ball z (ε / 2)) :=
    isOpen_ball.prod isOpen_ball
  have hmem : (x, z) ∈ Metric.ball x (δ / 2) ×ˢ Metric.ball z (ε / 2) :=
    ⟨mem_ball_self (half_pos hδ), mem_ball_self (half_pos hε)⟩
  obtain ⟨⟨x', z'⟩, ⟨hx', hz'⟩, hz'K⟩ := mem_closure_iff.mp hcl _ hopen hmem
  have hz'cl : z' ∈ closure (convexHull ℝ (f '' Metric.ball x' (δ / 2))) :=
    mem_krasovskiiMap_iff.mp hz'K (δ / 2) (half_pos hδ)
  obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hz'cl (ε / 2) (half_pos hε)
  have hsub : Metric.ball x' (δ / 2) ⊆ Metric.ball x δ := fun y hy ↦ by
    rw [mem_ball] at hy hx' ⊢
    calc dist y x ≤ dist y x' + dist x' x := dist_triangle y x' x
      _ < δ / 2 + δ / 2 := add_lt_add hy hx'
      _ = δ := add_halves δ
  refine ⟨w, convexHull_mono (image_mono hsub) hw, ?_⟩
  rw [mem_ball] at hz'
  calc dist z w ≤ dist z z' + dist z' w := dist_triangle z z' w
    _ = dist z' z + dist z' w := by rw [dist_comm z z']
    _ < ε / 2 + ε / 2 := add_lt_add hz' hdist
    _ = ε := add_halves ε

/-- If `f : E → E` is locally bounded, then `krasovskiiMap f` is locally bounded as a set-valued
map. -/
theorem isLocallyBoundedSetValued_krasovskiiMap {f : E → E}
    (hf : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ‖f y‖ ≤ M) :
    IsLocallyBoundedSetValued (krasovskiiMap f) := by
  rw [isLocallyBoundedSetValued_iff]
  intro x
  obtain ⟨U, hU, M, hM⟩ := hf x
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball x (r / 2), ball_mem_nhds x (half_pos hr), M, fun y hy v hv ↦ ?_⟩
  have hv_cl : v ∈ closure (convexHull ℝ (f '' Metric.ball y (r / 2))) :=
    mem_krasovskiiMap_iff.mp hv (r / 2) (half_pos hr)
  have himg : f '' Metric.ball y (r / 2) ⊆ Metric.closedBall (0 : E) M := by
    rintro _ ⟨w, hw, rfl⟩
    have hwU : w ∈ U := hrU <| mem_ball.mpr <| by
      rw [mem_ball] at hw hy
      calc dist w x ≤ dist w y + dist y x := dist_triangle w y x
        _ < r / 2 + r / 2 := add_lt_add hw hy
        _ = r := add_halves r
    simpa [mem_closedBall, dist_zero_right] using hM w hwU
  have hv_ball : v ∈ Metric.closedBall (0 : E) M :=
    isClosed_closedBall.closure_subset_iff.mpr
      (convexHull_min himg (convex_closedBall (0 : E) M)) hv_cl
  simpa [mem_closedBall, dist_zero_right] using hv_ball

/-- If `f : E → E` is locally bounded on a real normed space, then `krasovskiiMap f` is a Marchaud
map. -/
theorem isMarchaudMap_krasovskiiMap {f : E → E}
    (hf : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ‖f y‖ ≤ M) :
    IsMarchaudMap (krasovskiiMap f) :=
  isMarchaudMap_iff.mpr
    ⟨krasovskiiMap_nonempty f, convex_krasovskiiMap f,
      hasClosedGraphSetValued_krasovskiiMap f, isLocallyBoundedSetValued_krasovskiiMap hf⟩

/-- At any continuity point `x` of `f : E → E`, `krasovskiiMap f x` collapses to `{f x}`. -/
theorem krasovskiiMap_eq_singleton_of_continuousAt {f : E → E} {x : E}
    (hf : ContinuousAt f x) : krasovskiiMap f x = {f x} := by
  refine Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr (self_mem_krasovskiiMap f x))
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf ε hε
  have himg : f '' Metric.ball x δ ⊆ Metric.closedBall (f x) ε := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_closedBall.mpr (hball (mem_ball.mp hy)).le
  have hz_ball : z ∈ Metric.closedBall (f x) ε :=
    isClosed_closedBall.closure_subset_iff.mpr
      (convexHull_min himg (convex_closedBall (f x) ε)) (mem_krasovskiiMap_iff.mp hz δ hδ)
  exact mem_closedBall.mp hz_ball

/-- Linear growth of `f : E → E` (`‖f y‖ ≤ K * (1 + ‖y‖)` with `0 ≤ K`) transfers to every element
of `krasovskiiMap f x`. -/
theorem norm_le_of_mem_krasovskiiMap {f : E → E} {K : ℝ} (hK : 0 ≤ K)
    (hlin : ∀ y : E, ‖f y‖ ≤ K * (1 + ‖y‖)) (x : E) {z : E}
    (hz : z ∈ krasovskiiMap f x) : ‖z‖ ≤ K * (1 + ‖x‖) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hK1 : 0 < K + 1 := by linarith
  let δ : ℝ := ε / (K + 1)
  have hδ : 0 < δ := div_pos hε hK1
  have himg : f '' Metric.ball x δ ⊆ Metric.closedBall (0 : E) (K * (1 + ‖x‖) + ε) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball, dist_eq_norm] at hy
    have hy_norm : ‖y‖ ≤ ‖x‖ + δ := by linarith [norm_sub_norm_le y x]
    have hKδ : K * δ ≤ ε := by
      calc K * δ ≤ (K + 1) * (ε / (K + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ε := mul_div_cancel₀ ε hK1.ne'
    have hfy : ‖f y‖ ≤ K * (1 + ‖x‖) + ε := by
      calc ‖f y‖ ≤ K * (1 + ‖y‖) := hlin y
        _ ≤ K * (1 + (‖x‖ + δ)) := mul_le_mul_of_nonneg_left (by linarith) hK
        _ = K * (1 + ‖x‖) + K * δ := by ring
        _ ≤ K * (1 + ‖x‖) + ε := by linarith
    simpa [mem_closedBall, dist_zero_right] using hfy
  have hz_ball : z ∈ Metric.closedBall (0 : E) (K * (1 + ‖x‖) + ε) :=
    isClosed_closedBall.closure_subset_iff.mpr
      (convexHull_min himg (convex_closedBall (0 : E) _)) (mem_krasovskiiMap_iff.mp hz δ hδ)
  simpa [mem_closedBall, dist_zero_right] using hz_ball

end KrasovskiiNormed

/-! ## 2. Filippov Set-Valued Regularization -/

section FilippovBasic

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [TopologicalSpace F]
  [AddCommMonoid F] [Module ℝ F]

/-- The *Filippov set-valued regularization* of `f : E → F` relative to a measure `μ` on `E` at
`x : E`: the intersection over all radii `δ > 0` and all `μ`-null sets `N` of the closed `ℝ`-convex
hull of `f '' (Metric.ball x δ \ N)`. -/
def filippovMap (μ : Measure E) (f : E → F) (x : E) : Set F :=
  ⋂ δ > (0 : ℝ), ⋂ (N : Set E) (_ : μ N = 0),
    closure (convexHull ℝ (f '' (Metric.ball x δ \ N)))

/-- Definitional unfolding of `ODE.filippovMap`. -/
theorem filippovMap_def (μ : Measure E) (f : E → F) (x : E) :
    filippovMap μ f x =
      ⋂ δ > (0 : ℝ), ⋂ (N : Set E) (_ : μ N = 0),
        closure (convexHull ℝ (f '' (Metric.ball x δ \ N))) :=
  rfl

@[simp, grind =]
theorem mem_filippovMap_iff {μ : Measure E} {f : E → F} {x : E} {z : F} :
    z ∈ filippovMap μ f x ↔
      ∀ δ > (0 : ℝ), ∀ N : Set E, μ N = 0 →
        z ∈ closure (convexHull ℝ (f '' (Metric.ball x δ \ N))) := by
  simp [filippovMap]

/-- Every Filippov fiber is contained in the corresponding Krasovskii fiber. -/
theorem filippovMap_subset_krasovskiiMap (μ : Measure E) (f : E → F) (x : E) :
    filippovMap μ f x ⊆ krasovskiiMap f x := fun _ hz ↦
  mem_krasovskiiMap_iff.mpr fun δ hδ ↦ by
    simpa using mem_filippovMap_iff.mp hz δ hδ ∅ measure_empty

private lemma filippovMap_subset_of_ae_eq {μ : Measure E} {f g : E → F}
    (hfg : f =ᵐ[μ] g) (x : E) : filippovMap μ f x ⊆ filippovMap μ g x := by
  intro z hz
  rw [mem_filippovMap_iff] at hz ⊢
  intro δ hδ N hN
  let N₀ : Set E := {y : E | f y ≠ g y}
  have hN₀ : μ N₀ = 0 := ae_iff.mp hfg
  have hNN₀ : μ (N ∪ N₀) = 0 := measure_union_null hN hN₀
  have himg : f '' (Metric.ball x δ \ (N ∪ N₀)) ⊆ g '' (Metric.ball x δ \ N) := by
    rintro _ ⟨y, ⟨hy_ball, hy_not⟩, rfl⟩
    rw [mem_union, not_or] at hy_not
    have hy_eq : f y = g y := not_ne_iff.mp hy_not.2
    exact ⟨y, ⟨hy_ball, hy_not.1⟩, hy_eq.symm⟩
  exact closure_mono (convexHull_mono himg) (hz δ hδ (N ∪ N₀) hNN₀)

/-- `ODE.filippovMap` is invariant under `μ`-almost-everywhere modification of `f`. -/
theorem filippovMap_congr_ae {μ : Measure E} {f g : E → F}
    (hfg : f =ᵐ[μ] g) (x : E) : filippovMap μ f x = filippovMap μ g x :=
  Subset.antisymm (filippovMap_subset_of_ae_eq hfg x) (filippovMap_subset_of_ae_eq hfg.symm x)

/-- Every fiber `filippovMap μ f x` is closed. -/
theorem isClosed_filippovMap (μ : Measure E) (f : E → F) (x : E) :
    IsClosed (filippovMap μ f x) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_closure

end FilippovBasic

section FilippovConvex

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [TopologicalSpace F]
  [AddCommMonoid F] [Module ℝ F] [ContinuousAdd F] [ContinuousConstSMul ℝ F]

/-- When addition and scalar multiplication on `F` are continuous, every fiber `filippovMap μ f x`
is convex. -/
theorem convex_filippovMap (μ : Measure E) (f : E → F) (x : E) :
    Convex ℝ (filippovMap μ f x) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
    convex_closure_of_convex (convex_convexHull ℝ _)

end FilippovConvex

section FilippovNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- For any measure `μ` and map `f : E → E` on a real normed space, `filippovMap μ f` has a closed
graph. -/
theorem hasClosedGraphSetValued_filippovMap (μ : Measure E) (f : E → E) :
    HasClosedGraphSetValued (filippovMap μ f) := by
  rw [hasClosedGraphSetValued_iff, ← closure_subset_iff_isClosed]
  rintro ⟨x, z⟩ hcl
  rw [Set.mem_ofPred_eq, mem_filippovMap_iff]
  intro δ hδ N hN; rw [Metric.mem_closure_iff]; intro ε hε
  have hopen : IsOpen (Metric.ball x (δ / 2) ×ˢ Metric.ball z (ε / 2)) :=
    isOpen_ball.prod isOpen_ball
  have hmem : (x, z) ∈ Metric.ball x (δ / 2) ×ˢ Metric.ball z (ε / 2) :=
    ⟨mem_ball_self (half_pos hδ), mem_ball_self (half_pos hε)⟩
  obtain ⟨⟨x', z'⟩, ⟨hx', hz'⟩, hz'F⟩ := mem_closure_iff.mp hcl _ hopen hmem
  have hz'cl : z' ∈ closure (convexHull ℝ (f '' (Metric.ball x' (δ / 2) \ N))) :=
    mem_filippovMap_iff.mp hz'F (δ / 2) (half_pos hδ) N hN
  obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hz'cl (ε / 2) (half_pos hε)
  have hsub : Metric.ball x' (δ / 2) \ N ⊆ Metric.ball x δ \ N :=
    sdiff_subset_sdiff (fun y hy ↦ by
      rw [mem_ball] at hy hx' ⊢
      calc dist y x ≤ dist y x' + dist x' x := dist_triangle y x' x
        _ < δ / 2 + δ / 2 := add_lt_add hy hx'
        _ = δ := add_halves δ) Subset.rfl
  refine ⟨w, convexHull_mono (image_mono hsub) hw, ?_⟩
  rw [mem_ball] at hz'
  calc dist z w ≤ dist z z' + dist z' w := dist_triangle z z' w
    _ = dist z' z + dist z' w := by rw [dist_comm z z']
    _ < ε / 2 + ε / 2 := add_lt_add hz' hdist
    _ = ε := add_halves ε

/-- If `f : E → E` is locally bounded, then `filippovMap μ f` is locally bounded. -/
theorem isLocallyBoundedSetValued_filippovMap (μ : Measure E) {f : E → E}
    (hf : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ‖f y‖ ≤ M) :
    IsLocallyBoundedSetValued (filippovMap μ f) := by
  rw [isLocallyBoundedSetValued_iff]
  intro x
  obtain ⟨U, hU, M, hM⟩ := isLocallyBoundedSetValued_iff.mp
    (isLocallyBoundedSetValued_krasovskiiMap hf) x
  exact ⟨U, hU, M, fun y hy v hv ↦ hM y hy v (filippovMap_subset_krasovskiiMap μ f y hv)⟩

/-- `μ`-almost-everywhere linear growth of `f : E → E` (`‖f y‖ ≤ K * (1 + ‖y‖)` `μ`-a.e. with
`0 ≤ K`) transfers to every element of `filippovMap μ f x`. -/
theorem norm_le_of_mem_filippovMap {μ : Measure E} {f : E → E} {K : ℝ} (hK : 0 ≤ K)
    (hlin : ∀ᵐ y ∂μ, ‖f y‖ ≤ K * (1 + ‖y‖)) (x : E) {z : E}
    (hz : z ∈ filippovMap μ f x) : ‖z‖ ≤ K * (1 + ‖x‖) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hK1 : 0 < K + 1 := by linarith
  let δ : ℝ := ε / (K + 1)
  have hδ : 0 < δ := div_pos hε hK1
  let N₀ : Set E := {y : E | ¬ ‖f y‖ ≤ K * (1 + ‖y‖)}
  have hN₀ : μ N₀ = 0 := ae_iff.mp hlin
  have himg : f '' (Metric.ball x δ \ N₀) ⊆ Metric.closedBall (0 : E) (K * (1 + ‖x‖) + ε) := by
    rintro _ ⟨y, ⟨hy, hyN₀⟩, rfl⟩
    have hy_lin : ‖f y‖ ≤ K * (1 + ‖y‖) := not_not.mp hyN₀
    rw [mem_ball, dist_eq_norm] at hy
    have hy_norm : ‖y‖ ≤ ‖x‖ + δ := by linarith [norm_sub_norm_le y x]
    have hKδ : K * δ ≤ ε := by
      calc K * δ ≤ (K + 1) * (ε / (K + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ε := mul_div_cancel₀ ε hK1.ne'
    have hfy : ‖f y‖ ≤ K * (1 + ‖x‖) + ε := by
      calc ‖f y‖ ≤ K * (1 + ‖y‖) := hy_lin
        _ ≤ K * (1 + (‖x‖ + δ)) := mul_le_mul_of_nonneg_left (by linarith) hK
        _ = K * (1 + ‖x‖) + K * δ := by ring
        _ ≤ K * (1 + ‖x‖) + ε := by linarith
    simpa [mem_closedBall, dist_zero_right] using hfy
  have hz_ball : z ∈ Metric.closedBall (0 : E) (K * (1 + ‖x‖) + ε) :=
    isClosed_closedBall.closure_subset_iff.mpr
      (convexHull_min himg (convex_closedBall (0 : E) _))
      (mem_filippovMap_iff.mp hz δ hδ N₀ hN₀)
  simpa [mem_closedBall, dist_zero_right] using hz_ball

/-- When `μ` assigns positive measure to nonempty open sets, `filippovMap μ f x` collapses to
`{f x}` at every continuity point `x` of `f`. -/
theorem filippovMap_eq_singleton_of_continuousAt {μ : Measure E} [μ.IsOpenPosMeasure]
    {f : E → E} {x : E} (hf : ContinuousAt f x) : filippovMap μ f x = {f x} := by
  refine Subset.antisymm
    ((filippovMap_subset_krasovskiiMap μ f x).trans
      (krasovskiiMap_eq_singleton_of_continuousAt hf).subset)
    (singleton_subset_iff.mpr <| mem_filippovMap_iff.mpr fun δ hδ N hN ↦ ?_)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hf ε hε
  let r : ℝ := min δ η
  have hr : 0 < r := lt_min hδ hη
  have hpos : 0 < μ (Metric.ball x r \ N) := by
    rw [measure_sdiff_null hN]
    exact isOpen_ball.measure_pos μ (nonempty_ball.mpr hr)
  obtain ⟨y, hyr, hyN⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨f y, subset_convexHull ℝ _ ⟨y, ⟨ball_subset_ball (min_le_left δ η) hyr, hyN⟩, rfl⟩, ?_⟩
  rw [dist_comm]
  exact hball ((mem_ball.mp hyr).trans_le (min_le_right δ η))

end FilippovNormed

/-! ## 3. Buckdahn–Ouknine–Quincampoix Regularization Theorem -/

section EffrosClosedGraph

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- On a proper real normed space whose open sets are measurable, every set-valued map with a
closed graph is Effros measurable. -/
theorem HasClosedGraphSetValued.isEffrosMeasurable {H : E → Set E}
    (hH : HasClosedGraphSetValued H) : IsEffrosMeasurable H := by
  rw [isEffrosMeasurable_iff]
  intro U hU
  let K : ℕ → Set E := fun n ↦
    Metric.closedBall (0 : E) n \ Metric.thickening (1 / ((n : ℝ) + 1)) Uᶜ
  have hU_eq : U = ⋃ n : ℕ, K n := by
    ext v
    simp only [K, mem_iUnion, Set.mem_sdiff, mem_closedBall, dist_zero_right]
    constructor
    · intro hvU
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU v hvU
      obtain ⟨n₁, hn₁⟩ := exists_nat_ge ‖v‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hr
      let m : ℕ := max n₁ n₂
      refine ⟨m, hn₁.trans (Nat.cast_le.mpr (le_max_left n₁ n₂)), ?_⟩
      rw [Metric.mem_thickening_iff]
      rintro ⟨w, hwUc, hvw⟩
      have hlt : 1 / ((m : ℝ) + 1) < r := by
        have hle : (n₂ : ℝ) + 1 ≤ (m : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right (le_max_right n₁ n₂) 1
        exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hn₂
      exact hwUc (hrU (mem_ball.mpr (by rw [dist_comm]; exact hvw.trans hlt)))
    · rintro ⟨n, _, hnot⟩
      by_contra hvU
      exact hnot (Metric.mem_thickening_iff.mpr ⟨v, mem_compl hvU, by
        rw [dist_self]; positivity⟩)
  rw [hU_eq, SetValuedMap.preimage_iUnion]
  refine MeasurableSet.iUnion fun n ↦ IsClosed.measurableSet ?_
  have hKn_compact : IsCompact (K n) :=
    (isCompact_closedBall (0 : E) n).of_isClosed_subset
      (isClosed_closedBall.sdiff Metric.isOpen_thickening) Set.sdiff_subset
  rw [← isSeqClosed_iff_isClosed]
  intro xs x hxs hlim
  choose vs hvs_H hvs_K using fun m ↦ SetValuedMap.mem_preimage_iff.mp (hxs m)
  obtain ⟨v, hvK, φ, hφ, hv_lim⟩ := hKn_compact.tendsto_subseq hvs_K
  exact SetValuedMap.mem_preimage_iff.mpr
    ⟨v, hH.mem_of_tendsto (hlim.comp hφ.tendsto_atTop) hv_lim (fun m ↦ hvs_H (φ m)), hvK⟩

end EffrosClosedGraph

section UniversalNullSet

/-- The *universal Filippov null set* associated with `μ` and `f : E → E` on a second-countable
space `E`: the union of all `U ∩ f ⁻¹' W` of `μ`-measure zero as `U, W` range over
`TopologicalSpace.countableBasis E`. -/
noncomputable def filippovNullSet {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] (μ : Measure E) (f : E → E) : Set E :=
  ⋃ U ∈ countableBasis E, ⋃ W ∈ countableBasis E, ⋃ (_ : μ (U ∩ f ⁻¹' W) = 0), U ∩ f ⁻¹' W

/-- Definitional unfolding of `ODE.filippovNullSet`. -/
theorem filippovNullSet_def {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] (μ : Measure E) (f : E → E) :
    filippovNullSet μ f =
      ⋃ U ∈ countableBasis E, ⋃ W ∈ countableBasis E, ⋃ (_ : μ (U ∩ f ⁻¹' W) = 0), U ∩ f ⁻¹' W :=
  rfl

@[simp, grind =]
theorem mem_filippovNullSet_iff {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] {μ : Measure E} {f : E → E} {y : E} :
    y ∈ filippovNullSet μ f ↔
      ∃ U ∈ countableBasis E, ∃ W ∈ countableBasis E,
        μ (U ∩ f ⁻¹' W) = 0 ∧ y ∈ U ∧ f y ∈ W := by
  simp only [filippovNullSet, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]

/-- The universal Filippov null set has `μ`-measure zero. -/
theorem measure_filippovNullSet {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] (μ : Measure E) (f : E → E) :
    μ (filippovNullSet μ f) = 0 := by
  rw [filippovNullSet_def]
  refine (measure_biUnion_null_iff (countable_countableBasis E)).mpr fun U _ ↦ ?_
  refine (measure_biUnion_null_iff (countable_countableBasis E)).mpr fun W _ ↦ ?_
  exact measure_iUnion_null fun h ↦ h

/-- When `E` has measurable open sets and `f : E → E` is measurable, `filippovNullSet μ f` is a
measurable set. -/
theorem measurableSet_filippovNullSet {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) {f : E → E}
    (hf : Measurable f) : MeasurableSet (filippovNullSet μ f) := by
  rw [filippovNullSet_def]
  refine MeasurableSet.biUnion (countable_countableBasis E) fun U hU ↦ ?_
  refine MeasurableSet.biUnion (countable_countableBasis E) fun W hW ↦ ?_
  by_cases h0 : μ (U ∩ f ⁻¹' W) = 0
  · simp only [h0, iUnion_true]
    exact (isOpen_of_mem_countableBasis hU).measurableSet.inter
      (hf (isOpen_of_mem_countableBasis hW).measurableSet)
  · simp [h0]

/-- **Universal null-set representation of `ODE.filippovMap`**: on a second-countable topological
`ℝ`-module `E`, the uncountable intersection over all `μ`-null sets in `filippovMap μ f x` equals
the single-null-set intersection using `filippovNullSet μ f`. -/
theorem filippovMap_eq_iInter_filippovNullSet {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [AddCommMonoid E] [Module ℝ E] [ContinuousAdd E]
    [ContinuousConstSMul ℝ E] [MeasurableSpace E] (μ : Measure E) (f : E → E) (x : E) :
    filippovMap μ f x =
      ⋂ δ > (0 : ℝ), closure (convexHull ℝ (f '' (Metric.ball x δ \ filippovNullSet μ f))) := by
  refine Subset.antisymm
    (fun z hz ↦ mem_iInter₂.mpr fun δ hδ ↦
      mem_filippovMap_iff.mp hz δ hδ (filippovNullSet μ f) (measure_filippovNullSet μ f))
    (fun z hz ↦ mem_filippovMap_iff.mpr fun δ hδ N hN ↦ ?_)
  have hzδ : z ∈ closure (convexHull ℝ (f '' (Metric.ball x δ \ filippovNullSet μ f))) :=
    mem_iInter₂.mp hz δ hδ
  have himg : f '' (Metric.ball x δ \ filippovNullSet μ f) ⊆
      closure (convexHull ℝ (f '' (Metric.ball x δ \ N))) := by
    rintro _ ⟨y, ⟨hy_ball, hy_not⟩, rfl⟩
    refine closure_mono (subset_convexHull ℝ _) (mem_closure_iff.mpr fun O hO hfyO ↦ ?_)
    obtain ⟨U, hU_mem, hyU, hU_sub⟩ :=
      (isBasis_countableBasis E).exists_subset_of_mem_open hy_ball isOpen_ball
    obtain ⟨W, hW_mem, hfyW, hW_sub⟩ :=
      (isBasis_countableBasis E).exists_subset_of_mem_open hfyO hO
    have hpos : μ (U ∩ f ⁻¹' W) ≠ 0 := fun h0 ↦
      hy_not (mem_filippovNullSet_iff.mpr ⟨U, hU_mem, W, hW_mem, h0, hyU, hfyW⟩)
    have hsdiff_ne : μ ((U ∩ f ⁻¹' W) \ N) ≠ 0 := by rwa [measure_sdiff_null hN]
    obtain ⟨y', ⟨hy'U, hfy'W⟩, hy'N⟩ := nonempty_of_measure_ne_zero hsdiff_ne
    exact ⟨f y', hW_sub hfy'W, y', ⟨hU_sub hy'U, hy'N⟩, rfl⟩
  exact isClosed_closure.closure_subset_iff.mpr
    (convexHull_min himg (convex_closure_of_convex (convex_convexHull ℝ _))) hzδ

/-- Every point `x ∉ filippovNullSet μ f` satisfies `f x ∈ filippovMap μ f x`. -/
theorem mem_filippovMap_of_notMem_filippovNullSet {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [AddCommMonoid E] [Module ℝ E] [ContinuousAdd E]
    [ContinuousConstSMul ℝ E] [MeasurableSpace E] (μ : Measure E) (f : E → E) {x : E}
    (hx : x ∉ filippovNullSet μ f) : f x ∈ filippovMap μ f x := by
  rw [filippovMap_eq_iInter_filippovNullSet]
  exact mem_iInter₂.mpr fun _ hδ ↦
    subset_closure (subset_convexHull ℝ _ ⟨x, ⟨mem_ball_self hδ, hx⟩, rfl⟩)

/-- **Almost-everywhere inclusion**: on a second-countable topological `ℝ`-module `E` (in
particular, on any finite-dimensional real normed space), `f x ∈ filippovMap μ f x` holds for
`μ`-almost every `x : E`. -/
theorem ae_mem_filippovMap {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    [AddCommMonoid E] [Module ℝ E] [ContinuousAdd E] [ContinuousConstSMul ℝ E] [MeasurableSpace E]
    (μ : Measure E) (f : E → E) :
    ∀ᵐ x ∂μ, f x ∈ filippovMap μ f x := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_filippovNullSet μ f)] with x hx
  exact mem_filippovMap_of_notMem_filippovNullSet μ f hx

end UniversalNullSet

section BuckdahnOuknineQuincampoix

private lemma convex_thickening {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (ε : ℝ) : Convex ℝ (Metric.thickening ε s) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa using hy
  · obtain ⟨x₀, hx₀, hdx⟩ := Metric.mem_thickening_iff.mp hx
    obtain ⟨y₀, hy₀, hdy⟩ := Metric.mem_thickening_iff.mp hy
    refine Metric.mem_thickening_iff.mpr ⟨a • x₀ + b • y₀, hs hx₀ hy₀ ha hb hab, ?_⟩
    rw [dist_eq_norm] at hdx hdy ⊢
    have hsub : (a • x + b • y) - (a • x₀ + b • y₀) = a • (x - x₀) + b • (y - y₀) := by module
    rw [hsub]
    calc ‖a • (x - x₀) + b • (y - y₀)‖
        ≤ ‖a • (x - x₀)‖ + ‖b • (y - y₀)‖ := norm_add_le _ _
      _ = a * ‖x - x₀‖ + b * ‖y - y₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * ε + b * ε :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hdx ha_pos)
            (mul_le_mul_of_nonneg_left hdy.le hb)
      _ = (a + b) * ε := by ring
      _ = ε := by rw [hab, one_mul]

private lemma mem_of_forall_pos_mem_closure_thickening {E : Type*} [PseudoMetricSpace E]
    {s : Set E} (hs : IsClosed s) {z : E}
    (hz : ∀ ε > (0 : ℝ), z ∈ closure (Metric.thickening ε s)) : z ∈ s := by
  rw [← hs.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, hu, hzu⟩ :=
    Metric.mem_closure_iff.mp (hz (ε / 2) (half_pos hε)) (ε / 2) (half_pos hε)
  obtain ⟨w, hw, huw⟩ := Metric.mem_thickening_iff.mp hu
  refine ⟨w, hw, ?_⟩
  calc dist z w ≤ dist z u + dist u w := dist_triangle z u w
    _ < ε / 2 + ε / 2 := add_lt_add hzu huw
    _ = ε := add_halves ε

section FiniteDimRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- On a finite-dimensional real normed space with an open-positive measure `μ`, every fiber of
`filippovMap μ f` is nonempty whenever `f` is locally bounded. -/
theorem filippovMap_nonempty (μ : Measure E) [μ.IsOpenPosMeasure] {f : E → E}
    (hf : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ‖f y‖ ≤ M) (x : E) :
    (filippovMap μ f x).Nonempty := by
  obtain ⟨U, hU, M, hM⟩ := hf x
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℕ → ℝ := fun n ↦ min r₀ (1 / ((n : ℝ) + 1))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ lt_min hr₀ (by positivity)
  let C : ℕ → Set E := fun n ↦
    closure (convexHull ℝ (f '' (Metric.ball x (δ n) \ filippovNullSet μ f)))
  have hC_anti : ∀ n, C (n + 1) ⊆ C n := fun n ↦ by
    refine closure_mono (convexHull_mono (image_mono (sdiff_subset_sdiff (ball_subset_ball ?_)
      Subset.rfl)))
    refine min_le_min le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast Nat.le_succ (n + 1)
  have hC_ne : ∀ n, (C n).Nonempty := fun n ↦ by
    have hpos : 0 < μ (Metric.ball x (δ n) \ filippovNullSet μ f) := by
      rw [measure_sdiff_null (measure_filippovNullSet μ f)]
      exact isOpen_ball.measure_pos μ (nonempty_ball.mpr (hδ_pos n))
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨f y, subset_closure (subset_convexHull ℝ _ ⟨y, hy, rfl⟩)⟩
  have hC0_compact : IsCompact (C 0) := by
    have himg : f '' (Metric.ball x (δ 0) \ filippovNullSet μ f) ⊆ Metric.closedBall (0 : E) M := by
      rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
      have hyU : y ∈ U := hr₀U (ball_subset_ball (min_le_left _ _) hy)
      simpa [mem_closedBall, dist_zero_right] using hM y hyU
    exact (isCompact_closedBall (0 : E) M).of_isClosed_subset isClosed_closure
      (isClosed_closedBall.closure_subset_iff.mpr
        (convexHull_min himg (convex_closedBall (0 : E) M)))
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    hC_anti hC_ne hC0_compact (fun _ ↦ isClosed_closure)
  refine ⟨z, ?_⟩
  rw [filippovMap_eq_iInter_filippovNullSet]
  refine mem_iInter₂.mpr fun r hr ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  have hle : δ n ≤ r := (min_le_right r₀ _).trans hn.le
  exact closure_mono (convexHull_mono (image_mono
    (sdiff_subset_sdiff (ball_subset_ball hle) Subset.rfl))) (mem_iInter.mp hz n)

/-- **Marchaud regularity of `ODE.filippovMap`** (Buckdahn–Ouknine–Quincampoix): on a
finite-dimensional real normed space with an open-positive measure `μ`, `filippovMap μ f` is a
Marchaud map whenever `f` is locally bounded. -/
theorem isMarchaudMap_filippovMap (μ : Measure E) [μ.IsOpenPosMeasure] {f : E → E}
    (hf : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ‖f y‖ ≤ M) :
    IsMarchaudMap (filippovMap μ f) :=
  isMarchaudMap_iff.mpr
    ⟨filippovMap_nonempty μ hf, convex_filippovMap μ f,
      hasClosedGraphSetValued_filippovMap μ f, isLocallyBoundedSetValued_filippovMap μ hf⟩

/-- **Minimality of `ODE.filippovMap`** (Buckdahn–Ouknine–Quincampoix): on a finite-dimensional
real normed space, for any locally bounded `f : E → E` and any set-valued map `G : E → Set E` with
closed convex values and closed graph satisfying `f x ∈ G x` `μ`-almost everywhere, one has
`filippovMap μ f x ⊆ G x` for every `x : E`. -/
theorem filippovMap_subset_of_ae_mem {μ : Measure E} {f : E → E} {G : E → Set E}
    (hf : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ‖f y‖ ≤ M)
    (hG_closed : ∀ x : E, IsClosed (G x)) (hG_conv : ∀ x : E, Convex ℝ (G x))
    (hG_graph : HasClosedGraphSetValued G) (hae : ∀ᵐ x ∂μ, f x ∈ G x) (x : E) :
    filippovMap μ f x ⊆ G x := by
  intro z hz
  obtain ⟨U, hU, M, hM⟩ := hf x
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.mp hU
  let N₀ : Set E := {y : E | f y ∉ G y}
  have hN₀ : μ N₀ = 0 := ae_iff.mp hae
  refine mem_of_forall_pos_mem_closure_thickening (hG_closed x) fun ε hε ↦ ?_
  have hex_δ : ∃ δ > 0, δ ≤ r₀ ∧
      ∀ y : E, dist y x < δ → G y ∩ Metric.closedBall (0 : E) M ⊆ Metric.thickening ε (G x) := by
    by_contra h
    push Not at h
    have hseq : ∀ n : ℕ, ∃ y : E, dist y x < min r₀ (1 / ((n : ℝ) + 1)) ∧
        ∃ v ∈ G y ∩ Metric.closedBall (0 : E) M, v ∉ Metric.thickening ε (G x) := by
      intro n
      obtain ⟨y, hy, hsub⟩ := h (min r₀ (1 / ((n : ℝ) + 1)))
        (lt_min hr₀ (by positivity)) (min_le_left _ _)
      obtain ⟨v, hvG, hvnot⟩ := Set.not_subset.mp hsub
      exact ⟨y, hy, v, hvG, hvnot⟩
    choose ys hys vs hvs hvnot using hseq
    have hys_lim : Tendsto ys atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun n hn ↦ (hys n).trans_le ((min_le_right _ _).trans ?_)⟩
      have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      exact (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
    obtain ⟨v, _, φ, hφ, hv_lim⟩ :=
      (isCompact_closedBall (0 : E) M).tendsto_subseq fun n ↦ (hvs n).2
    have hv_mem : v ∈ G x :=
      hG_graph.mem_of_tendsto (hys_lim.comp hφ.tendsto_atTop) hv_lim fun n ↦ (hvs (φ n)).1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv_lim ε hε
    exact hvnot (φ N) (Metric.mem_thickening_iff.mpr ⟨v, hv_mem, hN N le_rfl⟩)
  obtain ⟨δ, hδ, hδr₀, hδ_sub⟩ := hex_δ
  have himg : f '' (Metric.ball x δ \ N₀) ⊆ closure (Metric.thickening ε (G x)) := by
    rintro _ ⟨y, ⟨hy, hyN₀⟩, rfl⟩
    have hyG : f y ∈ G y := not_not.mp hyN₀
    have hyM : f y ∈ Metric.closedBall (0 : E) M := by
      have hyU : y ∈ U := hr₀U (ball_subset_ball hδr₀ hy)
      simpa [mem_closedBall, dist_zero_right] using hM y hyU
    exact subset_closure (hδ_sub y (mem_ball.mp hy) ⟨hyG, hyM⟩)
  exact isClosed_closure.closure_subset_iff.mpr
    (convexHull_min himg (convex_closure_of_convex (convex_thickening (hG_conv x) ε)))
    (mem_filippovMap_iff.mp hz δ hδ N₀ hN₀)

end FiniteDimRegularization

section FiniteDimBorel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Existential Borel-measurable universal null-set representation of `ODE.filippovMap` for a
measurable map `f : E → E` on a finite-dimensional Borel space. -/
theorem exists_measurableSet_null_filippovMap_eq (μ : Measure E) {f : E → E}
    (hf : Measurable f) :
    ∃ N : Set E, MeasurableSet N ∧ μ N = 0 ∧
      ∀ x : E, filippovMap μ f x =
        ⋂ δ > (0 : ℝ), closure (convexHull ℝ (f '' (Metric.ball x δ \ N))) :=
  ⟨filippovNullSet μ f, measurableSet_filippovNullSet μ hf, measure_filippovNullSet μ f,
    filippovMap_eq_iInter_filippovNullSet μ f⟩

/-- **Buckdahn–Ouknine–Quincampoix measurable regularization theorem**: on a finite-dimensional
real normed Borel space with an open-positive measure `μ`, every measurable locally bounded map
`f : E → E` admits a Borel-measurable modification `f_tilde` such that `f_tilde =ᵐ[μ] f`,
`f_tilde x ∈ filippovMap μ f x` for all `x : E`, and `filippovMap μ f x = krasovskiiMap f_tilde x`
for all `x : E`. -/
theorem exists_measurable_ae_eq_krasovskiiMap_eq_filippovMap (μ : Measure E) [μ.IsOpenPosMeasure]
    {f : E → E} (hf_meas : Measurable f)
    (hf_bdd : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ‖f y‖ ≤ M) :
    ∃ f_tilde : E → E, Measurable f_tilde ∧ f_tilde =ᵐ[μ] f ∧
      (∀ x : E, f_tilde x ∈ filippovMap μ f x) ∧
      ∀ x : E, filippovMap μ f x = krasovskiiMap f_tilde x := by
  classical
  have hMarch : IsMarchaudMap (filippovMap μ f) := isMarchaudMap_filippovMap μ hf_bdd
  have hEffros : IsEffrosMeasurable (filippovMap μ f) :=
    (hasClosedGraphSetValued_filippovMap μ f).isEffrosMeasurable
  obtain ⟨φ, hφ_sel⟩ := exists_everywhereMeasurableSelection_of_isEffrosMeasurable
    (filippovMap_nonempty μ hf_bdd) (isClosed_filippovMap μ f) hEffros
  obtain ⟨hφ_meas, hφ_mem⟩ := isEverywhereMeasurableSelection_iff.mp hφ_sel
  let N : Set E := filippovNullSet μ f
  let f_tilde : E → E := Set.piecewise N φ f
  have hf_tilde_meas : Measurable f_tilde :=
    Measurable.piecewise (measurableSet_filippovNullSet μ hf_meas) hφ_meas hf_meas
  have hf_tilde_ae : f_tilde =ᵐ[μ] f := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_filippovNullSet μ f)] with x hx
    exact Set.piecewise_eq_of_notMem N φ f hx
  have hf_tilde_mem : ∀ x : E, f_tilde x ∈ filippovMap μ f x := fun x ↦ by
    by_cases hx : x ∈ N
    · simpa [f_tilde, Set.piecewise_eq_of_mem N φ f hx] using hφ_mem x
    · simpa [f_tilde, Set.piecewise_eq_of_notMem N φ f hx] using
        mem_filippovMap_of_notMem_filippovNullSet μ f hx
  refine ⟨f_tilde, hf_tilde_meas, hf_tilde_ae, hf_tilde_mem, fun x ↦ Subset.antisymm ?_ ?_⟩
  · exact (filippovMap_congr_ae hf_tilde_ae.symm x).subset.trans
      (filippovMap_subset_krasovskiiMap μ f_tilde x)
  · intro z hz
    refine mem_of_forall_pos_mem_closure_thickening (isClosed_filippovMap μ f x) fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hsub⟩ := hMarch.exists_delta_subset_thickening x hε
    have himg : f_tilde '' Metric.ball x δ ⊆
        closure (Metric.thickening ε (filippovMap μ f x)) := by
      rintro _ ⟨y, hy, rfl⟩
      exact subset_closure (hsub y (mem_ball.mp hy) (hf_tilde_mem y))
    exact isClosed_closure.closure_subset_iff.mpr
      (convexHull_min himg
        (convex_closure_of_convex (convex_thickening (convex_filippovMap μ f x) ε)))
      (mem_krasovskiiMap_iff.mp hz δ hδ)

end FiniteDimBorel

end BuckdahnOuknineQuincampoix

/-! ## 4. Lebesgue-Point Inclusion and Separating Witnesses -/

section LebesguePoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **Pointwise Lebesgue-point inclusion**: if `f : E → E` is Bochner integrable at `𝓝 x` relative
to a locally finite open-positive measure `μ` and the ball averages
`⨍ y in Metric.ball x δ, ‖f y - f x‖ ∂μ` tend to `0` as `δ ↓ 0`, then `f x ∈ filippovMap μ f x`. -/
theorem mem_filippovMap_of_integrableAtFilter_tendsto_average_norm_sub
    {μ : Measure E} [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]
    {f : E → E} {x : E} (hf : IntegrableAtFilter f (𝓝 x) μ)
    (hlim : Tendsto (fun δ : ℝ ↦ ⨍ y in Metric.ball x δ, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    f x ∈ filippovMap μ f x := by
  rw [mem_filippovMap_iff]
  intro δ hδ N hN
  refine closure_mono (subset_convexHull ℝ _) (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨U, hU, hfU⟩ := hf
  obtain ⟨V, hxV, hV_open, hV_fin⟩ := μ.exists_isOpen_measure_lt_top x
  have hUV : U ∩ V ∈ 𝓝 x := Filter.inter_mem hU (hV_open.mem_nhds hxV)
  obtain ⟨r₀, hr₀, hr₀UV⟩ := Metric.mem_nhds_iff.mp hUV
  have hev_avg : ∀ᶠ r in 𝓝[>] (0 : ℝ), ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ < ε :=
    (tendsto_order.mp hlim).2 ε hε
  have hev_r : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ min δ r₀ := Ioc_mem_nhdsGT (lt_min hδ hr₀)
  obtain ⟨r, hr_avg, hr_pos, hr_le⟩ := (hev_avg.and hev_r).exists
  have hr_ball_U : Metric.ball x r ⊆ U :=
    (ball_subset_ball (hr_le.trans (min_le_right δ r₀))).trans fun y hy ↦ (hr₀UV hy).1
  have hr_ball_V : Metric.ball x r ⊆ V :=
    (ball_subset_ball (hr_le.trans (min_le_right δ r₀))).trans fun y hy ↦ (hr₀UV hy).2
  have hμ_pos : μ (Metric.ball x r) ≠ 0 :=
    (isOpen_ball.measure_pos μ (nonempty_ball.mpr hr_pos)).ne'
  have hμ_fin : μ (Metric.ball x r) ≠ ∞ := ((measure_mono hr_ball_V).trans_lt hV_fin).ne
  have hint_diff : IntegrableOn (fun y ↦ ‖f y - f x‖) (Metric.ball x r) μ :=
    ((hfU.mono_set hr_ball_U).sub (integrableOn_const hμ_fin)).norm
  have hpos_le : 0 < μ ({y ∈ Metric.ball x r |
      ‖f y - f x‖ ≤ ⨍ z in Metric.ball x r, ‖f z - f x‖ ∂μ} \ N) := by
    rw [measure_sdiff_null hN]; exact measure_le_setAverage_pos hμ_pos hμ_fin hint_diff
  obtain ⟨y, ⟨hyr, hy_le⟩, hyN⟩ := nonempty_of_measure_ne_zero hpos_le.ne'
  refine ⟨f y, ⟨y, ⟨ball_subset_ball (hr_le.trans (min_le_left δ r₀)) hyr, hyN⟩, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]; exact hy_le.trans_lt hr_avg

/-- **Lebesgue-point inclusion**: for any locally integrable `f : E → E` relative to a locally
finite open-positive measure `μ`, if `⨍ y in Metric.ball x δ, ‖f y - f x‖ ∂μ → 0` as `δ ↓ 0`, then
`f x ∈ filippovMap μ f x`. -/
theorem mem_filippovMap_of_tendsto_average_norm_sub
    {μ : Measure E} [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]
    {f : E → E} {x : E} (hf : LocallyIntegrable f μ)
    (hlim : Tendsto (fun δ : ℝ ↦ ⨍ y in Metric.ball x δ, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    f x ∈ filippovMap μ f x :=
  mem_filippovMap_of_integrableAtFilter_tendsto_average_norm_sub (hf x) hlim

end LebesguePoints

section Witnesses

/-- **One-dimensional separating witness** on `ℝ`: for `f = Set.indicator {0} (fun _ ↦ (1 : ℝ))`,
the Filippov regularization at `0` discards the null singleton `{0}` to give
`filippovMap volume f 0 = {0}`, whereas `krasovskiiMap f 0 = Set.Icc 0 1`. -/
theorem filippovMap_indicator_singleton_zero_and_krasovskiiMap :
    let f : ℝ → ℝ := Set.indicator {(0 : ℝ)} (fun _ ↦ (1 : ℝ))
    filippovMap volume f 0 = {0} ∧
      krasovskiiMap f 0 = Set.Icc 0 1 ∧
      filippovMap volume f 0 ≠ krasovskiiMap f 0 ∧
      f 0 ∉ filippovMap volume f 0 := by
  dsimp only
  let f : ℝ → ℝ := Set.indicator {(0 : ℝ)} (fun _ ↦ (1 : ℝ))
  have hae : f =ᵐ[volume] (fun _ : ℝ ↦ (0 : ℝ)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    exact indicator_of_notMem hx _
  have hF : filippovMap volume f 0 = {0} := by
    rw [filippovMap_congr_ae hae 0, filippovMap_eq_singleton_of_continuousAt continuousAt_const]
  have hK : krasovskiiMap f 0 = Set.Icc 0 1 := by
    refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ mem_krasovskiiMap_iff.mpr fun δ hδ ↦ ?_)
    · have himg : f '' Metric.ball (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
        rintro _ ⟨y, _, rfl⟩; by_cases hy : y = 0 <;> simp [f, hy]
      exact isClosed_Icc.closure_subset_iff.mpr
        (convexHull_min himg (convex_Icc 0 1)) (mem_krasovskiiMap_iff.mp hz 1 zero_lt_one)
    · have h0_mem : (0 : ℝ) ∈ f '' Metric.ball (0 : ℝ) δ := by
        refine ⟨δ / 2, ?_, indicator_of_notMem (mem_singleton_iff.not.mpr (half_pos hδ).ne') _⟩
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
      have h1_mem : (1 : ℝ) ∈ f '' Metric.ball (0 : ℝ) δ :=
        ⟨0, mem_ball_self hδ, indicator_of_mem (mem_singleton 0) _⟩
      exact subset_closure <| by
        simpa using convex_convexHull ℝ (f '' Metric.ball (0 : ℝ) δ)
          (subset_convexHull ℝ _ h0_mem) (subset_convexHull ℝ _ h1_mem)
          (a := 1 - z) (b := z) (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel 1 z)
  refine ⟨hF, hK, ?_, ?_⟩
  · rw [hF, hK]; intro heq
    have hmem : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := heq.symm ▸ right_mem_Icc.mpr zero_le_one
    norm_num at hmem
  · rw [hF]; simp

/-- **Planar switching-line separating witness** on `ℝ × ℝ`: for the discontinuous planar field `g`
taking `(1, -1)` on `{p | 0 < p.2}`, `(1, 1)` on `{p | p.2 < 0}`, and `(-1, 0)` on the null
switching line `{p | p.2 = 0}`, one has `filippovMap volume g (0, 0) = {(1 : ℝ)} ×ˢ Set.Icc (-1) 1`
(containing the sliding velocity `(1, 0)` and excluding `(-1, 0)`), whereas
`(-1, 0) ∈ krasovskiiMap g (0, 0)`. -/
theorem filippovMap_planar_switching_and_krasovskiiMap :
    let g : ℝ × ℝ → ℝ × ℝ :=
      fun p ↦ if 0 < p.2 then (1, -1) else if p.2 < 0 then (1, 1) else (-1, 0)
    filippovMap volume g (0, 0) = {(1 : ℝ)} ×ˢ Set.Icc (-1) 1 ∧
      ((1 : ℝ), (0 : ℝ)) ∈ filippovMap volume g (0, 0) ∧
      ((-1 : ℝ), (0 : ℝ)) ∉ filippovMap volume g (0, 0) ∧
      ((-1 : ℝ), (0 : ℝ)) ∈ krasovskiiMap g (0, 0) := by
  dsimp only
  let g : ℝ × ℝ → ℝ × ℝ :=
    fun p ↦ if 0 < p.2 then (1, -1) else if p.2 < 0 then (1, 1) else (-1, 0)
  have hS_null : (volume : Measure (ℝ × ℝ)) (Set.univ ×ˢ {(0 : ℝ)}) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  have hF : filippovMap volume g (0, 0) = {(1 : ℝ)} ×ˢ Set.Icc (-1) 1 := by
    refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ mem_filippovMap_iff.mpr fun δ hδ N hN ↦ ?_)
    · have himg : g '' (Metric.ball (0, 0) 1 \ (Set.univ ×ˢ {(0 : ℝ)})) ⊆
          {(1 : ℝ)} ×ˢ Set.Icc (-1) 1 := by
        rintro _ ⟨p, ⟨_, hpS⟩, rfl⟩
        have hp2 : p.2 ≠ 0 := fun h0 ↦ hpS ⟨trivial, mem_singleton_iff.mpr h0⟩
        rcases lt_or_gt_of_ne hp2 with hlt | hgt
        · have hn : ¬ 0 < p.2 := not_lt.mpr hlt.le; simp [g, hn, hlt]
        · simp [g, hgt]
      exact (isClosed_singleton.prod isClosed_Icc).closure_subset_iff.mpr
        (convexHull_min himg ((convex_singleton 1).prod (convex_Icc (-1) 1)))
        (mem_filippovMap_iff.mp hz 1 zero_lt_one _ hS_null)
    · rcases hz with ⟨hz1, hz2_lo, hz2_hi⟩
      rw [mem_singleton_iff] at hz1
      let U1 : Set (ℝ × ℝ) := Metric.ball (0, 0) δ ∩ {p : ℝ × ℝ | 0 < p.2}
      let U2 : Set (ℝ × ℝ) := Metric.ball (0, 0) δ ∩ {p : ℝ × ℝ | p.2 < 0}
      have hU1_open : IsOpen U1 := isOpen_ball.inter (isOpen_lt continuous_const continuous_snd)
      have hU2_open : IsOpen U2 := isOpen_ball.inter (isOpen_lt continuous_snd continuous_const)
      have hU1_ne : U1.Nonempty := ⟨(0, δ / 2), by
        simp [mem_ball, Prod.dist_eq, abs_of_pos hδ, hδ], half_pos hδ⟩
      have hU2_ne : U2.Nonempty := ⟨(0, -(δ / 2)), by
        simp [mem_ball, Prod.dist_eq, abs_of_pos hδ, hδ], neg_lt_zero.mpr (half_pos hδ)⟩
      have hpos1 : 0 < (volume : Measure (ℝ × ℝ)) (U1 \ N) := by
        rw [measure_sdiff_null hN]; exact hU1_open.measure_pos volume hU1_ne
      have hpos2 : 0 < (volume : Measure (ℝ × ℝ)) (U2 \ N) := by
        rw [measure_sdiff_null hN]; exact hU2_open.measure_pos volume hU2_ne
      obtain ⟨p1, ⟨hp1_ball, hp1_pos⟩, hp1N⟩ := nonempty_of_measure_ne_zero hpos1.ne'
      obtain ⟨p2, ⟨hp2_ball, hp2_neg⟩, hp2N⟩ := nonempty_of_measure_ne_zero hpos2.ne'
      replace hp1_pos : 0 < p1.2 := hp1_pos
      replace hp2_neg : p2.2 < 0 := hp2_neg
      have hm1 : ((1 : ℝ), (-1 : ℝ)) ∈ g '' (Metric.ball (0, 0) δ \ N) :=
        ⟨p1, ⟨hp1_ball, hp1N⟩, by simp [g, hp1_pos]⟩
      have hm2 : ((1 : ℝ), (1 : ℝ)) ∈ g '' (Metric.ball (0, 0) δ \ N) := by
        have hn : ¬ 0 < p2.2 := not_lt.mpr hp2_neg.le
        exact ⟨p2, ⟨hp2_ball, hp2N⟩, by simp [g, hn, hp2_neg]⟩
      have hconv := convex_convexHull ℝ (g '' (Metric.ball (0, 0) δ \ N))
        (subset_convexHull ℝ _ hm1) (subset_convexHull ℝ _ hm2)
        (a := (1 - z.2) / 2) (b := (1 + z.2) / 2) (by linarith) (by linarith) (by ring)
      have heq : ((1 - z.2) / 2) • ((1 : ℝ), (-1 : ℝ)) +
          ((1 + z.2) / 2) • ((1 : ℝ), (1 : ℝ)) = z := by ext <;> simp [hz1] <;> ring
      rw [heq] at hconv; exact subset_closure hconv
  refine ⟨hF, ?_, ?_, ?_⟩
  · rw [hF]; exact ⟨mem_singleton 1, by norm_num, by norm_num⟩
  · rw [hF]; rintro ⟨h1, _⟩; rw [mem_singleton_iff] at h1; norm_num at h1
  · simpa [g] using self_mem_krasovskiiMap g (0, 0)

/-- **Sharpness of local boundedness** on `ℝ`: for `h x = x⁻¹`, neither `krasovskiiMap h` nor
`filippovMap volume h` is locally bounded. -/
theorem not_isLocallyBoundedSetValued_krasovskiiMap_and_filippovMap_inv :
    let h : ℝ → ℝ := fun x ↦ x⁻¹
    ¬ IsLocallyBoundedSetValued (krasovskiiMap h) ∧
      ¬ IsLocallyBoundedSetValued (filippovMap volume h) := by
  dsimp only
  let h : ℝ → ℝ := fun x ↦ x⁻¹
  have hnotF : ¬ IsLocallyBoundedSetValued (filippovMap volume h) := by
    rw [isLocallyBoundedSetValued_iff]; rintro hloc
    obtain ⟨U, hU, M, hM⟩ := hloc 0
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_nat_gt (max M (1 / r))
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let y : ℝ := 1 / ((n : ℝ) + 1)
    have hy_pos : 0 < y := div_pos zero_lt_one hn_pos
    have hy_ball : y ∈ Metric.ball (0 : ℝ) r := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      have hgt : 1 / r < (n : ℝ) + 1 := (le_max_right M (1 / r)).trans_lt (by linarith)
      exact (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hr).mp hgt |>.trans_eq (mul_comm _ _))
    have hcont : ContinuousAt h y := continuousAt_id.inv₀ hy_pos.ne'
    have hmem : h y ∈ filippovMap volume h y := by
      rw [filippovMap_eq_singleton_of_continuousAt hcont]; exact mem_singleton _
    have hle := hM y (hrU hy_ball) (h y) hmem
    have hval : ‖h y‖ = (n : ℝ) + 1 := by simp [h, y, abs_of_pos hn_pos]
    linarith [le_max_left M (1 / r)]
  refine ⟨fun hlocK ↦ hnotF ?_, hnotF⟩
  rw [isLocallyBoundedSetValued_iff] at hlocK ⊢
  intro x; obtain ⟨U, hU, M, hM⟩ := hlocK x
  exact ⟨U, hU, M, fun y hy v hv ↦ hM y hy v (filippovMap_subset_krasovskiiMap volume h y hv)⟩

end Witnesses

end ODE
