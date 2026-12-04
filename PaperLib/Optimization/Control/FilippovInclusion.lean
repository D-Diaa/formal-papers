/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Analysis.ODE.Filippov
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Filippov Differential Inclusions, Convexification, and Existence

Filippov sliding-mode regime classification, essential set-valued convexification of
discontinuous vector fields, Filippov differential inclusion solutions and their equivalence with
`ODE.IsDiffInclusionSolOn` / `ODE.IsDiffInclusionSol`, Peano/Filippov existence of solutions for
bounded measurable discontinuous vector fields via radial hat mollification, Hahn-Banach
separation, Arzelà-Ascoli compactness, and Rademacher differentiation, together with relay,
planar sliding-mode, and sharpness witnesses.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Sec. 1**: `Optimization.FilippovRegime`, `Optimization.FilippovRegime.IsSliding`,
  `Optimization.filippovRegime`, `Optimization.filippovRegime_trichotomy`,
  `Optimization.filippovSlidingVec_mem_openSegment_of_isSliding`.
- **Sec. 2**: `Optimization.filippovConvexification`,
  `Optimization.convex_filippovConvexification`,
  `Optimization.isClosed_filippovConvexification`,
  `Optimization.isCompact_filippovConvexification_of_bdd`,
  `Optimization.nonempty_filippovConvexification_of_bdd`,
  `Optimization.filippovConvexification_congr_ae`,
  `Optimization.apply_mem_filippovConvexification_of_continuousAt`,
  `Optimization.filippovConvexification_eq_singleton_of_continuousAt`,
  `Optimization.filippovSlidingVec_mem_filippovConvexification`.
- **Sec. 3**: `Optimization.IsFilippovSolutionOn`,
  `Optimization.IsFilippovSolutionOn.isDiffInclusionSolOn`,
  `Optimization.isFilippovSolutionOn_of_isDiffInclusionSolOn`,
  `Optimization.isFilippovSolutionOn_Icc_iff_isDiffInclusionSolOn`,
  `Optimization.IsFilippovSolutionOn.isDiffInclusionSol`,
  `Optimization.isFilippovSolutionOn_Ici_iff_isDiffInclusionSol`.
- **Sec. 4**: `Optimization.filippovHatKernel`, `Optimization.filippovMollify`,
  `Optimization.exists_isFilippovSolutionOn_of_bounded_aestronglyMeasurable`,
  `Optimization.exists_isFilippovSolutionOn_of_bounded_measurable`.
- **Sec. 5**: `Optimization.witness_relay_filippovConvexification_and_no_classical`,
  `Optimization.witness_planarSliding_filippov`, `Optimization.sharpness_convexHull_essential`,
  `Optimization.sharpness_nullSet_exclusion_essential`,
  `Optimization.sharpness_boundedness_essential_blowup`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal ENNReal Topology Pointwise

namespace Optimization

universe u

/-! ### 1. Filippov Regime Classification and Bridges to `ODE.Filippov` -/

section FilippovRegimes

/-- Pointwise Filippov sliding-mode regime of a pair of vectors `(v₁, v₂)` relative to a
linear normal functional `ν : E →ₗ[ℝ] ℝ`. -/
inductive FilippovRegime : Type
  | crossing
  | attracting
  | escaping
  | tangent
  deriving DecidableEq, Repr

/-- Whether a `FilippovRegime` is one of the two sliding regimes (`attracting` or `escaping`). -/
def FilippovRegime.IsSliding (r : FilippovRegime) : Prop :=
  r = .attracting ∨ r = .escaping

/-- Definitional unfolding of `Optimization.FilippovRegime.IsSliding`. -/
theorem FilippovRegime.isSliding_def (r : FilippovRegime) :
    r.IsSliding = (r = .attracting ∨ r = .escaping) := by
  unfold FilippovRegime.IsSliding; rfl

/-- Characterization of `Optimization.FilippovRegime.IsSliding`. -/
@[simp, grind =]
theorem FilippovRegime.isSliding_iff {r : FilippovRegime} :
    r.IsSliding ↔ r = .attracting ∨ r = .escaping := by
  rw [FilippovRegime.isSliding_def]

/-- Classify the pointwise Filippov regime of `(v₁, v₂)` with respect to `ν : E →ₗ[ℝ] ℝ`. -/
noncomputable def filippovRegime {E : Type u} [AddCommGroup E] [Module ℝ E]
    (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) : FilippovRegime := by
  classical
  exact if ODE.IsFilippovCrossing ν v₁ v₂ then .crossing
    else if ODE.IsFilippovAttracting ν v₁ v₂ then .attracting
    else if ODE.IsFilippovEscaping ν v₁ v₂ then .escaping
    else .tangent

private theorem filippovRegime_def_aux {E : Type u} [AddCommGroup E] [Module ℝ E]
    (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    filippovRegime ν v₁ v₂ =
      @ite _ (ODE.IsFilippovCrossing ν v₁ v₂) (Classical.propDecidable _) .crossing
        (@ite _ (ODE.IsFilippovAttracting ν v₁ v₂) (Classical.propDecidable _) .attracting
          (@ite _ (ODE.IsFilippovEscaping ν v₁ v₂) (Classical.propDecidable _) .escaping
            .tangent)) := by
  unfold filippovRegime; rfl

section RegimeLemmas

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Crossing regime equivalence with `ODE.IsFilippovCrossing`. -/
@[simp, grind =]
theorem filippovRegime_eq_crossing_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    filippovRegime ν v₁ v₂ = .crossing ↔ ODE.IsFilippovCrossing ν v₁ v₂ := by
  rw [filippovRegime_def_aux]
  split_ifs with hc ha he
  · exact ⟨fun _ ↦ hc, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun h ↦ absurd h hc⟩
  · exact ⟨False.elim, fun h ↦ absurd h hc⟩
  · exact ⟨False.elim, fun h ↦ absurd h hc⟩

/-- Attracting sliding regime equivalence with `ODE.IsFilippovAttracting`. -/
@[simp, grind =]
theorem filippovRegime_eq_attracting_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    filippovRegime ν v₁ v₂ = .attracting ↔ ODE.IsFilippovAttracting ν v₁ v₂ := by
  rw [filippovRegime_def_aux]
  split_ifs with hc ha he
  · exact ⟨False.elim,
      fun h ↦ absurd (ODE.IsFilippovAttracting.isFilippovSliding h) hc.not_sliding⟩
  · exact ⟨fun _ ↦ ha, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun h ↦ absurd h ha⟩
  · exact ⟨False.elim, fun h ↦ absurd h ha⟩

/-- Escaping sliding regime equivalence with `ODE.IsFilippovEscaping`. -/
@[simp, grind =]
theorem filippovRegime_eq_escaping_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    filippovRegime ν v₁ v₂ = .escaping ↔ ODE.IsFilippovEscaping ν v₁ v₂ := by
  rw [filippovRegime_def_aux]
  split_ifs with hc ha he
  · exact ⟨False.elim,
      fun h ↦ absurd (ODE.IsFilippovEscaping.isFilippovSliding h) hc.not_sliding⟩
  · exact ⟨False.elim, fun h ↦ absurd h ha.not_escaping⟩
  · exact ⟨fun _ ↦ he, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun h ↦ absurd h he⟩

/-- Tangent regime equivalence with `ODE.IsFilippovTangent`. -/
@[simp, grind =]
theorem filippovRegime_eq_tangent_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    filippovRegime ν v₁ v₂ = .tangent ↔ ODE.IsFilippovTangent ν v₁ v₂ := by
  rw [filippovRegime_def_aux]
  split_ifs with hc ha he
  · exact ⟨False.elim, fun ht ↦ absurd hc (ODE.IsFilippovTangent.not_crossing ht)⟩
  · exact ⟨False.elim,
      fun ht ↦ absurd ha.isFilippovSliding (ODE.IsFilippovTangent.not_sliding ht)⟩
  · exact ⟨False.elim,
      fun ht ↦ absurd he.isFilippovSliding (ODE.IsFilippovTangent.not_sliding ht)⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases ODE.filippov_trichotomy ν v₁ v₂ with h | h | h
    · exact absurd h hc
    · rcases ODE.isFilippovSliding_iff_attracting_or_escaping.mp h with ha' | he'
      · exact absurd ha' ha
      · exact absurd he' he
    · exact h

/-- Sliding predicate equivalence with `ODE.IsFilippovSliding`. -/
theorem isSliding_filippovRegime_iff {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E} :
    (filippovRegime ν v₁ v₂).IsSliding ↔ ODE.IsFilippovSliding ν v₁ v₂ := by
  rw [FilippovRegime.isSliding_iff, filippovRegime_eq_attracting_iff,
    filippovRegime_eq_escaping_iff, ODE.isFilippovSliding_iff_attracting_or_escaping]

/-- Exhaustive Filippov trichotomy phrased in terms of `Optimization.FilippovRegime`. -/
theorem filippovRegime_trichotomy (ν : E →ₗ[ℝ] ℝ) (v₁ v₂ : E) :
    filippovRegime ν v₁ v₂ = .crossing ∨ (filippovRegime ν v₁ v₂).IsSliding ∨
      filippovRegime ν v₁ v₂ = .tangent := by
  rcases ODE.filippov_trichotomy ν v₁ v₂ with hc | hs | ht
  · exact Or.inl (filippovRegime_eq_crossing_iff.mpr hc)
  · exact Or.inr (Or.inl (isSliding_filippovRegime_iff.mpr hs))
  · exact Or.inr (Or.inr (filippovRegime_eq_tangent_iff.mpr ht))

/-- In the Filippov sliding regime, `ODE.filippovSlidingVec ν v₁ v₂` lies in
`ker ν ∩ openSegment ℝ v₁ v₂`. -/
theorem filippovSlidingVec_mem_openSegment_of_isSliding {ν : E →ₗ[ℝ] ℝ} {v₁ v₂ : E}
    (hs : (filippovRegime ν v₁ v₂).IsSliding) :
    ν (ODE.filippovSlidingVec ν v₁ v₂) = 0 ∧
      ODE.filippovSlidingVec ν v₁ v₂ ∈ openSegment ℝ v₁ v₂ := by
  have hs' : ODE.IsFilippovSliding ν v₁ v₂ := isSliding_filippovRegime_iff.mp hs
  exact ⟨hs'.map_filippovSlidingVec_eq_zero, ODE.filippovSlidingVec_mem_openSegment hs'⟩

end RegimeLemmas

end FilippovRegimes

/-! ### 2. Set-Valued Filippov Convexification -/

section FilippovConvexification

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- The set-valued **Filippov convexification** of `g : E → E` at `x : E`:
`⋂ (δ > 0) (N : Set E) (_ : volume N = 0), closure (convexHull ℝ (g '' (ball x δ \ N)))`. -/
def filippovConvexification (g : E → E) (x : E) : Set E :=
  ⋂ (δ : ℝ) (_ : 0 < δ) (N : Set E) (_ : volume N = 0),
    closure (convexHull ℝ (g '' (Metric.ball x δ \ N)))

/-- Definitional unfolding of `Optimization.filippovConvexification`. -/
theorem filippovConvexification_def (g : E → E) (x : E) :
    filippovConvexification g x =
      ⋂ (δ : ℝ) (_ : 0 < δ) (N : Set E) (_ : volume N = 0),
        closure (convexHull ℝ (g '' (Metric.ball x δ \ N))) := by
  unfold filippovConvexification; rfl

/-- Membership characterization of `Optimization.filippovConvexification`. -/
@[simp, grind =]
theorem mem_filippovConvexification_iff {g : E → E} {x v : E} :
    v ∈ filippovConvexification g x ↔
      ∀ δ > 0, ∀ N : Set E, volume N = 0 →
        v ∈ closure (convexHull ℝ (g '' (Metric.ball x δ \ N))) := by
  rw [filippovConvexification_def]; simp

/-- Every value `filippovConvexification g x` is convex. -/
theorem convex_filippovConvexification (g : E → E) (x : E) :
    Convex ℝ (filippovConvexification g x) := by
  rw [filippovConvexification_def]
  exact convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
    convex_iInter fun _ ↦ (convex_convexHull ℝ _).closure

/-- Every value `filippovConvexification g x` is closed. -/
theorem isClosed_filippovConvexification (g : E → E) (x : E) :
    IsClosed (filippovConvexification g x) := by
  rw [filippovConvexification_def]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_closure

/-- If `g` is bounded on some open ball `Metric.ball x r` (`0 < r`) in a finite-dimensional
space, then `filippovConvexification g x` is compact. -/
theorem isCompact_filippovConvexification_of_bdd [FiniteDimensional ℝ E]
    {g : E → E} {x : E} {r M : ℝ} (hr : 0 < r) (hbdd : ∀ y ∈ Metric.ball x r, ‖g y‖ ≤ M) :
    IsCompact (filippovConvexification g x) := by
  have hsub : filippovConvexification g x ⊆ Metric.closedBall (0 : E) M := by
    intro v hv
    have hmem := (mem_filippovConvexification_iff.mp hv) r hr ∅ measure_empty
    have himg : g '' (Metric.ball x r \ ∅) ⊆ Metric.closedBall (0 : E) M := by
      rintro _ ⟨y, hy, rfl⟩
      exact Metric.mem_closedBall.mpr ((dist_zero_right (g y)).symm ▸ hbdd y hy.1)
    exact closure_minimal (convexHull_min himg (convex_closedBall (0 : E) M))
      isClosed_closedBall hmem
  exact (isCompact_closedBall (0 : E) M).of_isClosed_subset
    (isClosed_filippovConvexification g x) hsub

/-- If `g` is locally bounded near `x`, `E` is finite-dimensional, and `volume` is open-positive,
then `filippovConvexification g x` is nonempty. -/
theorem nonempty_filippovConvexification_of_bdd [FiniteDimensional ℝ E]
    [(volume : Measure E).IsOpenPosMeasure] {g : E → E} {x : E} {r M : ℝ} (hr : 0 < r)
    (hbdd : ∀ y ∈ Metric.ball x r, ‖g y‖ ≤ M) :
    (filippovConvexification g x).Nonempty := by
  let K : Set E := Metric.closedBall (0 : E) M
  let I := Σ (_ : {δ : ℝ // 0 < δ}), {N : Set E // volume N = 0}
  let C : I → Set E := fun i ↦ closure (convexHull ℝ (g '' (Metric.ball x i.1.1 \ i.2.1)))
  have hinter_eq : filippovConvexification g x = ⋂ i : I, C i := by
    ext v; rw [mem_filippovConvexification_iff, mem_iInter]
    exact ⟨fun hv i ↦ hv i.1.1 i.1.2 i.2.1 i.2.2,
      fun hv δ hδ N hN ↦ hv ⟨⟨δ, hδ⟩, ⟨N, hN⟩⟩⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, hinter_eq] at hemp
  obtain ⟨u, hu⟩ := (isCompact_closedBall (0 : E) M).elim_finite_subfamily_closed C
    (fun _ ↦ isClosed_closure) (by rw [hemp]; exact disjoint_empty K)
  have hgx_K : g x ∈ K :=
    Metric.mem_closedBall.mpr ((dist_zero_right (g x)).symm ▸ hbdd x (Metric.mem_ball_self hr))
  by_cases hue : u = ∅
  · exact Set.disjoint_left.mp hu hgx_K (by simp [hue])
  · have hune : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hue
    let δ₀ : ℝ := min r (u.inf' hune fun i ↦ i.1.1)
    have hδ₀_pos : 0 < δ₀ := lt_min hr ((Finset.lt_inf'_iff hune).mpr fun i _ ↦ i.1.2)
    let N₀ : Set E := ⋃ i ∈ u, i.2.1
    have hN₀ : volume N₀ = 0 :=
      (measure_biUnion_null_iff u.countable_toSet).mpr fun i _ ↦ i.2.2
    have hdiff_ne : (Metric.ball x δ₀ \ N₀).Nonempty := by
      by_contra hne; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      exact (Metric.measure_ball_pos volume x hδ₀_pos).ne' (measure_mono_null hne hN₀)
    obtain ⟨y, hy_ball, hy_N⟩ := hdiff_ne
    have hgy_K : g y ∈ K := Metric.mem_closedBall.mpr
      ((dist_zero_right (g y)).symm ▸ hbdd y (Metric.ball_subset_ball (min_le_left _ _) hy_ball))
    refine Set.disjoint_left.mp hu hgy_K (mem_iInter₂.mpr fun i hi ↦ ?_)
    refine subset_closure (subset_convexHull ℝ _ ⟨y, ⟨?_, fun h ↦ hy_N (mem_biUnion hi h)⟩, rfl⟩)
    exact Metric.ball_subset_ball
      ((min_le_right _ _).trans (Finset.inf'_le (fun j : I ↦ j.1.1) hi)) hy_ball

private theorem filippovConvexification_subset_of_ae_eq {g₁ g₂ : E → E} (hg : g₁ =ᵐ[volume] g₂)
    (x : E) : filippovConvexification g₁ x ⊆ filippovConvexification g₂ x := by
  let N₀ : Set E := {y : E | g₁ y ≠ g₂ y}
  have hN₀ : volume N₀ = 0 := ae_iff.mp hg
  intro v hv; rw [mem_filippovConvexification_iff]; intro δ hδ N hN
  have hmem := (mem_filippovConvexification_iff.mp hv) δ hδ (N ∪ N₀) (measure_union_null hN hN₀)
  refine closure_mono (convexHull_mono ?_) hmem
  rintro _ ⟨y, ⟨hy_ball, hy_not⟩, rfl⟩
  have hy_eq : g₁ y = g₂ y := by by_contra hne; exact hy_not (Or.inr hne)
  exact ⟨y, ⟨hy_ball, fun h ↦ hy_not (Or.inl h)⟩, hy_eq.symm⟩

/-- The Filippov convexification is invariant under modifying `g` on any `volume`-null set. -/
theorem filippovConvexification_congr_ae {g₁ g₂ : E → E} (hg : g₁ =ᵐ[volume] g₂) (x : E) :
    filippovConvexification g₁ x = filippovConvexification g₂ x :=
  Subset.antisymm (filippovConvexification_subset_of_ae_eq hg x)
    (filippovConvexification_subset_of_ae_eq hg.symm x)

/-- If `g` is continuous at `x` and `volume` is open-positive, then `g x` belongs to
`filippovConvexification g x`. -/
theorem apply_mem_filippovConvexification_of_continuousAt
    [(volume : Measure E).IsOpenPosMeasure] {g : E → E} {x : E} (hg : ContinuousAt g x) :
    g x ∈ filippovConvexification g x := by
  rw [mem_filippovConvexification_iff]; intro δ hδ N hN; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp hg ε hε
  have hr' : 0 < min δ r := lt_min hδ hr
  have hdiff_ne : (Metric.ball x (min δ r) \ N).Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    exact (Metric.measure_ball_pos volume x hr').ne' (measure_mono_null hne hN)
  obtain ⟨y, hy_r', hy_N⟩ := hdiff_ne
  refine ⟨g y, subset_convexHull ℝ _ ⟨y, ⟨Metric.ball_subset_ball (min_le_left _ _) hy_r',
    hy_N⟩, rfl⟩, ?_⟩
  rw [dist_comm]; exact hcont (Metric.ball_subset_ball (min_le_right _ _) hy_r')

/-- At every point `x` of continuity of `g` (under an open-positive measure `volume`), the
Filippov convexification collapses to the singleton `{g x}`. -/
theorem filippovConvexification_eq_singleton_of_continuousAt
    [(volume : Measure E).IsOpenPosMeasure] {g : E → E} {x : E} (hg : ContinuousAt g x) :
    filippovConvexification g x = {g x} := by
  ext v; simp only [mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ apply_mem_filippovConvexification_of_continuousAt hg⟩
  by_contra hne
  have hε : 0 < dist v (g x) := dist_pos.mpr hne
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hg (dist v (g x) / 2) (half_pos hε)
  have himg : g '' (Metric.ball x δ \ ∅) ⊆ Metric.closedBall (g x) (dist v (g x) / 2) := by
    rintro _ ⟨y, hy, rfl⟩; exact Metric.mem_closedBall.mpr (hcont hy.1).le
  have hcl := closure_minimal (convexHull_min himg (convex_closedBall _ _)) isClosed_closedBall
  linarith [Metric.mem_closedBall.mp
    (hcl ((mem_filippovConvexification_iff.mp hv) δ hδ ∅ measure_empty))]

private lemma halfspace_limit_mem_filippovConvexification
    [(volume : Measure E).IsOpenPosMeasure] {μ : E →L[ℝ] ℝ} (hμ : μ ≠ 0) {x : E} (hx : μ x = 0)
    {g f : E → E} {r₀ : ℝ} (hr₀ : 0 < r₀) (hf : ContinuousAt f x)
    (hg : ∀ y ∈ Metric.ball x r₀, 0 < μ y → g y = f y) :
    f x ∈ filippovConvexification g x := by
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, μ e₀ ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hμ (ContinuousLinearMap.ext hzero)
  obtain ⟨e, he⟩ : ∃ e : E, 0 < μ e :=
    (lt_or_gt_of_ne he₀).elim (fun h ↦ ⟨-e₀, by simpa using neg_pos.mpr h⟩) fun h ↦ ⟨e₀, h⟩
  rw [mem_filippovConvexification_iff]; intro δ hδ N hN; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨r₁, hr₁, hcont⟩ := Metric.continuousAt_iff.mp hf ε hε
  let r : ℝ := min δ (min r₀ r₁); have hr : 0 < r := lt_min hδ (lt_min hr₀ hr₁)
  let U : Set E := Metric.ball x r ∩ {y : E | 0 < μ y}
  let t : ℝ := r / (2 * (‖e‖ + 1)); have ht_pos : 0 < t := by positivity
  have hU_ne : U.Nonempty := by
    refine ⟨x + t • e, ?_, by simp [map_add, map_smul, hx, mul_pos ht_pos he]⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    calc t * ‖e‖ = (r / 2) * (‖e‖ / (‖e‖ + 1)) := by dsimp only [t]; field_simp
      _ ≤ (r / 2) * 1 := by
          gcongr; exact (div_le_one (by positivity)).mpr (by linarith [norm_nonneg e])
      _ < r := by linarith
  have hdiff_ne : (U \ N).Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    exact ((Metric.isOpen_ball.inter (isOpen_lt continuous_const μ.continuous)).measure_pos
      volume hU_ne).ne' (measure_mono_null hne hN)
  obtain ⟨y, ⟨hy_ball, hy_pos⟩, hy_N⟩ := hdiff_ne
  refine ⟨g y, subset_convexHull ℝ _ ⟨y, ⟨Metric.ball_subset_ball (min_le_left _ _) hy_ball,
    hy_N⟩, rfl⟩, ?_⟩
  rw [hg y (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy_ball) hy_pos,
    dist_comm]
  exact hcont (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy_ball)

/-- Bridge from `ODE.filippovSlidingVec` across a switching hyperplane `ker ν` to
`filippovConvexification`: if `g` agrees near `x ∈ ker ν` with `f₁` on `{y | 0 < ν y}` and
with `f₂` on `{y | ν y < 0}` (both continuous at `x`), and `(f₁ x, f₂ x)` is in the sliding
regime, then `ODE.filippovSlidingVec ν.toLinearMap (f₁ x) (f₂ x) ∈ filippovConvexification g x`.
-/
theorem filippovSlidingVec_mem_filippovConvexification
    [(volume : Measure E).IsOpenPosMeasure]
    {ν : E →L[ℝ] ℝ} (hν : ν ≠ 0) {x : E} (hx : ν x = 0)
    {g f₁ f₂ : E → E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf₁ : ContinuousAt f₁ x) (hf₂ : ContinuousAt f₂ x)
    (hg_pos : ∀ y ∈ Metric.ball x r₀, 0 < ν y → g y = f₁ y)
    (hg_neg : ∀ y ∈ Metric.ball x r₀, ν y < 0 → g y = f₂ y)
    (hsl : (filippovRegime ν.toLinearMap (f₁ x) (f₂ x)).IsSliding) :
    ODE.filippovSlidingVec ν.toLinearMap (f₁ x) (f₂ x) ∈ filippovConvexification g x := by
  have hf₁_mem : f₁ x ∈ filippovConvexification g x :=
    halfspace_limit_mem_filippovConvexification hν hx hr₀ hf₁ hg_pos
  have hf₂_mem : f₂ x ∈ filippovConvexification g x :=
    halfspace_limit_mem_filippovConvexification (neg_ne_zero.mpr hν)
      (by simp [hx]) hr₀ hf₂ fun y hy hy_neg ↦ hg_neg y hy (by simpa using hy_neg)
  exact (convex_filippovConvexification g x).openSegment_subset hf₁_mem hf₂_mem
    (filippovSlidingVec_mem_openSegment_of_isSliding hsl).2

/-! ### 3. Filippov Solutions and Bridges to `ODE.IsDiffInclusionSolOn` -/

section FilippovSolutions

/-- A trajectory `x : ℝ → E` is a **Filippov solution** of the differential inclusion
`x'(t) ∈ filippovConvexification g (x t)` on `S : Set ℝ` if `x` is absolutely continuous on every
compact subinterval `[a, b] ⊆ S`, differentiable a.e. on `S`, and satisfies
`deriv x t ∈ filippovConvexification g (x t)` for `volume`-a.e. `t ∈ S`. -/
def IsFilippovSolutionOn (g : E → E) (S : Set ℝ) (x : ℝ → E) : Prop :=
  (∀ a b : ℝ, a ≤ b → Icc a b ⊆ S → AbsolutelyContinuousOnInterval x a b) ∧
    ∀ᵐ t ∂volume.restrict S, DifferentiableAt ℝ x t ∧ deriv x t ∈ filippovConvexification g (x t)

/-- Definitional unfolding of `Optimization.IsFilippovSolutionOn`. -/
theorem isFilippovSolutionOn_def (g : E → E) (S : Set ℝ) (x : ℝ → E) :
    IsFilippovSolutionOn g S x =
      ((∀ a b : ℝ, a ≤ b → Icc a b ⊆ S → AbsolutelyContinuousOnInterval x a b) ∧
        ∀ᵐ t ∂volume.restrict S,
          DifferentiableAt ℝ x t ∧ deriv x t ∈ filippovConvexification g (x t)) := by
  unfold IsFilippovSolutionOn; rfl

/-- Characterization of `Optimization.IsFilippovSolutionOn`. -/
@[simp, grind =]
theorem isFilippovSolutionOn_iff {g : E → E} {S : Set ℝ} {x : ℝ → E} :
    IsFilippovSolutionOn g S x ↔
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ S → AbsolutelyContinuousOnInterval x a b) ∧
        ∀ᵐ t ∂volume.restrict S,
          DifferentiableAt ℝ x t ∧ deriv x t ∈ filippovConvexification g (x t) := by
  rw [isFilippovSolutionOn_def]

/-- Extract interval absolute continuity from `IsFilippovSolutionOn`. -/
theorem IsFilippovSolutionOn.absolutelyContinuousOnInterval {g : E → E} {S : Set ℝ}
    {x : ℝ → E} (hx : IsFilippovSolutionOn g S x) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ S) :
    AbsolutelyContinuousOnInterval x a b :=
  (isFilippovSolutionOn_iff.mp hx).1 a b hab hsub

/-- Extract a.e. differentiability from `IsFilippovSolutionOn`. -/
theorem IsFilippovSolutionOn.ae_differentiableAt {g : E → E} {S : Set ℝ} {x : ℝ → E}
    (hx : IsFilippovSolutionOn g S x) :
    ∀ᵐ t ∂volume.restrict S, DifferentiableAt ℝ x t :=
  (isFilippovSolutionOn_iff.mp hx).2.mono fun _ h ↦ h.1

/-- Extract a.e. Filippov inclusion membership from `IsFilippovSolutionOn`. -/
theorem IsFilippovSolutionOn.ae_deriv_mem {g : E → E} {S : Set ℝ} {x : ℝ → E}
    (hx : IsFilippovSolutionOn g S x) :
    ∀ᵐ t ∂volume.restrict S, deriv x t ∈ filippovConvexification g (x t) :=
  (isFilippovSolutionOn_iff.mp hx).2.mono fun _ h ↦ h.2

/-- Restrict an `IsFilippovSolutionOn` to a subset `S₁ ⊆ S₂`. -/
theorem IsFilippovSolutionOn.mono {g : E → E} {S₁ S₂ : Set ℝ} {x : ℝ → E}
    (hsub : S₁ ⊆ S₂) (hx : IsFilippovSolutionOn g S₂ x) :
    IsFilippovSolutionOn g S₁ x := by
  rw [isFilippovSolutionOn_iff] at hx ⊢
  exact ⟨fun a b hab h ↦ hx.1 a b hab (h.trans hsub),
    ae_restrict_of_ae_restrict_of_subset hsub hx.2⟩

/-- Invariance of `IsFilippovSolutionOn` under a.e. modifications of the vector field `g`. -/
theorem IsFilippovSolutionOn.congr_ae {g₁ g₂ : E → E} (hg : g₁ =ᵐ[volume] g₂)
    (S : Set ℝ) (x : ℝ → E) :
    IsFilippovSolutionOn g₁ S x ↔ IsFilippovSolutionOn g₂ S x := by
  simp only [isFilippovSolutionOn_iff, filippovConvexification_congr_ae hg]

/-- Construct an `IsFilippovSolutionOn` on `Icc a b` (`a ≤ b`) from absolute continuity on
`[a, b]` and the a.e. Filippov differential inclusion on `Icc a b`. -/
theorem IsFilippovSolutionOn.of_absolutelyContinuousOnInterval_Icc {g : E → E} {a b : ℝ}
    {x : ℝ → E} (hx_ac : AbsolutelyContinuousOnInterval x a b)
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ x t ∧ deriv x t ∈ filippovConvexification g (x t)) :
    IsFilippovSolutionOn g (Icc a b) x := by
  rw [isFilippovSolutionOn_iff]
  refine ⟨fun c d hcd hsub ↦ hx_ac.mono ?_, hae⟩
  have hab : a ≤ b := by
    obtain ⟨t, ht⟩ : (Icc c d).Nonempty := ⟨c, left_mem_Icc.mpr hcd⟩
    exact (hsub ht).1.trans (hsub ht).2
  rw [uIcc_of_le hcd, uIcc_of_le hab]
  exact hsub

/-- Construct an `IsFilippovSolutionOn` on any `S : Set ℝ` from a global Lipschitz trajectory
whose derivative lies a.e. in `filippovConvexification g (x t)` (via Rademacher's theorem in
finite-dimensional spaces). -/
theorem IsFilippovSolutionOn.of_lipschitzWith [FiniteDimensional ℝ E] {g : E → E}
    {S : Set ℝ} {x : ℝ → E} {K : ℝ≥0} (hx_lip : LipschitzWith K x)
    (hderiv : ∀ᵐ t ∂volume.restrict S, deriv x t ∈ filippovConvexification g (x t)) :
    IsFilippovSolutionOn g S x := by
  rw [isFilippovSolutionOn_iff]
  refine ⟨fun a b _ _ ↦ hx_lip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  filter_upwards [ae_restrict_of_ae (hx_lip.ae_differentiableAt (μ := volume)), hderiv]
    with t ht_diff ht_mem
  exact ⟨ht_diff, ht_mem⟩

/-- Fundamental theorem of calculus along any Filippov solution in a finite-dimensional space:
`∫ t in a..b, deriv x t = x b - x a` whenever `a ≤ b` and `Icc a b ⊆ S`. -/
theorem IsFilippovSolutionOn.integral_deriv_eq_sub [FiniteDimensional ℝ E] {g : E → E}
    {S : Set ℝ} {x : ℝ → E} (hx : IsFilippovSolutionOn g S x) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ S) :
    ∫ t in a..b, deriv x t = x b - x a :=
  (hx.absolutelyContinuousOnInterval hab hsub).integral_deriv_eq_sub_of_finiteDimensional

/-- Every classical solution of `x'(t) = g(x(t))` on `[a, b]` along which `g` is continuous
a.e. is a Filippov solution on `[a, b]`. -/
theorem IsFilippovSolutionOn.of_hasDerivAt_continuousAt
    [(volume : Measure E).IsOpenPosMeasure] {g : E → E} {a b : ℝ} {x : ℝ → E}
    (hx_ac : AbsolutelyContinuousOnInterval x a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (g (x t)) t)
    (hg_cont : ∀ᵐ t ∂volume.restrict (Icc a b), ContinuousAt g (x t)) :
    IsFilippovSolutionOn g (Icc a b) x := by
  refine IsFilippovSolutionOn.of_absolutelyContinuousOnInterval_Icc hx_ac ?_
  filter_upwards [hderiv, hg_cont] with t ht_d ht_c
  refine ⟨ht_d.differentiableAt, ?_⟩
  rw [ht_d.deriv]
  exact apply_mem_filippovConvexification_of_continuousAt ht_c

/-- Bridge from `IsFilippovSolutionOn` on `[0, T]` (`0 ≤ T`) in a finite-dimensional space to
`ODE.IsDiffInclusionSolOn (fun z ↦ -filippovConvexification g z) T x`. -/
theorem IsFilippovSolutionOn.isDiffInclusionSolOn [FiniteDimensional ℝ E] {g : E → E}
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → E} (hx : IsFilippovSolutionOn g (Icc 0 T) x) :
    ODE.IsDiffInclusionSolOn (fun z ↦ -filippovConvexification g z) T x := by
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T :=
    hx.absolutelyContinuousOnInterval hT Subset.rfl
  refine ⟨deriv x, hx_ac.intervalIntegrable_deriv_of_finiteDimensional, fun t ht ↦ ?_, ?_⟩
  · have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    have hftc := (hx_ac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
    rw [hftc, add_sub_cancel]
  · filter_upwards [hx.ae_deriv_mem] with t ht
    exact Set.neg_mem_neg.mpr ht

/-- Converse bridge from `ODE.IsDiffInclusionSolOn (fun z ↦ -filippovConvexification g z) T x`
(`0 ≤ T`) in a Banach space to `IsFilippovSolutionOn g (Icc 0 T) x` via Lebesgue differentiation.
-/
theorem isFilippovSolutionOn_of_isDiffInclusionSolOn [CompleteSpace E] {g : E → E}
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → E}
    (hx : ODE.IsDiffInclusionSolOn (fun z ↦ -filippovConvexification g z) T x) :
    IsFilippovSolutionOn g (Icc 0 T) x := by
  obtain ⟨v, hv, hrep, hae⟩ := ODE.isDiffInclusionSolOn_iff.mp hx
  have hchar :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hv)).mpr hrep
  refine IsFilippovSolutionOn.of_absolutelyContinuousOnInterval_Icc hchar.1 ?_
  filter_upwards [hchar.2, hae] with t ht_d ht_mem
  refine ⟨ht_d.differentiableAt, ?_⟩
  rw [ht_d.deriv]
  exact Set.neg_mem_neg.mp ht_mem

/-- Characterization equivalence on `[0, T]` (`0 ≤ T`) between `IsFilippovSolutionOn` and
`ODE.IsDiffInclusionSolOn` in a finite-dimensional space. -/
theorem isFilippovSolutionOn_Icc_iff_isDiffInclusionSolOn [FiniteDimensional ℝ E] {g : E → E}
    {T : ℝ} (hT : 0 ≤ T) {x : ℝ → E} :
    IsFilippovSolutionOn g (Icc 0 T) x ↔
      ODE.IsDiffInclusionSolOn (fun z ↦ -filippovConvexification g z) T x :=
  ⟨fun hx ↦ hx.isDiffInclusionSolOn hT, isFilippovSolutionOn_of_isDiffInclusionSolOn hT⟩

/-- Forward global bridge from `IsFilippovSolutionOn g (Ici 0) x` to `ODE.IsDiffInclusionSol` on
`[0, ∞)`. -/
theorem IsFilippovSolutionOn.isDiffInclusionSol [FiniteDimensional ℝ E] {g : E → E}
    {x : ℝ → E} (hx : IsFilippovSolutionOn g (Ici 0) x) :
    ODE.IsDiffInclusionSol (fun z ↦ -filippovConvexification g z) x := by
  refine ODE.isDiffInclusionSol_iff.mpr ⟨fun t ht ↦ ?_, fun T hT ↦ ?_⟩
  · have hsub : Icc 0 (t + 1) ⊆ Ici 0 := Icc_subset_Ici_self
    have hcont : ContinuousOn x (Icc 0 (t + 1)) := by
      simpa [uIcc_of_le (by linarith [mem_Ici.mp ht] : (0 : ℝ) ≤ t + 1)] using
        (hx.absolutelyContinuousOnInterval (by linarith [mem_Ici.mp ht]) hsub).continuousOn
    exact (hcont.continuousWithinAt ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one t)))
        fun s hs ↦ ⟨Set.mem_Ici.mp hs.1, (Set.mem_Iio.mp hs.2).le⟩)
  · exact (hx.mono Icc_subset_Ici_self).isDiffInclusionSolOn hT.le

/-- Equivalence on `[0, ∞)` between `IsFilippovSolutionOn g (Ici 0) x` and
`ODE.IsDiffInclusionSol (fun z ↦ -filippovConvexification g z) x` in finite dimensions. -/
theorem isFilippovSolutionOn_Ici_iff_isDiffInclusionSol [FiniteDimensional ℝ E] {g : E → E}
    {x : ℝ → E} :
    IsFilippovSolutionOn g (Ici 0) x ↔
      ODE.IsDiffInclusionSol (fun z ↦ -filippovConvexification g z) x := by
  refine ⟨fun hx ↦ hx.isDiffInclusionSol, fun hx ↦ ?_⟩
  have hT : ∀ T : ℝ, 0 < T → IsFilippovSolutionOn g (Icc 0 T) x := fun T hT ↦
    isFilippovSolutionOn_of_isDiffInclusionSolOn hT.le (hx.2 T hT)
  rw [isFilippovSolutionOn_iff]
  refine ⟨fun a b hab hsub ↦ ?_, ?_⟩
  · have ha0 : 0 ≤ a := hsub (left_mem_Icc.mpr hab)
    let T : ℝ := max b 1
    have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
    exact (hT T hT_pos).absolutelyContinuousOnInterval hab
      (Icc_subset_Icc ha0 (le_max_left _ _))
  · let bad : Set ℝ :=
      {t : ℝ | ¬ (DifferentiableAt ℝ x t ∧ deriv x t ∈ filippovConvexification g (x t))}
    have hbad_null : volume (bad ∩ Ici 0) = 0 := by
      have hunion : bad ∩ Ici 0 = ⋃ n : ℕ, bad ∩ Icc 0 ((n : ℝ) + 1) := by
        ext t; simp only [mem_inter_iff, mem_Ici, mem_iUnion, mem_Icc]
        constructor
        · rintro ⟨htb, ht0⟩
          obtain ⟨n, hn⟩ := exists_nat_gt t
          exact ⟨n, htb, ht0, by linarith⟩
        · rintro ⟨n, htb, ht0, _⟩; exact ⟨htb, ht0⟩
      rw [hunion]
      refine measure_iUnion_null fun n ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hae_n := (isFilippovSolutionOn_iff.mp (hT ((n : ℝ) + 1) hn_pos)).2
      rw [ae_iff, Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet] at hae_n
      simpa [bad] using hae_n
    have hmem : ∀ᵐ t ∂volume.restrict (Ici 0), t ∉ bad := by
      rw [ae_iff, Measure.restrict_apply₀' measurableSet_Ici.nullMeasurableSet]
      simpa [bad] using hbad_null
    exact hmem.mono fun _ ht ↦ not_not.mp ht

end FilippovSolutions

end FilippovConvexification

/-! ### 4. Radial Hat Mollification and Filippov Differential Inclusion Existence -/

section FilippovExistence

section HatKernel

variable {E : Type u} [NormedAddCommGroup E]

/-- Radial hat mollifier kernel `η_ε(z) = max (1 - ‖z‖ / ε) 0`. -/
noncomputable def filippovHatKernel (ε : ℝ) (z : E) : ℝ :=
  max (1 - ‖z‖ / ε) 0

/-- Definitional unfolding of `Optimization.filippovHatKernel`. -/
theorem filippovHatKernel_def (ε : ℝ) :
    filippovHatKernel (E := E) ε = fun z ↦ max (1 - ‖z‖ / ε) 0 := by
  unfold filippovHatKernel; rfl

/-- Pointwise evaluation of `Optimization.filippovHatKernel`. -/
@[simp, grind =]
theorem filippovHatKernel_apply (ε : ℝ) (z : E) :
    filippovHatKernel ε z = max (1 - ‖z‖ / ε) 0 := by
  unfold filippovHatKernel; rfl

/-- Nonnegativity of the radial hat kernel. -/
theorem filippovHatKernel_nonneg (ε : ℝ) (z : E) : 0 ≤ filippovHatKernel ε z := by
  rw [filippovHatKernel_apply]; exact le_max_right _ _

/-- Vanishing of `filippovHatKernel ε z` outside `Metric.ball 0 ε`. -/
theorem filippovHatKernel_eq_zero_of_le_norm {ε : ℝ} (hε : 0 < ε) {z : E} (hz : ε ≤ ‖z‖) :
    filippovHatKernel ε z = 0 := by
  rw [filippovHatKernel_apply, max_eq_right]
  linarith [(one_le_div hε).mpr hz]

/-- Symmetry of `filippovHatKernel ε (x - y)` in `x` and `y`. -/
theorem filippovHatKernel_sub_comm (ε : ℝ) (x y : E) :
    filippovHatKernel ε (x - y) = filippovHatKernel ε (y - x) := by
  simp only [filippovHatKernel_apply, norm_sub_rev]

/-- Global `ε⁻¹`-Lipschitz bound for `x ↦ filippovHatKernel ε (x - y)`. -/
theorem abs_filippovHatKernel_sub_le {ε : ℝ} (hε : 0 < ε) (x₁ x₂ y : E) :
    |filippovHatKernel ε (x₁ - y) - filippovHatKernel ε (x₂ - y)| ≤ ε⁻¹ * ‖x₁ - x₂‖ := by
  simp only [filippovHatKernel_apply]
  have hmax : |max (1 - ‖x₁ - y‖ / ε) 0 - max (1 - ‖x₂ - y‖ / ε) 0| ≤
      |(1 - ‖x₁ - y‖ / ε) - (1 - ‖x₂ - y‖ / ε)| :=
    (abs_max_sub_max_le_max _ 0 _ 0).trans_eq (by simp)
  have hdiff : (1 - ‖x₁ - y‖ / ε) - (1 - ‖x₂ - y‖ / ε) = (‖x₂ - y‖ - ‖x₁ - y‖) / ε := by ring
  refine hmax.trans ?_
  rw [hdiff, abs_div, abs_of_pos hε, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
  calc |‖x₂ - y‖ - ‖x₁ - y‖| ≤ ‖(x₂ - y) - (x₁ - y)‖ := abs_norm_sub_norm_le _ _
    _ = ‖x₁ - x₂‖ := by rw [sub_sub_sub_cancel_right, norm_sub_rev]

/-- Continuity of `filippovHatKernel ε`. -/
theorem continuous_filippovHatKernel (ε : ℝ) : Continuous (filippovHatKernel (E := E) ε) := by
  rw [filippovHatKernel_def]
  exact (continuous_const.sub (continuous_norm.div_const ε)).max continuous_const

/-- Compact support of `filippovHatKernel ε` in finite-dimensional spaces (`0 < ε`). -/
theorem hasCompactSupport_filippovHatKernel [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (filippovHatKernel (E := E) ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε) ?_
  intro z hz
  rw [Function.mem_support] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hz (filippovHatKernel_eq_zero_of_le_norm hε hlt.le)

/-- Integrability of `filippovHatKernel ε` (`0 < ε`). -/
theorem integrable_filippovHatKernel [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {ε : ℝ} (hε : 0 < ε) : Integrable (filippovHatKernel (E := E) ε) volume :=
  (continuous_filippovHatKernel ε).integrable_of_hasCompactSupport
    (hasCompactSupport_filippovHatKernel hε)

/-- Strict positivity of the total mass `∫ z, filippovHatKernel ε z` (`0 < ε`). -/
theorem integral_filippovHatKernel_pos [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) : 0 < ∫ z : E, filippovHatKernel ε z := by
  let B : Set E := Metric.ball (0 : E) (ε / 2)
  have hB_pos : 0 < volume B :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (half_pos hε)⟩
  have hB_lt : volume B < ⊤ := measure_ball_lt_top
  have hB_real_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_lt.ne
  have hker_int : Integrable (filippovHatKernel (E := E) ε) volume :=
    integrable_filippovHatKernel hε
  have hmono : (∫ _ in B, (1 / 2 : ℝ)) ≤ ∫ z in B, filippovHatKernel ε z := by
    refine setIntegral_mono_on (integrableOn_const hB_lt.ne) hker_int.integrableOn
      measurableSet_ball fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [filippovHatKernel_apply]
    have hdiv : ‖z‖ / ε ≤ 1 / 2 := (div_le_iff₀ hε).mpr (by linarith)
    exact le_trans (by linarith) (le_max_left _ _)
  have hset_le : (∫ z in B, filippovHatKernel ε z) ≤ ∫ z : E, filippovHatKernel ε z :=
    setIntegral_le_integral hker_int (Eventually.of_forall (filippovHatKernel_nonneg ε))
  have hconst_val : (∫ _ in B, (1 / 2 : ℝ)) = (1 / 2 : ℝ) * volume.real B := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith

end HatKernel

section MollifierDef

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- Normalized radial hat mollification of `g : E → E` at scale `ε`:
`g_ε(x) = (∫ z, η_ε z)⁻¹ • ∫ y, η_ε (x - y) • g y`. -/
noncomputable def filippovMollify (g : E → E) (ε : ℝ) (x : E) : E :=
  (∫ z : E, filippovHatKernel ε z)⁻¹ • ∫ y : E, filippovHatKernel ε (x - y) • g y

/-- Definitional unfolding of `Optimization.filippovMollify`. -/
theorem filippovMollify_def (g : E → E) (ε : ℝ) :
    filippovMollify g ε =
      fun x ↦ (∫ z : E, filippovHatKernel ε z)⁻¹ •
        ∫ y : E, filippovHatKernel ε (x - y) • g y := by
  unfold filippovMollify; rfl

/-- Pointwise evaluation of `Optimization.filippovMollify`. -/
@[simp, grind =]
theorem filippovMollify_apply (g : E → E) (ε : ℝ) (x : E) :
    filippovMollify g ε x =
      (∫ z : E, filippovHatKernel ε z)⁻¹ •
        ∫ y : E, filippovHatKernel ε (x - y) • g y := by
  unfold filippovMollify; rfl

end MollifierDef

section Mollifier

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma integrable_filippovHatKernel_sub {ε : ℝ} (hε : 0 < ε) (x : E) :
    Integrable (fun y : E ↦ filippovHatKernel ε (x - y)) volume := by
  have heq : (fun y : E ↦ filippovHatKernel ε (x - y)) =
      fun y : E ↦ filippovHatKernel ε (y - x) := funext fun y ↦ filippovHatKernel_sub_comm ε x y
  rw [heq]; exact (integrable_filippovHatKernel hε).comp_sub_right x

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integral_filippovHatKernel_sub (ε : ℝ) (x : E) :
    (∫ y : E, filippovHatKernel ε (x - y)) = ∫ z : E, filippovHatKernel ε z := by
  have heq : (fun y : E ↦ filippovHatKernel ε (x - y)) =
      fun y : E ↦ filippovHatKernel ε (y - x) := funext fun y ↦ filippovHatKernel_sub_comm ε x y
  rw [heq]; exact integral_sub_right_eq_self (filippovHatKernel ε) x

private lemma integrable_filippovHatKernel_smul {g : E → E} {M ε : ℝ} (hε : 0 < ε)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ y, ‖g y‖ ≤ M) (x : E) :
    Integrable (fun y : E ↦ filippovHatKernel ε (x - y) • g y) volume := by
  have hsm : AEStronglyMeasurable (fun y : E ↦ filippovHatKernel ε (x - y) • g y) volume :=
    ((continuous_filippovHatKernel ε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hg_meas
  refine ((integrable_filippovHatKernel_sub hε x).const_mul M).mono' hsm ?_
  filter_upwards with y
  rw [norm_smul, Real.norm_of_nonneg (filippovHatKernel_nonneg ε _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hg_bdd y) (filippovHatKernel_nonneg ε _)

/-- Uniform norm bound: if `‖g y‖ ≤ M` everywhere, then `‖filippovMollify g ε x‖ ≤ M`. -/
theorem norm_filippovMollify_le {g : E → E} {M ε : ℝ} (hε : 0 < ε)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ y, ‖g y‖ ≤ M) (x : E) :
    ‖filippovMollify g ε x‖ ≤ M := by
  let c : ℝ := ∫ z : E, filippovHatKernel ε z
  have hc_pos : 0 < c := integral_filippovHatKernel_pos hε
  rw [filippovMollify_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
  have hint_norm : ‖∫ y : E, filippovHatKernel ε (x - y) • g y‖ ≤ M * c := by
    calc ‖∫ y : E, filippovHatKernel ε (x - y) • g y‖
        ≤ ∫ y : E, ‖filippovHatKernel ε (x - y) • g y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, M * filippovHatKernel ε (x - y) := by
          refine integral_mono ((integrable_filippovHatKernel_smul hε hg_meas hg_bdd x).norm)
            ((integrable_filippovHatKernel_sub hε x).const_mul M) fun y ↦ ?_
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (filippovHatKernel_nonneg ε _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hg_bdd y) (filippovHatKernel_nonneg ε _)
      _ = M * c := by rw [integral_const_mul, integral_filippovHatKernel_sub ε x]
  calc c⁻¹ * ‖∫ y : E, filippovHatKernel ε (x - y) • g y‖
      ≤ c⁻¹ * (M * c) := mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr hc_pos.le)
    _ = M := by field_simp [hc_pos.ne']

/-- Global Lipschitz continuity of the radial hat mollification `filippovMollify g ε` for any
bounded measurable field `g`. -/
theorem lipschitzWith_filippovMollify {g : E → E} {M ε : ℝ} (hε : 0 < ε)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ y, ‖g y‖ ≤ M) :
    ∃ K : ℝ≥0, LipschitzWith K (filippovMollify g ε) := by
  have hM : 0 ≤ M := (norm_nonneg (g 0)).trans (hg_bdd 0)
  let c : ℝ := ∫ z : E, filippovHatKernel ε z
  have hc_pos : 0 < c := integral_filippovHatKernel_pos hε
  let K_real : ℝ := c⁻¹ * (ε⁻¹ * M) * (2 * volume.real (Metric.closedBall (0 : E) ε))
  refine ⟨K_real.toNNReal, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  simp only [Real.coe_toNNReal _ (by positivity : 0 ≤ K_real), dist_eq_norm]
  let S : Set E := Metric.closedBall x₁ ε ∪ Metric.closedBall x₂ ε
  have hS_lt : volume S < ⊤ := (measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨measure_closedBall_lt_top, measure_closedBall_lt_top⟩)
  have hS_real_le : volume.real S ≤ 2 * volume.real (Metric.closedBall (0 : E) ε) := by
    have h1 : volume S ≤ volume (Metric.closedBall x₁ ε) + volume (Metric.closedBall x₂ ε) :=
      measure_union_le _ _
    rw [Measure.addHaar_closedBall_center volume x₁ ε,
      Measure.addHaar_closedBall_center volume x₂ ε, ← two_mul] at h1
    have hfin : ((2 : ℝ≥0∞) * volume (Metric.closedBall (0 : E) ε)) ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) measure_closedBall_lt_top.ne
    simpa [measureReal_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin h1
  have hsub_eq : filippovMollify g ε x₁ - filippovMollify g ε x₂ =
      c⁻¹ • ∫ y : E, (filippovHatKernel ε (x₁ - y) - filippovHatKernel ε (x₂ - y)) • g y := by
    have hi₁ := integrable_filippovHatKernel_smul hε hg_meas hg_bdd x₁
    have hi₂ := integrable_filippovHatKernel_smul hε hg_meas hg_bdd x₂
    simp only [filippovMollify_apply, ← smul_sub, ← integral_sub hi₁ hi₂, sub_smul]; rfl
  have hsupp : ∀ y ∉ S,
      (filippovHatKernel ε (x₁ - y) - filippovHatKernel ε (x₂ - y)) • g y = 0 := fun y hy ↦ by
    simp only [S, mem_union, not_or, Metric.mem_closedBall, not_le, dist_eq_norm] at hy
    rw [norm_sub_rev y x₁, norm_sub_rev y x₂] at hy
    rw [filippovHatKernel_eq_zero_of_le_norm hε hy.1.le,
      filippovHatKernel_eq_zero_of_le_norm hε hy.2.le, sub_self, zero_smul]
  have hnorm_int :
      ‖∫ y in S, (filippovHatKernel ε (x₁ - y) - filippovHatKernel ε (x₂ - y)) • g y‖ ≤
        ((ε⁻¹ * M) * ‖x₁ - x₂‖) * volume.real S := by
    refine norm_setIntegral_le_of_norm_le_const hS_lt fun y _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |filippovHatKernel ε (x₁ - y) - filippovHatKernel ε (x₂ - y)| * ‖g y‖
        ≤ (ε⁻¹ * ‖x₁ - x₂‖) * M := mul_le_mul (abs_filippovHatKernel_sub_le hε x₁ x₂ y)
          (hg_bdd y) (norm_nonneg _) (by positivity)
      _ = (ε⁻¹ * M) * ‖x₁ - x₂‖ := by ring
  rw [hsub_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hsupp, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
  calc c⁻¹ * ‖∫ y in S, (filippovHatKernel ε (x₁ - y) - filippovHatKernel ε (x₂ - y)) • g y‖
      ≤ c⁻¹ * (((ε⁻¹ * M) * ‖x₁ - x₂‖) * volume.real S) :=
        mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hc_pos.le)
    _ ≤ c⁻¹ * (((ε⁻¹ * M) * ‖x₁ - x₂‖) * (2 * volume.real (Metric.closedBall (0 : E) ε))) := by
        gcongr
    _ = K_real * ‖x₁ - x₂‖ := by dsimp only [K_real]; ring

/-- **Hahn-Banach containment lemma for radial hat mollification**: whenever `‖x - x₀‖ + ε ≤ δ`
and `volume N = 0`, `filippovMollify g ε x` lies in
`closure (convexHull ℝ (g '' (ball x₀ δ \ N)))`. -/
theorem filippovMollify_mem_closure_convexHull {g : E → E} {M ε δ : ℝ} (hε : 0 < ε)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bdd : ∀ y, ‖g y‖ ≤ M)
    {x x₀ : E} (hball : ‖x - x₀‖ + ε ≤ δ) {N : Set E} (hN : volume N = 0) :
    filippovMollify g ε x ∈ closure (convexHull ℝ (g '' (Metric.ball x₀ δ \ N))) := by
  let S : Set E := closure (convexHull ℝ (g '' (Metric.ball x₀ δ \ N)))
  by_contra hnot
  obtain ⟨l, u, hlx, hlS⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure hnot
  let c : ℝ := ∫ z : E, filippovHatKernel ε z
  have hc_pos : 0 < c := integral_filippovHatKernel_pos hε
  have hint := integrable_filippovHatKernel_smul hε hg_meas hg_bdd x
  have hl_eq : l (filippovMollify g ε x) =
      c⁻¹ * ∫ y : E, filippovHatKernel ε (x - y) * l (g y) := by
    rw [filippovMollify_apply, map_smul, smul_eq_mul, ← l.integral_comp_comm hint]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [smul_eq_mul])
  have hae_le :
      ∀ᵐ y ∂volume, filippovHatKernel ε (x - y) * u ≤ filippovHatKernel ε (x - y) * l (g y) := by
    filter_upwards [compl_mem_ae_iff.mpr hN] with y hyN
    by_cases hyx : ‖x - y‖ < ε
    · have hy_ball : y ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
          _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
          _ = ‖x - y‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
          _ < ε + ‖x - x₀‖ := by linarith
          _ ≤ δ := by linarith
      exact mul_le_mul_of_nonneg_left
        (hlS (g y) (subset_closure (subset_convexHull ℝ _ ⟨y, ⟨hy_ball, hyN⟩, rfl⟩))).le
        (filippovHatKernel_nonneg ε _)
    · push Not at hyx; rw [filippovHatKernel_eq_zero_of_le_norm hε hyx, zero_mul, zero_mul]
  have hint_le := integral_mono_ae ((integrable_filippovHatKernel_sub hε x).mul_const u)
    ((l.integrable_comp hint).congr (Eventually.of_forall fun y ↦ by simp [smul_eq_mul])) hae_le
  rw [integral_mul_const, integral_filippovHatKernel_sub ε x] at hint_le
  have hmul : c * u ≤ c * l (filippovMollify g ε x) := by
    rw [hl_eq]
    calc c * u ≤ ∫ y : E, filippovHatKernel ε (x - y) * l (g y) := hint_le
      _ = c * (c⁻¹ * ∫ y : E, filippovHatKernel ε (x - y) * l (g y)) := by
          field_simp [hc_pos.ne']
  linarith [le_of_mul_le_mul_left hmul hc_pos]

/-- **Filippov Differential Inclusion Existence Theorem** (global form on `ℝ`, assuming bounded
`AEStronglyMeasurable` field `g` on a finite-dimensional real normed space with Haar volume):
for every initial condition `(t₀, x₀)`, there exists a globally `M`-Lipschitz curve `x : ℝ → E`
with `x t₀ = x₀` which is a Filippov solution (`IsFilippovSolutionOn g S x`) on every set
`S ⊆ ℝ` (in particular on `Set.univ` and every compact interval `[a, b]`). -/
theorem exists_isFilippovSolutionOn_of_bounded_aestronglyMeasurable
    {g : E → E} {M : ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : ∀ y, ‖g y‖ ≤ M) (t₀ : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ LipschitzWith M.toNNReal x ∧ IsFilippovSolutionOn g Set.univ x := by
  have hM : 0 ≤ M := (norm_nonneg (g 0)).trans (hg_bdd 0)
  have hM_coe : (M.toNNReal : ℝ) = M := Real.coe_toNNReal M hM
  let ε : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  let g_n : ℕ → E → E := fun n ↦ filippovMollify g (ε n)
  choose K_n hlip_n using fun n : ℕ ↦ lipschitzWith_filippovMollify (hε_pos n) hg_meas hg_bdd
  let y : ℕ → ℝ → E := fun n t ↦ ODE.globalSolution (g_n n) (hlip_n n) x₀ (t - t₀)
  have hy_init : ∀ n : ℕ, y n t₀ = x₀ := fun n ↦ by
    dsimp only [y]; rw [sub_self, ODE.globalSolution_zero]
  have hy_deriv : ∀ (n : ℕ) (t : ℝ), HasDerivAt (y n) (g_n n (y n t)) t := fun n t ↦
    (ODE.hasDerivAt_globalSolution (g_n n) (hlip_n n) x₀ (t - t₀)).comp_sub_const t t₀
  have hy_lip : ∀ n : ℕ, LipschitzWith M.toNNReal (y n) := fun n ↦ by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [hM_coe, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    have hnorm_deriv : ∀ r ∈ (Set.univ : Set ℝ), ‖deriv (y n) r‖ ≤ M := fun r _ ↦ by
      rw [(hy_deriv n r).deriv]; exact norm_filippovMollify_le (hε_pos n) hg_meas hg_bdd (y n r)
    simpa [Real.norm_eq_abs, mul_comm] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ (hy_deriv n r).differentiableAt) hnorm_deriv (mem_univ t) (mem_univ s)
  let γ : ℕ → C(ℝ, E) := fun n ↦ ⟨y n, (hy_lip n).continuous⟩
  have hγ_equi : Equicontinuous (fun n ↦ ⇑(γ n)) := by
    refine (Metric.uniformEquicontinuous_iff.mpr
      fun δ hδ ↦ ⟨δ / (M + 1), by positivity, ?_⟩).equicontinuous
    intro s t hst n
    calc dist (γ n s) (γ n t) ≤ M * dist s t := by
          simpa [γ, hM_coe] using (hy_lip n).dist_le_mul s t
      _ ≤ M * (δ / (M + 1)) := mul_le_mul_of_nonneg_left hst.le hM
      _ < (M + 1) * (δ / (M + 1)) := mul_lt_mul_of_pos_right (lt_add_one M) (by positivity)
      _ = δ := by field_simp [(show (0 : ℝ) < M + 1 by positivity).ne']
  have hγ_pt : ∀ t : ℝ, ∃ Q : Set E, IsCompact Q ∧ ∀ n : ℕ, γ n t ∈ Q := fun t ↦ by
    refine ⟨Metric.closedBall x₀ (M * |t - t₀|),
      isCompact_closedBall x₀ (M * |t - t₀|), fun n ↦ ?_⟩
    rw [Metric.mem_closedBall, ← hy_init n]
    simpa [γ, hM_coe, Real.dist_eq] using (hy_lip n).dist_le_mul t t₀
  obtain ⟨x_c, -, φ, hφ_mono, hφ_tend⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hγ_equi hγ_pt).tendsto_subseq
      fun n ↦ subset_closure (Set.mem_range_self n)
  have hloc : TendstoLocallyUniformly (fun k t ↦ y (φ k) t) x_c atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hφ_tend
  have hpt : ∀ t : ℝ, Tendsto (fun k ↦ y (φ k) t) atTop (𝓝 (x_c t)) := fun t ↦
    ((continuous_eval_const t).tendsto x_c).comp hφ_tend
  have hx_init : x_c t₀ = x₀ :=
    tendsto_nhds_unique (hpt t₀) (tendsto_const_nhds.congr fun k ↦ (hy_init (φ k)).symm)
  have hx_lip : LipschitzWith M.toNNReal x_c := LipschitzWith.of_dist_le_mul fun s t ↦
    le_of_tendsto_of_tendsto' ((hpt s).dist (hpt t)) tendsto_const_nhds
      fun k ↦ (hy_lip (φ k)).dist_le_mul s t
  refine ⟨x_c, hx_init, hx_lip, IsFilippovSolutionOn.of_lipschitzWith hx_lip ?_⟩
  filter_upwards [ae_restrict_of_ae (hx_lip.ae_differentiableAt (μ := volume))] with t ht_diff
  rw [mem_filippovConvexification_iff]
  intro δ hδ N hN
  let S : Set E := closure (convexHull ℝ (g '' (Metric.ball (x_c t) δ \ N)))
  have hS_closed : IsClosed S := isClosed_closure
  have hS_conv : Convex ℝ S := (convex_convexHull ℝ _).closure
  obtain ⟨V, hV_nhds, hV_unif⟩ :=
    Metric.tendstoLocallyUniformly_iff.mp hloc (δ / 3) (by positivity) t
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let h₀ : ℝ := min r₁ (δ / (3 * (M + 1)))
  have hh₀ : 0 < h₀ := lt_min hr₁ (by positivity)
  have hslope_mem : ∀ h ∈ Set.Ioo 0 h₀, h⁻¹ • (x_c (t + h) - x_c t) ∈ S := fun h hh ↦ by
    have hsub_V : Icc t (t + h) ⊆ V := fun s hs ↦ hr₁_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact (sub_le_iff_le_add'.mpr hs.2).trans_lt (hh.2.trans_le (min_le_left _ _))
    have hε_ev : ∀ᶠ k in atTop, ε (φ k) < δ / 3 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
        (gt_mem_nhds (by positivity))
    have happrox_mem : ∀ᶠ k in atTop, h⁻¹ • (y (φ k) (t + h) - y (φ k) t) ∈ S := by
      filter_upwards [hε_ev, hV_unif] with k hkε hkV
      have hvol_ne0 : volume (Ioc t (t + h)) ≠ 0 := by
        rw [Real.volume_Ioc, add_sub_cancel_left, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact hh.1
      have hderiv_cont : Continuous (fun s ↦ g_n (φ k) (y (φ k) s)) :=
        (hlip_n (φ k)).continuous.comp (hy_lip (φ k)).continuous
      have hftc : y (φ k) (t + h) - y (φ k) t = ∫ s in t..(t + h), g_n (φ k) (y (φ k) s) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hy_deriv (φ k) s) (hderiv_cont.intervalIntegrable t (t + h))).symm
      have havg_eq : h⁻¹ • (y (φ k) (t + h) - y (φ k) t) =
          ⨍ s in Ioc t (t + h), g_n (φ k) (y (φ k) s) ∂volume := by
        rw [hftc]
        simp only [setAverage_eq, measureReal_def, Real.volume_Ioc, add_sub_cancel_left,
          ENNReal.toReal_ofReal hh.1.le,
          intervalIntegral.integral_of_le (by linarith [hh.1] : t ≤ t + h)]
      rw [havg_eq]
      refine hS_conv.set_average_mem hS_closed hvol_ne0
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) ?_ hderiv_cont.integrableOn_Ioc
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs_Icc : s ∈ Icc t (t + h) := Ioc_subset_Icc_self hs
      have hball_le : ‖y (φ k) s - x_c t‖ + ε (φ k) ≤ δ := by
        have h1 : ‖y (φ k) s - x_c s‖ < δ / 3 := by
          rw [← dist_eq_norm, dist_comm]; exact hkV s (hsub_V hs_Icc)
        have h2 : ‖x_c s - x_c t‖ ≤ M * |s - t| := by
          simpa [hM_coe, dist_eq_norm] using hx_lip.dist_le_mul s t
        have h3 : M * |s - t| ≤ δ / 3 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs_Icc.1)]
          have hst : s - t ≤ h₀ := (sub_le_iff_le_add'.mpr hs_Icc.2).trans hh.2.le
          calc M * (s - t) ≤ M * h₀ := mul_le_mul_of_nonneg_left hst hM
            _ ≤ M * (δ / (3 * (M + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM
            _ ≤ (M + 1) * (δ / (3 * (M + 1))) :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
            _ = δ / 3 := by field_simp [(show (0 : ℝ) < M + 1 by positivity).ne']
        calc ‖y (φ k) s - x_c t‖ + ε (φ k)
            = ‖(y (φ k) s - x_c s) + (x_c s - x_c t)‖ + ε (φ k) := by abel_nf
          _ ≤ ‖y (φ k) s - x_c s‖ + ‖x_c s - x_c t‖ + ε (φ k) := by
              gcongr; exact norm_add_le _ _
          _ ≤ δ / 3 + δ / 3 + δ / 3 := by linarith
          _ = δ := by ring
      exact filippovMollify_mem_closure_convexHull (hε_pos (φ k)) hg_meas hg_bdd hball_le hN
    exact hS_closed.mem_of_tendsto (tendsto_const_nhds.smul ((hpt (t + h)).sub (hpt t)))
      happrox_mem
  have hev_mem : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (x_c (t + h) - x_c t) ∈ S := by
    filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh; exact hslope_mem h hh
  exact hS_closed.mem_of_tendsto ht_diff.hasDerivAt.tendsto_slope_zero_right hev_mem

/-- **Filippov Differential Inclusion Existence Theorem** for a bounded measurable vector field
`g : E → E` on a finite-dimensional real normed space with Haar volume. -/
theorem exists_isFilippovSolutionOn_of_bounded_measurable
    {g : E → E} {M : ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∀ y, ‖g y‖ ≤ M) (t₀ : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ LipschitzWith M.toNNReal x ∧ IsFilippovSolutionOn g Set.univ x :=
  exists_isFilippovSolutionOn_of_bounded_aestronglyMeasurable
    hg_meas.stronglyMeasurable.aestronglyMeasurable hg_bdd t₀ x₀

end Mollifier

end FilippovExistence

/-! ### 5. Sliding-Mode Witnesses and Sharpness Counterexamples -/

section FilippovWitnessesAndSharpness

/-- **1D discontinuous relay Filippov witness**: for `g(x) = 1` (`x ≤ 0`) and `-1` (`x > 0`),
`0 ∈ filippovConvexification g 0`, the constant zero trajectory is a Filippov solution on `ℝ`, yet
no differentiable classical solution starting at `x(0) = 0` exists on `[0, 1]`. -/
theorem witness_relay_filippovConvexification_and_no_classical :
    let g : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else -1
    (0 : ℝ) ∈ filippovConvexification g 0 ∧ IsFilippovSolutionOn g Set.univ (fun _ : ℝ ↦ 0) ∧
      ¬ ∃ x : ℝ → ℝ, x 0 = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (g (x t)) t := by
  intro g
  have h0_mem : (0 : ℝ) ∈ filippovConvexification g 0 := by
    rw [mem_filippovConvexification_iff]; intro δ hδ N hN
    have hne₁ : ((Metric.ball 0 δ ∩ Iio 0) \ N).Nonempty := by
      by_contra hne; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      have hne0 : (Metric.ball (0 : ℝ) δ ∩ Iio 0).Nonempty :=
        ⟨-(δ / 2), by
          rw [mem_inter_iff, Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_eq_abs,
            abs_of_pos (half_pos hδ), mem_Iio]
          constructor <;> linarith⟩
      exact ((Metric.isOpen_ball.inter isOpen_Iio).measure_pos volume hne0).ne'
        (measure_mono_null hne hN)
    obtain ⟨y₁, ⟨hy₁b, hy₁neg⟩, hy₁N⟩ := hne₁
    have hne₂ : ((Metric.ball 0 δ ∩ Ioi 0) \ N).Nonempty := by
      by_contra hne; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      have hne0 : (Metric.ball (0 : ℝ) δ ∩ Ioi 0).Nonempty :=
        ⟨δ / 2, by
          rw [mem_inter_iff, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
            abs_of_pos (half_pos hδ), mem_Ioi]
          constructor <;> linarith⟩
      exact ((Metric.isOpen_ball.inter isOpen_Ioi).measure_pos volume hne0).ne'
        (measure_mono_null hne hN)
    obtain ⟨y₂, ⟨hy₂b, hy₂pos⟩, hy₂N⟩ := hne₂
    have h1 : (1 : ℝ) ∈ convexHull ℝ (g '' (Metric.ball 0 δ \ N)) :=
      subset_convexHull ℝ _ ⟨y₁, ⟨hy₁b, hy₁N⟩, by simp [g, hy₁neg.le]⟩
    have hm1 : (-1 : ℝ) ∈ convexHull ℝ (g '' (Metric.ball 0 δ \ N)) :=
      subset_convexHull ℝ _ ⟨y₂, ⟨hy₂b, hy₂N⟩, by simp [g, not_le.mpr hy₂pos]⟩
    have havg : (0 : ℝ) = (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (-1 : ℝ) := by norm_num
    have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h0_conv : (0 : ℝ) ∈ convexHull ℝ (g '' (Metric.ball 0 δ \ N)) := by
      have hc := (convex_convexHull ℝ _) h1 hm1 ha ha (by norm_num)
      rwa [← havg] at hc
    exact subset_closure h0_conv
  refine ⟨h0_mem, IsFilippovSolutionOn.of_lipschitzWith (K := 0) (LipschitzWith.const 0)
    (Eventually.of_forall fun t ↦ by simpa [deriv_const] using h0_mem), ?_⟩
  rintro ⟨x, hx0, hderiv⟩
  have hx_cont : ContinuousOn x (Icc 0 1) := fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt
  have hle0 : ∀ t ∈ Icc (0 : ℝ) 1, x t ≤ 0 := fun t₀ ht₀ ↦ by
    by_contra hpos; push Not at hpos
    let T : Set ℝ := {t ∈ Icc 0 t₀ | x t ≤ 0}; let s : ℝ := sSup T
    have hT_bdd : BddAbove T := ⟨t₀, fun _ h ↦ h.1.2⟩
    have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, ht₀.1⟩, hx0.le⟩
    have hs_ge : 0 ≤ s := le_csSup hT_bdd h0T
    have hs_le : s ≤ t₀ := csSup_le ⟨0, h0T⟩ fun _ h ↦ h.1.2
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs_ge, hs_le.trans ht₀.2⟩
    have hxs : x s ≤ 0 := by
      by_contra hs_pos; push Not at hs_pos
      obtain ⟨δ, hδ, hδ_pos⟩ := Metric.continuousAt_iff.mp
        (hderiv s hs1).continuousAt (x s / 2) (half_pos hs_pos)
      obtain ⟨u, huT, hus⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ (sub_lt_self s hδ)
      have hu_lt : dist u s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hT_bdd huT))]
        linarith
      linarith [abs_lt.mp (by simpa [Real.dist_eq] using hδ_pos hu_lt), huT.2]
    have hlt : s < t₀ := lt_of_le_of_ne hs_le fun h ↦ by rw [h] at hxs; linarith
    have hd_on : ∀ u ∈ interior (Icc s t₀), deriv x u ≤ -1 := fun u hu ↦ by
      have hu' : u ∈ Ioo s t₀ := by rw [← interior_Icc]; exact hu
      have hux : 0 < x u := by
        by_contra hle; exact absurd (le_csSup hT_bdd
          ⟨⟨hs_ge.trans hu'.1.le, hu'.2.le⟩, not_lt.mp hle⟩) (not_le.mpr hu'.1)
      rw [(hderiv u ⟨hs_ge.trans hu'.1.le, hu'.2.le.trans ht₀.2⟩).deriv]
      simp [g, not_le.mpr hux]
    have hmv := (convex_Icc s t₀).image_sub_le_mul_sub_of_deriv_le
      (hx_cont.mono (Icc_subset_Icc hs_ge ht₀.2))
      (fun u hu ↦ by
        have hu' : u ∈ Ioo s t₀ := by rw [← interior_Icc]; exact hu
        exact ((hderiv u ⟨hs_ge.trans hu'.1.le, hu'.2.le.trans ht₀.2⟩).differentiableAt
          ).differentiableWithinAt)
      hd_on s (left_mem_Icc.mpr hlt.le) t₀ (right_mem_Icc.mpr hlt.le) hlt.le
    linarith
  have hge0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t := fun t₀ ht₀ ↦ by
    by_contra hneg; push Not at hneg
    let T : Set ℝ := {t ∈ Icc 0 t₀ | 0 ≤ x t}; let s : ℝ := sSup T
    have hT_bdd : BddAbove T := ⟨t₀, fun _ h ↦ h.1.2⟩
    have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, ht₀.1⟩, hx0.ge⟩
    have hs_ge : 0 ≤ s := le_csSup hT_bdd h0T
    have hs_le : s ≤ t₀ := csSup_le ⟨0, h0T⟩ fun _ h ↦ h.1.2
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs_ge, hs_le.trans ht₀.2⟩
    have hxs : 0 ≤ x s := by
      by_contra hs_neg; push Not at hs_neg
      obtain ⟨δ, hδ, hδ_neg⟩ := Metric.continuousAt_iff.mp
        (hderiv s hs1).continuousAt (-x s / 2) (by linarith)
      obtain ⟨u, huT, hus⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ (sub_lt_self s hδ)
      have hu_lt : dist u s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hT_bdd huT))]
        linarith
      linarith [abs_lt.mp (by simpa [Real.dist_eq] using hδ_neg hu_lt), huT.2]
    have hlt : s < t₀ := lt_of_le_of_ne hs_le fun h ↦ by rw [h] at hxs; linarith
    have hd_on : ∀ u ∈ interior (Icc s t₀), (1 : ℝ) ≤ deriv x u := fun u hu ↦ by
      have hu' : u ∈ Ioo s t₀ := by rw [← interior_Icc]; exact hu
      have hux : x u < 0 := by
        by_contra hge; exact absurd (le_csSup hT_bdd
          ⟨⟨hs_ge.trans hu'.1.le, hu'.2.le⟩, not_lt.mp hge⟩) (not_le.mpr hu'.1)
      rw [(hderiv u ⟨hs_ge.trans hu'.1.le, hu'.2.le.trans ht₀.2⟩).deriv]
      simp [g, hux.le]
    have hmv := (convex_Icc s t₀).mul_sub_le_image_sub_of_le_deriv
      (hx_cont.mono (Icc_subset_Icc hs_ge ht₀.2))
      (fun u hu ↦ by
        have hu' : u ∈ Ioo s t₀ := by rw [← interior_Icc]; exact hu
        exact ((hderiv u ⟨hs_ge.trans hu'.1.le, hu'.2.le.trans ht₀.2⟩).differentiableAt
          ).differentiableWithinAt)
      hd_on s (left_mem_Icc.mpr hlt.le) t₀ (right_mem_Icc.mpr hlt.le) hlt.le
    linarith
  have hx_zero : ∀ t ∈ Icc (0 : ℝ) 1, x t = 0 := fun t ht ↦ le_antisymm (hle0 t ht) (hge0 t ht)
  have hd0 : HasDerivAt x 0 (1 / 2) :=
    (hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun t ht ↦
        hx_zero t (Ioo_subset_Icc_self ht))
  have hd1 := hderiv (1 / 2) (by norm_num)
  rw [hx_zero (1 / 2) (by norm_num)] at hd1
  have heq := hd0.unique hd1
  norm_num [g] at heq

/-- **2D planar sliding-mode Filippov witness**: on `Fin 2 → ℝ` across the switching surface
`ker (proj 0)`, `f₁ = (-1, 1)` on `{x₀ > 0}` and `f₂ = (1, 1)` on `{x₀ < 0}` enter the attracting
sliding regime with Filippov sliding vector `(0, 1) ∈ filippovConvexification g (0, 0)`,
generating the sliding trajectory `x(t) = (0, t)`. -/
theorem witness_planarSliding_filippov :
    let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x i ↦ if i = 0 then (if x 0 ≤ 0 then 1 else -1) else 1
    let ν : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let f₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![-1, 1]
    let f₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1, 1]
    (filippovRegime ν.toLinearMap (f₁ 0) (f₂ 0)).IsSliding ∧
      ODE.filippovSlidingVec ν.toLinearMap (f₁ 0) (f₂ 0) = ![0, 1] ∧
      ![0, 1] ∈ filippovConvexification g 0 ∧
      IsFilippovSolutionOn g Set.univ (fun t : ℝ ↦ t • ![0, 1]) := by
  intro g ν f₁ f₂
  have hν_ne : ν ≠ 0 := fun h ↦ by
    have := DFunLike.congr_fun h ![1, 0]; simp [ν] at this
  have hν_f₁ : ν.toLinearMap (f₁ 0) = -1 := by simp [ν, f₁]
  have hν_f₂ : ν.toLinearMap (f₂ 0) = 1 := by simp [ν, f₂]
  have hsl : (filippovRegime ν.toLinearMap (f₁ 0) (f₂ 0)).IsSliding := by
    rw [isSliding_filippovRegime_iff, ODE.isFilippovSliding_iff, hν_f₁, hν_f₂]; norm_num
  have hvec : ODE.filippovSlidingVec ν.toLinearMap (f₁ 0) (f₂ 0) = ![0, 1] := by
    rw [ODE.filippovSlidingVec_def, ODE.filippovWeight_def, hν_f₁, hν_f₂]
    ext i; fin_cases i <;> simp [f₁, f₂]; norm_num
  have hmem_at : ∀ t : ℝ, (![0, 1] : Fin 2 → ℝ) ∈ filippovConvexification g (t • ![0, 1]) :=
    fun t ↦ by
      suffices h : ODE.filippovSlidingVec ν.toLinearMap (f₁ 0) (f₂ 0) ∈
          filippovConvexification g (t • ![0, 1]) by
        rwa [hvec] at h
      refine filippovSlidingVec_mem_filippovConvexification hν_ne (by simp [ν]) one_pos
        continuousAt_const continuousAt_const
        (fun y _ hy ↦ by
          ext i
          fin_cases i
          · simp [g, f₁, not_le.mpr (by simpa [ν] using hy)]
          · simp [g, f₁])
        (fun y _ hy ↦ by
          ext i
          fin_cases i
          · simp [g, f₂, (by simpa [ν] using hy : y 0 < 0).le]
          · simp [g, f₂])
        hsl
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ t • (![0, 1] : Fin 2 → ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
      ← Real.dist_eq]
    have hnorm : ‖(![0, 1] : Fin 2 → ℝ)‖ = 1 := by
      simp [Pi.norm_def, Fin.univ_succ]
    simp [hnorm]
  refine ⟨hsl, hvec, by simpa using hmem_at 0, IsFilippovSolutionOn.of_lipschitzWith hlip ?_⟩
  refine Eventually.of_forall fun t ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ s • (![0, 1] : Fin 2 → ℝ)) ![0, 1] t := by
    simpa using (hasDerivAt_id t).smul_const (![0, 1] : Fin 2 → ℝ)
  rw [hd.deriv]
  exact hmem_at t

/-- **Sharpness 1 (convexification essential)**: for the relay field `g`,
`0 ∈ filippovConvexification g 0`, whereas without taking `convexHull`, `0` does not lie in the
essential cluster set `⋂ (δ > 0) (N) (_ : volume N = 0), closure (g '' (ball 0 δ \ N))`. -/
theorem sharpness_convexHull_essential :
    let g : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else -1
    (0 : ℝ) ∈ filippovConvexification g 0 ∧
      (0 : ℝ) ∉ ⋂ (δ : ℝ) (_ : 0 < δ) (N : Set ℝ) (_ : volume N = 0),
        closure (g '' (Metric.ball 0 δ \ N)) := by
  intro g
  refine ⟨witness_relay_filippovConvexification_and_no_classical.1, fun hmem ↦ ?_⟩
  have hcl := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hmem 1) one_pos) ∅)
    measure_empty
  have hsub : g '' (Metric.ball (0 : ℝ) 1 \ ∅) ⊆ ({-1, 1} : Set ℝ) := by
    rintro _ ⟨y, _, rfl⟩; by_cases hy : y ≤ 0 <;> simp [g, hy]
  have hcl_sub : closure (g '' (Metric.ball (0 : ℝ) 1 \ ∅)) ⊆ ({-1, 1} : Set ℝ) :=
    closure_minimal hsub (Set.toFinite ({-1, 1} : Set ℝ)).isClosed
  have h01 := hcl_sub hcl
  norm_num at h01

/-- **Sharpness 2 (null-set exclusion essential)**: for `g(0) = 1` and `g(x) = 0` (`x ≠ 0`),
`1 ∉ filippovConvexification g 0`, whereas omitting null-set exclusion places `1` in
`closure (convexHull ℝ (g '' ball 0 δ))` for every `δ > 0`. -/
theorem sharpness_nullSet_exclusion_essential :
    let g : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 0
    (1 : ℝ) ∉ filippovConvexification g 0 ∧
      ∀ δ > 0, (1 : ℝ) ∈ closure (convexHull ℝ (g '' Metric.ball 0 δ)) := by
  intro g
  refine ⟨fun hmem ↦ ?_, fun δ hδ ↦ subset_closure (subset_convexHull ℝ _
    ⟨0, Metric.mem_ball_self hδ, by simp [g]⟩)⟩
  have hcl := (mem_filippovConvexification_iff.mp hmem) 1 one_pos {0} (measure_singleton (0 : ℝ))
  have himg : g '' (Metric.ball (0 : ℝ) 1 \ {0}) ⊆ ({0} : Set ℝ) := by
    rintro _ ⟨y, ⟨_, hy0⟩, rfl⟩; simp [g, show y ≠ 0 from hy0]
  have h0 := (closure_minimal (convexHull_min himg (convex_singleton 0)) isClosed_singleton) hcl
  norm_num at h0

/-- **Sharpness 3 (boundedness essential — finite-time blowup)**: the unbounded continuous field
`g(x) = x ^ 2` admits no Filippov solution on `[0, 2]` with `x(0) = 1`. -/
theorem sharpness_boundedness_essential_blowup :
    ¬ ∃ x : ℝ → ℝ, x 0 = 1 ∧ IsFilippovSolutionOn (fun y : ℝ ↦ y ^ 2) (Icc 0 2) x := by
  rintro ⟨x, hx0, hx_sol⟩
  have hx_ac : AbsolutelyContinuousOnInterval x 0 2 :=
    hx_sol.absolutelyContinuousOnInterval zero_le_two Subset.rfl
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2),
      DifferentiableAt ℝ x t ∧ deriv x t = (x t) ^ 2 := by
    filter_upwards [(isFilippovSolutionOn_iff.mp hx_sol).2] with t ⟨ht_d, ht_mem⟩
    refine ⟨ht_d, ?_⟩
    rw [filippovConvexification_eq_singleton_of_continuousAt
      ((continuous_pow 2).continuousAt), mem_singleton_iff] at ht_mem
    exact ht_mem
  have hge1 : ∀ t ∈ Icc (0 : ℝ) 2, 1 ≤ x t := fun t ht ↦ by
    have hsub : uIcc 0 t ⊆ uIcc (0 : ℝ) 2 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_two]; exact Icc_subset_Icc_right ht.2
    have hftc := (hx_ac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, deriv x s := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hderiv_ae]
        with s hs
      rw [hs.2]; exact sq_nonneg (x s)
    linarith
  let φ : ℝ → ℝ := fun y ↦ -y⁻¹
  have hφ_lip : LipschitzOnWith 1 φ (Ici (1 : ℝ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have ha1 : 1 ≤ a := ha
    have hb1 : 1 ≤ b := hb
    have ha0 : (0 : ℝ) < a := lt_of_lt_of_le one_pos ha1
    have hb0 : (0 : ℝ) < b := lt_of_lt_of_le one_pos hb1
    have heq : φ a - φ b = (a - b) / (a * b) := by dsimp only [φ]; field_simp; ring
    rw [heq, abs_div, abs_of_pos (mul_pos ha0 hb0)]
    exact div_le_self (abs_nonneg _) (by nlinarith)
  have hψ_ac : AbsolutelyContinuousOnInterval (φ ∘ x) 0 1 :=
    hφ_lip.comp_absolutelyContinuousOnInterval
      (fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        exact hge1 t ⟨ht.1, ht.2.trans one_le_two⟩)
      (hx_ac.mono (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le zero_le_two]
        exact Icc_subset_Icc_right one_le_two))
  have hψ_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), deriv (φ ∘ x) t = 1 := by
    filter_upwards
      [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right one_le_two) hderiv_ae,
        ae_restrict_mem measurableSet_Icc] with t ⟨ht_d, ht_sq⟩ ht
    have hxt1 : 1 ≤ x t := hge1 t ⟨ht.1, ht.2.trans one_le_two⟩
    have hxt0 : x t ≠ 0 := (lt_of_lt_of_le one_pos hxt1).ne'
    have hcomp : HasDerivAt (φ ∘ x) (-(-(x t ^ 2)⁻¹ * deriv x t)) t := by
      simpa [Function.comp_def, φ] using (hasDerivAt_inv hxt0).neg.comp t ht_d.hasDerivAt
    calc deriv (φ ∘ x) t = -(-(x t ^ 2)⁻¹ * deriv x t) := hcomp.deriv
      _ = 1 := by rw [ht_sq]; field_simp
  have hftc := hψ_ac.integral_deriv_eq_sub_of_finiteDimensional
  have hint_eq : (∫ t in (0 : ℝ)..1, deriv (φ ∘ x) t) = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcongr : (∫ t in Ioc (0 : ℝ) 1, deriv (φ ∘ x) t) = ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
      setIntegral_congr_ae measurableSet_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hψ_deriv))
    rw [hcongr]
    simp
  have hneg_inv : -((x 1)⁻¹) = 0 := by
    have h1 := hftc.symm.trans hint_eq
    simpa [φ, hx0] using h1
  have hx1_pos : (0 : ℝ) < x 1 := lt_of_lt_of_le one_pos (hge1 1 (by norm_num))
  linarith [inv_pos.mpr hx1_pos]

end FilippovWitnessesAndSharpness

end Optimization
