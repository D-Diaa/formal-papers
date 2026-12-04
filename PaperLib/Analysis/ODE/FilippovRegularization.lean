/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Filippov Set-Valued Regularization of Discontinuous Vector Fields

This module defines the classical Filippov set-valued regularization of a vector field
`f : E → E` on a real normed space equipped with a Borel-compatible measure `μ`:
$$
  H_f(x) = \bigcap_{\rho > 0} \bigcap_{\mu(N) = 0}
    \overline{\mathrm{co}}\bigl(f(\mathcal{B}(x, \rho) \setminus N)\bigr),
$$
and establishes its core convex-analytic, continuity, projection, and Marchaud regularity
properties:

1. **Definition and basic structure** (`ODE.filippovRegularization`,
   `ODE.filippovRegularization_def`, `ODE.mem_filippovRegularization_iff`,
   `ODE.convex_filippovRegularization`, `ODE.isClosed_filippovRegularization`): convexity and
   closedness of every value `H_f(x)` on arbitrary real normed spaces.
2. **Closed-convex upper-hemicontinuous localization**
   (`ODE.filippovRegularization_subset_of_ae_thickening`): if a closed convex set `S` captures
   `f(y)` up to arbitrary `ε`-thickenings almost everywhere near `x`, then `H_f(x) ⊆ S`.
3. **Continuity collapse, continuous translation, and signum/projection calculus**
   (`ODE.mem_filippovRegularization_of_continuousAt`,
   `ODE.filippovRegularization_eq_singleton_of_continuousAt`,
   `ODE.filippovRegularization_add_continuousAt`,
   `ODE.filippovRegularization_clm_image_subset`,
   `ODE.filippovRegularization_smul_scalarSgn_subset`): reduction to `{f(x)}` at points of
   continuity, additive splitting `H_{g+f}(x) = {g(x)} + H_f(x)` for continuous `g`, continuous
   linear image bounds, and outer inclusion for discontinuous signum feedback `c(y) • sgn(s(y))`.
4. **Marchaud regularity under local boundedness**
   (`ODE.isMarchaudMap_filippovRegularization`): on real normed spaces with an open-positive
   measure, local boundedness of `f` implies `ODE.IsMarchaudMap (H_f)`.
5. **Nontrivial witnesses** (`ODE.filippovRegularization_scalarSgn_zero`,
   `ODE.not_mem_filippovRegularization_zero`): exact computation `H_{sgn}(0) = [-1, 1]` and
   non-membership witness for the zero field.

## Main declarations

- `ODE.filippovRegularization`, `ODE.filippovRegularization_def`,
  `ODE.mem_filippovRegularization_iff`.
- `ODE.convex_filippovRegularization`, `ODE.isClosed_filippovRegularization`.
- `ODE.filippovRegularization_subset_of_ae_thickening`,
  `ODE.mem_filippovRegularization_of_continuousAt`,
  `ODE.filippovRegularization_eq_singleton_of_continuousAt`,
  `ODE.filippovRegularization_add_continuousAt`,
  `ODE.filippovRegularization_clm_image_subset`,
  `ODE.filippovRegularization_smul_scalarSgn_subset`.
- `ODE.isMarchaudMap_filippovRegularization`.
- `ODE.filippovRegularization_scalarSgn_zero`, `ODE.not_mem_filippovRegularization_zero`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology Pointwise

namespace ODE

/-! ## 1. Filippov Set-Valued Regularization and Convex Localization -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **Filippov set-valued regularization** of a vector field `f : E → E` with respect to a measure
`μ`: the intersection over all radii `ρ > 0` and `μ`-null sets `N` of the closed convex hulls of
`f (Metric.ball x ρ \ N)`. -/
@[expose] def filippovRegularization (μ : Measure E) (f : E → E) (x : E) : Set E :=
  ⋂ (ρ > (0 : ℝ)) (N : Set E) (_ : μ N = 0),
    closure (convexHull ℝ (f '' (Metric.ball x ρ \ N)))

/-- Definitional unfolding of `ODE.filippovRegularization`. -/
theorem filippovRegularization_def (μ : Measure E) (f : E → E) (x : E) :
    filippovRegularization μ f x =
      ⋂ (ρ > (0 : ℝ)) (N : Set E) (_ : μ N = 0),
        closure (convexHull ℝ (f '' (Metric.ball x ρ \ N))) := rfl

/-- Membership characterization for `ODE.filippovRegularization`. -/
@[simp, grind =]
theorem mem_filippovRegularization_iff {μ : Measure E} {f : E → E} {x v : E} :
    v ∈ filippovRegularization μ f x ↔
      ∀ ρ > (0 : ℝ), ∀ N : Set E, μ N = 0 →
        v ∈ closure (convexHull ℝ (f '' (Metric.ball x ρ \ N))) := by
  simp [filippovRegularization_def]

/-- Every value `ODE.filippovRegularization μ f x` is convex over `ℝ`. -/
theorem convex_filippovRegularization (μ : Measure E) (f : E → E) (x : E) :
    Convex ℝ (filippovRegularization μ f x) := by
  rw [filippovRegularization_def]
  refine convex_iInter fun ρ ↦ convex_iInter fun _ ↦ convex_iInter fun N ↦ convex_iInter fun _ ↦ ?_
  exact (convex_convexHull ℝ _).closure

/-- Every value `ODE.filippovRegularization μ f x` is closed. -/
theorem isClosed_filippovRegularization (μ : Measure E) (f : E → E) (x : E) :
    IsClosed (filippovRegularization μ f x) := by
  rw [filippovRegularization_def]
  refine isClosed_iInter fun ρ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun N ↦
    isClosed_iInter fun _ ↦ isClosed_closure

omit [MeasurableSpace E] in
private lemma convex_thickening_of_convex {S : Set E} (hS : Convex ℝ S) (ε : ℝ) :
    Convex ℝ (Metric.thickening ε S) := by
  by_cases hε : 0 < ε
  · have heq : Metric.thickening ε S = S + Metric.ball (0 : E) ε := by
      ext z
      simp only [Metric.mem_thickening_iff, Set.mem_add, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨s, hs, hzs⟩
        refine ⟨s, hs, z - s, ?_, add_sub_cancel s z⟩
        rwa [dist_eq_norm] at hzs
      · rintro ⟨s, hs, w, hw, rfl⟩
        refine ⟨s, hs, ?_⟩
        simpa [dist_eq_norm] using hw
    rw [heq]
    exact hS.add (convex_ball (0 : E) ε)
  · rw [Metric.thickening_of_nonpos (not_lt.mp hε)]
    exact convex_empty

/-- **Closed-convex upper-hemicontinuous localization**: if `S : Set E` is closed and convex and
for every `ε > 0` there exist `ρ > 0` and a `μ`-null set `N` such that `f y ∈ Metric.thickening ε S`
for all `y ∈ Metric.ball x ρ \ N`, then `ODE.filippovRegularization μ f x ⊆ S`. -/
theorem filippovRegularization_subset_of_ae_thickening {μ : Measure E} {f : E → E} {x : E}
    {S : Set E} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hthick : ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ N : Set E, μ N = 0 ∧
      ∀ y ∈ Metric.ball x ρ \ N, f y ∈ Metric.thickening ε S) :
    filippovRegularization μ f x ⊆ S := by
  intro v hv
  by_cases hS_ne : S.Nonempty
  · rw [hS_closed.mem_iff_infDist_zero hS_ne]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
    rw [zero_add]
    obtain ⟨ρ, hρ, N, hN, hsub⟩ := hthick (ε / 2) (half_pos hε)
    have hv_mem := mem_filippovRegularization_iff.mp hv ρ hρ N hN
    have hclos_conv : Convex ℝ (closure (Metric.thickening (ε / 2) S)) :=
      (convex_thickening_of_convex hS_conv (ε / 2)).closure
    have hhull : closure (convexHull ℝ (f '' (Metric.ball x ρ \ N))) ⊆
        closure (Metric.thickening (ε / 2) S) :=
      closure_minimal
        (convexHull_min (by rintro _ ⟨y, hy, rfl⟩; exact subset_closure (hsub y hy)) hclos_conv)
        isClosed_closure
    have hv_thick := hhull hv_mem
    have hsub_cthick : closure (Metric.thickening (ε / 2) S) ⊆ Metric.cthickening (ε / 2) S :=
      closure_minimal (Metric.thickening_subset_cthickening (ε / 2) S) Metric.isClosed_cthickening
    have hle : Metric.infDist v S ≤ ε / 2 := by
      rw [Metric.infDist]
      exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le
        (Metric.mem_cthickening_iff.mp (hsub_cthick hv_thick))
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    obtain ⟨ρ, hρ, N, hN, hsub⟩ := hthick 1 zero_lt_one
    have himg_empty : f '' (Metric.ball x ρ \ N) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨y, hy, rfl⟩
      have hmem := hsub y hy
      simp [hS_ne] at hmem
    have hv_mem := mem_filippovRegularization_iff.mp hv ρ hρ N hN
    simp [himg_empty] at hv_mem

end Definition

/-! ## 2. Points of Continuity, Continuous Translation, and Signum Calculus -/

section ContinuityAndSignum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

omit [NormedSpace ℝ E] in
private lemma ball_diff_nonempty_of_measure_eq_zero {μ : Measure E} [μ.IsOpenPosMeasure]
    {x : E} {ρ : ℝ} (hρ : 0 < ρ) {N : Set E} (hN : μ N = 0) :
    (Metric.ball x ρ \ N).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  have hpos : 0 < μ (Metric.ball x ρ) :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hρ)
  have hle : μ (Metric.ball x ρ) ≤ μ N := measure_mono hemp
  rw [hN] at hle
  exact hpos.not_ge hle

/-- At any point of continuity `x` of `f` (for an open-positive measure `μ`), `f x` belongs to
`ODE.filippovRegularization μ f x`. -/
theorem mem_filippovRegularization_of_continuousAt {μ : Measure E} [μ.IsOpenPosMeasure]
    {f : E → E} {x : E} (hf : ContinuousAt f x) :
    f x ∈ filippovRegularization μ f x := by
  rw [mem_filippovRegularization_iff]
  intro ρ hρ N hN
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hf ε hε
  have hmin : 0 < min ρ δ := lt_min hρ hδ
  obtain ⟨y, hy⟩ := ball_diff_nonempty_of_measure_eq_zero hmin hN
  have hy_dist : dist y x < min ρ δ := Metric.mem_ball.mp hy.1
  refine ⟨f y, subset_convexHull ℝ (f '' (Metric.ball x ρ \ N))
    ⟨y, ⟨Metric.mem_ball.mpr (hy_dist.trans_le (min_le_left ρ δ)), hy.2⟩, rfl⟩, ?_⟩
  rw [dist_comm]
  exact hmap (hy_dist.trans_le (min_le_right ρ δ))

/-- At any point of continuity `x` of `f` (for an open-positive measure `μ`), the Filippov
regularization collapses to the singleton `{f x}`. -/
theorem filippovRegularization_eq_singleton_of_continuousAt {μ : Measure E} [μ.IsOpenPosMeasure]
    {f : E → E} {x : E} (hf : ContinuousAt f x) :
    filippovRegularization μ f x = {f x} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    (mem_filippovRegularization_of_continuousAt hf))
  refine filippovRegularization_subset_of_ae_thickening isClosed_singleton (convex_singleton _) ?_
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine ⟨δ, hδ, ∅, measure_empty, fun y hy ↦ ?_⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨f x, rfl, hmap hy.1⟩

omit [MeasurableSpace E] in
/-- Helper: translation of a convex combination in `(g + f) '' A` versus
`g x + convexHull ℝ (f '' A)`. -/
private lemma exists_convex_shift_approx {g f : E → E} {x : E} {A : Set E} {ε : ℝ}
    (hg_ball : ∀ y ∈ A, dist (g y) (g x) ≤ ε) {z : E}
    (hz : z ∈ convexHull ℝ ((fun y ↦ g y + f y) '' A)) :
    ∃ w ∈ convexHull ℝ (f '' A), dist (z - g x) w ≤ ε := by
  classical
  rw [convexHull_eq] at hz
  obtain ⟨ι, t, a, p, ha_nn, ha_sum, hp_mem, rfl⟩ := hz
  choose y hyA hpy using fun i (hi : i ∈ t) ↦ hp_mem i hi
  let q : ι → E := fun i ↦ if hi : i ∈ t then f (y i hi) else 0
  have hcm_p : t.centerMass a p = ∑ i ∈ t, a i • p i :=
    t.centerMass_eq_of_sum_1 p ha_sum
  have hcm_q : t.centerMass a q = ∑ i ∈ t, a i • q i :=
    t.centerMass_eq_of_sum_1 q ha_sum
  have hq_hull : t.centerMass a q ∈ convexHull ℝ (f '' A) := by
    rw [convexHull_eq]
    refine ⟨ι, t, a, q, ha_nn, ha_sum, fun i hi ↦ ⟨y i hi, hyA i hi, ?_⟩, rfl⟩
    dsimp only [q]
    simp only [hi, ↓reduceDIte]
  refine ⟨t.centerMass a q, hq_hull, ?_⟩
  rw [hcm_p, hcm_q, dist_eq_norm]
  have hsum_gx : ∑ i ∈ t, a i • g x = g x := by
    rw [← Finset.sum_smul, ha_sum, one_smul]
  have hdecomp : (∑ i ∈ t, a i • p i) - g x - (∑ i ∈ t, a i • q i) =
      ∑ i ∈ t, a i • (if hi : i ∈ t then g (y i hi) - g x else 0) := by
    calc (∑ i ∈ t, a i • p i) - g x - (∑ i ∈ t, a i • q i)
        = (∑ i ∈ t, a i • p i) - (∑ i ∈ t, a i • g x) - (∑ i ∈ t, a i • q i) := by
            rw [hsum_gx]
      _ = ∑ i ∈ t, (a i • p i - a i • g x - a i • q i) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ i ∈ t, a i • (if hi : i ∈ t then g (y i hi) - g x else 0) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            dsimp only [q]
            simp only [hi, ↓reduceDIte, ← hpy i hi, smul_add, smul_sub]
            abel
  rw [hdecomp]
  calc ‖∑ i ∈ t, a i • (if hi : i ∈ t then g (y i hi) - g x else 0)‖
      ≤ ∑ i ∈ t, ‖a i • (if hi : i ∈ t then g (y i hi) - g x else 0)‖ := norm_sum_le _ _
    _ = ∑ i ∈ t, a i * ‖if hi : i ∈ t then g (y i hi) - g x else 0‖ :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [norm_smul, Real.norm_of_nonneg (ha_nn i hi)]
    _ ≤ ∑ i ∈ t, a i * ε := Finset.sum_le_sum fun i hi ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (ha_nn i hi)
        simp only [hi, ↓reduceDIte, ← dist_eq_norm]
        exact hg_ball (y i hi) (hyA i hi)
    _ = (∑ i ∈ t, a i) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [ha_sum, one_mul]

/-- Adding a vector field `g` continuous at `x` translates `ODE.filippovRegularization μ f x` by
`g x`: `filippovRegularization μ (fun y ↦ g y + f y) x = {g x} + filippovRegularization μ f x`. -/
theorem filippovRegularization_add_continuousAt {μ : Measure E} {g f : E → E} {x : E}
    (hg : ContinuousAt g x) :
    filippovRegularization μ (fun y ↦ g y + f y) x =
      {g x} + filippovRegularization μ f x := by
  ext w
  simp only [Set.singleton_add, Set.mem_image, mem_filippovRegularization_iff]
  constructor
  · intro hw
    refine ⟨w - g x, fun ρ hρ N hN ↦ ?_, add_sub_cancel (g x) w⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hg (ε / 2) (half_pos hε)
    have hmin : 0 < min ρ δ := lt_min hρ hδ
    obtain ⟨z, hz_hull, hzw⟩ :=
      Metric.mem_closure_iff.mp (hw (min ρ δ) hmin N hN) (ε / 2) (half_pos hε)
    obtain ⟨u, hu_hull, hzu⟩ := exists_convex_shift_approx (A := Metric.ball x (min ρ δ) \ N)
      (fun y hy ↦ (hmap ((Metric.mem_ball.mp hy.1).trans_le (min_le_right ρ δ))).le) hz_hull
    have hball_sub : Metric.ball x (min ρ δ) \ N ⊆ Metric.ball x ρ \ N :=
      fun y hy ↦ ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hy.1).trans_le (min_le_left ρ δ)), hy.2⟩
    refine ⟨u, convexHull_mono (Set.image_mono hball_sub) hu_hull, ?_⟩
    have hdist1 : dist (w - g x) (z - g x) < ε / 2 := by
      simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hzw
    exact (dist_triangle (w - g x) (z - g x) u).trans_lt (by linarith)
  · rintro ⟨v, hv, rfl⟩ ρ hρ N hN
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp hg (ε / 2) (half_pos hε)
    have hmin : 0 < min ρ δ := lt_min hρ hδ
    obtain ⟨u, hu_hull, hvu⟩ :=
      Metric.mem_closure_iff.mp (hv (min ρ δ) hmin N hN) (ε / 2) (half_pos hε)
    have hu_shift : u ∈ convexHull ℝ ((fun y ↦ (-g y) + (g y + f y)) ''
        (Metric.ball x (min ρ δ) \ N)) := by
      simpa [neg_add_cancel_left] using hu_hull
    obtain ⟨z, hz_hull, huz⟩ := exists_convex_shift_approx (g := fun y ↦ -g y)
      (fun y hy ↦ by
        rw [dist_neg_neg]
        exact (hmap ((Metric.mem_ball.mp hy.1).trans_le (min_le_right ρ δ))).le) hu_shift
    have hball_sub : Metric.ball x (min ρ δ) \ N ⊆ Metric.ball x ρ \ N :=
      fun y hy ↦ ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hy.1).trans_le (min_le_left ρ δ)), hy.2⟩
    refine ⟨z, convexHull_mono (Set.image_mono hball_sub) hz_hull, ?_⟩
    have hdist1 : dist (g x + v) (g x + u) < ε / 2 := by
      simpa [dist_eq_norm] using hvu
    have hdist2 : dist (g x + u) z ≤ ε / 2 := by
      simpa [sub_neg_eq_add, add_comm] using huz
    exact (dist_triangle (g x + v) (g x + u) z).trans_lt (by linarith)

/-- Continuous linear endomorphism pushforward bound:
`L '' filippovRegularization μ f x ⊆ filippovRegularization μ (L ∘ f) x`. -/
theorem filippovRegularization_clm_image_subset (μ : Measure E) (L : E →L[ℝ] E)
    (f : E → E) (x : E) :
    L '' filippovRegularization μ f x ⊆ filippovRegularization μ (fun y ↦ L (f y)) x := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_filippovRegularization_iff] at hv ⊢
  intro ρ hρ N hN
  have hconv_img : L '' convexHull ℝ (f '' (Metric.ball x ρ \ N)) =
      convexHull ℝ (L '' (f '' (Metric.ball x ρ \ N))) :=
    L.toLinearMap.image_convexHull (f '' (Metric.ball x ρ \ N))
  have himg : L '' closure (convexHull ℝ (f '' (Metric.ball x ρ \ N))) ⊆
      closure (convexHull ℝ ((fun y ↦ L (f y)) '' (Metric.ball x ρ \ N))) := by
    calc L '' closure (convexHull ℝ (f '' (Metric.ball x ρ \ N)))
        ⊆ closure (L '' convexHull ℝ (f '' (Metric.ball x ρ \ N))) :=
          image_closure_subset_closure_image L.continuous
      _ = closure (convexHull ℝ (L '' (f '' (Metric.ball x ρ \ N)))) := by
          rw [hconv_img]
      _ = closure (convexHull ℝ ((fun y ↦ L (f y)) '' (Metric.ball x ρ \ N))) := by
          rw [← Set.image_comp]; rfl
  exact himg ⟨v, hv ρ hρ N hN, rfl⟩

/-- **Outer Filippov inclusion for modulated scalar signum feedback**: if `c : E → E` and
`s : E → ℝ` are continuous at `x`, then
`ODE.filippovRegularization μ (fun y ↦ scalarSgn (s y) • c y) x` is contained in
`(fun η ↦ η • c x) '' ODE.setValuedSgn (s x)`. -/
theorem filippovRegularization_smul_scalarSgn_subset (μ : Measure E) {c : E → E} {s : E → ℝ}
    {x : E} (hc : ContinuousAt c x) (hs : ContinuousAt s x) :
    filippovRegularization μ (fun y ↦ scalarSgn (s y) • c y) x ⊆
      (fun η : ℝ ↦ η • c x) '' setValuedSgn (s x) := by
  have hS_conv : Convex ℝ ((fun η : ℝ ↦ η • c x) '' setValuedSgn (s x)) :=
    (convex_setValuedSgn (s x)).linear_image
      { toFun := fun η : ℝ ↦ η • c x
        map_add' := fun a b ↦ add_smul a b (c x)
        map_smul' := fun r a ↦ mul_smul r a (c x) }
  have hS_comp : IsCompact ((fun η : ℝ ↦ η • c x) '' setValuedSgn (s x)) :=
    (isCompact_setValuedSgn (s x)).image (continuous_id.smul continuous_const)
  refine filippovRegularization_subset_of_ae_thickening hS_comp.isClosed hS_conv ?_
  intro ε hε
  obtain ⟨δc, hδc, hmap_c⟩ := Metric.continuousAt_iff.mp hc ε hε
  rcases lt_trichotomy (s x) 0 with hsx | hsx | hsx
  · obtain ⟨δs, hδs, hmap_s⟩ := Metric.continuousAt_iff.mp hs (-(s x)) (neg_pos.mpr hsx)
    refine ⟨min δc δs, lt_min hδc hδs, ∅, measure_empty, fun y hy ↦ ?_⟩
    have hy_ball : dist y x < min δc δs := Metric.mem_ball.mp hy.1
    have hsy_neg : s y < 0 := by
      have hd := hmap_s (hy_ball.trans_le (min_le_right δc δs))
      rw [Real.dist_eq, abs_lt] at hd
      linarith [hd.2]
    rw [Metric.mem_thickening_iff]
    refine ⟨(-1 : ℝ) • c x, ⟨-1, by simp [setValuedSgn_of_neg hsx], rfl⟩, ?_⟩
    rw [scalarSgn_of_neg hsy_neg, dist_eq_norm, neg_one_smul, neg_one_smul,
      show -c y - -c x = -(c y - c x) by abel, norm_neg, ← dist_eq_norm]
    exact hmap_c (hy_ball.trans_le (min_le_left δc δs))
  · refine ⟨δc, hδc, ∅, measure_empty, fun y hy ↦ ?_⟩
    have hy_ball : dist y x < δc := Metric.mem_ball.mp hy.1
    rw [Metric.mem_thickening_iff]
    refine ⟨scalarSgn (s y) • c x,
      ⟨scalarSgn (s y), by simp [hsx, abs_le.mp (abs_scalarSgn_le_one (s y))], rfl⟩, ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (abs_scalarSgn_le_one (s y))).trans_lt (hmap_c hy_ball)
  · obtain ⟨δs, hδs, hmap_s⟩ := Metric.continuousAt_iff.mp hs (s x) hsx
    refine ⟨min δc δs, lt_min hδc hδs, ∅, measure_empty, fun y hy ↦ ?_⟩
    have hy_ball : dist y x < min δc δs := Metric.mem_ball.mp hy.1
    have hsy_pos : 0 < s y := by
      have hd := hmap_s (hy_ball.trans_le (min_le_right δc δs))
      rw [Real.dist_eq, abs_lt] at hd
      linarith [hd.1]
    rw [Metric.mem_thickening_iff]
    refine ⟨(1 : ℝ) • c x, ⟨1, by simp [setValuedSgn_of_pos hsx], rfl⟩, ?_⟩
    rw [scalarSgn_of_pos hsy_pos, one_smul, one_smul]
    exact hmap_c (hy_ball.trans_le (min_le_left δc δs))

end ContinuityAndSignum

/-! ## 3. Marchaud Regularity under Local Boundedness -/

section Marchaud

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **Marchaud regularity of the Filippov regularization**: on a proper real normed space equipped
with an open-positive measure `μ`, every locally bounded vector field `f : E → E` has a Marchaud
Filippov regularization `ODE.filippovRegularization μ f` (nonempty, convex values, closed graph,
and locally bounded). -/
theorem isMarchaudMap_filippovRegularization [ProperSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {f : E → E} (hbdd : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ‖f y‖ ≤ M) :
    IsMarchaudMap (filippovRegularization μ f) := by
  have hloc : ∀ x : E, ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      ∀ y ∈ Metric.ball x (2 * r), ‖f y‖ ≤ M := by
    intro x
    obtain ⟨U, hU, M, hM⟩ := hbdd x
    obtain ⟨ε, hε, hballU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, half_pos hε, max M 0, le_max_right M 0, fun y hy ↦ ?_⟩
    have hy' : y ∈ Metric.ball x ε := by
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hy
    exact (hM y (hballU hy')).trans (le_max_left M 0)
  have hsub_ball : ∀ (x : E) (r M : ℝ), 0 < r → 0 ≤ M →
      (∀ y ∈ Metric.ball x (2 * r), ‖f y‖ ≤ M) →
      ∀ z ∈ Metric.ball x r, filippovRegularization μ f z ⊆ Metric.closedBall 0 M := by
    intro x r M hr hM hbound z hz v hv
    have hv_mem := mem_filippovRegularization_iff.mp hv r hr ∅ measure_empty
    have hsub : f '' (Metric.ball z r \ ∅) ⊆ Metric.closedBall 0 M := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine hbound y ?_
      have hy_dist : dist y z < r := Metric.mem_ball.mp hy.1
      have hz_dist : dist z x < r := Metric.mem_ball.mp hz
      rw [Metric.mem_ball]
      linarith [dist_triangle y z x]
    have hclos : closure (convexHull ℝ (f '' (Metric.ball z r \ ∅))) ⊆ Metric.closedBall 0 M :=
      closure_minimal (convexHull_min hsub (convex_closedBall (0 : E) M)) Metric.isClosed_closedBall
    exact hclos hv_mem
  have hnonempty : ∀ x : E, (filippovRegularization μ f x).Nonempty := by
    intro x
    obtain ⟨r, hr, M, hM, hbound⟩ := hloc x
    let K : Set E := Metric.closedBall 0 M
    have hK_comp : IsCompact K := isCompact_closedBall 0 M
    let F : ℝ × Set E → Set E := fun p ↦
      if 0 < p.1 ∧ μ p.2 = 0 then
        closure (convexHull ℝ (f '' (Metric.ball x (min p.1 r) \ p.2)))
      else Set.univ
    have hF_closed : ∀ p, IsClosed (F p) := by
      intro p
      dsimp only [F]
      split_ifs
      · exact isClosed_closure
      · exact isClosed_univ
    have hF_fin : ∀ s : Finset (ℝ × Set E), (K ∩ ⋂ p ∈ s, F p).Nonempty := by
      intro s
      let s_pos : Finset ℝ := (s.filter fun p ↦ 0 < p.1).image Prod.fst
      let ρ₀ : ℝ := if hs : s_pos.Nonempty then min r (s_pos.inf' hs id) else r
      have hρ₀_pos : 0 < ρ₀ := by
        dsimp only [ρ₀]
        split_ifs with hs
        · refine lt_min hr ((Finset.lt_inf'_iff hs).mpr fun a ha ↦ ?_)
          rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          exact (Finset.mem_filter.mp hp).2
        · exact hr
      have hρ₀_le_r : ρ₀ ≤ r := by
        dsimp only [ρ₀]
        split_ifs with hs
        · exact min_le_left _ _
        · exact le_rfl
      have hρ₀_le : ∀ p ∈ s, 0 < p.1 → ρ₀ ≤ p.1 := by
        intro p hp hp1
        have hmem_pos : p.1 ∈ s_pos :=
          Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩, rfl⟩
        have hs : s_pos.Nonempty := ⟨p.1, hmem_pos⟩
        dsimp only [ρ₀]
        simp only [hs, ↓reduceDIte]
        exact (min_le_right _ _).trans (Finset.inf'_le id hmem_pos)
      let N₀ : Set E := ⋃ p ∈ s, if μ p.2 = 0 then p.2 else ∅
      have hN₀_null : μ N₀ = 0 := by
        dsimp only [N₀]
        refine (measure_biUnion_null_iff s.countable_toSet).mpr fun p _ ↦ ?_
        split_ifs with hμ
        · exact hμ
        · exact measure_empty
      obtain ⟨y, hy⟩ := ball_diff_nonempty_of_measure_eq_zero hρ₀_pos hN₀_null
      have hy_dist : dist y x < ρ₀ := Metric.mem_ball.mp hy.1
      have hy_ball_2r : y ∈ Metric.ball x (2 * r) := by
        rw [Metric.mem_ball]
        linarith
      refine ⟨f y, ?_, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact hbound y hy_ball_2r
      · dsimp only [F]
        split_ifs with hcond
        · refine subset_closure (subset_convexHull ℝ (f '' (Metric.ball x (min p.1 r) \ p.2))
            ⟨y, ⟨?_, ?_⟩, rfl⟩)
          · exact Metric.mem_ball.mpr
              (lt_min (hy_dist.trans_le (hρ₀_le p hp hcond.1)) (hy_dist.trans_le hρ₀_le_r))
          · intro hyN
            apply hy.2
            refine Set.mem_biUnion hp ?_
            simp [hcond.2, hyN]
        · exact Set.mem_univ _
    obtain ⟨v, hv⟩ := hK_comp.inter_iInter_nonempty F hF_closed hF_fin
    refine ⟨v, mem_filippovRegularization_iff.mpr fun ρ hρ N hN ↦ ?_⟩
    have hv_p := Set.mem_iInter.mp hv.2 (ρ, N)
    dsimp only [F] at hv_p
    simp only [hρ, hN, and_self, ↓reduceIte] at hv_p
    have hmono : closure (convexHull ℝ (f '' (Metric.ball x (min ρ r) \ N))) ⊆
        closure (convexHull ℝ (f '' (Metric.ball x ρ \ N))) := by
      refine closure_mono (convexHull_mono (Set.image_mono fun y hy ↦ ⟨?_, hy.2⟩))
      exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hy.1).trans_le (min_le_left ρ r))
    exact hmono hv_p
  rw [isMarchaudMap_iff]
  refine ⟨hnonempty, convex_filippovRegularization μ f, ?_, ?_⟩
  · rw [hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    rintro p q hp hlim
    have hx : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hv : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    change q.2 ∈ filippovRegularization μ f q.1
    rw [mem_filippovRegularization_iff]
    intro ρ hρ N hN
    refine isClosed_closure.mem_of_tendsto hv ?_
    obtain ⟨K_ev, hK_ev⟩ := Metric.tendsto_atTop.mp hx (ρ / 2) (half_pos hρ)
    refine eventually_atTop.mpr ⟨K_ev, fun n hn ↦ ?_⟩
    have hxn : dist (p n).1 q.1 < ρ / 2 := hK_ev n hn
    have hpn : (p n).2 ∈ filippovRegularization μ f (p n).1 := hp n
    rw [mem_filippovRegularization_iff] at hpn
    have hsub : closure (convexHull ℝ (f '' (Metric.ball (p n).1 (ρ / 2) \ N))) ⊆
        closure (convexHull ℝ (f '' (Metric.ball q.1 ρ \ N))) := by
      refine closure_mono (convexHull_mono (Set.image_mono fun y hy ↦ ⟨?_, hy.2⟩))
      have hy_dist : dist y (p n).1 < ρ / 2 := Metric.mem_ball.mp hy.1
      rw [Metric.mem_ball]
      linarith [dist_triangle y (p n).1 q.1]
    exact hsub (hpn (ρ / 2) (half_pos hρ) N hN)
  · rw [isLocallyBoundedSetValued_iff]
    intro x
    obtain ⟨r, hr, M, hM, hbound⟩ := hloc x
    exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, M, fun z hz v hv ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hsub_ball x r M hr hM hbound z hz hv⟩

end Marchaud

/-! ## 4. Nontrivial Witnesses -/

section Witnesses

/-- Exact Filippov regularization of `ODE.scalarSgn` at `0` with respect to `volume` is
`[-1, 1]`. -/
theorem filippovRegularization_scalarSgn_zero :
    filippovRegularization volume scalarSgn 0 = Set.Icc (-1) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · refine filippovRegularization_subset_of_ae_thickening isClosed_Icc (convex_Icc (-1) 1) ?_
    intro ε hε
    refine ⟨1, zero_lt_one, ∅, measure_empty, fun y _ ↦ ?_⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨scalarSgn y, ?_, by simp [hε]⟩
    have habs := abs_scalarSgn_le_one y
    rw [abs_le] at habs
    exact habs
  · intro v hv
    rw [mem_filippovRegularization_iff]
    intro ρ hρ N hN
    obtain ⟨y_pos, hy_pos⟩ := ball_diff_nonempty_of_measure_eq_zero (E := ℝ)
      (x := ρ / 2) (half_pos hρ) hN
    obtain ⟨y_neg, hy_neg⟩ := ball_diff_nonempty_of_measure_eq_zero (E := ℝ)
      (x := -(ρ / 2)) (half_pos hρ) hN
    have hy_pos_dist : |y_pos - ρ / 2| < ρ / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hy_pos.1
    have hy_neg_dist : |y_neg - -(ρ / 2)| < ρ / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hy_neg.1
    have hy_pos_ball : y_pos ∈ Metric.ball (0 : ℝ) ρ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      rw [abs_lt] at hy_pos_dist
      constructor <;> linarith [hy_pos_dist.1, hy_pos_dist.2]
    have hy_pos_gt : 0 < y_pos := by
      rw [abs_lt] at hy_pos_dist
      linarith [hy_pos_dist.1]
    have hy_neg_ball : y_neg ∈ Metric.ball (0 : ℝ) ρ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      rw [abs_lt] at hy_neg_dist
      constructor <;> linarith [hy_neg_dist.1, hy_neg_dist.2]
    have hy_neg_lt : y_neg < 0 := by
      rw [abs_lt] at hy_neg_dist
      linarith [hy_neg_dist.2]
    have h1 : (1 : ℝ) ∈ convexHull ℝ (scalarSgn '' (Metric.ball 0 ρ \ N)) :=
      subset_convexHull ℝ _ ⟨y_pos, ⟨hy_pos_ball, hy_pos.2⟩, scalarSgn_of_pos hy_pos_gt⟩
    have hm1 : (-1 : ℝ) ∈ convexHull ℝ (scalarSgn '' (Metric.ball 0 ρ \ N)) :=
      subset_convexHull ℝ _ ⟨y_neg, ⟨hy_neg_ball, hy_neg.2⟩, scalarSgn_of_neg hy_neg_lt⟩
    have hseg : Set.Icc (-1 : ℝ) 1 ⊆ convexHull ℝ (scalarSgn '' (Metric.ball 0 ρ \ N)) := by
      rw [← segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (convex_convexHull ℝ _).segment_subset hm1 h1
    exact subset_closure (hseg hv)

/-- Negative membership witness: `2 ∉ ODE.filippovRegularization volume (fun _ : ℝ ↦ (0 : ℝ)) 0`.
-/
theorem not_mem_filippovRegularization_zero :
    (2 : ℝ) ∉ filippovRegularization volume (fun _ : ℝ ↦ (0 : ℝ)) 0 := by
  rw [filippovRegularization_eq_singleton_of_continuousAt continuousAt_const]
  norm_num

end Witnesses

end ODE
