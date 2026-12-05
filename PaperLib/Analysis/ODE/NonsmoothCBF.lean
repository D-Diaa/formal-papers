/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.ZeroingControlBarrier
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Smooth Selection, Weak Set-Valued Lie Derivatives, and Nonsmooth CBFs

Reusable nonsmooth control-theoretic infrastructure for autonomous and controlled ordinary
differential equations on finite-dimensional real inner product spaces (building on the canonical
`ODE.IsExtendedClassK` predicate from `PaperLib.Analysis.ODE.ZeroingControlBarrier`):

1. **Smooth partition-of-unity selection (Artstein-type theorems)**:
   `ODE.exists_contDiff_mem_of_locally_mem` and `ODE.exists_contDiff_mem_ineq_of_strict` producing
   global $C^\infty$ feedback laws from local constant sections and strictly feasible convex
   inequality systems.
2. **Weak set-valued Lie derivative and Carathéodory nonsmooth chain rule**: `ODE.weakSetLieDeriv`
   and `ODE.weakSetLieDerivCtrl` via `VariationalAnalysis.clarkeGradSubdiff`, with nonemptiness,
   convexity, compactness, `sInf` attainment/characterization, and the Carathéodory chain rule
   `ODE.ae_hasDerivAt_comp_mem_weakSetLieDeriv` via Lebourg's mean value theorem.
3. **Nonsmooth Control Barrier Function (NCBF) forward invariance**:
   `ODE.isForwardInvariant_superlevel_of_ncbf` and `ODE.isForwardInvariant_superlevel_of_ncbf_ctrl`,
   plus a concrete `EuclideanSpace ℝ (Fin 2)` nonsmooth $\ell^\infty$-box barrier example and an
   open-neighborhood sharpness counterexample.

## Main declarations

* `ODE.exists_contDiff_mem_of_locally_mem`, `ODE.exists_contDiff_mem_ineq_of_strict`.
* `ODE.weakSetLieDeriv`, `ODE.weakSetLieDeriv_def`, `ODE.mem_weakSetLieDeriv_iff`,
  `ODE.weakSetLieDerivCtrl`, `ODE.weakSetLieDerivCtrl_def`, `ODE.mem_weakSetLieDerivCtrl_iff`,
  `ODE.weakSetLieDerivCtrl_eq_weakSetLieDeriv`,
  `ODE.convex_weakSetLieDeriv`, `ODE.convex_weakSetLieDerivCtrl`,
  `ODE.nonempty_weakSetLieDeriv`, `ODE.nonempty_weakSetLieDerivCtrl`,
  `ODE.isCompact_weakSetLieDeriv`, `ODE.isCompact_weakSetLieDerivCtrl`,
  `ODE.sInf_weakSetLieDeriv_mem`, `ODE.le_sInf_weakSetLieDeriv_iff`,
  `ODE.le_sInf_weakSetLieDeriv_iff_forall_subdiff`,
  `ODE.sInf_weakSetLieDerivCtrl_mem`, `ODE.le_sInf_weakSetLieDerivCtrl_iff`,
  `ODE.le_sInf_weakSetLieDerivCtrl_iff_forall_subdiff`,
  `ODE.ae_hasDerivAt_comp_exists_clarkeGradSubdiff_inner`,
  `ODE.ae_hasDerivAt_comp_mem_weakSetLieDeriv`,
  `ODE.ae_hasDerivAt_comp_mem_weakSetLieDerivCtrl`.
* `ODE.isForwardInvariant_superlevel_of_ncbf`,
  `ODE.isForwardInvariant_superlevel_of_ncbf_ctrl`,
  `ODE.isForwardInvariant_superlevel_of_ncbf_input`,
  `ODE.exists_contDiff_feedback_superlevel_invariant_of_strict_cbf`,
  `ODE.exists_ncbf_box_invariance_witness_fin_two`,
  `ODE.exists_ncbf_closed_superlevel_counterexample_fin_two`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal

namespace ODE

/-! ## 1. Smooth Partition-of-Unity Selection (Artstein-Type Theorems) -/

section SmoothSelection

/-- **Smooth partition-of-unity selection (Artstein-type theorem)**: if `E` is a finite-dimensional
real normed space, `F` is a real normed space, `U : E → Set F` is convex-valued, and around every
`x : E` there is a constant vector `u : F` lying in `U y` for all `y` near `x`, then there exists
a global $C^\infty$ map `k : E → F` with `∀ x, k x ∈ U x`. -/
theorem exists_contDiff_mem_of_locally_mem
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : E → Set F} (hU : ∀ x : E, Convex ℝ (U x))
    (hloc : ∀ x : E, ∃ u : F, ∀ᶠ y in 𝓝 x, u ∈ U y) :
    ∃ k : E → F, ContDiff ℝ ∞ k ∧ ∀ x : E, k x ∈ U x := by
  obtain ⟨k, hk⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) hU hloc
  exact ⟨k, k.contMDiff.contDiff, hk⟩

/-- **Smooth selection for parametric convex inequality systems**: if `ι` is finite,
`g : ι → E → F → ℝ` is jointly continuous in `(x, u)`, `{u | ∀ i, g i x u ≤ 0}` is convex for
every `x : E`, and `∀ x, ∃ u, ∀ i, g i x u < 0`, then there exists `k : E → F` with
`ContDiff ℝ ∞ k` and `∀ x i, g i x (k x) ≤ 0`. -/
theorem exists_contDiff_mem_ineq_of_strict
    {ι E F : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ι → E → F → ℝ} (hg : ∀ i : ι, Continuous (fun p : E × F ↦ g i p.1 p.2))
    (hconv : ∀ x : E, Convex ℝ {u : F | ∀ i : ι, g i x u ≤ 0})
    (hstrict : ∀ x : E, ∃ u : F, ∀ i : ι, g i x u < 0) :
    ∃ k : E → F, ContDiff ℝ ∞ k ∧ ∀ (x : E) (i : ι), g i x (k x) ≤ 0 := by
  refine exists_contDiff_mem_of_locally_mem (U := fun x ↦ {u : F | ∀ i : ι, g i x u ≤ 0})
    hconv fun x ↦ ?_
  obtain ⟨u, hu⟩ := hstrict x
  refine ⟨u, Filter.eventually_all.mpr fun i ↦ ?_⟩
  have hcont_x : Continuous (fun y : E ↦ g i y u) :=
    (hg i).comp (continuous_id.prodMk continuous_const)
  exact (hcont_x.continuousAt.eventually_lt continuousAt_const (hu i)).mono fun _ hy ↦ hy.le

end SmoothSelection

/-! ## 2. Weak Set-Valued Lie Derivative and Carathéodory Nonsmooth Chain Rule -/

section WeakSetLieDeriv

/-- Bridge from Mathlib's `LocallyLipschitzOn D h` on an open set `D` to
`VariationalAnalysis.IsLocallyLipschitzAt h x` at any point `x ∈ D`. -/
private theorem isLocallyLipschitzAt_of_locallyLipschitzOn {H : Type*} [SeminormedAddCommGroup H]
    {D : Set H} (hD : IsOpen D) {h : H → ℝ} (hh : LocallyLipschitzOn D h) {x : H} (hx : x ∈ D) :
    VariationalAnalysis.IsLocallyLipschitzAt h x := by
  obtain ⟨K, U, hU, hlip⟩ := hh hx
  rw [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hx)] at hU
  exact ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
    ⟨U, hU, hlip⟩⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Weak set-valued Lie derivative `L_f^w h(x) = {⟪ζ, f x⟫_ℝ | ζ ∈ ∂_C^H h(x)}` of `h : H → ℝ`
along an autonomous vector field `f : H → H` at `x : H`. -/
@[expose]
def weakSetLieDeriv (f : H → H) (h : H → ℝ) (x : H) : Set ℝ :=
  {⟪ζ, f x⟫_ℝ | ζ ∈ VariationalAnalysis.clarkeGradSubdiff h x}

/-- Definitional unfolding of `ODE.weakSetLieDeriv`. -/
theorem weakSetLieDeriv_def (f : H → H) (h : H → ℝ) (x : H) :
    weakSetLieDeriv f h x = {⟪ζ, f x⟫_ℝ | ζ ∈ VariationalAnalysis.clarkeGradSubdiff h x} := rfl

/-- Membership characterization for `ODE.weakSetLieDeriv`. -/
theorem mem_weakSetLieDeriv_iff {f : H → H} {h : H → ℝ} {x : H} {d : ℝ} :
    d ∈ weakSetLieDeriv f h x ↔
      ∃ ζ ∈ VariationalAnalysis.clarkeGradSubdiff h x, ⟪ζ, f x⟫_ℝ = d := Iff.rfl

/-- Controlled weak set-valued Lie derivative `L_f^w h(x, u) = {⟪ζ, f x u⟫_ℝ | ζ ∈ ∂_C^H h(x)}`
of `h : H → ℝ` along a controlled vector field `f : H → U → H` at `(x, u)`. -/
@[expose]
def weakSetLieDerivCtrl {U : Type*} (f : H → U → H) (h : H → ℝ) (x : H) (u : U) : Set ℝ :=
  {⟪ζ, f x u⟫_ℝ | ζ ∈ VariationalAnalysis.clarkeGradSubdiff h x}

/-- Definitional unfolding of `ODE.weakSetLieDerivCtrl`. -/
theorem weakSetLieDerivCtrl_def {U : Type*} (f : H → U → H) (h : H → ℝ) (x : H) (u : U) :
    weakSetLieDerivCtrl f h x u =
      {⟪ζ, f x u⟫_ℝ | ζ ∈ VariationalAnalysis.clarkeGradSubdiff h x} := rfl

/-- Membership characterization for `ODE.weakSetLieDerivCtrl`. -/
theorem mem_weakSetLieDerivCtrl_iff {U : Type*} {f : H → U → H} {h : H → ℝ} {x : H} {u : U}
    {d : ℝ} :
    d ∈ weakSetLieDerivCtrl f h x u ↔
      ∃ ζ ∈ VariationalAnalysis.clarkeGradSubdiff h x, ⟪ζ, f x u⟫_ℝ = d := Iff.rfl

/-- `ODE.weakSetLieDerivCtrl f h x u` coincides with `ODE.weakSetLieDeriv (fun z ↦ f z u) h x`. -/
theorem weakSetLieDerivCtrl_eq_weakSetLieDeriv {U : Type*} (f : H → U → H) (h : H → ℝ)
    (x : H) (u : U) :
    weakSetLieDerivCtrl f h x u = weakSetLieDeriv (fun z ↦ f z u) h x := rfl

private lemma weakSetLieDeriv_eq_image_innerSL (f : H → H) (h : H → ℝ) (x : H) :
    weakSetLieDeriv f h x =
      (innerSL ℝ (f x)) '' VariationalAnalysis.clarkeGradSubdiff h x := by
  ext d
  simp only [mem_weakSetLieDeriv_iff, Set.mem_image, innerSL_apply_apply, real_inner_comm]

/-- At every point `x : H`, `ODE.weakSetLieDeriv f h x` is convex. -/
theorem convex_weakSetLieDeriv (f : H → H) (h : H → ℝ) (x : H) :
    Convex ℝ (weakSetLieDeriv f h x) := by
  rw [weakSetLieDeriv_eq_image_innerSL]
  exact (VariationalAnalysis.convex_clarkeGradSubdiff h x).linear_image
    (innerSL ℝ (f x)).toLinearMap

/-- At every `(x, u)`, `ODE.weakSetLieDerivCtrl f h x u` is convex. -/
theorem convex_weakSetLieDerivCtrl {U : Type*} (f : H → U → H) (h : H → ℝ) (x : H) (u : U) :
    Convex ℝ (weakSetLieDerivCtrl f h x u) :=
  convex_weakSetLieDeriv (fun z ↦ f z u) h x

/-- When `H` is complete and `h` is locally Lipschitz at `x`, `ODE.weakSetLieDeriv f h x` is
nonempty. -/
theorem nonempty_weakSetLieDeriv [CompleteSpace H] {f : H → H} {h : H → ℝ} {x : H}
    (hx : VariationalAnalysis.IsLocallyLipschitzAt h x) :
    (weakSetLieDeriv f h x).Nonempty := by
  obtain ⟨ζ, hζ⟩ := hx.nonempty_clarkeGradSubdiff
  exact ⟨⟪ζ, f x⟫_ℝ, ζ, hζ, rfl⟩

/-- When `H` is complete and `h` is locally Lipschitz at `x`, `ODE.weakSetLieDerivCtrl f h x u` is
nonempty. -/
theorem nonempty_weakSetLieDerivCtrl [CompleteSpace H] {U : Type*} {f : H → U → H} {h : H → ℝ}
    {x : H} (u : U) (hx : VariationalAnalysis.IsLocallyLipschitzAt h x) :
    (weakSetLieDerivCtrl f h x u).Nonempty :=
  nonempty_weakSetLieDeriv (f := fun z ↦ f z u) hx

/-- In finite dimension, when `h` is locally Lipschitz at `x`, `ODE.weakSetLieDeriv f h x` is
compact. -/
theorem isCompact_weakSetLieDeriv [FiniteDimensional ℝ H] {f : H → H} {h : H → ℝ} {x : H}
    (hx : VariationalAnalysis.IsLocallyLipschitzAt h x) :
    IsCompact (weakSetLieDeriv f h x) := by
  obtain ⟨K, hK⟩ := hx
  rw [weakSetLieDeriv_eq_image_innerSL]
  exact hK.isCompact_clarkeGradSubdiff.image (innerSL ℝ (f x)).continuous

/-- In finite dimension, when `h` is locally Lipschitz at `x`, `ODE.weakSetLieDerivCtrl f h x u`
is compact. -/
theorem isCompact_weakSetLieDerivCtrl [FiniteDimensional ℝ H] {U : Type*} {f : H → U → H}
    {h : H → ℝ} {x : H} (u : U) (hx : VariationalAnalysis.IsLocallyLipschitzAt h x) :
    IsCompact (weakSetLieDerivCtrl f h x u) :=
  isCompact_weakSetLieDeriv (f := fun z ↦ f z u) hx

/-- In finite dimension, when `h` is locally Lipschitz at `x`, the infimum
`sInf (ODE.weakSetLieDeriv f h x)` is attained inside `ODE.weakSetLieDeriv f h x`. -/
theorem sInf_weakSetLieDeriv_mem [FiniteDimensional ℝ H] {f : H → H} {h : H → ℝ} {x : H}
    (hx : VariationalAnalysis.IsLocallyLipschitzAt h x) :
    sInf (weakSetLieDeriv f h x) ∈ weakSetLieDeriv f h x :=
  (isCompact_weakSetLieDeriv hx).isClosed.csInf_mem (nonempty_weakSetLieDeriv hx)
    (isCompact_weakSetLieDeriv hx).bddBelow

/-- Lower-bound characterization for `sInf (ODE.weakSetLieDeriv f h x)` when `h` is locally
Lipschitz at `x`. -/
theorem le_sInf_weakSetLieDeriv_iff [FiniteDimensional ℝ H] {f : H → H} {h : H → ℝ} {x : H}
    (hx : VariationalAnalysis.IsLocallyLipschitzAt h x) {r : ℝ} :
    r ≤ sInf (weakSetLieDeriv f h x) ↔ ∀ d ∈ weakSetLieDeriv f h x, r ≤ d :=
  ⟨fun hr _ hd ↦ hr.trans (csInf_le (isCompact_weakSetLieDeriv hx).bddBelow hd),
    fun hd ↦ le_csInf (nonempty_weakSetLieDeriv hx) hd⟩

/-- Clarke-subgradient lower-bound characterization for `sInf (ODE.weakSetLieDeriv f h x)`. -/
theorem le_sInf_weakSetLieDeriv_iff_forall_subdiff [FiniteDimensional ℝ H] {f : H → H} {h : H → ℝ}
    {x : H} (hx : VariationalAnalysis.IsLocallyLipschitzAt h x) {r : ℝ} :
    r ≤ sInf (weakSetLieDeriv f h x) ↔
      ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff h x, r ≤ ⟪ζ, f x⟫_ℝ := by
  rw [le_sInf_weakSetLieDeriv_iff hx]
  exact ⟨fun hd ζ hζ ↦ hd ⟪ζ, f x⟫_ℝ ⟨ζ, hζ, rfl⟩, fun hζ _ ⟨ζ, hζm, hdeq⟩ ↦ hdeq ▸ hζ ζ hζm⟩

/-- In finite dimension, when `h` is locally Lipschitz at `x`, the infimum
`sInf (ODE.weakSetLieDerivCtrl f h x u)` is attained inside `ODE.weakSetLieDerivCtrl f h x u`. -/
theorem sInf_weakSetLieDerivCtrl_mem [FiniteDimensional ℝ H] {U : Type*} {f : H → U → H}
    {h : H → ℝ} {x : H} (u : U) (hx : VariationalAnalysis.IsLocallyLipschitzAt h x) :
    sInf (weakSetLieDerivCtrl f h x u) ∈ weakSetLieDerivCtrl f h x u :=
  sInf_weakSetLieDeriv_mem (f := fun z ↦ f z u) hx

/-- Lower-bound characterization for `sInf (ODE.weakSetLieDerivCtrl f h x u)` when `h` is locally
Lipschitz at `x`. -/
theorem le_sInf_weakSetLieDerivCtrl_iff [FiniteDimensional ℝ H] {U : Type*} {f : H → U → H}
    {h : H → ℝ} {x : H} (u : U) (hx : VariationalAnalysis.IsLocallyLipschitzAt h x) {r : ℝ} :
    r ≤ sInf (weakSetLieDerivCtrl f h x u) ↔ ∀ d ∈ weakSetLieDerivCtrl f h x u, r ≤ d :=
  le_sInf_weakSetLieDeriv_iff (f := fun z ↦ f z u) hx

/-- Clarke-subgradient lower-bound characterization for `sInf (ODE.weakSetLieDerivCtrl f h x u)`.
-/
theorem le_sInf_weakSetLieDerivCtrl_iff_forall_subdiff [FiniteDimensional ℝ H] {U : Type*}
    {f : H → U → H} {h : H → ℝ} {x : H} (u : U)
    (hx : VariationalAnalysis.IsLocallyLipschitzAt h x) {r : ℝ} :
    r ≤ sInf (weakSetLieDerivCtrl f h x u) ↔
      ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff h x, r ≤ ⟪ζ, f x u⟫_ℝ :=
  le_sInf_weakSetLieDeriv_iff_forall_subdiff (f := fun z ↦ f z u) hx

end WeakSetLieDeriv

section NonsmoothChainRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma exists_clarkeGradSubdiff_inner_eq_of_hasDerivAt {D : Set H} (hD : IsOpen D)
    {h : H → ℝ} (hh : LocallyLipschitzOn D h) {γ : ℝ → H} {t : ℝ} {v : H} {d : ℝ}
    (hxt : γ t ∈ D) (hγ : HasDerivAt γ v t) (hhγ : HasDerivAt (h ∘ γ) d t) :
    ∃ ζ ∈ VariationalAnalysis.clarkeGradSubdiff h (γ t), ⟪ζ, v⟫_ℝ = d := by
  set x : H := γ t
  obtain ⟨K₀, U₀, hU₀, hlip₀⟩ := hh hxt
  rw [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hxt)] at hU₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hD.mem_nhds hxt) hU₀)
  have hx_lip : VariationalAnalysis.IsLocallyLipschitzAt h x :=
    isLocallyLipschitzAt_of_locallyLipschitzOn hD hh hxt
  have hK_ball : ∀ z ∈ Metric.ball x (r / 2),
      VariationalAnalysis.IsLocallyLipschitzWithAt (K₀ : ℝ) h z := by
    intro z hz
    refine VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr
      ⟨Metric.ball z (r / 2), Metric.ball_mem_nhds z (half_pos hr_pos), hlip₀.mono fun w hw ↦ ?_⟩
    exact (hr_sub (Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hz]) hw)).2
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hδ_lim : Tendsto δ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht_lim : Tendsto (fun n : ℕ ↦ t + δ n) atTop (𝓝[≠] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hδ_lim)
      (Eventually.of_forall fun n ↦ by
        simp only [mem_compl_iff, mem_singleton_iff]
        exact add_ne_left.mpr (hδ_pos n).ne')
  have hv_lim : Tendsto (fun n : ℕ ↦ (δ n)⁻¹ • (γ (t + δ n) - x)) atTop (𝓝 v) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hγ).comp ht_lim
    simpa only [Function.comp_def, slope, vsub_eq_sub, add_sub_cancel_left, x] using hs
  have hd_lim : Tendsto (fun n : ℕ ↦ (h (γ (t + δ n)) - h x) / δ n) atTop (𝓝 d) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hhγ).comp ht_lim
    simpa only [Function.comp_def, slope, vsub_eq_sub, add_sub_cancel_left, smul_eq_mul,
      div_eq_inv_mul, x] using hs
  have hy_lim : Tendsto (fun n : ℕ ↦ γ (t + δ n)) atTop (𝓝 x) := by
    have hadd : Tendsto (fun n : ℕ ↦ t + δ n) atTop (𝓝 t) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hδ_lim
    exact hγ.continuousAt.tendsto.comp hadd
  by_cases hfreq : ∃ᶠ n : ℕ in atTop, γ (t + δ n) = x
  · obtain ⟨φ, hφ_lim, hφ_eq⟩ := Filter.frequently_iff_seq_forall.mp hfreq
    have hv0 : v = 0 := tendsto_nhds_unique (hv_lim.comp hφ_lim)
      ((tendsto_const_nhds (x := (0 : H))).congr fun n ↦ by
        simp only [Function.comp_apply, hφ_eq n, sub_self, smul_zero])
    have hd0 : d = 0 := tendsto_nhds_unique (hd_lim.comp hφ_lim)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ by
        simp only [Function.comp_apply, hφ_eq n, sub_self, zero_div])
    obtain ⟨ζ, hζ⟩ := hx_lip.nonempty_clarkeGradSubdiff
    exact ⟨ζ, hζ, by rw [hv0, hd0, inner_zero_right]⟩
  · have h_ev : ∀ᶠ n : ℕ in atTop, γ (t + δ n) ∈ Metric.ball x (r / 2) ∧ γ (t + δ n) ≠ x :=
      (hy_lim.eventually (Metric.ball_mem_nhds x (half_pos hr_pos))).and
        (Filter.not_frequently.mp hfreq)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
    let y : ℕ → H := fun m ↦ γ (t + δ (m + N))
    have hy_ball : ∀ m : ℕ, y m ∈ Metric.ball x (r / 2) := fun m ↦
      (hN (m + N) (Nat.le_add_left N m)).1
    have hy_ne : ∀ m : ℕ, x ≠ y m := fun m ↦ (hN (m + N) (Nat.le_add_left N m)).2.symm
    have hmvt : ∀ m : ℕ, ∃ z ∈ openSegment ℝ x (y m),
        ∃ ζ ∈ VariationalAnalysis.clarkeGradSubdiff h z, h (y m) - h x = ⟪ζ, y m - x⟫_ℝ := by
      intro m
      refine VariationalAnalysis.exists_mem_openSegment_inner_clarkeGradSubdiff_eq (hy_ne m)
        fun w hw ↦ isLocallyLipschitzAt_of_locallyLipschitzOn hD hh ?_
      have hsub_r : Metric.ball x (r / 2) ⊆ Metric.ball x r :=
        Metric.ball_subset_ball (half_le_self hr_pos.le)
      exact (hr_sub ((convex_ball x r).segment_subset
        (Metric.mem_ball_self hr_pos) (hsub_r (hy_ball m)) hw)).1
    choose z hz_seg ζ hζ_mem hζ_eq using hmvt
    have hz_ball : ∀ m : ℕ, z m ∈ Metric.ball x (r / 2) := fun m ↦
      (convex_ball x (r / 2)).segment_subset (Metric.mem_ball_self (half_pos hr_pos))
        (hy_ball m) (openSegment_subset_segment ℝ x (y m) (hz_seg m))
    have hζ_bdd : ∀ m : ℕ, ζ m ∈ Metric.closedBall (0 : H) (K₀ : ℝ) := fun m ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hK_ball (z m) (hz_ball m)).norm_le_of_mem_clarkeGradSubdiff (hζ_mem m)
    obtain ⟨ζ₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : H) (K₀ : ℝ)).tendsto_subseq hζ_bdd
    have hshift_lim : Tendsto (fun k : ℕ ↦ φ k + N) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hφ_mono.id_le k).trans (Nat.le_add_right _ _)) tendsto_id
    have hz_lim : Tendsto (fun k : ℕ ↦ z (φ k)) atTop (𝓝 x) := by
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
        (tendsto_iff_dist_tendsto_zero.mp (hy_lim.comp hshift_lim)))
      have hmem := hz_seg (φ k)
      rw [openSegment_eq_image' ℝ x (y (φ k))] at hmem
      obtain ⟨s, ⟨hs0, hs1⟩, hzk⟩ := hmem
      rw [← hzk, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le,
        ← dist_eq_norm]
      exact mul_le_of_le_one_left dist_nonneg hs1.le
    have hζ₀_mem : ζ₀ ∈ VariationalAnalysis.clarkeGradSubdiff h x :=
      VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto hx_lip hz_lim hφ_lim
        (Eventually.of_forall fun k ↦ hζ_mem (φ k))
    have hinner_eq : ∀ k : ℕ,
        (h (γ (t + δ (φ k + N))) - h x) / δ (φ k + N) =
          ⟪ζ (φ k), (δ (φ k + N))⁻¹ • (γ (t + δ (φ k + N)) - x)⟫_ℝ := fun k ↦ by
      change (h (y (φ k)) - h x) / δ (φ k + N) =
        ⟪ζ (φ k), (δ (φ k + N))⁻¹ • (y (φ k) - x)⟫_ℝ
      rw [hζ_eq (φ k), inner_smul_right, div_eq_inv_mul]
    have hrhs_lim :
        Tendsto (fun k : ℕ ↦ ⟪ζ (φ k), (δ (φ k + N))⁻¹ • (γ (t + δ (φ k + N)) - x)⟫_ℝ)
          atTop (𝓝 ⟪ζ₀, v⟫_ℝ) :=
      hφ_lim.inner (hv_lim.comp hshift_lim)
    have hlhs_lim :
        Tendsto (fun k : ℕ ↦ ⟪ζ (φ k), (δ (φ k + N))⁻¹ • (γ (t + δ (φ k + N)) - x)⟫_ℝ)
          atTop (𝓝 d) :=
      (hd_lim.comp hshift_lim).congr hinner_eq
    exact ⟨ζ₀, hζ₀_mem, tendsto_nhds_unique hrhs_lim hlhs_lim⟩

/-- **Carathéodory nonsmooth chain rule (general velocity form)**: if `D : Set H` is open,
`h : H → ℝ` is `LocallyLipschitzOn D h`, `γ : ℝ → H` is absolutely continuous on `[a, b]`
(`a ≤ b`) with `γ '' Icc a b ⊆ D` and `HasDerivAt γ (v t) t` for a.e. `t ∈ Icc a b`, then
`h ∘ γ` is absolutely continuous on `[a, b]` and for a.e. `t ∈ Icc a b` there exists
`ζ ∈ VariationalAnalysis.clarkeGradSubdiff h (γ t)` with `HasDerivAt (h ∘ γ) ⟪ζ, v t⟫_ℝ t`. -/
theorem ae_hasDerivAt_comp_exists_clarkeGradSubdiff_inner
    {D : Set H} (hD : IsOpen D) {h : H → ℝ} (hh : LocallyLipschitzOn D h)
    {v : ℝ → H} {γ : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hγ_ac : AbsolutelyContinuousOnInterval γ a b) (hγ_sub : γ '' Icc a b ⊆ D)
    (hγ_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (v t) t) :
    AbsolutelyContinuousOnInterval (h ∘ γ) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        ∃ ζ ∈ VariationalAnalysis.clarkeGradSubdiff h (γ t), HasDerivAt (h ∘ γ) ⟪ζ, v t⟫_ℝ t := by
  have hmap : MapsTo γ (uIcc a b) D := mapsTo_iff_image_subset.mpr (by rwa [uIcc_of_le hab])
  have hcomp_ac : AbsolutelyContinuousOnInterval (h ∘ γ) a b :=
    hh.comp_absolutelyContinuousOnInterval hmap hγ_ac
  refine ⟨hcomp_ac, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hγ_deriv,
    hcomp_ac.ae_differentiableAt] with t ht_γ ht_hg ht_icc
  have hcomp_t : HasDerivAt (h ∘ γ) (deriv (h ∘ γ) t) t :=
    (ht_hg (uIcc_of_le hab ▸ ht_icc)).hasDerivAt
  obtain ⟨ζ, hζ, heq⟩ := exists_clarkeGradSubdiff_inner_eq_of_hasDerivAt hD hh
    (hγ_sub (mem_image_of_mem γ ht_icc)) (ht_γ ht_icc) hcomp_t
  exact ⟨ζ, hζ, heq ▸ hcomp_t⟩

/-- **Carathéodory nonsmooth chain rule (autonomous ODE form)**: if `D : Set H` is open,
`h : H → ℝ` is `LocallyLipschitzOn D h`, `γ : ℝ → H` is absolutely continuous on `[a, b]`
(`a ≤ b`) with `γ '' Icc a b ⊆ D` and `HasDerivAt γ (f (γ t)) t` for a.e. `t ∈ Icc a b`, then
`h ∘ γ` is absolutely continuous on `[a, b]` and for a.e. `t ∈ Icc a b` there exists `d : ℝ` with
`HasDerivAt (h ∘ γ) d t ∧ d ∈ ODE.weakSetLieDeriv f h (γ t)`. -/
theorem ae_hasDerivAt_comp_mem_weakSetLieDeriv
    {D : Set H} (hD : IsOpen D) {h : H → ℝ} (hh : LocallyLipschitzOn D h)
    {f : H → H} {γ : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hγ_ac : AbsolutelyContinuousOnInterval γ a b) (hγ_sub : γ '' Icc a b ⊆ D)
    (hγ_ode : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (f (γ t)) t) :
    AbsolutelyContinuousOnInterval (h ∘ γ) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        ∃ d : ℝ, HasDerivAt (h ∘ γ) d t ∧ d ∈ weakSetLieDeriv f h (γ t) := by
  obtain ⟨hcomp_ac, hae⟩ :=
    ae_hasDerivAt_comp_exists_clarkeGradSubdiff_inner hD hh hab hγ_ac hγ_sub hγ_ode
  refine ⟨hcomp_ac, hae.mono fun t ⟨ζ, hζ, hderiv⟩ ↦ ⟨⟪ζ, f (γ t)⟫_ℝ, hderiv, ζ, hζ, rfl⟩⟩

/-- **Carathéodory nonsmooth chain rule (controlled ODE form)**: if `D : Set H` is open,
`h : H → ℝ` is `LocallyLipschitzOn D h`, `γ : ℝ → H` is absolutely continuous on `[a, b]`
(`a ≤ b`) with `γ '' Icc a b ⊆ D` and `HasDerivAt γ (f (γ t) (u t)) t` for a.e. `t ∈ Icc a b`,
then `h ∘ γ` is absolutely continuous on `[a, b]` and for a.e. `t ∈ Icc a b` there exists `d : ℝ`
with `HasDerivAt (h ∘ γ) d t ∧ d ∈ ODE.weakSetLieDerivCtrl f h (γ t) (u t)`. -/
theorem ae_hasDerivAt_comp_mem_weakSetLieDerivCtrl
    {U : Type*} {D : Set H} (hD : IsOpen D) {h : H → ℝ} (hh : LocallyLipschitzOn D h)
    {f : H → U → H} {u : ℝ → U} {γ : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hγ_ac : AbsolutelyContinuousOnInterval γ a b) (hγ_sub : γ '' Icc a b ⊆ D)
    (hγ_ode : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt γ (f (γ t) (u t)) t) :
    AbsolutelyContinuousOnInterval (h ∘ γ) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        ∃ d : ℝ, HasDerivAt (h ∘ γ) d t ∧ d ∈ weakSetLieDerivCtrl f h (γ t) (u t) := by
  obtain ⟨hcomp_ac, hae⟩ :=
    ae_hasDerivAt_comp_exists_clarkeGradSubdiff_inner hD hh hab hγ_ac hγ_sub hγ_ode
  refine ⟨hcomp_ac, hae.mono fun t ⟨ζ, hζ, hderiv⟩ ↦
    ⟨⟪ζ, f (γ t) (u t)⟫_ℝ, hderiv, ζ, hζ, rfl⟩⟩

end NonsmoothChainRule

/-! ## 3. Nonsmooth Control Barrier Function (NCBF) Forward Invariance -/

section NCBFInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma superlevel_invariant_of_ae_deriv_ge_neg_alpha
    {h : H → ℝ} {α : ℝ → ℝ} (hα : IsExtendedClassK α) (hα_lip : LocallyLipschitz α)
    {γ : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hcomp_ac : AbsolutelyContinuousOnInterval (h ∘ γ) 0 T)
    (hderiv_ge : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∃ d : ℝ, HasDerivAt (h ∘ γ) d t ∧ -α (h (γ t)) ≤ d)
    (h0 : 0 ≤ h (γ 0)) :
    ∀ t ∈ Icc 0 T, 0 ≤ h (γ t) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁_mem, ht₁_neg⟩ := hnot
  have hcomp_cont : ContinuousOn (h ∘ γ) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hcomp_ac.continuousOn
  let S : Set ℝ := {s ∈ Icc 0 t₁ | 0 ≤ h (γ s)}
  have hS_closed : IsClosed S :=
    (hcomp_cont.mono (Icc_subset_Icc_right ht₁_mem.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁_mem.1⟩, h0⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by linarith [heq ▸ ht₀_mem.2]
  have h_after_neg : ∀ s ∈ Ioc t₀ t₁, h (γ s) < 0 := fun s hs ↦ by_contra fun hge ↦
    not_lt_of_ge (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hge⟩) hs.1
  have ht₀_le : h (γ t₀) ≤ 0 := by
    have hne : (𝓝[Ioc t₀ t₁] t₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT ht₀_lt]; infer_instance
    refine le_of_tendsto ((hcomp_cont t₀ ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁_mem.2⟩).mono
      fun s (hs : s ∈ Ioc t₀ t₁) ↦ ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.trans ht₁_mem.2⟩)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (h_after_neg s hs).le)
  have ht₀_eq : h (γ t₀) = 0 := le_antisymm ht₀_le ht₀_mem.2
  have h_nonpos : ∀ s ∈ Icc t₀ t₁, h (γ s) ≤ 0 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · exact ht₀_eq.le
    · exact (h_after_neg s ⟨hlt, hs.2⟩).le
  let u : ℝ → ℝ := fun τ ↦ -h (γ τ)
  have hu_cont : ContinuousOn u (Icc t₀ t₁) :=
    hcomp_cont.neg.mono (Icc_subset_Icc ht₀_mem.1.1 ht₁_mem.2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  obtain ⟨L, hL⟩ := (hα_lip.locallyLipschitzOn (s := Icc (-M₀) 0)).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  have hu_le_int : ∀ s ∈ Icc t₀ t₁, u s ≤ 0 + ∫ τ in t₀..s, (L : ℝ) * u τ := by
    intro s hs
    have hs0 : 0 ≤ s := ht₀_mem.1.1.trans hs.1
    have hsT : s ≤ T := hs.2.trans ht₁_mem.2
    have hu_ac_s : AbsolutelyContinuousOnInterval u t₀ s := by
      have hsub_u : uIcc t₀ s ⊆ uIcc 0 T := by
        rw [uIcc_of_le hs.1, uIcc_of_le hT]; exact Icc_subset_Icc ht₀_mem.1.1 hsT
      exact hcomp_ac.neg.mono hsub_u
    have hftc : u s = ∫ τ in t₀..s, deriv u τ := by
      have h1 := hu_ac_s.integral_deriv_eq_sub
      have hu₀ : u t₀ = 0 := by simp [u, ht₀_eq]
      linarith
    have hint_k : IntervalIntegrable (fun τ ↦ (L : ℝ) * u τ) volume t₀ s :=
      intervalIntegrable_const.mul_continuousOn
        (hu_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2))
    have hae_le : deriv u ≤ᵐ[volume.restrict (Icc t₀ s)] fun τ ↦ (L : ℝ) * u τ := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv_ge] with τ hτ hτ_icc
      have hτ_0T : τ ∈ Icc 0 T := ⟨ht₀_mem.1.1.trans hτ_icc.1, hτ_icc.2.trans hsT⟩
      have hτ_t₀t₁ : τ ∈ Icc t₀ t₁ := ⟨hτ_icc.1, hτ_icc.2.trans hs.2⟩
      obtain ⟨d, hd, hda⟩ := hτ hτ_0T
      have hdu : deriv u τ = -d := hd.neg.deriv
      have hbd : u τ ≤ M₀ := by
        have h1 := hM τ hτ_t₀t₁
        rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr (h_nonpos τ hτ_t₀t₁))] at h1
        exact h1.trans (le_max_left M 0)
      have hmem_Icc : h (γ τ) ∈ Icc (-M₀) 0 := ⟨by dsimp [u] at hbd; linarith, h_nonpos τ hτ_t₀t₁⟩
      have hzero_Icc : (0 : ℝ) ∈ Icc (-M₀) 0 := ⟨neg_nonpos.mpr hM₀_nonneg, le_rfl⟩
      have hα_bd : α (h (γ τ)) ≤ (L : ℝ) * u τ := by
        have hdist := hL.dist_le_mul (h (γ τ)) hmem_Icc 0 hzero_Icc
        rw [Real.dist_eq, Real.dist_eq, hα.map_zero, sub_zero, sub_zero,
          abs_of_nonpos (h_nonpos τ hτ_t₀t₁)] at hdist
        exact (le_abs_self _).trans hdist
      linarith
    rw [zero_add, hftc]
    exact intervalIntegral.integral_mono_ae_restrict hs.1 hu_ac_s.intervalIntegrable_deriv hint_k
      hae_le
  have hgr := le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    continuousOn_const.integrableOn_Icc (Eventually.of_forall fun _ ↦ L.coe_nonneg)
    hu_le_int t₁ ⟨ht₀_lt.le, le_rfl⟩
  simp only [zero_mul] at hgr
  have hu₁ : 0 < u t₁ := neg_pos.mpr ht₁_neg
  linarith

/-- **Nonsmooth Control Barrier Function (NCBF) forward invariance (Glotfelter–Cortés–Egerstedt
2017, Theorem 3)**: if `D : Set H` is open, `h : H → ℝ` is `LocallyLipschitzOn D h`,
`α : ℝ → ℝ` satisfies `IsExtendedClassK α` and `LocallyLipschitz α`, and
`∀ x ∈ D, -α (h x) ≤ sInf (ODE.weakSetLieDeriv f h x)`, then every Carathéodory solution
`γ : ℝ → H` on `[0, T]` (`0 ≤ T`) with `0 ≤ h (γ 0)` and `γ '' Icc 0 T ⊆ D` satisfies
`∀ t ∈ Icc 0 T, 0 ≤ h (γ t)`. -/
theorem isForwardInvariant_superlevel_of_ncbf
    {D : Set H} (hD : IsOpen D) {h : H → ℝ} (hh : LocallyLipschitzOn D h)
    {α : ℝ → ℝ} (hα : IsExtendedClassK α) (hα_lip : LocallyLipschitz α)
    {f : H → H} (hncbf : ∀ x ∈ D, -α (h x) ≤ sInf (weakSetLieDeriv f h x))
    {γ : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hγ_ac : AbsolutelyContinuousOnInterval γ 0 T) (hγ_sub : γ '' Icc 0 T ⊆ D)
    (hγ_ode : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (f (γ t)) t)
    (h0 : 0 ≤ h (γ 0)) :
    ∀ t ∈ Icc 0 T, 0 ≤ h (γ t) := by
  obtain ⟨hcomp_ac, hae⟩ := ae_hasDerivAt_comp_mem_weakSetLieDeriv hD hh hT hγ_ac hγ_sub hγ_ode
  refine superlevel_invariant_of_ae_deriv_ge_neg_alpha hα hα_lip hT hcomp_ac ?_ h0
  rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
  filter_upwards [hae] with t ht ht_icc
  obtain ⟨d, hd, hd_mem⟩ := ht ht_icc
  have hxD : γ t ∈ D := hγ_sub (mem_image_of_mem γ ht_icc)
  have hle : -α (h (γ t)) ≤ d :=
    (le_sInf_weakSetLieDeriv_iff (isLocallyLipschitzAt_of_locallyLipschitzOn hD hh hxD)).mp
      (hncbf (γ t) hxD) d hd_mem
  exact ⟨d, hd, hle⟩

/-- **Closed-loop feedback NCBF forward invariance**: if `D : Set H` is open, `h : H → ℝ` is
`LocallyLipschitzOn D h`, `α : ℝ → ℝ` satisfies `IsExtendedClassK α` and `LocallyLipschitz α`,
and `k : H → U` satisfies `∀ x ∈ D, -α (h x) ≤ sInf (ODE.weakSetLieDerivCtrl f h x (k x))`, then
every Carathéodory solution `γ : ℝ → H` of `γ'(t) = f (γ t) (k (γ t))` on `[0, T]` (`0 ≤ T`)
with `0 ≤ h (γ 0)` and `γ '' Icc 0 T ⊆ D` satisfies `∀ t ∈ Icc 0 T, 0 ≤ h (γ t)`. -/
theorem isForwardInvariant_superlevel_of_ncbf_ctrl
    {U : Type*} {D : Set H} (hD : IsOpen D) {h : H → ℝ} (hh : LocallyLipschitzOn D h)
    {α : ℝ → ℝ} (hα : IsExtendedClassK α) (hα_lip : LocallyLipschitz α)
    {f : H → U → H} {k : H → U}
    (hncbf : ∀ x ∈ D, -α (h x) ≤ sInf (weakSetLieDerivCtrl f h x (k x)))
    {γ : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hγ_ac : AbsolutelyContinuousOnInterval γ 0 T) (hγ_sub : γ '' Icc 0 T ⊆ D)
    (hγ_ode : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (f (γ t) (k (γ t))) t)
    (h0 : 0 ≤ h (γ 0)) :
    ∀ t ∈ Icc 0 T, 0 ≤ h (γ t) :=
  isForwardInvariant_superlevel_of_ncbf hD hh hα hα_lip hncbf hT hγ_ac hγ_sub hγ_ode h0

/-- **Open-loop admissible-input NCBF forward invariance**: if `U_set : H → Set U` satisfies
`∀ x ∈ D, ∀ u ∈ U_set x, -α (h x) ≤ sInf (ODE.weakSetLieDerivCtrl f h x u)` and `u : ℝ → U`
satisfies `∀ t ∈ Icc 0 T, u t ∈ U_set (γ t)`, then every Carathéodory solution `γ` of
`γ'(t) = f (γ t) (u t)` on `[0, T]` with `0 ≤ h (γ 0)` and `γ '' Icc 0 T ⊆ D` remains in
`{x | 0 ≤ h x}` on `[0, T]`. -/
theorem isForwardInvariant_superlevel_of_ncbf_input
    {U : Type*} {D : Set H} (hD : IsOpen D) {h : H → ℝ} (hh : LocallyLipschitzOn D h)
    {α : ℝ → ℝ} (hα : IsExtendedClassK α) (hα_lip : LocallyLipschitz α)
    {f : H → U → H} {U_set : H → Set U}
    (hncbf : ∀ x ∈ D, ∀ u ∈ U_set x, -α (h x) ≤ sInf (weakSetLieDerivCtrl f h x u))
    {u : ℝ → U} {γ : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hγ_ac : AbsolutelyContinuousOnInterval γ 0 T) (hγ_sub : γ '' Icc 0 T ⊆ D)
    (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ U_set (γ t))
    (hγ_ode : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (f (γ t) (u t)) t)
    (h0 : 0 ≤ h (γ 0)) :
    ∀ t ∈ Icc 0 T, 0 ≤ h (γ t) := by
  obtain ⟨hcomp_ac, hae⟩ :=
    ae_hasDerivAt_comp_mem_weakSetLieDerivCtrl hD hh hT hγ_ac hγ_sub hγ_ode
  refine superlevel_invariant_of_ae_deriv_ge_neg_alpha hα hα_lip hT hcomp_ac ?_ h0
  rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
  filter_upwards [hae] with t ht ht_icc
  obtain ⟨d, hd, hd_mem⟩ := ht ht_icc
  have hxD : γ t ∈ D := hγ_sub (mem_image_of_mem γ ht_icc)
  have hle : -α (h (γ t)) ≤ d :=
    (le_sInf_weakSetLieDerivCtrl_iff (u t)
      (isLocallyLipschitzAt_of_locallyLipschitzOn hD hh hxD)).mp
      (hncbf (γ t) hxD (u t) (hu_mem t ht_icc)) d hd_mem
  exact ⟨d, hd, hle⟩

/-- **Smooth CBF feedback synthesis and forward invariance**: combining
`ODE.exists_contDiff_mem_ineq_of_strict` with `ODE.isForwardInvariant_superlevel_of_ncbf_ctrl` for
a continuously differentiable barrier `h` (`ContDiff ℝ 1 h`) and convex input constraints
`g i x u ≤ 0`. -/
theorem exists_contDiff_feedback_superlevel_invariant_of_strict_cbf
    {ι F : Type*} [Finite ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : H → ℝ} (hh_c1 : ContDiff ℝ 1 h)
    {α : ℝ → ℝ} (hα : IsExtendedClassK α) (hα_lip : LocallyLipschitz α)
    {f : H → F → H} (hf_cont : Continuous (fun p : H × F ↦ f p.1 p.2))
    (hf_aff : ∀ x : H, Convex ℝ {u : F | -α (h x) ≤ ⟪gradient h x, f x u⟫_ℝ})
    {g : ι → H → F → ℝ} (hg_cont : ∀ i : ι, Continuous (fun p : H × F ↦ g i p.1 p.2))
    (hg_conv : ∀ x : H, Convex ℝ {u : F | ∀ i : ι, g i x u ≤ 0})
    (hstrict : ∀ x : H, ∃ u : F, (∀ i : ι, g i x u < 0) ∧ -α (h x) < ⟪gradient h x, f x u⟫_ℝ) :
    ∃ k : H → F, ContDiff ℝ ∞ k ∧ (∀ (x : H) (i : ι), g i x (k x) ≤ 0) ∧
      ∀ (γ : ℝ → H) (T : ℝ), 0 ≤ T → AbsolutelyContinuousOnInterval γ 0 T →
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (f (γ t) (k (γ t))) t) →
        0 ≤ h (γ 0) → ∀ t ∈ Icc 0 T, 0 ≤ h (γ t) := by
  have hh_lip : LocallyLipschitz h := fun x ↦ by
    obtain ⟨K, U, hU, hlip⟩ := (hh_c1.contDiffAt).exists_lipschitzOnWith
    exact ⟨K, U, hU, hlip⟩
  have hgrad_cont : Continuous (gradient h) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (hh_c1.continuous_fderiv one_ne_zero)
  let G : Option ι → H → F → ℝ := fun o x u ↦ match o with
    | none => -α (h x) - ⟪gradient h x, f x u⟫_ℝ
    | some i => g i x u
  have hG_cont : ∀ o : Option ι, Continuous (fun p : H × F ↦ G o p.1 p.2) := by
    rintro (_ | i)
    · have hh_cont : Continuous h := hh_c1.continuous
      exact (hα.continuous.comp (hh_cont.comp continuous_fst)).neg.sub
        ((hgrad_cont.comp continuous_fst).inner hf_cont)
    · exact hg_cont i
  have hG_conv : ∀ x : H, Convex ℝ {u : F | ∀ o : Option ι, G o x u ≤ 0} := by
    intro x
    have heq : {u : F | ∀ o : Option ι, G o x u ≤ 0} =
        {u : F | -α (h x) ≤ ⟪gradient h x, f x u⟫_ℝ} ∩ {u : F | ∀ i : ι, g i x u ≤ 0} := by
      ext u
      simp only [G, mem_ofPred_eq, mem_inter_iff]
      exact ⟨fun hu ↦ ⟨sub_nonpos.mp (hu none), fun i ↦ hu (some i)⟩,
        fun ⟨h1, h2⟩ o ↦ match o with | none => sub_nonpos.mpr h1 | some i => h2 i⟩
    rw [heq]; exact (hf_aff x).inter (hg_conv x)
  have hG_strict : ∀ x : H, ∃ u : F, ∀ o : Option ι, G o x u < 0 := fun x ↦ by
    obtain ⟨u, hgu, hfu⟩ := hstrict x
    exact ⟨u, fun o ↦ match o with | none => sub_neg.mpr hfu | some i => hgu i⟩
  obtain ⟨k, hk_smooth, hk_le⟩ := exists_contDiff_mem_ineq_of_strict hG_cont hG_conv hG_strict
  refine ⟨k, hk_smooth, fun x i ↦ hk_le x (some i), fun γ T hT hγ_ac hγ_ode h0 ↦ ?_⟩
  refine isForwardInvariant_superlevel_of_ncbf_ctrl isOpen_univ hh_lip.locallyLipschitzOn hα
    hα_lip (fun x _ ↦ ?_) hT hγ_ac (subset_univ _) hγ_ode h0
  have hsub_eq : VariationalAnalysis.clarkeGradSubdiff h x = {gradient h x} := by
    refine HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt ?_ hgrad_cont.continuousAt
    refine Eventually.of_forall fun y ↦ ?_
    have hfd : fderiv ℝ h y = innerSL ℝ (gradient h y) := by
      ext v; simp [gradient]
    rw [← hfd]
    exact (hh_c1.differentiable one_ne_zero y).hasFDerivAt
  have hlie_eq : weakSetLieDerivCtrl f h x (k x) = {⟪gradient h x, f x (k x)⟫_ℝ} := by
    ext d; simp [weakSetLieDerivCtrl_def, hsub_eq, eq_comm]
  rw [hlie_eq, csInf_singleton]
  linarith [hk_le x none]

end NCBFInvariance

/-! ## 4. Concrete `EuclideanSpace ℝ (Fin 2)` Examples -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e2_0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private lemma e2_0_apply_zero : e2_0 0 = 1 := by simp [e2_0]

private lemma e2_0_norm : ‖e2_0‖ = 1 := by
  rw [e2_0, PiLp.norm_single, norm_one]

private lemma inner_e2_0 (v : E2) : ⟪e2_0, v⟫_ℝ = v 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [e2_0]

private lemma abs_max_sub_max_le {a₁ a₂ b₁ b₂ d : ℝ} (h₁ : |a₁ - b₁| ≤ d) (h₂ : |a₂ - b₂| ≤ d) :
    |max a₁ a₂ - max b₁ b₂| ≤ d := by
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · simp only [max_eq_right ha, max_eq_right hb]; exact h₂
  · rw [max_eq_right ha, max_eq_left hb]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1], by linarith [(abs_le.mp h₂).2]⟩
  · rw [max_eq_left ha, max_eq_right hb]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₂).1], by linarith [(abs_le.mp h₁).2]⟩
  · simp only [max_eq_left ha, max_eq_left hb]; exact h₁

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` NCBF box-invariance example**: for the nonsmooth
$\ell^\infty$-box barrier `h x = 1 - max |x 0| |x 1|` on the open ball `D = Metric.ball 0 2` with
vector field `f x = -x` and comparison function `α = id`:
1. `D` is open and contains `{x | 0 ≤ h x}`;
2. `h` is not Fréchet differentiable at `0` (hence genuinely nonsmooth) and
   `LocallyLipschitzOn D h`;
3. `IsExtendedClassK α ∧ LocallyLipschitz α` and `∀ x ∈ D, -α (h x) ≤ sInf (weakSetLieDeriv f h x)`;
4. Every Carathéodory solution `γ` on `[0, T]` (`0 ≤ T`) in `D` with `0 ≤ h (γ 0)` stays in
   `{x | 0 ≤ h x}`, realized explicitly along `γ t = Real.exp (-t) • (e₀ + e₁)` from the
   nonsmooth corner `e₀ + e₁` where `h (γ 0) = 0`. -/
theorem exists_ncbf_box_invariance_witness_fin_two :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 2))) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (α : ℝ → ℝ),
      IsOpen D ∧
      {x | 0 ≤ h x} ⊆ D ∧
      ¬ DifferentiableAt ℝ h 0 ∧
      LocallyLipschitzOn D h ∧
      IsExtendedClassK α ∧ LocallyLipschitz α ∧
      (∀ x ∈ D, -α (h x) ≤ sInf (weakSetLieDeriv f h x)) ∧
      (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ), 0 ≤ T →
        AbsolutelyContinuousOnInterval γ 0 T → γ '' Icc 0 T ⊆ D →
        (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (f (γ t)) t) →
        0 ≤ h (γ 0) → ∀ t ∈ Icc 0 T, 0 ≤ h (γ t)) ∧
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), h (γ 0) = 0 ∧
        ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval γ 0 T ∧ γ '' Icc 0 T ⊆ D ∧
          (∀ t : ℝ, HasDerivAt γ (f (γ t)) t) ∧ ∀ t ∈ Icc 0 T, 0 ≤ h (γ t) := by
  let D : Set E2 := Metric.ball (0 : E2) 2
  let h : E2 → ℝ := fun x ↦ 1 - max |x 0| |x 1|
  let f : E2 → E2 := fun x ↦ -x
  let α : ℝ → ℝ := id
  have hsub : {x : E2 | 0 ≤ h x} ⊆ D := by
    intro x hx
    rw [mem_ofPred_eq, sub_nonneg, max_le_iff] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), hx.1, hx.2]
    nlinarith [norm_nonneg x]
  have h_not_diff : ¬ DifferentiableAt ℝ h 0 := by
    intro hd
    let g : ℝ → E2 := fun t ↦ t • e2_0
    have hg0_eq : g 0 = 0 := by simp [g]
    have hg_deriv : ∀ t : ℝ, HasDerivAt g e2_0 t := fun t ↦
      ((hasDerivAt_id t).smul_const e2_0).congr_deriv (one_smul ℝ e2_0)
    have hcomp_deriv : HasDerivAt (h ∘ g) (fderiv ℝ h 0 e2_0) 0 := by
      have hf : HasFDerivAt h (fderiv ℝ h 0) (g 0) := by rw [hg0_eq]; exact hd.hasFDerivAt
      exact hf.comp_hasDerivAt 0 (hg_deriv 0)
    have hcomp_eq : h ∘ g = fun t : ℝ ↦ 1 - |t| := by
      ext t
      have hg0 : g t 0 = t := by simp [g, e2_0]
      have hg1 : g t 1 = 0 := by simp [g, e2_0]
      simp only [Function.comp_apply, h, hg0, hg1, abs_zero, max_eq_left (abs_nonneg t)]
    rw [hcomp_eq] at hcomp_deriv
    have hpos_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Eventually.of_forall fun n ↦ by
          simp only [mem_compl_iff, mem_singleton_iff]; positivity)
    have hneg_lim : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
        (Eventually.of_forall fun n ↦ by
          simp only [mem_compl_iff, mem_singleton_iff, neg_eq_zero]; positivity)
    have hc_pos : fderiv ℝ h 0 e2_0 = -1 := by
      refine tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.mp hcomp_deriv).comp hpos_lim)
        ((tendsto_const_nhds (x := (-1 : ℝ))).congr fun n ↦ ?_)
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp only [Function.comp_apply]
      rw [slope, vsub_eq_sub, sub_zero, abs_of_pos hn, smul_eq_mul]
      field_simp [hn.ne']; ring
    have hc_neg : fderiv ℝ h 0 e2_0 = 1 := by
      refine tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.mp hcomp_deriv).comp hneg_lim)
        ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ ?_)
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp only [Function.comp_apply]
      rw [slope, vsub_eq_sub, sub_zero, abs_neg, abs_of_pos hn, smul_eq_mul]
      field_simp [hn.ne']; ring
    linarith
  have h_lip_global : LipschitzWith 1 h := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    have heq : h x - h y = -(max |x 0| |x 1| - max |y 0| |y 1|) := by dsimp [h]; ring
    rw [heq, abs_neg]
    refine abs_max_sub_max_le ?_ ?_
    · exact (abs_abs_sub_abs_le (x 0) (y 0)).trans (PiLp.norm_apply_le (x - y) (0 : Fin 2))
    · exact (abs_abs_sub_abs_le (x 1) (y 1)).trans (PiLp.norm_apply_le (x - y) (1 : Fin 2))
  have h_loc_lip : LocallyLipschitzOn D h := h_lip_global.locallyLipschitz.locallyLipschitzOn
  have h_ncbf : ∀ x ∈ D, -α (h x) ≤ sInf (weakSetLieDeriv f h x) := by
    intro x _
    let ψ : E2 → ℝ := fun z ↦ max |z 0| |z 1| - 1
    have hψ_conv : ConvexOn ℝ Set.univ ψ := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hcoord : ∀ i : Fin 2,
          |(a • x + b • y) i| ≤ a * max |x 0| |x 1| + b * max |y 0| |y 1| := fun i ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        fin_cases i
        · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
        · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      have hmax : max |(a • x + b • y) 0| |(a • x + b • y) 1| ≤
          a * max |x 0| |x 1| + b * max |y 0| |y 1| :=
        max_le (hcoord 0) (hcoord 1)
      have hrhs : a * (max |x 0| |x 1| - 1) + b * (max |y 0| |y 1| - 1) =
          a * max |x 0| |x 1| + b * max |y 0| |y 1| - 1 := by
        linear_combination -hab
      simp only [ψ, smul_eq_mul]
      linarith
    have hψ_cont : Continuous ψ := by
      change Continuous (fun z : E2 ↦
        max |(EuclideanSpace.proj (0 : Fin 2)) z| |(EuclideanSpace.proj (1 : Fin 2)) z| - 1)
      fun_prop
    have hneg_eq : -h = ψ := by ext z; simp [h, ψ]
    have hx_lip : VariationalAnalysis.IsLocallyLipschitzAt h x :=
      VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp
        h_lip_global.locallyLipschitz x
    refine (le_sInf_weakSetLieDeriv_iff_forall_subdiff hx_lip).mpr fun ζ hζ ↦ ?_
    have hζ_neg : -ζ ∈ VariationalAnalysis.clarkeGradSubdiff ψ x := by
      rw [← hneg_eq, VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg, neg_neg]; exact hζ
    rw [VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hψ_conv
      hψ_cont.continuousAt] at hζ_neg
    have htan := hζ_neg 0
    have hψ0 : ψ 0 = -1 := by simp [ψ]
    have hinner : ⟪-ζ, (0 : E2) - x⟫_ℝ = -⟪ζ, -x⟫_ℝ := by
      rw [zero_sub, inner_neg_left]
    have hψx : ψ x = -h x := by simp [ψ, h]
    change -h x ≤ ⟪ζ, -x⟫_ℝ
    linarith
  have h_inv : ∀ (γ : ℝ → E2) (T : ℝ), 0 ≤ T →
      AbsolutelyContinuousOnInterval γ 0 T → γ '' Icc 0 T ⊆ D →
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (f (γ t)) t) →
      0 ≤ h (γ 0) → ∀ t ∈ Icc 0 T, 0 ≤ h (γ t) :=
    fun γ T hT hγ_ac hγ_sub hγ_ode h0 ↦
      isForwardInvariant_superlevel_of_ncbf isOpen_ball h_loc_lip isExtendedClassK_id
        LipschitzWith.id.locallyLipschitz h_ncbf hT hγ_ac hγ_sub hγ_ode h0
  let v₀ : E2 := e2_0 + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let γ₀ : ℝ → E2 := fun t ↦ Real.exp (-t) • v₀
  have hv₀_0 : v₀ 0 = 1 := by simp [v₀, e2_0]
  have hv₀_1 : v₀ 1 = 1 := by simp [v₀, e2_0]
  have hγ₀_zero : h (γ₀ 0) = 0 := by
    have h0' : γ₀ 0 = v₀ := by simp [γ₀]
    rw [h0']
    simp [h, hv₀_0, hv₀_1]
  refine ⟨D, h, f, α, isOpen_ball, hsub, h_not_diff, h_loc_lip, isExtendedClassK_id,
    LipschitzWith.id.locallyLipschitz, h_ncbf, h_inv, γ₀, hγ₀_zero, fun T hT ↦ ?_⟩
  have hγ₀_deriv : ∀ t : ℝ, HasDerivAt γ₀ (f (γ₀ t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    simpa [γ₀, f, neg_smul] using hexp.smul_const v₀
  have hγ₀_ac : AbsolutelyContinuousOnInterval γ₀ 0 T := by
    have hc1 : ContDiff ℝ 1 γ₀ := by
      change ContDiff ℝ 1 (fun t : ℝ ↦ Real.exp (-t) • v₀)
      fun_prop
    exact (hc1.contDiffOn).absolutelyContinuousOnInterval
  have hγ₀_sub : γ₀ '' Icc 0 T ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hsq : ‖γ₀ t‖ ^ 2 < 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      have hc0 : |γ₀ t 0| = Real.exp (-t) := by
        simp [γ₀, hv₀_0, abs_of_pos (Real.exp_pos _)]
      have hc1' : |γ₀ t 1| = Real.exp (-t) := by
        simp [γ₀, hv₀_1, abs_of_pos (Real.exp_pos _)]
      rw [hc0, hc1']
      nlinarith [Real.exp_pos (-t), hexp1]
    nlinarith [norm_nonneg (γ₀ t)]
  exact ⟨hγ₀_ac, hγ₀_sub, hγ₀_deriv,
    h_inv γ₀ T hT hγ₀_ac hγ₀_sub (Eventually.of_forall fun t ↦ hγ₀_deriv t) hγ₀_zero.ge⟩

private lemma posPart_sq_taylor_bound (a b : ℝ) :
    |(max b 0) ^ 2 - (max a 0) ^ 2 - 2 * max a 0 * (b - a)| ≤ (b - a) ^ 2 := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
    norm_num; positivity
  · rw [max_eq_right ha, max_eq_left hb]
    have heq : b ^ 2 - 0 ^ 2 - 2 * 0 * (b - a) = b ^ 2 := by ring
    rw [heq, abs_sq]
    nlinarith
  · rw [max_eq_left ha, max_eq_right hb]
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · rw [max_eq_left ha, max_eq_left hb]
    have heq : b ^ 2 - a ^ 2 - 2 * a * (b - a) = (b - a) ^ 2 := by ring
    rw [heq, abs_sq]

/-- **Sharpness counterexample for the open-neighborhood assumption in NCBF invariance**:
on `EuclideanSpace ℝ (Fin 2)`, take the $C^1$ barrier `h x = -(max (x 0) 0) ^ 2` (whose closed
superlevel set `{x | 0 ≤ h x} = {x | x 0 ≤ 0}` is a closed half-space with nonempty interior),
constant velocity `f _ = EuclideanSpace.single 0 1`, and `α = id`. Then:
1. `h` is everywhere Fréchet differentiable and `LocallyLipschitz h`, and `IsExtendedClassK α ∧
   LocallyLipschitz α`;
2. The NCBF condition `-α (h x) ≤ sInf (weakSetLieDeriv f h x)` holds at every point of the closed
   superlevel set `{x | 0 ≤ h x}`, yet fails on every open neighborhood `D ⊇ {x | 0 ≤ h x}`;
3. The smooth trajectory `γ t = t • EuclideanSpace.single 0 1` starts on `{x | 0 ≤ h x}`
   (`h (γ 0) = 0`) and exits `{x | 0 ≤ h x}` in finite time (`h (γ 1) = -1 < 0`). -/
theorem exists_ncbf_closed_superlevel_counterexample_fin_two :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      LocallyLipschitz h ∧
      IsExtendedClassK α ∧ LocallyLipschitz α ∧
      {x | 0 ≤ h x} = {x | x 0 ≤ 0} ∧
      (∀ x ∈ {z | 0 ≤ h z}, -α (h x) ≤ sInf (weakSetLieDeriv f h x)) ∧
      (∀ D : Set (EuclideanSpace ℝ (Fin 2)), IsOpen D → {z | 0 ≤ h z} ⊆ D →
        ¬ ∀ x ∈ D, -α (h x) ≤ sInf (weakSetLieDeriv f h x)) ∧
      AbsolutelyContinuousOnInterval γ 0 1 ∧
      (∀ t : ℝ, HasDerivAt γ (f (γ t)) t) ∧
      0 ≤ h (γ 0) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, h (γ t) < 0 := by
  let h : E2 → ℝ := fun x ↦ -(max (x 0) 0) ^ 2
  let f : E2 → E2 := fun _ ↦ e2_0
  let α : ℝ → ℝ := id
  let γ : ℝ → E2 := fun t ↦ t • e2_0
  have hh_lip : LocallyLipschitz h := by
    intro x
    refine ⟨Real.toNNReal (2 * (‖x‖ + 1)), Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    have hu_bd : ‖u‖ ≤ ‖x‖ + 1 := by
      have h1 : ‖u - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      linarith [norm_sub_norm_le u x]
    have hv_bd : ‖v‖ ≤ ‖x‖ + 1 := by
      have h1 : ‖v - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      linarith [norm_sub_norm_le v x]
    have hu0 : u 0 ≤ ‖x‖ + 1 :=
      (le_abs_self _).trans ((PiLp.norm_apply_le u (0 : Fin 2)).trans hu_bd)
    have hv0 : v 0 ≤ ‖x‖ + 1 :=
      (le_abs_self _).trans ((PiLp.norm_apply_le v (0 : Fin 2)).trans hv_bd)
    have hdiff : h u - h v =
        (max (v 0) 0 + max (u 0) 0) * (max (v 0) 0 - max (u 0) 0) := by
      dsimp [h]; ring
    rw [hdiff, abs_mul]
    have hsum : |max (v 0) 0 + max (u 0) 0| ≤ 2 * (‖x‖ + 1) := by
      have h1 : 0 ≤ max (v 0) 0 := le_max_right _ _
      have h2 : 0 ≤ max (u 0) 0 := le_max_right _ _
      rw [abs_of_nonneg (add_nonneg h1 h2)]
      linarith [max_le hv0 (by positivity : (0 : ℝ) ≤ ‖x‖ + 1),
        max_le hu0 (by positivity : (0 : ℝ) ≤ ‖x‖ + 1)]
    have hlip_max : |max (v 0) 0 - max (u 0) 0| ≤ ‖u - v‖ := by
      rw [abs_sub_comm]
      exact abs_max_sub_max_le (PiLp.norm_apply_le (u - v) (0 : Fin 2))
        (by simpa only [sub_self, abs_zero] using norm_nonneg (u - v))
    exact mul_le_mul hsum hlip_max (abs_nonneg _) (by positivity)
  have hsuper : {x : E2 | 0 ≤ h x} = {x : E2 | x 0 ≤ 0} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq]
    dsimp only [h]
    rw [Left.nonneg_neg_iff]
    exact ⟨fun hle ↦ max_eq_right_iff.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))),
      fun hx ↦ by rw [max_eq_right hx]; norm_num⟩
  have hh_strict : ∀ x : E2, HasStrictFDerivAt h (innerSL ℝ ((-2 * max (x 0) 0) • e2_0)) x := by
    intro x
    rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    refine Metric.eventually_nhds_iff.mpr ⟨c / 4, by positivity, fun p hp ↦ ?_⟩
    rcases p with ⟨u, v⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
    have huv_norm : ‖u - v‖ ≤ c / 2 := by
      calc ‖u - v‖ = ‖(u - x) - (v - x)‖ := by abel_nf
        _ ≤ ‖u - x‖ + ‖v - x‖ := norm_sub_le _ _
        _ ≤ c / 4 + c / 4 := add_le_add hp.1.le hp.2.le
        _ = c / 2 := by ring
    have hinner_eq : (innerSL ℝ ((-2 * max (x 0) 0) • e2_0)) (u - v) =
        -2 * max (x 0) 0 * (u 0 - v 0) := by
      rw [innerSL_apply_apply, inner_smul_left, inner_e2_0]
      simp only [conj_trivial, PiLp.sub_apply]
    have herr_eq : h u - h v - (innerSL ℝ ((-2 * max (x 0) 0) • e2_0)) (u - v) =
        -((max (u 0) 0) ^ 2 - (max (v 0) 0) ^ 2 - 2 * max (v 0) 0 * (u 0 - v 0)) +
          2 * (max (x 0) 0 - max (v 0) 0) * (u 0 - v 0) := by
      rw [hinner_eq]; dsimp [h]; ring
    have huv0 : |u 0 - v 0| ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) (0 : Fin 2)
    have hxv0 : |max (x 0) 0 - max (v 0) 0| ≤ ‖v - x‖ := by
      rw [abs_sub_comm]
      exact abs_max_sub_max_le (PiLp.norm_apply_le (v - x) (0 : Fin 2)) (by simp)
    have huv_sq : (u 0 - v 0) ^ 2 ≤ ‖u - v‖ ^ 2 :=
      sq_le_sq' (by linarith [(abs_le.mp huv0).1]) (by linarith [(abs_le.mp huv0).2])
    rw [Real.norm_eq_abs, herr_eq]
    calc |(-((max (u 0) 0) ^ 2 - (max (v 0) 0) ^ 2 - 2 * max (v 0) 0 * (u 0 - v 0))) +
            2 * (max (x 0) 0 - max (v 0) 0) * (u 0 - v 0)|
      _ ≤ |(max (u 0) 0) ^ 2 - (max (v 0) 0) ^ 2 - 2 * max (v 0) 0 * (u 0 - v 0)| +
            |2 * (max (x 0) 0 - max (v 0) 0) * (u 0 - v 0)| := by
          simpa only [abs_neg] using
            abs_add_le (-((max (u 0) 0) ^ 2 - (max (v 0) 0) ^ 2 -
              2 * max (v 0) 0 * (u 0 - v 0)))
              (2 * (max (x 0) 0 - max (v 0) 0) * (u 0 - v 0))
      _ ≤ (u 0 - v 0) ^ 2 + 2 * |max (x 0) 0 - max (v 0) 0| * |u 0 - v 0| := by
          gcongr
          · exact posPart_sq_taylor_bound (v 0) (u 0)
          · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      _ ≤ ‖u - v‖ ^ 2 + 2 * ‖v - x‖ * ‖u - v‖ := by
          gcongr
      _ = (‖u - v‖ + 2 * ‖v - x‖) * ‖u - v‖ := by ring
      _ ≤ (c / 2 + 2 * (c / 4)) * ‖u - v‖ := by
          have hvx : ‖v - x‖ ≤ c / 4 := hp.2.le
          gcongr
      _ = c * ‖(u, v).1 - (u, v).2‖ := by ring
  have hsInf_eq : ∀ x : E2, sInf (weakSetLieDeriv f h x) = -2 * max (x 0) 0 := fun x ↦ by
    have hsub_eq : VariationalAnalysis.clarkeGradSubdiff h x = {(-2 * max (x 0) 0) • e2_0} :=
      (hh_strict x).clarkeGradSubdiff_eq_singleton
    have hlie_eq : weakSetLieDeriv f h x = {-2 * max (x 0) 0} := by
      ext d
      simp only [mem_weakSetLieDeriv_iff, hsub_eq, Set.mem_singleton_iff, exists_eq_left,
        f, inner_smul_left, inner_e2_0, conj_trivial, eq_comm]
      rw [e2_0_apply_zero, mul_one]
    rw [hlie_eq, csInf_singleton]
  have h_closed_ok : ∀ x ∈ {z : E2 | 0 ≤ h z}, -α (h x) ≤ sInf (weakSetLieDeriv f h x) := by
    intro x hx
    have hx0 : x 0 ≤ 0 := by
      rw [← mem_ofPred_eq (p := fun z : E2 ↦ z 0 ≤ 0), ← hsuper]
      exact hx
    rw [hsInf_eq x]
    simp [α, h, max_eq_right hx0]
  have h_open_fail : ∀ D : Set E2, IsOpen D → {z : E2 | 0 ≤ h z} ⊆ D →
      ¬ ∀ x ∈ D, -α (h x) ≤ sInf (weakSetLieDeriv f h x) := by
    intro D hD hsub hforall
    have h0D : (0 : E2) ∈ D := hsub (by rw [hsuper]; simp)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD 0 h0D
    let x_out : E2 := (ε / 2) • e2_0
    have hx_mem : x_out ∈ D := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hε).le,
        e2_0_norm, mul_one]
      exact half_lt_self hε)
    have hle := hforall x_out hx_mem
    rw [hsInf_eq x_out] at hle
    have hx0 : x_out 0 = ε / 2 := by simp [x_out, e2_0_apply_zero]
    have hpos : 0 < ε / 2 := half_pos hε
    simp only [α, h, hx0, max_eq_left hpos.le, id_eq, neg_neg] at hle
    nlinarith
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t := fun t ↦ by
    simpa [γ, f, one_smul] using (hasDerivAt_id t).smul_const e2_0
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 1 := by
    have hlip_γ : LipschitzWith 1 γ := LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [dist_eq_norm, ← sub_smul, norm_smul, e2_0_norm, mul_one, Real.norm_eq_abs, ← Real.dist_eq,
        NNReal.coe_one, one_mul]
    exact hlip_γ.lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨h, f, α, γ, hh_lip, isExtendedClassK_id, LipschitzWith.id.locallyLipschitz,
    hsuper, h_closed_ok, h_open_fail, hγ_ac, hγ_deriv, by simp [γ, h],
    1, right_mem_Icc.mpr zero_le_one, by simp [γ, h, e2_0_apply_zero]⟩

end Witnesses

end ODE

