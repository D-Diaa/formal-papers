/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Parallel Transport Along Smooth Curves for Arbitrary Affine Connections

Smooth existence, uniqueness, linear-propagator structure, and metric-compatible orthonormal frame
transport along an arbitrary smooth curve `γ : ℝ → M` for an arbitrary smooth affine connection
`cov : CovariantDerivative I E (TangentSpace I : M → Type _)` with
`[ContMDiffCovariantDerivative cov ∞]` on a Hausdorff `C^∞` manifold `M` (with or without boundary).

1. **Uniqueness**: chart independence (`CovariantDerivative.symmL_alongCurveInChartWithin`) and
   Grönwall (`TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc`) make `{t | V t = W t}`
   clopen in `[a, b]`.
2. **Smooth existence**: `ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact` and
   `TauCeti.dysonSeriesLeft` yield a local `C^∞` propagator, glued across `[a, b]` and onto `ℝ`.
3. **Metric-compatible frames & sharpness**: under `IsMetricCompatible`, parallel transport
   preserves inner products and orthonormality; a smooth non-metric connection on `ℝ` scales by
   `exp(-1) ∈ (0, 1)`.

## Main declarations

* `PaperLib.Manifold.eq_zero_of_alongCurveWithin_eq_zero`,
  `PaperLib.Manifold.eq_of_alongCurveWithin_eq_zero`,
  `PaperLib.Manifold.eq_of_alongCurve_eq_zero_Icc`,
  `PaperLib.Manifold.eq_of_alongCurve_eq_zero`: uniqueness of parallel sections along `C¹` curves.
* `PaperLib.Manifold.exists_contMDiffOn_parallelLinearMap_of_subset_baseSet`,
  `PaperLib.Manifold.exists_contMDiffOn_parallelSection_of_subset_baseSet`,
  `PaperLib.Manifold.exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc`,
  `PaperLib.Manifold.exists_contMDiffOn_parallelSection_Icc`,
  `PaperLib.Manifold.exists_contMDiffOn_parallelSection_Icc_of_contMDiff`,
  `PaperLib.Manifold.exists_contMDiff_parallelSection`: local, interval, and global `C^∞` existence.
* `PaperLib.Manifold.affineParallelSection`, `PaperLib.Manifold.affineParallelTransport`,
  `PaperLib.Manifold.exists_parallelOrthonormalFrame_Icc`,
  `PaperLib.Manifold.exists_parallelOrthonormalFrame_Icc_of_contMDiff`,
  `PaperLib.Manifold.metricAffineParallelTransport`,
  `PaperLib.Manifold.exists_nonMetric_parallelTransport_ne_self`: canonical equivalences,
  orthonormal parallel frames, and non-metric witness.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 4.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I (1963), Ch. II–III.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Metric Module Set TauCeti
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.Manifold

/-! ### 1. Coordinate differentiability and chart radius helpers -/

section Helpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem differentiableWithinAt_sectionCoord_chart_of_self
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {t : ℝ} {x₀ : M}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hx₀ : γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t) :
    DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V x₀) s t := by
  have hc₀ := mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hxsrc : γ t ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hA : DifferentiableWithinAt ℝ (fun q ↦ tangentCoordChange I (γ t) x₀ (γ q)) s t :=
    (hasDerivWithinAt_comp_curve
      ((contMDiffAt_tangentCoordChange (I := I) (n := 1) (x := γ t) (y := x₀)
        hxsrc).mdifferentiableAt one_ne_zero)
      (hasMFDerivWithinAt_curveVelocityWithin hγ)).differentiableWithinAt
  exact (hA.clm_apply hV).congr_of_eventuallyEq
    (sectionCoord_eventuallyEq_coordChange γ V hγ.continuousWithinAt hc₀ hx₀)
    (sectionCoord_coordChange γ V hc₀ hx₀)

private theorem differentiableWithinAt_sectionCoord_of_contMDiffOn
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s)
    {t : ℝ} (ht : t ∈ s) : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t :=
  differentiableWithinAt_sectionCoord γ V ((hV t ht).mdifferentiableWithinAt (by simp))
    (mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

private theorem differentiableAt_sectionCoord_of_contMDiffOn_open
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hs : IsOpen s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s)
    {t : ℝ} (ht : t ∈ s) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t :=
  differentiableAt_sectionCoord γ V
    (((hV t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp))
    (mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

private theorem exists_closedRadius_subset_baseSet {γ : ℝ → M} {s₀ : Set ℝ} {z : ℝ}
    (hs₀ : IsOpen s₀) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s₀) (hz : z ∈ s₀) :
    ∃ r > 0, Icc (z - r) (z + r) ⊆ s₀ ∧
      γ '' Icc (z - r) (z + r) ⊆ (trivializationAt E (TangentSpace I) (γ z)).baseSet := by
  let e := trivializationAt E (TangentSpace I) (γ z)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (hs₀.mem_nhds hz)
    (((hγ z hz).continuousWithinAt.continuousAt (hs₀.mem_nhds hz)).preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (γ z))))
  have hmem : ∀ {t : ℝ}, t ∈ Icc (z - δ / 2) (z + δ / 2) → t ∈ Metric.ball z δ := fun {t} ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨δ / 2, half_pos hδ, fun _ ht ↦ (hball (hmem ht)).1,
    image_subset_iff.mpr fun _ ht ↦ (hball (hmem ht)).2⟩
end Helpers

/-! ### 2. Uniqueness of parallel sections for an arbitrary smooth connection -/

section AffineConnection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
section UniquenessAndExistence
variable (cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

private theorem eq_zero_of_alongCurveWithin_eq_zero_of_subset_baseSet
    {γ : ℝ → M} {a b p q c : ℝ} (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hpq : Icc p q ⊆ Icc a b) {x₀ : M}
    (hbase : ∀ r ∈ Icc p q, γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    {U : ∀ t, TangentSpace I (γ t)}
    (hU : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ U (γ t)) (Icc a b) t)
    (hU₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ U (Icc a b) t = 0)
    (hc : c ∈ Icc p q) (hUc : U c = 0) {t : ℝ} (ht : t ∈ Icc p q) : U t = 0 := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hcovOn := cov.isCovariantDerivativeOn (s := e.baseSet)
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  have : IsManifold I (∞ + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  set Γ := christoffelMap (Module.finBasis ℝ E) hcovOn
  set y := sectionCoord ℝ (F := E) γ U x₀
  set u' := derivWithin (extChartAt I x₀ ∘ γ) (Icc a b)
  set y' : ℝ → E := fun r ↦ -(Γ (γ r) (y r) (u' r))
  have hy_deriv : ∀ r ∈ Icc p q, HasDerivWithinAt y (y' r) (Icc p q) r := fun r hr ↦ by
    have hr_ab : r ∈ Icc a b := hpq hr; have hxr : γ r ∈ e.baseSet := hbase r hr
    have hγ_mdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc a b) r :=
      (hγ r hr_ab).mdifferentiableWithinAt one_ne_zero
    have hinchart : alongCurveInChartWithin cov γ U (Icc a b) x₀ r = 0 := by
      have hsymm := symmL_alongCurveInChartWithin cov γ U hxr hγ_mdiff (hU r hr_ab)
      rw [hU₀ r hr_ab] at hsymm
      have happ := congrArg ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
        (γ r)) hsymm
      rwa [Trivialization.continuousLinearMapAt_symmL _ hxr, map_zero] at happ
    rw [alongCurveInChartWithin_apply] at hinchart
    exact (eq_neg_of_add_eq_zero_left hinchart ▸
      (differentiableWithinAt_sectionCoord_chart_of_self hγ_mdiff hxr
        (hU r hr_ab)).hasDerivWithinAt).mono hpq
  have hΓ_cont : ContinuousOn (fun r ↦ Γ (γ r)) (Icc p q) :=
    (contMDiffOn_christoffelMap (n := ∞) (Module.finBasis ℝ E) hcovOn).continuousOn.comp
      (hγ.continuousOn.mono hpq) hbase
  have hu'_cont : ContinuousOn u' (Icc p q) := fun r hr ↦ by
    have hmem : γ r ∈ (chartAt H x₀).source := by
      have hte := hbase r hr; rwa [TangentBundle.trivializationAt_baseSet] at hte
    have hu_cd : ContDiffWithinAt ℝ (0 + 1 : ℕ∞ω) (extChartAt I x₀ ∘ γ) (Icc a b) r := by
      simpa using ((contMDiffAt_extChartAt' hmem).comp_contMDiffWithinAt r
        (hγ r (hpq hr))).contDiffWithinAt
    exact (hu_cd.derivWithin (uniqueDiffOn_Icc hab) le_rfl (hpq hr)).continuousWithinAt.mono hpq
  have hprod_cont : ContinuousOn (fun r ↦ ‖Γ (γ r)‖ * ‖u' r‖) (Icc p q) :=
    (continuous_norm.comp_continuousOn hΓ_cont).mul (continuous_norm.comp_continuousOn hu'_cont)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hprod_cont
  have hbound : ∀ r ∈ Icc p q, ‖y' r‖ ≤ K * ‖y r‖ := fun r hr ↦ by
    have hKr : ‖Γ (γ r)‖ * ‖u' r‖ ≤ K := by
      have hKr' := hK r hr
      rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hKr'
    calc ‖y' r‖ = ‖Γ (γ r) (y r) (u' r)‖ := norm_neg _
      _ ≤ ‖Γ (γ r) (y r)‖ * ‖u' r‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖Γ (γ r)‖ * ‖y r‖) * ‖u' r‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = (‖Γ (γ r)‖ * ‖u' r‖) * ‖y r‖ := by ring
      _ ≤ K * ‖y r‖ := mul_le_mul_of_nonneg_right hKr (norm_nonneg _)
  have hyt : sectionCoord ℝ (F := E) γ U x₀ t = 0 :=
    TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hy_deriv hbound hc
      (by simp [y, sectionCoord_apply, hUc]) t ht
  rw [sectionCoord_apply] at hyt
  rw [← (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt (R := ℝ)
    (hbase t ht) (U t), hyt, map_zero]

/-- **Vanishing of parallel sections along a `C¹` curve.** If `γ : ℝ → M` is `C¹` on `[a, b]` and
`V` has differentiable coordinate readings, `alongCurveWithin cov γ V (Icc a b) = 0` on `[a, b]`,
and `V c = 0` at `c ∈ [a, b]`, then `V` vanishes on `[a, b]`. -/
theorem eq_zero_of_alongCurveWithin_eq_zero {γ : ℝ → M} {a b c : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) {V : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) (Icc a b) t)
    (hV₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ V (Icc a b) t = 0)
    (hc : c ∈ Icc a b) (hVc : V c = 0) {t : ℝ} (ht : t ∈ Icc a b) : V t = 0 := by
  rcases (hc.1.trans hc.2).eq_or_lt with rfl | hab_lt
  · exact ((le_antisymm ht.2 ht.1).trans (le_antisymm hc.2 hc.1).symm) ▸ hVc
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let Z : Set (Icc a b) := {r | V r.1 = 0}
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨r, hr⟩ (hr0 : V r = 0)
    let e := trivializationAt E (TangentSpace I) (γ r)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp <|
      (hγ r hr).continuousWithinAt.preimage_mem_nhdsWithin
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) (γ r)))
    set p := max a (r - δ / 2); set q := min b (r + δ / 2)
    have hpq_sub : Icc p q ⊆ Icc a b :=
      fun s hs ↦ ⟨(le_max_left a _).trans hs.1, hs.2.trans (min_le_left b _)⟩
    have hpq_base : ∀ s ∈ Icc p q, γ s ∈ e.baseSet := fun s hs ↦ by
      refine hball ⟨?_, hpq_sub hs⟩; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a (r - δ / 2)).trans hs.1],
        by linarith [hs.2.trans (min_le_right b (r + δ / 2))]⟩
    have hIoo_nhds : {x : Icc a b | x.1 ∈ Ioo (r - δ / 2) (r + δ / 2)} ∈ 𝓝 ⟨r, hr⟩ :=
      (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨by linarith, by linarith⟩
    exact Filter.mem_of_superset hIoo_nhds fun ⟨s, hs⟩ hs_Ioo ↦
      eq_zero_of_alongCurveWithin_eq_zero_of_subset_baseSet cov hab_lt hγ hpq_sub hpq_base hV hV₀
        ⟨max_le hr.1 (by linarith), le_min hr.2 (by linarith)⟩ hr0
        ⟨max_le hs.1 (le_of_lt hs_Ioo.1), le_min hs.2 (le_of_lt hs_Ioo.2)⟩
  have hZ_closed : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; rintro ⟨r, hr⟩ (hr_ne : V r ≠ 0)
    let e := trivializationAt E (TangentSpace I) (γ r)
    have hcoord_ne : sectionCoord ℝ (F := E) γ V (γ r) r ≠ 0 := fun h0 ↦ hr_ne <| by
      rw [← e.symmL_continuousLinearMapAt (R := ℝ) (mem_baseSet_trivializationAt E _ (γ r)) (V r),
        ← sectionCoord_apply, h0, map_zero]
    have hcont :
        ContinuousAt (fun x : Icc a b ↦ sectionCoord ℝ (F := E) γ V (γ r) x.1) ⟨r, hr⟩ := by
      rw [← continuousWithinAt_univ]
      exact ((hV r hr).continuousWithinAt).comp continuous_subtype_val.continuousWithinAt
        fun x _ ↦ x.2
    refine Filter.mem_of_superset (hcont.eventually_ne hcoord_ne) fun ⟨s, _⟩ hs_ne hs0 ↦ hs_ne ?_
    have hs_eq : V s = 0 := hs0; rw [sectionCoord_apply, hs_eq, map_zero]
  have hmem : (⟨t, ht⟩ : Icc a b) ∈ Z :=
    (IsClopen.eq_univ ⟨hZ_closed, hZ_open⟩ ⟨⟨c, hc⟩, hVc⟩) ▸ mem_univ _
  exact hmem

/-- **Uniqueness of parallel sections along a `C¹` curve** for an arbitrary smooth affine
connection: parallel tangent fields on `[a, b]` agreeing at `c ∈ [a, b]` agree on `[a, b]`. -/
theorem eq_of_alongCurveWithin_eq_zero {γ : ℝ → M} {a b c : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) {V W : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) (Icc a b) t)
    (hV₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ V (Icc a b) t = 0)
    (hW₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ W (Icc a b) t = 0)
    (hc : c ∈ Icc a b) (hinit : V c = W c) {t : ℝ} (ht : t ∈ Icc a b) : V t = W t :=
  sub_eq_zero.mp <| eq_zero_of_alongCurveWithin_eq_zero cov hγ (V := fun r ↦ V r - W r)
    (fun r hr ↦ by rw [sectionCoord_fun_sub]; exact (hV r hr).sub (hW r hr))
    (fun r hr ↦ by rw [alongCurveWithin_sub cov γ V W (Icc a b) (hV r hr) (hW r hr), hV₀ r hr,
      hW₀ r hr, sub_self]) hc (sub_eq_zero.mpr hinit) ht

/-- **Uniqueness of parallel sections on `[a, b]` for the unrestricted covariant derivative**,
when `γ` is `C¹` on an open neighborhood `s` of `[a, b]`. -/
theorem eq_of_alongCurve_eq_zero_Icc {γ : ℝ → M} {s : Set ℝ} {a b c : ℝ}
    (hs : IsOpen s) (hsub : Icc a b ⊆ s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s)
    {V W : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ Icc a b, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (hW : ∀ t ∈ Icc a b, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t)
    (hV₀ : ∀ t ∈ Icc a b, alongCurve cov γ V t = 0)
    (hW₀ : ∀ t ∈ Icc a b, alongCurve cov γ W t = 0)
    (hc : c ∈ Icc a b) (hinit : V c = W c) {t : ℝ} (ht : t ∈ Icc a b) : V t = W t := by
  rcases (hc.1.trans hc.2).eq_or_lt with rfl | hab_lt
  · exact ((le_antisymm ht.2 ht.1).trans (le_antisymm hc.2 hc.1).symm) ▸ hinit
  have hγ_chart : ∀ r ∈ Icc a b, DifferentiableAt ℝ (extChartAt I (γ r) ∘ γ) r := fun r hr ↦
    (((contMDiffAt_extChartAt' (mem_chart_source H (γ r))).comp r
      ((hγ r (hsub hr)).contMDiffAt (hs.mem_nhds (hsub hr)))).mdifferentiableAt
      one_ne_zero).differentiableAt
  have hres (Y : ∀ r, TangentSpace I (γ r))
      (hY : ∀ r ∈ Icc a b, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ Y (γ r)) r)
      (hY₀ : ∀ r ∈ Icc a b, alongCurve cov γ Y r = 0) (r : ℝ) (hr : r ∈ Icc a b) :
      alongCurveWithin cov γ Y (Icc a b) r = 0 :=
    (alongCurveWithin_subset cov γ Y (subset_univ _) (uniqueDiffOn_Icc hab_lt r hr)
      (hY r hr).differentiableWithinAt (hγ_chart r hr).differentiableWithinAt).trans
      ((alongCurveWithin_univ cov γ Y r).trans (hY₀ r hr))
  exact eq_of_alongCurveWithin_eq_zero cov (hγ.mono hsub)
    (fun r hr ↦ (hV r hr).differentiableWithinAt) (fun r hr ↦ (hW r hr).differentiableWithinAt)
    (hres V hV hV₀) (hres W hW hW₀) hc hinit ht

/-- **Uniqueness of parallel sections on an open preconnected parameter set `s`**. -/
theorem eq_of_alongCurve_eq_zero {γ : ℝ → M} {s : Set ℝ} {c : ℝ}
    (hs : IsOpen s) (hconn : IsPreconnected s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s)
    {V W : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ s, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (hW : ∀ t ∈ s, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t)
    (hV₀ : ∀ t ∈ s, alongCurve cov γ V t = 0) (hW₀ : ∀ t ∈ s, alongCurve cov γ W t = 0)
    (hc : c ∈ s) (hinit : V c = W c) {t : ℝ} (ht : t ∈ s) : V t = W t := by
  have hsub : Icc (min c t) (max c t) ⊆ s := hconn.Icc_subset
    (by rcases min_choice c t with h | h <;> rw [h] <;> assumption)
    (by rcases max_choice c t with h | h <;> rw [h] <;> assumption)
  exact eq_of_alongCurve_eq_zero_Icc cov hs hsub hγ (fun r hr ↦ hV r (hsub hr))
    (fun r hr ↦ hW r (hsub hr)) (fun r hr ↦ hV₀ r (hsub hr)) (fun r hr ↦ hW₀ r (hsub hr))
    ⟨min_le_left c t, le_max_left c t⟩ hinit ⟨min_le_right c t, le_max_right c t⟩

/-! ### 3. Local smooth parallel transport inside a trivialization -/

/-- **Local smooth linear propagator inside a trivialization.** Given `γ` smooth on an open set
`s₀ ⊇ [p, q]` with `γ '' [p, q] ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet` and
`t₀ ∈ [p, q]`, constructs `δ > 0` and `P : ∀ t, T_{γ t₀} M →ₗ[ℝ] T_{γ t} M` on `(p - δ, q + δ)`. -/
theorem exists_contMDiffOn_parallelLinearMap_of_subset_baseSet {γ : ℝ → M} {s₀ : Set ℝ}
    {p q t₀ : ℝ} (hs₀ : IsOpen s₀) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s₀) (hIcc : Icc p q ⊆ s₀)
    (x₀ : M) (hbase : γ '' Icc p q ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (ht₀ : t₀ ∈ Icc p q) :
    ∃ δ > 0, Ioo (p - δ) (q + δ) ⊆ s₀ ∧
      γ '' Ioo (p - δ) (q + δ) ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet ∧
      ∃ P : ∀ t, TangentSpace I (γ t₀) →ₗ[ℝ] TangentSpace I (γ t), (∀ v, P t₀ v = v) ∧
        (∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t ↦ TotalSpace.mk' E (γ t) (P t v)) (Ioo (p - δ) (q + δ))) ∧
        ∀ v, ∀ t ∈ Ioo (p - δ) (q + δ), alongCurve cov γ (fun s ↦ P s v) t = 0 := by
  let e := trivializationAt E (TangentSpace I) x₀; have hpq : p ≤ q := ht₀.1.trans ht₀.2
  let U₀ : Set ℝ := {t ∈ s₀ | γ t ∈ e.baseSet}
  have hU₀_open : IsOpen U₀ := isOpen_iff_mem_nhds.mpr fun t ⟨hts₀, hte⟩ ↦
    Filter.inter_mem (hs₀.mem_nhds hts₀) (((hγ t hts₀).continuousWithinAt.continuousAt
      (hs₀.mem_nhds hts₀)).preimage_mem_nhds (e.open_baseSet.mem_nhds hte))
  have hIcc_U₀ : Icc p q ⊆ U₀ := fun t ht ↦ ⟨hIcc ht, hbase (mem_image_of_mem γ ht)⟩
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hU₀_open hIcc_U₀
  set δ := δ₀ / 2; have hδ_def : δ = δ₀ / 2 := rfl
  have hK_U₀ : Icc (p - δ) (q + δ) ⊆ U₀ := fun t ht ↦ by
    apply hthick; rw [Metric.mem_thickening_iff]
    refine ⟨max p (min t q), ⟨le_max_left _ _, max_le hpq (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    rcases lt_or_ge t p with htp | hpt
    · rw [min_eq_left (htp.le.trans hpq), max_eq_left htp.le]
      exact ⟨by linarith [ht.1, hδ_def, hδ₀_pos], by linarith⟩
    · rcases le_or_gt t q with htq | hqt
      · rw [min_eq_left htq, max_eq_right hpt]; exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right hqt.le, max_eq_right hpq]
        exact ⟨by linarith, by linarith [ht.2, hδ_def, hδ₀_pos]⟩
  have hIoo_U₀ : Ioo (p - δ) (q + δ) ⊆ U₀ := Ioo_subset_Icc_self.trans hK_U₀
  have hcovOn := cov.isCovariantDerivativeOn (s := e.baseSet)
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  have : IsManifold I (∞ + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  set Γ := christoffelMap (Module.finBasis ℝ E) hcovOn
  have hΓγ_cd : ContDiffOn ℝ ∞ (fun t ↦ Γ (γ t)) U₀ := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_christoffelMap (n := ∞) (Module.finBasis ℝ E) hcovOn).comp
      (hγ.mono fun _ ht ↦ ht.1) fun _ ht ↦ ht.2)
  have hu_cd : ContDiffOn ℝ ∞ (extChartAt I x₀ ∘ γ) U₀ := fun t ht ↦ by
    have hte : γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := ht.2
    rw [TangentBundle.trivializationAt_baseSet] at hte
    exact (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hte).comp t
      ((hγ t ht.1).contMDiffAt (hs₀.mem_nhds ht.1)))).contDiffWithinAt
  let M_op : ℝ → E →L[ℝ] E := fun t ↦ -((Γ (γ t)).flip (deriv (extChartAt I x₀ ∘ γ) t))
  have hM_cd : ContDiffOn ℝ ∞ M_op U₀ :=
    ((((ContinuousLinearMap.flipₗᵢ ℝ E E E).contDiff.comp_contDiffOn hΓγ_cd).clm_apply
      (hu_cd.deriv_of_isOpen hU₀_open (by simp))).neg).congr fun _ _ ↦ rfl
  obtain ⟨M_ext, hM_ext, -, -, -, hM_eq⟩ :=
    hM_cd.exists_contDiff_eventuallyEq_on_isCompact isCompact_Icc hU₀_open hK_U₀
  let M_shift : ℝ → E →L[ℝ] E := fun s ↦ M_ext (s + t₀)
  have hM_shift : ContDiff ℝ ∞ M_shift := hM_ext.comp (contDiff_id.add contDiff_const)
  let Ψ : ℝ → E →L[ℝ] E := fun t ↦ TauCeti.dysonSeriesLeft M_shift (t - t₀)
  have hΨ_smooth : ContDiff ℝ ∞ Ψ := (contDiff_infty.mpr fun n ↦
    (TauCeti.contDiff_dysonSeriesLeft (hM_shift.of_le (m := (n : ℕ∞ω)) (by simp))).of_le
      (by exact_mod_cast Nat.le_succ n)).comp (contDiff_id.sub contDiff_const)
  let P : ∀ t, TangentSpace I (γ t₀) →ₗ[ℝ] TangentSpace I (γ t) := fun t ↦
    ((e.symmL ℝ (γ t)).comp ((Ψ t).comp (e.continuousLinearMapAt ℝ (γ t₀)))).toLinearMap
  have hP_t₀ : ∀ v, P t₀ v = v := fun v ↦ by
    dsimp only [P, Ψ]
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      sub_self, TauCeti.dysonSeriesLeft_zero, one_apply_eq_self]
    exact e.symmL_continuousLinearMapAt (hIcc_U₀ ht₀).2 v
  have hP_coord : ∀ v, ∀ t ∈ Ioo (p - δ) (q + δ),
      sectionCoord ℝ (F := E) γ (fun s ↦ P s v) x₀ t = Ψ t (e.continuousLinearMapAt ℝ (γ t₀) v) :=
    fun _ t ht ↦
      (sectionCoord_apply γ _ x₀ t).trans (e.continuousLinearMapAt_symmL (hIoo_U₀ ht).2 _)
  have hP_smooth : ∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (P t v)) (Ioo (p - δ) (q + δ)) := fun v t ht ↦
    (contDiffWithinAt_sectionCoord_iff γ (fun s ↦ P s v)
      ((hγ t (hIoo_U₀ ht).1).mono fun _ hr ↦ (hIoo_U₀ hr).1) (hIoo_U₀ ht).2).mp
      (((hΨ_smooth.clm_apply contDiff_const).contDiffWithinAt).congr
        (fun s hs ↦ hP_coord v s hs) (hP_coord v t ht))
  refine ⟨δ, half_pos hδ₀_pos, fun _ ht ↦ (hIoo_U₀ ht).1,
    image_subset_iff.mpr fun _ ht ↦ (hIoo_U₀ ht).2, P, hP_t₀, hP_smooth, fun v t ht ↦ ?_⟩
  set w₀ : E := e.continuousLinearMapAt ℝ (γ t₀) v
  have hy_deriv : HasDerivAt (fun s ↦ Ψ s w₀) (M_op t (Ψ t w₀)) t := by
    have hd := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM_shift.continuous w₀ (t - t₀)).scomp t
      ((hasDerivAt_id t).sub_const t₀)
    simpa only [Function.comp_def, id_eq, one_smul, sub_add_cancel, M_shift,
      (hM_eq t (Ioo_subset_Icc_self ht)).self_of_nhds, Ψ] using hd
  have hsc_deriv : HasDerivAt (sectionCoord ℝ (F := E) γ (fun s ↦ P s v) x₀) (M_op t (Ψ t w₀)) t :=
    hy_deriv.congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hP_coord v s hs)
  have hinchart : alongCurveInChartWithin cov γ (fun s ↦ P s v) univ x₀ t = 0 := by
    rw [alongCurveInChartWithin_apply, derivWithin_univ, derivWithin_univ, hsc_deriv.deriv,
      hP_coord v t ht]
    change M_op t (Ψ t w₀) + Γ (γ t) (Ψ t w₀) (deriv (extChartAt I x₀ ∘ γ) t) = 0
    simp only [M_op, neg_apply, ContinuousLinearMap.flip_apply, neg_add_cancel]
  rw [← alongCurveWithin_univ,
    ← symmL_alongCurveInChartWithin cov γ (fun s ↦ P s v) (hIoo_U₀ ht).2
      ((((hγ t (hIoo_U₀ ht).1).contMDiffAt
        (hs₀.mem_nhds (hIoo_U₀ ht).1)).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      ((differentiableAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo (hP_smooth v)
        ht).differentiableWithinAt), hinchart, map_zero]

/-- **Local smooth parallel transport inside a trivialization.** Given `γ` smooth on an open set
`s₀ ⊇ [p, q]` with `γ '' [p, q] ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet`, `t₀ ∈ [p, q]`,
and `v₀ : TangentSpace I (γ t₀)`, constructs `δ > 0` and a `C^∞` parallel section `V`. -/
theorem exists_contMDiffOn_parallelSection_of_subset_baseSet {γ : ℝ → M} {s₀ : Set ℝ} {p q t₀ : ℝ}
    (hs₀ : IsOpen s₀) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s₀) (hIcc : Icc p q ⊆ s₀) (x₀ : M)
    (hbase : γ '' Icc p q ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (ht₀ : t₀ ∈ Icc p q) (v₀ : TangentSpace I (γ t₀)) :
    ∃ δ > 0, Ioo (p - δ) (q + δ) ⊆ s₀ ∧
      γ '' Ioo (p - δ) (q + δ) ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet ∧
      ∃ V : ∀ t, TangentSpace I (γ t),
        ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t))
          (Ioo (p - δ) (q + δ)) ∧
        V t₀ = v₀ ∧ ∀ t ∈ Ioo (p - δ) (q + δ), alongCurve cov γ V t = 0 := by
  obtain ⟨δ, hδ, hsub, himg, P, hP_t₀, hP_smooth, hP_par⟩ :=
    exists_contMDiffOn_parallelLinearMap_of_subset_baseSet cov hs₀ hγ hIcc x₀ hbase ht₀
  exact ⟨δ, hδ, hsub, himg, fun t ↦ P t v₀, hP_smooth v₀, hP_t₀ v₀, hP_par v₀⟩

/-! ### 4. Global smooth parallel transport along `[a, b]` and on `ℝ` -/

private theorem glue_parallelLinearMap_Ioo {γ : ℝ → M} {s₀ : Set ℝ} {t₀ α β α' β' y : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s₀) (hsub₁ : Ioo α β ⊆ s₀) (hsub₂ : Ioo α' β' ⊆ s₀)
    (hy₁ : y ∈ Ioo α β) (hy₂ : y ∈ Ioo α' β')
    {P₁ P₂ : ∀ t, TangentSpace I (γ t₀) →ₗ[ℝ] TangentSpace I (γ t)}
    (hP₁_smooth : ∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (P₁ t v)) (Ioo α β))
    (hP₁_par : ∀ v, ∀ t ∈ Ioo α β, alongCurve cov γ (fun s ↦ P₁ s v) t = 0)
    (hP₂_smooth : ∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (P₂ t v)) (Ioo α' β'))
    (hP₂_par : ∀ v, ∀ t ∈ Ioo α' β', alongCurve cov γ (fun s ↦ P₂ s v) t = 0)
    (hmatch : ∀ v, P₂ y v = P₁ y v) :
    Ioo (min α α') (max β β') ⊆ s₀ ∧
      ∃ P : ∀ t, TangentSpace I (γ t₀) →ₗ[ℝ] TangentSpace I (γ t), (∀ t ∈ Ioo α β, P t = P₁ t) ∧
        (∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t ↦ TotalSpace.mk' E (γ t) (P t v)) (Ioo (min α α') (max β β'))) ∧
        ∀ v, ∀ t ∈ Ioo (min α α') (max β β'), alongCurve cov γ (fun s ↦ P s v) t = 0 := by
  classical
  have hunion : Ioo α β ∪ Ioo α' β' = Ioo (min α α') (max β β') := by
    ext t; simp only [mem_union, mem_Ioo, min_lt_iff, lt_max_iff]
    refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, Or.inl h2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Or.inr h2⟩), fun ⟨hmin, hmax⟩ ↦ ?_⟩
    rcases le_or_gt t y with hty | hyt
    · exact hmin.elim (fun hα ↦ Or.inl ⟨hα, hty.trans_lt hy₁.2⟩)
        (fun hα' ↦ Or.inr ⟨hα', hty.trans_lt hy₂.2⟩)
    · exact hmax.elim (fun hβ ↦ Or.inl ⟨hy₁.1.trans hyt, hβ⟩)
        (fun hβ' ↦ Or.inr ⟨hy₂.1.trans hyt, hβ'⟩)
  have h1sub {s : ℝ} (hs : s ∈ Ioo (max α α') (min β β')) : s ∈ Ioo α β :=
    ⟨(le_max_left α α').trans_lt hs.1, hs.2.trans_le (min_le_left β β')⟩
  have h2sub {s : ℝ} (hs : s ∈ Ioo (max α α') (min β β')) : s ∈ Ioo α' β' :=
    ⟨(le_max_right α α').trans_lt hs.1, hs.2.trans_le (min_le_right β β')⟩
  have heq_over : ∀ v, EqOn (fun t ↦ P₁ t v) (fun t ↦ P₂ t v) (Ioo (max α α') (min β β')) :=
    fun v t ht ↦ eq_of_alongCurve_eq_zero cov isOpen_Ioo isPreconnected_Ioo
      ((hγ.of_le (by simp)).mono fun _ hs ↦ hsub₁ (h1sub hs))
      (fun _ hs ↦ differentiableAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo (hP₁_smooth v)
        (h1sub hs))
      (fun _ hs ↦ differentiableAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo (hP₂_smooth v)
        (h2sub hs))
      (fun s hs ↦ hP₁_par v s (h1sub hs)) (fun s hs ↦ hP₂_par v s (h2sub hs))
      ⟨max_lt hy₁.1 hy₂.1, lt_min hy₁.2 hy₂.2⟩ (hmatch v).symm ht
  let P : ∀ t, TangentSpace I (γ t₀) →ₗ[ℝ] TangentSpace I (γ t) :=
    fun t ↦ if t ∈ Ioo α β then P₁ t else P₂ t
  have hP_eq₁ : ∀ t ∈ Ioo α β, P t = P₁ t := fun _ ht ↦ ite_eq_left ht
  have hP_eq₂ : ∀ v, EqOn (fun t ↦ P t v) (fun t ↦ P₂ t v) (Ioo α' β') := fun v t ht ↦ by
    dsimp only [P]; split_ifs with ht₁
    · exact heq_over v ⟨max_lt ht₁.1 ht.1, lt_min ht₁.2 ht.2⟩
    · rfl
  refine ⟨hunion ▸ union_subset hsub₁ hsub₂, P, hP_eq₁, fun v t ht ↦ ?_, fun v t ht ↦ ?_⟩ <;>
    rw [← hunion] at ht <;> rcases ht with ht₁ | ht₂
  · exact (((hP₁_smooth v t ht₁).contMDiffAt (isOpen_Ioo.mem_nhds ht₁)).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₁) fun s hs ↦
        congrArg (fun f : _ →ₗ[ℝ] _ ↦ TotalSpace.mk' E (γ s) (f v))
          (hP_eq₁ s hs))).contMDiffWithinAt
  · exact (((hP₂_smooth v t ht₂).contMDiffAt (isOpen_Ioo.mem_nhds ht₂)).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₂) fun s hs ↦
        congrArg (TotalSpace.mk' E (γ s)) (hP_eq₂ v hs))).contMDiffWithinAt
  · exact (alongCurve_congr cov γ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₁) fun s hs ↦
      congrArg (fun f : _ →ₗ[ℝ] _ ↦ f v) (hP_eq₁ s hs))).trans (hP₁_par v t ht₁)
  · exact (alongCurve_congr cov γ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht₂)
      (hP_eq₂ v))).trans (hP₂_par v t ht₂)

/-- **Global smooth linear parallel propagator on an open interval `(α, β)` containing `[a, b]`.**
Given `γ` smooth on an open set `s₀ ⊇ [a, b]` and `t₀ ∈ [a, b]`, there exist `α < a`, `b < β` with
`(α, β) ⊆ s₀` and `P : ∀ t, T_{γ t₀} M →ₗ[ℝ] T_{γ t} M` with `P t₀ = id` and `P · v` smooth and
parallel on `(α, β)`. -/
theorem exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc {γ : ℝ → M} {s₀ : Set ℝ} {a b t₀ : ℝ}
    (hs₀ : IsOpen s₀) (hIcc : Icc a b ⊆ s₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s₀) (ht₀ : t₀ ∈ Icc a b) :
    ∃ α β : ℝ, α < a ∧ b < β ∧ Ioo α β ⊆ s₀ ∧
      ∃ P : ∀ t, TangentSpace I (γ t₀) →ₗ[ℝ] TangentSpace I (γ t), (∀ v, P t₀ v = v) ∧
        (∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
          (fun t ↦ TotalSpace.mk' E (γ t) (P t v)) (Ioo α β)) ∧
        ∀ v, ∀ t ∈ Ioo α β, alongCurve cov γ (fun s ↦ P s v) t = 0 := by
  let HasProp (α β : ℝ) : Prop := Ioo α β ⊆ s₀ ∧
    ∃ P : ∀ t, TangentSpace I (γ t₀) →ₗ[ℝ] TangentSpace I (γ t), (∀ v, P t₀ v = v) ∧
      (∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (P t v)) (Ioo α β)) ∧
      ∀ v, ∀ t ∈ Ioo α β, alongCurve cov γ (fun s ↦ P s v) t = 0
  let S_right : Set ℝ := {y ∈ Icc t₀ b | ∃ α β : ℝ, α < t₀ ∧ y < β ∧ HasProp α β}
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub, -, P₀, hP₀_t₀, hP₀_smooth, hP₀_par⟩ :=
    exists_contMDiffOn_parallelLinearMap_of_subset_baseSet cov hs₀ hγ
      (by rw [Icc_self, singleton_subset_iff]; exact hIcc ht₀) (γ t₀)
      (by rw [Icc_self, image_singleton, singleton_subset_iff]
          exact mem_baseSet_trivializationAt E _ (γ t₀)) ⟨le_rfl, le_rfl⟩
  have ht₀_R : t₀ ∈ S_right := ⟨⟨le_rfl, ht₀.2⟩, t₀ - δ₀, t₀ + δ₀, by linarith, by linarith,
    hδ₀_sub, P₀, hP₀_t₀, hP₀_smooth, hP₀_par⟩
  have hSR_bdd : BddAbove S_right := ⟨b, fun _ hy ↦ hy.1.2⟩
  set y₀ := sSup S_right
  have ht₀_le_y₀ : t₀ ≤ y₀ := le_csSup hSR_bdd ht₀_R
  have hy₀_le_b : y₀ ≤ b := csSup_le ⟨t₀, ht₀_R⟩ fun _ hy ↦ hy.1.2
  obtain ⟨r₁, hr₁_pos, hr₁_sub, hr₁_base⟩ :=
    exists_closedRadius_subset_baseSet hs₀ hγ (hIcc ⟨ht₀.1.trans ht₀_le_y₀, hy₀_le_b⟩)
  obtain ⟨y, hyR, hy_gt⟩ := (lt_csSup_iff hSR_bdd ⟨t₀, ht₀_R⟩).mp (by linarith : y₀ - r₁ < y₀)
  have hy_le_y₀ : y ≤ y₀ := le_csSup hSR_bdd hyR
  obtain ⟨hy_Icc, α₁, β₁, hα₁, hy_lt_β₁, hsub₁, P₁, hP₁_t₀, hP₁_smooth, hP₁_par⟩ := hyR
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub, -, Q₁, hQ₁_y, hQ₁_smooth, hQ₁_par⟩ :=
    exists_contMDiffOn_parallelLinearMap_of_subset_baseSet cov hs₀ hγ hr₁_sub (γ y₀) hr₁_base
      (t₀ := y) ⟨le_of_lt hy_gt, by linarith⟩
  obtain ⟨hglueR_sub, P_R, hPR_eq₁, hPR_smooth, hPR_par⟩ :=
    glue_parallelLinearMap_Ioo cov hγ hsub₁ hδ₁_sub ⟨hα₁.trans_le hy_Icc.1, hy_lt_β₁⟩
      ⟨by linarith, by linarith⟩ (P₂ := fun t ↦ (Q₁ t).comp (P₁ y))
      hP₁_smooth hP₁_par (fun v ↦ hQ₁_smooth (P₁ y v)) (fun v ↦ hQ₁_par (P₁ y v))
      (fun v ↦ hQ₁_y (P₁ y v))
  have hPR_t₀ : ∀ v, P_R t₀ v = v := fun v ↦
    (congrArg (· v) (hPR_eq₁ t₀ ⟨hα₁, hy_Icc.1.trans_lt hy_lt_β₁⟩)).trans (hP₁_t₀ v)
  have hy₀_eq_b : y₀ = b := by
    by_contra hne
    have hy'_gt : y₀ < min b (y₀ + r₁) := lt_min (lt_of_le_of_ne hy₀_le_b hne) (by linarith)
    exact not_le_of_gt hy'_gt <| le_csSup hSR_bdd ⟨⟨ht₀_le_y₀.trans hy'_gt.le, min_le_left _ _⟩,
      min α₁ (y₀ - r₁ - δ₁), max β₁ (y₀ + r₁ + δ₁), (min_le_left _ _).trans_lt hα₁,
      (min_le_right _ _).trans_lt ((by linarith : y₀ + r₁ < y₀ + r₁ + δ₁).trans_le
        (le_max_right _ _)), hglueR_sub, P_R, hPR_t₀, hPR_smooth, hPR_par⟩
  have hb_lt_R : b < max β₁ (y₀ + r₁ + δ₁) :=
    hy₀_eq_b ▸ (by linarith : y₀ < y₀ + r₁ + δ₁).trans_le (le_max_right _ _)
  let S_left : Set ℝ := {x ∈ Icc a t₀ | ∃ α β : ℝ, α < x ∧ b < β ∧ HasProp α β}
  have ht₀_L : t₀ ∈ S_left := ⟨⟨ht₀.1, le_rfl⟩, min α₁ (y₀ - r₁ - δ₁), max β₁ (y₀ + r₁ + δ₁),
    (min_le_left _ _).trans_lt hα₁, hb_lt_R, hglueR_sub, P_R, hPR_t₀, hPR_smooth, hPR_par⟩
  have hSL_bdd : BddBelow S_left := ⟨a, fun _ hx ↦ hx.1.1⟩; set z₀ := sInf S_left
  have ha_le_z₀ : a ≤ z₀ := le_csInf ⟨t₀, ht₀_L⟩ fun _ hx ↦ hx.1.1
  have hz₀_le_t₀ : z₀ ≤ t₀ := csInf_le hSL_bdd ht₀_L
  obtain ⟨r₂, hr₂_pos, hr₂_sub, hr₂_base⟩ :=
    exists_closedRadius_subset_baseSet hs₀ hγ (hIcc ⟨ha_le_z₀, hz₀_le_t₀.trans ht₀.2⟩)
  obtain ⟨z, hzL, hz_lt⟩ := (csInf_lt_iff hSL_bdd ⟨t₀, ht₀_L⟩).mp (by linarith : z₀ < z₀ + r₂)
  have hz₀_le_z : z₀ ≤ z := csInf_le hSL_bdd hzL
  obtain ⟨hz_Icc, α₂, β₂, hα₂_lt_z, hb_lt_β₂, hsub₂, P₂, hP₂_t₀, hP₂_smooth, hP₂_par⟩ := hzL
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub, -, Q₂, hQ₂_z, hQ₂_smooth, hQ₂_par⟩ :=
    exists_contMDiffOn_parallelLinearMap_of_subset_baseSet cov hs₀ hγ hr₂_sub (γ z₀) hr₂_base
      (t₀ := z) ⟨by linarith, le_of_lt hz_lt⟩
  obtain ⟨hglueL_sub, P_L, hPL_eq₁, hPL_smooth, hPL_par⟩ :=
    glue_parallelLinearMap_Ioo cov hγ hsub₂ hδ₂_sub
      ⟨hα₂_lt_z, (hz_Icc.2.trans ht₀.2).trans_lt hb_lt_β₂⟩ ⟨by linarith, by linarith⟩
      (P₂ := fun t ↦ (Q₂ t).comp (P₂ z)) hP₂_smooth hP₂_par
      (fun v ↦ hQ₂_smooth (P₂ z v)) (fun v ↦ hQ₂_par (P₂ z v)) (fun v ↦ hQ₂_z (P₂ z v))
  have hPL_t₀ : ∀ v, P_L t₀ v = v := fun v ↦
    (congrArg (· v) (hPL_eq₁ t₀ ⟨hα₂_lt_z.trans_le hz_Icc.2, ht₀.2.trans_lt hb_lt_β₂⟩)).trans
      (hP₂_t₀ v)
  have hz₀_eq_a : z₀ = a := by
    by_contra hne
    have hz'_lt : max a (z₀ - r₂) < z₀ :=
      max_lt (lt_of_le_of_ne ha_le_z₀ (Ne.symm hne)) (by linarith)
    exact not_le_of_gt hz'_lt <| csInf_le hSL_bdd ⟨⟨le_max_left _ _, hz'_lt.le.trans hz₀_le_t₀⟩,
      min α₂ (z₀ - r₂ - δ₂), max β₂ (z₀ + r₂ + δ₂),
      ((min_le_right _ _).trans_lt (by linarith : z₀ - r₂ - δ₂ < z₀ - r₂)).trans_le
        (le_max_right _ _), hb_lt_β₂.trans_le (le_max_left _ _),
      hglueL_sub, P_L, hPL_t₀, hPL_smooth, hPL_par⟩
  exact ⟨min α₂ (z₀ - r₂ - δ₂), max β₂ (z₀ + r₂ + δ₂),
    hz₀_eq_a ▸ (min_le_right _ _).trans_lt (by linarith),
    hb_lt_β₂.trans_le (le_max_left _ _), hglueL_sub, P_L, hPL_t₀, hPL_smooth, hPL_par⟩

/-- **Global smooth parallel transport along `[a, b]`** for an arbitrary smooth affine connection:
given `γ` smooth on an open set `s₀ ⊇ [a, b]`, `t₀ ∈ [a, b]`, and `v₀ : TangentSpace I (γ t₀)`,
there exist an open neighborhood `U ⊆ s₀` of `[a, b]` and a `C^∞` parallel section `V` on `U` with
`V t₀ = v₀`. -/
theorem exists_contMDiffOn_parallelSection_Icc {γ : ℝ → M} {s₀ : Set ℝ} {a b t₀ : ℝ}
    (hs₀ : IsOpen s₀) (hIcc : Icc a b ⊆ s₀) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s₀)
    (ht₀ : t₀ ∈ Icc a b) (v₀ : TangentSpace I (γ t₀)) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧ U ⊆ s₀ ∧
      ∃ V : ∀ t, TangentSpace I (γ t),
        ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) U ∧
        V t₀ = v₀ ∧ ∀ t ∈ U, alongCurve cov γ V t = 0 := by
  obtain ⟨α, β, hα, hβ, hsub, P, hP_t₀, hP_smooth, hP_par⟩ :=
    exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc cov hs₀ hIcc hγ ht₀
  exact ⟨Ioo α β, isOpen_Ioo, fun t ht ↦ ⟨hα.trans_le ht.1, ht.2.trans_lt hβ⟩, hsub,
    fun t ↦ P t v₀, hP_smooth v₀, hP_t₀ v₀, hP_par v₀⟩

/-- **Global curve specialization of smooth parallel transport along `[a, b]`** (`CMDiff ∞ γ`). -/
theorem exists_contMDiffOn_parallelSection_Icc_of_contMDiff
    {γ : ℝ → M} (hγ : CMDiff ∞ γ) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (v₀ : TangentSpace I (γ t₀)) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧
      ∃ V : ∀ t, TangentSpace I (γ t),
        ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) U ∧
        V t₀ = v₀ ∧ ∀ t ∈ U, alongCurve cov γ V t = 0 := by
  obtain ⟨U, hU, hIcc, -, V, hV_smooth, hV_t₀, hV_par⟩ :=
    exists_contMDiffOn_parallelSection_Icc cov isOpen_univ (subset_univ _) hγ.contMDiffOn ht₀ v₀
  exact ⟨U, hU, hIcc, V, hV_smooth, hV_t₀, hV_par⟩

/-- **All-time smooth parallel transport along a globally `C^∞` curve `γ : ℝ → M`**. -/
theorem exists_contMDiff_parallelSection {γ : ℝ → M} (hγ : CMDiff ∞ γ) (t₀ : ℝ)
    (v₀ : TangentSpace I (γ t₀)) : ∃ V : ∀ t, TangentSpace I (γ t),
      CMDiff ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) ∧ V t₀ = v₀ ∧
      ∀ t : ℝ, alongCurve cov γ V t = 0 := by
  have hex_R : ∀ R : ℝ, 0 < R → ∃ W : ∀ t, TangentSpace I (γ t),
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t))
        (Ioo (t₀ - R) (t₀ + R)) ∧
      W t₀ = v₀ ∧ ∀ t ∈ Ioo (t₀ - R) (t₀ + R), alongCurve cov γ W t = 0 := fun R hR ↦ by
    obtain ⟨α, β, hα, hβ, -, P, hP_t₀, hP_smooth, hP_par⟩ :=
      exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc cov isOpen_univ
        (subset_univ (Icc (t₀ - R) (t₀ + R))) hγ.contMDiffOn (t₀ := t₀) ⟨by linarith, by linarith⟩
    have hsub : Ioo (t₀ - R) (t₀ + R) ⊆ Ioo α β := fun s hs ↦ ⟨hα.trans hs.1, hs.2.trans hβ⟩
    exact ⟨fun t ↦ P t v₀, (hP_smooth v₀).mono hsub, hP_t₀ v₀, fun t ht ↦ hP_par v₀ t (hsub ht)⟩
  let rad (t : ℝ) : ℝ := |t - t₀| + 1
  have hrad (t : ℝ) : 0 < rad t := by positivity
  let W_at (R : ℝ) (hR : 0 < R) : ∀ t, TangentSpace I (γ t) := (hex_R R hR).choose
  let V : ∀ t, TangentSpace I (γ t) := fun t ↦ W_at (rad t) (hrad t) t
  have ht_mem (t : ℝ) : t ∈ Ioo (t₀ - rad t) (t₀ + rad t) := by
    have habs : |t - t₀| < rad t := lt_add_one _
    rw [abs_lt] at habs; exact ⟨by linarith, by linarith⟩
  have hV_eq : ∀ (R : ℝ) (hR : 0 < R) {s : ℝ}, s ∈ Ioo (t₀ - R) (t₀ + R) → V s = W_at R hR s :=
    fun R hR {s} hs ↦ by
      set Rm := min (rad s) R; have hRm : 0 < Rm := lt_min (hrad s) hR
      have hsub₁ : Ioo (t₀ - Rm) (t₀ + Rm) ⊆ Ioo (t₀ - rad s) (t₀ + rad s) := fun u hu ↦
        ⟨by linarith [hu.1, min_le_left (rad s) R], by linarith [hu.2, min_le_left (rad s) R]⟩
      have hsub₂ : Ioo (t₀ - Rm) (t₀ + Rm) ⊆ Ioo (t₀ - R) (t₀ + R) := fun u hu ↦
        ⟨by linarith [hu.1, min_le_right (rad s) R], by linarith [hu.2, min_le_right (rad s) R]⟩
      have hs_m : s ∈ Ioo (t₀ - Rm) (t₀ + Rm) := by
        rcases le_total (rad s) R with h | h
        · rw [show Rm = rad s from min_eq_left h]; exact ht_mem s
        · rw [show Rm = R from min_eq_right h]; exact hs
      have hW₁ := (hex_R (rad s) (hrad s)).choose_spec; have hW₂ := (hex_R R hR).choose_spec
      exact eq_of_alongCurve_eq_zero cov isOpen_Ioo isPreconnected_Ioo
        (hγ.of_le (by simp)).contMDiffOn
        (fun _ hu ↦ differentiableAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hW₁.1 (hsub₁ hu))
        (fun _ hu ↦ differentiableAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo hW₂.1 (hsub₂ hu))
        (fun u hu ↦ hW₁.2.2 u (hsub₁ hu)) (fun u hu ↦ hW₂.2.2 u (hsub₂ hu))
        ⟨by linarith, by linarith⟩ (hW₁.2.1.trans hW₂.2.1.symm) hs_m
  refine ⟨V, fun t ↦ (((hex_R (rad t) (hrad t)).choose_spec.1 t (ht_mem t)).contMDiffAt
      (isOpen_Ioo.mem_nhds (ht_mem t))).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds (ht_mem t)) fun s hs ↦
        congrArg (TotalSpace.mk' E (γ s)) (hV_eq _ (hrad t) hs)),
    (hV_eq 1 zero_lt_one ⟨by linarith, by linarith⟩).trans (hex_R 1 zero_lt_one).choose_spec.2.1,
    fun t ↦ (alongCurve_congr cov γ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds (ht_mem t))
      fun s hs ↦ hV_eq _ (hrad t) hs)).trans
      ((hex_R (rad t) (hrad t)).choose_spec.2.2 t (ht_mem t))⟩

/-! ### 5. Canonical parallel section and bundled linear parallel transport -/

section CanonicalTransport
variable {γ : ℝ → M} {s₀ : Set ℝ} {a b t₀ t₁ t₂ : ℝ} (hs₀ : IsOpen s₀) (hIcc : Icc a b ⊆ s₀)
  (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s₀) (ht₀ : t₀ ∈ Icc a b)

/-- Canonical smooth parallel section along `γ` on `[a, b]` from `v₀ ∈ T_{γ t₀} M`. -/
def affineParallelSection (v₀ : TangentSpace I (γ t₀)) (t : ℝ) : TangentSpace I (γ t) :=
  (exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc cov hs₀ hIcc hγ
    ht₀).choose_spec.choose_spec.2.2.2.choose t v₀

/-- Unfolding identity for `affineParallelSection`. -/
theorem affineParallelSection_def (v₀ : TangentSpace I (γ t₀)) (t : ℝ) :
    affineParallelSection cov hs₀ hIcc hγ ht₀ v₀ t =
      (exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc cov hs₀ hIcc hγ
        ht₀).choose_spec.choose_spec.2.2.2.choose t v₀ := by rfl

@[simp, grind =] theorem affineParallelSection_self (v₀ : TangentSpace I (γ t₀)) :
    affineParallelSection cov hs₀ hIcc hγ ht₀ v₀ t₀ = v₀ :=
  (exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc cov hs₀ hIcc hγ
    ht₀).choose_spec.choose_spec.2.2.2.choose_spec.1 v₀

/-- `affineParallelSection` lifts to a `C^∞` map into `TangentBundle I M` on `[a, b]`. -/
theorem contMDiffOn_affineParallelSection (v₀ : TangentSpace I (γ t₀)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (affineParallelSection cov hs₀ hIcc hγ ht₀ v₀ t))
      (Icc a b) := by
  have h :=
    (exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc cov hs₀ hIcc hγ ht₀).choose_spec.choose_spec
  exact (h.2.2.2.choose_spec.2.1 v₀).mono fun _ ht ↦ ⟨h.1.trans_le ht.1, ht.2.trans_lt h.2.1⟩

/-- `affineParallelSection` has vanishing unrestricted covariant derivative on `[a, b]`. -/
theorem alongCurve_affineParallelSection (v₀ : TangentSpace I (γ t₀)) {t : ℝ} (ht : t ∈ Icc a b) :
    alongCurve cov γ (affineParallelSection cov hs₀ hIcc hγ ht₀ v₀) t = 0 := by
  have h :=
    (exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc cov hs₀ hIcc hγ ht₀).choose_spec.choose_spec
  exact h.2.2.2.choose_spec.2.2 v₀ t ⟨h.1.trans_le ht.1, ht.2.trans_lt h.2.1⟩

/-- `affineParallelSection` has vanishing within-interval covariant derivative on `[a, b]`. -/
theorem alongCurveWithin_affineParallelSection (v₀ : TangentSpace I (γ t₀))
    {t : ℝ} (ht : t ∈ Icc a b) :
    alongCurveWithin cov γ (affineParallelSection cov hs₀ hIcc hγ ht₀ v₀) (Icc a b) t = 0 := by
  rcases (ht₀.1.trans ht₀.2).eq_or_lt with rfl | hab_lt
  · rw [Icc_self, mem_singleton_iff] at ht; subst ht
    refine alongCurveWithin_of_not_uniqueDiffWithinAt cov γ _ fun hu ↦ ?_
    rw [Icc_self] at hu; exact one_ne_zero (hu.eq_deriv _ (hasDerivWithinAt_id t {t})
      ((hasDerivWithinAt_const t {t} t).congr (fun _ hx ↦ mem_singleton_iff.mp hx) rfl))
  have h :=
    (exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc cov hs₀ hIcc hγ ht₀).choose_spec.choose_spec
  have hcoord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (affineParallelSection cov hs₀ hIcc hγ ht₀ v₀) (γ t)) t :=
    differentiableAt_sectionCoord_of_contMDiffOn_open isOpen_Ioo
      (h.2.2.2.choose_spec.2.1 v₀) ⟨h.1.trans_le ht.1, ht.2.trans_lt h.2.1⟩
  have hγ_chart : DifferentiableAt ℝ (extChartAt I (γ t) ∘ γ) t :=
    (((contMDiffAt_extChartAt' (mem_chart_source H (γ t))).comp t
      ((hγ t (hIcc ht)).contMDiffAt (hs₀.mem_nhds (hIcc ht)))).mdifferentiableAt
      (by simp)).differentiableAt
  rw [alongCurveWithin_subset cov γ (affineParallelSection cov hs₀ hIcc hγ ht₀ v₀) (subset_univ _)
    (uniqueDiffOn_Icc hab_lt t ht) hcoord.differentiableWithinAt hγ_chart.differentiableWithinAt,
    alongCurveWithin_univ, alongCurve_affineParallelSection cov hs₀ hIcc hγ ht₀ v₀ ht]

/-- Any parallel section on `[a, b]` with `W t₀ = v₀` equals `affineParallelSection` on `[a, b]`. -/
theorem eq_affineParallelSection_of_alongCurveWithin_eq_zero {v₀ : TangentSpace I (γ t₀)}
    {W : ∀ t, TangentSpace I (γ t)}
    (hW : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) (Icc a b) t)
    (hW₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ W (Icc a b) t = 0)
    (hinit : W t₀ = v₀) {t : ℝ} (ht : t ∈ Icc a b) :
    W t = affineParallelSection cov hs₀ hIcc hγ ht₀ v₀ t :=
  eq_of_alongCurveWithin_eq_zero cov ((hγ.of_le (by simp)).mono hIcc) hW
    (fun _ hr ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn
      (contMDiffOn_affineParallelSection cov hs₀ hIcc hγ ht₀ v₀) hr)
    hW₀ (fun _ hr ↦ alongCurveWithin_affineParallelSection cov hs₀ hIcc hγ ht₀ v₀ hr)
    ht₀ (hinit.trans (affineParallelSection_self cov hs₀ hIcc hγ ht₀ v₀).symm) ht

/-- Additivity of `affineParallelSection` in the initial tangent vector. -/
theorem affineParallelSection_add (v w : TangentSpace I (γ t₀)) (t : ℝ) :
    affineParallelSection cov hs₀ hIcc hγ ht₀ (v + w) t =
      affineParallelSection cov hs₀ hIcc hγ ht₀ v t +
        affineParallelSection cov hs₀ hIcc hγ ht₀ w t := map_add _ v w

/-- Scalar homogeneity of `affineParallelSection` in the initial tangent vector. -/
theorem affineParallelSection_smul (c : ℝ) (v : TangentSpace I (γ t₀)) (t : ℝ) :
    affineParallelSection cov hs₀ hIcc hγ ht₀ (c • v) t =
      c • affineParallelSection cov hs₀ hIcc hγ ht₀ v t := map_smul _ c v

@[simp, grind =] theorem affineParallelSection_zero (t : ℝ) :
    affineParallelSection cov hs₀ hIcc hγ ht₀ 0 t = 0 := map_zero _

/-- **Bundled `ℝ`-linear equivalence of affine parallel transport** `T_{γ t₀} M ≃ₗ[ℝ] T_{γ t₁} M`.
-/
def affineParallelTransport (ht₁ : t₁ ∈ Icc a b) :
    TangentSpace I (γ t₀) ≃ₗ[ℝ] TangentSpace I (γ t₁) where
  toFun v := affineParallelSection cov hs₀ hIcc hγ ht₀ v t₁
  map_add' v w := affineParallelSection_add cov hs₀ hIcc hγ ht₀ v w t₁
  map_smul' c v := affineParallelSection_smul cov hs₀ hIcc hγ ht₀ c v t₁
  invFun w := affineParallelSection cov hs₀ hIcc hγ ht₁ w t₀
  left_inv v := (eq_affineParallelSection_of_alongCurveWithin_eq_zero cov hs₀ hIcc hγ ht₁
      (W := affineParallelSection cov hs₀ hIcc hγ ht₀ v)
      (fun s hs ↦ differentiableWithinAt_sectionCoord γ _
        (((contMDiffOn_affineParallelSection cov hs₀ hIcc hγ ht₀ v) s hs).mdifferentiableWithinAt
          (by simp)) (mem_baseSet_trivializationAt E _ (γ s)))
      (fun _ hr ↦ alongCurveWithin_affineParallelSection cov hs₀ hIcc hγ ht₀ v hr)
      rfl ht₀).symm.trans (affineParallelSection_self cov hs₀ hIcc hγ ht₀ v)
  right_inv w := (eq_affineParallelSection_of_alongCurveWithin_eq_zero cov hs₀ hIcc hγ ht₀
      (W := affineParallelSection cov hs₀ hIcc hγ ht₁ w)
      (fun s hs ↦ differentiableWithinAt_sectionCoord γ _
        (((contMDiffOn_affineParallelSection cov hs₀ hIcc hγ ht₁ w) s hs).mdifferentiableWithinAt
          (by simp)) (mem_baseSet_trivializationAt E _ (γ s)))
      (fun _ hr ↦ alongCurveWithin_affineParallelSection cov hs₀ hIcc hγ ht₁ w hr)
      rfl ht₁).symm.trans (affineParallelSection_self cov hs₀ hIcc hγ ht₁ w)

/-- Unfolding identity for `affineParallelTransport`. -/
theorem affineParallelTransport_def (ht₁ : t₁ ∈ Icc a b) :
    (affineParallelTransport cov hs₀ hIcc hγ ht₀ ht₁ :
      TangentSpace I (γ t₀) → TangentSpace I (γ t₁)) =
      fun v ↦ affineParallelSection cov hs₀ hIcc hγ ht₀ v t₁ := by rfl

@[simp, grind =] theorem affineParallelTransport_apply (ht₁ : t₁ ∈ Icc a b)
    (v : TangentSpace I (γ t₀)) : affineParallelTransport cov hs₀ hIcc hγ ht₀ ht₁ v =
      affineParallelSection cov hs₀ hIcc hγ ht₀ v t₁ := by rfl

@[simp, grind =] theorem affineParallelTransport_symm (ht₁ : t₁ ∈ Icc a b) :
    (affineParallelTransport cov hs₀ hIcc hγ ht₀ ht₁).symm =
      affineParallelTransport cov hs₀ hIcc hγ ht₁ ht₀ := by rfl

@[simp, grind =] theorem affineParallelTransport_refl :
    affineParallelTransport cov hs₀ hIcc hγ ht₀ ht₀ =
      LinearEquiv.refl ℝ (TangentSpace I (γ t₀)) := by ext v; simp

/-- Groupoid composition law for affine parallel transport `t₀ → t₁ → t₂`. -/
theorem affineParallelTransport_trans (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    (affineParallelTransport cov hs₀ hIcc hγ ht₀ ht₁).trans
        (affineParallelTransport cov hs₀ hIcc hγ ht₁ ht₂) =
      affineParallelTransport cov hs₀ hIcc hγ ht₀ ht₂ := by
  ext v; exact (eq_affineParallelSection_of_alongCurveWithin_eq_zero cov hs₀ hIcc hγ ht₁
    (W := affineParallelSection cov hs₀ hIcc hγ ht₀ v)
    (fun _ hr ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn
      (contMDiffOn_affineParallelSection cov hs₀ hIcc hγ ht₀ v) hr)
    (fun _ hr ↦ alongCurveWithin_affineParallelSection cov hs₀ hIcc hγ ht₀ v hr)
    rfl ht₂).symm
end CanonicalTransport
end UniquenessAndExistence

/-! ### 6. Metric-compatible orthonormal parallel frames and isometric parallel transport -/

section MetricCompatible
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {cov : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov ∞] {γ : ℝ → M} {s₀ : Set ℝ} {a b t₀ t₁ : ℝ}

/-- **Existence of a smooth parallel orthonormal frame on an open neighborhood of `[a, b]`** for
any smooth metric-compatible affine connection `cov`: any orthonormal family at `t₀ ∈ [a, b]`
extends to `C^∞` `cov`-parallel fields on open `U ⊆ s₀` (`[a, b] ⊆ U`) orthonormal on `U`. -/
theorem exists_parallelOrthonormalFrame_Icc
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (hs₀ : IsOpen s₀) (hIcc : Icc a b ⊆ s₀) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s₀)
    (ht₀ : t₀ ∈ Icc a b) {ι : Type*} {v : ι → TangentSpace I (γ t₀)} (hv : Orthonormal ℝ v) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧ U ⊆ s₀ ∧
      ∃ V : ι → ∀ t, TangentSpace I (γ t),
        (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V i t)) U) ∧
        (∀ i, V i t₀ = v i) ∧ (∀ i, ∀ t ∈ U, alongCurve cov γ (V i) t = 0) ∧
        ∀ t ∈ U, Orthonormal ℝ (V · t) := by
  obtain ⟨α, β, hα, hβ, hsub, P, hP_t₀, hP_smooth, hP_par⟩ :=
    exists_contMDiffOn_parallelLinearMap_Ioo_of_Icc cov hs₀ hIcc hγ ht₀
  let V : ι → ∀ t, TangentSpace I (γ t) := fun i t ↦ P t (v i)
  have hwithin : ∀ i, ∀ t ∈ Ioo α β, alongCurveWithin cov γ (V i) (Ioo α β) t = 0 :=
    fun i t ht ↦ (alongCurveWithin_of_mem_nhds cov γ (V i) (isOpen_Ioo.mem_nhds ht)).trans
      (hP_par (v i) t ht)
  refine ⟨Ioo α β, isOpen_Ioo, fun t ht ↦ ⟨hα.trans_le ht.1, ht.2.trans_lt hβ⟩, hsub,
    V, fun i ↦ hP_smooth (v i), fun i ↦ hP_t₀ (v i), fun i ↦ hP_par (v i), fun t ht ↦ ?_⟩
  classical
  rw [orthonormal_iff_ite]; intro i j
  have hinner := hcov.inner_eq_of_alongCurveWithin_eq_zero isPreconnected_Ioo
    ((hγ.mono hsub).mdifferentiableOn (by simp))
    (fun _ hs ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn (hP_smooth (v i)) hs)
    (fun _ hs ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn (hP_smooth (v j)) hs)
    (hwithin i) (hwithin j) ht ⟨hα.trans_le ht₀.1, ht₀.2.trans_lt hβ⟩
  rw [hinner, hP_t₀ (v i), hP_t₀ (v j)]; exact orthonormal_iff_ite.mp hv i j

/-- **Global curve specialization of smooth parallel orthonormal frames along `[a, b]`**. -/
theorem exists_parallelOrthonormalFrame_Icc_of_contMDiff
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (hγ : CMDiff ∞ γ) (ht₀ : t₀ ∈ Icc a b)
    {ι : Type*} {v : ι → TangentSpace I (γ t₀)} (hv : Orthonormal ℝ v) :
    ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧
      ∃ V : ι → ∀ t, TangentSpace I (γ t),
        (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V i t)) U) ∧
        (∀ i, V i t₀ = v i) ∧ (∀ i, ∀ t ∈ U, alongCurve cov γ (V i) t = 0) ∧
        ∀ t ∈ U, Orthonormal ℝ (V · t) := by
  obtain ⟨U, hU, hIcc, -, V, hV_smooth, hV_t₀, hV_par, hV_orth⟩ :=
    exists_parallelOrthonormalFrame_Icc hcov isOpen_univ (subset_univ _) hγ.contMDiffOn ht₀ hv
  exact ⟨U, hU, hIcc, V, hV_smooth, hV_t₀, hV_par, hV_orth⟩

section IsometricTransport
variable (hs₀ : IsOpen s₀) (hIcc : Icc a b ⊆ s₀)
  (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s₀) (ht₀ : t₀ ∈ Icc a b)

/-- Under metric compatibility, `affineParallelSection` preserves inner products on `[a, b]`. -/
theorem inner_affineParallelSection
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (v w : TangentSpace I (γ t₀)) {t : ℝ} (ht : t ∈ Icc a b) :
    ⟪affineParallelSection cov hs₀ hIcc hγ ht₀ v t,
      affineParallelSection cov hs₀ hIcc hγ ht₀ w t⟫_ℝ = ⟪v, w⟫_ℝ := by
  have hconst := hcov.inner_eq_of_alongCurveWithin_eq_zero isPreconnected_Icc
    ((hγ.mono hIcc).mdifferentiableOn (by simp))
    (fun _ hr ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn
      (contMDiffOn_affineParallelSection cov hs₀ hIcc hγ ht₀ v) hr)
    (fun _ hr ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn
      (contMDiffOn_affineParallelSection cov hs₀ hIcc hγ ht₀ w) hr)
    (fun _ hr ↦ alongCurveWithin_affineParallelSection cov hs₀ hIcc hγ ht₀ v hr)
    (fun _ hr ↦ alongCurveWithin_affineParallelSection cov hs₀ hIcc hγ ht₀ w hr) ht ht₀
  rwa [affineParallelSection_self, affineParallelSection_self] at hconst

@[simp, grind =] theorem norm_affineParallelSection
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (v : TangentSpace I (γ t₀)) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖affineParallelSection cov hs₀ hIcc hγ ht₀ v t‖ = ‖v‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simpa only [real_inner_self_eq_norm_sq] using
      inner_affineParallelSection hs₀ hIcc hγ ht₀ hcov v v ht

/-- **Isometric parallel transport** `T_{γ t₀} M ≃ₗᵢ[ℝ] T_{γ t₁} M` for metric-compatible `cov`. -/
def metricAffineParallelTransport
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht₁ : t₁ ∈ Icc a b) : TangentSpace I (γ t₀) ≃ₗᵢ[ℝ] TangentSpace I (γ t₁) :=
  { affineParallelTransport cov hs₀ hIcc hγ ht₀ ht₁ with
    norm_map' := fun v ↦ norm_affineParallelSection hs₀ hIcc hγ ht₀ hcov v ht₁ }

/-- Unfolding identity for `metricAffineParallelTransport`. -/
theorem metricAffineParallelTransport_def
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht₁ : t₁ ∈ Icc a b) : (metricAffineParallelTransport hs₀ hIcc hγ ht₀ hcov ht₁ :
      TangentSpace I (γ t₀) → TangentSpace I (γ t₁)) =
      affineParallelTransport cov hs₀ hIcc hγ ht₀ ht₁ := by rfl

@[simp, grind =] theorem metricAffineParallelTransport_apply
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht₁ : t₁ ∈ Icc a b) (v : TangentSpace I (γ t₀)) :
    metricAffineParallelTransport hs₀ hIcc hγ ht₀ hcov ht₁ v =
      affineParallelSection cov hs₀ hIcc hγ ht₀ v t₁ := by rfl

@[simp, grind =] theorem metricAffineParallelTransport_symm
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (ht₁ : t₁ ∈ Icc a b) : (metricAffineParallelTransport hs₀ hIcc hγ ht₀ hcov ht₁).symm =
      metricAffineParallelTransport hs₀ hIcc hγ ht₁ hcov ht₀ := by rfl

@[simp, grind =] theorem metricAffineParallelTransport_refl
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov) :
    metricAffineParallelTransport hs₀ hIcc hγ ht₀ hcov ht₀ =
      LinearIsometryEquiv.refl ℝ (TangentSpace I (γ t₀)) := by ext v; simp
end IsometricTransport
end MetricCompatible
end AffineConnection

/-! ### 7. Non-metric smooth affine connection witness -/

section NonMetricWitness
open _root_.Manifold
private def dampedOneForm (x : ℝ) :
    TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).toContinuousLinearMap.smulRight
    (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) x))

private def dampedLineConnection :
    _root_.CovariantDerivative 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) :=
  (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).addOneForm dampedOneForm

private theorem contMDiffOn_castSymmSection {f : ℝ → ℝ} {n : ℕ∞ω} (hf : ContDiff ℝ n f) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) n
      (T% (fun x : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (f x))) univ := fun x _ ↦ by
  have hmem (y : ℝ) : id y ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) (0 : ℝ)).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet]
  exact (contDiffWithinAt_sectionCoord_iff id _ contMDiffWithinAt_id (hmem x)).mp <|
    hf.contDiffWithinAt.congr
      (fun y _ ↦ by rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]; rfl)
      (by rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]; rfl)

private theorem leviCivita_castSymmSection {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (u : ℝ) : leviCivitaConnection 𝓘(ℝ, ℝ) ℝ
      (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm (f y)) x
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm u) =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (fderiv ℝ f x u) := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact leviCivitaConnection_eq_fderiv_model_space (V := fun y ↦
    (tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm (f y)) hf u

private instance instContMDiffCovariantDerivativeDampedLineConnection :
    ContMDiffCovariantDerivative dampedLineConnection ∞ where
  contMDiff.contMDiff {σ} hσ := by
    have hLC := (ContMDiffCovariantDerivative.contMDiff
      (cov := leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (k := ∞)).contMDiff hσ
    have hIdHom := (ContMDiffCovariantDerivative.contMDiff
      (cov := leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (k := ∞)).contMDiff
      (contMDiffOn_castSymmSection contDiff_id)
    have hσ_sc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun x ↦ tangentSpaceCastModel 𝓘(ℝ, ℝ) x (σ x)) univ := fun x hx ↦
      (((contDiffWithinAt_sectionCoord_iff id σ (x := (0 : ℝ)) contMDiffWithinAt_id
        (by simp [TangentBundle.trivializationAt_baseSet])).mpr
        ((hσ.of_le (m := ∞) (by simp)) x hx)).contMDiffWithinAt).congr
        (fun y _ ↦ by rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]; rfl)
        (by rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]; rfl)
    refine hLC.add_section <| (hσ_sc.smul_section hIdHom).congr fun x _ ↦
      congrArg (TotalSpace.mk' _ x) <| ContinuousLinearMap.ext fun v ↦ by
        rw [dampedOneForm, ContinuousLinearMap.smulRight_apply, Pi.smul_apply', smul_apply,
          smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe]
        congr 1
        have hv : v = (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (tangentSpaceCastModel 𝓘(ℝ, ℝ) x v) :=
          (ContinuousLinearEquiv.symm_apply_apply _ v).symm
        nth_rw 2 [hv]
        rw [leviCivita_castSymmSection differentiableAt_id, fderiv_id,
          ContinuousLinearMap.id_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- **Non-metric affine parallel transport witness**: the `C^∞` non-metric affine connection
`∇_{∂_x} V = V' + V` on `(ℝ, dx²)` whose parallel transport along `id` from `0` to `1` scales
every tangent vector by `exp(-1) ≠ 1`, failing to preserve tangent norms. -/
theorem exists_nonMetric_parallelTransport_ne_self :
    ∃ (cov : _root_.CovariantDerivative 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _))
      (_ : ContMDiffCovariantDerivative cov ∞),
      ¬ CovariantDerivative.IsMetricCompatible (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) cov ∧
      (∀ (V : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x) (x : ℝ),
        DifferentiableAt ℝ (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, ℝ) y (V y)) x →
        cov V x ((tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm 1) =
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm
            (deriv (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, ℝ) y (V y)) x +
              tangentSpaceCastModel 𝓘(ℝ, ℝ) x (V x))) ∧
      (∀ v₀ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ),
        affineParallelTransport cov isOpen_univ (subset_univ (Icc (0 : ℝ) 1))
          contMDiff_id.contMDiffOn (left_mem_Icc.mpr zero_le_one)
          (right_mem_Icc.mpr zero_le_one) v₀ =
          Real.exp (-1) • (tangentSpaceCastModel 𝓘(ℝ, ℝ) (id (1 : ℝ))).symm
            (tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ) v₀)) ∧
      let v₀ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).symm 1
      let v₁ : TangentSpace 𝓘(ℝ, ℝ) (id (1 : ℝ)) :=
        affineParallelTransport cov isOpen_univ (subset_univ (Icc (0 : ℝ) 1))
          contMDiff_id.contMDiffOn (left_mem_Icc.mpr zero_le_one)
          (right_mem_Icc.mpr zero_le_one) v₀
      ‖v₁‖ ≠ ‖v₀‖ := by
  let e₀ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (tangentSpaceCastModel 𝓘(ℝ, ℝ) 0).symm 1
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    exact (congrArg Real.sqrt (mul_one (1 : ℝ))).trans Real.sqrt_one
  let expSec : Π x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x :=
    fun x ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm (Real.exp (-x))
  have hexp_sm := contMDiffOn_castSymmSection (n := ∞) (Real.contDiff_exp.comp contDiff_neg)
  have heq1 : expSec (id (1 : ℝ)) = affineParallelSection dampedLineConnection isOpen_univ
      (subset_univ (Icc (0 : ℝ) 1)) contMDiff_id.contMDiffOn
      (left_mem_Icc.mpr zero_le_one) e₀ 1 :=
    eq_affineParallelSection_of_alongCurveWithin_eq_zero dampedLineConnection isOpen_univ
      (subset_univ (Icc (0 : ℝ) 1)) contMDiff_id.contMDiffOn (left_mem_Icc.mpr zero_le_one)
      (W := fun r ↦ expSec (id r))
      (fun r hr ↦ differentiableWithinAt_sectionCoord_of_contMDiffOn
        (hexp_sm.mono (subset_univ _)) hr)
      (fun r hr ↦ by
        have hu := uniqueDiffOn_Icc zero_lt_one r hr
        have hvel : curveVelocityWithin 𝓘(ℝ, ℝ) id (Icc 0 1) r =
            (tangentSpaceCastModel 𝓘(ℝ, ℝ) (id r)).symm 1 :=
          (tangentSpaceCastModel 𝓘(ℝ, ℝ) (id r)).injective <| by
            rw [ContinuousLinearEquiv.apply_symm_apply]
            have hd := derivWithin_extChartAt_comp (I := 𝓘(ℝ, ℝ)) id
              (by simp [TangentBundle.trivializationAt_baseSet] : id r ∈
                (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) 0).baseSet) hu
              (hasMFDerivWithinAt_curveVelocityWithin mdifferentiableWithinAt_id)
            rw [TangentBundle.continuousLinearMapAt_model_space] at hd
            exact hd.symm.trans ((hasDerivWithinAt_id r (Icc 0 1)).derivWithin hu)
        rw [alongCurveWithin_pullback_curveVelocityWithin dampedLineConnection id expSec hu
          mdifferentiableWithinAt_id
          (((hexp_sm (id r) (mem_univ _)).contMDiffAt univ_mem).mdifferentiableAt (by simp)),
          hvel, dampedLineConnection, addOneForm_apply, add_apply, dampedOneForm,
          ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
          leviCivita_castSymmSection (f := fun x ↦ Real.exp (-x))
            (Real.differentiable_exp.comp differentiable_neg (id r)),
          ← map_smul, ← map_add]
        have hdf : fderiv ℝ (fun x : ℝ ↦ Real.exp (-x)) (id r) 1 = -Real.exp (-id r) := by
          rw [((hasDerivAt_neg (id r)).exp).hasFDerivAt.fderiv]; simp
        rw [hdf, smul_eq_mul, mul_one, neg_add_cancel, map_zero])
      (by simp [expSec, e₀]) (right_mem_Icc.mpr zero_le_one)
  have hv₁_eq :
      affineParallelTransport dampedLineConnection isOpen_univ (subset_univ (Icc (0 : ℝ) 1))
        contMDiff_id.contMDiffOn (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one) e₀ =
      Real.exp (-1) • (tangentSpaceCastModel 𝓘(ℝ, ℝ) (id (1 : ℝ))).symm 1 := by
    rw [affineParallelTransport_apply, ← heq1]
    have hsmul := (tangentSpaceCastModel 𝓘(ℝ, ℝ) (id (1 : ℝ))).symm.map_smul (Real.exp (-1)) (1 : ℝ)
    rw [smul_eq_mul, mul_one] at hsmul
    exact hsmul
  have hv₁_norm :
      ‖affineParallelTransport dampedLineConnection isOpen_univ (subset_univ (Icc (0 : ℝ) 1))
        contMDiff_id.contMDiffOn (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one) e₀‖ = Real.exp (-1) := by
    rw [hv₁_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos (-1)).le]
    have h1 : ‖(tangentSpaceCastModel 𝓘(ℝ, ℝ) (id (1 : ℝ))).symm 1‖ = 1 := by
      rw [norm_eq_sqrt_real_inner]
      exact (congrArg Real.sqrt (mul_one (1 : ℝ))).trans Real.sqrt_one
    rw [h1, mul_one]
  refine ⟨dampedLineConnection, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro hmet
    have hnorm := norm_affineParallelSection (cov := dampedLineConnection) isOpen_univ
      (subset_univ (Icc (0 : ℝ) 1)) contMDiff_id.contMDiffOn (left_mem_Icc.mpr zero_le_one)
      hmet e₀ (right_mem_Icc.mpr zero_le_one)
    rw [← affineParallelTransport_apply (cov := dampedLineConnection)
        (ht₁ := right_mem_Icc.mpr zero_le_one), hv₁_norm, he₀_norm] at hnorm
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne hnorm
  · intro V x hV
    rw [dampedLineConnection, addOneForm_apply, add_apply, dampedOneForm,
      ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe]
    apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) x).injective
    rw [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    have hLC : tangentSpaceCastModel 𝓘(ℝ, ℝ) x
        (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ V x ((tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm 1)) =
        deriv (fun y ↦ tangentSpaceCastModel 𝓘(ℝ, ℝ) y (V y)) x :=
      leviCivitaConnection_eq_fderiv_model_space (V := V) hV 1
    exact congrArg (· + tangentSpaceCastModel 𝓘(ℝ, ℝ) x (V x)) hLC
  · intro v₀
    have hv₀ : v₀ = (tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ) v₀) • e₀ := by
      apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) (0 : ℝ)).injective
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    conv_lhs => rw [hv₀]
    rw [LinearEquiv.map_smul, hv₁_eq, smul_comm, ← map_smul, smul_eq_mul, mul_one]
  · dsimp only
    rw [hv₁_norm, he₀_norm]
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne

end NonMetricWitness
end PaperLib.Manifold
end
end
