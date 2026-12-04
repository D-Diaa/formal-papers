/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Levi–Civita Connection Uniqueness and Parallel Transport Along Smooth Curves

Smooth Riemannian geometry for Levi–Civita uniqueness and smoothness, and existence, uniqueness,
linearity, cocycle laws, metric isometry, and geodesic coincidence for parallel transport along
arbitrary smooth curves `γ : ℝ → M`.

## Main declarations

* `CovariantDerivative.IsLeviCivitaConnection.eq_leviCivitaConnection_of_mdifferentiableAt`,
  `CovariantDerivative.exists_unique_isLeviCivitaConnection`: Levi–Civita uniqueness & smoothness.
* `CovariantDerivative.eq_of_alongCurveWithin_eq_zero_of_contMDiff`,
  `CovariantDerivative.eq_of_alongCurve_eq_zero_of_contMDiff`: uniqueness of parallel fields along
  arbitrary smooth curves.
* `CovariantDerivative.curveParallelSection`, `CovariantDerivative.curveParallelTransport`,
  `CovariantDerivative.IsMetricCompatible.curveParallelTransportIsometry`: global smooth parallel
  transport linear isometry equivalences.
* `RiemannianGeometry.leviCivita_contMDiffCovariantDerivativeOn`,
  `RiemannianGeometry.parallelSection`, `RiemannianGeometry.parallelTransport`,
  `RiemannianGeometry.parallelTransport_curveVelocity_of_isGeodesicCurve`,
  `RiemannianGeometry.parallelTransport_eq_geodesicParallelTransport`: Levi–Civita parallel
  transport and coincidence with geodesic parallel transport.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Levi–Civita connection uniqueness and smoothness -/

namespace CovariantDerivative

section LeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Every Levi–Civita connection agrees with `leviCivitaConnection I M` on differentiable fields. -/
theorem IsLeviCivitaConnection.eq_leviCivitaConnection_of_mdifferentiableAt
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : cov.IsLeviCivitaConnection) {σ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) : cov σ x = leviCivitaConnection I M σ x :=
  ContinuousLinearMap.ext
    (hcov.uniqueness (hcov' := isLeviCivitaConnection_leviCivitaConnection I) (hY := hσ))

end LeviCivita

section LeviCivitaSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Existence, uniqueness, and smoothness of the Levi–Civita connection.** -/
theorem exists_unique_isLeviCivitaConnection :
    ∃ cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x),
      cov.IsLeviCivitaConnection ∧ ContMDiffCovariantDerivative cov ∞ ∧
        ∀ cov' : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x),
          cov'.IsLeviCivitaConnection →
            ∀ ⦃σ : Π x : M, TangentSpace I x⦄ ⦃x : M⦄, MDiffAt (T% σ) x → cov' σ x = cov σ x := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact ⟨leviCivitaConnection I M, isLeviCivitaConnection_leviCivitaConnection I, inferInstance,
    fun _ hcov' _ _ hσ ↦ hcov'.eq_leviCivitaConnection_of_mdifferentiableAt hσ⟩

end LeviCivitaSmooth

/-! ### 2. Parallel transport along arbitrary smooth curves -/

section ArbitraryCurveParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Helpers

variable (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

private theorem alongCurveWithin_tangentSpaceCast_eq_zero
    {γ₁ γ₂ : ℝ → M} {V₁ : ∀ t, TangentSpace I (γ₁ t)} {s : Set ℝ} {t : ℝ}
    (heq : EqOn γ₁ γ₂ s) (ht : t ∈ s) (hzero : alongCurveWithin cov γ₁ V₁ s t = 0) :
    alongCurveWithin cov γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) s t = 0 := by
  have hpt : γ₁ t = γ₂ t := heq ht
  have hev : EqOn (sectionCoord ℝ (F := E) γ₁ V₁ (γ₂ t))
      (sectionCoord ℝ (F := E) γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) (γ₂ t)) s :=
    fun u hu ↦ by
      have htot : TotalSpace.mk' E (γ₁ u) (V₁ u) =
          TotalSpace.mk' E (γ₂ u) (tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) :=
        TotalSpace.ext (heq hu) (TauCeti.heq_tangentSpaceCast (heq hu) (V₁ u)).symm
      rw [sectionCoord_apply, sectionCoord_apply]
      exact congrArg (fun z : TangentBundle I M ↦
        (trivializationAt E (TangentSpace I) (γ₂ t)).continuousLinearMapAt ℝ z.proj z.2) htot
  have hinchart : alongCurveInChartWithin cov γ₁ V₁ s (γ₂ t) t =
      alongCurveInChartWithin cov γ₂ (fun u ↦ tangentSpaceCast I (γ₁ u) (γ₂ u) (V₁ u)) s
        (γ₂ t) t := by
    have hchart : EqOn (extChartAt I (γ₂ t) ∘ γ₁) (extChartAt I (γ₂ t) ∘ γ₂) s :=
      fun u hu ↦ congrArg (extChartAt I (γ₂ t)) (heq hu)
    rw [alongCurveInChartWithin_apply, alongCurveInChartWithin_apply,
      derivWithin_congr hev (hev ht), hev ht, derivWithin_congr hchart (hchart ht), hpt]
  rw [alongCurveWithin_apply, ← hinchart]
  rw [alongCurveWithin_apply, show alongCurveInChartWithin cov γ₁ V₁ s (γ₁ t) t =
    alongCurveInChartWithin cov γ₁ V₁ s (γ₂ t) t by rw [hpt]] at hzero
  have hsymm : ∀ q : M, q = γ₂ t → ∀ x : E,
      HEq ((trivializationAt E (TangentSpace I) q).symmL ℝ q x)
        ((trivializationAt E (TangentSpace I) (γ₂ t)).symmL ℝ (γ₂ t) x) := by
    rintro q rfl x; rfl
  exact eq_of_heq ((hsymm (γ₁ t) hpt _).symm.trans (heq_of_eq hzero))

omit [FiniteDimensional ℝ E] in
private theorem diffAt_sectionCoord_open
    {γ : ℝ → M} (W : ∀ t, TangentSpace I (γ t)) {u : Set ℝ} (hu : IsOpen u)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) u)
    {t : ℝ} (ht : t ∈ u) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t :=
  differentiableAt_sectionCoord γ W
    (((hW t ht).contMDiffAt (hu.mem_nhds ht)).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

private theorem alongCurveWithin_open
    {γ : ℝ → M} (V : ∀ t, TangentSpace I (γ t)) {u : Set ℝ} (hu : IsOpen u)
    (hV : ∀ r ∈ u, alongCurve cov γ V r = 0) {r : ℝ} (hr : r ∈ u) :
    alongCurveWithin cov γ V u r = 0 := by
  rw [alongCurveWithin_of_mem_nhds cov γ V (hu.mem_nhds hr)]; exact hV r hr

private def christoffelEndo (γ : ℝ → M) (x : M) (r : ℝ) : E →L[ℝ] E :=
  -((ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) E
      (ContinuousLinearMap.apply ℝ E (deriv (extChartAt I x ∘ γ) r)))
    (christoffelMap (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet))
      (γ r)))

private theorem christoffelEndo_apply (γ : ℝ → M) (x : M) (r : ℝ) (w : E) :
    christoffelEndo cov γ x r w = -(christoffelMap (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := (trivializationAt E (TangentSpace I) x).baseSet))
      (γ r) w (deriv (extChartAt I x ∘ γ) r)) := rfl

private theorem contDiffOn_christoffelEndo {u : Set ℝ} (hu : IsOpen u) {γ : ℝ → M} {x : M}
    [ContMDiffCovariantDerivativeOn E ∞ cov.toFun (trivializationAt E (TangentSpace I) x).baseSet]
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ u)
    (hsub : ∀ r ∈ u, γ r ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    ContDiffOn ℝ ∞ (christoffelEndo cov γ x) u := by
  let e := trivializationAt E (TangentSpace I) x
  have hΓ : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞
      (christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet)))
      e.baseSet := by
    let : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    let : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    let : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I := by
      simpa using (inferInstance : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I)
    exact contMDiffOn_christoffelMap (Module.finBasis ℝ E) _
  have hchart : ContDiffOn ℝ ∞ (extChartAt I x ∘ γ) u := fun r hr ↦ by
    have hxsrc : γ r ∈ (chartAt H x).source := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hsub r hr
    exact ((contMDiffAt_extChartAt' hxsrc).comp_contMDiffWithinAt r (hγ r hr)).contDiffWithinAt
  have hderiv : ContDiffOn ℝ ∞ (fun r ↦ deriv (extChartAt I x ∘ γ) r) u := fun r hr ↦ by
    have hd : ContDiffWithinAt ℝ (∞ + 1) (extChartAt I x ∘ γ) u r := by simpa using hchart r hr
    have hev : (fun t ↦ deriv (extChartAt I x ∘ γ) t) =ᶠ[𝓝[u] r]
        derivWithin (extChartAt I x ∘ γ) u := by
      filter_upwards [nhdsWithin_le_nhds (hu.mem_nhds hr)] with t ht
      exact (derivWithin_of_mem_nhds (hu.mem_nhds ht)).symm
    exact (hd.derivWithin hu.uniqueDiffOn le_rfl hr).congr_of_eventuallyEq hev
      (derivWithin_of_mem_nhds (hu.mem_nhds hr)).symm
  exact (((ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) E).contDiff.comp_contDiffOn
    ((ContinuousLinearMap.apply ℝ E).contDiff.comp_contDiffOn hderiv)).clm_apply
      ((hΓ.comp hγ hsub).contDiffOn)).neg

private theorem exists_local_christoffel_chart_ball
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} {c d r : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo c d)) (hr : r ∈ Ioo c d) :
    ∃ ε > 0, Icc (r - ε) (r + ε) ⊆ Ioo c d ∧
      (∀ t ∈ Icc (r - ε) (r + ε), γ t ∈ (trivializationAt E (TangentSpace I) (γ r)).baseSet) ∧
      ∃ A : ℝ → E →L[ℝ] E, ContDiff ℝ ∞ A ∧
        ∀ t ∈ Icc (r - ε) (r + ε), A =ᶠ[𝓝 t] christoffelEndo cov γ (γ r) := by
  let x := γ r; let e := trivializationAt E (TangentSpace I) x
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem (isOpen_Ioo.mem_nhds hr)
    ((hγ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hr)).preimage_mem_nhds
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)))
  let ε := δ / 2
  have hIoo : Ioo (r - δ) (r + δ) ⊆ Ioo c d ∩ γ ⁻¹' e.baseSet := fun t ht ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hIcc : Icc (r - ε) (r + ε) ⊆ Ioo (r - δ) (r + δ) := fun t ht ↦
    ⟨by linarith [ht.1, show ε = δ / 2 from rfl], by linarith [ht.2, show ε = δ / 2 from rfl]⟩
  have := hcov x
  obtain ⟨A, hA, -, -, -, hEq⟩ := (contDiffOn_christoffelEndo cov isOpen_Ioo
    (hγ.mono (fun t ht ↦ (hIoo ht).1))
    (fun t ht ↦ (hIoo ht).2)).exists_contDiff_eventuallyEq_on_isCompact
    isCompact_Icc isOpen_Ioo hIcc
  exact ⟨ε, half_pos hδ, fun t ht ↦ (hIoo (hIcc ht)).1, fun t ht ↦ (hIoo (hIcc ht)).2, A, hA, hEq⟩

private theorem sectionCoord_eq_const_of_alongCurveWithin_eq_zero_local
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {x : M} {α β : ℝ}
    {A : ℝ → E →L[ℝ] E} (hAc : Continuous A)
    (hAeq : ∀ t ∈ Ioo α β, A t = christoffelEndo cov γ x t)
    (hsub : ∀ t ∈ Ioo α β, γ t ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hs_conn : IsPreconnected (s ∩ Ioo α β))
    (hγ : ∀ t ∈ s ∩ Ioo α β, MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hV : ∀ t ∈ s ∩ Ioo α β, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hV₀ : ∀ t ∈ s ∩ Ioo α β, alongCurveWithin cov γ V s t = 0)
    (hγ_chart : ∀ t ∈ s ∩ Ioo α β, DifferentiableAt ℝ (extChartAt I x ∘ γ) t)
    (hV_x : ∀ t ∈ s ∩ Ioo α β, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V x) s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s ∩ Ioo α β) (ht : t ∈ s ∩ Ioo α β) (hz : V t₀ = 0) : V t = 0 := by
  let e := trivializationAt E (TangentSpace I) x
  have hd (r : ℝ) (hr : r ∈ s ∩ Ioo α β) :
      HasDerivWithinAt (fun q ↦ TauCeti.dysonSeries (-A) q (sectionCoord ℝ (F := E) γ V x q))
        0 (s ∩ Ioo α β) r := by
    have hdyn := TauCeti.hasDerivAt_dysonSeries hAc.neg r
    by_cases hu : UniqueDiffWithinAt ℝ s r
    · have hsymm := symmL_alongCurveInChartWithin cov γ V (hsub r hr.2) (hγ r hr) (hV r hr)
      rw [hV₀ r hr] at hsymm
      have hchart0 : alongCurveInChartWithin cov γ V s x r = 0 := by
        have hlin := congrArg (e.continuousLinearMapAt ℝ (γ r)) hsymm
        rwa [e.continuousLinearMapAt_symmL (hsub r hr.2), map_zero] at hlin
      have hderiv_v : derivWithin (sectionCoord ℝ (F := E) γ V x) s r =
          A r (sectionCoord ℝ (F := E) γ V x r) := by
        rw [alongCurveInChartWithin_apply,
          (hγ_chart r hr).hasDerivAt.hasDerivWithinAt.derivWithin hu] at hchart0
        rw [hAeq r hr.2]; exact eq_neg_of_add_eq_zero_left hchart0
      refine (hdyn.hasDerivWithinAt.clm_apply
        (hderiv_v ▸ ((hV_x r hr).hasDerivWithinAt).mono Set.inter_subset_left)).congr_deriv ?_
      rw [mul_apply_eq_comp]
      change (TauCeti.dysonSeries (-A) r) (-(A r (sectionCoord ℝ (F := E) γ V x r))) + _ = 0
      rw [map_neg, neg_add_cancel]
    · exact hasDerivWithinAt_iff_hasFDerivWithinAt.2
        (.of_not_accPt (mt AccPt.uniqueDiffWithinAt (fun h ↦ hu (h.mono Set.inter_subset_left))))
  have hconst := IsPreconnected.eq_of_hasDerivWithinAt_zero hs_conn hd ht ht₀
  rw [show TauCeti.dysonSeries (-A) t₀ (sectionCoord ℝ (F := E) γ V x t₀) = 0 by
    simp [sectionCoord_apply, hz]] at hconst
  have hcoord_t : sectionCoord ℝ (F := E) γ V x t = 0 := by
    have hmul := congrArg (fun w ↦ TauCeti.dysonSeriesLeft A t w) hconst
    change (TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeries (-A) t)
      (sectionCoord ℝ (F := E) γ V x t) = _ at hmul
    rwa [TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hAc t, one_apply_eq_self, map_zero] at hmul
  rw [sectionCoord_apply] at hcoord_t
  have hlin := congrArg (e.symmL ℝ (γ t)) hcoord_t
  rwa [e.symmL_continuousLinearMapAt (hsub t ht.2), map_zero] at hlin

end Helpers

/-- **Uniqueness of parallel fields for arbitrary smooth connections** on preconnected sets. -/
theorem eq_of_alongCurveWithin_eq_zero_of_contMDiff
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} {s : Set ℝ} (hconn : IsPreconnected s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (hγ_open : ∀ t ∈ s, ∃ c d : ℝ, t ∈ Ioo c d ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Ioo c d))
    {V W : ∀ r, TangentSpace I (γ r)}
    (hV : ∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hW : ∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t)
    (hV₀ : ∀ t ∈ s, alongCurveWithin cov γ V s t = 0)
    (hW₀ : ∀ t ∈ s, alongCurveWithin cov γ W s t = 0)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hinit : V a = W a) : V b = W b := by
  classical
  let D : ∀ r, TangentSpace I (γ r) := fun r ↦ V r - W r
  have hD : ∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ D (γ t)) s t :=
    fun t ht ↦ by
    change DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ V r - W r) (γ t)) s t
    rw [sectionCoord_fun_sub]; exact (hV t ht).sub (hW t ht)
  have hD₀ : ∀ t ∈ s, alongCurveWithin cov γ D s t = 0 := fun t ht ↦ by
    rw [show D = fun r ↦ V r - W r from rfl, alongCurveWithin_sub cov γ V W s (hV t ht) (hW t ht),
      hV₀ t ht, hW₀ t ht, sub_self]
  suffices hzero : ∀ t ∈ s, D t = 0 from sub_eq_zero.mp (hzero b hb)
  let K : Set s := {t : s | D t.1 = 0}
  have hlocal : ∀ t₀ : s, ∃ ε > 0, ∀ t : s, t.1 ∈ Ioo (t₀.1 - ε) (t₀.1 + ε) →
      (D t₀.1 = 0 → D t.1 = 0) ∧ (D t.1 = 0 → D t₀.1 = 0) := by
    intro t₀; obtain ⟨c, d, ht₀cd, hγcd⟩ := hγ_open t₀.1 t₀.2
    obtain ⟨ε, hε, hIcc_cd, hIcc_base, A, hA, hAeq⟩ :=
      exists_local_christoffel_chart_ball cov hcov hγcd ht₀cd
    let α := t₀.1 - ε; let β := t₀.1 + ε
    have hsub_base : ∀ t ∈ Ioo α β,
        γ t ∈ (trivializationAt E (TangentSpace I) (γ t₀.1)).baseSet :=
      fun t ht ↦ hIcc_base t (Ioo_subset_Icc_self ht)
    have hs_conn : IsPreconnected (s ∩ Ioo α β) :=
      (hconn.ordConnected.inter Set.ordConnected_Ioo).isPreconnected
    have hγ_mdiff : ∀ t ∈ s ∩ Ioo α β, MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t :=
      fun t ht ↦ (hγ t ht.1).mdifferentiableWithinAt (by simp)
    have hγ_chart : ∀ t ∈ s ∩ Ioo α β, DifferentiableAt ℝ (extChartAt I (γ t₀.1) ∘ γ) t :=
      fun t ht ↦ by
        have hxsrc : γ t ∈ (chartAt H (γ t₀.1)).source := by
          simpa only [TangentBundle.trivializationAt_baseSet] using hsub_base t ht.2
        have hγt := (hγcd.mono fun _ hr ↦ hIcc_cd (Ioo_subset_Icc_self hr)).contMDiffAt
          (isOpen_Ioo.mem_nhds ht.2)
        exact ((contMDiffAt_extChartAt' hxsrc).comp t hγt).contDiffAt.differentiableAt (by simp)
    have hDx : ∀ t ∈ s ∩ Ioo α β,
        DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ D (γ t₀.1)) s t := fun t ht ↦ by
      have hxsrc : γ t ∈ (extChartAt I (γ t₀.1)).source := by
        simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using
          hsub_base t ht.2
      let : IsManifold I (1 + 1) M := IsManifold.of_le (m := 1 + 1) (n := ∞) (by simp)
      have htc := (contMDiffAt_tangentCoordChange (I := I) (n := 1) (x := γ t) (y := γ t₀.1)
        hxsrc).mdifferentiableAt one_ne_zero
      exact ((htc.comp_mdifferentiableWithinAt t (hγ_mdiff t ht)).differentiableWithinAt.clm_apply
        (hD t ht.1)).congr_of_eventuallyEq
        (sectionCoord_eventuallyEq_coordChange γ D (hγ_mdiff t ht).continuousWithinAt
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)) (hsub_base t ht.2))
        (sectionCoord_coordChange γ D
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)) (hsub_base t ht.2))
    refine ⟨ε, hε, fun t ht ↦ ⟨fun h0 ↦ ?_, fun ht0 ↦ ?_⟩⟩
    · exact sectionCoord_eq_const_of_alongCurveWithin_eq_zero_local cov hA.continuous
        (fun r hr ↦ (hAeq r (Ioo_subset_Icc_self hr)).self_of_nhds) hsub_base hs_conn hγ_mdiff
        (fun r hr ↦ hD r hr.1) (fun r hr ↦ hD₀ r hr.1) hγ_chart hDx
        ⟨t₀.2, by linarith, by linarith⟩ ⟨t.2, ht⟩ h0
    · exact sectionCoord_eq_const_of_alongCurveWithin_eq_zero_local cov hA.continuous
        (fun r hr ↦ (hAeq r (Ioo_subset_Icc_self hr)).self_of_nhds) hsub_base hs_conn hγ_mdiff
        (fun r hr ↦ hD r hr.1) (fun r hr ↦ hD₀ r hr.1) hγ_chart hDx
        ⟨t.2, ht⟩ ⟨t₀.2, by linarith, by linarith⟩ ht0
  have hK_clopen : IsClopen K := ⟨by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro t₀ ht₀
    obtain ⟨ε, hε, hloc⟩ := hlocal t₀
    rw [Metric.mem_nhds_iff]; refine ⟨ε, hε, fun t ht htK ↦ ht₀ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ht
    exact (hloc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2 htK, by
    rw [isOpen_iff_mem_nhds]; intro t₀ ht₀
    obtain ⟨ε, hε, hloc⟩ := hlocal t₀
    rw [Metric.mem_nhds_iff]; refine ⟨ε, hε, fun t ht ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ht
    exact (hloc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 ht₀⟩
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hconn
  have hKu := hK_clopen.eq_univ ⟨⟨a, ha⟩, sub_eq_zero.mpr hinit⟩
  intro t ht; exact show ⟨t, ht⟩ ∈ K from hKu ▸ mem_univ _

/-- **Unrestricted uniqueness of parallel fields for arbitrary smooth connections.** -/
theorem eq_of_alongCurve_eq_zero_of_contMDiff
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {V W : ∀ r, TangentSpace I (γ r)}
    (hV : ∀ t : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (hW : ∀ t : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t)
    (hV₀ : ∀ t : ℝ, alongCurve cov γ V t = 0) (hW₀ : ∀ t : ℝ, alongCurve cov γ W t = 0)
    {a : ℝ} (hinit : V a = W a) (b : ℝ) : V b = W b :=
  eq_of_alongCurveWithin_eq_zero_of_contMDiff cov hcov isPreconnected_univ hγ.contMDiffOn
    (fun t _ ↦ ⟨t - 1, t + 1, ⟨by linarith, by linarith⟩, hγ.contMDiffOn⟩)
    (fun t _ ↦ (hV t).differentiableWithinAt) (fun t _ ↦ (hW t).differentiableWithinAt)
    (fun t _ ↦ by simpa only [alongCurveWithin_univ] using hV₀ t)
    (fun t _ ↦ by simpa only [alongCurveWithin_univ] using hW₀ t)
    (mem_univ a) (mem_univ b) hinit

section GlobalExistenceHelpers

variable (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

private theorem exists_local_parallelLinearMap_of_contMDiff
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (r : ℝ) :
    ∃ ε > 0, ∃ P : ∀ t, TangentSpace I (γ r) →ₗ[ℝ] TangentSpace I (γ t),
      (∀ v, P r v = v) ∧ (∀ t ∈ Ioo (r - ε) (r + ε), Function.Surjective (P t)) ∧
      (∀ v, ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (P t v)) (Ioo (r - ε) (r + ε))) ∧
      ∀ v, ∀ t ∈ Ioo (r - ε) (r + ε), alongCurve cov γ (P · v) t = 0 := by
  let x := γ r; let e := trivializationAt E (TangentSpace I) x
  have hx_mem : γ r ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  obtain ⟨ε, hε, -, hIcc_base, A, hA, hAeq⟩ := exists_local_christoffel_chart_ball cov hcov
    (c := r - 1) (d := r + 1) hγ.contMDiffOn ⟨by linarith, by linarith⟩
  let Φ : ℝ → E →L[ℝ] E := fun t ↦ TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeries (-A) r
  have hΦ_smooth : ContDiff ℝ ∞ Φ := contDiff_infty.2 fun n ↦
    ((TauCeti.contDiff_dysonSeriesLeft (n := n) (hA.of_le (by simp))).clm_comp
      contDiff_const).of_le (by exact_mod_cast Nat.le_succ n)
  have hΦ_deriv (t : ℝ) (w : E) : HasDerivAt (fun s ↦ Φ s w) (A t (Φ t w)) t := by
    have hd := (TauCeti.hasDerivAt_dysonSeriesLeft hA.continuous t).mul_const
      (TauCeti.dysonSeries (-A) r)
    simpa only [Φ, mul_assoc, mul_apply_eq_comp, add_zero, map_zero] using
      hd.clm_apply (hasDerivAt_const t w)
  let P : ∀ t : ℝ, TangentSpace I x →ₗ[ℝ] TangentSpace I (γ t) := fun t ↦
    (e.symmL ℝ (γ t)).toLinearMap.comp
      ((Φ t).toLinearMap.comp (e.continuousLinearMapAt ℝ x).toLinearMap)
  have hP_smooth (v : TangentSpace I x) :
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (P t v)) (Ioo (r - ε) (r + ε)) := fun t ht ↦ by
    apply (contDiffWithinAt_sectionCoord_iff γ (P · v) (hγ t).contMDiffWithinAt
      (hIcc_base t (Ioo_subset_Icc_self ht))).1
    have heq : sectionCoord ℝ (F := E) γ (P · v) x =ᶠ[𝓝[Ioo (r - ε) (r + ε)] t]
        fun s ↦ Φ s (e.continuousLinearMapAt ℝ x v) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)] with s hs
      rw [sectionCoord_apply]
      change e.continuousLinearMapAt ℝ (γ s)
        (e.symmL ℝ (γ s) (Φ s (e.continuousLinearMapAt ℝ x v))) = _
      rw [e.continuousLinearMapAt_symmL (hIcc_base s (Ioo_subset_Icc_self hs))]
    exact ((hΦ_smooth.contDiffAt.clm_apply contDiffAt_const).contDiffWithinAt).congr_of_eventuallyEq
      heq (heq.self_of_nhdsWithin ht)
  refine ⟨ε, hε, P, fun v ↦ ?_, fun t ht y ↦ ?_, hP_smooth, fun v t ht ↦ ?_⟩
  · change e.symmL ℝ x (Φ r (e.continuousLinearMapAt ℝ x v)) = v
    dsimp only [Φ]
    rw [TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA.continuous r, one_apply_eq_self,
      e.symmL_continuousLinearMapAt hx_mem]
  · obtain ⟨u, hu⟩ := (TauCeti.isUnit_dysonSeriesLeft hA.continuous t).mul
      ⟨⟨_, _, TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA.continuous r,
        TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA.continuous r⟩, rfl⟩
    let w := (u.inv : E →L[ℝ] E) (e.continuousLinearMapAt ℝ (γ t) y)
    refine ⟨e.symmL ℝ x w, ?_⟩
    change e.symmL ℝ (γ t) (Φ t (e.continuousLinearMapAt ℝ x (e.symmL ℝ x w))) = y
    rw [e.continuousLinearMapAt_symmL hx_mem]
    have hΦw : Φ t w = e.continuousLinearMapAt ℝ (γ t) y := by
      dsimp only [Φ]; rw [← hu]; change (u.val * u.inv) (e.continuousLinearMapAt ℝ (γ t) y) = _
      rw [u.val_inv, one_apply_eq_self]
    rw [hΦw, e.symmL_continuousLinearMapAt (hIcc_base t (Ioo_subset_Icc_self ht))]
  · have ht_Icc := Ioo_subset_Icc_self ht
    let w₀ := e.continuousLinearMapAt ℝ x v
    have hsec_eq : sectionCoord ℝ (F := E) γ (P · v) x =ᶠ[𝓝 t] fun s ↦ Φ s w₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [sectionCoord_apply]
      change e.continuousLinearMapAt ℝ (γ s) (e.symmL ℝ (γ s) (Φ s w₀)) = Φ s w₀
      rw [e.continuousLinearMapAt_symmL (hIcc_base s (Ioo_subset_Icc_self hs))]
    have hsymm := symmL_alongCurveInChartWithin (s := univ) cov γ (P · v) (hIcc_base t ht_Icc)
      ((hγ t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (diffAt_sectionCoord_open (P · v) isOpen_Ioo (hP_smooth v) ht).differentiableWithinAt
    rw [alongCurveWithin_univ] at hsymm
    rw [← hsymm, show alongCurveInChartWithin cov γ (P · v) univ x t = 0 by
      rw [alongCurveInChartWithin_apply, derivWithin_univ, derivWithin_univ,
        hsec_eq.deriv_eq, (hΦ_deriv t w₀).deriv, (hAeq t ht_Icc).self_of_nhds,
        christoffelEndo_apply, hsec_eq.self_of_nhds]; exact neg_add_cancel _, map_zero]

private theorem glue_parallelSection_Ioo_of_contMDiff
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {α β α' β' y : ℝ}
    (hy₁ : y ∈ Ioo α β) (hy₂ : y ∈ Ioo α' β') {V₁ V₂ : ∀ t, TangentSpace I (γ t)}
    (hV₁_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (V₁ t)) (Ioo α β))
    (hV₁_par : ∀ t ∈ Ioo α β, alongCurve cov γ V₁ t = 0) (hV₂_y : V₂ y = V₁ y)
    (hV₂_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (V₂ t)) (Ioo α' β'))
    (hV₂_par : ∀ t ∈ Ioo α' β', alongCurve cov γ V₂ t = 0) :
    ∃ V : ∀ t, TangentSpace I (γ t), EqOn V V₁ (Ioo α β) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Ioo α (max β β')) ∧
      ∀ t ∈ Ioo α (max β β'), alongCurve cov γ V t = 0 := by
  set L := max α α'
  have hover_eq : Ioo α β ∩ Ioo α' β' = Ioo L (min β β') := Ioo_inter_Ioo
  have heq_over : EqOn V₁ V₂ (Ioo L (min β β')) := fun t ht ↦
    eq_of_alongCurveWithin_eq_zero_of_contMDiff cov hcov isPreconnected_Ioo hγ.contMDiffOn
      (fun r _ ↦ ⟨r - 1, r + 1, ⟨by linarith, by linarith⟩, hγ.contMDiffOn⟩)
      (fun _ hr ↦ (diffAt_sectionCoord_open V₁ isOpen_Ioo hV₁_smooth
        (hover_eq ▸ hr).1).differentiableWithinAt)
      (fun _ hr ↦ (diffAt_sectionCoord_open V₂ isOpen_Ioo hV₂_smooth
        (hover_eq ▸ hr).2).differentiableWithinAt)
      (fun _ hr ↦ alongCurveWithin_open cov V₁ isOpen_Ioo
        (fun s hs ↦ hV₁_par s (hover_eq ▸ hs).1) hr)
      (fun _ hr ↦ alongCurveWithin_open cov V₂ isOpen_Ioo
        (fun s hs ↦ hV₂_par s (hover_eq ▸ hs).2) hr)
      ⟨max_lt hy₁.1 hy₂.1, lt_min hy₁.2 hy₂.2⟩ ht hV₂_y.symm
  rcases le_or_gt β' β with hβ'β | hββ'
  · exact ⟨V₁, eqOn_refl _ _, by rwa [max_eq_left hβ'β], by rwa [max_eq_left hβ'β]⟩
  · classical
    let V : ∀ t, TangentSpace I (γ t) := fun t ↦ if t < β then V₁ t else V₂ t
    have hV_eq₁ : EqOn V V₁ (Ioo α β) := fun _ ht ↦ ite_eq_left ht.2
    have hV_eq₂ : EqOn V V₂ (Ioo L β') := fun _ ht ↦ by
      dsimp only [V]; split_ifs with hlt
      · exact heq_over ⟨ht.1, lt_min hlt ht.2⟩
      · rfl
    have hunion : Ioo α (max β β') = Ioo α β ∪ Ioo L β' := by
      rw [max_eq_right hββ'.le]; ext t; simp only [mem_Ioo, mem_union, L]
      exact ⟨fun ⟨h1, h2⟩ ↦ if htb : t < β then Or.inl ⟨h1, htb⟩
          else Or.inr ⟨max_lt h1 (by linarith [hy₁.2, hy₂.1]), h2⟩,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hββ'⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨(le_max_left _ _).trans_lt h1, h2⟩)⟩
    refine ⟨V, hV_eq₁, fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;>
      rw [hunion] at ht <;> rcases ht with h1 | h2
    · exact (((hV₁_smooth t h1).contMDiffAt (isOpen_Ioo.mem_nhds h1)).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds h1)
          fun s hs ↦ congrArg (TotalSpace.mk' E (γ s)) (hV_eq₁ hs))).contMDiffWithinAt
    · have h2' : t ∈ Ioo α' β' := ⟨(le_max_right _ _).trans_lt h2.1, h2.2⟩
      exact (((hV₂_smooth t h2').contMDiffAt (isOpen_Ioo.mem_nhds h2')).congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds h2)
          fun s hs ↦ congrArg (TotalSpace.mk' E (γ s)) (hV_eq₂ hs))).contMDiffWithinAt
    · rw [alongCurve_congr _ _ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds h1) hV_eq₁)]
      exact hV₁_par t h1
    · rw [alongCurve_congr _ _ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds h2) hV_eq₂)]
      exact hV₂_par t ⟨(le_max_right _ _).trans_lt h2.1, h2.2⟩

private theorem exists_parallelSection_openNhds_of_contMDiff
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {a b : ℝ} (hab : a ≤ b)
    (v : TangentSpace I (γ a)) :
    ∃ α β : ℝ, α < a ∧ b < β ∧ ∃ V : ∀ t, TangentSpace I (γ t), V a = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Ioo α β) ∧
      ∀ t ∈ Ioo α β, alongCurve cov γ V t = 0 := by
  let S : Set ℝ := {y ∈ Icc a b | ∃ α β : ℝ, α < a ∧ y < β ∧ ∃ V : ∀ t, TangentSpace I (γ t),
    V a = v ∧ ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Ioo α β) ∧
    ∀ t ∈ Ioo α β, alongCurve cov γ V t = 0}
  obtain ⟨ε₀, hε₀, P₀, hP₀_a, -, hP₀_smooth, hP₀_par⟩ :=
    exists_local_parallelLinearMap_of_contMDiff cov hcov hγ a
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, a - ε₀, a + ε₀, by linarith, by linarith,
    (P₀ · v), hP₀_a v, hP₀_smooth v, hP₀_par v⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hy ↦ hy.1.2⟩
  set y₀ := sSup S; have ha_le_y₀ : a ≤ y₀ := le_csSup hS_bdd haS
  have hy₀_le_b : y₀ ≤ b := csSup_le ⟨a, haS⟩ fun _ hy ↦ hy.1.2
  obtain ⟨ε₁, hε₁, P₁, -, hP₁_surj, hP₁_smooth, hP₁_par⟩ :=
    exists_local_parallelLinearMap_of_contMDiff cov hcov hγ y₀
  obtain ⟨y, hyS, hy_gt⟩ := (lt_csSup_iff hS_bdd ⟨a, haS⟩).mp (by linarith : y₀ - ε₁ / 2 < y₀)
  have hy_le_y₀ : y ≤ y₀ := le_csSup hS_bdd hyS
  obtain ⟨hy_Icc, α, β, hα_lt_a, hy_lt_β, V₁, hV₁_a, hV₁_smooth, hV₁_par⟩ := hyS
  have hy_in_1 : y ∈ Ioo α β := ⟨hα_lt_a.trans_le hy_Icc.1, hy_lt_β⟩
  have hy_in_2 : y ∈ Ioo (y₀ - ε₁) (y₀ + ε₁) := ⟨by linarith, by linarith⟩
  obtain ⟨w₀, hw₀⟩ := hP₁_surj y hy_in_2 (V₁ y)
  obtain ⟨V, hV_eq₁, hV_smooth, hV_par⟩ := glue_parallelSection_Ioo_of_contMDiff cov hcov hγ
    hy_in_1 hy_in_2 hV₁_smooth hV₁_par hw₀ (hP₁_smooth w₀) (hP₁_par w₀)
  have hV_a : V a = v := (hV_eq₁ ⟨hα_lt_a, hy_Icc.1.trans_lt hy_lt_β⟩).trans hV₁_a
  have hy₀_eq_b : y₀ = b := by
    by_contra hne
    have hy'_gt : y₀ < min b (y₀ + ε₁ / 2) := lt_min (lt_of_le_of_ne hy₀_le_b hne) (by linarith)
    exact not_le_of_gt hy'_gt <| le_csSup hS_bdd
      ⟨⟨ha_le_y₀.trans hy'_gt.le, min_le_left _ _⟩, α, max β (y₀ + ε₁), hα_lt_a,
        (min_le_right _ _).trans_lt
          ((by linarith : y₀ + ε₁ / 2 < y₀ + ε₁).trans_le (le_max_right _ _)),
        V, hV_a, hV_smooth, hV_par⟩
  exact ⟨α, max β (y₀ + ε₁), hα_lt_a,
    by rw [← hy₀_eq_b]; exact (by linarith : y₀ < y₀ + ε₁).trans_le (le_max_right _ _),
    V, hV_a, hV_smooth, hV_par⟩

end GlobalExistenceHelpers

/-- **Existence of global smooth parallel sections along an arbitrary `C^∞` curve** `γ : ℝ → M`. -/
theorem exists_parallelSection_univ_of_contMDiff
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t₀ : ℝ) (v₀ : TangentSpace I (γ t₀)) :
    ∃ V : ∀ t, TangentSpace I (γ t), V t₀ = v₀ ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) ∧
      ∀ t : ℝ, alongCurve cov γ V t = 0 := by
  classical
  have hex_R : ∀ R : ℝ, 0 < R → ∃ W : ∀ t, TangentSpace I (γ t), W t₀ = v₀ ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Ioo (t₀ - R) (t₀ + R)) ∧
      ∀ t ∈ Ioo (t₀ - R) (t₀ + R), alongCurve cov γ W t = 0 := fun R hR ↦ by
    let φ : ℝ → ℝ := fun t ↦ 2 * t₀ - t; let γrev : ℝ → M := fun s ↦ γ (φ s)
    have hφ_cd : ContDiff ℝ ∞ φ := (contDiff_const (c := 2 * t₀)).sub contDiff_id
    have hγrev : ContMDiff 𝓘(ℝ, ℝ) I ∞ γrev := hγ.comp hφ_cd.contMDiff
    have hrev_t₀ : γrev t₀ = γ t₀ := by simp [γrev, φ]; ring_nf
    obtain ⟨α₁, β₁, hα₁, hβ₁, Wrev, hWrev_a, hWrev_smooth, hWrev_par⟩ :=
      exists_parallelSection_openNhds_of_contMDiff cov hcov hγrev (by linarith : t₀ ≤ t₀ + R + 1)
        (tangentSpaceCast I (γ t₀) (γrev t₀) v₀)
    let Wl : ∀ t, TangentSpace I (γ t) := fun t ↦ tangentSpaceCast I (γrev (φ t)) (γ t) (Wrev (φ t))
    have hφ_eq (t : ℝ) : γrev (φ t) = γ t := by simp [γrev, φ]
    have hφ_maps : Set.MapsTo φ (Ioo (t₀ - R - 1) (t₀ + (t₀ - α₁))) (Ioo α₁ β₁) := fun _ ht ↦
      ⟨by dsimp [φ]; linarith [ht.2], by dsimp [φ]; linarith [ht.1, hβ₁]⟩
    have hWl_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (Wl t)) (Ioo (t₀ - R - 1) (t₀ + (t₀ - α₁))) :=
      (hWrev_smooth.comp hφ_cd.contMDiff.contMDiffOn hφ_maps).congr fun t _ ↦
        TotalSpace.ext (hφ_eq t).symm (TauCeti.heq_tangentSpaceCast (hφ_eq t) (Wrev (φ t)))
    have hWl_t₀ : Wl t₀ = v₀ := eq_of_heq ((TauCeti.heq_tangentSpaceCast (hφ_eq t₀)
      (Wrev (φ t₀))).trans ((by rw [show φ t₀ = t₀ by simp [φ]; ring] : HEq (Wrev (φ t₀))
        (Wrev t₀)).trans ((heq_of_eq hWrev_a).trans
        (TauCeti.heq_tangentSpaceCast hrev_t₀.symm v₀))))
    have hWl_par : ∀ t ∈ Ioo (t₀ - R - 1) (t₀ + (t₀ - α₁)), alongCurve cov γ Wl t = 0 :=
      fun t ht ↦ by
        have hcomp := alongCurve_comp cov γrev Wrev φ
          (hφ_cd.contDiffAt.differentiableAt (by simp))
          (((contMDiffAt_extChartAt' (mem_chart_source H (γrev (φ t)))).comp (φ t)
            hγrev.contMDiffAt).contDiffAt.differentiableAt (by simp))
          (diffAt_sectionCoord_open Wrev isOpen_Ioo hWrev_smooth (hφ_maps ht))
        rw [hWrev_par (φ t) (hφ_maps ht), smul_zero] at hcomp
        have hnh := isOpen_Ioo.mem_nhds ht
        rw [← alongCurveWithin_univ, ← alongCurveWithin_inter cov (γrev ∘ φ)
          (fun r ↦ Wrev (φ r)) hnh, univ_inter] at hcomp
        rw [← alongCurveWithin_univ, ← alongCurveWithin_inter cov γ Wl hnh, univ_inter]
        exact alongCurveWithin_tangentSpaceCast_eq_zero cov (fun s _ ↦ hφ_eq s) ht hcomp
    obtain ⟨α₂, β₂, hα₂, hβ₂, Wr, hWr_t₀, hWr_smooth, hWr_par⟩ :=
      exists_parallelSection_openNhds_of_contMDiff cov hcov hγ (by linarith : t₀ ≤ t₀ + R) v₀
    obtain ⟨W, hW_eq₁, hW_smooth, hW_par⟩ := glue_parallelSection_Ioo_of_contMDiff cov hcov hγ
      ⟨by linarith, by linarith⟩ ⟨hα₂, by linarith⟩ hWl_smooth hWl_par
      (hWr_t₀.trans hWl_t₀.symm) hWr_smooth hWr_par
    have hsub_oo : Ioo (t₀ - R) (t₀ + R) ⊆ Ioo (t₀ - R - 1) (max (t₀ + (t₀ - α₁)) β₂) := fun _ ht ↦
      ⟨by linarith [ht.1], ht.2.trans_le (le_trans hβ₂.le (le_max_right _ _))⟩
    exact ⟨W, (hW_eq₁ ⟨by linarith, by linarith⟩).trans hWl_t₀, hW_smooth.mono hsub_oo,
      fun t ht ↦ hW_par t (hsub_oo ht)⟩
  let radius (t : ℝ) : ℝ := |t - t₀| + 1
  have hrad_pos (t : ℝ) : 0 < radius t := by positivity
  let V : ∀ t, TangentSpace I (γ t) := fun t ↦ (hex_R (radius t) (hrad_pos t)).choose t
  have hV_eq_on : ∀ (R : ℝ) (hR : 0 < R) {s : ℝ}, s ∈ Ioo (t₀ - R) (t₀ + R) →
      V s = (hex_R R hR).choose s := fun R hR {s} hs ↦ by
    set Rm := min (radius s) R
    have hsub₁ : Ioo (t₀ - Rm) (t₀ + Rm) ⊆ Ioo (t₀ - radius s) (t₀ + radius s) := fun _ hu ↦
      ⟨by linarith [hu.1, min_le_left (radius s) R], by linarith [hu.2, min_le_left (radius s) R]⟩
    have hsub₂ : Ioo (t₀ - Rm) (t₀ + Rm) ⊆ Ioo (t₀ - R) (t₀ + R) := fun _ hu ↦
      ⟨by linarith [hu.1, min_le_right (radius s) R], by linarith [hu.2, min_le_right (radius s) R]⟩
    have hs_rad : |s - t₀| < radius s := lt_add_one _; rw [abs_lt] at hs_rad
    have hs_mem : s ∈ Ioo (t₀ - Rm) (t₀ + Rm) := by
      rcases le_total (radius s) R with hle | hle
      · rw [show Rm = radius s from min_eq_left hle]; exact ⟨by linarith, by linarith⟩
      · rw [show Rm = R from min_eq_right hle]; exact hs
    have hW₁ := (hex_R (radius s) (hrad_pos s)).choose_spec
    have hW₂ := (hex_R R hR).choose_spec
    exact eq_of_alongCurveWithin_eq_zero_of_contMDiff cov hcov isPreconnected_Ioo hγ.contMDiffOn
      (fun t _ ↦ ⟨t - 1, t + 1, ⟨by linarith, by linarith⟩, hγ.contMDiffOn⟩)
      (fun _ hu ↦ (diffAt_sectionCoord_open _ isOpen_Ioo hW₁.2.1 (hsub₁ hu)).differentiableWithinAt)
      (fun _ hu ↦ (diffAt_sectionCoord_open _ isOpen_Ioo hW₂.2.1 (hsub₂ hu)).differentiableWithinAt)
      (fun _ hu ↦ alongCurveWithin_open cov _ isOpen_Ioo (fun r hr ↦ hW₁.2.2 r (hsub₁ hr)) hu)
      (fun _ hu ↦ alongCurveWithin_open cov _ isOpen_Ioo (fun r hr ↦ hW₂.2.2 r (hsub₂ hr)) hu)
      ⟨by linarith [lt_min (hrad_pos s) hR], by linarith [lt_min (hrad_pos s) hR]⟩ hs_mem
      (hW₁.1.trans hW₂.1.symm)
  have ht_mem (t : ℝ) : t ∈ Ioo (t₀ - radius t) (t₀ + radius t) := by
    have habs : |t - t₀| < radius t := lt_add_one _
    rw [abs_lt] at habs; exact ⟨by linarith, by linarith⟩
  refine ⟨V, (hV_eq_on 1 zero_lt_one ⟨by linarith, by linarith⟩).trans
      (hex_R 1 zero_lt_one).choose_spec.1, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact (((hex_R (radius t) (hrad_pos t)).choose_spec.2.1 t (ht_mem t)).contMDiffAt
      (isOpen_Ioo.mem_nhds (ht_mem t))).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds (ht_mem t))
        fun s hs ↦ congrArg (TotalSpace.mk' E (γ s)) (hV_eq_on _ (hrad_pos t) hs))
  · rw [alongCurve_congr _ _ _ (Filter.Eventually.mono (isOpen_Ioo.mem_nhds (ht_mem t))
      fun s hs ↦ hV_eq_on _ (hrad_pos t) hs)]
    exact (hex_R (radius t) (hrad_pos t)).choose_spec.2.2 t (ht_mem t)

section ParallelTransportAPI

variable (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
    (trivializationAt E (TangentSpace I) x).baseSet)
  {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
include cov hcov hγ

/-- Canonical global smooth parallel section along an arbitrary `C^∞` curve `γ : ℝ → M`. -/
@[expose] def curveParallelSection (t₀ : ℝ) (v₀ : TangentSpace I (γ t₀)) (t : ℝ) :
    TangentSpace I (γ t) := (exists_parallelSection_univ_of_contMDiff cov hcov hγ t₀ v₀).choose t

/-- Unfolding identity for `curveParallelSection`. -/
theorem curveParallelSection_def (t₀ : ℝ) (v₀ : TangentSpace I (γ t₀)) (t : ℝ) :
    curveParallelSection cov hcov hγ t₀ v₀ t =
      (exists_parallelSection_univ_of_contMDiff cov hcov hγ t₀ v₀).choose t := rfl

/-- At `t₀`, `curveParallelSection` equals `v₀`. -/
@[simp, grind =] theorem curveParallelSection_apply_self (t₀ : ℝ) (v₀ : TangentSpace I (γ t₀)) :
    curveParallelSection cov hcov hγ t₀ v₀ t₀ = v₀ :=
  (exists_parallelSection_univ_of_contMDiff cov hcov hγ t₀ v₀).choose_spec.1

/-- `curveParallelSection` lifts to a `C^∞` curve in `TM`. -/
theorem contMDiff_curveParallelSection (t₀ : ℝ) (v₀ : TangentSpace I (γ t₀)) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveParallelSection cov hcov hγ t₀ v₀ t)) :=
  (exists_parallelSection_univ_of_contMDiff cov hcov hγ t₀ v₀).choose_spec.2.1

/-- `curveParallelSection` is parallel along `γ`. -/
theorem alongCurve_curveParallelSection (t₀ : ℝ) (v₀ : TangentSpace I (γ t₀)) (t : ℝ) :
    alongCurve cov γ (curveParallelSection cov hcov hγ t₀ v₀) t = 0 :=
  (exists_parallelSection_univ_of_contMDiff cov hcov hγ t₀ v₀).choose_spec.2.2 t

/-- **Uniqueness of `curveParallelSection`**. -/
theorem eq_curveParallelSection_of_alongCurve_eq_zero {t₀ : ℝ} {v₀ : TangentSpace I (γ t₀)}
    {W : ∀ t, TangentSpace I (γ t)}
    (hW_coord : ∀ t : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t)
    (hW_par : ∀ t : ℝ, alongCurve cov γ W t = 0) (hW_init : W t₀ = v₀) (t : ℝ) :
    W t = curveParallelSection cov hcov hγ t₀ v₀ t :=
  eq_of_alongCurve_eq_zero_of_contMDiff cov hcov hγ hW_coord
    (fun s ↦ diffAt_sectionCoord_open _ isOpen_univ
      (contMDiff_curveParallelSection cov hcov hγ t₀ v₀).contMDiffOn (mem_univ s))
    hW_par (alongCurve_curveParallelSection cov hcov hγ t₀ v₀)
    (hW_init.trans (curveParallelSection_apply_self cov hcov hγ t₀ v₀).symm) t

/-- Cocycle identity for `curveParallelSection`. -/
theorem curveParallelSection_trans (a b t₀ : ℝ) (v : TangentSpace I (γ a)) :
    curveParallelSection cov hcov hγ b (curveParallelSection cov hcov hγ a v b) t₀ =
      curveParallelSection cov hcov hγ a v t₀ :=
  (eq_curveParallelSection_of_alongCurve_eq_zero cov hcov hγ
    (fun s ↦ diffAt_sectionCoord_open _ isOpen_univ
      (contMDiff_curveParallelSection cov hcov hγ a v).contMDiffOn (mem_univ s))
    (alongCurve_curveParallelSection cov hcov hγ a v) rfl t₀).symm

/-- Additivity of `curveParallelSection` in `v₀`. -/
theorem curveParallelSection_add (t₀ : ℝ) (v w : TangentSpace I (γ t₀)) (t : ℝ) :
    curveParallelSection cov hcov hγ t₀ (v + w) t =
      curveParallelSection cov hcov hγ t₀ v t + curveParallelSection cov hcov hγ t₀ w t := by
  have hcoord (u : TangentSpace I (γ t₀)) (s : ℝ) := diffAt_sectionCoord_open _ isOpen_univ
    (contMDiff_curveParallelSection cov hcov hγ t₀ u).contMDiffOn (mem_univ s)
  exact (eq_curveParallelSection_of_alongCurve_eq_zero cov hcov hγ
    (fun s ↦ by rw [sectionCoord_fun_add]; exact (hcoord v s).add (hcoord w s))
    (fun s ↦ by rw [alongCurve_add _ γ _ _ (hcoord v s) (hcoord w s),
      alongCurve_curveParallelSection, alongCurve_curveParallelSection, add_zero])
    (by rw [curveParallelSection_apply_self, curveParallelSection_apply_self]) t).symm

/-- Scalar homogeneity of `curveParallelSection` in `v₀`. -/
theorem curveParallelSection_smul (t₀ : ℝ) (c : ℝ) (v : TangentSpace I (γ t₀)) (t : ℝ) :
    curveParallelSection cov hcov hγ t₀ (c • v) t =
      c • curveParallelSection cov hcov hγ t₀ v t := by
  have hcoord (s : ℝ) := diffAt_sectionCoord_open _ isOpen_univ
    (contMDiff_curveParallelSection cov hcov hγ t₀ v).contMDiffOn (mem_univ s)
  exact (eq_curveParallelSection_of_alongCurve_eq_zero cov hcov hγ
    (fun s ↦ by rw [sectionCoord_fun_smul γ _ (fun _ ↦ c) (γ s)]
                exact (differentiableAt_const c).smul (hcoord s))
    (fun s ↦ by rw [alongCurve_const_smul, alongCurve_curveParallelSection, smul_zero])
    (by rw [curveParallelSection_apply_self]) t).symm

/-- **Parallel transport linear equivalence along an arbitrary `C^∞` curve**. -/
@[expose] def curveParallelTransport (a b : ℝ) :
    TangentSpace I (γ a) ≃ₗ[ℝ] TangentSpace I (γ b) where
  toFun v := curveParallelSection cov hcov hγ a v b
  map_add' v w := curveParallelSection_add cov hcov hγ a v w b
  map_smul' c v := curveParallelSection_smul cov hcov hγ a c v b
  invFun w := curveParallelSection cov hcov hγ b w a
  left_inv v := (curveParallelSection_trans cov hcov hγ a b a v).trans
    (curveParallelSection_apply_self cov hcov hγ a v)
  right_inv w := (curveParallelSection_trans cov hcov hγ b a b w).trans
    (curveParallelSection_apply_self cov hcov hγ b w)

/-- Unfolding identity for `curveParallelTransport`. -/
theorem curveParallelTransport_def (a b : ℝ) (v : TangentSpace I (γ a)) :
    curveParallelTransport cov hcov hγ a b v = curveParallelSection cov hcov hγ a v b := rfl

/-- `curveParallelTransport` from `a` to `a` is the identity. -/
@[simp, grind =] theorem curveParallelTransport_refl (a : ℝ) :
    curveParallelTransport cov hcov hγ a a = LinearEquiv.refl ℝ (TangentSpace I (γ a)) := by
  ext v; simp [curveParallelTransport_def]

/-- **Cocycle law** for `curveParallelTransport`. -/
theorem curveParallelTransport_trans_apply (a b c : ℝ) (v : TangentSpace I (γ a)) :
    curveParallelTransport cov hcov hγ b c (curveParallelTransport cov hcov hγ a b v) =
      curveParallelTransport cov hcov hγ a c v := curveParallelSection_trans cov hcov hγ a b c v

/-- Composition form of the cocycle law. -/
theorem curveParallelTransport_trans (a b c : ℝ) :
    (curveParallelTransport cov hcov hγ a b).trans (curveParallelTransport cov hcov hγ b c) =
      curveParallelTransport cov hcov hγ a c := by
  ext v; exact curveParallelTransport_trans_apply cov hcov hγ a b c v

/-- Inverse of `curveParallelTransport cov hcov hγ a b`. -/
@[simp, grind =] theorem curveParallelTransport_symm (a b : ℝ) :
    (curveParallelTransport cov hcov hγ a b).symm = curveParallelTransport cov hcov hγ b a := by
  ext w; rfl

end ParallelTransportAPI

section MetricCompatibility

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Metric-compatible `curveParallelSection` preserves inner products. -/
theorem IsMetricCompatible.inner_curveParallelSection
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hmetric : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t₀ : ℝ)
    (v w : TangentSpace I (γ t₀)) (t : ℝ) :
    ⟪curveParallelSection cov hcov hγ t₀ v t, curveParallelSection cov hcov hγ t₀ w t⟫_ℝ =
      ⟪v, w⟫_ℝ := by
  have hcoord (u : TangentSpace I (γ t₀)) (s : ℝ) (_ : s ∈ univ) :=
    (diffAt_sectionCoord_open _ isOpen_univ
      (contMDiff_curveParallelSection cov hcov hγ t₀ u).contMDiffOn
      (mem_univ s)).differentiableWithinAt (s := univ)
  simpa only [curveParallelSection_apply_self] using
    hmetric.inner_eq_of_alongCurveWithin_eq_zero isPreconnected_univ
      (fun s _ ↦ (hγ s).mdifferentiableWithinAt (by simp)) (hcoord v) (hcoord w)
      (fun s _ ↦ by simpa only [alongCurveWithin_univ] using
        alongCurve_curveParallelSection cov hcov hγ t₀ v s)
      (fun s _ ↦ by simpa only [alongCurveWithin_univ] using
        alongCurve_curveParallelSection cov hcov hγ t₀ w s)
      (mem_univ t) (mem_univ t₀)

/-- **Metric-compatible parallel transport as a linear isometry equivalence**. -/
@[expose] def IsMetricCompatible.curveParallelTransportIsometry
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hmetric : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) :
    TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ b) where
  toLinearEquiv := curveParallelTransport cov hcov hγ a b
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simpa only [real_inner_self_eq_norm_sq, curveParallelTransport_def] using
      hmetric.inner_curveParallelSection hcov hγ a v v b

/-- Coercion of `curveParallelTransportIsometry` to `curveParallelTransport`. -/
@[simp, grind =] theorem IsMetricCompatible.coe_curveParallelTransportIsometry
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hmetric : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) (v : TangentSpace I (γ a)) :
    hmetric.curveParallelTransportIsometry hcov hγ a b v =
      curveParallelTransport cov hcov hγ a b v := rfl

/-- Inverse of `curveParallelTransportIsometry a b`. -/
@[simp, grind =] theorem IsMetricCompatible.curveParallelTransportIsometry_symm
    {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hmetric : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ cov.toFun
      (trivializationAt E (TangentSpace I) x).baseSet)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) :
    (hmetric.curveParallelTransportIsometry hcov hγ a b).symm =
      hmetric.curveParallelTransportIsometry hcov hγ b a := by ext w; rfl

end MetricCompatibility

end ArbitraryCurveParallelTransport

end CovariantDerivative

namespace RiemannianGeometry

section RiemannianParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Local smoothness of `leviCivitaConnection I M` on each chart trivialization base set. -/
theorem leviCivita_contMDiffCovariantDerivativeOn (x : M) :
    ContMDiffCovariantDerivativeOn E ∞ (leviCivitaConnection I M).toFun
      (trivializationAt E (TangentSpace I) x).baseSet :=
  contMDiffCovariantDerivativeOn_leviCivitaConnection (m := ∞) (k := ∞)
    (trivializationAt E (TangentSpace I) x).open_baseSet (by simp) (by simp)

/-- Canonical global smooth Levi–Civita parallel section along a `C^∞` curve `γ : ℝ → M`. -/
@[expose] def parallelSection {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t₀ : ℝ)
    (v₀ : TangentSpace I (γ t₀)) (t : ℝ) : TangentSpace I (γ t) :=
  curveParallelSection (leviCivitaConnection I M) leviCivita_contMDiffCovariantDerivativeOn
    hγ t₀ v₀ t

/-- Unfolding identity for `parallelSection`. -/
theorem parallelSection_def {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t₀ : ℝ)
    (v₀ : TangentSpace I (γ t₀)) (t : ℝ) :
    parallelSection hγ t₀ v₀ t = curveParallelSection (leviCivitaConnection I M)
      leviCivita_contMDiffCovariantDerivativeOn hγ t₀ v₀ t := rfl

/-- At `t₀`, `parallelSection` equals `v₀`. -/
@[simp, grind =] theorem parallelSection_apply_self {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (t₀ : ℝ) (v₀ : TangentSpace I (γ t₀)) : parallelSection hγ t₀ v₀ t₀ = v₀ :=
  curveParallelSection_apply_self (leviCivitaConnection I M)
    leviCivita_contMDiffCovariantDerivativeOn hγ t₀ v₀

/-- `parallelSection` lifts to a `C^∞` map into `TM`. -/
theorem contMDiff_parallelSection {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t₀ : ℝ)
    (v₀ : TangentSpace I (γ t₀)) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (parallelSection hγ t₀ v₀ t)) :=
  contMDiff_curveParallelSection (leviCivitaConnection I M)
    leviCivita_contMDiffCovariantDerivativeOn hγ t₀ v₀

/-- `parallelSection` is Levi–Civita parallel along `γ`. -/
theorem alongCurve_parallelSection {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t₀ : ℝ)
    (v₀ : TangentSpace I (γ t₀)) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ (parallelSection hγ t₀ v₀) t = 0 :=
  alongCurve_curveParallelSection (leviCivitaConnection I M)
    leviCivita_contMDiffCovariantDerivativeOn hγ t₀ v₀ t

/-- Canonical **Levi–Civita parallel transport linear isometry equivalence**. -/
@[expose] def parallelTransport {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) :
    TangentSpace I (γ a) ≃ₗᵢ[ℝ] TangentSpace I (γ b) :=
  (isMetricCompatible_leviCivitaConnection I).curveParallelTransportIsometry
    leviCivita_contMDiffCovariantDerivativeOn hγ a b

/-- Unfolding identity for `parallelTransport`. -/
theorem parallelTransport_def {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ)
    (v : TangentSpace I (γ a)) : parallelTransport hγ a b v = parallelSection hγ a v b := rfl

/-- `parallelTransport` from `a` to `a` is the identity. -/
@[simp, grind =] theorem parallelTransport_refl {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (a : ℝ) :
    parallelTransport hγ a a = LinearIsometryEquiv.refl ℝ (TangentSpace I (γ a)) := by
  ext v; simp [parallelTransport_def]

/-- **Cocycle law for Riemannian parallel transport**. -/
theorem parallelTransport_trans {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b c : ℝ) :
    (parallelTransport hγ a b).trans (parallelTransport hγ b c) = parallelTransport hγ a c := by
  ext v
  exact curveParallelTransport_trans_apply (leviCivitaConnection I M)
    leviCivita_contMDiffCovariantDerivativeOn hγ a b c v

/-- Inverse of `parallelTransport hγ a b`. -/
@[simp, grind =] theorem parallelTransport_symm {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (a b : ℝ) : (parallelTransport hγ a b).symm = parallelTransport hγ b a := by ext w; rfl

/-- Along a global smooth geodesic `γ`, `parallelTransport` carries `γ'(a)` to `γ'(b)`. -/
theorem parallelTransport_curveVelocity_of_isGeodesicCurve [I.Boundaryless]
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (a b : ℝ) :
    parallelTransport hγ.contMDiff_infty a b (curveVelocity I γ a) = curveVelocity I γ b := by
  have hvel_lift : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) := by
    rw [← contMDiffOn_univ]
    exact (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn_curveVelocityLiftWithin_infty.congr
      fun r _ ↦ by simp [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
  refine (eq_curveParallelSection_of_alongCurve_eq_zero (leviCivitaConnection I M)
    leviCivita_contMDiffCovariantDerivativeOn hγ.contMDiff_infty
    (fun s ↦ differentiableAt_sectionCoord γ _ ((hvel_lift s).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
    (fun s ↦ by
      simpa only [accelerationWithin_def, alongCurveWithin_univ, curveVelocityWithin_univ] using
        (isGeodesicCurveOn_univ.mpr hγ).accelerationWithin_eq_zero s (mem_univ s)) rfl b).symm

/-- **Coincidence of general parallel transport with geodesic parallel transport** (`a < b`). -/
theorem parallelTransport_eq_geodesicParallelTransport [I.Boundaryless] [T2Space M]
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) {a b : ℝ} (hab : a < b) (v : TangentSpace I (γ a)) :
    parallelTransport hγ.contMDiff_infty a b v = geodesicParallelTransport
      ((isGeodesicCurveOn_univ.mpr hγ).mono (uniqueDiffOn_Icc hab) (subset_univ _)) hab.le v := by
  have hseg : IsGeodesicCurveOn I γ (Icc a b) :=
    (isGeodesicCurveOn_univ.mpr hγ).mono (uniqueDiffOn_Icc hab) (subset_univ _)
  have hcoord (t : ℝ) : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (parallelSection hγ.contMDiff_infty a v) (γ t)) t :=
    differentiableAt_sectionCoord γ _
      ((contMDiff_parallelSection hγ.contMDiff_infty a v t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hchart (t : ℝ) : DifferentiableAt ℝ (extChartAt I (γ t) ∘ γ) t :=
    ((contMDiffAt_extChartAt' (mem_chart_source H (γ t))).comp t
      hγ.contMDiff_infty.contMDiffAt).contDiffAt.differentiableAt (by simp)
  rw [parallelTransport_def, geodesicParallelTransport_apply]
  exact eq_geodesicParallelSection_of_alongCurveWithin_eq_zero hseg hab.le
    (fun t _ ↦ (hcoord t).differentiableWithinAt)
    (fun t ht ↦ by
      rw [alongCurveWithin_subset _ γ _ (subset_univ _) (uniqueDiffOn_Icc hab t ht)
        (hcoord t).differentiableWithinAt (hchart t).differentiableWithinAt,
        alongCurveWithin_univ, alongCurve_parallelSection])
    (parallelSection_apply_self hγ.contMDiff_infty a v) ⟨hab.le, le_rfl⟩

end RiemannianParallelTransport

end RiemannianGeometry
