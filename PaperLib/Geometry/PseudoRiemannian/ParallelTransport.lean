/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Change
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Topology.FiberBundle.Separation

/-!
# Parallel Transport Along Smooth Curves

Uniqueness and existence of smooth parallel tangent fields along arbitrary smooth curves for any
smooth covariant derivative, canonical Levi-Civita parallel transport linear equivalences
`curveParallelTransport` on pseudo-Riemannian manifolds of arbitrary signature, metric and causal
invariance, and smoothness and continuity in `TangentBundle I M`.

## Main declarations

- Uniqueness: `PseudoRiemannian.eq_of_alongCurveWithin_eq_zero`,
  `PseudoRiemannian.eq_of_alongCurveWithin_eq_zero_of_contMDiffOn`.
- Existence: `PseudoRiemannian.exists_parallelSection_Icc`,
  `PseudoRiemannian.exists_parallelSection_openNhds`.
- Parallel transport: `PseudoRiemannian.curveParallelSection`,
  `PseudoRiemannian.curveParallelTransport`, `PseudoRiemannian.curveParallelTransport_def`,
  `PseudoRiemannian.curveParallelTransport_apply`, `PseudoRiemannian.curveParallelTransport_self`,
  `PseudoRiemannian.curveParallelTransport_symm`,
  `PseudoRiemannian.curveParallelTransport_trans_of_contMDiffOn`,
  `PseudoRiemannian.curveParallelTransport_trans`,
  `PseudoRiemannian.contMDiff_curveParallelTransport`,
  `PseudoRiemannian.tendsto_curveParallelTransport`.
- Metric and causal invariance:
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_curveParallelTransport_of_contMDiffOn`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.apply_curveParallelTransport`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isSpacelikeAt_curveParallelTransport_iff`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isTimelikeAt_curveParallelTransport_iff`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isNullAt_curveParallelTransport_iff`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isNonNullAt_curveParallelTransport_iff`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Module Set TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace PseudoRiemannian

section BasicHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem continuousWithinAt_mk_of_differentiableWithinAt {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {t : ℝ} (hγ : ContinuousWithinAt γ s t)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t) :
    ContinuousWithinAt (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s t := by
  let e := trivializationAt E (TangentSpace I) (γ t)
  have hbase := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hnear : ∀ᶠ r in 𝓝[s] t, γ r ∈ e.baseSet :=
    hγ.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hbase)
  have htarg : (γ t, sectionCoord ℝ (F := E) γ V (γ t) t) ∈ e.toPartialHomeomorph.target := by
    rw [e.target_eq]; exact ⟨hbase, mem_univ _⟩
  have he := (e.toPartialHomeomorph.continuousOn_symm.continuousAt
    (e.open_target.mem_nhds htarg)).comp_continuousWithinAt
    (f := fun r ↦ (γ r, sectionCoord ℝ (F := E) γ V (γ t) r)) (hγ.prodMk hV.continuousWithinAt)
  have hsymm_eq : ∀ r, γ r ∈ e.baseSet →
      e.toPartialHomeomorph.symm (γ r, sectionCoord ℝ (F := E) γ V (γ t) r) =
        TotalSpace.mk' E (γ r) (V r) := fun r hr ↦ by
    have hsec : sectionCoord ℝ (F := E) γ V (γ t) r = (e ⟨γ r, V r⟩).2 := by
      rw [sectionCoord_apply, e.continuousLinearMapAt_apply_of_mem ℝ hr]
    have hmk : (γ r, sectionCoord ℝ (F := E) γ V (γ t) r) = e ⟨γ r, V r⟩ :=
      Prod.ext (e.coe_fst' (x := ⟨γ r, V r⟩) (e.mem_source.mpr hr)).symm hsec
    rw [hmk]; exact e.toPartialHomeomorph.left_inv (e.mem_source.mpr hr)
  exact he.congr_of_eventuallyEq
    (hnear.mono fun r hr ↦ (hsymm_eq r hr).symm) (hsymm_eq t hbase).symm

private theorem differentiableWithinAt_sectionCoord_fixed {γ : ℝ → M}
    {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {x₀ : M} {r : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s r) (hr : γ r ∈ (extChartAt I x₀).source)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) s r) :
    DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V x₀) s r := by
  have hc0 := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r)
  have hx0 : γ r ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I x₀]
  have hA : DifferentiableWithinAt ℝ (fun q ↦ tangentCoordChange I (γ r) x₀ (γ q)) s r := by
    have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    exact ((contMDiffAt_tangentCoordChange (I := I) (n := 1) (x := γ r) (y := x₀)
      hr).mdifferentiableAt one_ne_zero).comp_mdifferentiableWithinAt r hγ
        |>.differentiableWithinAt
  exact (hA.clm_apply hV).congr_of_eventuallyEq
    (sectionCoord_eventuallyEq_coordChange γ V hγ.continuousWithinAt hc0 hx0)
    (sectionCoord_coordChange γ V hc0 hx0)

private theorem contMDiffOn_add_sectionAlong {γ : ℝ → M} {V W : ∀ t, TangentSpace I (γ t)}
    {s : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s)
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t + W t)) s := fun t ht ↦ by
  have hb := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  refine (contDiffWithinAt_sectionCoord_iff γ (V + W) (hγ t ht) hb).1 ?_
  rw [sectionCoord_add]; exact ((contDiffWithinAt_sectionCoord_iff γ V (hγ t ht) hb).2
    (hV t ht)).add ((contDiffWithinAt_sectionCoord_iff γ W (hγ t ht) hb).2 (hW t ht))

private theorem contMDiffOn_smul_sectionAlong {γ : ℝ → M} (c : ℝ)
    {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (c • V t)) s := fun t ht ↦ by
  have hb := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  refine (contDiffWithinAt_sectionCoord_iff γ (fun r ↦ c • V r) (hγ t ht) hb).1 ?_
  have hsmul : sectionCoord ℝ (F := E) γ (fun r ↦ c • V r) (γ t) =
      fun r ↦ c • sectionCoord ℝ (F := E) γ V (γ t) r := by
    funext r; rw [sectionCoord_apply, sectionCoord_apply, ContinuousLinearMap.map_smul]
  rw [hsmul]; exact ((contDiffWithinAt_sectionCoord_iff γ V (hγ t ht) hb).2 (hV t ht)).const_smul c

private theorem contMDiffOn_zero_sectionAlong {γ : ℝ → M} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (0 : TangentSpace I (γ t))) s := fun t ht ↦ by
  have hb := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  refine (contDiffWithinAt_sectionCoord_iff γ (0 : ∀ r, TangentSpace I (γ r))
    (hγ t ht) hb).1 ?_; rw [sectionCoord_zero]; exact contDiffWithinAt_const

end BasicHelpers

section FiniteDimHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem alongCurveWithin_singleton
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    alongCurveWithin cov γ V (Icc t t) t = 0 := by
  refine alongCurveWithin_of_not_uniqueDiffWithinAt _ _ _ fun hu ↦ ?_
  rw [Icc_self] at hu; exact one_ne_zero (hu.eq_deriv _ (hasDerivWithinAt_id t {t})
    ((hasDerivWithinAt_const t {t} t).congr (fun _ hx ↦ mem_singleton_iff.mp hx) rfl))

private theorem alongCurveWithin_mono_Icc
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {p q : ℝ} {u : Set ℝ} (hpq : p ≤ q)
    (hsub : Icc p q ⊆ u) (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ u)
    (hV : ∀ t ∈ u, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) u t)
    (hpar : ∀ t ∈ u, alongCurveWithin cov γ V u t = 0) {t : ℝ} (ht : t ∈ Icc p q) :
    alongCurveWithin cov γ V (Icc p q) t = 0 := by
  rcases hpq.eq_or_lt with rfl | hpq_lt
  · rw [Icc_self, mem_singleton_iff] at ht; subst ht; exact alongCurveWithin_singleton cov γ V t
  · have hus : DifferentiableWithinAt ℝ (extChartAt I (γ t) ∘ γ) u t :=
      ((mdifferentiableAt_extChartAt (mem_chart_source H (γ t))).comp_mdifferentiableWithinAt
        t (hγ t (hsub ht))).differentiableWithinAt
    rw [alongCurveWithin_subset cov γ V hsub (uniqueDiffOn_Icc hpq_lt t ht)
      (hV t (hsub ht)) hus, hpar t (hsub ht)]

private theorem alongCurveWithin_mono_Icc_of_contMDiffOn
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {p q : ℝ} {u : Set ℝ} (hpq : p ≤ q)
    (hsub : Icc p q ⊆ u) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ u)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) u)
    (hpar : ∀ t ∈ u, alongCurveWithin cov γ V u t = 0) {t : ℝ} (ht : t ∈ Icc p q) :
    alongCurveWithin cov γ V (Icc p q) t = 0 :=
  alongCurveWithin_mono_Icc cov hpq hsub (hγ.mdifferentiableOn (by simp))
    (fun s hs ↦ differentiableWithinAt_sectionCoord γ V
      ((hV s hs).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s))) hpar ht

private theorem alongCurveWithin_rev_eq_zero
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {a b : ℝ} (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc a b))
    {V : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) (Icc a b) t)
    (hV₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ V (Icc a b) t = 0) {r : ℝ} (hr : r ∈ Icc a b) :
    alongCurveWithin cov (γ ∘ fun s ↦ a + b - s) (fun s ↦ V (a + b - s)) (Icc a b) r = 0 := by
  let φ : ℝ → ℝ := fun s ↦ a + b - s
  have hmaps : MapsTo φ (Icc a b) (Icc a b) := fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hφ : DifferentiableWithinAt ℝ φ (Icc a b) r :=
    ((differentiableAt_const (a + b)).sub differentiableAt_id).differentiableWithinAt
  have hγφ : DifferentiableWithinAt ℝ (extChartAt I (γ (φ r)) ∘ γ) (Icc a b) (φ r) :=
    ((mdifferentiableAt_extChartAt (mem_chart_source H (γ (φ r)))).comp_mdifferentiableWithinAt
      (φ r) (hγ (φ r) (hmaps hr))).differentiableWithinAt
  rw [alongCurveWithin_comp cov γ V φ hφ hmaps hγφ (hV (φ r) (hmaps hr)),
    hV₀ (φ r) (hmaps hr), smul_zero]

private theorem glue_parallelSection_side
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M} {V V' : ∀ t, TangentSpace I (γ t)} {s u v w : Set ℝ} {t : ℝ}
    (hw : w ∈ 𝓝 t) (hinter : s ∩ w = u) (hsub : u ⊆ v) (hu : UniqueDiffOn ℝ u)
    (ht_u : t ∈ u) (ht_v : t ∈ v) (hV_eq : EqOn V V' v) (hγ_v : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ v)
    (hV'_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V' r)) v)
    (hV'_par : ∀ r ∈ v, alongCurveWithin cov γ V' v r = 0) :
    alongCurveWithin cov γ V s t = 0 := by
  rw [← alongCurveWithin_inter cov γ V hw, hinter]
  have hV_ev : ∀ᶠ r in 𝓝[u] t, V r = V' r := by
    filter_upwards [self_mem_nhdsWithin] with r hr; exact hV_eq (hsub hr)
  have hV'_diff := differentiableWithinAt_sectionCoord γ V'
    ((hV'_smooth t ht_v).mdifferentiableWithinAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hus : DifferentiableWithinAt ℝ (extChartAt I (γ t) ∘ γ) v t :=
    ((mdifferentiableAt_extChartAt (mem_chart_source H (γ t))).comp_mdifferentiableWithinAt
      t ((hγ_v.mdifferentiableOn (by simp)) t ht_v)).differentiableWithinAt
  rw [alongCurveWithin_congr cov γ V hV_ev (hV_eq ht_v),
    alongCurveWithin_subset cov γ V' hsub (hu t ht_u) hV'_diff hus, hV'_par t ht_v]

end FiniteDimHelpers

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private theorem eq_zero_of_hasDerivWithinAt_Icc {M : ℝ → E →L[ℝ] E} {p q : ℝ} (hpq : p ≤ q)
    (hM : ContinuousOn M (Icc p q)) {v : ℝ → E}
    (hv : ∀ t ∈ Icc p q, HasDerivWithinAt v (M t (v t)) (Icc p q) t)
    (hvp : v p = 0) {t : ℝ} (ht : t ∈ Icc p q) : v t = 0 := by
  let N : ℝ → E →L[ℝ] E := fun s ↦ M (projIcc p q hpq (p + s) : ℝ)
  have hN : Continuous N := hM.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc.comp (continuous_const.add continuous_id)))
    fun s ↦ Subtype.coe_prop (projIcc p q hpq (p + s))
  let z : ℝ → E := fun r ↦ TauCeti.dysonSeries (-N) (r - p) (v r)
  have hz_deriv : ∀ r ∈ Icc p q, HasDerivWithinAt z 0 (Icc p q) r := fun r hr ↦ by
    have hproj : (projIcc p q hpq (p + (r - p)) : ℝ) = r := by
      rw [add_sub_cancel]; exact congrArg Subtype.val (projIcc_of_mem hpq hr)
    have hΦ : HasDerivWithinAt (fun y ↦ TauCeti.dysonSeries (-N) (y - p))
        (TauCeti.dysonSeries (-N) (r - p) * (-M r)) (Icc p q) r := by
      have hd := (TauCeti.hasDerivAt_dysonSeries hN.neg (r - p)).scomp r
        ((hasDerivAt_id r).sub_const p)
      simp only [Pi.neg_apply, N, hproj, one_smul] at hd; exact hd.hasDerivWithinAt
    refine (hΦ.clm_apply (hv r hr)).congr_deriv ?_
    change TauCeti.dysonSeries (-N) (r - p) (-(M r (v r))) +
      TauCeti.dysonSeries (-N) (r - p) (M r (v r)) = 0
    rw [map_neg, neg_add_cancel]
  have hz_eq :=
    IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_Icc hz_deriv ht ⟨le_rfl, hpq⟩
  have hzp : z p = 0 := by simp [z, hvp]
  rw [hzp] at hz_eq; change TauCeti.dysonSeries (-N) (t - p) (v t) = 0 at hz_eq
  have hinv := congrArg (fun f : E →L[ℝ] E ↦ f (v t))
    (TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hN (t - p))
  change TauCeti.dysonSeriesLeft N (t - p) (TauCeti.dysonSeries (-N) (t - p) (v t)) = v t at hinv
  rw [hz_eq, map_zero] at hinv; exact hinv.symm

private theorem eq_zero_of_alongCurveWithin_eq_zero_right
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Icc a b)) (hab : a ≤ b)
    {V : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) (Icc a b) t)
    (hV₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ V (Icc a b) t = 0)
    (ha : V a = 0) {t : ℝ} (ht : t ∈ Icc a b) : V t = 0 := by
  rcases hab.eq_or_lt with rfl | _
  · rw [Icc_self, mem_singleton_iff] at ht; subst ht; exact ha
  let S : Set ℝ := {y ∈ Icc a b | ∀ r ∈ Icc a y, V r = 0}; have haS : a ∈ S :=
    ⟨⟨le_rfl, hab⟩, fun r hr ↦ by obtain rfl : r = a := le_antisymm hr.2 hr.1; exact ha⟩
  have hSbdd : BddAbove S := ⟨b, fun _ hy ↦ hy.1.2⟩; set y₀ := sSup S
  have hay₀ : a ≤ y₀ := le_csSup hSbdd haS
  have hy₀b : y₀ ≤ b := csSup_le ⟨a, haS⟩ fun _ hy ↦ hy.1.2
  have hy₀_mem : y₀ ∈ Icc a b := ⟨hay₀, hy₀b⟩; have hy₀S : y₀ ∈ S := by
    refine ⟨hy₀_mem, fun r hr ↦ ?_⟩; rcases hr.2.eq_or_lt with rfl | hry₀
    · rcases hay₀.eq_or_lt with hay₀_eq | hay₀_lt
      · rw [← hay₀_eq]; exact ha
      · have hcont := continuousWithinAt_mk_of_differentiableWithinAt
          (hγ.continuousOn y₀ hy₀_mem) (hV y₀ hy₀_mem)
        have hzero_cont := continuousWithinAt_mk_of_differentiableWithinAt
          (hγ.continuousOn y₀ hy₀_mem) (V := (0 : ∀ s, TangentSpace I (γ s)))
          (by rw [sectionCoord_zero]; exact differentiableWithinAt_const (0 : E))
        have hmono : 𝓝[<] y₀ ≤ 𝓝[Icc a b] y₀ := nhdsWithin_le_of_mem
          (mem_of_superset (Ioo_mem_nhdsLT hay₀_lt) fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hy₀b⟩)
        have hlim2 : Tendsto (fun s ↦ TotalSpace.mk' E (γ s) (V s)) (𝓝[<] y₀)
            (𝓝 (TotalSpace.mk' E (γ y₀) (0 : TangentSpace I (γ y₀)))) := by
          refine (hzero_cont.tendsto.mono_left hmono).congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hay₀_lt] with s hs
          obtain ⟨y, hyS, hsy⟩ := (lt_csSup_iff hSbdd ⟨a, haS⟩).mp hs.2
          exact congrArg (TotalSpace.mk' E (γ s)) (hyS.2 s ⟨hs.1.le, hsy.le⟩).symm
        have : (𝓝[<] y₀).NeBot := nhdsLT_neBot y₀
        exact eq_of_heq (TotalSpace.ext_iff.mp
          (tendsto_nhds_unique (hcont.tendsto.mono_left hmono) hlim2)).2
    · obtain ⟨y, hyS, hry⟩ := (lt_csSup_iff hSbdd ⟨a, haS⟩).mp hry₀; exact hyS.2 r ⟨hr.1, hry.le⟩
  by_cases hy₀_eq_b : y₀ = b
  · rw [← hy₀_eq_b] at ht; exact hy₀S.2 t ht
  · have hy₀_lt_b : y₀ < b := lt_of_le_of_ne hy₀b hy₀_eq_b
    let x₀ := γ y₀; let e := trivializationAt E (TangentSpace I) x₀
    have hx₀_base := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hγ.continuousOn y₀ hy₀_mem).preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx₀_base))
    set y₁ := min b (y₀ + δ / 2); have hy₀₁ : y₀ < y₁ := lt_min hy₀_lt_b (by linarith)
    have hy₁b : y₁ ≤ b := min_le_left _ _
    have hsub : Icc y₀ y₁ ⊆ Icc a b := fun s hs ↦ ⟨hay₀.trans hs.1, hs.2.trans hy₁b⟩
    have hbase_sub : ∀ s ∈ Icc y₀ y₁, γ s ∈ e.baseSet := fun s hs ↦ hδ_ball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2, min_le_right b (y₀ + δ / 2)]⟩, hsub hs⟩
    have hchart_sub : ∀ s ∈ Icc y₀ y₁, γ s ∈ (chartAt H x₀).source := fun s hs ↦ by
      have hb := hbase_sub s hs; change γ s ∈ (trivializationAt E (TangentSpace I) x₀).baseSet at hb
      rwa [TangentBundle.trivializationAt_baseSet] at hb
    let u : ℝ → E := extChartAt I x₀ ∘ γ; let v : ℝ → E := sectionCoord ℝ (F := E) γ V x₀
    let Γ := christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
    let M_op : ℝ → E →L[ℝ] E := fun s ↦ -(Γ (γ s)).flip (derivWithin u (Icc y₀ y₁) s)
    have hu_contDiff : ContDiffOn ℝ 2 u (Icc y₀ y₁) := fun s hs ↦
      ((contMDiffAt_extChartAt' (hchart_sub s hs)).comp_contMDiffWithinAt s
        ((hγ s (hsub hs)).mono hsub)).contDiffWithinAt
    have hdu_cont := hu_contDiff.continuousOn_derivWithin (uniqueDiffOn_Icc hy₀₁) (by norm_num)
    have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I := by
      simpa using inferInstanceAs (ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I)
    have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
      CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
    have hΓ_cont : ContinuousOn Γ e.baseSet := (contMDiffOn_christoffelMap (n := ∞)
      (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))).continuousOn
    have hM_cont : ContinuousOn M_op (Icc y₀ y₁) := ContinuousOn.neg
      (((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp_continuousOn
        (hΓ_cont.comp (hγ.continuousOn.mono hsub) hbase_sub)).clm_apply hdu_cont)
    have hv_deriv : ∀ s ∈ Icc y₀ y₁,
        HasDerivWithinAt v (M_op s (v s)) (Icc y₀ y₁) s := fun s hs ↦ by
      have hs_src : γ s ∈ (extChartAt I x₀).source := by
        simpa only [extChartAt_source] using hchart_sub s hs
      have hvs_ab := differentiableWithinAt_sectionCoord_fixed
        ((hγ.mdifferentiableOn (by norm_num)) s (hsub hs)) hs_src (hV s (hsub hs))
      have hsymm := symmL_alongCurveInChartWithin cov γ V (hbase_sub s hs)
        ((hγ.mdifferentiableOn (by norm_num)) s (hsub hs))
        (hV s (hsub hs))
      rw [hV₀ s (hsub hs)] at hsymm
      have hinchart : alongCurveInChartWithin cov γ V (Icc a b) x₀ s = 0 := by
        have h1 := congrArg (e.continuousLinearMapAt ℝ (γ s)) hsymm
        rw [e.continuousLinearMapAt_symmL (hbase_sub s hs), map_zero] at h1; exact h1
      rw [alongCurveInChartWithin_apply] at hinchart
      have hus_ab : DifferentiableWithinAt ℝ u (Icc a b) s :=
        ((mdifferentiableAt_extChartAt (hchart_sub s hs)).comp_mdifferentiableWithinAt s
          ((hγ.mdifferentiableOn (by norm_num)) s (hsub hs))).differentiableWithinAt
      rw [(derivWithin_subset hsub (uniqueDiffOn_Icc hy₀₁ s hs) hus_ab).symm,
        (derivWithin_subset hsub (uniqueDiffOn_Icc hy₀₁ s hs) hvs_ab).symm] at hinchart
      have hval : derivWithin v (Icc y₀ y₁) s = M_op s (v s) := by
        simp only [M_op, neg_apply, ContinuousLinearMap.flip_apply]
        exact eq_neg_of_add_eq_zero_left hinchart
      rw [← hval]; exact (hvs_ab.mono hsub).hasDerivWithinAt
    have hvy₀ : v y₀ = 0 := by simp only [v, sectionCoord_apply, hy₀S.2 y₀ ⟨hay₀, le_rfl⟩, map_zero]
    have hy₁S : y₁ ∈ S := by
      refine ⟨⟨hay₀.trans hy₀₁.le, hy₁b⟩, fun r hr ↦ ?_⟩; rcases le_total r y₀ with hry₀ | hy₀r
      · exact hy₀S.2 r ⟨hr.1, hry₀⟩
      · have hvr := eq_zero_of_hasDerivWithinAt_Icc hy₀₁.le hM_cont hv_deriv hvy₀ ⟨hy₀r, hr.2⟩
        have h1 := congrArg (e.symmL ℝ (γ r)) hvr; dsimp only [v] at h1
        rwa [sectionCoord_apply, e.symmL_continuousLinearMapAt (hbase_sub r ⟨hy₀r, hr.2⟩),
          map_zero] at h1
    exact absurd (le_csSup hSbdd hy₁S) (not_le_of_gt hy₀₁)

/-- **Uniqueness of parallel tangent fields along a smooth curve** on `[a, b]` for any smooth
covariant derivative `cov`. -/
theorem eq_of_alongCurveWithin_eq_zero
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Icc a b))
    {V W : ∀ t, TangentSpace I (γ t)}
    (hV : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) (Icc a b) t)
    (hV₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ V (Icc a b) t = 0)
    (hW₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ W (Icc a b) t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hinit : V t₀ = W t₀) {t : ℝ} (ht : t ∈ Icc a b) :
    V t = W t := by
  let U : ∀ s, TangentSpace I (γ s) := fun s ↦ V s - W s; have hU_diff : ∀ s ∈ Icc a b,
      DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ U (γ s)) (Icc a b) s := fun s hs ↦ by
    change DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (V - W) (γ s)) (Icc a b) s
    rw [sectionCoord_sub]; exact (hV s hs).sub (hW s hs)
  have hU_par : ∀ s ∈ Icc a b, alongCurveWithin cov γ U (Icc a b) s = 0 := fun s hs ↦ by
    rw [alongCurveWithin_sub cov γ V W (Icc a b) (hV s hs) (hW s hs), hV₀ s hs, hW₀ s hs, sub_zero]
  have hUt₀ : U t₀ = 0 := sub_eq_zero.mpr hinit
  suffices hU : U t = 0 from sub_eq_zero.mp hU
  rcases le_total t₀ t with ht₀t | htt₀
  · have hsub : Icc t₀ t ⊆ Icc a b := Icc_subset_Icc ht₀.1 ht.2
    exact eq_zero_of_alongCurveWithin_eq_zero_right cov (hγ.mono hsub) ht₀t
      (fun s hs ↦ (hU_diff s (hsub hs)).mono hsub)
      (fun s hs ↦ alongCurveWithin_mono_Icc cov ht₀t hsub (hγ.mdifferentiableOn (by norm_num))
        hU_diff hU_par hs) hUt₀ ⟨ht₀t, le_rfl⟩
  · have hsub : Icc t t₀ ⊆ Icc a b := Icc_subset_Icc ht.1 ht₀.2
    let φ : ℝ → ℝ := fun s ↦ t + t₀ - s; have hφ_maps : MapsTo φ (Icc t t₀) (Icc a b) :=
      fun s hs ↦ hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hφ_contDiff : ContDiff ℝ 2 φ := (contDiff_const.add contDiff_const).sub contDiff_id
    let U_rev : ∀ s, TangentSpace I ((γ ∘ φ) s) := fun s ↦ U (φ s)
    have hU_rev_diff : ∀ s ∈ Icc t t₀, DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) (γ ∘ φ) U_rev ((γ ∘ φ) s)) (Icc t t₀) s := fun s hs ↦ by
      rw [sectionCoord_comp]; exact (hU_diff (φ s) (hφ_maps hs)).comp s
        ((differentiableAt_const (t + t₀)).sub differentiableAt_id).differentiableWithinAt hφ_maps
    have hU_rev_par : ∀ s ∈ Icc t t₀,
        alongCurveWithin cov (γ ∘ φ) U_rev (Icc t t₀) s = 0 := fun s hs ↦
      alongCurveWithin_rev_eq_zero cov ((hγ.mdifferentiableOn (by norm_num)).mono hsub)
        (fun r hr ↦ (hU_diff r (hsub hr)).mono hsub)
        (fun r hr ↦ alongCurveWithin_mono_Icc cov htt₀ hsub (hγ.mdifferentiableOn (by norm_num))
          hU_diff hU_par hr) hs
    have hU_rev_init : U_rev t = 0 := by
      change U (t + t₀ - t) = 0; rw [add_sub_cancel_left]; exact hUt₀
    have hres := eq_zero_of_alongCurveWithin_eq_zero_right cov
      (hγ.comp hφ_contDiff.contMDiff.contMDiffOn hφ_maps) htt₀ hU_rev_diff hU_rev_par
      hU_rev_init ⟨htt₀, le_rfl⟩
    change U (t + t₀ - t₀) = 0 at hres; rwa [add_sub_cancel_right] at hres

/-- Uniqueness of parallel tangent fields along a smooth curve on `[a, b]` when both fields
lift to smooth sections of `TangentBundle I M`. -/
theorem eq_of_alongCurveWithin_eq_zero_of_contMDiffOn
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    {V W : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b))
    (hW : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) (Icc a b))
    (hV₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ V (Icc a b) t = 0)
    (hW₀ : ∀ t ∈ Icc a b, alongCurveWithin cov γ W (Icc a b) t = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hinit : V t₀ = W t₀) {t : ℝ} (ht : t ∈ Icc a b) :
    V t = W t :=
  eq_of_alongCurveWithin_eq_zero cov (hγ.of_le (by simp))
    (fun s hs ↦ differentiableWithinAt_sectionCoord γ V
      ((hV s hs).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)))
    (fun s hs ↦ differentiableWithinAt_sectionCoord γ W
      ((hW s hs).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)))
    hV₀ hW₀ ht₀ hinit ht

end Uniqueness

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private theorem exists_local_parallelSection_Icc
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} {p q : ℝ} (hpq : p < q) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc p q))
    {x₀ : M} (hbase : ∀ t ∈ Icc p q, γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (v : TangentSpace I (γ p)) :
    ∃ V : ∀ t, TangentSpace I (γ t), V p = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc p q) ∧
      ∀ t ∈ Icc p q, alongCurveWithin cov γ V (Icc p q) t = 0 := by
  let e := trivializationAt E (TangentSpace I) x₀; let u : ℝ → E := extChartAt I x₀ ∘ γ
  have hu : ContDiffOn ℝ ∞ u (Icc p q) := fun t ht ↦ by
    have ht_chart : γ t ∈ (chartAt H x₀).source := by
      have hb := hbase t ht; change γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet at hb
      rwa [TangentBundle.trivializationAt_baseSet] at hb
    exact ((contMDiffAt_extChartAt' ht_chart).comp_contMDiffWithinAt t (hγ t ht)).contDiffWithinAt
  have hdu : ContDiffOn ℝ ∞ (derivWithin u (Icc p q)) (Icc p q) :=
    fun t ht ↦ (hu t ht).derivWithin (uniqueDiffOn_Icc hpq) le_rfl ht
  let Γ := christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I : M → Type _) I := by
    simpa using inferInstanceAs (ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I)
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  have hΓ : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ Γ e.baseSet :=
    contMDiffOn_christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
  let A₀ : ℝ → E →L[ℝ] E := fun t ↦ -(Γ (γ t)).flip (derivWithin u (Icc p q) t)
  have hA₀ : ContDiffOn ℝ ∞ A₀ (Icc p q) := fun t ht ↦ by
    have hΓt := (((hΓ (γ t) (hbase t ht)).contMDiffAt
      (e.open_baseSet.mem_nhds (hbase t ht))).comp_contMDiffWithinAt
        t (hγ t ht)).contDiffWithinAt
    exact ((ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearEquiv.contDiff.contDiffAt
      |>.comp_contDiffWithinAt t hΓt |>.clm_apply (hdu t ht)).neg
  obtain ⟨A, hA, hA_eq⟩ := TauCeti.exists_smooth_extension_Icc A₀ hA₀
  let N : ℝ → E →L[ℝ] E := fun s ↦ A (p + s)
  have hN : ContDiff ℝ ∞ N := hA.comp (contDiff_const.add contDiff_id)
  let v₀ : E := e.continuousLinearMapAt ℝ (γ p) v
  let w : ℝ → E := fun t ↦ TauCeti.dysonSeriesLeft N (t - p) v₀
  have hw_smooth : ContDiff ℝ ∞ w := by
    have hds : ContDiff ℝ ∞ (TauCeti.dysonSeriesLeft N) := by
      rw [contDiff_infty]; intro n
      exact (TauCeti.contDiff_dysonSeriesLeft (hN.of_le (by simp))).of_le
        (by exact_mod_cast Nat.le_succ n)
    exact (hds.comp (contDiff_id.sub contDiff_const)).clm_apply contDiff_const
  let V : ∀ t, TangentSpace I (γ t) := fun t ↦ e.symmL ℝ (γ t) (w t); have hVp : V p = v := by
    simp only [V, w, sub_self, TauCeti.dysonSeriesLeft_zero, one_apply_eq_self, v₀]
    exact e.symmL_continuousLinearMapAt (hbase p ⟨le_rfl, hpq.le⟩) v
  have hsec_eq : EqOn (sectionCoord ℝ (F := E) γ V x₀) w (Icc p q) := fun t ht ↦ by
    rw [sectionCoord_apply]; exact e.continuousLinearMapAt_symmL (hbase t ht) (w t)
  have hV_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc p q) := fun t ht ↦
    (contDiffWithinAt_sectionCoord_iff γ V (hγ t ht) (hbase t ht)).1
      (hw_smooth.contDiffAt.contDiffWithinAt.congr hsec_eq (hsec_eq ht))
  refine ⟨V, hVp, hV_smooth, fun t ht ↦ ?_⟩; have hw_deriv : HasDerivAt w (A t (w t)) t := by
    have hd := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hN.continuous v₀ (t - p)).scomp t
      ((hasDerivAt_id t).sub_const p)
    simp only [N, add_sub_cancel, one_smul] at hd; exact hd
  have hdw : derivWithin w (Icc p q) t = -(Γ (γ t) (w t) (derivWithin u (Icc p q) t)) := by
    rw [hw_deriv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hpq t ht), hA_eq ht]; rfl
  have hinchart : alongCurveInChartWithin cov γ V (Icc p q) x₀ t = 0 := by
    rw [alongCurveInChartWithin_apply, derivWithin_congr hsec_eq (hsec_eq ht), hsec_eq ht, hdw,
      neg_add_cancel]
  have hsymm := symmL_alongCurveInChartWithin cov γ V (hbase t ht)
    ((hγ.mdifferentiableOn (by simp)) t ht)
    (differentiableWithinAt_sectionCoord γ V ((hV_smooth t ht).mdifferentiableWithinAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))
  rw [← hsymm, hinchart, map_zero]

private theorem glue_parallelSection_Icc
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} {a p y q : ℝ} (hap : a ≤ p) (hpy : p < y) (hyq : y < q)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a q)) {V₁ V₂ : ∀ t, TangentSpace I (γ t)}
    (hV₁_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (V₁ t)) (Icc a y))
    (hV₁_par : ∀ t ∈ Icc a y, alongCurveWithin cov γ V₁ (Icc a y) t = 0) (hV₂_p : V₂ p = V₁ p)
    (hV₂_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (V₂ t)) (Icc p q))
    (hV₂_par : ∀ t ∈ Icc p q, alongCurveWithin cov γ V₂ (Icc p q) t = 0) :
    ∃ V : ∀ t, TangentSpace I (γ t), EqOn V V₁ (Icc a y) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a q) ∧
      ∀ t ∈ Icc a q, alongCurveWithin cov γ V (Icc a q) t = 0 := by
  have hsub₁ : Icc p y ⊆ Icc a y := Icc_subset_Icc_left hap
  have hsub₂ : Icc p y ⊆ Icc p q := Icc_subset_Icc_right hyq.le
  have heq_over : EqOn V₁ V₂ (Icc p y) := fun t ht ↦
    eq_of_alongCurveWithin_eq_zero_of_contMDiffOn cov (hγ.mono (Icc_subset_Icc hap hyq.le))
      (hV₁_smooth.mono hsub₁) (hV₂_smooth.mono hsub₂)
      (fun s hs ↦ alongCurveWithin_mono_Icc_of_contMDiffOn cov hpy.le hsub₁
        (hγ.mono (Icc_subset_Icc_right hyq.le)) hV₁_smooth hV₁_par hs)
      (fun s hs ↦ alongCurveWithin_mono_Icc_of_contMDiffOn cov hpy.le hsub₂
        (hγ.mono (Icc_subset_Icc_left hap)) hV₂_smooth hV₂_par hs)
      ⟨le_rfl, hpy.le⟩ hV₂_p.symm ht
  classical
  let V : ∀ t, TangentSpace I (γ t) := fun t ↦ if t ≤ y then V₁ t else V₂ t
  have hV_eq₁ : EqOn V V₁ (Icc a y) := fun _ ht ↦ ite_eq_left ht.2
  have hV_eq₂ : EqOn V V₂ (Icc p q) := fun t ht ↦ by
    by_cases hty : t ≤ y
    · exact (ite_eq_left hty).trans (heq_over ⟨ht.1, hty⟩)
    · exact ite_eq_right hty
  refine ⟨V, hV_eq₁, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases lt_or_ge t y with hty | hyt
    · refine (contMDiffWithinAt_inter (isOpen_Iio.mem_nhds hty)).mp ?_
      exact ((hV₁_smooth t ⟨ht.1, hty.le⟩).mono
        fun s (hs : s ∈ Icc a q ∩ Iio y) ↦ ⟨hs.1.1, le_of_lt hs.2⟩).congr
        (fun s (hs : s ∈ Icc a q ∩ Iio y) ↦
          congrArg (TotalSpace.mk' E (γ s)) (hV_eq₁ ⟨hs.1.1, le_of_lt hs.2⟩))
        (congrArg (TotalSpace.mk' E (γ t)) (hV_eq₁ ⟨ht.1, hty.le⟩))
    · have hpt : p < t := hpy.trans_le hyt
      refine (contMDiffWithinAt_inter (isOpen_Ioi.mem_nhds hpt)).mp ?_
      exact ((hV₂_smooth t ⟨hpt.le, ht.2⟩).mono
        fun s (hs : s ∈ Icc a q ∩ Ioi p) ↦ ⟨le_of_lt hs.2, hs.1.2⟩).congr
        (fun s (hs : s ∈ Icc a q ∩ Ioi p) ↦
          congrArg (TotalSpace.mk' E (γ s)) (hV_eq₂ ⟨le_of_lt hs.2, hs.1.2⟩))
        (congrArg (TotalSpace.mk' E (γ t)) (hV_eq₂ ⟨hpt.le, ht.2⟩))
  · rcases lt_or_ge t y with hty | hyt
    · have hinter : Icc a q ∩ Iio y = Ico a y := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hyq.le⟩, h2⟩⟩
      exact glue_parallelSection_side cov (isOpen_Iio.mem_nhds hty) hinter Ico_subset_Icc_self
        (uniqueDiffOn_Ico a y) ⟨ht.1, hty⟩ ⟨ht.1, hty.le⟩ hV_eq₁
        (hγ.mono (Icc_subset_Icc_right hyq.le)) hV₁_smooth hV₁_par
    · have hpt : p < t := hpy.trans_le hyt
      have hinter : Icc a q ∩ Ioi p = Ioc p q := by
        ext s; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hap.trans h1.le, h2⟩, h1⟩⟩
      exact glue_parallelSection_side cov (isOpen_Ioi.mem_nhds hpt) hinter Ioc_subset_Icc_self
        (uniqueDiffOn_Ioc p q) ⟨hpt, ht.2⟩ ⟨hpt.le, ht.2⟩ hV_eq₂
        (hγ.mono (Icc_subset_Icc_left hap)) hV₂_smooth hV₂_par

/-- **Existence of smooth parallel sections along a smooth curve on `[a, b]`** (`a ≤ b`) for any
smooth covariant derivative `cov`. -/
theorem exists_parallelSection_Icc
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    ∃ V : ∀ t, TangentSpace I (γ t), V a = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b) ∧
      ∀ t ∈ Icc a b, alongCurveWithin cov γ V (Icc a b) t = 0 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · classical
    refine ⟨fun t ↦ if h : t = a then h ▸ v else 0, by simp, ?_, fun t ht ↦ ?_⟩
    · rw [Icc_self]; exact (contMDiffOn_const (c := TotalSpace.mk' E (γ a) v)).congr fun t ht ↦ by
        rw [mem_singleton_iff] at ht; subst ht; simp
    · rw [Icc_self, mem_singleton_iff] at ht; subst ht; exact alongCurveWithin_singleton cov γ _ t
  · let S : Set ℝ := {y ∈ Icc a b | ∃ V : ∀ t, TangentSpace I (γ t), V a = v ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a y) ∧
      ∀ t ∈ Icc a y, alongCurveWithin cov γ V (Icc a y) t = 0}
    let ea := trivializationAt E (TangentSpace I) (γ a)
    have ha_base := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ a)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hγ.continuousOn a ⟨le_rfl, hab⟩).preimage_mem_nhdsWithin (ea.open_baseSet.mem_nhds ha_base))
    set y_init := min b (a + δ₀ / 2); have hay_init : a < y_init := lt_min hab_lt (by linarith)
    have hy_init_b : y_init ≤ b := min_le_left _ _
    have hsub_init : Icc a y_init ⊆ Icc a b := Icc_subset_Icc_right hy_init_b
    have hbase_init : ∀ t ∈ Icc a y_init, γ t ∈ ea.baseSet := fun t ht ↦ hδ₀_ball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2, min_le_right b (a + δ₀ / 2)]⟩, hsub_init ht⟩
    obtain ⟨V_init, hV_init_a, hV_init_smooth, hV_init_par⟩ :=
      exists_local_parallelSection_Icc cov hay_init (hγ.mono hsub_init) hbase_init v
    have hy_init_S : y_init ∈ S :=
      ⟨⟨hay_init.le, hy_init_b⟩, V_init, hV_init_a, hV_init_smooth, hV_init_par⟩
    have hSbdd : BddAbove S := ⟨b, fun _ hy ↦ hy.1.2⟩; set y₀ := sSup S
    have hay₀ : a < y₀ := hay_init.trans_le (le_csSup hSbdd hy_init_S)
    have hy₀b : y₀ ≤ b := csSup_le ⟨y_init, hy_init_S⟩ fun _ hy ↦ hy.1.2
    let ey₀ := trivializationAt E (TangentSpace I) (γ y₀)
    have hy₀_base := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ y₀)
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hγ.continuousOn y₀ ⟨hay₀.le, hy₀b⟩).preimage_mem_nhdsWithin
        (ey₀.open_baseSet.mem_nhds hy₀_base))
    set p := max a (y₀ - δ₁ / 2); set q := min b (y₀ + δ₁ / 2)
    have hap : a ≤ p := le_max_left _ _; have hpy₀ : p < y₀ := max_lt hay₀ (by linarith)
    have hy₀q : y₀ ≤ q := le_min hy₀b (by linarith)
    obtain ⟨y, hyS, hpy⟩ := (lt_csSup_iff hSbdd ⟨y_init, hy_init_S⟩).mp hpy₀
    have hyy₀ : y ≤ y₀ := le_csSup hSbdd hyS; have hyq_le : y ≤ q := hyy₀.trans hy₀q
    obtain ⟨hy_Icc, V₁, hV₁_a, hV₁_smooth, hV₁_par⟩ := hyS; rcases hyq_le.eq_or_lt with hyq_eq | hyq
    · have hy₀_eq_q : y₀ = q := le_antisymm hy₀q (hyq_eq ▸ hyy₀)
      have hb_eq_y₀ : b = y₀ := by
        apply le_antisymm _ hy₀b; by_contra hlt
        exact (lt_min (lt_of_not_ge hlt) (by linarith) : y₀ < min b (y₀ + δ₁ / 2)).ne hy₀_eq_q
      rw [hb_eq_y₀.trans (hy₀_eq_q.trans hyq_eq.symm)]; exact ⟨V₁, hV₁_a, hV₁_smooth, hV₁_par⟩
    · have hpq : p < q := hpy.trans hyq; have hqb : q ≤ b := min_le_left _ _
      have hsub_pq : Icc p q ⊆ Icc a b := Icc_subset_Icc hap hqb
      have hbase_pq : ∀ t ∈ Icc p q, γ t ∈ ey₀.baseSet := fun t ht ↦ hδ₁_ball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, le_max_right a (y₀ - δ₁ / 2)],
          by linarith [ht.2, min_le_right b (y₀ + δ₁ / 2)]⟩, hsub_pq ht⟩
      obtain ⟨V₂, hV₂_p, hV₂_smooth, hV₂_par⟩ :=
        exists_local_parallelSection_Icc cov hpq (hγ.mono hsub_pq) hbase_pq (V₁ p)
      obtain ⟨V, hV_eq₁, hV_smooth, hV_par⟩ :=
        glue_parallelSection_Icc cov hap hpy hyq (hγ.mono (Icc_subset_Icc_right hqb))
          hV₁_smooth hV₁_par hV₂_p hV₂_smooth hV₂_par
      have hVa : V a = v := (hV_eq₁ ⟨le_rfl, hy_Icc.1⟩).trans hV₁_a
      have hqy₀ : q ≤ y₀ := le_csSup hSbdd ⟨⟨hap.trans hpq.le, hqb⟩, V, hVa, hV_smooth, hV_par⟩
      have hb_eq_q : b = q := by
        apply le_antisymm _ hqb; by_contra hlt
        exact not_le_of_gt (lt_min (lt_of_not_ge fun h ↦ hlt (h.trans hy₀q)) (by linarith)) hqy₀
      rw [hb_eq_q]; exact ⟨V, hVa, hV_smooth, hV_par⟩

private def covForwardLinearMap
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) (hab : a ≤ b) :
    TangentSpace I (γ a) →ₗ[ℝ] TangentSpace I (γ b) :=
  let sec := fun u ↦ (exists_parallelSection_Icc cov hγ hab u).choose
  have ha := fun u ↦ (exists_parallelSection_Icc cov hγ hab u).choose_spec.1
  have hsm := fun u ↦ (exists_parallelSection_Icc cov hγ hab u).choose_spec.2.1
  have hpar := fun u ↦ (exists_parallelSection_Icc cov hγ hab u).choose_spec.2.2
  { toFun := fun v ↦ sec v b
    map_add' := fun v w ↦ by
      refine eq_of_alongCurveWithin_eq_zero_of_contMDiffOn cov hγ
        (hsm (v + w)) (contMDiffOn_add_sectionAlong hγ (hsm v) (hsm w))
        (hpar (v + w)) (fun t ht ↦ ?_) ⟨le_rfl, hab⟩ (by rw [ha, ha, ha]) ⟨hab, le_rfl⟩
      have hv := differentiableWithinAt_sectionCoord γ (sec v)
        ((hsm v t ht).mdifferentiableWithinAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
      have hw := differentiableWithinAt_sectionCoord γ (sec w)
        ((hsm w t ht).mdifferentiableWithinAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
      rw [alongCurveWithin_add cov γ _ _ (Icc a b) hv hw, hpar v t ht, hpar w t ht, add_zero]
    map_smul' := fun c v ↦ by
      refine eq_of_alongCurveWithin_eq_zero_of_contMDiffOn cov hγ
        (hsm (c • v)) (contMDiffOn_smul_sectionAlong c hγ (hsm v))
        (hpar (c • v)) (fun t ht ↦ ?_) ⟨le_rfl, hab⟩ (by rw [ha, ha]) ⟨hab, le_rfl⟩
      rw [alongCurveWithin_const_smul, hpar v t ht, smul_zero] }

private theorem covForwardLinearMap_bijective
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) (hab : a ≤ b) :
    Function.Bijective (covForwardLinearMap cov hγ hab) := by
  have hinj : Function.Injective (covForwardLinearMap cov hγ hab) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have heq := eq_of_alongCurveWithin_eq_zero_of_contMDiffOn cov hγ
      (exists_parallelSection_Icc cov hγ hab v).choose_spec.2.1
      (contMDiffOn_zero_sectionAlong hγ)
      (exists_parallelSection_Icc cov hγ hab v).choose_spec.2.2
      (fun t _ ↦ alongCurveWithin_zero cov γ (Icc a b) t) ⟨hab, le_rfl⟩ hv ⟨le_rfl, hab⟩
    rwa [(exists_parallelSection_Icc cov hγ hab v).choose_spec.1] at heq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private def covForwardTransport
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) (hab : a ≤ b) :
    TangentSpace I (γ a) ≃ₗ[ℝ] TangentSpace I (γ b) :=
  LinearEquiv.ofBijective (covForwardLinearMap cov hγ hab)
    (covForwardLinearMap_bijective cov hγ hab)

private theorem covForwardTransport_apply
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    covForwardTransport cov hγ hab v = (exists_parallelSection_Icc cov hγ hab v).choose b :=
  LinearEquiv.ofBijective_apply _ v

/-- **Existence of smooth parallel sections on an open neighborhood `(α, β)` of `[a, b]`** inside
an open parameter set `s` where `γ` is smooth. -/
theorem exists_parallelSection_openNhds
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ s) (v : TangentSpace I (γ a)) :
    ∃ α β : ℝ, α < a ∧ b < β ∧ Ioo α β ⊆ s ∧
      ∃ V : ∀ t, TangentSpace I (γ t), V a = v ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Ioo α β) ∧
        ∀ t ∈ Ioo α β, alongCurve cov γ V t = 0 := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hs a (hsub ⟨le_rfl, hab⟩)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hs b (hsub ⟨hab, le_rfl⟩)
  let α := a - δ₁ / 2; let β := b + δ₂ / 2; have hαa : α < a := sub_lt_self a (half_pos hδ₁)
  have hbβ : b < β := lt_add_of_pos_right b (half_pos hδ₂)
  have hIcc_sub : Icc α β ⊆ s := fun t ht ↦ by
    rcases lt_or_ge t a with hta | hat
    · exact hball₁ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1, show α = a - δ₁ / 2 from rfl], by linarith⟩)
    · rcases le_or_gt t b with htb | hbt
      · exact hsub ⟨hat, htb⟩
      · exact hball₂ (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith [ht.2, show β = b + δ₂ / 2 from rfl]⟩)
  have hγ_αa := hγ.mono (fun t (ht : t ∈ Icc α a) ↦ hIcc_sub ⟨ht.1, ht.2.trans (hab.trans hbβ.le)⟩)
  have hγ_αβ := hγ.mono hIcc_sub
  obtain ⟨v₀, hv₀⟩ := (covForwardTransport cov hγ_αa hαa.le).surjective v
  rw [covForwardTransport_apply] at hv₀; have habβ : α ≤ β := hαa.le.trans (hab.trans hbβ.le)
  let V := (exists_parallelSection_Icc cov hγ_αβ habβ v₀).choose; have hV_a : V a = v := by
    have hV_sm := (exists_parallelSection_Icc cov hγ_αβ habβ v₀).choose_spec.2.1
    have hV_par := (exists_parallelSection_Icc cov hγ_αβ habβ v₀).choose_spec.2.2
    have hV_par_αa : ∀ t ∈ Icc α a, alongCurveWithin cov γ V (Icc α a) t = 0 := fun t ht ↦
      alongCurveWithin_mono_Icc_of_contMDiffOn cov hαa.le
        (Icc_subset_Icc_right (hab.trans hbβ.le)) hγ_αβ hV_sm hV_par ht
    have heq := eq_of_alongCurveWithin_eq_zero_of_contMDiffOn cov hγ_αa
      (hV_sm.mono (Icc_subset_Icc_right (hab.trans hbβ.le)))
      (exists_parallelSection_Icc cov hγ_αa hαa.le v₀).choose_spec.2.1 hV_par_αa
      (exists_parallelSection_Icc cov hγ_αa hαa.le v₀).choose_spec.2.2 ⟨le_rfl, hαa.le⟩
      ((exists_parallelSection_Icc cov hγ_αβ habβ v₀).choose_spec.1.trans
        (exists_parallelSection_Icc cov hγ_αa hαa.le v₀).choose_spec.1.symm) ⟨hαa.le, le_rfl⟩
    exact heq.trans hv₀
  refine ⟨α, β, hαa, hbβ, Ioo_subset_Icc_self.trans hIcc_sub, V, hV_a,
    (exists_parallelSection_Icc cov hγ_αβ habβ v₀).choose_spec.2.1.mono Ioo_subset_Icc_self,
    fun t ht ↦ ?_⟩
  rw [← alongCurveWithin_of_mem_nhds cov γ V (Icc_mem_nhds ht.1 ht.2)]
  exact (exists_parallelSection_Icc cov hγ_αβ habβ v₀).choose_spec.2.2 t (Ioo_subset_Icc_self ht)

end Existence

section ParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private def forwardParallelSection (γ : ℝ → M)
    {a b : ℝ} (hab : a ≤ b) (v : TangentSpace I (γ a)) (t : ℝ) : TangentSpace I (γ t) :=
  let _ := Classical.propDecidable (ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
  if hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b) then
    let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    (exists_parallelSection_Icc g.leviCivitaConnection hγ hab v).choose t
  else (v : E)

private def forwardParallelTransport (γ : ℝ → M)
    {a b : ℝ} (hab : a ≤ b) : TangentSpace I (γ a) ≃ₗ[ℝ] TangentSpace I (γ b) :=
  let _ := Classical.propDecidable (ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
  if hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b) then
    let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    covForwardTransport g.leviCivitaConnection hγ hab
  else
    { toFun := fun v ↦ (v : E), invFun := fun v ↦ (v : E),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem forwardParallelSection_of_contMDiffOn {γ : ℝ → M}
    {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) (hab : a ≤ b)
    (v : TangentSpace I (γ a)) (t : ℝ) :
    forwardParallelSection g γ hab v t =
      (let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
       (exists_parallelSection_Icc g.leviCivitaConnection hγ hab v).choose t) := by
  let _ := Classical.propDecidable (ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)); exact dite_eq_left hγ

private theorem forwardParallelSection_of_not {γ : ℝ → M}
    {a b : ℝ} (hγ : ¬ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) (hab : a ≤ b)
    (v : TangentSpace I (γ a)) (t : ℝ) : forwardParallelSection g γ hab v t = (v : E) := by
  let _ := Classical.propDecidable (ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)); exact dite_eq_right hγ

private theorem forwardParallelSection_apply_left (γ : ℝ → M)
    {a b : ℝ} (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    forwardParallelSection g γ hab v a = v := by
  by_cases hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)
  · rw [forwardParallelSection_of_contMDiffOn g hγ]
    let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    exact (exists_parallelSection_Icc g.leviCivitaConnection hγ hab v).choose_spec.1
  · exact forwardParallelSection_of_not g hγ hab v a

private theorem forwardParallelSection_apply_right (γ : ℝ → M)
    {a b : ℝ} (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    forwardParallelSection g γ hab v b = forwardParallelTransport g γ hab v := by
  let _ := Classical.propDecidable (ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
  by_cases hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)
  · rw [forwardParallelSection_of_contMDiffOn g hγ, forwardParallelTransport, dite_eq_left hγ]
    let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    exact (covForwardTransport_apply g.leviCivitaConnection hγ hab v).symm
  · rw [forwardParallelSection_of_not g hγ hab v b, forwardParallelTransport, dite_eq_right hγ]; rfl

private theorem contMDiffOn_forwardParallelSection {γ : ℝ → M}
    {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) (hab : a ≤ b) (v : TangentSpace I (γ a)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (forwardParallelSection g γ hab v t)) (Icc a b) := by
  let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have heq : (fun t ↦ TotalSpace.mk' E (γ t) (forwardParallelSection g γ hab v t)) =
      (fun t ↦ TotalSpace.mk' E (γ t)
        ((exists_parallelSection_Icc g.leviCivitaConnection hγ hab v).choose t)) :=
    funext fun t ↦
      congrArg (TotalSpace.mk' E (γ t)) (forwardParallelSection_of_contMDiffOn g hγ hab v t)
  rw [heq]; exact (exists_parallelSection_Icc g.leviCivitaConnection hγ hab v).choose_spec.2.1

private theorem alongCurveWithin_forwardParallelSection {γ : ℝ → M}
    {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b)) (hab : a ≤ b)
    (v : TangentSpace I (γ a)) {t : ℝ} (ht : t ∈ Icc a b) :
    alongCurveWithin g.leviCivitaConnection γ
      (forwardParallelSection g γ hab v) (Icc a b) t = 0 := by
  let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have heq : forwardParallelSection g γ hab v =
      (exists_parallelSection_Icc g.leviCivitaConnection hγ hab v).choose :=
    funext fun s ↦ forwardParallelSection_of_contMDiffOn g hγ hab v s
  rw [heq]; exact (exists_parallelSection_Icc g.leviCivitaConnection hγ hab v).choose_spec.2.2 t ht

/-- **Canonical Levi-Civita parallel transport linear equivalence** along a curve `γ` from `a`
to `b` for arbitrary `a b : ℝ`. -/
def curveParallelTransport (γ : ℝ → M) (a b : ℝ) :
    TangentSpace I (γ a) ≃ₗ[ℝ] TangentSpace I (γ b) :=
  if hab : a ≤ b then forwardParallelTransport g γ hab
  else (forwardParallelTransport g γ (le_of_not_ge hab)).symm

/-- **Canonical parallel tangent section** along a curve `γ` between `a` and `b` taking value `v`
at `a`. -/
def curveParallelSection (γ : ℝ → M) (a b : ℝ) (v : TangentSpace I (γ a)) (t : ℝ) :
    TangentSpace I (γ t) :=
  if hab : a ≤ b then forwardParallelSection g γ hab v t
  else forwardParallelSection g γ (le_of_not_ge hab)
    ((forwardParallelTransport g γ (le_of_not_ge hab)).symm v) t

theorem curveParallelTransport_def (γ : ℝ → M) (a b : ℝ) :
    (curveParallelTransport g γ a b : TangentSpace I (γ a) → TangentSpace I (γ b)) =
      fun v ↦ curveParallelSection g γ a b v b := by
  funext v; dsimp only [curveParallelTransport, curveParallelSection]; split_ifs with hab
  · exact (forwardParallelSection_apply_right g γ hab v).symm
  · exact (forwardParallelSection_apply_left g γ (le_of_not_ge hab)
      ((forwardParallelTransport g γ (le_of_not_ge hab)).symm v)).symm

@[simp, grind =] theorem curveParallelTransport_apply (γ : ℝ → M) (a b : ℝ)
    (v : TangentSpace I (γ a)) :
    curveParallelTransport g γ a b v = curveParallelSection g γ a b v b :=
  congrFun (curveParallelTransport_def g γ a b) v

@[simp, grind =] theorem curveParallelTransport_self (γ : ℝ → M) (a : ℝ) :
    curveParallelTransport g γ a a = LinearEquiv.refl ℝ (TangentSpace I (γ a)) := by
  rw [curveParallelTransport, dite_eq_left (le_refl a)]
  ext v; rw [← forwardParallelSection_apply_right]
  simpa using forwardParallelSection_apply_left g γ (le_refl a) v

@[simp, grind =] theorem curveParallelSection_apply_left (γ : ℝ → M) (a b : ℝ)
    (v : TangentSpace I (γ a)) : curveParallelSection g γ a b v a = v := by
  dsimp only [curveParallelSection]; split_ifs with hab
  · exact forwardParallelSection_apply_left g γ hab v
  · rw [forwardParallelSection_apply_right]
    exact (forwardParallelTransport g γ (le_of_not_ge hab)).apply_symm_apply v

/-- Evaluating the canonical parallel section at `b` gives the parallel transport of `v`. -/
theorem curveParallelSection_apply_right (γ : ℝ → M) (a b : ℝ) (v : TangentSpace I (γ a)) :
    curveParallelSection g γ a b v b = curveParallelTransport g γ a b v :=
  (curveParallelTransport_apply g γ a b v).symm

/-- Reversing the endpoints of parallel transport yields the inverse linear equivalence. -/
theorem curveParallelTransport_symm (γ : ℝ → M) (a b : ℝ) :
    (curveParallelTransport g γ a b).symm = curveParallelTransport g γ b a := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [curveParallelTransport, dite_eq_left hab.le, curveParallelTransport,
      dite_eq_right (not_le_of_gt hab)]
  · simp only [curveParallelTransport_self, LinearEquiv.refl_symm]
  · rw [curveParallelTransport, dite_eq_right (not_le_of_gt hba), curveParallelTransport,
      dite_eq_left hba.le, LinearEquiv.symm_symm]

/-- Smoothness of `curveParallelSection g γ a b v` on `uIcc a b` whenever `γ` is smooth on
`uIcc a b`. -/
theorem contMDiffOn_curveParallelSection {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (uIcc a b)) (v : TangentSpace I (γ a)) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveParallelSection g γ a b v t)) (uIcc a b) := by
  by_cases hab : a ≤ b
  · rw [uIcc_of_le hab] at hγ ⊢
    have heq : (fun t ↦ TotalSpace.mk' E (γ t) (curveParallelSection g γ a b v t)) =
        (fun t ↦ TotalSpace.mk' E (γ t) (forwardParallelSection g γ hab v t)) :=
      funext fun t ↦ congrArg (TotalSpace.mk' E (γ t)) (dite_eq_left hab)
    rw [heq]; exact contMDiffOn_forwardParallelSection g hγ hab v
  · have hba : b ≤ a := le_of_not_ge hab; rw [uIcc_of_ge hba] at hγ ⊢
    have heq : (fun t ↦ TotalSpace.mk' E (γ t) (curveParallelSection g γ a b v t)) =
        (fun t ↦ TotalSpace.mk' E (γ t)
          (forwardParallelSection g γ hba ((forwardParallelTransport g γ hba).symm v) t)) :=
      funext fun t ↦ congrArg (TotalSpace.mk' E (γ t)) (dite_eq_right hab)
    rw [heq]; exact contMDiffOn_forwardParallelSection g hγ hba _

/-- Vanishing of the Levi-Civita covariant derivative of `curveParallelSection g γ a b v` on
`uIcc a b` whenever `γ` is smooth on `uIcc a b`. -/
theorem alongCurveWithin_curveParallelSection {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (uIcc a b)) (v : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ uIcc a b) :
    alongCurveWithin g.leviCivitaConnection γ
      (curveParallelSection g γ a b v) (uIcc a b) t = 0 := by
  by_cases hab : a ≤ b
  · rw [uIcc_of_le hab] at hγ ht ⊢
    have heq : curveParallelSection g γ a b v = forwardParallelSection g γ hab v :=
      funext fun _ ↦ dite_eq_left hab
    rw [heq]; exact alongCurveWithin_forwardParallelSection g hγ hab v ht
  · have hba : b ≤ a := le_of_not_ge hab; rw [uIcc_of_ge hba] at hγ ht ⊢
    have heq : curveParallelSection g γ a b v =
        forwardParallelSection g γ hba ((forwardParallelTransport g γ hba).symm v) :=
      funext fun _ ↦ dite_eq_right hab
    rw [heq]; exact alongCurveWithin_forwardParallelSection g hγ hba _ ht

/-- Along `uIcc a b`, the canonical parallel section at `t` equals parallel transport from `a`
to `t`. -/
theorem curveParallelSection_eq_curveParallelTransport {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (uIcc a b)) (v : TangentSpace I (γ a))
    {t : ℝ} (ht : t ∈ uIcc a b) :
    curveParallelSection g γ a b v t = curveParallelTransport g γ a t v := by
  let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hsub : Icc (min a t) (max a t) ⊆ uIcc a b := uIcc_subset_uIcc_left ht
  have hγ_u : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (uIcc a t) := hγ.mono hsub
  have heq := eq_of_alongCurveWithin_eq_zero_of_contMDiffOn g.leviCivitaConnection (hγ.mono hsub)
    ((contMDiffOn_curveParallelSection g hγ v).mono hsub)
    (contMDiffOn_curveParallelSection g hγ_u v)
    (fun s hs ↦ alongCurveWithin_mono_Icc_of_contMDiffOn g.leviCivitaConnection min_le_max hsub hγ
      (contMDiffOn_curveParallelSection g hγ v)
      (fun r hr ↦ alongCurveWithin_curveParallelSection g hγ v hr) hs)
    (fun s hs ↦ alongCurveWithin_curveParallelSection g hγ_u v hs)
    left_mem_uIcc (by simp only [curveParallelSection_apply_left]) right_mem_uIcc
  exact heq.trans (curveParallelSection_apply_right g γ a t v)

private theorem curveParallelTransport_trans_forward {γ : ℝ → M}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a c)) :
    (curveParallelTransport g γ a b).trans (curveParallelTransport g γ b c) =
      curveParallelTransport g γ a c := by
  ext v; simp only [LinearEquiv.trans_apply]; have hac : a ≤ c := hab.trans hbc
  have hγ_u : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (uIcc a c) := by rwa [uIcc_of_le hac]
  have hVb := curveParallelSection_eq_curveParallelTransport g hγ_u v
    (by rw [uIcc_of_le hac]; exact ⟨hab, hbc⟩)
  let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have hsub : Icc b c ⊆ uIcc a c := by rw [uIcc_of_le hac]; exact Icc_subset_Icc_left hab
  have hγ_bc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (uIcc b c) := hγ_u.mono (by rwa [uIcc_of_le hbc])
  have hV₁_par : ∀ t ∈ Icc b c,
      alongCurveWithin g.leviCivitaConnection γ (curveParallelSection g γ a c v) (Icc b c) t = 0 :=
    fun t ht ↦ alongCurveWithin_mono_Icc_of_contMDiffOn g.leviCivitaConnection hbc hsub hγ_u
      (contMDiffOn_curveParallelSection g hγ_u v)
      (fun r hr ↦ alongCurveWithin_curveParallelSection g hγ_u v hr) ht
  have hV₂_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t)
        (curveParallelSection g γ b c (curveParallelTransport g γ a b v) t)) (Icc b c) := by
    rw [← uIcc_of_le hbc]; exact contMDiffOn_curveParallelSection g hγ_bc _
  have hV₂_par : ∀ t ∈ Icc b c,
      alongCurveWithin g.leviCivitaConnection γ
        (curveParallelSection g γ b c (curveParallelTransport g γ a b v)) (Icc b c) t = 0 :=
    fun t ht ↦ by
      rw [← uIcc_of_le hbc] at ht ⊢; exact alongCurveWithin_curveParallelSection g hγ_bc _ ht
  have heq := eq_of_alongCurveWithin_eq_zero_of_contMDiffOn g.leviCivitaConnection
    (by rw [← uIcc_of_le hbc]; exact hγ_bc)
    ((contMDiffOn_curveParallelSection g hγ_u v).mono hsub) hV₂_smooth hV₁_par hV₂_par
    ⟨le_rfl, hbc⟩ (by rw [curveParallelSection_apply_left, hVb]) ⟨hbc, le_rfl⟩
  rw [curveParallelSection_apply_right, curveParallelSection_apply_right] at heq; exact heq.symm

/-- **Cocycle (groupoid) law for parallel transport** along a curve smooth on
`[min a (min b c), max a (max b c)]`, valid for arbitrary orderings of `a, b, c : ℝ`. -/
theorem curveParallelTransport_trans_of_contMDiffOn {γ : ℝ → M} (a b c : ℝ)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (min a (min b c)) (max a (max b c)))) :
    (curveParallelTransport g γ a b).trans (curveParallelTransport g γ b c) =
      curveParallelTransport g γ a c := by
  have hfwd : ∀ {x y z : ℝ}, x ≤ y → y ≤ z →
      Icc x z ⊆ Icc (min a (min b c)) (max a (max b c)) →
      (curveParallelTransport g γ x y).trans (curveParallelTransport g γ y z) =
        curveParallelTransport g γ x z :=
    fun hxy hyz hsub ↦ curveParallelTransport_trans_forward g hxy hyz (hγ.mono hsub)
  have hsub_all : ∀ {x z : ℝ}, (x = a ∨ x = b ∨ x = c) → (z = a ∨ z = b ∨ z = c) →
      Icc x z ⊆ Icc (min a (min b c)) (max a (max b c)) := fun hx hz s hs ↦ by
    simp only [mem_Icc, min_le_iff, le_max_iff] at hs ⊢
    rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;> exact ⟨by tauto, by tauto⟩
  have hsymm : ∀ x y : ℝ, curveParallelTransport g γ x y = (curveParallelTransport g γ y x).symm :=
    fun x y ↦ (curveParallelTransport_symm g γ y x).symm
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb
  · exact hfwd hab hbc (hsub_all (Or.inl rfl) (Or.inr (Or.inr rfl)))
  · rcases le_total a c with hac | hca
    · have h1 := hfwd hac hcb (hsub_all (Or.inl rfl) (Or.inr (Or.inl rfl)))
      rw [hsymm b c, ← h1]; ext v; simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    · have h1 := hfwd hca hab (hsub_all (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
      have h2 : (curveParallelTransport g γ b a).trans (curveParallelTransport g γ a c) =
          curveParallelTransport g γ b c := by
        rw [hsymm b a, hsymm a c, hsymm b c, ← LinearEquiv.trans_symm, h1]
      rw [hsymm a b, ← h2]; ext v; simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  · rcases le_total a c with hac | hca
    · have h1 := hfwd hba hac (hsub_all (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
      rw [hsymm a b, ← h1]; ext v; simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    · have h1 := hfwd hbc hca (hsub_all (Or.inr (Or.inl rfl)) (Or.inl rfl))
      rw [hsymm a b, ← h1, LinearEquiv.trans_symm, hsymm a c]; ext v
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  · have h1 := hfwd hcb hba (hsub_all (Or.inr (Or.inr rfl)) (Or.inl rfl))
    rw [hsymm a b, hsymm b c, hsymm a c, ← LinearEquiv.trans_symm, h1]

/-- **Cocycle (groupoid) law for parallel transport** along a smooth curve `γ` for arbitrary
`a b c : ℝ`. -/
theorem curveParallelTransport_trans {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b c : ℝ) :
    (curveParallelTransport g γ a b).trans (curveParallelTransport g γ b c) =
      curveParallelTransport g γ a c :=
  curveParallelTransport_trans_of_contMDiffOn g a b c hγ.contMDiffOn

private theorem apply_curveParallelTransport_forward {γ : ℝ → M}
    {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (v w : TangentSpace I (γ a)) :
    g (γ b) (curveParallelTransport g γ a b v) (curveParallelTransport g γ a b w) =
      g (γ a) v w := by
  have hγ_u : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (uIcc a b) := by rwa [uIcc_of_le hab]
  have hdiff : ∀ u, ∀ t ∈ Icc a b, DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) γ (curveParallelSection g γ a b u) (γ t)) (Icc a b) t :=
    fun u t ht ↦ by
      rw [← uIcc_of_le hab] at ht ⊢; exact differentiableWithinAt_sectionCoord γ _
        ((contMDiffOn_curveParallelSection g hγ_u u t ht).mdifferentiableWithinAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hpar : ∀ u, ∀ t ∈ Icc a b, alongCurveWithin g.leviCivitaConnection γ
      (curveParallelSection g γ a b u) (Icc a b) t = 0 := fun u t ht ↦ by
    rw [← uIcc_of_le hab] at ht ⊢; exact alongCurveWithin_curveParallelSection g hγ_u u ht
  have heq := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.apply_eq_of_alongCurveWithin_eq_zero isPreconnected_Icc (hγ.mdifferentiableOn (by simp))
      (hdiff v) (hdiff w) (hpar v) (hpar w) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  simp only [curveParallelSection_apply_left, curveParallelSection_apply_right] at heq
  exact heq.symm

end ParallelTransport

end PseudoRiemannian

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

open Bundle Filter Manifold PseudoRiemannian Set
open scoped ContDiff Manifold Topology

section MetricInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Metric preservation under parallel transport** along a curve smooth on `uIcc a b`. -/
theorem apply_curveParallelTransport_of_contMDiffOn {γ : ℝ → M}
    (a b : ℝ) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (uIcc a b)) (v w : TangentSpace I (γ a)) :
    g (γ b) (curveParallelTransport g γ a b v) (curveParallelTransport g γ a b w) =
      g (γ a) v w := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hγ; exact apply_curveParallelTransport_forward g hab hγ v w
  · rw [uIcc_of_ge hba] at hγ
    have h1 := apply_curveParallelTransport_forward g hba hγ
      (curveParallelTransport g γ a b v) (curveParallelTransport g γ a b w)
    rw [← curveParallelTransport_symm g γ a b, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply] at h1; exact h1.symm

/-- **Metric preservation under parallel transport** along a smooth curve `γ` for arbitrary
`a b : ℝ`. -/
theorem apply_curveParallelTransport {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) (v w : TangentSpace I (γ a)) :
    g (γ b) (curveParallelTransport g γ a b v) (curveParallelTransport g γ a b w) =
      g (γ a) v w :=
  g.apply_curveParallelTransport_of_contMDiffOn a b hγ.contMDiffOn v w

/-- Parallel transport preserves spacelike tangent vectors. -/
theorem isSpacelikeAt_curveParallelTransport_iff {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) (v : TangentSpace I (γ a)) :
    g.IsSpacelikeAt (γ b) (curveParallelTransport g γ a b v) ↔ g.IsSpacelikeAt (γ a) v := by
  simp only [ContMDiffNondegenerateMetric.isSpacelikeAt_iff,
    g.apply_curveParallelTransport hγ a b v v]

/-- Parallel transport preserves timelike tangent vectors. -/
theorem isTimelikeAt_curveParallelTransport_iff {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) (v : TangentSpace I (γ a)) :
    g.IsTimelikeAt (γ b) (curveParallelTransport g γ a b v) ↔ g.IsTimelikeAt (γ a) v := by
  simp only [ContMDiffNondegenerateMetric.isTimelikeAt_iff,
    g.apply_curveParallelTransport hγ a b v v]

/-- Parallel transport preserves null (lightlike) tangent vectors. -/
theorem isNullAt_curveParallelTransport_iff {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) (v : TangentSpace I (γ a)) :
    g.IsNullAt (γ b) (curveParallelTransport g γ a b v) ↔ g.IsNullAt (γ a) v := by
  simp only [ContMDiffNondegenerateMetric.isNullAt_iff,
    g.apply_curveParallelTransport hγ a b v v]

/-- Parallel transport preserves non-null tangent vectors. -/
theorem isNonNullAt_curveParallelTransport_iff {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a b : ℝ) (v : TangentSpace I (γ a)) :
    g.IsNonNullAt (γ b) (curveParallelTransport g γ a b v) ↔ g.IsNonNullAt (γ a) v := by
  simp only [ContMDiffNondegenerateMetric.isNonNullAt_iff,
    g.apply_curveParallelTransport hγ a b v v]

end MetricInvariance

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace PseudoRiemannian

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private theorem contMDiffAt_curveParallelTransport_self {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a : ℝ) (v : TangentSpace I (γ a)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveParallelTransport g γ a t v)) a := by
  let _ := g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  obtain ⟨α, β, hαa, haβ, -, W, hWa, hW_smooth, hW_par⟩ :=
    exists_parallelSection_openNhds g.leviCivitaConnection isOpen_univ hγ.contMDiffOn
      (le_refl a) (subset_univ _) v
  have hW_par' : ∀ s ∈ Ioo α β,
      alongCurveWithin g.leviCivitaConnection γ W (Ioo α β) s = 0 := fun s hs ↦ by
    rw [alongCurveWithin_of_mem_nhds g.leviCivitaConnection γ W (isOpen_Ioo.mem_nhds hs)]
    exact hW_par s hs
  have heq : (fun t ↦ TotalSpace.mk' E (γ t) (curveParallelTransport g γ a t v)) =ᶠ[𝓝 a]
      (fun t ↦ TotalSpace.mk' E (γ t) (W t)) := by
    filter_upwards [Ioo_mem_nhds hαa haβ] with t ht
    refine congrArg (TotalSpace.mk' E (γ t)) ?_
    have hsub : Icc (min a t) (max a t) ⊆ Ioo α β := fun s hs ↦
      ⟨(lt_min hαa ht.1).trans_le hs.1, hs.2.trans_lt (max_lt haβ ht.2)⟩
    have hγ_u : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (uIcc a t) := hγ.contMDiffOn.mono (subset_univ _)
    have heq' := eq_of_alongCurveWithin_eq_zero_of_contMDiffOn g.leviCivitaConnection
      hγ.contMDiffOn (contMDiffOn_curveParallelSection g hγ_u v) (hW_smooth.mono hsub)
      (fun s hs ↦ alongCurveWithin_curveParallelSection g hγ_u v hs)
      (fun s hs ↦ alongCurveWithin_mono_Icc_of_contMDiffOn g.leviCivitaConnection min_le_max hsub
        (hγ.contMDiffOn.mono (subset_univ _)) hW_smooth hW_par' hs)
      left_mem_uIcc (by rw [curveParallelSection_apply_left, hWa]) right_mem_uIcc
    rwa [curveParallelSection_apply_right] at heq'
  exact (hW_smooth.contMDiffAt (Ioo_mem_nhds hαa haβ)).congr_of_eventuallyEq heq

/-- **Smoothness of parallel transport** into `TangentBundle I M` as a function of `t : ℝ`. -/
theorem contMDiff_curveParallelTransport {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a : ℝ) (v : TangentSpace I (γ a)) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveParallelTransport g γ a t v)) := fun t₀ ↦ by
  have heq : (fun t ↦ TotalSpace.mk' E (γ t) (curveParallelTransport g γ a t v)) =
      (fun t ↦ TotalSpace.mk' E (γ t)
        (curveParallelTransport g γ t₀ t (curveParallelTransport g γ a t₀ v))) := by
    funext t; rw [← LinearEquiv.trans_apply, curveParallelTransport_trans g hγ a t₀ t]
  rw [heq]
  exact contMDiffAt_curveParallelTransport_self g hγ t₀ (curveParallelTransport g γ a t₀ v)

/-- **Continuity of parallel transport** in `TangentBundle I M` as `t → a`. -/
theorem tendsto_curveParallelTransport {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (a : ℝ) (v : TangentSpace I (γ a)) :
    Tendsto (fun t ↦ TotalSpace.mk' E (γ t) (curveParallelTransport g γ a t v))
      (𝓝 a) (𝓝 (TotalSpace.mk' E (γ a) v)) := by
  have hcont := (contMDiffAt_curveParallelTransport_self g hγ a v).continuousAt
  simpa only [ContinuousAt, curveParallelTransport_self, LinearEquiv.refl_apply] using hcont

end Regularity

end PseudoRiemannian

end
