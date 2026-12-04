module

public import PaperLib.Analysis.MetricGraph.MorseHopf
public import PaperLib.Analysis.MetricGraph.StarGraphH1
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Classical Kirchhoff NLS Solutions, Integration by Parts, and Quadratic Forms

This module develops classical $C^2$ Kirchhoff solutions to the stationary nonlinear Schrödinger
equation $-u'' + \lambda u = \rho |u|^{p-2} u$ on finite metric graphs together with their
linearized quadratic form and variational Morse index:

1. **Outgoing derivatives and classical solutions**: `MetricGraph.outgoingDeriv`,
   `MetricGraph.IsKirchhoffNLSSolution`, compact integration by parts (`ibp_compact`), automatic
   ray-derivative decay (`tendsto_deriv_ray_zero_of_isGraphH1`), and global integration by parts
   (`ibp_self`).
2. **Linearized NLS quadratic form and Morse index**: `MetricGraph.nlsQuadForm`,
   `MetricGraph.nlsMorseIndex`, quadratic scaling (`nlsQuadForm_smul`), and disjoint-support
   additivity (`nlsQuadForm_add_of_disjoint_support_of_integrable`,
   `nlsQuadForm_add_of_disjoint_support`).

## Main declarations

- `MetricGraph.outgoingDeriv`, `MetricGraph.IsKirchhoffNLSSolution`,
  `MetricGraph.IsKirchhoffNLSSolution.ibp_compact`,
  `MetricGraph.IsKirchhoffNLSSolution.tendsto_deriv_ray_zero_of_isGraphH1`,
  `MetricGraph.IsKirchhoffNLSSolution.ibp_self`
- `MetricGraph.nlsQuadForm`, `MetricGraph.nlsQuadForm_zero`, `MetricGraph.nlsMorseIndex`,
  `MetricGraph.nlsQuadForm_smul`, `MetricGraph.nlsQuadForm_add_of_disjoint_support_of_integrable`,
  `MetricGraph.nlsQuadForm_add_of_disjoint_support`

## Source correspondence

- Chang--Jeanjean--Soave, *Ann. Inst. H. Poincaré C Anal. Non Linéaire* 40 (2023), 711--740:
  - `\label{def: morse}`: `MetricGraph.nlsQuadForm`, `MetricGraph.nlsMorseIndex`.
  - Section 4 (`\label{sec: blow-up}`), Kirchhoff NLS identity:
    `MetricGraph.IsKirchhoffNLSSolution.ibp_self`.
-/

@[expose] public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### 1. Classical $C^2$ Kirchhoff NLS solutions and integration by parts -/

section KirchhoffNLS

variable {V BEdge Ray : Type*}

/-- Outgoing derivative $\partial_h u(v)$ along an incident half-edge `h : G.IncidHalfEdge v`. -/
noncomputable def outgoingDeriv (G : MetricGraph V BEdge Ray) (u : G.Point → ℝ) {v : V} :
    G.IncidHalfEdge v → ℝ
  | .outEdge e _ => derivWithin (fun t ↦ u (G.edgeMap e t)) (Icc 0 (G.edgeLen e)) 0
  | .inEdge e _ => -derivWithin (fun t ↦ u (G.edgeMap e t)) (Icc 0 (G.edgeLen e)) (G.edgeLen e)
  | .ray r _ => derivWithin (fun t ↦ u (G.rayMap r t)) (Ici 0) 0

lemma outgoingDeriv_def (G : MetricGraph V BEdge Ray) (u : G.Point → ℝ) {v : V}
    (h : G.IncidHalfEdge v) : G.outgoingDeriv u h = match h with
      | .outEdge e _ => derivWithin (fun t ↦ u (G.edgeMap e t)) (Icc 0 (G.edgeLen e)) 0
      | .inEdge e _ =>
          -derivWithin (fun t ↦ u (G.edgeMap e t)) (Icc 0 (G.edgeLen e)) (G.edgeLen e)
      | .ray r _ => derivWithin (fun t ↦ u (G.rayMap r t)) (Ici 0) 0 := by cases h <;> rfl

@[simp, grind =]
lemma outgoingDeriv_outEdge (G : MetricGraph V BEdge Ray) (u : G.Point → ℝ) {v : V}
    (e : BEdge) (he : G.src e = v) : G.outgoingDeriv u (.outEdge e he) =
      derivWithin (fun t ↦ u (G.edgeMap e t)) (Icc 0 (G.edgeLen e)) 0 := rfl

@[simp, grind =]
lemma outgoingDeriv_inEdge (G : MetricGraph V BEdge Ray) (u : G.Point → ℝ) {v : V}
    (e : BEdge) (he : G.tgt e = v) : G.outgoingDeriv u (.inEdge e he) =
      -derivWithin (fun t ↦ u (G.edgeMap e t)) (Icc 0 (G.edgeLen e)) (G.edgeLen e) := rfl

@[simp, grind =]
lemma outgoingDeriv_ray (G : MetricGraph V BEdge Ray) (u : G.Point → ℝ) {v : V}
    (r : Ray) (hr : G.rayOrigin r = v) :
    G.outgoingDeriv u (.ray r hr) = derivWithin (fun t ↦ u (G.rayMap r t)) (Ici 0) 0 := rfl

/-- Classical $C^2$ Kirchhoff solution of $-u'' + \lambda u = \rho |u|^{p-2} u$ on `G`. -/
structure IsKirchhoffNLSSolution (G : MetricGraph V BEdge Ray) [Finite BEdge] [Finite Ray]
    [Fact G.IsPreconnected] (p lam rho : ℝ) (u : G.Point → ℝ) : Prop where
  /-- Global continuity of `u` across vertices. -/
  continuous : Continuous u
  /-- Edgewise $C^2$ regularity on `[0, G.edgeLen e]`. -/
  contDiffOn_edge :
    ∀ e : BEdge, ContDiffOn ℝ 2 (fun t ↦ u (G.edgeMap e t)) (Icc 0 (G.edgeLen e))
  /-- Raywise $C^2$ regularity on `[0, +∞)`. -/
  contDiffOn_ray : ∀ r : Ray, ContDiffOn ℝ 2 (fun t ↦ u (G.rayMap r t)) (Ici 0)
  /-- Classical stationary NLS ODE along every bounded edge. -/
  ode_edge : ∀ e : BEdge, ∀ t ∈ Icc 0 (G.edgeLen e),
    -derivWithin (derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)))
      (Icc 0 (G.edgeLen e)) t + lam * u (G.edgeMap e t) =
      rho * |u (G.edgeMap e t)| ^ (p - 2) * u (G.edgeMap e t)
  /-- Classical stationary NLS ODE along every unbounded ray. -/
  ode_ray : ∀ r : Ray, ∀ t ∈ Ici (0 : ℝ),
    -derivWithin (derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0)) (Ici 0) t +
      lam * u (G.rayMap r t) = rho * |u (G.rayMap r t)| ^ (p - 2) * u (G.rayMap r t)
  /-- Kirchhoff vertex condition: sum of outgoing half-edge derivatives vanishes at each vertex. -/
  kirchhoff : ∀ v : V,
    @Finset.sum (G.IncidHalfEdge v) ℝ _ (@Finset.univ _ (Fintype.ofFinite _))
      (fun h ↦ G.outgoingDeriv u h) = 0

private lemma sum_filter_eq_subtype {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) : (∑ i : {i : ι // p i}, f i.1) = ∑ i ∈ Finset.univ.filter p, f i :=
  (Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f).symm

private lemma sum_vertex_fiber {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V]
    (w : V → ℝ) (ep : ι → V) (val : ι → ℝ) :
    (∑ v : V, w v * ∑ i ∈ Finset.univ.filter (fun i ↦ ep i = v), val i) =
      ∑ i : ι, val i * w (ep i) := by
  simp_rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_).trans
    ((Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).trans
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))
  rw [(Finset.mem_filter.mp hi).2]

private lemma sum_boundary_eq_neg_sum_vertices [Finite V] [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) (u φ : G.Point → ℝ) :
    let _ := Fintype.ofFinite V
    (∑ e : BEdge, (derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) (G.edgeLen e) *
          φ (.vertex (G.tgt e)) -
        derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) 0 *
          φ (.vertex (G.src e)))) +
      (∑ r : Ray,
        (-derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0 * φ (.vertex (G.rayOrigin r)))) =
      -∑ v : V, φ (.vertex v) * @Finset.sum (G.IncidHalfEdge v) ℝ _
        (@Finset.univ _ (Fintype.ofFinite _)) (fun h ↦ G.outgoingDeriv u h) := by
  classical
  intro _
  have hv_sum (v : V) : (@Finset.sum (G.IncidHalfEdge v) ℝ _ (@Finset.univ _ (Fintype.ofFinite _))
        fun h ↦ G.outgoingDeriv u h) =
      (∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
          derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) 0) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
          derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) (G.edgeLen e)) +
        (∑ r ∈ Finset.univ.filter (fun r ↦ G.rayOrigin r = v),
          derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0) := by
    let _ : Fintype (G.IncidHalfEdge v) := Fintype.ofFinite _
    rw [← Equiv.sum_comp (G.incidHalfEdgeEquivSum v).symm, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    have h1 : (∑ x : {e : BEdge // G.src e = v},
        G.outgoingDeriv u ((G.incidHalfEdgeEquivSum v).symm (.inl x))) =
        ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
          derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) 0 := by
      simp only [incidHalfEdgeEquivSum_symm_inl, outgoingDeriv_outEdge]
      exact sum_filter_eq_subtype (fun e ↦ G.src e = v)
        (fun e ↦ derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) 0)
    have h2 : (∑ x : {e : BEdge // G.tgt e = v},
        G.outgoingDeriv u ((G.incidHalfEdgeEquivSum v).symm (.inr (.inl x)))) =
        -∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
          derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) (G.edgeLen e) := by
      simp only [incidHalfEdgeEquivSum_symm_inr_inl, outgoingDeriv_inEdge, Finset.sum_neg_distrib]
      exact neg_inj.mpr (sum_filter_eq_subtype (fun e ↦ G.tgt e = v)
        (fun e ↦ derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) (G.edgeLen e)))
    have h3 : (∑ x : {r : Ray // G.rayOrigin r = v},
        G.outgoingDeriv u ((G.incidHalfEdgeEquivSum v).symm (.inr (.inr x)))) =
        ∑ r ∈ Finset.univ.filter (fun r ↦ G.rayOrigin r = v),
          derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0 := by
      simp only [incidHalfEdgeEquivSum_symm_inr_inr, outgoingDeriv_ray]
      exact sum_filter_eq_subtype (fun r ↦ G.rayOrigin r = v)
        (fun r ↦ derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0)
    rw [h1, h2, h3, sub_eq_add_neg, add_assoc]
  simp_rw [hv_sum, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_vertex_fiber (fun v ↦ φ (.vertex v)) G.src
      (fun e ↦ derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) 0),
    sum_vertex_fiber (fun v ↦ φ (.vertex v)) G.tgt
      (fun e ↦ derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) (G.edgeLen e)),
    sum_vertex_fiber (fun v ↦ φ (.vertex v)) G.rayOrigin
      (fun r ↦ derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0)]
  simp only [Finset.sum_neg_distrib, neg_mul]; ring

private lemma ode_ibp_zero_right {f ψ g : ℝ → ℝ} {S : Set ℝ} {b p lam rho : ℝ} (hb : 0 < b)
    (hsub : Icc 0 b ⊆ S) (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ 2 f S)
    (hψ_cont : ContinuousOn ψ (Icc 0 b)) (hg : MemLp g 2 (volume.restrict (Ioo 0 b)))
    (hftc : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, ψ y - ψ x = ∫ t in x..y, g t)
    (hode : ∀ t ∈ Icc 0 b, -derivWithin (derivWithin f S) S t + lam * f t =
      rho * |f t| ^ (p - 2) * f t) :
    IntegrableOn (fun t ↦ deriv f t * deriv ψ t) (Ioo 0 b) volume ∧
      IntegrableOn (fun t ↦ f t * ψ t) (Ioo 0 b) volume ∧
      IntegrableOn (fun t ↦ rho * (|f t| ^ (p - 2) * f t * ψ t)) (Ioo 0 b) volume ∧
      (∫ t in Ioo 0 b, deriv f t * deriv ψ t) + lam * (∫ t in Ioo 0 b, f t * ψ t) -
        rho * (∫ t in Ioo 0 b, |f t| ^ (p - 2) * f t * ψ t) =
      derivWithin f S b * ψ b - derivWithin f S 0 * ψ 0 := by
  let f' : ℝ → ℝ := derivWithin f S; let f'' : ℝ → ℝ := derivWithin f' S
  have hf'C1 : ContDiffOn ℝ 1 f' S := hf.derivWithin hS le_rfl
  have hf''_cont : ContinuousOn f'' S := hf'C1.continuousOn_derivWithin hS le_rfl
  have hf'_diff : DifferentiableOn ℝ f' S := hf'C1.differentiableOn one_ne_zero
  have hf_diff : DifferentiableOn ℝ f S := hf.differentiableOn (by norm_num)
  have hf'_ftc : ∀ x ∈ Icc 0 b, ∀ y ∈ Icc 0 b, f' y - f' x = ∫ t in x..y, f'' t :=
    fun x hx y hy ↦ contDiffOn_one_ftc hS hf'C1 ((uIcc_subset_Icc hx hy).trans hsub)
  have hg_int : IntervalIntegrable g volume 0 b :=
    intervalIntegrable_of_memLp_Ioo hb.le hg (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le)
  have hd_f' : ∀ᵐ t, t ∈ uIoc 0 b → HasDerivAt f' (f'' t) t := by
    filter_upwards [volume.ae_ne b] with t htb hmem
    rw [uIoc_of_le hb.le] at hmem
    have htm : t ∈ Ioo 0 b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
    exact (hf'_diff t (hsub (Ioo_subset_Icc_self htm))).hasDerivWithinAt.hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds htm.1 htm.2) hsub)
  have hd_ψ : ∀ᵐ t, t ∈ uIoc 0 b → HasDerivAt ψ (g t) t := by
    rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hb.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_hasDerivAt_of_ftc_Ioo hb.le hg_int hftc
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (absolutelyContinuousOnInterval_of_ftc hb.le
      ((hf''_cont.mono hsub).intervalIntegrable_of_Icc hb.le) hf'_ftc)
    (absolutelyContinuousOnInterval_of_ftc hb.le hg_int hftc) hd_f' hd_ψ
  have hae_prod : (fun t ↦ deriv f t * deriv ψ t) =ᵐ[volume.restrict (Ioo 0 b)]
      fun t ↦ f' t * g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      deriv_eq_ae_of_ftc_Ioo hb.le hg_int hftc] with t ht hdg
    rw [((hf_diff t (hsub (Ioo_subset_Icc_self ht))).hasDerivWithinAt.hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)).deriv, hdg]
  have hi_deriv : IntegrableOn (fun t ↦ deriv f t * deriv ψ t) (Ioo 0 b) volume :=
    ((hf'C1.continuousOn.mono hsub).memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2 |>.integrable_mul hg).congr hae_prod.symm
  have hLHS : ∫ t in Ioo 0 b, deriv f t * deriv ψ t =
      f' b * ψ b - f' 0 * ψ 0 - ∫ t in Ioo 0 b, f'' t * ψ t := by
    rw [integral_congr_ae hae_prod, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hb.le, hibp, intervalIntegral.integral_of_le hb.le,
      integral_Ioc_eq_integral_Ioo]
  have hi_fψ : IntegrableOn (fun t ↦ f t * ψ t) (Ioo 0 b) volume :=
    (((hf.continuousOn.mono hsub).mul hψ_cont).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hi_f''ψ : IntegrableOn (fun t ↦ -f'' t * ψ t) (Ioo 0 b) volume :=
    (((hf''_cont.mono hsub).neg.mul hψ_cont).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hcomb : (fun t ↦ -f'' t * ψ t + lam * (f t * ψ t)) =ᵐ[volume.restrict (Ioo 0 b)]
      fun t ↦ rho * (|f t| ^ (p - 2) * f t * ψ t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 := congrArg (· * ψ t) (hode t (Ioo_subset_Icc_self ht))
    change (-f'' t + lam * f t) * ψ t = rho * |f t| ^ (p - 2) * f t * ψ t at h1; linarith
  refine ⟨hi_deriv, hi_fψ, (hi_f''ψ.add (hi_fψ.const_mul lam)).congr_fun_ae hcomb, ?_⟩
  have hneg_int : (∫ t in Ioo 0 b, -f'' t * ψ t) = -∫ t in Ioo 0 b, f'' t * ψ t := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hsum : (∫ t in Ioo 0 b, -f'' t * ψ t) + lam * ∫ t in Ioo 0 b, f t * ψ t =
      rho * ∫ t in Ioo 0 b, |f t| ^ (p - 2) * f t * ψ t := by
    rw [← integral_const_mul (μ := volume.restrict (Ioo 0 b)) lam (fun t ↦ f t * ψ t),
      ← integral_add hi_f''ψ (hi_fψ.const_mul lam), integral_congr_ae hcomb, integral_const_mul]
  linarith

private lemma ibp_edge_of_ode [Finite BEdge] [Finite Ray] {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {p lam rho : ℝ} {u ψ : G.Point → ℝ}
    (hsol : G.IsKirchhoffNLSSolution p lam rho u) (hψ : G.IsGraphH1 ψ) (e : BEdge) :
    (∫ t in Ioo 0 (G.edgeLen e),
        deriv (fun s ↦ u (G.edgeMap e s)) t * deriv (fun s ↦ ψ (G.edgeMap e s)) t) +
      lam * (∫ t in Ioo 0 (G.edgeLen e), u (G.edgeMap e t) * ψ (G.edgeMap e t)) -
      rho * (∫ t in Ioo 0 (G.edgeLen e),
        |u (G.edgeMap e t)| ^ (p - 2) * u (G.edgeMap e t) * ψ (G.edgeMap e t)) =
      derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) (G.edgeLen e) *
          ψ (.vertex (G.tgt e)) -
        derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) 0 *
          ψ (.vertex (G.src e)) := by
  obtain ⟨_, hg_lp, hg_ftc, _⟩ := hψ.deriv_edge_ae_eq e
  have hψc : ContinuousOn (fun t ↦ ψ (G.edgeMap e t)) (Icc 0 (G.edgeLen e)) :=
    (hψ.1.comp (G.continuous_edgeMap e)).continuousOn.mono (subset_univ _)
  have hibp := (ode_ibp_zero_right (G.edgeLen_pos e) Subset.rfl
    (uniqueDiffOn_Icc (G.edgeLen_pos e)) (hsol.contDiffOn_edge e) hψc hg_lp hg_ftc
    (hsol.ode_edge e)).2.2.2
  simpa only [G.edgeMap_zero, G.edgeMap_edgeLen] using hibp

/-- Integration by parts for a classical $C^2$ Kirchhoff NLS solution against any compactly
supported Sobolev test function `φ ∈ G.graphH1CompactSubmodule`. -/
theorem IsKirchhoffNLSSolution.ibp_compact [Finite V] [Fintype BEdge] [Fintype Ray]
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {p lam rho : ℝ} {u : G.Point → ℝ}
    (hsol : G.IsKirchhoffNLSSolution p lam rho u) {φ : G.Point → ℝ}
    (hφ : φ ∈ G.graphH1CompactSubmodule) :
    (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
        deriv (fun s ↦ u (G.edgeMap e s)) t * deriv (fun s ↦ φ (G.edgeMap e s)) t) +
      (∑ r : Ray, ∫ t in Ioi (0 : ℝ),
        deriv (fun s ↦ u (G.rayMap r s)) t * deriv (fun s ↦ φ (G.rayMap r s)) t) +
      lam * G.graphIntegralFn (fun x ↦ u x * φ x) =
        rho * G.graphIntegralFn (fun x ↦ |u x| ^ (p - 2) * u x * φ x) := by
  let _ := Fintype.ofFinite V
  rw [mem_graphH1CompactSubmodule_iff] at hφ
  have hray_id (r : Ray) :
      (∫ t in Ioi (0 : ℝ),
          deriv (fun s ↦ u (G.rayMap r s)) t * deriv (fun s ↦ φ (G.rayMap r s)) t) +
        lam * (∫ t in Ioi (0 : ℝ), u (G.rayMap r t) * φ (G.rayMap r t)) -
        rho * (∫ t in Ioi (0 : ℝ),
          |u (G.rayMap r t)| ^ (p - 2) * u (G.rayMap r t) * φ (G.rayMap r t)) =
      -derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0 * φ (.vertex (G.rayOrigin r)) := by
    obtain ⟨R, hR, hvan⟩ := exists_ray_vanish_of_hasCompactSupport G hφ.2 r
    obtain ⟨_, hg_lp, hg_ftc, _⟩ := hφ.1.deriv_ray_ae_eq r
    have hψc : ContinuousOn (fun t ↦ φ (G.rayMap r t)) (Icc 0 R) :=
      (hφ.1.1.comp (G.continuous_rayMap r)).continuousOn.mono (subset_univ _)
    obtain ⟨hi_d, hi_v, hi_nl, hibp⟩ := ode_ibp_zero_right hR (fun _ (ht : _ ∈ Icc 0 R) ↦ ht.1)
      (uniqueDiffOn_Ici 0) (hsol.contDiffOn_ray r) hψc
      (hg_lp.mono_measure (Measure.restrict_mono (fun _ (ht : _ ∈ Ioo 0 R) ↦ ht.1) le_rfl))
      (fun x hx y hy ↦ hg_ftc x hx.1 y hy.1) (fun t ht ↦ hsol.ode_ray r t ht.1)
    have hzero_tail : ∀ᵐ t ∂volume.restrict (Ioi R),
        deriv (fun s ↦ φ (G.rayMap r s)) t = 0 ∧ φ (G.rayMap r t) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h0 : (fun s ↦ φ (G.rayMap r s)) =ᶠ[𝓝 t] 0 := by
        filter_upwards [Ioi_mem_nhds (mem_Ioi.mp ht)] with s hs; exact hvan s hs.le
      exact ⟨h0.deriv_eq.trans (by simp), hvan t (mem_Ioi.mp ht).le⟩
    have hd_eq := (setIntegral_Ioi_eq_Ioo_of_ae_zero hR hi_d
      (hzero_tail.mono fun _ ht ↦ by simp [ht.1])).2
    have hv_eq := (setIntegral_Ioi_eq_Ioo_of_ae_zero hR hi_v
      (hzero_tail.mono fun _ ht ↦ by simp [ht.2])).2
    have hnl_eq := (setIntegral_Ioi_eq_Ioo_of_ae_zero hR hi_nl
      (hzero_tail.mono fun _ ht ↦ by simp [ht.2])).2
    rw [integral_const_mul, integral_const_mul] at hnl_eq
    rw [hvan R le_rfl, mul_zero, zero_sub, G.rayMap_zero] at hibp
    rw [hd_eq, hv_eq, hnl_eq, hibp]; ring
  have hsum : (∑ e : BEdge, ((∫ t in Ioo 0 (G.edgeLen e),
        deriv (fun s ↦ u (G.edgeMap e s)) t * deriv (fun s ↦ φ (G.edgeMap e s)) t) +
      lam * (∫ t in Ioo 0 (G.edgeLen e), u (G.edgeMap e t) * φ (G.edgeMap e t)) -
      rho * (∫ t in Ioo 0 (G.edgeLen e),
        |u (G.edgeMap e t)| ^ (p - 2) * u (G.edgeMap e t) * φ (G.edgeMap e t)))) +
      (∑ r : Ray, ((∫ t in Ioi (0 : ℝ),
        deriv (fun s ↦ u (G.rayMap r s)) t * deriv (fun s ↦ φ (G.rayMap r s)) t) +
      lam * (∫ t in Ioi (0 : ℝ), u (G.rayMap r t) * φ (G.rayMap r t)) -
      rho * (∫ t in Ioi (0 : ℝ),
        |u (G.rayMap r t)| ^ (p - 2) * u (G.rayMap r t) * φ (G.rayMap r t)))) =
      (∑ e : BEdge, (derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) (G.edgeLen e) *
          φ (.vertex (G.tgt e)) -
        derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) 0 *
          φ (.vertex (G.src e)))) +
      (∑ r : Ray,
        (-derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0 * φ (.vertex (G.rayOrigin r)))) := by
    simp_rw [ibp_edge_of_ode hsol hφ.1, hray_id]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_boundary_eq_neg_sum_vertices] at hsum
  simp only [hsol.kirchhoff, mul_zero, Finset.sum_const_zero, neg_zero] at hsum
  simp only [← Finset.mul_sum, graphIntegralFn_def, mul_add] at hsum ⊢
  linarith

/-- For `1 < p`, every `IsGraphH1` classical $C^2$ Kirchhoff NLS solution has ray derivative
vanishing at infinity (`u_r'(t) → 0` as `t → ∞`). -/
theorem IsKirchhoffNLSSolution.tendsto_deriv_ray_zero_of_isGraphH1 [Finite BEdge] [Finite Ray]
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {p lam rho : ℝ} (hp : 1 < p)
    {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (hsol : G.IsKirchhoffNLSSolution p lam rho u)
    (r : Ray) :
    Tendsto (fun t ↦ derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) t) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun t ↦ u (G.rayMap r t)
  let f' : ℝ → ℝ := derivWithin f (Ici 0); let f'' : ℝ → ℝ := derivWithin f' (Ici 0)
  have hf_zero : Tendsto f atTop (𝓝 0) := hu.tendsto_ray_zero r
  have hf''_zero : Tendsto f'' atTop (𝓝 0) := by
    have hpow_lim : Tendsto (fun x : ℝ ↦ |x| ^ (p - 2) * x) (𝓝 0) (𝓝 0) := by
      have habs : ContinuousAt (fun x : ℝ ↦ |x| ^ (p - 1)) 0 :=
        (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousAt
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun x ↦ |x| ^ (p - 1)) (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
        by_cases hx : x = 0
        · simp [hx, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
        · rw [mul_comm, ← Real.rpow_one_add' (abs_nonneg x) (by linarith : (1 : ℝ) + (p - 2) ≠ 0)]
          ring_nf; exact le_rfl
      · simpa only [abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)] using habs.tendsto
    have hnl : Tendsto (fun t ↦ rho * |f t| ^ (p - 2) * f t) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ rho * (|f t| ^ (p - 2) * f t)) atTop (𝓝 (rho * 0)) :=
        tendsto_const_nhds.mul (hpow_lim.comp hf_zero)
      simpa only [mul_assoc, mul_zero] using h1
    have hlam : Tendsto (fun t ↦ lam * f t) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hf_zero
    have hsub : Tendsto (fun t ↦ lam * f t - rho * |f t| ^ (p - 2) * f t) atTop (𝓝 0) := by
      simpa only [sub_zero] using hlam.sub hnl
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hode := hsol.ode_ray r t ht; change -f'' t + lam * f t = _ at hode; linarith
  have hf'C1 : ContDiffOn ℝ 1 f' (Ici 0) :=
    (hsol.contDiffOn_ray r).derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hf_diff : DifferentiableOn ℝ f (Ici 0) :=
    (hsol.contDiffOn_ray r).differentiableOn (by norm_num)
  have hf'_diff : DifferentiableOn ℝ f' (Ici 0) := hf'C1.differentiableOn one_ne_zero
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hf_zero (ε / 3) (by positivity)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hf''_zero (ε / 3) (by positivity)
  refine ⟨max (max T₁ T₂) 1, fun t ht ↦ ?_⟩
  have htT₁ := (le_max_left T₁ T₂).trans ((le_max_left _ _).trans ht)
  have htT₂ := (le_max_right T₁ T₂).trans ((le_max_left _ _).trans ht)
  have ht1 := (le_max_right _ _).trans ht
  obtain ⟨ξ, hξ, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : t < t + 1)
    ((hsol.contDiffOn_ray r).continuousOn.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1]))
    (fun s hs ↦ (hf_diff s (mem_Ici.mpr (by linarith [hs.1]))).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds (by linarith [hs.1] : (0 : ℝ) < s)))
  obtain ⟨η, hη, hslope₂⟩ := exists_hasDerivAt_eq_slope f' f'' hξ.1
    (hf'C1.continuousOn.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1]))
    (fun s hs ↦ (hf'_diff s (mem_Ici.mpr (by linarith [hs.1]))).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds (by linarith [hs.1] : (0 : ℝ) < s)))
  have hfξ : f' ξ = f (t + 1) - f t := by rw [hslope₁, show t + 1 - t = 1 by ring, div_one]
  have hf't : f' t = f' ξ - f'' η * (ξ - t) := by
    have h1 : f'' η * (ξ - t) = f' ξ - f' t := by
      rw [hslope₂, div_mul_cancel₀ _ (sub_pos.mpr hξ.1).ne']
    linarith
  have hft : |f t| < ε / 3 := by simpa [Real.dist_eq] using hT₁ t htT₁
  have hft1 : |f (t + 1)| < ε / 3 := by simpa [Real.dist_eq] using hT₁ (t + 1) (by linarith)
  have hf''η : |f'' η| < ε / 3 := by simpa [Real.dist_eq] using hT₂ η (by linarith [hη.1])
  have hξ_bd : |ξ - t| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2]
  have hbound : |f' t| ≤ |f (t + 1)| + |f t| + |f'' η| := calc
    |f' t| = |f (t + 1) - f t - f'' η * (ξ - t)| := by rw [hf't, hfξ]
    _ ≤ |f (t + 1) - f t| + |f'' η * (ξ - t)| := abs_sub _ _
    _ ≤ (|f (t + 1)| + |f t|) + |f'' η| * |ξ - t| := by
        rw [abs_mul]; exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ |f (t + 1)| + |f t| + |f'' η| := by nlinarith [abs_nonneg (f'' η)]
  rw [Real.dist_eq, sub_zero]; linarith

private lemma tendsto_setIntegral_Ioo_Ioi {F : ℝ → ℝ} (hF : IntegrableOn F (Ioi 0) volume) :
    Tendsto (fun R : ℝ ↦ ∫ t in Ioo 0 R, F t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), F t)) :=
  (intervalIntegral_tendsto_integral_Ioi 0 hF tendsto_id).congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [show (id R) = R from rfl, intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo])

/-- Global integration-by-parts energy identity for an `IsGraphH1` classical $C^2$ Kirchhoff NLS
solution (`2 ≤ p`):
`G.graphDerivL2Sq u + lam * G.graphIntegralFn (fun x ↦ (u x)^2) =`
`rho * G.graphIntegralFn (fun x ↦ |u x|^p)`. -/
theorem IsKirchhoffNLSSolution.ibp_self [Finite V] [Fintype BEdge] [Fintype Ray]
    {G : MetricGraph V BEdge Ray} [Fact G.IsPreconnected] {p lam rho : ℝ} (hp : 2 ≤ p)
    {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (hsol : G.IsKirchhoffNLSSolution p lam rho u) :
    G.graphDerivL2Sq u + lam * G.graphIntegralFn (fun x ↦ (u x) ^ 2) =
      rho * G.graphIntegralFn (fun x ↦ |u x| ^ p) := by
  let _ := Fintype.ofFinite V
  have hpow_eq : ∀ x : G.Point, |u x| ^ (p - 2) * u x * u x = |u x| ^ p := fun x ↦ by
    by_cases hux : u x = 0
    · simp [hux, Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [mul_assoc, ← sq (u x), ← sq_abs (u x), ← Real.rpow_natCast |u x| 2, Nat.cast_ofNat,
        ← Real.rpow_add (abs_pos.mpr hux), sub_add_cancel]
  have hedge_id (e : BEdge) :
      (∫ t in Ioo 0 (G.edgeLen e), (deriv (fun s ↦ u (G.edgeMap e s)) t) ^ 2) +
        lam * (∫ t in Ioo 0 (G.edgeLen e), (u (G.edgeMap e t)) ^ 2) -
        rho * (∫ t in Ioo 0 (G.edgeLen e), |u (G.edgeMap e t)| ^ p) =
      derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) (G.edgeLen e) *
          u (.vertex (G.tgt e)) -
        derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) 0 *
          u (.vertex (G.src e)) := by
    simpa only [← sq, hpow_eq] using ibp_edge_of_ode hsol hu e
  have hray_id (r : Ray) :
      (∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ u (G.rayMap r s)) t) ^ 2) +
        lam * (∫ t in Ioi (0 : ℝ), (u (G.rayMap r t)) ^ 2) -
        rho * (∫ t in Ioi (0 : ℝ), |u (G.rayMap r t)| ^ p) =
      -derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0 * u (.vertex (G.rayOrigin r)) := by
    obtain ⟨hu_lp, g, hg_lp, hg_ftc⟩ := hu.2.2 r
    have hlim_lhs : Tendsto (fun R : ℝ ↦
        (∫ t in Ioo 0 R, (deriv (fun s ↦ u (G.rayMap r s)) t) ^ 2) +
          lam * (∫ t in Ioo 0 R, (u (G.rayMap r t)) ^ 2) -
          rho * (∫ t in Ioo 0 R, |u (G.rayMap r t)| ^ p)) atTop
        (𝓝 ((∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ u (G.rayMap r s)) t) ^ 2) +
          lam * (∫ t in Ioi (0 : ℝ), (u (G.rayMap r t)) ^ 2) -
          rho * (∫ t in Ioi (0 : ℝ), |u (G.rayMap r t)| ^ p))) :=
      ((tendsto_setIntegral_Ioo_Ioi (hu.memLp_deriv_ray r).integrable_sq).add
        (tendsto_const_nhds.mul (tendsto_setIntegral_Ioo_Ioi hu_lp.integrable_sq))).sub
        (tendsto_const_nhds.mul (tendsto_setIntegral_Ioo_Ioi
          (integrableOn_Ioi_of_continuousOn_tendsto_zero
            (hu.1.comp (G.continuous_rayMap r)).continuousOn (hu.tendsto_ray_zero r) hu_lp hp)))
    have hlim_rhs : Tendsto (fun R : ℝ ↦
        derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) R * u (G.rayMap r R) -
          derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0 * u (.vertex (G.rayOrigin r))) atTop
        (𝓝 (-derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0 * u (.vertex (G.rayOrigin r)))) := by
      have h0 : Tendsto (fun R : ℝ ↦
          derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) R * u (G.rayMap r R)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (hsol.tendsto_deriv_ray_zero_of_isGraphH1 (by linarith : 1 < p) hu r).mul
            (hu.tendsto_ray_zero r)
      simpa only [zero_sub, neg_mul] using h0.sub tendsto_const_nhds
    refine tendsto_nhds_unique (hlim_lhs.congr' ?_) hlim_rhs
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hψc : ContinuousOn (fun t ↦ u (G.rayMap r t)) (Icc 0 R) :=
      (hu.1.comp (G.continuous_rayMap r)).continuousOn.mono (subset_univ _)
    have hibp := (ode_ibp_zero_right hR (fun _ (ht : _ ∈ Icc 0 R) ↦ ht.1) (uniqueDiffOn_Ici 0)
      (hsol.contDiffOn_ray r) hψc
      (hg_lp.mono_measure (Measure.restrict_mono (fun _ (ht : _ ∈ Ioo 0 R) ↦ ht.1) le_rfl))
      (fun x hx y hy ↦ hg_ftc x hx.1 y hy.1) (fun t ht ↦ hsol.ode_ray r t ht.1)).2.2.2
    simpa only [← sq, hpow_eq, G.rayMap_zero] using hibp
  have hsum : (∑ e : BEdge, ((∫ t in Ioo 0 (G.edgeLen e),
        (deriv (fun s ↦ u (G.edgeMap e s)) t) ^ 2) +
      lam * (∫ t in Ioo 0 (G.edgeLen e), (u (G.edgeMap e t)) ^ 2) -
      rho * (∫ t in Ioo 0 (G.edgeLen e), |u (G.edgeMap e t)| ^ p))) +
      (∑ r : Ray, ((∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ u (G.rayMap r s)) t) ^ 2) +
      lam * (∫ t in Ioi (0 : ℝ), (u (G.rayMap r t)) ^ 2) -
      rho * (∫ t in Ioi (0 : ℝ), |u (G.rayMap r t)| ^ p))) =
      (∑ e : BEdge, (derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) (G.edgeLen e) *
          u (.vertex (G.tgt e)) -
        derivWithin (fun s ↦ u (G.edgeMap e s)) (Icc 0 (G.edgeLen e)) 0 *
          u (.vertex (G.src e)))) +
      (∑ r : Ray,
        (-derivWithin (fun s ↦ u (G.rayMap r s)) (Ici 0) 0 * u (.vertex (G.rayOrigin r)))) := by
    simp_rw [hedge_id, hray_id]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_boundary_eq_neg_sum_vertices] at hsum
  simp only [hsol.kirchhoff, mul_zero, Finset.sum_const_zero, neg_zero] at hsum
  simp only [← Finset.mul_sum] at hsum
  rw [graphDerivL2Sq_def, graphIntegralFn_def, graphIntegralFn_def, mul_add, mul_add]
  linarith

end KirchhoffNLS

/-! ### 2. Linearized NLS quadratic form and variational Morse index -/

section QuadFormMorse

variable {V BEdge Ray : Type*}

/-- Linearized NLS quadratic form
`Q_u(φ) = ∫_G |φ'|^2 + ∫_G (λ - (p - 1) ρ |u|^{p - 2}) φ^2`. -/
noncomputable def nlsQuadForm (G : MetricGraph V BEdge Ray) [Fintype BEdge] [Fintype Ray]
    (p lam rho : ℝ) (u φ : G.Point → ℝ) : ℝ :=
  G.graphDerivL2Sq φ +
    G.graphIntegralFn (fun x ↦ (lam - (p - 1) * rho * |u x| ^ (p - 2)) * (φ x) ^ 2)

lemma nlsQuadForm_def (G : MetricGraph V BEdge Ray) [Fintype BEdge] [Fintype Ray]
    (p lam rho : ℝ) (u φ : G.Point → ℝ) :
    G.nlsQuadForm p lam rho u φ = G.graphDerivL2Sq φ +
      G.graphIntegralFn (fun x ↦ (lam - (p - 1) * rho * |u x| ^ (p - 2)) * (φ x) ^ 2) := rfl

lemma nlsQuadForm_zero (G : MetricGraph V BEdge Ray) [Fintype BEdge] [Fintype Ray]
    (p lam rho : ℝ) (u : G.Point → ℝ) : G.nlsQuadForm p lam rho u 0 = 0 := by
  have hz : (fun x ↦ (lam - (p - 1) * rho * |u x| ^ (p - 2)) * ((0 : G.Point → ℝ) x) ^ 2) = 0 :=
    funext fun _ ↦ by simp
  rw [nlsQuadForm_def, graphDerivL2Sq_zero, hz, graphIntegralFn_zero, add_zero]

/-- Variational Morse index of `G.nlsQuadForm p lam rho u` over compactly supported $H^1$ test
functions `G.graphH1CompactSubmodule`. -/
noncomputable def nlsMorseIndex (G : MetricGraph V BEdge Ray) [Fintype BEdge] [Fintype Ray]
    [Fact G.IsPreconnected] (p lam rho : ℝ) (u : G.Point → ℝ) : ℕ∞ :=
  Submodule.enatMorseIndex (fun φ : G.graphH1CompactSubmodule ↦ G.nlsQuadForm p lam rho u φ.1)

lemma nlsMorseIndex_def (G : MetricGraph V BEdge Ray) [Fintype BEdge] [Fintype Ray]
    [Fact G.IsPreconnected] (p lam rho : ℝ) (u : G.Point → ℝ) :
    G.nlsMorseIndex p lam rho u = Submodule.enatMorseIndex
      (fun φ : G.graphH1CompactSubmodule ↦ G.nlsQuadForm p lam rho u φ.1) := rfl

/-- Quadratic scaling of `G.nlsQuadForm`: `Q(c • φ) = c^2 * Q(φ)`. -/
theorem nlsQuadForm_smul (G : MetricGraph V BEdge Ray) [Fintype BEdge] [Fintype Ray]
    (p lam rho : ℝ) (u φ : G.Point → ℝ) (c : ℝ) :
    G.nlsQuadForm p lam rho u (c • φ) = c ^ 2 * G.nlsQuadForm p lam rho u φ := by
  have hpot : (fun x ↦ (lam - (p - 1) * rho * |u x| ^ (p - 2)) * ((c • φ) x) ^ 2) =
      (c ^ 2) • fun x ↦ (lam - (p - 1) * rho * |u x| ^ (p - 2)) * (φ x) ^ 2 := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [nlsQuadForm_def, graphDerivL2Sq_smul, hpot, graphIntegralFn_smul, ← mul_add,
    ← nlsQuadForm_def]

private lemma deriv_eq_zero_ae_of_eq_zero {f : ℝ → ℝ} :
    ∀ᵐ t : ℝ, f t = 0 → DifferentiableAt ℝ f t → deriv f t = 0 := by
  let Z : Set ℝ := {x : ℝ | f x = 0}
  have hnull : volume {x ∈ Z | 𝓝[Z ∩ Ioi x] x = ⊥} = 0 :=
    countable_setOfPred_isolated_right_within.measure_zero volume
  have hae : ∀ᵐ t : ℝ, t ∉ {x ∈ Z | 𝓝[Z ∩ Ioi x] x = ⊥} := by
    rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ not_not.mp hx) hnull
  filter_upwards [hae] with t ht hft hdiff
  have hne : (𝓝[Z ∩ Ioi t] t).NeBot := ⟨fun hbot ↦ ht ⟨hft, hbot⟩⟩
  have hle : 𝓝[Z ∩ Ioi t] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ hy ↦ ne_of_gt hy.2
  have h1 : Tendsto (slope f t) (𝓝[Z ∩ Ioi t] t) (𝓝 (deriv f t)) :=
    hdiff.hasDerivAt.tendsto_slope.mono_left hle
  have h2 : Tendsto (slope f t) (𝓝[Z ∩ Ioi t] t) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      have hfs : f s = 0 := hs.1
      simp [slope_def_field, hfs, hft])
  exact tendsto_nhds_unique h1 h2

private lemma integral_deriv_sq_add_of_disjoint {s : Set ℝ}
    {f₁ f₂ : ℝ → ℝ}
    (hd₁ : ∀ᵐ t ∂volume.restrict s, DifferentiableAt ℝ f₁ t)
    (hd₂ : ∀ᵐ t ∂volume.restrict s, DifferentiableAt ℝ f₂ t)
    (hLp₁ : MemLp (deriv f₁) 2 (volume.restrict s))
    (hLp₂ : MemLp (deriv f₂) 2 (volume.restrict s))
    (hdisj : ∀ t, f₁ t = 0 ∨ f₂ t = 0) :
    ∫ t in s, (deriv (fun x ↦ f₁ x + f₂ x) t) ^ 2 =
      (∫ t in s, (deriv f₁ t) ^ 2) + ∫ t in s, (deriv f₂ t) ^ 2 := by
  have hae : (fun t ↦ (deriv (fun x ↦ f₁ x + f₂ x) t) ^ 2) =ᵐ[volume.restrict s]
      fun t ↦ (deriv f₁ t) ^ 2 + (deriv f₂ t) ^ 2 := by
    filter_upwards [hd₁, hd₂,
      ae_restrict_of_ae (deriv_eq_zero_ae_of_eq_zero (f := f₁)),
      ae_restrict_of_ae (deriv_eq_zero_ae_of_eq_zero (f := f₂))] with t h1 h2 hz₁ hz₂
    have hdsum : deriv (fun x ↦ f₁ x + f₂ x) t = deriv f₁ t + deriv f₂ t :=
      (h1.hasDerivAt.add h2.hasDerivAt).deriv
    rw [hdsum]
    rcases hdisj t with hf1 | hf2
    · rw [hz₁ hf1 h1, zero_add, zero_pow two_ne_zero, zero_add]
    · rw [hz₂ hf2 h2, add_zero, zero_pow two_ne_zero, add_zero]
  rw [integral_congr_ae hae, integral_add hLp₁.integrable_sq hLp₂.integrable_sq]

private lemma integrableOn_nlsPotential_of_continuous
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] {p : ℝ} (lam rho : ℝ) (hp : 2 ≤ p)
    {u φ : G.Point → ℝ} (hu : Continuous u) (hφ : G.IsGraphH1Compact φ) :
    (∀ e : BEdge, IntegrableOn (fun t ↦ (lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) *
        (φ (G.edgeMap e t)) ^ 2) (Ioo 0 (G.edgeLen e)) volume) ∧
      (∀ r : Ray, IntegrableOn (fun t ↦ (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) *
        (φ (G.rayMap r t)) ^ 2) (Ioi 0) volume) := by
  have hpot_cont : Continuous (fun x : G.Point ↦ lam - (p - 1) * rho * |u x| ^ (p - 2)) :=
    continuous_const.sub (continuous_const.mul
      ((continuous_abs.comp hu).rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp)))
  have hcont : Continuous (fun x : G.Point ↦
      (lam - (p - 1) * rho * |u x| ^ (p - 2)) * (φ x) ^ 2) :=
    hpot_cont.mul (hφ.1.1.pow 2)
  refine ⟨fun e ↦ ((hcont.comp (G.continuous_edgeMap e)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self, fun r ↦ ?_⟩
  obtain ⟨R, hR, hvan⟩ := exists_ray_vanish_of_hasCompactSupport G hφ.2 r
  exact (setIntegral_Ioi_eq_Ioo_of_ae_zero hR
    (((hcont.comp (G.continuous_rayMap r)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      simp [hvan t (mem_Ioi.mp ht).le])).1

/-- Additivity of `G.nlsQuadForm` for compactly supported $H^1$ test functions with disjoint
supports, given integrability of each potential term. -/
theorem nlsQuadForm_add_of_disjoint_support_of_integrable [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] {p lam rho : ℝ} {u φ₁ φ₂ : G.Point → ℝ}
    (hφ₁ : φ₁ ∈ G.graphH1CompactSubmodule) (hφ₂ : φ₂ ∈ G.graphH1CompactSubmodule)
    (hdisj : Disjoint (Function.support φ₁) (Function.support φ₂))
    (he₁ : ∀ e : BEdge, IntegrableOn (fun t ↦ (lam - (p - 1) * rho *
      |u (G.edgeMap e t)| ^ (p - 2)) * (φ₁ (G.edgeMap e t)) ^ 2) (Ioo 0 (G.edgeLen e)) volume)
    (he₂ : ∀ e : BEdge, IntegrableOn (fun t ↦ (lam - (p - 1) * rho *
      |u (G.edgeMap e t)| ^ (p - 2)) * (φ₂ (G.edgeMap e t)) ^ 2) (Ioo 0 (G.edgeLen e)) volume)
    (hr₁ : ∀ r : Ray, IntegrableOn (fun t ↦ (lam - (p - 1) * rho *
      |u (G.rayMap r t)| ^ (p - 2)) * (φ₁ (G.rayMap r t)) ^ 2) (Ioi 0) volume)
    (hr₂ : ∀ r : Ray, IntegrableOn (fun t ↦ (lam - (p - 1) * rho *
      |u (G.rayMap r t)| ^ (p - 2)) * (φ₂ (G.rayMap r t)) ^ 2) (Ioi 0) volume) :
    G.nlsQuadForm p lam rho u (φ₁ + φ₂) =
      G.nlsQuadForm p lam rho u φ₁ + G.nlsQuadForm p lam rho u φ₂ := by
  rw [mem_graphH1CompactSubmodule_iff] at hφ₁ hφ₂
  have hpt : ∀ x : G.Point, φ₁ x = 0 ∨ φ₂ x = 0 := fun x ↦ by
    by_contra h; push Not at h; exact Set.disjoint_left.mp hdisj h.1 h.2
  have hsq : ∀ x : G.Point, (φ₁ x + φ₂ x) ^ 2 = (φ₁ x) ^ 2 + (φ₂ x) ^ 2 := fun x ↦ by
    rcases hpt x with h1 | h2
    · simp [h1]
    · simp [h2]
  have hderiv : G.graphDerivL2Sq (φ₁ + φ₂) = G.graphDerivL2Sq φ₁ + G.graphDerivL2Sq φ₂ := by
    simp only [graphDerivL2Sq_def, Pi.add_apply]
    have he : ∀ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
        (deriv (fun s ↦ φ₁ (G.edgeMap e s) + φ₂ (G.edgeMap e s)) t) ^ 2 =
        (∫ t in Ioo 0 (G.edgeLen e), (deriv (fun s ↦ φ₁ (G.edgeMap e s)) t) ^ 2) +
          ∫ t in Ioo 0 (G.edgeLen e), (deriv (fun s ↦ φ₂ (G.edgeMap e s)) t) ^ 2 := fun e ↦
      integral_deriv_sq_add_of_disjoint
        ((hφ₁.1.ae_hasDerivAt_edge e).mono fun _ h ↦ h.differentiableAt)
        ((hφ₂.1.ae_hasDerivAt_edge e).mono fun _ h ↦ h.differentiableAt)
        (hφ₁.1.memLp_deriv_edge e) (hφ₂.1.memLp_deriv_edge e) fun t ↦ hpt (G.edgeMap e t)
    have hr : ∀ r : Ray, ∫ t in Ioi (0 : ℝ),
        (deriv (fun s ↦ φ₁ (G.rayMap r s) + φ₂ (G.rayMap r s)) t) ^ 2 =
        (∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ φ₁ (G.rayMap r s)) t) ^ 2) +
          ∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ φ₂ (G.rayMap r s)) t) ^ 2 := fun r ↦
      integral_deriv_sq_add_of_disjoint
        ((hφ₁.1.ae_hasDerivAt_ray r).mono fun _ h ↦ h.differentiableAt)
        ((hφ₂.1.ae_hasDerivAt_ray r).mono fun _ h ↦ h.differentiableAt)
        (hφ₁.1.memLp_deriv_ray r) (hφ₂.1.memLp_deriv_ray r) fun t ↦ hpt (G.rayMap r t)
    simp_rw [he, hr, Finset.sum_add_distrib]; ring
  have hpot : G.graphIntegralFn (fun x ↦ (lam - (p - 1) * rho * |u x| ^ (p - 2)) *
      ((φ₁ + φ₂) x) ^ 2) =
      G.graphIntegralFn (fun x ↦ (lam - (p - 1) * rho * |u x| ^ (p - 2)) * (φ₁ x) ^ 2) +
      G.graphIntegralFn (fun x ↦ (lam - (p - 1) * rho * |u x| ^ (p - 2)) * (φ₂ x) ^ 2) := by
    simp only [graphIntegralFn_def, Pi.add_apply, hsq, mul_add]
    have hse : ∀ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
        ((lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) * (φ₁ (G.edgeMap e t)) ^ 2 +
          (lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) * (φ₂ (G.edgeMap e t)) ^ 2) =
        (∫ t in Ioo 0 (G.edgeLen e),
          (lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) * (φ₁ (G.edgeMap e t)) ^ 2) +
        (∫ t in Ioo 0 (G.edgeLen e),
          (lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) * (φ₂ (G.edgeMap e t)) ^ 2) :=
      fun e ↦ integral_add (he₁ e) (he₂ e)
    have hsr : ∀ r : Ray, ∫ t in Ioi (0 : ℝ),
        ((lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) * (φ₁ (G.rayMap r t)) ^ 2 +
          (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) * (φ₂ (G.rayMap r t)) ^ 2) =
        (∫ t in Ioi (0 : ℝ),
          (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) * (φ₁ (G.rayMap r t)) ^ 2) +
        (∫ t in Ioi (0 : ℝ),
          (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) * (φ₂ (G.rayMap r t)) ^ 2) :=
      fun r ↦ integral_add (hr₁ r) (hr₂ r)
    simp_rw [hse, hsr, Finset.sum_add_distrib]; ring
  rw [nlsQuadForm_def, hderiv, hpot]; simp only [nlsQuadForm_def]; ring

/-- Additivity of `G.nlsQuadForm` for compactly supported $H^1$ test functions with disjoint
supports when `u` is continuous and `2 ≤ p`. -/
theorem nlsQuadForm_add_of_disjoint_support [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] {p lam rho : ℝ} (hp : 2 ≤ p)
    {u φ₁ φ₂ : G.Point → ℝ} (hu : Continuous u) (hφ₁ : φ₁ ∈ G.graphH1CompactSubmodule)
    (hφ₂ : φ₂ ∈ G.graphH1CompactSubmodule)
    (hdisj : Disjoint (Function.support φ₁) (Function.support φ₂)) :
    G.nlsQuadForm p lam rho u (φ₁ + φ₂) =
      G.nlsQuadForm p lam rho u φ₁ + G.nlsQuadForm p lam rho u φ₂ := by
  have hi₁ := integrableOn_nlsPotential_of_continuous G lam rho hp hu hφ₁
  have hi₂ := integrableOn_nlsPotential_of_continuous G lam rho hp hu hφ₂
  exact nlsQuadForm_add_of_disjoint_support_of_integrable G hφ₁ hφ₂ hdisj hi₁.1 hi₂.1 hi₁.2 hi₂.2


end QuadFormMorse

end MetricGraph
