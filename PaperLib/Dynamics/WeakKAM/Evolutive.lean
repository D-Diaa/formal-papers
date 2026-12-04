/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.Calibration
public import PaperLib.Dynamics.WeakKAM.Comparison
public import PaperLib.Dynamics.WeakKAM.LaxOleinik

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Topology.FiberBundle.Countable

/-!
# Evolutive Viscosity Comparison, Weak KAM Equivalence, and Mañé's Variational Principle

This module connects the backward Lax–Oleinik semigroup `Dynamics.manifoldLaxOleinik` to
Crandall–Lions viscosity solutions of the stationary Hamilton–Jacobi equation `H (x, d_x u) = c`,
proving the evolutive comparison principle for viscosity supersolutions, Fathi's Weak KAM–viscosity
equivalence and existence of backward infinite calibrated curves, and Mañé's variational principle
minimizing the Fenchel Lagrangian action over closed probability measures on `TangentBundle I M`.

## Main declarations

- `Dynamics.manifoldLaxOleinik_add_le_of_isStationaryHJSupersolution`: evolutive comparison
  `manifoldLaxOleinik I L T u x + c * T ≤ u x` for stationary viscosity supersolutions.
- `Dynamics.isStationaryHJSolution_iff_manifoldLaxOleinik`: Fathi's equivalence between
  stationary viscosity solutions of `H (x, d_x u) = c` and Lax–Oleinik invariance
  `manifoldLaxOleinik I L t u x + c * t = u x` for all `t ≥ 0`.
- `Dynamics.criticalValue_eq_of_manifoldLaxOleinik_add_eq`: uniqueness of the Lax–Oleinik
  ergodic constant on nonempty compact manifolds.
- `Dynamics.isStationaryHJSolution_iff_exists_isBackwardCalibratedCurve`: characterization of
  critical stationary viscosity solutions via stationary subsolutions and backward infinite
  calibrated curves.
- `Dynamics.exists_isClosedMeasure_integral_fenchelLagrangian_eq_neg_criticalValue`,
  `Dynamics.sInf_integral_fenchelLagrangian_eq_neg_criticalValue`: Mañé's variational principle
  for the critical value over closed measures.
- `Dynamics.witness_circle_evolutive`: concrete non-vacuity witness on the unit circle.
-/

@[expose] public section

namespace Dynamics

open Bundle ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

/-! ### Coordinate quadratic and chart helpers -/

section Helpers

private lemma coordNormSq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) : coordNormSq (-v) = coordNormSq v := by
  simp only [coordNormSq_apply, map_neg, neg_sq]

private lemma tendsto_zero_of_tendsto_coordNormSq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι} {v : ι → E}
    (hv : Tendsto (fun i ↦ coordNormSq (v i)) l (𝓝 0)) : Tendsto v l (𝓝 0) := by
  have hcoord : ∀ j : Fin (Module.finrank ℝ E),
      Tendsto (fun i ↦ (Module.finBasis ℝ E).coord j (v i)) l (𝓝 0) := fun j ↦ by
    have hsq : Tendsto (fun i ↦ ((Module.finBasis ℝ E).coord j (v i)) ^ 2) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ ↦ sq_nonneg _)
        fun i ↦ (Finset.single_le_sum
          (f := fun k : Fin (Module.finrank ℝ E) ↦ ((Module.finBasis ℝ E).coord k (v i)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq (coordNormSq_apply (v i)).symm
    rw [Metric.tendsto_nhds] at hsq ⊢; intro ε hε
    refine (hsq (ε ^ 2) (sq_pos_of_pos hε)).mono fun i hi ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_sq] at hi; rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hi hε.le)
  have hsum : Tendsto (fun i ↦ ∑ j : Fin (Module.finrank ℝ E),
      (Module.finBasis ℝ E).coord j (v i) • Module.finBasis ℝ E j) l (𝓝 0) := by
    have hfin : ∀ s : Finset (Fin (Module.finrank ℝ E)), Tendsto
        (fun i ↦ ∑ j ∈ s, (Module.finBasis ℝ E).coord j (v i) • Module.finBasis ℝ E j)
        l (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        simpa only [zero_smul, add_zero] using
          ((hcoord a).smul_const (Module.finBasis ℝ E a)).add ih
    exact hfin Finset.univ
  exact hsum.congr fun i ↦ (Module.finBasis ℝ E).sum_repr (v i)

private lemma hasFDerivAt_coordNormSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    HasFDerivAt (coordNormSq (E := E))
      (∑ i : Fin (Module.finrank ℝ E), (2 * (Module.finBasis ℝ E).coord i v) •
        ((Module.finBasis ℝ E).coord i).toContinuousLinearMap) v := by
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      HasFDerivAt (fun w : E ↦ ((Module.finBasis ℝ E).coord i w) ^ 2)
        ((2 * (Module.finBasis ℝ E).coord i v) •
          ((Module.finBasis ℝ E).coord i).toContinuousLinearMap) v := fun i ↦ by
    refine (((Module.finBasis ℝ E).coord i).toContinuousLinearMap.hasFDerivAt.pow 2).congr_fderiv
      ?_
    ext w; simp only [smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap']; ring
  change HasFDerivAt (fun w : E ↦ ∑ i : Fin (Module.finrank ℝ E),
    ((Module.finBasis ℝ E).coord i w) ^ 2) _ v
  exact HasFDerivAt.fun_sum fun i _ ↦ hterm i

private lemma continuous_fderiv_coordNormSq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Continuous (fderiv ℝ (coordNormSq (E := E))) :=
  (coordNormSq_contDiff (E := E)).continuous_fderiv (by simp)

private lemma fderiv_coordNormSq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) :
    fderiv ℝ (coordNormSq (E := E)) (-v) = -fderiv ℝ (coordNormSq (E := E)) v := by
  rw [(hasFDerivAt_coordNormSq (-v)).fderiv, (hasFDerivAt_coordNormSq v).fderiv,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_neg, mul_neg, neg_smul]

private lemma ec_symm_eq_mk_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {x₀ x : M} (hx : x ∈ (chartAt H_mod x₀).source) (q : E →L[ℝ] ℝ) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x
      ((trivializationAt (E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀).symm x q) : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x
        (q ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x) := by
  set T := trivializationAt E (TangentSpace I) x₀
  set ec := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  have hxb_T : x ∈ T.baseSet := by simpa [T] using hx
  have hxb_ec : x ∈ ec.baseSet := by simpa [ec, T] using hxb_T
  set p : TangentSpace I x →L[ℝ] ℝ := q ∘L T.continuousLinearMapAt ℝ x
  have hclm : ec.continuousLinearMapAt ℝ x p = q := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) ec hxb_ec]; ext u
    simp [ec, T, p, hom_trivializationAt, Trivialization.continuousLinearMap_apply,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
      T.continuousLinearMapAt_symmL hxb_T u]
  have hsymm : ec.symmL ℝ x q = p := by rw [← hclm, ec.symmL_continuousLinearMapAt hxb_ec p]
  refine CotangentBundle.ext rfl fun v ↦ ?_; rw [← hsymm, ec.symmL_apply hxb_ec q]

private lemma mk_mfderiv_comp_extChartAt_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M] [IsManifold I 1 M]
    {x₀ x : M} {g : E → ℝ} {q : E →L[ℝ] ℝ} (hx_src : x ∈ (chartAt H_mod x₀).source)
    (hg : HasFDerivAt g q (extChartAt I x₀ x)) :
    (TotalSpace.mk' (E →L[ℝ] ℝ) x (mfderiv I 𝓘(ℝ) (g ∘ extChartAt I x₀) x) :
        CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x
        (q ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x) := by
  have hev : (g ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm =ᶠ[𝓝 (extChartAt I x₀ x)] g := by
    have hx_tgt := (extChartAt I x₀).map_source (by simpa [extChartAt_source] using hx_src)
    filter_upwards [(isOpen_extChartAt_target (I := I) x₀).mem_nhds hx_tgt] with e he
    dsimp only [Function.comp_apply]; rw [(extChartAt I x₀).right_inv he]
  have hdiff := hg.differentiableAt.congr_of_eventuallyEq hev
  have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
    (by simpa [extChartAt_source] using hx_src) hdiff
  have hfd : fderiv ℝ ((g ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ x) = q := (hg.congr_of_eventuallyEq hev).fderiv
  refine CotangentBundle.ext rfl fun v ↦ ?_
  change (mfderiv I 𝓘(ℝ) (g ∘ extChartAt I x₀) x : TangentSpace I x →L[ℝ] ℝ) v = _
  rw [hmf, hfd, ← TangentBundle.continuousLinearMapAt_trivializationAt hx_src]; rfl

private lemma bddBelow_range_of_continuous {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {u : M → ℝ} (hu : Continuous u) (x : M) : BddBelow (range u) := by
  obtain ⟨y₁, _, hy₁⟩ := (isCompact_univ (X := M)).exists_isMinOn ⟨x, mem_univ x⟩ hu.continuousOn
  exact ⟨u y₁, by rintro _ ⟨y, rfl⟩; exact hy₁ (mem_univ y)⟩

private lemma bddBelow_range_manifoldLaxOleinik
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {L : TangentBundle I M → ℝ} (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L)
    {t : ℝ} (ht : 0 ≤ t) {u : M → ℝ} (hu : BddBelow (range u)) :
    BddBelow (range (manifoldLaxOleinik I L t u)) := by
  rcases ht.eq_or_lt with rfl | hpos
  · rwa [show manifoldLaxOleinik I L 0 u = u from funext (manifoldLaxOleinik_zero I L u)]
  · obtain ⟨m_u, hm_u⟩ := hu; obtain ⟨B₀, hB₀⟩ := hL_sup.exists_lower_bound hL_cont
    refine ⟨m_u + B₀ * t, ?_⟩; rintro _ ⟨y, rfl⟩
    rw [manifoldLaxOleinik_of_pos I L hpos]; refine le_csInf ⟨_, ⟨y, rfl⟩⟩ ?_
    rintro _ ⟨y', rfl⟩
    have hm : B₀ * t ≤ minimalAction I L t y' y := by
      rw [minimalAction_apply]; refine le_csInf (nonempty_curveAction_set hL_cont hpos y' y) ?_
      rintro _ ⟨γ, hγ, _, _, rfl⟩
      have hi := intervalIntegral.integral_mono hpos.le intervalIntegrable_const
        ((isActionAdmissibleOn_iff I).mp hγ).2 fun s ↦ hB₀ (curveVelocityLift I γ s)
      simpa [intervalIntegral.integral_const, smul_eq_mul, ← curveAction_apply, mul_comm] using hi
    linarith [hm_u (mem_range_self y')]

private lemma tendsto_slope_coordNormSq_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a v : E) :
    Tendsto (fun h : ℝ ↦ (coordNormSq a - coordNormSq (a - h • v)) / h)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (coordNormSq (E := E)) a v)) := by
  have hline : HasDerivAt (fun s : ℝ ↦ a + s • v) v 0 := by
    simpa only [zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add a
  have hfd : HasFDerivAt (coordNormSq (E := E))
      (fderiv ℝ (coordNormSq (E := E)) a) (a + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((coordNormSq_contDiff (E := E)).differentiable (by simp) a).hasFDerivAt
  have hderiv : HasDerivAt (fun s : ℝ ↦ coordNormSq (a + s • v))
      (fderiv ℝ (coordNormSq (E := E)) a v) 0 := by
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt 0 hline
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [neg_zero] using
        (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ ht ↦ neg_ne_zero.2 (ne_of_gt ht)))
  refine ((hasDerivAt_iff_tendsto_slope.1 hderiv).comp hneg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  dsimp only [Function.comp_apply]
  rw [slope_def_field, zero_smul, add_zero, sub_zero, neg_smul, ← sub_eq_add_neg]
  field_simp [hh.ne']; ring

private lemma isCalibratedCurveOn_clamp_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod}
    {M : Type*} [MetricSpace M] [ChartedSpace H_mod M]
    {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} {γ : ℝ → M} {a : ℝ} (ha : a ≤ 0)
    (hcal : IsCalibratedCurveOn I L c u γ a 0) :
    IsCalibratedCurveOn I L c u (fun s ↦ γ (max s a)) a 0 := by
  let ξ : ℝ → M := fun s ↦ γ (max s a)
  have hξ_eq_Ioo : ∀ s ∈ Ioo a 0, ξ =ᶠ[𝓝 s] γ := fun s hs ↦ by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr; simp [ξ, max_eq_left hr.1.le]
  have hAC : AbsolutelyContinuousOnInterval ξ a 0 := hcal.admissible.1.congr fun s hs ↦ by
    rw [uIcc_of_le ha] at hs; simp [ξ, max_eq_left hs.1]
  have hae : ∀ᵐ s ∂(volume.restrict (uIoc a 0)),
      L (curveVelocityLift I ξ s) = L (curveVelocityLift I γ s) := by
    rw [uIoc_of_le ha, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [volume.ae_ne 0] with s hs0 hsIoc
    have hIoo : s ∈ Ioo a 0 := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hs0⟩
    have hvel := (nhdsWithin_univ s ▸ (hξ_eq_Ioo s hIoo)).curveVelocityLiftWithin_eq (I := I)
      (by simp [ξ, max_eq_left hIoo.1.le])
    simp only [curveVelocityLiftWithin_univ] at hvel; exact congrArg L hvel
  have hint : IntervalIntegrable (fun s ↦ L (curveVelocityLift I ξ s)) volume a 0 :=
    hcal.admissible.2.congr_ae (hae.mono fun _ h ↦ h.symm)
  have hact : curveAction I L ξ a 0 = curveAction I L γ a 0 := by
    rw [curveAction_apply, curveAction_apply]
    exact intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae)
  refine ⟨⟨hAC, hint⟩, ?_⟩
  have hξ0 : ξ 0 = γ 0 := by simp [ξ, max_eq_left ha]
  have hξa : ξ a = γ a := by simp [ξ]
  change u (ξ 0) - u (ξ a) = curveAction I L ξ a 0 + c * (0 - a)
  rw [hξ0, hξa, hact, hcal.action_eq]

end Helpers

/-! ### Evolutive comparison for viscosity supersolutions -/

section EvolutiveComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma evolutive_subsol_ineq_at_chart_pt
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : Continuous u) {T : ℝ}
    {x₀ : M} {r η t_k : ℝ} {n : ℕ} (ht_pos : 0 < t_k) (ht_le : t_k ≤ T)
    (hcb_target : closedBall (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    {z_k z'_k : E} (hz_ball : z_k ∈ ball (extChartAt I x₀ x₀) r)
    (hx_src : (extChartAt I x₀).symm z_k ∈ (chartAt H_mod x₀).source)
    {w_fn : ℝ × M → ℝ}
    (hw_def : ∀ (t : ℝ) (y : M),
      w_fn (t, y) = manifoldLaxOleinik I (fenchelLagrangianBundle I H) t u y + c * t)
    (hmax : ∀ (t : ℝ) (z : E), t ∈ Icc 0 T → z ∈ closedBall (extChartAt I x₀ x₀) r →
      w_fn (t, (extChartAt I x₀).symm z) - u ((extChartAt I x₀).symm z'_k) -
        (((n : ℝ) + 1) / 2) * coordNormSq (z - z'_k) -
        coordNormSq (z - extChartAt I x₀ x₀) - η * t ≤
      w_fn (t_k, (extChartAt I x₀).symm z_k) - u ((extChartAt I x₀).symm z'_k) -
        (((n : ℝ) + 1) / 2) * coordNormSq (z_k - z'_k) -
        coordNormSq (z_k - extChartAt I x₀ x₀) - η * t_k) :
    η + H (TotalSpace.mk' (E →L[ℝ] ℝ) ((extChartAt I x₀).symm z_k)
      (((((n : ℝ) + 1) / 2) • fderiv ℝ (coordNormSq (E := E)) (z_k - z'_k) +
        fderiv ℝ (coordNormSq (E := E)) (z_k - extChartAt I x₀ x₀)) ∘L
        (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ
          ((extChartAt I x₀).symm z_k))) ≤ c := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let L := fenchelLagrangianBundle I H
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  have hL_conv := isFiberConvexLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  have hL_sup := isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  let φ := extChartAt I x₀; let c₀ : E := φ x₀; let x_k : M := φ.symm z_k
  let T_bdl := trivializationAt E (TangentSpace I) x₀
  let p_cov : E →L[ℝ] ℝ := (((n : ℝ) + 1) / 2) • fderiv ℝ (coordNormSq (E := E)) (z_k - z'_k)
  let q_cov : E →L[ℝ] ℝ := fderiv ℝ (coordNormSq (E := E)) (z_k - c₀)
  have hu_bdd := bddBelow_range_of_continuous hu x₀
  rw [← fenchelHamiltonian_fenchelLagrangianBundle_apply hH_conv hH_cont hH_sup,
    fenchelHamiltonian_apply]
  suffices hpt : ∀ w : TangentSpace I x_k,
      ((p_cov + q_cov) ∘L T_bdl.continuousLinearMapAt ℝ x_k) w -
        L (TotalSpace.mk' E x_k w) ≤ c - η by
    have hsup : sSup (Set.range fun w : TangentSpace I x_k ↦
        ((p_cov + q_cov) ∘L T_bdl.continuousLinearMapAt ℝ x_k) w -
          L (TotalSpace.mk' E x_k w)) ≤ c - η :=
      csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨w, rfl⟩; exact hpt w)
    change η + sSup (Set.range fun w : TangentSpace I x_k ↦
      ((p_cov + q_cov) ∘L T_bdl.continuousLinearMapAt ℝ x_k) w -
        L (TotalSpace.mk' E x_k w)) ≤ c
    linarith
  intro w
  let v : E := T_bdl.continuousLinearMapAt ℝ x_k w
  let γ : ℝ → M := fun s ↦ φ.symm (z_k + s • v)
  have hz_dist : dist z_k c₀ < r := mem_ball.mp hz_ball
  let δ : ℝ := min t_k ((r - dist z_k c₀) / (‖v‖ + 1))
  have hδ : 0 < δ := lt_min ht_pos (div_pos (sub_pos.mpr hz_dist) (by positivity))
  have hball_sub : ∀ s ∈ ball (0 : ℝ) δ, z_k + s • v ∈ ball c₀ r := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_right_comm]
    have hs_lt := (mem_ball_zero_iff.mp hs).trans_le (min_le_right _ _)
    have hmul_lt : ((r - dist z_k c₀) / (‖v‖ + 1)) * ‖v‖ <
        ((r - dist z_k c₀) / (‖v‖ + 1)) * (‖v‖ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one ‖v‖) (div_pos (sub_pos.mpr hz_dist) (by positivity))
    calc ‖z_k - c₀ + s • v‖ ≤ ‖z_k - c₀‖ + ‖s • v‖ := norm_add_le _ _
      _ = dist z_k c₀ + ‖s‖ * ‖v‖ := by rw [← dist_eq_norm, norm_smul]
      _ ≤ dist z_k c₀ + ((r - dist z_k c₀) / (‖v‖ + 1)) * ‖v‖ := by gcongr
      _ < dist z_k c₀ + ((r - dist z_k c₀) / (‖v‖ + 1)) * (‖v‖ + 1) := by linarith
      _ = r := by rw [div_mul_cancel₀ _ (by positivity)]; ring
  have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (ball (0 : ℝ) δ) := fun s hs ↦
    ((contMDiffOn_extChartAt_symm x₀ (z_k + s • v)
      (hcb_target (ball_subset_closedBall (hball_sub s hs)))).contMDiffAt
      (extChartAt_target_mem_nhds' (hcb_target (ball_subset_closedBall (hball_sub s hs))))).comp
      s ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.contMDiffAt.of_le
      le_top) |>.contMDiffWithinAt
  let f : ℝ → ℝ := fun s ↦ L (curveVelocityLift I γ s)
  have hf_cont : ContinuousOn f (ball (0 : ℝ) δ) :=
    hL_cont.comp_continuousOn (ContMDiffOn.continuousOn_curveVelocityLift hγ_c1 isOpen_ball)
  let F : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, f τ
  have hF_deriv : HasDerivAt F (f 0) 0 := intervalIntegral.integral_hasDerivAt_right
    IntervalIntegrable.refl (hf_cont.stronglyMeasurableAtFilter isOpen_ball 0 (mem_ball_self hδ))
    (hf_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ)))
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [neg_zero] using
        (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ ht ↦ neg_ne_zero.2 (ne_of_gt ht)))
  have hlim_lhs : Tendsto (fun h : ℝ ↦
      η + (((n : ℝ) + 1) / 2) * ((coordNormSq (z_k - z'_k) -
          coordNormSq ((z_k - z'_k) - h • v)) / h) +
        (coordNormSq (z_k - c₀) - coordNormSq ((z_k - c₀) - h • v)) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (η + p_cov v + q_cov v)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_slope_coordNormSq_sub _ v))).add
      (tendsto_slope_coordNormSq_sub _ v)
  have hlim_rhs : Tendsto (fun h : ℝ ↦ c + slope F 0 (-h)) (𝓝[>] (0 : ℝ)) (𝓝 (c + f 0)) :=
    tendsto_const_nhds.add ((hasDerivAt_iff_tendsto_slope.1 hF_deriv).comp hneg)
  have hineq : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      η + (((n : ℝ) + 1) / 2) * ((coordNormSq (z_k - z'_k) -
          coordNormSq ((z_k - z'_k) - h • v)) / h) +
        (coordNormSq (z_k - c₀) - coordNormSq ((z_k - c₀) - h • v)) / h ≤
        c + slope F 0 (-h) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
    have hh_pos : 0 < h := hh.1; have hh_le_tk : h ≤ t_k := hh.2.le.trans (min_le_left _ _)
    have hIcc_sub : Icc (-h) 0 ⊆ ball (0 : ℝ) δ := fun s hs ↦ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hs.1, hh.2], by linarith [hs.2, hh.2]⟩
    have hloc : LocallyLipschitzOn (Icc (-h) 0) γ := fun s hs ↦ by
      obtain ⟨δs, hδs, Ks, hLips⟩ :=
        TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt
          ((hγ_c1 s (hIcc_sub hs)).contMDiffAt (isOpen_ball.mem_nhds (hIcc_sub hs)))
      exact ⟨Ks, ball s δs, nhdsWithin_le_nhds (ball_mem_nhds s hδs), hLips⟩
    obtain ⟨K_γ, hK_γ⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
    have hadm_neg : IsActionAdmissibleOn I L γ (-h) 0 :=
      isActionAdmissibleOn_of_lipschitzOnWith hL_cont (by linarith) hK_γ
    let σ_seg : ℝ → M := fun s ↦ γ (s + (-h))
    have hadm_pos : IsActionAdmissibleOn I L σ_seg 0 h :=
      isActionAdmissibleOn_comp_add_right (by simpa [sub_eq_add_neg] using hadm_neg)
    have hact_pos : curveAction I L σ_seg 0 h = curveAction I L γ (-h) 0 := by
      simpa [sub_eq_add_neg] using curveAction_comp_add_right L γ 0 h (-h)
    have hlo_semi : manifoldLaxOleinik I L t_k u x_k =
        manifoldLaxOleinik I L h (manifoldLaxOleinik I L (t_k - h) u) x_k := by
      simpa [add_sub_cancel] using (manifoldLaxOleinik_add hL_conv hL_cont hL_sup hh_pos.le
        (sub_nonneg.mpr hh_le_tk) hu_bdd x_k).symm
    have hlo_le : manifoldLaxOleinik I L t_k u x_k ≤
        manifoldLaxOleinik I L (t_k - h) u (φ.symm (z_k - h • v)) +
          curveAction I L γ (-h) 0 := by
      rw [hlo_semi, ← show σ_seg 0 = φ.symm (z_k - h • v) by simp [σ_seg, γ, sub_eq_add_neg,
        neg_smul], ← hact_pos]
      exact manifoldLaxOleinik_le_add_curveAction hL_cont hL_sup hh_pos.le
        (bddBelow_range_manifoldLaxOleinik hL_cont hL_sup (sub_nonneg.mpr hh_le_tk) hu_bdd)
        hadm_pos (by simp [σ_seg, γ, x_k])
    have hz_mv_ball : z_k - h • v ∈ ball c₀ r := by
      simpa [sub_eq_add_neg, neg_smul] using
        hball_sub (-h) (hIcc_sub (left_mem_Icc.2 (by linarith)))
    have hmax_mv := hmax (t_k - h) (z_k - h • v) ⟨sub_nonneg.mpr hh_le_tk, by linarith⟩
      (ball_subset_closedBall hz_mv_ball)
    have hw_tk : w_fn (t_k, φ.symm z_k) = manifoldLaxOleinik I L t_k u x_k + c * t_k :=
      hw_def t_k (φ.symm z_k)
    have hw_mv : w_fn (t_k - h, φ.symm (z_k - h • v)) =
        manifoldLaxOleinik I L (t_k - h) u (φ.symm (z_k - h • v)) + c * (t_k - h) :=
      hw_def (t_k - h) (φ.symm (z_k - h • v))
    rw [show (z_k - h • v) - z'_k = (z_k - z'_k) - h • v by abel,
      show (z_k - h • v) - c₀ = (z_k - c₀) - h • v by abel] at hmax_mv
    dsimp only [L] at hlo_le hw_tk hw_mv; rw [curveAction_apply] at hlo_le
    have hdiff_le : η * h + (((n : ℝ) + 1) / 2) * (coordNormSq (z_k - z'_k) -
          coordNormSq ((z_k - z'_k) - h • v)) +
        (coordNormSq (z_k - c₀) - coordNormSq ((z_k - c₀) - h • v)) ≤
        c * h + ∫ s in (-h)..0, f s := by linarith
    have hF_eq : slope F 0 (-h) = (∫ s in (-h)..0, f s) / h := by
      rw [slope_def_field, show F (-h) - F 0 = -(∫ s in (-h)..0, f s) from by
        dsimp only [F]
        rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_symm]]
      field_simp [hh_pos.ne']; ring
    have hdiv := div_le_div_of_nonneg_right hdiff_le hh_pos.le
    have hlhs_eq : (η * h + (((n : ℝ) + 1) / 2) * (coordNormSq (z_k - z'_k) -
          coordNormSq ((z_k - z'_k) - h • v)) +
        (coordNormSq (z_k - c₀) - coordNormSq ((z_k - c₀) - h • v))) / h =
        η + (((n : ℝ) + 1) / 2) * ((coordNormSq (z_k - z'_k) -
          coordNormSq ((z_k - z'_k) - h • v)) / h) +
        (coordNormSq (z_k - c₀) - coordNormSq ((z_k - c₀) - h • v)) / h := by
      field_simp [hh_pos.ne']
    have hrhs_eq : (c * h + ∫ s in (-h)..0, f s) / h = c + (∫ s in (-h)..0, f s) / h := by
      field_simp [hh_pos.ne']
    rw [hF_eq]; linarith [hdiv]
  have hle_lim : η + p_cov v + q_cov v ≤ c + f 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hineq
  have hγ0 : γ 0 = x_k := by simp [γ, x_k]
  have hmf_v : mfderiv I 𝓘(ℝ, E) φ (γ 0) (curveVelocity I γ 0) = v := by
    have hev_φ : φ ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun s ↦ z_k + s • v := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with s hs
      exact φ.right_inv (hcb_target (ball_subset_closedBall (hball_sub s hs)))
    have hd_line : HasDerivAt (φ ∘ γ) v 0 := HasDerivAt.congr_of_eventuallyEq (by
      simpa only [zero_smul, add_zero, one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z_k) hev_φ
    have hγ0_c1 :=
      (hγ_c1 0 (mem_ball_self hδ)).contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
    exact (TauCeti.Manifold.hasDerivAt_comp_curve (mdifferentiableAt_extChartAt (I := I)
      (hγ0 ▸ hx_src)) (TauCeti.Manifold.hasMFDerivAt_curveVelocity
      (hγ0_c1.mdifferentiableAt one_ne_zero))).unique hd_line
  have hlift_eq : curveVelocityLift I γ 0 = TotalSpace.mk' E x_k w := by
    have hmf_eq : ∀ {y y' : M} (hy : y = y') (hx_y : y' ∈ (chartAt H_mod x₀).source)
        (u_v : TangentSpace I y) (w' : TangentSpace I y'),
        mfderiv I 𝓘(ℝ, E) φ y u_v = T_bdl.continuousLinearMapAt ℝ y' w' → HEq u_v w' := by
      rintro y y' rfl hx_y u_v w' hu_eq
      have hclm := congrArg (fun L ↦ L u_v)
        (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hx_y)
      have hxb : y ∈ T_bdl.baseSet := by simpa [T_bdl] using hx_y
      have hu_w : u_v = w' := by
        have h1 := congrArg (T_bdl.symmL ℝ y) (hclm.trans hu_eq)
        rwa [T_bdl.symmL_continuousLinearMapAt hxb,
          T_bdl.symmL_continuousLinearMapAt hxb] at h1
      subst hu_w; rfl
    rw [curveVelocityLift_apply]
    exact TotalSpace.ext hγ0 (hmf_eq hγ0 hx_src (curveVelocity I γ 0) w hmf_v)
  have hf0_eq : f 0 = L (TotalSpace.mk' E x_k w) := congrArg L hlift_eq
  rw [hf0_eq] at hle_lim
  change p_cov v + q_cov v - L (TotalSpace.mk' E x_k w) ≤ c - η; linarith

/-- **Evolutive comparison principle for viscosity supersolutions.** On a compact finite-dimensional
smooth Riemannian manifold without boundary, if `H` is continuous, fiberwise convex, and fiberwise
superlinear with Fenchel Lagrangian `L := fenchelLagrangianBundle I H`, and `u` is a stationary
viscosity supersolution of `H (x, d_x u) = c`, then
`manifoldLaxOleinik I L T u x + c * T ≤ u x` for all `T ≥ 0` and `x : M`. -/
theorem manifoldLaxOleinik_add_le_of_isStationaryHJSupersolution
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSupersolution I H c u)
    {T : ℝ} (hT : 0 ≤ T) (x : M) :
    manifoldLaxOleinik I (fenchelLagrangianBundle I H) T u x + c * T ≤ u x := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp
  by_contra hnot; push Not at hnot
  let L := fenchelLagrangianBundle I H
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  have hL_conv := isFiberConvexLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  have hL_sup := isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  let w : ℝ × M → ℝ := fun p ↦ manifoldLaxOleinik I L p.1 u p.2 + c * p.1
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) T ×ˢ univ) :=
    ((continuousOn_manifoldLaxOleinik hL_conv hL_cont hL_sup hu.continuous).mono
      (prod_mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0) Subset.rfl)).add
      (continuousOn_const.mul continuous_fst.continuousOn)
  have hcomp_TM : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨p_m, hp_m_mem, hp_m_max⟩ := hcomp_TM.exists_isMaxOn
    ⟨(T, x), ⟨⟨hT_pos.le, le_rfl (a := T)⟩, mem_univ x⟩⟩
    (show ContinuousOn (fun p : ℝ × M ↦ w p - u p.2) (Icc (0 : ℝ) T ×ˢ univ) from
      hw_cont.sub (hu.continuous.comp continuous_snd).continuousOn)
  set m₀ : ℝ := w p_m - u p_m.2
  have hm₀ : 0 < m₀ := by
    have h1 : w (T, x) - u x ≤ w p_m - u p_m.2 := hp_m_max ⟨⟨hT_pos.le, le_rfl⟩, mem_univ x⟩
    dsimp only [w] at h1; linarith
  set η : ℝ := m₀ / (2 * T); have hη : 0 < η := div_pos hm₀ (by positivity)
  obtain ⟨⟨t₀, x₀⟩, ht₀x₀_mem, ht₀x₀_max⟩ := hcomp_TM.exists_isMaxOn ⟨p_m, hp_m_mem⟩
    (show ContinuousOn (fun p : ℝ × M ↦ w p - u p.2 - η * p.1) (Icc (0 : ℝ) T ×ˢ univ) from
      (hw_cont.sub (hu.continuous.comp continuous_snd).continuousOn).sub
        (continuousOn_const.mul continuous_fst.continuousOn))
  set M₁ : ℝ := w (t₀, x₀) - u x₀ - η * t₀
  have hM₁_pos : 0 < M₁ := by
    have h1 := ht₀x₀_max hp_m_mem
    have hηt : η * p_m.1 ≤ m₀ / 2 := (mul_le_mul_of_nonneg_left hp_m_mem.1.2 hη.le).trans
      (le_of_eq (by dsimp only [η]; field_simp [hT_pos.ne']))
    change w p_m - u p_m.2 - η * p_m.1 ≤ w (t₀, x₀) - u x₀ - η * t₀ at h1
    dsimp only [M₁, m₀] at h1 ⊢; linarith
  have hM₁_max : ∀ p ∈ Icc (0 : ℝ) T ×ˢ (univ : Set M), w p - u p.2 - η * p.1 ≤ M₁ :=
    fun p hp ↦ ht₀x₀_max hp
  obtain ⟨B_wu, hB_wu⟩ := hcomp_TM.bddAbove_image
    ((hw_cont.norm).add ((hu.continuous.comp continuous_snd).norm.continuousOn))
  obtain ⟨B_u, hB_u⟩ := isCompact_univ.bddAbove_image hu.continuous.norm.continuousOn
  set T_bdl := trivializationAt E (TangentSpace I) x₀
  set ec := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  obtain ⟨C₁, _, hC₁⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x₀
  obtain ⟨r, hr, hcb_target, hcb_sub⟩ := exists_compact_chart_ball (I := I) x₀
    (inter_mem (chart_source_mem_nhds H_mod x₀) hC₁)
  set φ := extChartAt I x₀; set c₀ : E := φ x₀
  have hc₀_cb : c₀ ∈ closedBall c₀ r := mem_closedBall_self hr.le
  have hc₀_symm : φ.symm c₀ = x₀ := φ.left_inv (mem_extChartAt_source x₀)
  have hsymm_cont : ContinuousOn φ.symm (closedBall c₀ r) :=
    (continuousOn_extChartAt_symm x₀).mono hcb_target
  let K_prod : Set (ℝ × E × E) := Icc (0 : ℝ) T ×ˢ (closedBall c₀ r ×ˢ closedBall c₀ r)
  have hK_comp : IsCompact K_prod :=
    isCompact_Icc.prod ((isCompact_closedBall c₀ r).prod (isCompact_closedBall c₀ r))
  let Ψ : ℕ → ℝ × E × E → ℝ := fun n q ↦
    w (q.1, φ.symm q.2.1) - u (φ.symm q.2.2) -
      (((n : ℝ) + 1) / 2) * coordNormSq (q.2.1 - q.2.2) - coordNormSq (q.2.1 - c₀) - η * q.1
  have hΨ_cont : ∀ n : ℕ, ContinuousOn (Ψ n) K_prod := fun n ↦ by
    have hw_q : ContinuousOn (fun q : ℝ × E × E ↦ w (q.1, φ.symm q.2.1)) K_prod :=
      hw_cont.comp (continuous_fst.continuousOn.prodMk
        (hsymm_cont.comp (continuous_fst.comp continuous_snd).continuousOn fun _ hq ↦ hq.2.1))
        fun q hq ↦ ⟨hq.1, mem_univ _⟩
    have hu_q : ContinuousOn (fun q : ℝ × E × E ↦ u (φ.symm q.2.2)) K_prod :=
      hu.continuous.comp_continuousOn
        (hsymm_cont.comp (continuous_snd.comp continuous_snd).continuousOn fun _ hq ↦ hq.2.2)
    exact (((hw_q.sub hu_q).sub (continuous_const.mul (coordNormSq_contDiff.continuous.comp
      ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd)))).continuousOn).sub
      (coordNormSq_contDiff.continuous.comp
        ((continuous_fst.comp continuous_snd).sub continuous_const)).continuousOn).sub
      ((continuous_const (y := η)).mul continuous_fst).continuousOn
  choose q_seq hq_mem hq_max using fun n : ℕ ↦ hK_comp.exists_isMaxOn
    ⟨(t₀, c₀, c₀), mk_mem_prod ht₀x₀_mem.1 (mk_mem_prod hc₀_cb hc₀_cb)⟩ (hΨ_cont n)
  let t_seq : ℕ → ℝ := fun n ↦ (q_seq n).1
  let z_seq : ℕ → E := fun n ↦ (q_seq n).2.1; let z'_seq : ℕ → E := fun n ↦ (q_seq n).2.2
  have hΨ_t₀ : ∀ n : ℕ, M₁ ≤ Ψ n (t_seq n, z_seq n, z'_seq n) := fun n ↦ by
    have h0 := hq_max n (mk_mem_prod ht₀x₀_mem.1 (mk_mem_prod hc₀_cb hc₀_cb))
    change Ψ n (t₀, c₀, c₀) ≤ Ψ n (q_seq n) at h0
    rwa [show Ψ n (t₀, c₀, c₀) = M₁ by simp [Ψ, hc₀_symm, M₁]] at h0
  have hdiff_zero : Tendsto (fun n ↦ z_seq n - z'_seq n) atTop (𝓝 0) := by
    refine tendsto_zero_of_tendsto_coordNormSq (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ 2 * (max B_wu 0 + max B_u 0 - M₁) / ((n : ℝ) + 1)) atTop (𝓝 0))
      (fun _ ↦ coordNormSq_nonneg _) fun n ↦ ?_)
    have h1 := hΨ_t₀ n
    have hwb : |w (t_seq n, φ.symm (z_seq n))| ≤ B_wu :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans
        (hB_wu ⟨(t_seq n, φ.symm (z_seq n)), ⟨(hq_mem n).1, mem_univ _⟩, rfl⟩)
    have hub : |u (φ.symm (z'_seq n))| ≤ B_u := hB_u ⟨_, mem_univ _, rfl⟩
    have hwu : w (t_seq n, φ.symm (z_seq n)) - u (φ.symm (z'_seq n)) ≤ max B_wu 0 + max B_u 0 := by
      linarith [(abs_le.mp hwb).2, (abs_le.mp hub).1, le_max_left B_wu 0, le_max_left B_u 0]
    have hq := coordNormSq_nonneg (z_seq n - c₀)
    have hηt : 0 ≤ η * t_seq n := mul_nonneg hη.le (hq_mem n).1.1
    have hmul : (((n : ℝ) + 1) / 2) * coordNormSq (z_seq n - z'_seq n) ≤
        max B_wu 0 + max B_u 0 - M₁ := by
      dsimp only [Ψ, t_seq, z_seq, z'_seq] at h1; linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
  obtain ⟨⟨t_bar, z_bar, z'_bar⟩, hbar_mem, σ, hσ_mono, hσ_lim⟩ :=
    hK_comp.isSeqCompact fun n ↦ hq_mem n
  have hzw_eq : z_bar = z'_bar := sub_eq_zero.mp <| tendsto_nhds_unique
    (((continuous_fst.comp continuous_snd).sub
      (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hσ_lim)
    (hdiff_zero.comp hσ_mono.tendsto_atTop)
  have ht_sub_lim : Tendsto (fun k ↦ t_seq (σ k)) atTop (𝓝 t_bar) :=
    continuous_fst.continuousAt.tendsto.comp hσ_lim
  have hz_sub_lim : Tendsto (fun k ↦ z_seq (σ k)) atTop (𝓝 z_bar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hσ_lim
  have hz'_sub_lim : Tendsto (fun k ↦ z'_seq (σ k)) atTop (𝓝 z'_bar) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hσ_lim
  have hx_sub_lim : Tendsto (fun k ↦ φ.symm (z_seq (σ k))) atTop (𝓝 (φ.symm z_bar)) :=
    (hsymm_cont.continuousWithinAt hbar_mem.2.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hz_sub_lim, Eventually.of_forall fun k ↦ (hq_mem (σ k)).2.1⟩)
  have hy_sub_lim : Tendsto (fun k ↦ φ.symm (z'_seq (σ k))) atTop (𝓝 (φ.symm z'_bar)) :=
    (hsymm_cont.continuousWithinAt hbar_mem.2.2).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hz'_sub_lim, Eventually.of_forall fun k ↦ (hq_mem (σ k)).2.2⟩)
  have hw_sub_lim : Tendsto (fun k ↦ w (t_seq (σ k), φ.symm (z_seq (σ k)))) atTop
      (𝓝 (w (t_bar, φ.symm z_bar))) :=
    (hw_cont.continuousWithinAt ⟨hbar_mem.1, mem_univ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht_sub_lim.prodMk_nhds hx_sub_lim,
        Eventually.of_forall fun k ↦ ⟨(hq_mem (σ k)).1, mem_univ _⟩⟩)
  have hlim_val : Tendsto (fun k ↦ w (t_seq (σ k), φ.symm (z_seq (σ k))) -
      u (φ.symm (z'_seq (σ k))) - coordNormSq (z_seq (σ k) - c₀) - η * t_seq (σ k)) atTop
      (𝓝 (w (t_bar, φ.symm z_bar) - u (φ.symm z'_bar) -
        coordNormSq (z_bar - c₀) - η * t_bar)) :=
    ((hw_sub_lim.sub (hu.continuous.continuousAt.tendsto.comp hy_sub_lim)).sub
      ((coordNormSq_contDiff.continuous.comp
        (continuous_id.sub (continuous_const (y := c₀)))).continuousAt.tendsto.comp
          hz_sub_lim)).sub (tendsto_const_nhds.mul ht_sub_lim)
  have hge_M₁ : M₁ ≤ w (t_bar, φ.symm z_bar) - u (φ.symm z_bar) -
      coordNormSq (z_bar - c₀) - η * t_bar := by
    rw [← hzw_eq] at hlim_val
    refine ge_of_tendsto hlim_val (Eventually.of_forall fun k ↦ ?_)
    have h1 := hΨ_t₀ (σ k)
    have hnn : 0 ≤ (((σ k : ℝ) + 1) / 2) * coordNormSq (z_seq (σ k) - z'_seq (σ k)) :=
      mul_nonneg (by positivity) (coordNormSq_nonneg _)
    dsimp only [Ψ, t_seq, z_seq, z'_seq] at h1 ⊢; linarith
  have hz_bar_eq : z_bar = c₀ := by
    have hle := hM₁_max (t_bar, φ.symm z_bar) ⟨hbar_mem.1, mem_univ _⟩
    by_contra hne; linarith [coordNormSq_pos (sub_ne_zero.mpr hne)]
  have hz'_bar_eq : z'_bar = c₀ := hzw_eq.symm.trans hz_bar_eq
  have ht_bar_pos : 0 < t_bar := by
    refine lt_of_le_of_ne hbar_mem.1.1 (Ne.symm fun h0 ↦ ?_)
    have hbar0 : w (t_bar, φ.symm z_bar) - u (φ.symm z_bar) -
        coordNormSq (z_bar - c₀) - η * t_bar = 0 := by simp [h0, hz_bar_eq, hc₀_symm, w]
    linarith
  have hz_lim : Tendsto (fun k ↦ z_seq (σ k)) atTop (𝓝 c₀) := hz_bar_eq ▸ hz_sub_lim
  have hz'_lim : Tendsto (fun k ↦ z'_seq (σ k)) atTop (𝓝 c₀) := hz'_bar_eq ▸ hz'_sub_lim
  have hev_cond : ∀ᶠ k in atTop,
      0 < t_seq (σ k) ∧ z_seq (σ k) ∈ ball c₀ r ∧ z'_seq (σ k) ∈ ball c₀ r :=
    ((ht_sub_lim.eventually (Ioi_mem_nhds ht_bar_pos)).and
      (hz_lim.eventually (ball_mem_nhds c₀ hr))).and
      (hz'_lim.eventually (ball_mem_nhds c₀ hr)) |>.mono fun k ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩
  let p_cov : ℕ → E →L[ℝ] ℝ := fun k ↦
    (((σ k : ℝ) + 1) / 2) • fderiv ℝ (coordNormSq (E := E)) (z_seq (σ k) - z'_seq (σ k))
  let q_cov : ℕ → E →L[ℝ] ℝ := fun k ↦ fderiv ℝ (coordNormSq (E := E)) (z_seq (σ k) - c₀)
  let x_seq : ℕ → M := fun k ↦ φ.symm (z_seq (σ k))
  let y_seq : ℕ → M := fun k ↦ φ.symm (z'_seq (σ k))
  have hsup_ineq : ∀ᶠ k in atTop,
      c ≤ H (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq k)
        (p_cov k ∘L T_bdl.continuousLinearMapAt ℝ (y_seq k))) := by
    filter_upwards [hev_cond] with k ⟨_, _, hw_ball⟩
    have hw_cb := (hq_mem (σ k)).2.2
    have hy_src : y_seq k ∈ (chartAt H_mod x₀).source := (hcb_sub ⟨z'_seq (σ k), hw_cb, rfl⟩).1
    let g₂ : E → ℝ := fun e ↦ w (t_seq (σ k), x_seq k) -
      (((σ k : ℝ) + 1) / 2) * coordNormSq (z_seq (σ k) - e) -
      coordNormSq (z_seq (σ k) - c₀) - η * t_seq (σ k)
    have hψ₂_c1 : ContMDiffAt I 𝓘(ℝ) 1 (g₂ ∘ φ) (y_seq k) :=
      (((contDiff_const.sub (contDiff_const.mul ((coordNormSq_contDiff (E := E)).of_le (by simp)
        |>.comp (contDiff_const.sub contDiff_id)))).sub
        contDiff_const).sub contDiff_const).contDiffAt.contMDiffAt.comp (y_seq k)
        ((contMDiffOn_extChartAt (I := I) (n := (1 : ℕ∞ω)) (x := x₀) (y_seq k) hy_src).contMDiffAt
          ((chartAt H_mod x₀).open_source.mem_nhds hy_src))
    have hψ₂_min : IsLocalMin (fun y ↦ u y - (g₂ ∘ φ) y) (y_seq k) := by
      filter_upwards [image_ball_mem_nhds x₀ hcb_target hw_cb hw_ball hy_src] with y hy
      rcases hy with ⟨v, hv, rfl⟩
      have hle : Ψ (σ k) (t_seq (σ k), z_seq (σ k), v) ≤ Ψ (σ k) (q_seq (σ k)) :=
        hq_max (σ k) ⟨(hq_mem (σ k)).1, ⟨(hq_mem (σ k)).2.1, ball_subset_closedBall hv⟩⟩
      have hrv : φ (φ.symm v) = v := φ.right_inv (hcb_target (ball_subset_closedBall hv))
      have hrw : φ (y_seq k) = z'_seq (σ k) := φ.right_inv (hcb_target hw_cb)
      change u (y_seq k) - (g₂ ∘ φ) (y_seq k) ≤ u (φ.symm v) - (g₂ ∘ φ) (φ.symm v)
      dsimp only [Ψ, g₂, Function.comp_apply, x_seq, y_seq, t_seq, z_seq, z'_seq] at hle hrw ⊢
      rw [hrv, hrw]; linarith
    have hψ₂_mf : (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq k)
        (mfderiv I 𝓘(ℝ) (g₂ ∘ φ) (y_seq k)) : CotangentBundle I M) =
        TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq k)
          (p_cov k ∘L T_bdl.continuousLinearMapAt ℝ (y_seq k)) := by
      have hrw : φ (y_seq k) = z'_seq (σ k) := φ.right_inv (hcb_target hw_cb)
      have hfn : g₂ = fun e : E ↦ w (t_seq (σ k), x_seq k) -
          (((σ k : ℝ) + 1) / 2) * coordNormSq (e - z_seq (σ k)) -
          coordNormSq (z_seq (σ k) - c₀) - η * t_seq (σ k) := by
        ext e; dsimp only [g₂]
        rw [show z_seq (σ k) - e = -(e - z_seq (σ k)) by abel, coordNormSq_neg]
      have h1 : HasFDerivAt g₂ (p_cov k) (φ (y_seq k)) := by
        rw [hfn]
        have ha : HasFDerivAt (fun e : E ↦
            (((σ k : ℝ) + 1) / 2) * coordNormSq (e - z_seq (σ k)))
            (-p_cov k) (φ (y_seq k)) := by
          have hneg : fderiv ℝ (coordNormSq (E := E)) (z'_seq (σ k) - z_seq (σ k)) =
              -fderiv ℝ (coordNormSq (E := E)) (z_seq (σ k) - z'_seq (σ k)) := by
            rw [show z'_seq (σ k) - z_seq (σ k) = -(z_seq (σ k) - z'_seq (σ k)) by abel,
              fderiv_coordNormSq_neg]
          refine (((hasFDerivAt_coordNormSq (φ (y_seq k) - z_seq (σ k))).comp (φ (y_seq k))
            ((hasFDerivAt_id (φ (y_seq k))).sub_const (z_seq (σ k)))).const_mul
            (((σ k : ℝ) + 1) / 2)).congr_fderiv ?_
          rw [ContinuousLinearMap.comp_id,
            ← (hasFDerivAt_coordNormSq (φ (y_seq k) - z_seq (σ k))).fderiv, hrw, hneg, smul_neg]
        simpa only [sub_neg_eq_add, zero_add, sub_zero] using
          (((hasFDerivAt_const (w (t_seq (σ k), x_seq k)) (φ (y_seq k))).fun_sub ha).fun_sub
            (hasFDerivAt_const (coordNormSq (z_seq (σ k) - c₀)) (φ (y_seq k)))).fun_sub
            (hasFDerivAt_const (η * t_seq (σ k)) (φ (y_seq k)))
      exact mk_mfderiv_comp_extChartAt_eq hy_src h1
    have hsup := hu.zero_le hψ₂_c1 hψ₂_min
    rw [hψ₂_mf] at hsup; dsimp only at hsup; linarith
  have hsub_ineq : ∀ᶠ k in atTop,
      η + H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq k)
        ((p_cov k + q_cov k) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq k))) ≤ c := by
    filter_upwards [hev_cond] with k ⟨ht_pos, hz_ball, _⟩
    have hx_src : x_seq k ∈ (chartAt H_mod x₀).source :=
      (hcb_sub ⟨z_seq (σ k), (hq_mem (σ k)).2.1, rfl⟩).1
    refine evolutive_subsol_ineq_at_chart_pt hH_cont hH_conv hH_sup hu.continuous ht_pos
      (hq_mem (σ k)).1.2 hcb_target hz_ball hx_src (w_fn := w) (fun _ _ ↦ rfl) ?_
    intro t z ht hz
    have hle : Ψ (σ k) (t, z, z'_seq (σ k)) ≤ Ψ (σ k) (q_seq (σ k)) :=
      hq_max (σ k) ⟨ht, ⟨hz, (hq_mem (σ k)).2.2⟩⟩
    exact hle
  have hq_lim_all : Tendsto q_cov atTop (𝓝 0) := by
    have hzc : Tendsto (fun k ↦ z_seq (σ k) - c₀) atTop (𝓝 0) := by
      simpa only [sub_self] using hz_lim.sub (tendsto_const_nhds (x := c₀))
    have hc := (continuous_fderiv_coordNormSq (E := E)).continuousAt.tendsto.comp hzc
    rwa [fderiv_coordNormSq_zero] at hc
  have hp_bdd : ∃ K_p : ℝ, ∀ᶠ k in atTop, ‖p_cov k‖ ≤ K_p := by
    have hq_bdd : ∀ᶠ k in atTop, ‖q_cov k‖ ≤ 1 :=
      (hq_lim_all.eventually (Metric.ball_mem_nhds 0 one_pos)).mono fun k hk ↦ by
        simpa [mem_ball, dist_zero_right] using hk.le
    refine ⟨max 0 (coercivityBound I H (c - η)) * C₁ + 1, ?_⟩
    filter_upwards [hsub_ineq, hq_bdd] with k hk_H hk_q
    have hx_mem := hcb_sub ⟨z_seq (σ k), (hq_mem (σ k)).2.1, rfl⟩
    have hx_T : x_seq k ∈ T_bdl.baseSet := by simpa [T_bdl] using hx_mem.1
    have hk_H' : H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq k)
        ((p_cov k + q_cov k) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq k))) ≤ c - η := by
      linarith
    have hnorm_cov : ‖((p_cov k + q_cov k) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq k) :
        TangentSpace I (x_seq k) →L[ℝ] ℝ)‖ ≤ max 0 (coercivityBound I H (c - η)) :=
      (norm_le_coercivityBound hH_sup hk_H').trans (le_max_right _ _)
    have hcomp_id : p_cov k + q_cov k =
        ((p_cov k + q_cov k) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq k)) ∘L
          T_bdl.symmL ℝ (x_seq k) := by ext v; simp [T_bdl.continuousLinearMapAt_symmL hx_T v]
    have hpq_norm : ‖p_cov k + q_cov k‖ ≤ max 0 (coercivityBound I H (c - η)) * C₁ := by
      rw [hcomp_id]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hnorm_cov hx_mem.2.le (norm_nonneg _) (le_max_left _ _))
    have htri : ‖p_cov k‖ ≤ ‖p_cov k + q_cov k‖ + ‖q_cov k‖ := by
      simpa using norm_sub_le (p_cov k + q_cov k) (q_cov k)
    linarith
  obtain ⟨K_p, hp_ev⟩ := hp_bdd; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hp_ev
  obtain ⟨p_bar, _, τ, hτ_mono, hτ_lim⟩ := (isCompact_closedBall (0 : E →L[ℝ] ℝ) K_p).isSeqCompact
    (fun k ↦ by simpa [mem_closedBall, dist_zero_right] using hN₀ (k + N₀) (Nat.le_add_left N₀ k))
  let idx : ℕ → ℕ := fun m ↦ τ m + N₀
  have hidx_top : Tendsto idx atTop atTop := Filter.tendsto_atTop.mpr fun b ↦
    (Filter.tendsto_atTop.mp hτ_mono.tendsto_atTop b).mono fun m hm ↦
      hm.trans (Nat.le_add_right _ _)
  have hx_lim : Tendsto (fun m ↦ x_seq (idx m)) atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun m ↦ φ.symm (z_seq (σ (idx m)))) atTop (𝓝 (φ.symm c₀)) :=
      (hsymm_cont.continuousWithinAt hc₀_cb).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hz_lim.comp hidx_top, Eventually.of_forall fun m ↦ (hq_mem (σ (idx m))).2.1⟩)
    rwa [hc₀_symm] at h0
  have hy_lim : Tendsto (fun m ↦ y_seq (idx m)) atTop (𝓝 x₀) := by
    have h0 : Tendsto (fun m ↦ φ.symm (z'_seq (σ (idx m)))) atTop (𝓝 (φ.symm c₀)) :=
      (hsymm_cont.continuousWithinAt hc₀_cb).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hz'_lim.comp hidx_top, Eventually.of_forall fun m ↦ (hq_mem (σ (idx m))).2.2⟩)
    rwa [hc₀_symm] at h0
  have hp_sub_lim : Tendsto (fun m ↦ p_cov (idx m)) atTop (𝓝 p_bar) := hτ_lim
  have hpq_lim : Tendsto (fun m ↦ p_cov (idx m) + q_cov (idx m)) atTop (𝓝 p_bar) := by
    simpa only [add_zero, Function.comp_apply] using hp_sub_lim.add (hq_lim_all.comp hidx_top)
  have hec_cont : ContinuousWithinAt (fun z : M × (E →L[ℝ] ℝ) ↦
      (TotalSpace.mk' (E →L[ℝ] ℝ) z.1 (ec.symm z.1 z.2) : CotangentBundle I M))
      (ec.baseSet ×ˢ univ) (x₀, p_bar) :=
    ec.continuousOn_symm.continuousWithinAt
      ⟨FiberBundle.mem_baseSet_trivializationAt' x₀, mem_univ _⟩
  let z_lim : CotangentBundle I M := TotalSpace.mk x₀ (ec.symm x₀ p_bar)
  have hcov_lim : ∀ {a_seq : ℕ → M} {r_seq : ℕ → E →L[ℝ] ℝ},
      (∀ m, a_seq m ∈ (chartAt H_mod x₀).source) →
      Tendsto a_seq atTop (𝓝 x₀) → Tendsto r_seq atTop (𝓝 p_bar) →
      Tendsto (fun m ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (a_seq m)
        (r_seq m ∘L T_bdl.continuousLinearMapAt ℝ (a_seq m))) atTop (𝓝 z_lim) :=
    fun ha_src ha_lim hr_lim ↦ (hec_cont.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ha_lim.prodMk_nhds hr_lim, Eventually.of_forall fun m ↦
        ⟨by simpa [ec] using ha_src m, mem_univ _⟩⟩)).congr fun m ↦
      ec_symm_eq_mk_comp (ha_src m) _
  have hcov_x_lim := hcov_lim
    (fun m ↦ (hcb_sub ⟨z_seq (σ (idx m)), (hq_mem (σ (idx m))).2.1, rfl⟩).1) hx_lim hpq_lim
  have hcov_y_lim := hcov_lim
    (fun m ↦ (hcb_sub ⟨z'_seq (σ (idx m)), (hq_mem (σ (idx m))).2.2, rfl⟩).1) hy_lim hp_sub_lim
  have hdiff_ev : ∀ᶠ m in atTop,
      η ≤ H (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq (idx m))
          (p_cov (idx m) ∘L T_bdl.continuousLinearMapAt ℝ (y_seq (idx m)))) -
        H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq (idx m))
          ((p_cov (idx m) + q_cov (idx m)) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq (idx m)))) := by
    filter_upwards [hidx_top.eventually hsub_ineq, hidx_top.eventually hsup_ineq] with m h1 h2
    linarith
  have hdiff_lim : Tendsto (fun m ↦
      H (TotalSpace.mk' (E →L[ℝ] ℝ) (y_seq (idx m))
          (p_cov (idx m) ∘L T_bdl.continuousLinearMapAt ℝ (y_seq (idx m)))) -
        H (TotalSpace.mk' (E →L[ℝ] ℝ) (x_seq (idx m))
          ((p_cov (idx m) + q_cov (idx m)) ∘L T_bdl.continuousLinearMapAt ℝ (x_seq (idx m)))))
      atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using
      (hH_cont.continuousAt.tendsto.comp hcov_y_lim).sub
        (hH_cont.continuousAt.tendsto.comp hcov_x_lim)
  have hη0 := ge_of_tendsto hdiff_lim hdiff_ev
  linarith

end EvolutiveComparison

/-! ### Fathi's Weak KAM–viscosity equivalence and infinite backward calibration -/

section WeakKAMEquivalence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma le_manifoldLaxOleinik_add_of_isStationaryHJSubsolution
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u)
    {t : ℝ} (ht : 0 ≤ t) (x : M) :
    u x ≤ manifoldLaxOleinik I (fenchelLagrangianBundle I H) t u x + c * t := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  let L := fenchelLagrangianBundle I H
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  have hL_conv := isFiberConvexLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  have hL_sup := isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  rw [← sub_le_iff_le_add, manifoldLaxOleinik_of_pos I L ht_pos]
  refine le_csInf ⟨_, ⟨x, rfl⟩⟩ ?_; rintro _ ⟨y, rfl⟩
  obtain ⟨γ, hγ, h0, ht_eq, hmin⟩ :=
    exists_minimizer_minimalAction hL_conv hL_cont hL_sup ht_pos y x
  have hdom := hu.sub_le_curveAction_add hH_cont hH_conv hH_sup ht_pos.le hγ
  rw [h0, ht_eq, hmin, sub_zero] at hdom; linarith

private lemma isStationaryHJSubsolution_of_manifoldLaxOleinik_le
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu_cont : Continuous u)
    (hle : ∀ t : ℝ, 0 ≤ t → ∀ x : M,
      u x ≤ manifoldLaxOleinik I (fenchelLagrangianBundle I H) t u x + c * t) :
    IsStationaryHJSubsolution I H c u := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let L := fenchelLagrangianBundle I H
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  have hL_sup := isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  refine isStationaryHJSubsolution_of_domination hH_cont hH_conv hH_sup hu_cont
    fun a b hab γ hγ ↦ ?_
  change IsActionAdmissibleOn I L γ a b at hγ
  have ht : 0 ≤ b - a := sub_nonneg.mpr hab
  let γ' : ℝ → M := fun s ↦ γ (s + a)
  have hγ' : IsActionAdmissibleOn I L γ' 0 (b - a) :=
    isActionAdmissibleOn_comp_add_right (by simpa [zero_add, sub_add_cancel] using hγ)
  have hact' : curveAction I L γ' 0 (b - a) = curveAction I L γ a b := by
    simpa [zero_add, sub_add_cancel] using curveAction_comp_add_right L γ 0 (b - a) a
  have h1 := hle (b - a) ht (γ b)
  have h2 := manifoldLaxOleinik_le_add_curveAction hL_cont hL_sup ht
    (bddBelow_range_of_continuous hu_cont (γ b)) hγ' (x := γ b) (by simp [γ', sub_add_cancel])
  rw [show γ' 0 = γ a by simp [γ'], hact'] at h2
  change u (γ b) - u (γ a) ≤ curveAction I L γ a b + c * (b - a); linarith

private lemma isStationaryHJSupersolution_of_manifoldLaxOleinik_eq
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu_cont : Continuous u)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x : M,
      manifoldLaxOleinik I (fenchelLagrangianBundle I H) t u x + c * t = u x) :
    IsStationaryHJSupersolution I H c u := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hu_sub := isStationaryHJSubsolution_of_manifoldLaxOleinik_le hH_cont hH_conv hH_sup hu_cont
    fun t ht x ↦ (hinv t ht x).ge
  let L := fenchelLagrangianBundle I H
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  have hL_conv := isFiberConvexLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  have hL_sup := isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  obtain ⟨R, hR_pos, hcal_lip, _⟩ := exists_calibrated_lipschitzConst hH_cont hH_conv hH_sup c
  refine isStationaryHJSupersolution_iff.mpr ⟨hu_cont, fun x₀ ψ hψ hmin ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set φ := extChartAt I x₀; set T_bdl := trivializationAt E (TangentSpace I) x₀
  set ec := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  have hψ_cd := hψ.contDiffAt_comp_extChartAt_symm
  let p_E : E →L[ℝ] ℝ := fderiv ℝ (ψ ∘ φ.symm) (φ x₀)
  have hp_fd : HasFDerivAt (ψ ∘ φ.symm) p_E (φ x₀) :=
    (hψ_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hmf_ψ : (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀) : CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (p_E ∘L T_bdl.continuousLinearMapAt ℝ x₀) := by
    have h1 := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
      (mem_extChartAt_source x₀) (hψ_cd.differentiableAt one_ne_zero)
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H_mod x₀)] at h1
    exact CotangentBundle.ext rfl fun v ↦ congrArg (fun L ↦ L v) h1
  let q_field : (y : M) → TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ p_E ∘L T_bdl.continuousLinearMapAt ℝ y
  have hH_cont_x₀ : ContinuousAt
      (fun y : M ↦ H (TotalSpace.mk' (E →L[ℝ] ℝ) y (q_field y))) x₀ := by
    have hec_at : ContinuousAt (fun y : M ↦
        (TotalSpace.mk' (E →L[ℝ] ℝ) y (ec.symm y p_E) : CotangentBundle I M)) x₀ :=
      ((ec.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
        fun y hy ↦ ⟨hy, mem_univ _⟩).continuousAt
        (ec.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hq_eq : (fun y : M ↦
        (TotalSpace.mk' (E →L[ℝ] ℝ) y (ec.symm y p_E) : CotangentBundle I M)) =ᶠ[𝓝 x₀]
        (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (q_field y)) := by
      filter_upwards [chart_source_mem_nhds H_mod x₀] with y hy; exact ec_symm_eq_mk_comp hy p_E
    exact hH_cont.continuousAt.comp (hec_at.congr hq_eq)
  obtain ⟨r₀, hr₀, C_φ, hsrc_r₀, hLip_φ⟩ := exists_lipschitzOnWith_extChartAt (I := I) x₀
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hH_cont_x₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hmin
  let ε' : ℝ := ε / (2 * ((C_φ : ℝ) * R + 1)); have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhds_iff.mp (hp_fd.isLittleO.bound hε')
  let bound_r : ℝ := min (min r₀ δ₁) (min δ₂ (δ₃ / ((C_φ : ℝ) + 1)))
  have hbound_r : 0 < bound_r :=
    lt_min (lt_min hr₀ hδ₁) (lt_min hδ₂ (div_pos hδ₃ (by positivity)))
  let t : ℝ := bound_r / (2 * (R + 1)); have ht : 0 < t := div_pos hbound_r (by positivity)
  obtain ⟨γ, hadm, hγt, hmin_lo⟩ :=
    exists_minimizer_manifoldLaxOleinik hL_conv hL_cont hL_sup ht hu_cont x₀
  have hcal : IsCalibratedCurveOn I L c u γ 0 t := by
    refine ⟨hadm, ?_⟩; have h0 := hinv t ht.le x₀; rw [hmin_lo] at h0; rw [hγt]; linarith
  have hLip_γ : LipschitzOnWith R.toNNReal γ (Icc 0 t) := (hcal_lip hu_sub ht.le hcal).2
  have hγ_ball : ∀ s ∈ Icc 0 t, dist (γ s) x₀ < bound_r := fun s hs ↦ by
    have h1 := hLip_γ.dist_le_mul s hs t (right_mem_Icc.2 ht.le)
    rw [hγt, Real.coe_toNNReal R hR_pos.le, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hs.2)] at h1
    have hRt : R * t < bound_r := by
      dsimp only [t]
      calc R * (bound_r / (2 * (R + 1))) < (R + 1) * (bound_r / (2 * (R + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one R) (div_pos hbound_r (by positivity))
        _ = bound_r / 2 := by field_simp [(by positivity : R + 1 ≠ 0)]
        _ < bound_r := half_lt_self hbound_r
    exact (h1.trans (mul_le_mul_of_nonneg_left (sub_le_self t hs.1) hR_pos.le)).trans_lt hRt
  have hγ_src : ∀ s ∈ Icc 0 t, γ s ∈ (chartAt H_mod x₀).source := fun s hs ↦
    hsrc_r₀ (mem_closedBall.mpr ((hγ_ball s hs).le.trans
      ((min_le_left _ _).trans (min_le_left _ _))))
  have hφ_lip : LipschitzOnWith (C_φ * R.toNNReal) (φ ∘ γ) (Icc 0 t) :=
    hLip_φ.comp hLip_γ fun s hs ↦
      mem_closedBall.mpr ((hγ_ball s hs).le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hφ0_ball : ‖φ (γ 0) - φ x₀‖ < δ₃ := by
    have hdist0 := hγ_ball 0 (left_mem_Icc.2 ht.le)
    have h1 := hLip_φ.dist_le_mul (γ 0)
      (mem_closedBall.mpr (hdist0.le.trans ((min_le_left _ _).trans (min_le_left _ _))))
      x₀ (mem_closedBall_self hr₀.le)
    rw [dist_eq_norm] at h1
    calc ‖φ (γ 0) - φ x₀‖ ≤ (C_φ : ℝ) * dist (γ 0) x₀ := h1
      _ ≤ ((C_φ : ℝ) + 1) * dist (γ 0) x₀ := by gcongr; linarith
      _ < ((C_φ : ℝ) + 1) * (δ₃ / ((C_φ : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left (hdist0.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
            (by positivity)
      _ = δ₃ := mul_div_cancel₀ _ (by positivity)
  have hψ_diff : ψ x₀ - ψ (γ 0) ≤ p_E (φ x₀ - φ (γ 0)) + ε' * ((C_φ : ℝ) * R * t) := by
    have hbound := hball₃ (mem_ball_iff_norm.mpr hφ0_ball)
    dsimp only [mem_ofPred_eq] at hbound
    have hrev : φ.symm (φ (γ 0)) = γ 0 :=
      φ.left_inv (extChartAt_source I x₀ ▸ hγ_src 0 (left_mem_Icc.2 ht.le))
    have hrev0 : φ.symm (φ x₀) = x₀ := φ.left_inv (mem_extChartAt_source x₀)
    simp only [Function.comp_apply, hrev, hrev0, Real.norm_eq_abs] at hbound
    have habs : ψ x₀ - ψ (γ 0) - p_E (φ x₀ - φ (γ 0)) ≤ ε' * ‖φ (γ 0) - φ x₀‖ := by
      have hsub := (abs_le.mp hbound).1; rw [map_sub] at hsub ⊢; linarith
    have hnorm_φ : ‖φ (γ 0) - φ x₀‖ ≤ (C_φ : ℝ) * R * t := by
      have h1 := hφ_lip.dist_le_mul 0 (left_mem_Icc.2 ht.le) t (right_mem_Icc.2 ht.le)
      simp only [Function.comp_apply, hγt, dist_eq_norm, NNReal.coe_mul,
        Real.coe_toNNReal R hR_pos.le] at h1
      simpa [Real.dist_eq, abs_of_nonneg ht.le] using h1
    nlinarith
  have hψ_u : u x₀ - u (γ 0) ≤ ψ x₀ - ψ (γ 0) := by
    have hloc := hball₂ (γ 0) ((hγ_ball 0 (left_mem_Icc.2 ht.le)).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp only at hloc; linarith
  let f_p : ℝ → ℝ := fun s ↦ p_E (φ (γ s))
  have hf_p_ac : AbsolutelyContinuousOnInterval f_p 0 t :=
    ((p_E.lipschitzWith.comp_lipschitzOnWith hφ_lip).mono
      (uIcc_of_le ht.le).subset).absolutelyContinuousOnInterval
  have hftc : p_E (φ x₀ - φ (γ 0)) = ∫ s in 0..t, deriv f_p s := by
    rw [map_sub, ← hγt]; exact hf_p_ac.integral_deriv_eq_sub.symm
  have hae_deriv : ∀ᵐ s ∂(volume.restrict (uIoc 0 t)),
      deriv f_p s = q_field (γ s) (curveVelocity I γ s) := by
    rw [uIoc_of_le ht.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (hadm.1.ae_mdifferentiableAt (I := I))]
      with s hs hsIoc
    have hγs_src := hγ_src s (Ioc_subset_Icc_self hsIoc)
    have hcd := TauCeti.Manifold.hasDerivAt_comp_curve
      (mdifferentiableAt_extChartAt (I := I) hγs_src)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hs hsIoc))
    have hfp_deriv := p_E.hasFDerivAt.comp_hasDerivAt s hcd
    have hclm := congrArg (fun L ↦ L (curveVelocity I γ s))
      (TangentBundle.continuousLinearMapAt_trivializationAt hγs_src)
    change deriv (⇑p_E ∘ ↑(extChartAt I x₀) ∘ γ) s = _
    rw [hfp_deriv.deriv]; exact congrArg p_E hclm.symm
  have hint_q : IntervalIntegrable (fun s ↦ q_field (γ s) (curveVelocity I γ s)) volume 0 t :=
    hf_p_ac.intervalIntegrable_deriv.congr_ae hae_deriv
  have hint_eq : ∫ s in 0..t, deriv f_p s = ∫ s in 0..t, q_field (γ s) (curveVelocity I γ s) :=
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_deriv)
  have hH₀ : ∀ s ∈ Icc 0 t,
      H (TotalSpace.mk' (E →L[ℝ] ℝ) (γ s) (q_field (γ s))) ≤
        H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀)) + ε / 2 := fun s hs ↦ by
    have h1 := hball₁ ((hγ_ball s hs).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at h1; have h2 := (abs_lt.mp h1).2
    have hq0 : TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (q_field x₀) =
        (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀) : CotangentBundle I M) :=
      hmf_ψ.symm
    change H (TotalSpace.mk' (E →L[ℝ] ℝ) (γ s) (q_field (γ s))) -
        H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (q_field x₀)) < ε / 2 at h2
    rw [hq0] at h2; linarith
  have hYF_int : ∫ s in 0..t, q_field (γ s) (curveVelocity I γ s) ≤
      curveAction I L γ 0 t +
        (H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀)) + ε / 2) * t := by
    have hpt : ∀ s ∈ Icc 0 t, q_field (γ s) (curveVelocity I γ s) ≤
        L (curveVelocityLift I γ s) +
          (H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀)) + ε / 2) := fun s hs ↦ by
      have hYF := apply_le_fenchelLagrangianBundle_add hH_cont hH_sup
        (curveVelocityLift I γ s) (q_field (γ s))
      rw [curveVelocityLift_proj, curveVelocityLift_snd] at hYF
      change q_field (γ s) (curveVelocity I γ s) ≤
        H (TotalSpace.mk' (E →L[ℝ] ℝ) (γ s) (q_field (γ s))) + L (curveVelocityLift I γ s) at hYF
      linarith [hH₀ s hs]
    have hm := intervalIntegral.integral_mono_on ht.le hint_q
      (hadm.2.add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add hadm.2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t _,
      ← curveAction_apply] at hm
    exact hm
  have hcal_eq : u x₀ - u (γ 0) = curveAction I L γ 0 t + c * t := by
    simpa [hγt] using hcal.action_eq
  have hct_le : c * t ≤
      (H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀)) + ε / 2) * t +
        ε' * ((C_φ : ℝ) * R * t) := by linarith
  have hdiv : c ≤ H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) ψ x₀)) + ε / 2 +
      ε' * ((C_φ : ℝ) * R) := by
    have h1 := div_le_div_of_nonneg_right hct_le ht.le
    rw [mul_div_cancel_right₀ _ ht.ne', add_div, mul_div_cancel_right₀ _ ht.ne',
      show ε' * ((C_φ : ℝ) * R * t) / t = ε' * ((C_φ : ℝ) * R) by field_simp [ht.ne']] at h1
    exact h1
  have hε'_le : ε' * ((C_φ : ℝ) * R) ≤ ε / 2 := by
    dsimp only [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg C_φ.coe_nonneg hR_pos.le, hε.le]
  linarith

/-- **Fathi's Weak KAM–Viscosity Equivalence.** On a compact finite-dimensional smooth Riemannian
manifold without boundary, for a continuous fiberwise convex superlinear Hamiltonian `H` with
Fenchel Lagrangian `L := fenchelLagrangianBundle I H`, a function `u : M → ℝ` is a stationary
viscosity solution of `H (x, d_x u) = c` if and only if `u` is continuous and satisfies the
backward Lax–Oleinik invariance identity `manifoldLaxOleinik I L t u x + c * t = u x` for all
`t ≥ 0` and `x : M`. -/
theorem isStationaryHJSolution_iff_manifoldLaxOleinik
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} :
    IsStationaryHJSolution I H c u ↔
      Continuous u ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : M,
          manifoldLaxOleinik I (fenchelLagrangianBundle I H) t u x + c * t = u x := by
  refine ⟨fun hu ↦ ⟨hu.1.continuous, fun t ht x ↦ le_antisymm
    (manifoldLaxOleinik_add_le_of_isStationaryHJSupersolution hH_cont hH_conv hH_sup hu.2 ht x)
    (le_manifoldLaxOleinik_add_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu.1 ht x)⟩,
    fun ⟨hu_cont, hinv⟩ ↦ ⟨isStationaryHJSubsolution_of_manifoldLaxOleinik_le hH_cont hH_conv
      hH_sup hu_cont fun t ht x ↦ (hinv t ht x).ge,
      isStationaryHJSupersolution_of_manifoldLaxOleinik_eq hH_cont hH_conv hH_sup hu_cont hinv⟩⟩

/-- On a nonempty compact finite-dimensional smooth Riemannian manifold without boundary, any
constant `c : ℝ` for which a continuous function `u` satisfies Lax–Oleinik invariance
`manifoldLaxOleinik I (fenchelLagrangianBundle I H) t u x + c * t = u x` for all `t ≥ 0` must
equal Mañé's critical value `criticalValue I H`. -/
theorem criticalValue_eq_of_manifoldLaxOleinik_add_eq [Nonempty M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu_cont : Continuous u)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x : M,
      manifoldLaxOleinik I (fenchelLagrangianBundle I H) t u x + c * t = u x) :
    c = criticalValue I H := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  exact (criticalValue_eq_of_isStationaryHJSolution hH_cont hH_sup
    ((isStationaryHJSolution_iff_manifoldLaxOleinik hH_cont hH_conv hH_sup).mpr
      ⟨hu_cont, hinv⟩)).symm

/-- **Backward infinite calibration characterization of critical viscosity solutions.** On a
compact finite-dimensional smooth Riemannian manifold without boundary, for a continuous fiberwise
convex superlinear Hamiltonian `H` with Fenchel Lagrangian `L := fenchelLagrangianBundle I H`, a
function `u : M → ℝ` is a stationary viscosity solution at Mañé's critical value
`c := criticalValue I H` if and only if `u` is a stationary viscosity subsolution at level `c`
and every `x : M` is the endpoint `γ 0 = x` of a backward infinite `u`-calibrated curve
`γ : ℝ → M` for `L + c`. -/
theorem isStationaryHJSolution_iff_exists_isBackwardCalibratedCurve
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {u : M → ℝ} :
    IsStationaryHJSolution I H (criticalValue I H) u ↔
      IsStationaryHJSubsolution I H (criticalValue I H) u ∧
        ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧
          IsBackwardCalibratedCurve I (fenchelLagrangianBundle I H) (criticalValue I H) u γ := by
  let c := criticalValue I H; let L := fenchelLagrangianBundle I H
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  have hL_conv := isFiberConvexLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  have hL_sup := isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup
  constructor
  · intro hu
    refine ⟨hu.1, fun x ↦ ?_⟩
    have hinv := ((isStationaryHJSolution_iff_manifoldLaxOleinik hH_cont hH_conv hH_sup).mp hu).2
    obtain ⟨R, hR_pos, hcal_lip, _⟩ := exists_calibrated_lipschitzConst hH_cont hH_conv hH_sup c
    have hex_n : ∀ n : ℕ, ∃ ξ : ℝ → M, ξ 0 = x ∧
        IsCalibratedCurveOn I L c u ξ (-((n : ℝ) + 1)) 0 ∧
        LipschitzOnWith R.toNNReal ξ (Iic (0 : ℝ)) := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      obtain ⟨η, hadm, hη_end, hmin_lo⟩ :=
        exists_minimizer_manifoldLaxOleinik hL_conv hL_cont hL_sup hn_pos hu.1.continuous x
      have hcal_η : IsCalibratedCurveOn I L c u η 0 ((n : ℝ) + 1) := by
        refine ⟨hadm, ?_⟩
        have h0 := hinv ((n : ℝ) + 1) hn_pos.le x; rw [hmin_lo] at h0; rw [hη_end]; linarith
      let γ_n : ℝ → M := fun s ↦ η (s + ((n : ℝ) + 1))
      have hcal_n := IsCalibratedCurveOn.comp_add_right (a := -((n : ℝ) + 1)) (b := 0)
        (τ := (n : ℝ) + 1) (by simpa only [neg_add_cancel, zero_add] using hcal_η)
      have hLip_n := (hcal_lip hu.1 (by linarith) hcal_n).2
      let ξ_n : ℝ → M := fun s ↦ γ_n (max s (-((n : ℝ) + 1)))
      have hξ_Lip : LipschitzOnWith R.toNNReal ξ_n (Iic (0 : ℝ)) := by
        refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
        have h1 := hLip_n.dist_le_mul _ ⟨le_max_right _ _, max_le hs (by linarith)⟩
          _ ⟨le_max_right _ _, max_le ht (by linarith)⟩
        rw [Real.coe_toNNReal R hR_pos.le] at h1 ⊢
        have hmax_dist : dist (max s (-((n : ℝ) + 1))) (max t (-((n : ℝ) + 1))) ≤ dist s t := by
          simp only [Real.dist_eq]; exact abs_max_sub_max_le_abs s t (-((n : ℝ) + 1))
        exact h1.trans (mul_le_mul_of_nonneg_left hmax_dist hR_pos.le)
      have hξ0 : ξ_n 0 = x := by
        dsimp only [ξ_n, γ_n]; rw [max_eq_left (by linarith : -((n : ℝ) + 1) ≤ 0), zero_add, hη_end]
      exact ⟨ξ_n, hξ0, isCalibratedCurveOn_clamp_left (by linarith) hcal_n, hξ_Lip⟩
    choose ξ hξ_zero hξ_cal hξ_Lip using hex_n
    let B (k : ℕ) := BoundedContinuousFunction (Icc (-(k : ℝ)) 0) M
    let K_set (k : ℕ) : Set (B k) := {f : B k | LipschitzWith R.toNNReal f}
    have hK_compact : ∀ k : ℕ, IsCompact (K_set k) := fun k ↦ by
      have : CompactSpace (Icc (-(k : ℝ)) 0) := isCompact_iff_compactSpace.1 isCompact_Icc
      have hclosed : IsClosed (K_set k) := by
        have heq : K_set k = ⋂ (p : Icc (-(k : ℝ)) 0 × Icc (-(k : ℝ)) 0),
            {f : B k | dist (f p.1) (f p.2) ≤ R * dist p.1 p.2} := by
          ext f
          simp only [K_set, mem_ofPred_eq, mem_iInter, lipschitzWith_iff_dist_le_mul,
            Real.coe_toNNReal R hR_pos.le, Prod.forall]
        rw [heq]; refine isClosed_iInter fun p ↦ isClosed_le ?_ continuous_const
        exact ((continuous_apply p.1).comp BoundedContinuousFunction.continuous_coe).dist
          ((continuous_apply p.2).comp BoundedContinuousFunction.continuous_coe)
      have hequi : Equicontinuous (fun f : K_set k ↦ (f.1 : Icc (-(k : ℝ)) 0 → M)) := by
        rw [Equicontinuous]; intro t; rw [Metric.equicontinuousAt_iff]; intro ε hε
        refine ⟨ε / (R + 1), by positivity, fun s hst ⟨f, hf⟩ ↦ ?_⟩
        calc dist (f t) (f s) ≤ R * dist t s := by
              have h1 := hf.dist_le_mul t s; rwa [Real.coe_toNNReal R hR_pos.le] at h1
          _ = R * dist s t := by rw [dist_comm]
          _ ≤ R * (ε / (R + 1)) := mul_le_mul_of_nonneg_left hst.le hR_pos.le
          _ < (R + 1) * (ε / (R + 1)) := mul_lt_mul_of_pos_right (lt_add_one R) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      exact BoundedContinuousFunction.arzela_ascoli₁ (K_set k) hclosed hequi
    let F : ℕ → Π k : ℕ, B k := fun n k ↦
      have : CompactSpace (Icc (-(k : ℝ)) 0) := isCompact_iff_compactSpace.1 isCompact_Icc
      BoundedContinuousFunction.mkOfCompact
        ⟨fun t : Icc (-(k : ℝ)) 0 ↦ ξ n t.1,
          ((hξ_Lip n).mono fun _ (ht : _ ∈ Icc (-(k : ℝ)) 0) ↦ ht.2).continuousOn.domRestrict⟩
    obtain ⟨F_lim, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_univ_pi hK_compact).isSeqCompact (x := F)
      fun n k _ ↦ LipschitzWith.of_dist_le_mul fun s t ↦ (hξ_Lip n).dist_le_mul s.1 s.2.2 t.1 t.2.2
    have hF_unif : ∀ k : ℕ, TendstoUniformly (fun j t ↦ F (φ j) k t) (F_lim k) atTop := fun k ↦
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ((tendsto_pi_nhds.mp hφ_lim) k)
    have hF_compat : ∀ (k₁ k₂ : ℕ) (t : ℝ) (ht₁ : t ∈ Icc (-(k₁ : ℝ)) 0)
        (ht₂ : t ∈ Icc (-(k₂ : ℝ)) 0), F_lim k₁ ⟨t, ht₁⟩ = F_lim k₂ ⟨t, ht₂⟩ :=
      fun k₁ k₂ t ht₁ ht₂ ↦ by
        have h1 := (hF_unif k₁).tendsto_at ⟨t, ht₁⟩
        have heq : (fun j ↦ F (φ j) k₁ ⟨t, ht₁⟩) = (fun j ↦ F (φ j) k₂ ⟨t, ht₂⟩) := rfl
        rw [heq] at h1; exact tendsto_nhds_unique h1 ((hF_unif k₂).tendsto_at ⟨t, ht₂⟩)
    let γ : ℝ → M := fun t ↦
      if ht : t ≤ 0 then F_lim (Nat.ceil (-t)) ⟨t, ⟨by linarith [Nat.le_ceil (-t)], ht⟩⟩ else x
    have hγ_eq : ∀ (k : ℕ) (t : ℝ) (ht : t ∈ Icc (-(k : ℝ)) 0), γ t = F_lim k ⟨t, ht⟩ :=
      fun k t ht ↦ by
        dsimp only [γ]; split_ifs with h_le
        · exact hF_compat (Nat.ceil (-t)) k t ⟨by linarith [Nat.le_ceil (-t)], h_le⟩ ht
        · exact absurd ht.2 h_le
    have hγ0 : γ 0 = x := by
      have h1 := (hF_unif 0).tendsto_at ⟨0, ⟨by simp, le_rfl⟩⟩
      have h2 : (fun j ↦ F (φ j) 0 ⟨0, ⟨by simp, le_rfl⟩⟩) = fun _ ↦ x := by
        ext j; exact hξ_zero (φ j)
      rw [h2] at h1; rw [hγ_eq 0 0 ⟨by simp, le_rfl⟩]
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    refine ⟨γ, hγ0, fun t ht ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge t
    have hunif_t : TendstoUniformlyOn (fun j ↦ ξ (φ j)) γ atTop (Icc (-t) 0) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp (hF_unif k) ε hε] with j hj s hs
      have hs_k : s ∈ Icc (-(k : ℝ)) 0 := ⟨by linarith [hs.1], hs.2⟩
      rw [hγ_eq k s hs_k]; exact hj ⟨s, hs_k⟩
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hφ_mono.tendsto_atTop.eventually_ge_atTop (Nat.ceil t))
    have hcal_tail : ∀ j : ℕ, IsCalibratedCurveOn I L c u (ξ (φ (j + J₀))) (-t) 0 := fun j ↦ by
      have h1 : (Nat.ceil t : ℝ) ≤ φ (j + J₀) := by
        exact_mod_cast hJ₀ (j + J₀) (Nat.le_add_left J₀ j)
      have h2 := Nat.le_ceil t
      exact (hξ_cal (φ (j + J₀))).mono hH_cont hH_conv hH_sup hu.1
        (by linarith) (by linarith) le_rfl
    have hlim_rhs : Tendsto (fun j ↦ u x - u (ξ (φ (j + J₀)) (-t)) - c * (0 - -t)) atTop
        (𝓝 (u x - u (γ (-t)) - c * (0 - -t))) :=
      (tendsto_const_nhds.sub (hu.1.continuous.continuousAt.tendsto.comp
        ((hunif_t.tendsto_at (left_mem_Icc.2 (by linarith))).comp
          (tendsto_add_atTop_nat J₀)))).sub tendsto_const_nhds
    have hadm_γ_and_le : ∀ ε > 0, IsActionAdmissibleOn I L γ (-t) 0 ∧
        curveAction I L γ (-t) 0 ≤ u x - u (γ (-t)) - c * (0 - -t) + ε := fun ε hε ↦ by
      obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim_rhs ε hε)
      have hunif_tail : TendstoUniformlyOn (fun j ↦ ξ (φ (j + J₁ + J₀))) γ atTop (Icc (-t) 0) := by
        rw [Metric.tendstoUniformlyOn_iff] at hunif_t ⊢; intro ε' hε'
        obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (hunif_t ε' hε')
        refine eventually_atTop.mpr ⟨J₂, fun j hj s hs ↦ ?_⟩
        simpa [add_assoc] using hJ₂ (j + J₁ + J₀) (by omega) s hs
      refine isActionAdmissibleOn_and_curveAction_le_of_tendstoUniformlyOn hL_conv hL_cont hL_sup
        (by linarith : -t ≤ 0) (fun j ↦ (hcal_tail (j + J₁)).admissible) (fun j ↦ ?_) hunif_tail
      have hact_eq := (hcal_tail (j + J₁)).action_eq; rw [hξ_zero] at hact_eq
      have hbound := (abs_lt.mp (Real.dist_eq _ _ ▸ hJ₁ (j + J₁) (Nat.le_add_left J₁ j))).2
      linarith
    have hadm_γ := (hadm_γ_and_le 1 one_pos).1
    have hle_γ : curveAction I L γ (-t) 0 + c * (0 - -t) ≤ u (γ 0) - u (γ (-t)) := by
      rw [hγ0]; exact le_of_forall_pos_le_add fun ε hε ↦ by linarith [(hadm_γ_and_le ε hε).2]
    exact ⟨hadm_γ, le_antisymm (hu.1.sub_le_curveAction_add hH_cont hH_conv hH_sup (by linarith)
      hadm_γ) hle_γ⟩
  · rintro ⟨hu_sub, hback⟩
    refine (isStationaryHJSolution_iff_manifoldLaxOleinik hH_cont hH_conv hH_sup).mpr
      ⟨hu_sub.continuous, fun t ht x ↦ le_antisymm ?_
        (le_manifoldLaxOleinik_add_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu_sub ht x)⟩
    obtain ⟨γ, hγ0, hγ_back⟩ := hback x; have hcal := hγ_back.on_neg_zero ht
    let γ' : ℝ → M := fun s ↦ γ (s + (-t))
    have hadm' : IsActionAdmissibleOn I L γ' 0 t :=
      isActionAdmissibleOn_comp_add_right (a := 0) (b := t) (τ := -t)
        (by simpa only [zero_add, add_neg_cancel] using hcal.admissible)
    have hact' : curveAction I L γ' 0 t = curveAction I L γ (-t) 0 := by
      simpa [sub_eq_add_neg] using curveAction_comp_add_right L γ 0 t (-t)
    have hlo := manifoldLaxOleinik_le_add_curveAction hL_cont hL_sup ht
      (bddBelow_range_of_continuous hu_sub.continuous x) hadm' (x := x) (by simp [γ', hγ0])
    have hcal_eq := hcal.action_eq; rw [hγ0] at hcal_eq
    rw [show γ' 0 = γ (-t) by simp [γ'], hact'] at hlo; linarith

end WeakKAMEquivalence

/-! ### Mañé's variational principle -/

section ManeVariationalPrinciple

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [Nonempty M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  [MeasurableSpace (TangentBundle I M)] [BorelSpace (TangentBundle I M)]

/-- **Mañé's variational principle (attainment).** On a compact nonempty finite-dimensional smooth
Riemannian manifold without boundary, for a continuous fiberwise convex superlinear Hamiltonian `H`
with Fenchel Lagrangian `L := fenchelLagrangianBundle I H`, there exists a compactly supported
closed probability measure `μ` on `TangentBundle I M` (with nonempty support) such that `L` is
`μ`-integrable and `∫ z, (L z + criticalValue I H) ∂μ = 0` (equivalently,
`∫ z, L z ∂μ = -criticalValue I H`). -/
theorem exists_isClosedMeasure_integral_fenchelLagrangian_eq_neg_criticalValue
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    ∃ μ : ProbabilityMeasure (TangentBundle I M),
      IsClosedMeasure I μ ∧
        (μ : Measure (TangentBundle I M)).support.Nonempty ∧
        IsCompact (μ : Measure (TangentBundle I M)).support ∧
        Integrable (fenchelLagrangianBundle I H) (μ : Measure (TangentBundle I M)) ∧
        ∫ z, (fenchelLagrangianBundle I H z + criticalValue I H)
          ∂(μ : Measure (TangentBundle I M)) = 0 ∧
        ∫ z, fenchelLagrangianBundle I H z ∂(μ : Measure (TangentBundle I M)) =
          -criticalValue I H := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let c := criticalValue I H; let L := fenchelLagrangianBundle I H
  have hL_cont := continuous_fenchelLagrangianBundle hH_cont hH_sup
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨γ, hγ0, hγ_back⟩ :=
    ((isStationaryHJSolution_iff_exists_isBackwardCalibratedCurve hH_cont hH_conv hH_sup).mp hu).2 x
  obtain ⟨R, hR_pos, _, hback_lip⟩ := exists_calibrated_lipschitzConst hH_cont hH_conv hH_sup c
  have hγ_lip := (hback_lip hu.1 hγ_back).2
  let a_seq : ℕ → ℝ := fun n ↦ -((n : ℝ) + 1); let b_seq : ℕ → ℝ := fun _ ↦ 0
  have hab : ∀ n : ℕ, a_seq n < b_seq n := fun n ↦ by dsimp only [a_seq, b_seq]; linarith
  have hLip_n : ∀ n : ℕ, LipschitzOnWith R.toNNReal γ (Icc (a_seq n) (b_seq n)) := fun n ↦
    hγ_lip.mono fun _ ht ↦ ht.2
  have hlen : Tendsto (fun n ↦ b_seq n - a_seq n) atTop atTop := by
    simpa [a_seq, b_seq] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨φ, μ, hφ_mono, _, hclosed_μ, hsupp_μ, htend_int⟩ :=
    exists_subseq_tendsto_isClosedMeasure_of_lipschitz (I := I) isClosed_univ hab hLip_n
      (fun _ _ _ ↦ mem_univ _) hlen
  have hsupp_ball : (μ : Measure (TangentBundle I M)).support ⊆
      {z : TangentBundle I M | ‖z.2‖ ≤ R} := fun z hz ↦ by
    simpa [Real.coe_toNNReal R hR_pos.le] using (hsupp_μ hz).1
  have hK_ball := isCompact_tangentBundle_norm_le (I := I) (M := M) R
  have := I.locallyCompactSpace
  have := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H_mod M
  have : SecondCountableTopology (TangentBundle I M) :=
    TauCeti.FiberBundle.secondCountableTopology_totalSpace
  have hsupp_compact := hK_ball.of_isClosed_subset Measure.isClosed_support hsupp_ball
  have hsupp_ne : (μ : Measure (TangentBundle I M)).support.Nonempty := by
    rw [nonempty_iff_ne_empty]; intro hemp
    have h0 : (μ : Measure (TangentBundle I M)) univ = 0 := by
      have h1 := Measure.measure_compl_support (μ := (μ : Measure (TangentBundle I M)))
      rwa [hemp, compl_empty] at h1
    have h1 : (μ : Measure (TangentBundle I M)) univ = 1 := measure_univ
    exact absurd (h0.symm.trans h1) zero_ne_one
  have hL_int := integrable_of_continuous_of_support_subset_isCompact hK_ball hsupp_ball hL_cont
  obtain ⟨B_u, hB_u⟩ := isCompact_univ.bddAbove_image hu.1.continuous.norm.continuousOn
  have htend_Lc := htend_int (hL_cont.add continuous_const : Continuous fun z ↦ L z + c)
  have hlim_zero : Tendsto (fun k ↦ (b_seq (φ k) - a_seq (φ k))⁻¹ *
      ∫ t in a_seq (φ k)..b_seq (φ k), (L (curveVelocityLift I γ t) + c)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ (2 * max B_u 0) / ((φ k : ℝ) + 1)) ?_ ?_
    · intro k
      have hcal := hγ_back.on_neg_zero (by positivity : (0 : ℝ) ≤ (φ k : ℝ) + 1)
      have hact := hcal.action_eq; rw [hγ0] at hact
      have hint_eq : ∫ t in a_seq (φ k)..b_seq (φ k), (L (curveVelocityLift I γ t) + c) =
          u x - u (γ (a_seq (φ k))) := by
        dsimp only [a_seq, b_seq] at hact ⊢
        rw [intervalIntegral.integral_add hcal.admissible.2 intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, ← curveAction_apply]; linarith
      have hden_pos : 0 < (φ k : ℝ) + 1 := by positivity
      have hden_eq : b_seq (φ k) - a_seq (φ k) = (φ k : ℝ) + 1 := by
        dsimp only [a_seq, b_seq]; ring
      rw [hint_eq, hden_eq, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hden_pos, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      calc |u x - u (γ (a_seq (φ k)))| ≤ |u x| + |u (γ (a_seq (φ k)))| := abs_sub _ _
        _ ≤ max B_u 0 + max B_u 0 := add_le_add
            ((hB_u ⟨x, mem_univ _, rfl⟩).trans (le_max_left _ _))
            ((hB_u ⟨_, mem_univ _, rfl⟩).trans (le_max_left _ _))
        _ = 2 * max B_u 0 := by ring
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hint_Lc : ∫ z, (L z + c) ∂(μ : Measure (TangentBundle I M)) = 0 :=
    tendsto_nhds_unique htend_Lc hlim_zero
  have hint_L : ∫ z, L z ∂(μ : Measure (TangentBundle I M)) = -c := by
    have h := hint_Lc
    rw [integral_add hL_int (integrable_const c), integral_const, probReal_univ, one_smul] at h
    linarith
  exact ⟨μ, hclosed_μ, hsupp_ne, hsupp_compact, hL_int, hint_Lc, hint_L⟩

/-- **Mañé's variational principle (infimum formula).** On a compact nonempty finite-dimensional
smooth Riemannian manifold without boundary, for a continuous fiberwise convex superlinear
Hamiltonian `H` with Fenchel Lagrangian `L := fenchelLagrangianBundle I H`, the infimum of
`∫ z, L z ∂μ` over all closed probability measures `μ` on `TangentBundle I M` against which `L`
is integrable equals `-criticalValue I H`. -/
theorem sInf_integral_fenchelLagrangian_eq_neg_criticalValue
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    sInf {r : ℝ | ∃ μ : ProbabilityMeasure (TangentBundle I M),
      IsClosedMeasure I μ ∧
        Integrable (fenchelLagrangianBundle I H) (μ : Measure (TangentBundle I M)) ∧
        r = ∫ z, fenchelLagrangianBundle I H z ∂(μ : Measure (TangentBundle I M))} =
      -criticalValue I H := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  obtain ⟨μ₀, hμ₀_closed, _, _, hμ₀_int, _, hμ₀_val⟩ :=
    exists_isClosedMeasure_integral_fenchelLagrangian_eq_neg_criticalValue hH_cont hH_conv hH_sup
  have hmem : -criticalValue I H ∈ {r : ℝ | ∃ μ : ProbabilityMeasure (TangentBundle I M),
      IsClosedMeasure I μ ∧
        Integrable (fenchelLagrangianBundle I H) (μ : Measure (TangentBundle I M)) ∧
        r = ∫ z, fenchelLagrangianBundle I H z ∂(μ : Measure (TangentBundle I M))} :=
    ⟨μ₀, hμ₀_closed, hμ₀_int, hμ₀_val.symm⟩
  have hlb : ∀ r ∈ {r : ℝ | ∃ μ : ProbabilityMeasure (TangentBundle I M),
      IsClosedMeasure I μ ∧
        Integrable (fenchelLagrangianBundle I H) (μ : Measure (TangentBundle I M)) ∧
        r = ∫ z, fenchelLagrangianBundle I H z ∂(μ : Measure (TangentBundle I M))},
      -criticalValue I H ≤ r := by
    rintro _ ⟨μ, hμ_closed, hμ_int, rfl⟩
    exact neg_le_integral_fenchelLagrangian_of_isClosedMeasure hH_cont hH_conv hH_sup hu.1
      hμ_closed hμ_int
  exact le_antisymm (csInf_le ⟨-criticalValue I H, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

end ManeVariationalPrinciple

/-! ### Non-vacuity witness -/

section Witnesses

/-- Concrete non-vacuity witness on the unit circle `S¹ ⊆ ℂ` with kinetic Hamiltonian
`H (x, p) = (1 / 2) * ‖p‖ ^ 2`: the constant function `u = 0` is a stationary viscosity solution
at `criticalValue = 0`, satisfies Lax–Oleinik invariance, admits backward infinite calibrated
curves, and achieves Mañé's variational minimum `0`. -/
theorem witness_circle_evolutive :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M)
      (_ : IsManifold (𝓡 1) ∞ M) (_ : RiemannianBundle fun x : M ↦ TangentSpace (𝓡 1) x)
      (_ : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : M ↦ TangentSpace (𝓡 1) x))
      (_ : IsRiemannianManifold (𝓡 1) M) (_ : CompactSpace M) (_ : Nonempty M)
      (_ : MeasurableSpace (TangentBundle (𝓡 1) M)) (_ : BorelSpace (TangentBundle (𝓡 1) M)),
      let H : CotangentBundle (𝓡 1) M → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
      Continuous H ∧ IsFiberConvexHamiltonian (𝓡 1) H ∧
      IsFiberSuperlinearHamiltonian (𝓡 1) H ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : M,
        manifoldLaxOleinik (𝓡 1) (fenchelLagrangianBundle (𝓡 1) H) t (fun _ ↦ (0 : ℝ)) x = 0) ∧
      (∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧
        IsBackwardCalibratedCurve (𝓡 1) (fenchelLagrangianBundle (𝓡 1) H)
          (criticalValue (𝓡 1) H) (fun _ ↦ (0 : ℝ)) γ) ∧
      sInf {r : ℝ | ∃ μ : ProbabilityMeasure (TangentBundle (𝓡 1) M),
        IsClosedMeasure (𝓡 1) μ ∧
          Integrable (fenchelLagrangianBundle (𝓡 1) H) (μ : Measure (TangentBundle (𝓡 1) M)) ∧
          r = ∫ z, fenchelLagrangianBundle (𝓡 1) H z
            ∂(μ : Measure (TangentBundle (𝓡 1) M))} = 0 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
  have : PreconnectedSpace (Metric.sphere (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1
      (IsConnected.isPreconnected (isConnected_sphere hrank (0 : ℂ) zero_le_one))
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  let instM : MetricSpace (Metric.sphere (0 : ℂ) 1) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) (Metric.sphere (0 : ℂ) 1)
  let _ : MetricSpace (Metric.sphere (0 : ℂ) 1) := instM
  let _ : PseudoMetricSpace (Metric.sphere (0 : ℂ) 1) := instM.toPseudoMetricSpace
  let _ : MeasurableSpace (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1)) :=
    borel (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1))
  have : BorelSpace (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1)) := ⟨rfl⟩
  let x₀ : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  have hne : Nonempty (Metric.sphere (0 : ℂ) 1) := ⟨x₀⟩
  have instContRiem : IsContMDiffRiemannianBundle (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.instIsContMDiffRiemannianBundleSphere (E := ℂ) (n := 1)).of_le (by simp)
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) x) :=
    instContRiem.toIsContinuousRiemannianBundle
  have : IsManifold (𝓡 1) ∞ (Metric.sphere (0 : ℂ) 1) := IsManifold.of_le (n := ⊤) le_top
  let H : CotangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hH_cont : Continuous H := continuous_const.mul ((TauCeti.CotangentBundle.continuous_norm_snd
    (I := 𝓡 1) (M := Metric.sphere (0 : ℂ) 1)).pow 2)
  have hH_conv : IsFiberConvexHamiltonian (𝓡 1) H :=
    isFiberConvexHamiltonian_half_norm_sq (I := 𝓡 1)
  have hH_sup : IsFiberSuperlinearHamiltonian (𝓡 1) H :=
    isFiberSuperlinearHamiltonian_half_norm_sq (I := 𝓡 1)
  have hsol : IsStationaryHJSolution (𝓡 1) H 0 (fun _ ↦ 0) :=
    (isStationaryHJSolution_iff_of_contMDiff contMDiff_const).mpr fun x ↦ by
      have hm : (mfderiv (𝓡 1) 𝓘(ℝ) (fun _ : Metric.sphere (0 : ℂ) 1 ↦ (0 : ℝ)) x :
          TangentSpace (𝓡 1) x →L[ℝ] ℝ) = 0 := by
        ext v; rw [(hasMFDerivAt_const (0 : ℝ) x).mfderiv]
      have hmf : (TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x
          (mfderiv (𝓡 1) 𝓘(ℝ) (fun _ : Metric.sphere (0 : ℂ) 1 ↦ (0 : ℝ)) x) :
          CotangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1)) =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x 0 :=
        CotangentBundle.ext rfl fun v ↦ congrArg (fun L ↦ L v) hm
      rw [hmf]; simp [H]
  have hcrit : criticalValue (𝓡 1) H = 0 :=
    criticalValue_eq_of_isStationaryHJSolution (I := 𝓡 1) hH_cont hH_sup hsol
  have hlo : ∀ t : ℝ, 0 ≤ t → ∀ x : Metric.sphere (0 : ℂ) 1,
      manifoldLaxOleinik (𝓡 1) (fenchelLagrangianBundle (𝓡 1) H) t (fun _ ↦ (0 : ℝ)) x = 0 := by
    intro t ht x
    simpa using ((isStationaryHJSolution_iff_manifoldLaxOleinik hH_cont hH_conv hH_sup).mp hsol).2
      t ht x
  have hsol_c : IsStationaryHJSolution (𝓡 1) H (criticalValue (𝓡 1) H) (fun _ ↦ 0) := by
    rwa [hcrit]
  have hback : ∀ x : Metric.sphere (0 : ℂ) 1, ∃ γ : ℝ → Metric.sphere (0 : ℂ) 1, γ 0 = x ∧
      IsBackwardCalibratedCurve (𝓡 1) (fenchelLagrangianBundle (𝓡 1) H)
        (criticalValue (𝓡 1) H) (fun _ ↦ (0 : ℝ)) γ :=
    ((isStationaryHJSolution_iff_exists_isBackwardCalibratedCurve hH_cont hH_conv hH_sup).mp
      hsol_c).2
  have hsInf : sInf {r : ℝ | ∃ μ : ProbabilityMeasure
      (TangentBundle (𝓡 1) (Metric.sphere (0 : ℂ) 1)),
      IsClosedMeasure (𝓡 1) μ ∧
        Integrable (fenchelLagrangianBundle (𝓡 1) H) (μ : Measure _) ∧
        r = ∫ z, fenchelLagrangianBundle (𝓡 1) H z ∂(μ : Measure _)} = 0 := by
    rw [sInf_integral_fenchelLagrangian_eq_neg_criticalValue hH_cont hH_conv hH_sup, hcrit,
      neg_zero]
  exact ⟨Metric.sphere (0 : ℂ) 1, instM, inferInstance, inferInstance, inferInstance,
    instContRiem, inferInstance, inferInstance, hne, inferInstance, inferInstance,
    hH_cont, hH_conv, hH_sup, hlo, hback, hsInf⟩

end Witnesses

end

end Dynamics
