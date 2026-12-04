/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.EvolutiveViscosity
public import PaperLib.Dynamics.WeakKAM.LaxOleinik

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Lax–Oleinik Evolutive Viscosity Solution Theorem

This module proves uniform temporal Lipschitz regularity of the backward Lax–Oleinik semigroup
`Dynamics.manifoldLaxOleinik` on compact subintervals `[t₀, T] ⊂ (0, ∞)` and shows that
`(x, t) ↦ manifoldLaxOleinik I L t f x` is an evolutive Crandall–Lions viscosity solution of
`∂_t w + fenchelHamiltonian I L (x, d_x w) = 0` on `M × [0, ∞)` with initial datum `f`.

## Main declarations

- `Dynamics.exists_lipschitzOnWith_manifoldLaxOleinik_time`: uniform temporal Lipschitz regularity
  of `manifoldLaxOleinik` on compact subintervals of `(0, ∞)`.
- `Dynamics.isEvolutiveHJSubsolution_manifoldLaxOleinik`,
  `Dynamics.isEvolutiveHJSupersolution_manifoldLaxOleinik`,
  `Dynamics.isEvolutiveHJSolution_manifoldLaxOleinik`: Lax–Oleinik evolutive viscosity solution
  theorems for `∂_t w + fenchelHamiltonian I L (x, d_x w) = 0`.
-/

public section

namespace Dynamics

open Bundle ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

/-! ### Private chart and bundle helpers -/

section BundleHelpers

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

private lemma hasFDerivAt_chartProd_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_mod M]
    {φ : M × ℝ → ℝ} {x₀ : M} {t₀ : ℝ}
    (hφ : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) 1 φ (x₀, t₀)) :
    let e := extChartAt I x₀
    let g : E × ℝ → ℝ := fun q ↦ φ (e.symm q.1, q.2)
    HasFDerivAt g
      ((fderiv ℝ (fun z : E ↦ φ (e.symm z, t₀)) (e x₀)).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (deriv (fun t : ℝ ↦ φ (x₀, t)) t₀) • ContinuousLinearMap.snd ℝ E ℝ)
      (e x₀, t₀) := by
  intro e g
  have hcd := hφ.contDiffAt_comp_extChartAt_symm
  have hdiff_prod : DifferentiableAt ℝ g (e x₀, t₀) := by
    have heq : g = (φ ∘ (extChartAt (I.prod 𝓘(ℝ, ℝ)) (x₀, t₀)).symm) := by
      ext ⟨z, t⟩; rfl
    rw [heq]; exact hcd.differentiableAt one_ne_zero
  have hg := hdiff_prod.hasFDerivAt
  have hfst : HasFDerivAt (fun z : E ↦ φ (e.symm z, t₀))
      ((fderiv ℝ g (e x₀, t₀)).comp (ContinuousLinearMap.inl ℝ E ℝ)) (e x₀) := by
    change HasFDerivAt (g ∘ fun z : E ↦ (z, t₀)) _ (e x₀)
    exact hg.comp (e x₀) (hasFDerivAt_prodMk_left (e x₀) t₀)
  have hsnd : HasDerivAt (fun t : ℝ ↦ φ (x₀, t))
      (fderiv ℝ g (e x₀, t₀) (0, 1)) t₀ := by
    have hprod : HasDerivAt (fun t : ℝ ↦ (e x₀, t)) (0, (1 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ (e x₀)).prodMk (hasDerivAt_id t₀)
    have h1 := hg.comp_hasDerivAt t₀ hprod
    simpa only [g, Function.comp_def, e.left_inv (mem_extChartAt_source x₀)] using h1
  refine hg.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hsplit : p = ContinuousLinearMap.inl ℝ E ℝ p.1 + p.2 • (0, (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul]
  have h1 : fderiv ℝ g (e x₀, t₀) (ContinuousLinearMap.inl ℝ E ℝ p.1) =
      fderiv ℝ (fun z : E ↦ φ (e.symm z, t₀)) (e x₀) p.1 :=
    DFunLike.congr_fun hfst.fderiv.symm p.1
  have h2 : fderiv ℝ g (e x₀, t₀) (0, (1 : ℝ)) = deriv (fun t : ℝ ↦ φ (x₀, t)) t₀ :=
    hsnd.deriv.symm
  rw [h1, h2]
  simp [smul_eq_mul, mul_comm]

end BundleHelpers

/-! ### Lax–Oleinik evolutive viscosity solution theorem -/

section LaxOleinikEvolutive

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Uniform temporal Lipschitz regularity** of `manifoldLaxOleinik` on compact subintervals
`[t₀, T] ⊂ (0, ∞)` for any bounded-below initial datum `u : M → ℝ`. -/
theorem exists_lipschitzOnWith_manifoldLaxOleinik_time {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {t₀ T : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) :
    ∃ K : ℝ≥0, ∀ u : M → ℝ, BddBelow (range u) → ∀ x : M,
      LipschitzOnWith K (fun t ↦ manifoldLaxOleinik I L t u x) (Icc t₀ T) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_minimalAction_time hL_conv hL_cont hL_sup ht₀ ht₀T
  refine ⟨K, fun u hu x ↦ LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hone : ∀ {a b : ℝ}, a ∈ Icc t₀ T → b ∈ Icc t₀ T →
      manifoldLaxOleinik I L a u x - manifoldLaxOleinik I L b u x ≤ (K : ℝ) * dist a b := by
    intro a b ha hb
    have ha_pos : 0 < a := ht₀.trans_le ha.1; have hb_pos : 0 < b := ht₀.trans_le hb.1
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', manifoldLaxOleinik_of_pos I L hb_pos]
    refine le_csInf ⟨_, ⟨x, rfl⟩⟩ ?_; rintro _ ⟨y, rfl⟩
    have h1 := manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup ha_pos hu x y
    have h2 := (hK y x).dist_le_mul a ha b hb
    rw [Real.dist_eq] at h2
    linarith [(abs_le.mp h2).2]
  have h1 := hone ht₁ ht₂; have h2 := hone ht₂ ht₁
  rw [dist_comm t₂ t₁] at h2; rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Lax–Oleinik evolutive viscosity subsolution theorem**: for a continuous fiberwise convex
superlinear Lagrangian `L` and continuous initial datum `f`, `(x, t) ↦ manifoldLaxOleinik I L t f x`
is an evolutive viscosity subsolution of `∂_t w + fenchelHamiltonian I L (x, d_x w) = 0`. -/
theorem isEvolutiveHJSubsolution_manifoldLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {f : M → ℝ} (hf : Continuous f) :
    IsEvolutiveHJSubsolution I (fenchelHamiltonian I L)
      (fun p ↦ manifoldLaxOleinik I L p.2 f p.1) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rw [isEvolutiveHJSubsolution_iff]
  intro x₀ t₀ ht₀ φ hφ hmax
  set e := extChartAt I x₀; set c₀ : E := e x₀
  set T_bdl := trivializationAt E (TangentSpace I) x₀
  have hf_bdd := bddBelow_range_of_continuous hf x₀
  rw [fenchelHamiltonian_apply]
  let dxφ : TangentSpace I x₀ →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) (fun x ↦ φ (x, t₀)) x₀
  suffices hpt : ∀ w_v : TangentSpace I x₀,
      deriv (fun t ↦ φ (x₀, t)) t₀ + dxφ w_v - L (TotalSpace.mk' E x₀ w_v) ≤ 0 by
    have hsup : sSup (Set.range fun w_v : TangentSpace I x₀ ↦
        dxφ w_v - L (TotalSpace.mk' E x₀ w_v)) ≤ -deriv (fun t ↦ φ (x₀, t)) t₀ :=
      csSup_le ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨w_v, rfl⟩; linarith [hpt w_v])
    change deriv (fun t ↦ φ (x₀, t)) t₀ + sSup (Set.range fun w_v : TangentSpace I x₀ ↦
        dxφ w_v - L (TotalSpace.mk' E x₀ w_v)) ≤ 0
    linarith [hsup]
  intro w_v
  let v : E := T_bdl.continuousLinearMapAt ℝ x₀ w_v
  have hcb_ex := exists_compact_chart_ball (I := I) x₀ (chart_source_mem_nhds H_mod x₀)
  obtain ⟨r, hr_pos, hcb_tgt, _⟩ := hcb_ex
  let δ : ℝ := min t₀ (r / (‖v‖ + 1))
  have hδ_pos : 0 < δ := lt_min ht₀ (div_pos hr_pos (by positivity))
  have hball_sub : ∀ s ∈ ball (0 : ℝ) δ, c₀ + s • v ∈ ball c₀ r := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hs_lt := (mem_ball_zero_iff.mp hs).trans_le (min_le_right _ _)
    calc ‖s‖ * ‖v‖ ≤ (r / (‖v‖ + 1)) * ‖v‖ := by gcongr
      _ < (r / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖v‖) (by positivity)
      _ = r := div_mul_cancel₀ _ (by positivity)
  let γ : ℝ → M := fun s ↦ e.symm (c₀ + s • v)
  have hγ0 : γ 0 = x₀ := by simp [γ, c₀, e]
  have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (ball (0 : ℝ) δ) := fun s hs ↦
    ((contMDiffOn_extChartAt_symm x₀ (c₀ + s • v)
      (hcb_tgt (ball_subset_closedBall (hball_sub s hs)))).contMDiffAt
      (extChartAt_target_mem_nhds' (hcb_tgt (ball_subset_closedBall (hball_sub s hs))))).comp
      s ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.contMDiffAt.of_le
        le_top) |>.contMDiffWithinAt
  let g_L : ℝ → ℝ := fun s ↦ L (curveVelocityLift I γ s)
  have hg_L_cont : ContinuousOn g_L (ball (0 : ℝ) δ) :=
    hL_cont.comp_continuousOn (ContMDiffOn.continuousOn_curveVelocityLift hγ_c1 isOpen_ball)
  let F_L : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g_L τ
  have hFL_deriv : HasDerivAt F_L (g_L 0) 0 := intervalIntegral.integral_hasDerivAt_right
    IntervalIntegrable.refl
    (hg_L_cont.stronglyMeasurableAtFilter isOpen_ball 0 (mem_ball_self hδ_pos))
    (hg_L_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)))
  have hfd_φ := hasFDerivAt_chartProd_test hφ
  have hline : HasDerivAt (fun s : ℝ ↦ (c₀ + s • v, t₀ + s)) (v, (1 : ℝ)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + s • v) v 0 := by
      simpa only [zero_smul, add_zero, one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add c₀
    have h2 : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add t₀
    exact h1.prodMk h2
  have hφ_comp_deriv : HasDerivAt (fun s : ℝ ↦ φ (γ s, t₀ + s))
      (fderiv ℝ (fun z : E ↦ φ (e.symm z, t₀)) c₀ v + deriv (fun t ↦ φ (x₀, t)) t₀) 0 := by
    have hfd_φ0 : HasFDerivAt (fun q : E × ℝ ↦ φ (e.symm q.1, q.2))
        ((fderiv ℝ (fun z : E ↦ φ (e.symm z, t₀)) (e x₀)).comp (ContinuousLinearMap.fst ℝ E ℝ) +
          (deriv (fun t ↦ φ (x₀, t)) t₀) • ContinuousLinearMap.snd ℝ E ℝ)
        (c₀ + (0 : ℝ) • v, t₀ + 0) := by
      simpa only [c₀, zero_smul, add_zero] using hfd_φ
    have h1 := hfd_φ0.comp_hasDerivAt (0 : ℝ) hline
    simpa only [Function.comp_def, γ, c₀, add_apply, comp_apply, smul_apply, smul_eq_mul,
      show (ContinuousLinearMap.fst ℝ E ℝ) (v, (1 : ℝ)) = v from rfl,
      show (ContinuousLinearMap.snd ℝ E ℝ) (v, (1 : ℝ)) = 1 from rfl, mul_one] using h1
  have hmf_v : fderiv ℝ (fun z : E ↦ φ (e.symm z, t₀)) c₀ v = dxφ w_v := by
    have hφ_x : ContMDiffAt I 𝓘(ℝ) 1 (fun x ↦ φ (x, t₀)) x₀ :=
      hφ.comp x₀ (contMDiffAt_id.prodMk contMDiffAt_const)
    have h1 := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
      (mem_extChartAt_source x₀) (hφ_x.contDiffAt_comp_extChartAt_symm.differentiableAt one_ne_zero)
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H_mod x₀)] at h1
    exact (congrArg (fun A ↦ A w_v) h1).symm
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [neg_zero] using
        (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ ht ↦ neg_ne_zero.2 (ne_of_gt ht)))
  have hlim_lhs : Tendsto (fun h : ℝ ↦ slope (fun s ↦ φ (γ s, t₀ + s)) 0 (-h)) (𝓝[>] 0)
      (𝓝 (dxφ w_v + deriv (fun t ↦ φ (x₀, t)) t₀)) := by
    rw [← hmf_v]; exact (hasDerivAt_iff_tendsto_slope.1 hφ_comp_deriv).comp hneg
  have hlim_rhs : Tendsto (fun h : ℝ ↦ slope F_L 0 (-h)) (𝓝[>] 0) (𝓝 (g_L 0)) :=
    (hasDerivAt_iff_tendsto_slope.1 hFL_deriv).comp hneg
  have hγ_tend : Tendsto (fun h : ℝ ↦ (γ (-h), t₀ - h)) (𝓝[>] 0) (𝓝 (x₀, t₀)) := by
    have h1 : Tendsto (fun h : ℝ ↦ γ (-h)) (𝓝[>] 0) (𝓝 x₀) := by
      have hc : ContinuousAt γ 0 := ((hγ_c1 0 (mem_ball_self hδ_pos)).contMDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))).continuousAt
      have hct : Tendsto γ (𝓝 0) (𝓝 x₀) := by rw [← hγ0]; exact hc.tendsto
      exact hct.comp
        (by simpa only [neg_zero] using
          (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    have h2 : Tendsto (fun h : ℝ ↦ t₀ - h) (𝓝[>] 0) (𝓝 t₀) := by
      simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := t₀)).sub
        ((continuous_id.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    exact h1.prodMk_nhds h2
  have hineq : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      slope (fun s ↦ φ (γ s, t₀ + s)) 0 (-h) ≤ slope F_L 0 (-h) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos, hγ_tend.eventually hmax] with h hh hmax_h
    have hh_pos : 0 < h := hh.1; have hh_le : h ≤ t₀ := hh.2.le.trans (min_le_left _ _)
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
    have hlo_semi : manifoldLaxOleinik I L t₀ f x₀ =
        manifoldLaxOleinik I L h (manifoldLaxOleinik I L (t₀ - h) f) x₀ := by
      simpa [add_sub_cancel] using (manifoldLaxOleinik_add hL_conv hL_cont hL_sup hh_pos.le
        (sub_nonneg.mpr hh_le) hf_bdd x₀).symm
    have hlo_le : manifoldLaxOleinik I L t₀ f x₀ ≤
        manifoldLaxOleinik I L (t₀ - h) f (γ (-h)) + curveAction I L γ (-h) 0 := by
      rw [hlo_semi, ← show σ_seg 0 = γ (-h) by simp [σ_seg], ← hact_pos]
      exact manifoldLaxOleinik_le_add_curveAction hL_cont hL_sup hh_pos.le
        (bddBelow_range_manifoldLaxOleinik hL_cont hL_sup (sub_nonneg.mpr hh_le) hf_bdd)
        hadm_pos (by simp [σ_seg, hγ0])
    change manifoldLaxOleinik I L (t₀ - h) f (γ (-h)) - φ (γ (-h), t₀ - h) ≤
      manifoldLaxOleinik I L t₀ f x₀ - φ (x₀, t₀) at hmax_h
    rw [curveAction_apply] at hlo_le
    have hdiff : φ (x₀, t₀) - φ (γ (-h), t₀ - h) ≤ ∫ τ in (-h)..0, g_L τ := by linarith
    have hlhs : slope (fun s ↦ φ (γ s, t₀ + s)) 0 (-h) =
        (φ (x₀, t₀) - φ (γ (-h), t₀ - h)) / h := by
      rw [slope_def_field, hγ0, add_zero, ← sub_eq_add_neg]; field_simp [hh_pos.ne']; ring
    have hrhs : slope F_L 0 (-h) = (∫ τ in (-h)..0, g_L τ) / h := by
      rw [slope_def_field, show F_L (-h) - F_L 0 = -(∫ τ in (-h)..0, g_L τ) from by
        dsimp only [F_L]
        rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_symm]]
      field_simp [hh_pos.ne']; ring
    rw [hlhs, hrhs]; exact div_le_div_of_nonneg_right hdiff hh_pos.le
  have hle_lim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hineq
  have hmf_vel : mfderiv I 𝓘(ℝ, E) e (γ 0) (curveVelocity I γ 0) = v := by
    have hev_e : e ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun s ↦ c₀ + s • v := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with s hs
      exact e.right_inv (hcb_tgt (ball_subset_closedBall (hball_sub s hs)))
    have hd_line : HasDerivAt (e ∘ γ) v 0 := HasDerivAt.congr_of_eventuallyEq (by
      simpa only [zero_smul, add_zero, one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add c₀) hev_e
    have hγ0_c1 :=
      (hγ_c1 0 (mem_ball_self hδ_pos)).contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))
    exact (TauCeti.Manifold.hasDerivAt_comp_curve (mdifferentiableAt_extChartAt (I := I)
      (hγ0 ▸ mem_chart_source H_mod x₀)) (TauCeti.Manifold.hasMFDerivAt_curveVelocity
      (hγ0_c1.mdifferentiableAt one_ne_zero))).unique hd_line
  have hlift_eq : curveVelocityLift I γ 0 = TotalSpace.mk' E x₀ w_v := by
    have hmf_eq : ∀ {y y' : M} (hy : y = y') (hx_y : y' ∈ (chartAt H_mod x₀).source)
        (u_v : TangentSpace I y) (w' : TangentSpace I y'),
        mfderiv I 𝓘(ℝ, E) e y u_v = T_bdl.continuousLinearMapAt ℝ y' w' → HEq u_v w' := by
      rintro y y' rfl hx_y u_v w' hu_eq
      have hclm := congrArg (fun A ↦ A u_v)
        (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hx_y)
      have hxb : y ∈ T_bdl.baseSet := by simpa [T_bdl] using hx_y
      have hu_w : u_v = w' := by
        have h1 := congrArg (T_bdl.symmL ℝ y) (hclm.trans hu_eq)
        rwa [T_bdl.symmL_continuousLinearMapAt hxb, T_bdl.symmL_continuousLinearMapAt hxb] at h1
      subst hu_w; rfl
    rw [curveVelocityLift_apply]
    exact TotalSpace.ext hγ0
      (hmf_eq hγ0 (mem_chart_source H_mod x₀) (curveVelocity I γ 0) w_v hmf_vel)
  have hg0 : g_L 0 = L (TotalSpace.mk' E x₀ w_v) := congrArg L hlift_eq
  rw [hg0] at hle_lim; linarith

/-- **Lax–Oleinik evolutive viscosity supersolution theorem**: for a continuous fiberwise convex
superlinear Lagrangian `L` and continuous initial datum `f`, `(x, t) ↦ manifoldLaxOleinik I L t f x`
is an evolutive viscosity supersolution of `∂_t w + fenchelHamiltonian I L (x, d_x w) = 0`. -/
theorem isEvolutiveHJSupersolution_manifoldLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {f : M → ℝ} (hf : Continuous f) :
    IsEvolutiveHJSupersolution I (fenchelHamiltonian I L)
      (fun p ↦ manifoldLaxOleinik I L p.2 f p.1) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  rw [isEvolutiveHJSupersolution_iff]
  let H := fenchelHamiltonian I L
  have hH_cont : Continuous H := continuous_fenchelHamiltonian hL_cont hL_sup
  have hH_sup : IsFiberSuperlinearHamiltonian I H :=
    isFiberSuperlinearHamiltonian_fenchelHamiltonian hL_cont hL_sup
  intro x₀ t₀ ht₀ ψ hψ hmin
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set e := extChartAt I x₀; set c₀ : E := e x₀
  set T_bdl := trivializationAt E (TangentSpace I) x₀
  set ec := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x₀
  have hf_bdd := bddBelow_range_of_continuous hf x₀
  let p_E : E →L[ℝ] ℝ := fderiv ℝ (fun z : E ↦ ψ (e.symm z, t₀)) c₀
  let α_t : ℝ := deriv (fun t : ℝ ↦ ψ (x₀, t)) t₀
  have hfd_ψ := hasFDerivAt_chartProd_test hψ
  have hmf_ψ : (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀) :
      CotangentBundle I M) =
      TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (p_E ∘L T_bdl.continuousLinearMapAt ℝ x₀) := by
    have hψ_x : ContMDiffAt I 𝓘(ℝ) 1 (fun x ↦ ψ (x, t₀)) x₀ :=
      hψ.comp x₀ (contMDiffAt_id.prodMk contMDiffAt_const)
    have h1 := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) (x := x₀)
      (mem_extChartAt_source x₀) (hψ_x.contDiffAt_comp_extChartAt_symm.differentiableAt one_ne_zero)
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H_mod x₀)] at h1
    exact CotangentBundle.ext rfl fun v ↦ congrArg (fun A ↦ A v) h1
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
  obtain ⟨K_u, hKu⟩ := exists_lipschitzWith_manifoldLaxOleinik hL_conv hL_cont hL_sup (half_pos ht₀)
  obtain ⟨C_L, hCL⟩ := hL_sup.exists_bound hL_cont ((K_u : ℝ) + 1)
  let M₀ : ℝ := max 0 (C_L + |L (TotalSpace.mk' E x₀ 0)|) + 1
  have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨r₀, hr₀, C_φ, hsrc_r₀, hLip_φ⟩ := exists_lipschitzOnWith_extChartAt (I := I) x₀
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hH_cont_x₀ (ε / 2) (half_pos hε)
  obtain ⟨U_min, hU_min, V_min, hV_min, hmin_sub⟩ := mem_nhds_prod_iff.mp hmin
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU_min
  obtain ⟨δ_t, hδ_t, hball_t⟩ := Metric.mem_nhds_iff.mp hV_min
  let ε' : ℝ := ε / (2 * ((C_φ : ℝ) * M₀ + 1))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhds_iff.mp (hfd_ψ.isLittleO.bound hε')
  let bound_r : ℝ := min (min r₀ δ₁) (min δ₂ (δ₃ / ((C_φ : ℝ) + 1)))
  have hbound_r : 0 < bound_r :=
    lt_min (lt_min hr₀ hδ₁) (lt_min hδ₂ (div_pos hδ₃ (by positivity)))
  let h : ℝ := min (min (t₀ / 2) (δ_t / 2)) (min (δ₃ / 2) (bound_r / (2 * M₀)))
  have hh_pos : 0 < h :=
    lt_min (lt_min (half_pos ht₀) (half_pos hδ_t)) (lt_min (half_pos hδ₃) (by positivity))
  have hh_half_t₀ : h ≤ t₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hsub_t₀_nn : 0 ≤ t₀ - h := by linarith [hh_half_t₀, ht₀]
  let u_h : M → ℝ := manifoldLaxOleinik I L (t₀ - h) f
  have hu_h_lip : LipschitzWith K_u u_h := hKu (t₀ - h) (by linarith) f hf_bdd
  obtain ⟨γ, hadm, hγh, hmin_lo⟩ :=
    exists_minimizer_manifoldLaxOleinik hL_conv hL_cont hL_sup hh_pos hu_h_lip.continuous x₀
  have hlo_eq : manifoldLaxOleinik I L t₀ f x₀ = u_h (γ 0) + curveAction I L γ 0 h := by
    have hsemi := manifoldLaxOleinik_add hL_conv hL_cont hL_sup hh_pos.le hsub_t₀_nn hf_bdd x₀
    rw [show h + (t₀ - h) = t₀ by ring] at hsemi
    rw [← hsemi, hmin_lo]
  have hconst_le : u_h (γ 0) + curveAction I L γ 0 h ≤
      u_h x₀ + h * L (TotalSpace.mk' E x₀ 0) := by
    have h1 := manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup hh_pos
      (bddBelow_range_of_continuous hu_h_lip.continuous x₀) x₀ x₀
    have h2 := minimalAction_self_le hL_cont hL_sup hh_pos.le x₀
    rw [← hmin_lo]; linarith
  have hdist_int : dist (γ 0) x₀ ≤ ∫ s in (0 : ℝ)..h, ‖curveVelocity I γ s‖ := by
    rw [← hγh]; exact dist_le_integral_norm_curveVelocity hh_pos.le hadm.1
  have hu_diff : u_h x₀ - u_h (γ 0) ≤ (K_u : ℝ) * ∫ s in (0 : ℝ)..h, ‖curveVelocity I γ s‖ := by
    have h1 := hu_h_lip.dist_le_mul x₀ (γ 0)
    rw [Real.dist_eq, dist_comm x₀ (γ 0)] at h1
    exact ((abs_le.mp h1).2).trans (mul_le_mul_of_nonneg_left hdist_int K_u.coe_nonneg)
  have hL_lb := sub_le_curveAction_integral_norm_of_bound hCL hh_pos.le hadm
  have hint_le : ∫ s in (0 : ℝ)..h, ‖curveVelocity I γ s‖ ≤ M₀ * h := by
    have h1 : ((K_u : ℝ) + 1) * (∫ s in (0 : ℝ)..h, ‖curveVelocity I γ s‖) - C_L * (h - 0) ≤
        (K_u : ℝ) * (∫ s in (0 : ℝ)..h, ‖curveVelocity I γ s‖) +
          h * |L (TotalSpace.mk' E x₀ 0)| := by
      have habs := le_abs_self (L (TotalSpace.mk' E x₀ 0))
      have hmul : h * L (TotalSpace.mk' E x₀ 0) ≤ h * |L (TotalSpace.mk' E x₀ 0)| :=
        mul_le_mul_of_nonneg_left habs hh_pos.le
      linarith
    have hle_M : C_L + |L (TotalSpace.mk' E x₀ 0)| ≤ M₀ := by
      dsimp only [M₀]; linarith [le_max_right (0 : ℝ) (C_L + |L (TotalSpace.mk' E x₀ 0)|)]
    nlinarith
  have hγ_ball : ∀ s ∈ Icc 0 h, dist (γ s) x₀ < bound_r := fun s hs ↦ by
    have h1 : dist (γ s) x₀ ≤ ∫ τ in s..h, ‖curveVelocity I γ τ‖ := by
      rw [← hγh]; exact dist_le_integral_norm_curveVelocity hs.2
        (hadm.1.mono (uIcc_subset_uIcc (mem_uIcc_of_le hs.1 hs.2) (right_mem_uIcc)))
    have h2 : ∫ τ in s..h, ‖curveVelocity I γ τ‖ ≤ ∫ τ in (0 : ℝ)..h, ‖curveVelocity I γ τ‖ := by
      have hint_norm := hadm.1.intervalIntegrable_norm_curveVelocity (I := I)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_norm.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)))
        (hint_norm.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hs.1 hs.2) right_mem_uIcc))
      have hnn : 0 ≤ ∫ τ in (0 : ℝ)..s, ‖curveVelocity I γ τ‖ :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ norm_nonneg _
      linarith
    have hMh : M₀ * h < bound_r := by
      have hh_br : h ≤ bound_r / (2 * M₀) := (min_le_right _ _).trans (min_le_right _ _)
      calc M₀ * h ≤ M₀ * (bound_r / (2 * M₀)) := mul_le_mul_of_nonneg_left hh_br hM₀_pos.le
        _ = bound_r / 2 := by field_simp [hM₀_pos.ne']
        _ < bound_r := half_lt_self hbound_r
    exact (h1.trans (h2.trans hint_le)).trans_lt hMh
  have hγ_src : ∀ s ∈ Icc 0 h, γ s ∈ (chartAt H_mod x₀).source := fun s hs ↦
    hsrc_r₀ (mem_closedBall.mpr ((hγ_ball s hs).le.trans
      ((min_le_left _ _).trans (min_le_left _ _))))
  have hφ_ac : AbsolutelyContinuousOnInterval (e ∘ γ) 0 h := by
    have hsub : MapsTo γ (uIcc 0 h) (closedBall x₀ r₀) := fun s hs ↦ by
      rw [uIcc_of_le hh_pos.le] at hs
      exact mem_closedBall.mpr ((hγ_ball s hs).le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    exact hLip_φ.comp_absolutelyContinuousOnInterval hsub hadm.1
  have hφ0_norm : ‖e (γ 0) - c₀‖ ≤ (C_φ : ℝ) * M₀ * h := by
    have hdist0 := hγ_ball 0 (left_mem_Icc.2 hh_pos.le)
    have h1 := hLip_φ.dist_le_mul (γ 0)
      (mem_closedBall.mpr (hdist0.le.trans ((min_le_left _ _).trans (min_le_left _ _))))
      x₀ (mem_closedBall_self hr₀.le)
    rw [dist_eq_norm] at h1
    exact h1.trans (by
      calc (C_φ : ℝ) * dist (γ 0) x₀ ≤ (C_φ : ℝ) * (M₀ * h) :=
            mul_le_mul_of_nonneg_left (hdist_int.trans hint_le) C_φ.coe_nonneg
        _ = (C_φ : ℝ) * M₀ * h := by ring)
  have hprod_ball : (e (γ 0), t₀ - h) ∈ ball (c₀, t₀) δ₃ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm]
      have hdist0 := hγ_ball 0 (left_mem_Icc.2 hh_pos.le)
      have h1 := hLip_φ.dist_le_mul (γ 0)
        (mem_closedBall.mpr (hdist0.le.trans ((min_le_left _ _).trans (min_le_left _ _))))
        x₀ (mem_closedBall_self hr₀.le)
      rw [dist_eq_norm] at h1
      calc ‖e (γ 0) - c₀‖ ≤ (C_φ : ℝ) * dist (γ 0) x₀ := h1
        _ ≤ ((C_φ : ℝ) + 1) * dist (γ 0) x₀ := by gcongr; linarith
        _ < ((C_φ : ℝ) + 1) * (δ₃ / ((C_φ : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left (hdist0.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
              (by positivity)
        _ = δ₃ := mul_div_cancel₀ _ (by positivity)
    · rw [Real.dist_eq, show t₀ - h - t₀ = -h by ring, abs_neg, abs_of_pos hh_pos]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₃)
  have hψ_diff : ψ (x₀, t₀) - ψ (γ 0, t₀ - h) ≤
      p_E (c₀ - e (γ 0)) + α_t * h + ε' * (((C_φ : ℝ) * M₀ + 1) * h) := by
    have hbound := hball₃ hprod_ball
    dsimp only [mem_ofPred_eq] at hbound
    have hrev : e.symm (e (γ 0)) = γ 0 :=
      e.left_inv (extChartAt_source I x₀ ▸ hγ_src 0 (left_mem_Icc.2 hh_pos.le))
    have hrev0 : e.symm c₀ = x₀ := e.left_inv (mem_extChartAt_source x₀)
    simp only [add_apply, comp_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs] at hbound
    rw [hrev, hrev0] at hbound
    change |ψ (γ 0, t₀ - h) - ψ (x₀, t₀) - (p_E (e (γ 0) - c₀) + α_t * (t₀ - h - t₀))| ≤
      ε' * ‖(e (γ 0), t₀ - h) - (c₀, t₀)‖ at hbound
    have hnorm_prod : ‖(e (γ 0), t₀ - h) - (c₀, t₀)‖ ≤ ((C_φ : ℝ) * M₀ + 1) * h := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, show t₀ - h - t₀ = -h by ring,
        Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos]
      exact max_le (hφ0_norm.trans (by nlinarith [hh_pos]))
        (by nlinarith [mul_nonneg C_φ.coe_nonneg hM₀_pos.le, hh_pos])
    have habs := (abs_le.mp hbound).1
    have hneg_p : p_E (e (γ 0) - c₀) = -p_E (c₀ - e (γ 0)) := by rw [← map_neg, neg_sub]
    have hlin : ψ (x₀, t₀) - ψ (γ 0, t₀ - h) - p_E (c₀ - e (γ 0)) - α_t * h ≤
        ε' * ‖(e (γ 0), t₀ - h) - (c₀, t₀)‖ := by linarith
    nlinarith [hnorm_prod, hε']
  have hψ_w : manifoldLaxOleinik I L t₀ f x₀ - u_h (γ 0) ≤ ψ (x₀, t₀) - ψ (γ 0, t₀ - h) := by
    have hpt_mem : (γ 0, t₀ - h) ∈ U_min ×ˢ V_min := by
      refine ⟨hball₂ ((hγ_ball 0 (left_mem_Icc.2 hh_pos.le)).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))), hball_t ?_⟩
      rw [mem_ball, Real.dist_eq, show t₀ - h - t₀ = -h by ring, abs_neg, abs_of_pos hh_pos]
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ_t)
    have hloc : manifoldLaxOleinik I L t₀ f x₀ - ψ (x₀, t₀) ≤
        manifoldLaxOleinik I L (t₀ - h) f (γ 0) - ψ (γ 0, t₀ - h) := hmin_sub hpt_mem
    dsimp only [u_h]; linarith
  let f_p : ℝ → ℝ := fun s ↦ p_E (e (γ s))
  have hf_p_ac : AbsolutelyContinuousOnInterval f_p 0 h :=
    p_E.lipschitzWith.comp_absolutelyContinuousOnInterval hφ_ac
  have hftc : p_E (c₀ - e (γ 0)) = ∫ s in (0 : ℝ)..h, deriv f_p s := by
    rw [map_sub, show c₀ = e (γ h) by rw [hγh]]; exact hf_p_ac.integral_deriv_eq_sub.symm
  have hae_deriv : ∀ᵐ s ∂(volume.restrict (uIoc 0 h)),
      deriv f_p s = q_field (γ s) (curveVelocity I γ s) := by
    rw [uIoc_of_le hh_pos.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (hadm.1.ae_mdifferentiableAt (I := I))]
      with s hs hsIoc
    have hγs_src := hγ_src s (Ioc_subset_Icc_self hsIoc)
    have hcd := TauCeti.Manifold.hasDerivAt_comp_curve
      (mdifferentiableAt_extChartAt (I := I) hγs_src)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hs hsIoc))
    have hfp_deriv := p_E.hasFDerivAt.comp_hasDerivAt s hcd
    have hclm := congrArg (fun A ↦ A (curveVelocity I γ s))
      (TangentBundle.continuousLinearMapAt_trivializationAt hγs_src)
    change deriv (⇑p_E ∘ ↑(extChartAt I x₀) ∘ γ) s = _
    rw [hfp_deriv.deriv]; exact congrArg p_E hclm.symm
  have hint_q : IntervalIntegrable (fun s ↦ q_field (γ s) (curveVelocity I γ s)) volume 0 h :=
    hf_p_ac.intervalIntegrable_deriv.congr_ae hae_deriv
  have hint_eq : ∫ s in (0 : ℝ)..h, deriv f_p s =
      ∫ s in (0 : ℝ)..h, q_field (γ s) (curveVelocity I γ s) :=
    intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_deriv)
  have hH₀ : ∀ s ∈ Icc 0 h,
      H (TotalSpace.mk' (E →L[ℝ] ℝ) (γ s) (q_field (γ s))) ≤
        H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀)) + ε / 2 :=
    fun s hs ↦ by
      have h1 := hball₁ ((hγ_ball s hs).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq] at h1; have h2 := (abs_lt.mp h1).2
      have hq0 : TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (q_field x₀) =
          (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀) :
            CotangentBundle I M) := hmf_ψ.symm
      change H (TotalSpace.mk' (E →L[ℝ] ℝ) (γ s) (q_field (γ s))) -
          H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (q_field x₀)) < ε / 2 at h2
      rw [hq0] at h2; linarith
  have hYF_int : ∫ s in (0 : ℝ)..h, q_field (γ s) (curveVelocity I γ s) ≤
      curveAction I L γ 0 h +
        (H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀
          (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀)) + ε / 2) * h := by
    have hpt : ∀ s ∈ Icc 0 h, q_field (γ s) (curveVelocity I γ s) ≤
        L (curveVelocityLift I γ s) +
          (H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀)) + ε / 2) :=
      fun s hs ↦ by
        have hYF := apply_le_fenchelHamiltonian_add hL_cont hL_sup
          (TotalSpace.mk' (E →L[ℝ] ℝ) (γ s) (q_field (γ s))) (curveVelocity I γ s)
        have hpt0 : q_field (γ s) (curveVelocity I γ s) ≤
            L (curveVelocityLift I γ s) +
              H (TotalSpace.mk' (E →L[ℝ] ℝ) (γ s) (q_field (γ s))) := by
          simpa only [H, curveVelocityLift_apply] using hYF
        linarith [hH₀ s hs]
    have hm := intervalIntegral.integral_mono_on hh_pos.le hint_q
      (hadm.2.add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add hadm.2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm h _,
      ← curveAction_apply] at hm
    exact hm
  have htot : 0 ≤ (α_t +
      H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀)) +
      ε / 2 + ε' * ((C_φ : ℝ) * M₀ + 1)) * h := by linarith
  have hnonneg : 0 ≤ α_t +
      H (TotalSpace.mk' (E →L[ℝ] ℝ) x₀ (mfderiv I 𝓘(ℝ) (fun x ↦ ψ (x, t₀)) x₀)) +
      ε / 2 + ε' * ((C_φ : ℝ) * M₀ + 1) := nonneg_of_mul_nonneg_left htot hh_pos
  have hε'_le : ε' * ((C_φ : ℝ) * M₀ + 1) = ε / 2 := by
    dsimp only [ε']; field_simp [(by positivity : (C_φ : ℝ) * M₀ + 1 ≠ 0)]
  linarith

/-- **Lax–Oleinik evolutive viscosity solution theorem**: for a continuous fiberwise convex
superlinear Lagrangian `L` and continuous initial datum `f`, `(x, t) ↦ manifoldLaxOleinik I L t f x`
is an evolutive viscosity solution of `∂_t w + fenchelHamiltonian I L (x, d_x w) = 0` on
`M × [0, ∞)` with initial value `f`. -/
theorem isEvolutiveHJSolution_manifoldLaxOleinik {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) {f : M → ℝ} (hf : Continuous f) :
    IsEvolutiveHJSolution I (fenchelHamiltonian I L)
      (fun p ↦ manifoldLaxOleinik I L p.2 f p.1) := by
  rw [isEvolutiveHJSolution_iff]
  refine ⟨?_, isEvolutiveHJSubsolution_manifoldLaxOleinik hL_conv hL_cont hL_sup hf,
    isEvolutiveHJSupersolution_manifoldLaxOleinik hL_conv hL_cont hL_sup hf⟩
  have hcont := continuousOn_manifoldLaxOleinik hL_conv hL_cont hL_sup hf
  exact hcont.comp continuous_swap.continuousOn fun p hp ↦ ⟨hp.2, mem_univ p.1⟩

end LaxOleinikEvolutive

end

end Dynamics
