/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.HyperbolicSet

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Chart Linearization and Fixed-Point Shadowing for Open-Domain Hyperbolic Sets

This module builds the chart-level and sequence-space Banach fixed-point machinery used to shadow
pseudo-orbits near a compact open-domain hyperbolic invariant set
(`Dynamics.IsOpenHyperbolicSetWith` from `PaperLib.Dynamics.Hyperbolic.HyperbolicSet`). It
proves that for a sufficiently high iterate `f^[N]`, every pseudo-orbit inside `Λ` admits a nearby
exact `partialHomeomorphDomain f N` orbit of `f^[N]`.

## Main declarations

* `Dynamics.exists_lipschitz_nhds_compact`: uniform local Lipschitz constant and `f.source`
  containment near a compact subset `Λ ⊆ f.source` for a $C^1$ partial homeomorphism.
* `Dynamics.exists_stepB_iterate_shadowing`: high-iterate (`f^[N]`) bi-infinite shadowing inside
  `partialHomeomorphDomain f N` for pseudo-orbits contained in an invariant compact hyperbolic set.
-/

public section

open Bundle Filter Manifold Set Topology
open scoped BoundedContinuousFunction Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section ChartAndMFDerivHelpers

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

private lemma exists_uniform_fderiv_radius_hyp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U S : Set E} {g : E → E} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hg : ContDiffOn ℝ 1 g U) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, ∀ c ∈ S, Metric.closedBall c σ ⊆ U ∧
      ∀ v₁ ∈ Metric.closedBall (0 : E) σ, ∀ v₂ ∈ Metric.closedBall (0 : E) σ,
        ‖(g (c + v₁) - g c - fderiv ℝ g c v₁) - (g (c + v₂) - g c - fderiv ℝ g c v₂)‖ ≤
          ε * ‖v₁ - v₂‖ := by
  classical
  have hcont : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have hloc : ∀ u : E, ∃ σ > 0, u ∈ S → Metric.closedBall u (2 * σ) ⊆ U ∧
      ∀ w ∈ Metric.closedBall u (2 * σ), ‖fderiv ℝ g w - fderiv ℝ g u‖ ≤ ε / 2 := fun u ↦ by
    by_cases hu : u ∈ S
    · obtain ⟨σ₁, hσ₁, hU₁⟩ := Metric.isOpen_iff.mp hU u (hSU hu)
      obtain ⟨σ₂, hσ₂, hε₂⟩ := Metric.continuousAt_iff.mp
        ((hcont u (hSU hu)).continuousAt (hU.mem_nhds (hSU hu))) (ε / 2) (by positivity)
      refine ⟨min σ₁ σ₂ / 3, by positivity, fun _ ↦ ⟨fun w hw ↦ hU₁ ?_, fun w hw ↦ ?_⟩⟩
      · rw [Metric.mem_closedBall] at hw; rw [Metric.mem_ball]
        linarith [div_le_div_of_nonneg_right (min_le_left σ₁ σ₂) (by norm_num : (0 : ℝ) ≤ 3)]
      · rw [← dist_eq_norm]; rw [Metric.mem_closedBall] at hw
        exact (hε₂ (by
          linarith [div_le_div_of_nonneg_right (min_le_right σ₁ σ₂)
            (by norm_num : (0 : ℝ) ≤ 3)])).le
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hu⟩
  choose σ_of hσ_pos hσ_prop using hloc
  obtain ⟨t, ht_sub, ht_cov⟩ := hS.elim_nhds_subcover (fun u ↦ Metric.ball u (σ_of u))
    fun u _ ↦ Metric.ball_mem_nhds u (hσ_pos u)
  let σ : ℝ := if hne : t.Nonempty then t.inf' hne σ_of else 1
  have hσ0 : 0 < σ := by
    dsimp only [σ]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun u _ ↦ hσ_pos u
    · exact zero_lt_one
  refine ⟨σ, hσ0, fun c hc ↦ ?_⟩
  obtain ⟨u, hut, hcu⟩ := mem_iUnion₂.mp (ht_cov hc)
  have hne : t.Nonempty := ⟨u, hut⟩
  have hσ_le : σ ≤ σ_of u := by simp only [σ, hne, ↓reduceDIte]; exact Finset.inf'_le σ_of hut
  obtain ⟨hσ_U, hσ_lip⟩ := hσ_prop u (ht_sub u hut)
  have hcb_sub : Metric.closedBall c σ ⊆ Metric.closedBall u (2 * σ_of u) := fun w hw ↦ by
    rw [Metric.mem_closedBall] at hw ⊢; rw [Metric.mem_ball] at hcu; linarith [dist_triangle w c u]
  have hc_sub : Metric.closedBall c σ ⊆ U := hcb_sub.trans hσ_U
  refine ⟨hc_sub, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  let hfun : E → E := fun w ↦ g w - fderiv ℝ g c w
  have hdiff : ∀ w ∈ Metric.closedBall c σ, DifferentiableAt ℝ hfun w := fun w hw ↦
    ((hg.differentiableOn one_ne_zero w (hc_sub hw)).differentiableAt
      (hU.mem_nhds (hc_sub hw))).sub (fderiv ℝ g c).differentiableAt
  have hfd_bound : ∀ w ∈ Metric.closedBall c σ, ‖fderiv ℝ hfun w‖ ≤ ε := fun w hw ↦ by
    have hgw := (hg.differentiableOn one_ne_zero w (hc_sub hw)).differentiableAt
      (hU.mem_nhds (hc_sub hw))
    have hfd_eq : fderiv ℝ hfun w = fderiv ℝ g w - fderiv ℝ g c :=
      (hgw.hasFDerivAt.sub (fderiv ℝ g c).hasFDerivAt).fderiv
    rw [hfd_eq, show fderiv ℝ g w - fderiv ℝ g c =
        (fderiv ℝ g w - fderiv ℝ g u) - (fderiv ℝ g c - fderiv ℝ g u) by abel]
    exact ((norm_sub_le _ _).trans (add_le_add (hσ_lip w (hcb_sub hw))
      (hσ_lip c (hcb_sub (Metric.mem_closedBall_self hσ0.le))))).trans_eq (add_halves ε)
  have hmvt := (convex_closedBall c σ).norm_image_sub_le_of_norm_fderiv_le hdiff hfd_bound
    (x := c + v₂) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv₂)
    (y := c + v₁) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv₁)
  rwa [show hfun (c + v₁) - hfun (c + v₂) =
      (g (c + v₁) - g c - fderiv ℝ g c v₁) - (g (c + v₂) - g c - fderiv ℝ g c v₂) by
        simp only [hfun, map_add]; abel,
    show (c + v₁) - (c + v₂) = v₁ - v₂ by abel] at hmvt

private lemma contMDiffOn_partialHomeomorphDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : PartialHomeomorph M M}
    (hf : ContMDiffOn I I 1 f f.source) :
    ∀ n : ℕ, ContMDiffOn I I 1 (f^[n]) (partialHomeomorphDomain f n)
  | 0 => contMDiffOn_id
  | n + 1 => Function.iterate_succ f n ▸ (contMDiffOn_partialHomeomorphDomain hf n).comp
      (hf.mono (partialHomeomorphDomain_subset_inter.trans inter_subset_left))
      fun _ hx ↦ (partialHomeomorphDomain_succ f n ▸ hx).2

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private lemma contDiffOn_chart_partialHomeomorphDomain {f : PartialHomeomorph M M}
    (hf : ContMDiffOn I I 1 f f.source) (n : ℕ) (a b : M) :
    ContDiffOn ℝ 1 (fun u ↦ extChartAt I b (f^[n] ((extChartAt I a).symm u)))
      ((extChartAt I a).target ∩
        (extChartAt I a).symm ⁻¹'
          (partialHomeomorphDomain f n ∩ f^[n] ⁻¹' (chartAt H b).source)) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact contMDiffOn_extChartAt.comp
    ((contMDiffOn_partialHomeomorphDomain hf n).comp
      ((contMDiffOn_extChartAt_symm a).mono inter_subset_left)
      fun _ hu ↦ hu.2.1) fun _ hu ↦ hu.2.2

private lemma fderiv_chart_comp_partialHomeomorphDomain [I.Boundaryless] {f : PartialHomeomorph M M}
    (hs : IsOpen f.source) (ht : IsOpen f.target) (hf : ContMDiffOn I I 1 f f.source)
    {n : ℕ} {a b z : M} (hz : z ∈ partialHomeomorphDomain f n)
    (ha : z ∈ (chartAt H a).source) (hb : f^[n] z ∈ (chartAt H b).source) (v : E) :
    fderiv ℝ (fun u ↦ extChartAt I b (f^[n] ((extChartAt I a).symm u))) (extChartAt I a z) v =
      (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f^[n] z) hb
        (mfderiv I I (f^[n]) z
          (((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha).symm v)) := by
  have hmd : MDifferentiableAt I I (f^[n]) z :=
    ((contMDiffOn_partialHomeomorphDomain hf n).mdifferentiableOn one_ne_zero z
      hz).mdifferentiableAt ((isOpen_partialHomeomorphDomain f hs ht n).mem_nhds hz)
  have hfd := hmd.hasMFDerivAt.hasFDerivWithinAt_of_mem_source ha hb
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hfd
  have ha' : z ∈ (trivializationAt E (TangentSpace I) a).baseSet := ha
  have hb' : f^[n] z ∈ (trivializationAt E (TangentSpace I) b).baseSet := hb
  have hsymm_triv : mfderivWithin 𝓘(ℝ, E) I (extChartAt I a).symm univ (extChartAt I a z) v =
      ((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha').symm v := by
    have htr := DFunLike.congr_fun (TangentBundle.symmL_trivializationAt (I := I) ha) v
    rw [ModelWithCorners.range_eq_univ] at htr
    exact htr.symm.trans (congrFun (Trivialization.symm_continuousLinearEquivAt_eq
      (e := trivializationAt E (TangentSpace I) a) (R := ℝ) ha') v).symm
  have hφ_triv : ∀ w : TangentSpace I (f^[n] z),
      mfderiv I 𝓘(ℝ, E) (extChartAt I b) (f^[n] z) w =
        (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f^[n] z) hb' w :=
    fun w ↦ (DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt
      (I := I) hb) w).symm.trans (congrFun (Trivialization.coe_continuousLinearEquivAt_eq
        (e := trivializationAt E (TangentSpace I) b) (R := ℝ) hb') w).symm
  change fderiv ℝ (extChartAt I b ∘ f^[n] ∘ (extChartAt I a).symm) (extChartAt I a z) v = _
  rw [DFunLike.congr_fun hfd.fderiv v]
  change mfderiv I 𝓘(ℝ, E) (extChartAt I b) (f^[n] z)
    (mfderiv I I (f^[n]) z
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I a).symm univ (extChartAt I a z) v)) = _
  rw [hsymm_triv, hφ_triv]

private lemma fderiv_chart_symm_comp_fderiv_chart [I.Boundaryless] {f : PartialHomeomorph M M}
    (hs : IsOpen f.source) (ht : IsOpen f.target)
    (hf : ContMDiffOn I I 1 f f.source) (hfs : ContMDiffOn I I 1 f.symm f.target)
    {n : ℕ} {a b z : M} (hz : z ∈ partialHomeomorphDomain f n)
    (ha : z ∈ (chartAt H a).source) (hb : f^[n] z ∈ (chartAt H b).source) :
    (fderiv ℝ (fun w ↦ extChartAt I a (f.symm^[n] ((extChartAt I b).symm w)))
        (extChartAt I b (f^[n] z))).comp
      (fderiv ℝ (fun u ↦ extChartAt I b (f^[n] ((extChartAt I a).symm u)))
        (extChartAt I a z)) = ContinuousLinearMap.id ℝ E := by
  let gfwd : E → E := fun u ↦ extChartAt I b (f^[n] ((extChartAt I a).symm u))
  let gbwd : E → E := fun w ↦ extChartAt I a (f.symm^[n] ((extChartAt I b).symm w))
  let U : Set E := (extChartAt I a).target ∩
    ((extChartAt I a).symm ⁻¹' (partialHomeomorphDomain f n ∩ f^[n] ⁻¹' (chartAt H b).source))
  let V : Set E := (extChartAt I b).target ∩
    ((extChartAt I b).symm ⁻¹'
      (partialHomeomorphDomain f.symm n ∩ f.symm^[n] ⁻¹' (chartAt H a).source))
  have hU_open : IsOpen U := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
    (isOpen_extChartAt_target a)
    (((contMDiffOn_partialHomeomorphDomain hf n).continuousOn).isOpen_inter_preimage
      (isOpen_partialHomeomorphDomain f hs ht n) (chartAt H b).open_source)
  have hV_open : IsOpen V := (continuousOn_extChartAt_symm b).isOpen_inter_preimage
    (isOpen_extChartAt_target b)
    (((contMDiffOn_partialHomeomorphDomain hfs n).continuousOn).isOpen_inter_preimage
      (isOpen_partialHomeomorphDomain f.symm ht hs n) (chartAt H a).open_source)
  have hcU : extChartAt I a z ∈ U := ⟨(extChartAt I a).map_source (by rwa [extChartAt_source]), by
    change (extChartAt I a).symm (extChartAt I a z) ∈
      partialHomeomorphDomain f n ∩ f^[n] ⁻¹' (chartAt H b).source
    rw [(extChartAt I a).left_inv (by rwa [extChartAt_source])]; exact ⟨hz, hb⟩⟩
  have hgfwd_c : gfwd (extChartAt I a z) = extChartAt I b (f^[n] z) := by
    dsimp only [gfwd]; rw [(extChartAt I a).left_inv (by rwa [extChartAt_source])]
  have hcV : gfwd (extChartAt I a z) ∈ V := by
    rw [hgfwd_c]
    refine ⟨(extChartAt I b).map_source (by rwa [extChartAt_source]), ?_⟩
    change (extChartAt I b).symm (extChartAt I b (f^[n] z)) ∈
      partialHomeomorphDomain f.symm n ∩ f.symm^[n] ⁻¹' (chartAt H a).source
    rw [(extChartAt I b).left_inv (by rwa [extChartAt_source])]
    exact ⟨iterate_mem_partialHomeomorphDomain_symm hz,
      mem_preimage.mpr (by rw [symm_iterate_iterate_of_mem_partialHomeomorphDomain hz]; exact ha)⟩
  have hdiff_fwd : DifferentiableAt ℝ gfwd (extChartAt I a z) :=
    ((contDiffOn_chart_partialHomeomorphDomain hf n a b).differentiableOn one_ne_zero _
      hcU).differentiableAt (hU_open.mem_nhds hcU)
  have hdiff_bwd : DifferentiableAt ℝ gbwd (gfwd (extChartAt I a z)) :=
    ((contDiffOn_chart_partialHomeomorphDomain hfs n b a).differentiableOn one_ne_zero _
      hcV).differentiableAt (hV_open.mem_nhds hcV)
  change (fderiv ℝ gbwd (extChartAt I b (f^[n] z))).comp (fderiv ℝ gfwd (extChartAt I a z)) = _
  rw [← hgfwd_c, ← fderiv_comp (extChartAt I a z) hdiff_bwd hdiff_fwd]
  have heq : (gbwd ∘ gfwd) =ᶠ[𝓝 (extChartAt I a z)] id := by
    filter_upwards [hU_open.mem_nhds hcU] with u hu
    dsimp only [Function.comp_apply, gbwd, gfwd, id]
    rw [(extChartAt I b).left_inv (by rw [extChartAt_source]; exact hu.2.2),
      symm_iterate_iterate_of_mem_partialHomeomorphDomain hu.2.1, (extChartAt I a).right_inv hu.1]
  rw [heq.fderiv_eq, fderiv_id]

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private structure HypChart (z : M) where
  (r ρ K : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (hK : 1 ≤ K)
  hsrc : Metric.closedBall z (7 * r) ⊆ (chartAt H z).source
  htriv : ∀ p ∈ Metric.closedBall z (7 * r),
    ‖(trivializationAt E (TangentSpace I) z).continuousLinearMapAt ℝ p‖ ≤ K
  hsymmL : ∀ p ∈ Metric.closedBall z (7 * r),
    ‖(trivializationAt E (TangentSpace I) z).symmL ℝ p‖ ≤ K
  hlip_φ : ∀ p ∈ Metric.closedBall z (2 * r), ∀ q ∈ Metric.closedBall z (2 * r),
    dist (extChartAt I z p) (extChartAt I z q) ≤ K * dist p q
  htgt : Metric.closedBall (extChartAt I z z) (3 * ρ) ⊆ (extChartAt I z).target
  hlip_symm : ∀ u ∈ Metric.closedBall (extChartAt I z z) (3 * ρ),
    ∀ v ∈ Metric.closedBall (extChartAt I z z) (3 * ρ),
      dist ((extChartAt I z).symm u) ((extChartAt I z).symm v) ≤ K * dist u v
  hmap_φ : ∀ p ∈ Metric.closedBall z (2 * r),
    extChartAt I z p ∈ Metric.ball (extChartAt I z z) ρ

private lemma HypChart.mem_source_of_cb2 {z p : M} (ch : HypChart (I := I) z)
    (hp : p ∈ Metric.closedBall z (2 * ch.r)) : p ∈ (chartAt H z).source :=
  ch.hsrc (by rw [Metric.mem_closedBall] at hp ⊢; linarith [ch.hr])

private lemma hypChart_dist_le [IsRiemannianManifold I M] {z : M} {r K : ℝ}
    (hr : 0 < r) (hK : 1 ≤ K) (hsrc : Metric.ball z (7 * r) ⊆ (chartAt H z).source)
    (htriv : ∀ p ∈ Metric.ball z (7 * r),
      ‖(trivializationAt E (TangentSpace I) z).continuousLinearMapAt ℝ p‖ ≤ K)
    {p q : M} (hp : p ∈ Metric.closedBall z (2 * r)) (hq : q ∈ Metric.closedBall z (2 * r)) :
    dist (extChartAt I z p) (extChartAt I z q) ≤ K * dist p q := by
  have hK0 : 0 < K := by linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min (δ / K) r
  have hε0 : 0 < ε := lt_min (div_pos hδ hK0) hr
  have hεK : K * ε ≤ δ :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hK0.le).trans_eq (mul_div_cancel₀ δ hK0.ne')
  have hlt : Manifold.riemannianEDist I p q < ENNReal.ofReal (dist p q + ε) := by
    rw [← IsRiemannianManifold.out (I := I) p q, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
  have hγball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball z (7 * r) := fun t ht ↦ by
    have hed : edist p (γ t) < ENNReal.ofReal (dist p q + ε) :=
      (IsRiemannianManifold.out p (γ t)).trans_lt <|
        ((Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl ht.1).trans
          (Manifold.pathELength_mono le_rfl ht.2)).trans_lt hlen
    rw [edist_dist] at hed
    have hdp := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed
    rw [Metric.mem_ball, dist_comm]
    have hzp : dist z p ≤ 2 * r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hp
    have hzq : dist z q ≤ 2 * r := by rw [dist_comm]; exact Metric.mem_closedBall.mp hq
    linarith [dist_triangle p z q, dist_comm z p, dist_triangle z p (γ t), min_le_right (δ / K) r]
  let Knn : ℝ≥0 := ⟨K, hK0.le⟩
  have hstep : ‖extChartAt I z q - extChartAt I z p‖ₑ ≤ Knn * ENNReal.ofReal (dist p q + ε) := by
    have hbound := TauCeti.Manifold.enorm_extChartAt_sub_le_mul_pathELength z zero_le_one
      hγ.contMDiffOn (fun t ht ↦ hsrc (hγball t ht)) (C := Knn) fun t ht ↦ by
        have hv : ‖(mfderiv% (extChartAt I z) (γ t)) (mfderiv[Icc 0 1] γ t 1)‖ₑ =
            ‖((trivializationAt E (TangentSpace I) z).continuousLinearMapAt ℝ (γ t))
              (mfderiv[Icc 0 1] γ t 1)‖ₑ := by
          rw [TangentBundle.continuousLinearMapAt_trivializationAt (hsrc (hγball t ht))]; rfl
        rw [hv, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal <| (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (htriv (γ t) (hγball t ht)) (norm_nonneg _))
    rw [hγ0, hγ1] at hbound; exact hbound.trans (mul_le_mul_of_nonneg_left hlen.le bot_le)
  have hreal : dist (extChartAt I z p) (extChartAt I z q) ≤ K * (dist p q + ε) := by
    rw [dist_comm, dist_eq_norm, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ENNReal.ofReal_mul hK0.le, ofReal_norm, ENNReal.ofReal_eq_coe_nnreal hK0.le]
    exact hstep
  linarith

private noncomputable def hypChartAt [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] (z : M) : HypChart (I := I) z :=
  Classical.choice <| by
    obtain ⟨C₁, -, hC₁⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) z
    obtain ⟨C₂, -, hC₂⟩ := eventually_norm_symmL_trivializationAt_lt E (TangentSpace I) z
    obtain ⟨R₁, hR₁, hR₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.Eventually.and (chart_source_mem_nhds H z) (hC₁.and hC₂))
    have hsymm_cd : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I z).symm (extChartAt I z z) :=
      (contMDiffOn_extChartAt_symm z _ (mem_extChartAt_target (I := I) z)).contMDiffAt
        ((isOpen_extChartAt_target (I := I) z).mem_nhds (mem_extChartAt_target (I := I) z))
    obtain ⟨ρ₁, hρ₁, C₃, hlip_symm⟩ :=
      TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt hsymm_cd
    obtain ⟨ρ₂, hρ₂, hρ₂_tgt⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := I) z) _
      (mem_extChartAt_target (I := I) z)
    let ρ : ℝ := min ρ₁ ρ₂ / 4
    have hρ : 0 < ρ := by positivity
    let K : ℝ := max 1 (max (max C₁ C₂) (C₃ : ℝ))
    have hC₁K : C₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hC₂K : C₂ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hC₃K : (C₃ : ℝ) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨R₂, hR₂, hR₂_map⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_extChartAt (I := I) z) ρ hρ
    let r : ℝ := min (R₁ / 8) (R₂ / 3)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have h7r : Metric.closedBall z (7 * r) ⊆ Metric.ball z R₁ := fun p hp ↦ by
      rw [Metric.mem_closedBall] at hp; rw [Metric.mem_ball]; dsimp only [r] at hp
      linarith [min_le_left (R₁ / 8) (R₂ / 3)]
    have h3ρ₁ : Metric.closedBall (extChartAt I z z) (3 * ρ) ⊆ Metric.ball (extChartAt I z z) ρ₁ :=
      fun u hu ↦ by
        rw [Metric.mem_closedBall] at hu; rw [Metric.mem_ball]; dsimp only [ρ] at hu
        linarith [div_le_div_of_nonneg_right (min_le_left ρ₁ ρ₂) (by norm_num : (0 : ℝ) ≤ 4)]
    have h3ρ₂ : Metric.closedBall (extChartAt I z z) (3 * ρ) ⊆ Metric.ball (extChartAt I z z) ρ₂ :=
      fun u hu ↦ by
        rw [Metric.mem_closedBall] at hu; rw [Metric.mem_ball]; dsimp only [ρ] at hu
        linarith [div_le_div_of_nonneg_right (min_le_right ρ₁ ρ₂) (by norm_num : (0 : ℝ) ≤ 4)]
    exact ⟨⟨r, ρ, K, hr, hρ, le_max_left _ _,
      fun p hp ↦ (hR₁_prop p (h7r hp)).1,
      fun p hp ↦ (hR₁_prop p (h7r hp)).2.1.le.trans hC₁K,
      fun p hp ↦ (hR₁_prop p (h7r hp)).2.2.le.trans hC₂K,
      fun p hp q hq ↦ hypChart_dist_le hr (le_max_left _ _)
        (fun x hx ↦ (hR₁_prop x (h7r (Metric.ball_subset_closedBall hx))).1)
        (fun x hx ↦ (hR₁_prop x (h7r (Metric.ball_subset_closedBall hx))).2.1.le.trans hC₁K) hp hq,
      fun u hu ↦ hρ₂_tgt (h3ρ₂ hu),
      fun u hu v hv ↦ (hlip_symm.dist_le_mul u (h3ρ₁ hu) v (h3ρ₁ hv)).trans
        (mul_le_mul_of_nonneg_right hC₃K dist_nonneg),
      fun p hp ↦ by
        rw [Metric.mem_closedBall] at hp; rw [Metric.mem_ball]; dsimp only [r] at hp
        exact hR₂_map (by linarith [min_le_right (R₁ / 8) (R₂ / 3)])⟩⟩

private lemma chart_triv_norm_le [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {a z : M} (hz : z ∈ Metric.closedBall a (2 * (hypChartAt (I := I) a).r))
    (hzs : z ∈ (chartAt H a).source) (v : TangentSpace I z) :
    ‖(trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z hzs v‖ ≤
      (hypChartAt (I := I) a).K * ‖v‖ := by
  let ch := hypChartAt (I := I) a
  have hz7 : z ∈ Metric.closedBall a (7 * ch.r) := by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hz, ch.hr]
  rw [congrFun (Trivialization.coe_continuousLinearEquivAt_eq
    (e := trivializationAt E (TangentSpace I) a) (R := ℝ) hzs) v]
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (ch.htriv z hz7) (norm_nonneg v))

private lemma chart_triv_symm_norm_le [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {a z : M} (hz : z ∈ Metric.closedBall a (2 * (hypChartAt (I := I) a).r))
    (hzs : z ∈ (chartAt H a).source) (u : E) :
    ‖((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z hzs).symm u‖ ≤
      (hypChartAt (I := I) a).K * ‖u‖ := by
  let ch := hypChartAt (I := I) a
  have hz7 : z ∈ Metric.closedBall a (7 * ch.r) := by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hz, ch.hr]
  rw [congrFun (Trivialization.symm_continuousLinearEquivAt_eq
    (e := trivializationAt E (TangentSpace I) a) (R := ℝ) hzs) u]
  exact (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (ch.hsymmL z hz7) (norm_nonneg u))

/-- Uniform local Lipschitz radius and domain inclusion on a neighborhood of a compact subset
`Λ ⊆ f.source` for a $C^1$ partial homeomorphism `f : PartialHomeomorph M M`. -/
theorem exists_lipschitz_nhds_compact [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {f : PartialHomeomorph M M} {Λ : Set M}
    (hs : IsOpen f.source) (hΛc : IsCompact Λ) (hΛ_src : Λ ⊆ f.source)
    (hf : ContMDiffOn I I 1 f f.source) :
    ∃ r_lip > 0, ∃ L_f ≥ 1,
      ∀ p : M, (∃ a₀ ∈ Λ, dist p a₀ < r_lip) →
        p ∈ f.source ∧ ∀ q : M, dist p q < r_lip → dist (f p) (f q) ≤ L_f * dist p q := by
  classical
  have hloc : ∀ a : M, ∃ r' > 0, ∃ L ≥ 1, a ∈ Λ → Metric.ball a (3 * r') ⊆ f.source ∧
      ∀ p ∈ Metric.ball a (3 * r'), ∀ q ∈ Metric.ball a (3 * r'),
        dist (f p) (f q) ≤ L * dist p q := fun a ↦ by
    by_cases ha : a ∈ Λ
    · let ch := hypChartAt (I := I) a
      have hsymm_cd : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I a).symm (extChartAt I a a) :=
        (contMDiffOn_extChartAt_symm a _ (mem_extChartAt_target (I := I) a)).contMDiffAt
          ((isOpen_extChartAt_target (I := I) a).mem_nhds (mem_extChartAt_target (I := I) a))
      have hf_cd : ContMDiffAt I I 1 f ((extChartAt I a).symm (extChartAt I a a)) := by
        rw [(extChartAt I a).left_inv (mem_extChartAt_source a)]
        exact (hf a (hΛ_src ha)).contMDiffAt (hs.mem_nhds (hΛ_src ha))
      obtain ⟨ρ_f, hρ_f, C_f, hlip_f⟩ :=
        TauCeti.IsRiemannianManifold.exists_lipschitzOnWith_of_contMDiffAt
          (hf_cd.comp (extChartAt I a a) hsymm_cd)
      obtain ⟨R_f, hR_f, hR_src⟩ := Metric.isOpen_iff.mp hs a (hΛ_src ha)
      obtain ⟨R_φ, hR_φ, hR_map⟩ :=
        Metric.continuousAt_iff.mp (continuousAt_extChartAt (I := I) a) ρ_f hρ_f
      let r' : ℝ := min (ch.r / 2) (min (R_f / 4) (R_φ / 4))
      have hr' : 0 < r' := lt_min (by linarith [ch.hr]) (lt_min (by positivity) (by positivity))
      let L : ℝ := max 1 ((C_f : ℝ) * ch.K)
      have hr'_ch : 3 * r' ≤ 2 * ch.r := by
        dsimp only [r']; linarith [min_le_left (ch.r / 2) (min (R_f / 4) (R_φ / 4))]
      have hr'_Rf : 3 * r' < R_f := by
        have h1 : r' ≤ R_f / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
      have hr'_Rφ : 3 * r' < R_φ := by
        have h1 : r' ≤ R_φ / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith
      refine ⟨r', hr', L, le_max_left _ _, fun _ ↦
        ⟨fun p hp ↦ hR_src (Metric.ball_subset_ball hr'_Rf.le hp), fun p hp q hq ↦ ?_⟩⟩
      have hp_cb := Metric.ball_subset_closedBall (Metric.ball_subset_ball hr'_ch hp)
      have hq_cb := Metric.ball_subset_closedBall (Metric.ball_subset_ball hr'_ch hq)
      have hp_src : p ∈ (extChartAt I a).source :=
        extChartAt_source I a ▸ ch.mem_source_of_cb2 hp_cb
      have hq_src : q ∈ (extChartAt I a).source :=
        extChartAt_source I a ▸ ch.mem_source_of_cb2 hq_cb
      calc dist (f p) (f q)
          = dist ((f ∘ (extChartAt I a).symm) (extChartAt I a p))
              ((f ∘ (extChartAt I a).symm) (extChartAt I a q)) := by
                simp only [Function.comp_apply, (extChartAt I a).left_inv hp_src,
                  (extChartAt I a).left_inv hq_src]
        _ ≤ (C_f : ℝ) * dist (extChartAt I a p) (extChartAt I a q) := hlip_f.dist_le_mul _
              (hR_map ((Metric.mem_ball.mp hp).trans_le hr'_Rφ.le)) _
              (hR_map ((Metric.mem_ball.mp hq).trans_le hr'_Rφ.le))
        _ ≤ (C_f : ℝ) * (ch.K * dist p q) :=
              mul_le_mul_of_nonneg_left (ch.hlip_φ p hp_cb q hq_cb) C_f.coe_nonneg
        _ ≤ L * dist p q := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · exact ⟨1, zero_lt_one, 1, le_rfl, fun h ↦ absurd h ha⟩
  choose r_of hr_pos L_of hL_one hball_prop using hloc
  obtain ⟨t, ht_sub, ht_cov⟩ := hΛc.elim_nhds_subcover (fun a ↦ Metric.ball a (r_of a))
    fun a _ ↦ Metric.ball_mem_nhds a (hr_pos a)
  let r_lip : ℝ := if hne : t.Nonempty then t.inf' hne r_of else 1
  let L_f : ℝ := if hne : t.Nonempty then t.sup' hne L_of else 1
  have hr_lip : 0 < r_lip := by
    dsimp only [r_lip]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun a _ ↦ hr_pos a
    · exact zero_lt_one
  have hL_f : 1 ≤ L_f := by
    dsimp only [L_f]; split_ifs with hne
    · obtain ⟨a₀, ha₀⟩ := hne; exact (hL_one a₀).trans (Finset.le_sup' L_of ha₀)
    · exact le_rfl
  refine ⟨r_lip, hr_lip, L_f, hL_f, fun p ⟨a₀, ha₀, hp₀⟩ ↦ ?_⟩
  obtain ⟨a, hat, ha₀_ball⟩ := mem_iUnion₂.mp (ht_cov ha₀)
  have hne : t.Nonempty := ⟨a, hat⟩
  have hrl : r_lip ≤ r_of a := by simp only [r_lip, hne, ↓reduceDIte]; exact Finset.inf'_le r_of hat
  have hLa : L_of a ≤ L_f := by simp only [L_f, hne, ↓reduceDIte]; exact Finset.le_sup' L_of hat
  obtain ⟨hball_src, hball_lip⟩ := hball_prop a (ht_sub a hat)
  have hp_in2 : dist p a < 2 * r_of a := by
    rw [Metric.mem_ball] at ha₀_ball; linarith [dist_triangle p a₀ a]
  have hp_in : p ∈ Metric.ball a (3 * r_of a) := by rw [Metric.mem_ball]; linarith [hr_pos a]
  refine ⟨hball_src hp_in, fun q hpq ↦ ?_⟩
  have hq_in : q ∈ Metric.ball a (3 * r_of a) := by
    rw [Metric.mem_ball]; linarith [dist_triangle q p a, dist_comm p q]
  exact (hball_lip p hp_in q hq_in).trans (mul_le_mul_of_nonneg_right hLa dist_nonneg)

end

end ChartAndMFDerivHelpers

section StepBLinearAndFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def mkIntBcf (F : ℤ → E) (C : ℝ) (hF : ∀ m : ℤ, ‖F m‖ ≤ C) : ℤ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete F C hF

omit [NormedSpace ℝ E] in
private lemma mkIntBcf_apply (F : ℤ → E) (C : ℝ) (hF : ∀ m : ℤ, ‖F m‖ ≤ C) (m : ℤ) :
    mkIntBcf F C hF m = F m := rfl

omit [NormedSpace ℝ E] in
private lemma norm_mkIntBcf_le {F : ℤ → E} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ m : ℤ, ‖F m‖ ≤ C) :
    ‖mkIntBcf F C hF‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr fun m ↦ hF m

private noncomputable def mkBcfCLM (F : (ℤ →ᵇ E) → ℤ → E) (K : ℝ) (hK : 0 ≤ K)
    (hadd : ∀ (ζ₁ ζ₂ : ℤ →ᵇ E) (m : ℤ), F (ζ₁ + ζ₂) m = F ζ₁ m + F ζ₂ m)
    (hsmul : ∀ (r : ℝ) (ζ : ℤ →ᵇ E) (m : ℤ), F (r • ζ) m = r • F ζ m)
    (hbnd : ∀ (ζ : ℤ →ᵇ E) (m : ℤ), ‖F ζ m‖ ≤ K * ‖ζ‖) : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun ζ ↦ mkIntBcf (F ζ) (K * ‖ζ‖) (hbnd ζ)
      map_add' := fun ζ₁ ζ₂ ↦ by ext m; exact hadd ζ₁ ζ₂ m
      map_smul' := fun r ζ ↦ by ext m; exact hsmul r ζ m }
    K fun ζ ↦ norm_mkIntBcf_le (mul_nonneg hK (norm_nonneg ζ)) (hbnd ζ)

private lemma mkBcfCLM_apply (F : (ℤ →ᵇ E) → ℤ → E) (K : ℝ) (hK : 0 ≤ K)
    (hadd : ∀ (ζ₁ ζ₂ : ℤ →ᵇ E) (m : ℤ), F (ζ₁ + ζ₂) m = F ζ₁ m + F ζ₂ m)
    (hsmul : ∀ (r : ℝ) (ζ : ℤ →ᵇ E) (m : ℤ), F (r • ζ) m = r • F ζ m)
    (hbnd : ∀ (ζ : ℤ →ᵇ E) (m : ℤ), ‖F ζ m‖ ≤ K * ‖ζ‖) (ζ : ℤ →ᵇ E) (m : ℤ) :
    mkBcfCLM F K hK hadd hsmul hbnd ζ m = F ζ m := rfl

private lemma norm_mkBcfCLM_le (F : (ℤ →ᵇ E) → ℤ → E) (K : ℝ) (hK : 0 ≤ K)
    (hadd : ∀ (ζ₁ ζ₂ : ℤ →ᵇ E) (m : ℤ), F (ζ₁ + ζ₂) m = F ζ₁ m + F ζ₂ m)
    (hsmul : ∀ (r : ℝ) (ζ : ℤ →ᵇ E) (m : ℤ), F (r • ζ) m = r • F ζ m)
    (hbnd : ∀ (ζ : ℤ →ᵇ E) (m : ℤ), ‖F ζ m‖ ≤ K * ‖ζ‖) :
    ‖mkBcfCLM F K hK hadd hsmul hbnd‖ ≤ K :=
  LinearMap.mkContinuous_norm_le _ hK _

private lemma exists_stepB_fixedPoint [CompleteSpace E]
    (A : ℤ → (E ≃L[ℝ] E)) (P_seq P_tilde : ℤ → (E →L[ℝ] E))
    {M_A M_P R : ℝ} (hMA : 1 ≤ M_A) (hMP : 1 ≤ M_P) (hR : 0 < R)
    (hA_norm : ∀ m : ℤ, ‖(A m : E →L[ℝ] E)‖ ≤ M_A)
    (hPt_norm : ∀ m : ℤ, ‖P_tilde m‖ ≤ M_P)
    (hS_bound : ∀ (m : ℤ) (v : E), ‖A m (P_seq m v)‖ ≤ (1 / 8) * ‖v‖)
    (hU_bound : ∀ (m : ℤ) (v : E), ‖(A m).symm (v - P_tilde (m + 1) v)‖ ≤ (1 / 8) * ‖v‖)
    (hE_bound : ∀ m : ℤ, ‖P_tilde m - P_seq m‖ ≤ 1 / (8 * M_A))
    (c : ℤ → E) (g_step : ℤ → E → E)
    (he_bound : ∀ m : ℤ, ‖g_step m (c (m - 1)) - c m‖ ≤ R / (4 * (M_P + 1)))
    (hnl_lip : ∀ (m : ℤ) {v₁ v₂ : E}, ‖v₁‖ ≤ R → ‖v₂‖ ≤ R →
      ‖(g_step m (c (m - 1) + v₁) - g_step m (c (m - 1)) - A (m - 1) v₁) -
        (g_step m (c (m - 1) + v₂) - g_step m (c (m - 1)) - A (m - 1) v₂)‖ ≤
          (1 / (4 * (M_P + 1))) * ‖v₁ - v₂‖) :
    ∃ ξ : ℤ →ᵇ E, ‖ξ‖ ≤ R ∧ ∀ m : ℤ, c m + ξ m = g_step m (c (m - 1) + ξ (m - 1)) := by
  let L_op := mkBcfCLM (fun ξ m ↦ ξ m - A (m - 1) (ξ (m - 1))) (1 + M_A) (by linarith)
    (fun ζ₁ ζ₂ m ↦ by simp only [FunLike.coe_add, Pi.add_apply, map_add]; abel)
    (fun r ζ m ↦ by simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_sub])
    (fun ζ m ↦ ((norm_sub_le _ _).trans (add_le_add (ζ.norm_coe_le_norm m)
      (((A (m - 1) : E →L[ℝ] E).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (hA_norm _) (norm_nonneg ζ)))))).trans_eq (by ring))
  let P_op := mkBcfCLM (fun ζ m ↦ P_tilde m (ζ m)) M_P (by linarith)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun ζ m ↦ ((P_tilde m).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm m) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hPt_norm m) (norm_nonneg ζ))))
  let S_op := mkBcfCLM (fun ζ m ↦ A (m - 1) (P_seq (m - 1) (ζ (m - 1)))) (1 / 8) (by norm_num)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun ζ m ↦ (hS_bound (m - 1) _).trans
      (mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm _) (by norm_num)))
  let U_op := mkBcfCLM (fun ζ m ↦ (A m).symm (ζ (m + 1) - P_tilde (m + 1) (ζ (m + 1))))
    (1 / 8) (by norm_num)
    (fun ζ₁ ζ₂ m ↦ by
      simp only [FunLike.coe_add, Pi.add_apply, map_add]
      rw [show ζ₁ (m + 1) + ζ₂ (m + 1) - (P_tilde (m + 1) (ζ₁ (m + 1)) +
        P_tilde (m + 1) (ζ₂ (m + 1))) = (ζ₁ (m + 1) - P_tilde (m + 1) (ζ₁ (m + 1))) +
          (ζ₂ (m + 1) - P_tilde (m + 1) (ζ₂ (m + 1))) by abel, map_add])
    (fun r ζ m ↦ by simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, ← smul_sub])
    (fun ζ m ↦ (hU_bound m _).trans
      (mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm _) (by norm_num)))
  let E_op := mkBcfCLM (fun ζ m ↦ A (m - 1) ((P_tilde (m - 1) - P_seq (m - 1)) (ζ (m - 1))))
    (1 / 8) (by norm_num)
    (fun _ _ _ ↦ by simp only [FunLike.coe_add, Pi.add_apply, map_add]) (fun _ _ _ ↦ by simp)
    (fun ζ m ↦ by
      have hMA0 : 0 < M_A := by linarith
      calc ‖A (m - 1) ((P_tilde (m - 1) - P_seq (m - 1)) (ζ (m - 1)))‖
          ≤ M_A * ((1 / (8 * M_A)) * ‖ζ‖) :=
            (((A (m - 1) : E →L[ℝ] E).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hA_norm _) (norm_nonneg _))).trans
              (mul_le_mul_of_nonneg_left
                (((P_tilde (m - 1) - P_seq (m - 1)).le_opNorm _).trans
                  ((mul_le_mul_of_nonneg_right (hE_bound _) (norm_nonneg _)).trans
                    (mul_le_mul_of_nonneg_left (ζ.norm_coe_le_norm _) (by positivity)))) hMA0.le)
        _ = (1 / 8) * ‖ζ‖ := by field_simp [hMA0.ne'])
  let T := S_op + U_op + E_op
  have hS_norm : ‖S_op‖ ≤ 1 / 8 := norm_mkBcfCLM_le _ _ _ _ _ _
  have hU_norm : ‖U_op‖ ≤ 1 / 8 := norm_mkBcfCLM_le _ _ _ _ _ _
  have hE_norm : ‖E_op‖ ≤ 1 / 8 := norm_mkBcfCLM_le _ _ _ _ _ _
  have hT_norm : ‖T‖ ≤ 3 / 8 :=
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
  have hident : L_op.comp (P_op - U_op) = 1 - T := by
    ext ζ m
    change (P_op ζ m - U_op ζ m) - A (m - 1) (P_op ζ (m - 1) - U_op ζ (m - 1)) =
      ζ m - (S_op ζ m + U_op ζ m + E_op ζ m)
    simp only [P_op, S_op, U_op, E_op, mkBcfCLM_apply]
    have hAU :
        A (m - 1) ((A (m - 1)).symm (ζ (m - 1 + 1) - P_tilde (m - 1 + 1) (ζ (m - 1 + 1)))) =
          ζ m - P_tilde m (ζ m) := by
      rw [sub_add_cancel, ContinuousLinearEquiv.apply_symm_apply]
    have hPE : A (m - 1) (P_tilde (m - 1) (ζ (m - 1))) =
        A (m - 1) (P_seq (m - 1) (ζ (m - 1))) +
          A (m - 1) ((P_tilde (m - 1) - P_seq (m - 1)) (ζ (m - 1))) := by
      rw [FunLike.coe_sub, Pi.sub_apply, ← map_add, add_sub_cancel]
    rw [(A (m - 1)).map_sub, hAU, hPE]; abel
  let u : ((ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E))ˣ := Units.oneSub T (by linarith)
  have hu_inv_norm : ∀ ζ : ℤ →ᵇ E, ‖u⁻¹.val ζ‖ ≤ 2 * ‖ζ‖ := fun ζ ↦ by
    set η : ℤ →ᵇ E := u⁻¹.val ζ
    have hmul : (u * u⁻¹).val ζ = ζ := by rw [mul_inv_cancel]; rfl
    have hu_eq : (u * u⁻¹).val ζ = η - T η := by
      change (u.val.comp u⁻¹.val) ζ = η - T η; rw [Units.val_oneSub]; rfl
    have hη_eq : η = ζ + T η := by rw [← hmul, hu_eq]; abel
    have hTη : ‖T η‖ ≤ (3 / 8) * ‖η‖ :=
      (T.le_opNorm η).trans (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg η))
    have h1 := (congrArg norm hη_eq).le.trans ((norm_add_le _ _).trans (add_le_add le_rfl hTη))
    linarith [norm_nonneg ζ]
  let G : (ℤ →ᵇ E) →L[ℝ] (ℤ →ᵇ E) := (P_op - U_op).comp u⁻¹.val
  have hLG : ∀ ζ : ℤ →ᵇ E, L_op (G ζ) = ζ := fun ζ ↦ by
    change ((L_op.comp (P_op - U_op)).comp u⁻¹.val) ζ = ζ
    rw [hident, ← Units.val_oneSub T (by linarith)]
    change (u * u⁻¹).val ζ = ζ; rw [mul_inv_cancel]; rfl
  have hG_norm : ∀ ζ : ℤ →ᵇ E, ‖G ζ‖ ≤ 2 * (M_P + 1) * ‖ζ‖ := fun ζ ↦ by
    have hP : ‖P_op‖ ≤ M_P := norm_mkBcfCLM_le _ _ _ _ _ _
    have hU : ‖U_op‖ ≤ 1 / 8 := norm_mkBcfCLM_le _ _ _ _ _ _
    have hPU : ‖P_op - U_op‖ ≤ M_P + 1 := (norm_sub_le _ _).trans (by linarith)
    exact (((P_op - U_op).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hPU (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left (hu_inv_norm ζ) (by linarith)).trans_eq (by ring))
  let ψ_fn : (ℤ →ᵇ E) → ℤ → E := fun ξ m ↦ (g_step m (c (m - 1)) - c m) +
    (g_step m (c (m - 1) + ξ (m - 1)) - g_step m (c (m - 1)) - A (m - 1) (ξ (m - 1)))
  have hMP_pos : 0 < M_P + 1 := by linarith
  have hnl_zero : ∀ (m : ℤ) {v : E}, ‖v‖ ≤ R →
      ‖g_step m (c (m - 1) + v) - g_step m (c (m - 1)) - A (m - 1) v‖ ≤
        (1 / (4 * (M_P + 1))) * ‖v‖ := fun m {v} hv ↦ by
    simpa only [add_zero, sub_self, map_zero, sub_zero] using
      hnl_lip m hv (v₂ := 0) (by rw [norm_zero]; exact hR.le)
  let Ψ : (ℤ →ᵇ E) → (ℤ →ᵇ E) := fun ξ ↦
    if hξR : ‖ξ‖ ≤ R then
      mkIntBcf (ψ_fn ξ) (R / (2 * (M_P + 1))) fun m ↦ by
        have hmR : ‖ξ (m - 1)‖ ≤ R := (ξ.norm_coe_le_norm (m - 1)).trans hξR
        exact ((norm_add_le _ _).trans (add_le_add (he_bound m)
          ((hnl_zero m hmR).trans (mul_le_mul_of_nonneg_left hmR (by positivity))))).trans_eq
          (by field_simp [hMP_pos.ne']; ring)
    else 0
  let Φ : (ℤ →ᵇ E) → (ℤ →ᵇ E) := fun ξ ↦ G (Ψ ξ)
  have hΦ_maps : MapsTo Φ (Metric.closedBall (0 : ℤ →ᵇ E) R)
      (Metric.closedBall (0 : ℤ →ᵇ E) R) := fun ξ hξ ↦ by
    have hξR : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hΨ_norm : ‖Ψ ξ‖ ≤ R / (2 * (M_P + 1)) := by
      simp only [Ψ, hξR, ↓reduceDIte]; exact norm_mkIntBcf_le (by positivity) _
    exact ((hG_norm (Ψ ξ)).trans (mul_le_mul_of_nonneg_left hΨ_norm (by positivity))).trans_eq
      (by field_simp [hMP_pos.ne'])
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hΦ_maps.restrict Φ _ _) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨ξ₁, hξ₁⟩ ⟨ξ₂, hξ₂⟩ ↦ by
      have hξ₁R : ‖ξ₁‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ₁
      have hξ₂R : ‖ξ₂‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ₂
      change dist (Φ ξ₁) (Φ ξ₂) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist ξ₁ ξ₂
      rw [dist_eq_norm, dist_eq_norm]
      have hΨ_diff : ‖Ψ ξ₁ - Ψ ξ₂‖ ≤ (1 / (4 * (M_P + 1))) * ‖ξ₁ - ξ₂‖ := by
        refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun m ↦ ?_
        change ‖Ψ ξ₁ m - Ψ ξ₂ m‖ ≤ _
        simp only [Ψ, hξ₁R, hξ₂R, ↓reduceDIte, mkIntBcf_apply, ψ_fn]
        rw [show ((g_step m (c (m - 1)) - c m) +
              (g_step m (c (m - 1) + ξ₁ (m - 1)) - g_step m (c (m - 1)) -
                A (m - 1) (ξ₁ (m - 1)))) -
            ((g_step m (c (m - 1)) - c m) +
              (g_step m (c (m - 1) + ξ₂ (m - 1)) - g_step m (c (m - 1)) -
                A (m - 1) (ξ₂ (m - 1)))) =
            (g_step m (c (m - 1) + ξ₁ (m - 1)) - g_step m (c (m - 1)) - A (m - 1) (ξ₁ (m - 1))) -
              (g_step m (c (m - 1) + ξ₂ (m - 1)) - g_step m (c (m - 1)) -
                A (m - 1) (ξ₂ (m - 1))) by abel]
        exact (hnl_lip m ((ξ₁.norm_coe_le_norm _).trans hξ₁R)
          ((ξ₂.norm_coe_le_norm _).trans hξ₂R)).trans
          (mul_le_mul_of_nonneg_left ((ξ₁ - ξ₂).norm_coe_le_norm (m - 1)) (by positivity))
      calc ‖G (Ψ ξ₁) - G (Ψ ξ₂)‖ = ‖G (Ψ ξ₁ - Ψ ξ₂)‖ := by rw [map_sub]
        _ ≤ 2 * (M_P + 1) * ((1 / (4 * (M_P + 1))) * ‖ξ₁ - ξ₂‖) :=
            (hG_norm _).trans (mul_le_mul_of_nonneg_left hΨ_diff (by positivity))
        _ = ((1 / 2 : ℝ≥0) : ℝ) * ‖ξ₁ - ξ₂‖ := by push_cast; field_simp [hMP_pos.ne']; ring⟩
  obtain ⟨ξstar, hξ_mem, hξ_fix, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hΦ_maps hcontr
    (Metric.mem_closedBall_self hR.le) (edist_ne_top _ _)
  have hξR : ‖ξstar‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ_mem
  refine ⟨ξstar, hξR, fun m ↦ ?_⟩
  have hL_eq : ξstar m - A (m - 1) (ξstar (m - 1)) = Ψ ξstar m :=
    (mkBcfCLM_apply _ _ _ _ _ _ ξstar m).symm.trans <|
      DFunLike.congr_fun ((congrArg L_op (show ξstar = G (Ψ ξstar) from hξ_fix.symm)).trans
        (hLG (Ψ ξstar))) m
  simp only [Ψ, hξR, ↓reduceDIte, mkIntBcf_apply, ψ_fn] at hL_eq
  calc c m + ξstar m
      = c m + (A (m - 1) (ξstar (m - 1)) + (ξstar m - A (m - 1) (ξstar (m - 1)))) := by abel
    _ = c m + (A (m - 1) (ξstar (m - 1)) + ((g_step m (c (m - 1)) - c m) +
          (g_step m (c (m - 1) + ξstar (m - 1)) - g_step m (c (m - 1)) -
            A (m - 1) (ξstar (m - 1))))) := by rw [hL_eq]
    _ = g_step m (c (m - 1) + ξstar (m - 1)) := by abel

end StepBLinearAndFixedPoint

section HighIterateShadowing

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- High-iterate (`f^[N]`) shadowing in `partialHomeomorphDomain f N` for bi-infinite pseudo-orbits
contained inside a nonempty compact open-domain hyperbolic invariant set `Λ`. -/
theorem exists_stepB_iterate_shadowing {f : PartialHomeomorph M M} {Λ : Set M} {C lam : ℝ}
    (h : IsOpenHyperbolicSetWith I f Λ C lam) (hΛne : Λ.Nonempty) :
    ∃ N ≥ 1, ∀ {ε_q : ℝ}, 0 < ε_q → ∃ δ_q > 0, ∀ q : ℤ → M,
      (∀ m : ℤ, q m ∈ Λ) → (∀ m : ℤ, dist (f^[N] (q (m - 1))) (q m) < δ_q) →
      ∃ w : ℤ → M, ∀ m : ℤ,
        w m ∈ partialHomeomorphDomain f N ∧ w (m + 1) = f^[N] (w m) ∧ dist (w m) (q m) < ε_q := by
  classical
  obtain ⟨hs, ht, hΛc, hΛ_src, hΛ_inv, hC, hlam0, hlam1, hf, hfs, P, -, -, hPcont, hfwd, hbwd⟩ :=
    isOpenHyperbolicSetWith_iff.mp h
  let ch : ∀ a : M, HypChart (I := I) a := fun a ↦ hypChartAt (I := I) a
  obtain ⟨s, hs_sub, hs_cov⟩ := hΛc.elim_nhds_subcover (fun a ↦ Metric.ball a (ch a).r)
    fun a _ ↦ Metric.ball_mem_nhds a (ch a).hr
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΛne; obtain ⟨a, ha, -⟩ := mem_iUnion₂.mp (hs_cov hx₀); exact ⟨a, ha⟩
  let r_min : ℝ := s.inf' hs_ne fun a ↦ (ch a).r
  let ρ_min : ℝ := s.inf' hs_ne fun a ↦ (ch a).ρ
  let K_max : ℝ := s.sup' hs_ne fun a ↦ (ch a).K
  have hr_min : 0 < r_min := (Finset.lt_inf'_iff hs_ne).mpr fun a _ ↦ (ch a).hr
  have hρ_min : 0 < ρ_min := (Finset.lt_inf'_iff hs_ne).mpr fun a _ ↦ (ch a).hρ
  have hK_max : 1 ≤ K_max := by
    obtain ⟨a₀, ha₀⟩ := hs_ne; exact (ch a₀).hK.trans (Finset.le_sup' (fun a ↦ (ch a).K) ha₀)
  let P_chart : M → M → (E →L[ℝ] E) := fun a z ↦
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) a z a z (P z)
  have hP_cont : ∀ a : M, ContinuousOn (P_chart a) (Λ ∩ Metric.closedBall a (2 * (ch a).r)) :=
    fun a ↦ by
      let trivH := trivializationAt (E →L[ℝ] E)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) a
      exact (continuous_snd.comp_continuousOn <| trivH.continuousOn.comp
        (hPcont.mono inter_subset_left) fun q hq ↦
          trivH.mem_source.mpr ⟨(ch a).mem_source_of_cb2 hq.2, (ch a).mem_source_of_cb2 hq.2⟩).congr
        fun _ _ ↦ rfl
  have hP_bnd : ∀ a : M, ∃ M_a ≥ 1,
      ∀ z ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r), ‖P_chart a z‖ ≤ M_a := fun a ↦ by
    obtain ⟨M₀, hM₀⟩ :=
      (hΛc.inter_right Metric.isClosed_closedBall).exists_bound_of_continuousOn (hP_cont a)
    exact ⟨max 1 M₀, le_max_left _ _, fun z hz ↦ (hM₀ z hz).trans (le_max_right _ _)⟩
  choose M_of hM_one hM_le using hP_bnd
  let M_P : ℝ := s.sup' hs_ne M_of
  have hM_P1 : 1 ≤ M_P := by
    obtain ⟨a₀, ha₀⟩ := hs_ne; exact (hM_one a₀).trans (Finset.le_sup' M_of ha₀)
  let B : ℝ := C * K_max ^ 2 * (1 + M_P)
  have hB_pos : 0 < B := by positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1)) (1 / (8 * B)) (by positivity)
  let N : ℕ := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left _ _
  have hB_lam : B * lam ^ N ≤ 1 / 8 := by
    have hlt := hN₀ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hlam0.le N)] at hlt
    exact (mul_le_mul_of_nonneg_left hlt.le hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
  let gfwd : M → M → E → E := fun a b u ↦ extChartAt I b (f^[N] ((extChartAt I a).symm u))
  let gbwd : M → M → E → E := fun a b w ↦ extChartAt I a (f.symm^[N] ((extChartAt I b).symm w))
  let U_set : M → M → Set E := fun a b ↦ (extChartAt I a).target ∩
    ((extChartAt I a).symm ⁻¹' (partialHomeomorphDomain f N ∩ f^[N] ⁻¹' (chartAt H b).source))
  let K_set : M → M → Set M := fun a b ↦
    (Λ ∩ Metric.closedBall a (2 * (ch a).r)) ∩ f^[N] ⁻¹' Metric.closedBall b (2 * (ch b).r)
  let S_set : M → M → Set E := fun a b ↦ extChartAt I a '' K_set a b
  have hU_open : ∀ a b : M, IsOpen (U_set a b) := fun a b ↦
    (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a)
      (((contMDiffOn_partialHomeomorphDomain hf N).continuousOn).isOpen_inter_preimage
        (isOpen_partialHomeomorphDomain f hs ht N) (chartAt H b).open_source)
  have hK_comp : ∀ a b : M, IsCompact (K_set a b) := fun a b ↦ by
    have hK₀ := hΛc.inter_right (Metric.isClosed_closedBall (x := a) (ε := 2 * (ch a).r))
    have hcf : ContinuousOn (f^[N]) (Λ ∩ Metric.closedBall a (2 * (ch a).r)) :=
      (contMDiffOn_partialHomeomorphDomain hf N).continuousOn.mono
        (inter_subset_left.trans (subset_partialHomeomorphDomain_of_invariant hΛ_src hΛ_inv N))
    exact hK₀.of_isClosed_subset
      (hcf.preimage_isClosed_of_isClosed hK₀.isClosed Metric.isClosed_closedBall) inter_subset_left
  have hS_comp : ∀ a b : M, IsCompact (S_set a b) := fun a b ↦
    (hK_comp a b).image_of_continuousOn ((continuousOn_extChartAt a).mono fun z hz ↦
      extChartAt_source I a ▸ (ch a).mem_source_of_cb2 hz.1.2)
  have hSU : ∀ a b : M, S_set a b ⊆ U_set a b := by
    rintro a b _ ⟨z, ⟨⟨hzΛ, hza⟩, hzb⟩, rfl⟩
    have hzs : z ∈ (extChartAt I a).source := extChartAt_source I a ▸ (ch a).mem_source_of_cb2 hza
    refine ⟨(extChartAt I a).map_source hzs, ?_⟩
    change (extChartAt I a).symm (extChartAt I a z) ∈
      partialHomeomorphDomain f N ∩ f^[N] ⁻¹' (chartAt H b).source
    rw [(extChartAt I a).left_inv hzs]
    exact ⟨subset_partialHomeomorphDomain_of_invariant hΛ_src hΛ_inv N hzΛ,
      (ch b).mem_source_of_cb2 (mem_preimage.mp hzb)⟩
  have hgfwd_cd : ∀ a b : M, ContDiffOn ℝ 1 (gfwd a b) (U_set a b) :=
    fun a b ↦ contDiffOn_chart_partialHomeomorphDomain hf N a b
  have hMA_each : ∀ ab : M × M, ∃ M_ab ≥ 1,
      ∀ c ∈ S_set ab.1 ab.2, ‖fderiv ℝ (gfwd ab.1 ab.2) c‖ ≤ M_ab := fun ⟨a, b⟩ ↦ by
    obtain ⟨M₀, hM₀⟩ := (hS_comp a b).exists_bound_of_continuousOn
      (((hgfwd_cd a b).continuousOn_fderiv_of_isOpen (hU_open a b) le_rfl).mono (hSU a b))
    exact ⟨max 1 M₀, le_max_left _ _, fun c hc ↦ (hM₀ c hc).trans (le_max_right _ _)⟩
  choose MA_of hMA_one hMA_le using hMA_each
  have hss_ne : (s ×ˢ s).Nonempty := hs_ne.product hs_ne
  let M_A : ℝ := (s ×ˢ s).sup' hss_ne MA_of
  have hMA1 : 1 ≤ M_A := by
    obtain ⟨ab₀, hab₀⟩ := hss_ne; exact (hMA_one ab₀).trans (Finset.le_sup' MA_of hab₀)
  have hP_uc : ∀ a : M, ∃ δ_a > 0, ∀ x ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r),
      ∀ y ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r), dist x y < δ_a →
        ‖P_chart a x - P_chart a y‖ ≤ 1 / (8 * M_A) := fun a ↦ by
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.uniformContinuousOn_iff.mp
      ((hΛc.inter_right Metric.isClosed_closedBall).uniformContinuousOn_of_continuous (hP_cont a))
      (1 / (8 * M_A)) (by positivity)
    exact ⟨δ, hδ, fun x hx y hy hxy ↦ by rw [← dist_eq_norm]; exact (hδ_le x hx y hy hxy).le⟩
  choose δP_of hδP_pos hδP_le using hP_uc
  let δ_P : ℝ := s.inf' hs_ne δP_of
  have hδ_P0 : 0 < δ_P := (Finset.lt_inf'_iff hs_ne).mpr fun a _ ↦ hδP_pos a
  have hσ_each : ∀ ab : M × M,
      ∃ σ > 0, ∀ c ∈ S_set ab.1 ab.2, Metric.closedBall c σ ⊆ U_set ab.1 ab.2 ∧
        ∀ v₁ ∈ Metric.closedBall (0 : E) σ, ∀ v₂ ∈ Metric.closedBall (0 : E) σ,
          ‖(gfwd ab.1 ab.2 (c + v₁) - gfwd ab.1 ab.2 c - fderiv ℝ (gfwd ab.1 ab.2) c v₁) -
            (gfwd ab.1 ab.2 (c + v₂) - gfwd ab.1 ab.2 c - fderiv ℝ (gfwd ab.1 ab.2) c v₂)‖ ≤
            (1 / (4 * (M_P + 1))) * ‖v₁ - v₂‖ := fun ab ↦
    exists_uniform_fderiv_radius_hyp (hU_open ab.1 ab.2) (hS_comp ab.1 ab.2) (hSU ab.1 ab.2)
      (hgfwd_cd ab.1 ab.2) (by positivity)
  choose σ_of hσ_pos hσ_prop using hσ_each
  let σ_lo : ℝ := (s ×ˢ s).inf' hss_ne σ_of
  have hσ_lo : 0 < σ_lo := (Finset.lt_inf'_iff hss_ne).mpr fun ab _ ↦ hσ_pos ab
  refine ⟨N, hN1, fun {ε_q} hε_q ↦ ?_⟩
  let R : ℝ := min (min σ_lo ρ_min) (ε_q / (2 * K_max))
  have hR0 : 0 < R := lt_min (lt_min hσ_lo hρ_min) (by positivity)
  let δ_q : ℝ := min (min r_min δ_P) (R / (4 * (M_P + 1) * K_max))
  have hδ_q0 : 0 < δ_q := lt_min (lt_min hr_min hδ_P0) (by positivity)
  refine ⟨δ_q, hδ_q0, fun q hq_mem hq_step ↦ ?_⟩
  have hcov_q : ∀ m : ℤ, ∃ a : M, a ∈ s ∧ q m ∈ Metric.ball a (ch a).r := fun m ↦ by
    obtain ⟨a, ha, hball⟩ := mem_iUnion₂.mp (hs_cov (hq_mem m)); exact ⟨a, ha, hball⟩
  let idx : ℤ → M := fun m ↦ (hcov_q m).choose
  have hidx_s : ∀ m : ℤ, idx m ∈ s := fun m ↦ (hcov_q m).choose_spec.1
  have hidx_ball : ∀ m : ℤ, q m ∈ Metric.ball (idx m) (ch (idx m)).r :=
    fun m ↦ (hcov_q m).choose_spec.2
  have hq_cb : ∀ m : ℤ, q m ∈ Metric.closedBall (idx m) (2 * (ch (idx m)).r) := fun m ↦ by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp (hidx_ball m), (ch (idx m)).hr]
  have hq_src : ∀ m : ℤ, q m ∈ (chartAt H (idx m)).source :=
    fun m ↦ (ch (idx m)).mem_source_of_cb2 (hq_cb m)
  have hfq_mem : ∀ m : ℤ, f^[N] (q m) ∈ Λ := fun m ↦ iterate_mem_of_image_eq hΛ_inv (hq_mem m) N
  have hfq_cb : ∀ m : ℤ, f^[N] (q m) ∈ Metric.closedBall (idx (m + 1)) (2 * (ch (idx (m + 1))).r) :=
    fun m ↦ by
      have hd := hq_step (m + 1); rw [add_sub_cancel_right] at hd
      have hr_le : r_min ≤ (ch (idx (m + 1))).r := Finset.inf'_le _ (hidx_s (m + 1))
      have hd_r : dist (f^[N] (q m)) (q (m + 1)) < (ch (idx (m + 1))).r :=
        hd.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans hr_le)
      rw [Metric.mem_closedBall]
      linarith [dist_triangle (f^[N] (q m)) (q (m + 1)) (idx (m + 1)),
        Metric.mem_ball.mp (hidx_ball (m + 1))]
  have hfq_cb_prev : ∀ m : ℤ, f^[N] (q (m - 1)) ∈ Metric.closedBall (idx m) (2 * (ch (idx m)).r) :=
    fun m ↦ by
      have h := hfq_cb (m - 1)
      change f^[N] (q (m - 1)) ∈
        Metric.closedBall (idx (m - 1 + 1)) (2 * (ch (idx (m - 1 + 1))).r) at h
      rwa [sub_add_cancel] at h
  have hfq_src : ∀ m : ℤ, f^[N] (q m) ∈ (chartAt H (idx (m + 1))).source :=
    fun m ↦ (ch (idx (m + 1))).mem_source_of_cb2 (hfq_cb m)
  let c : ℤ → E := fun m ↦ extChartAt I (idx m) (q m)
  have hc_S : ∀ m : ℤ, c m ∈ S_set (idx m) (idx (m + 1)) :=
    fun m ↦ ⟨q m, ⟨⟨hq_mem m, hq_cb m⟩, hfq_cb m⟩, rfl⟩
  have hq_dom : ∀ m : ℤ, q m ∈ partialHomeomorphDomain f N :=
    fun m ↦ subset_partialHomeomorphDomain_of_invariant hΛ_src hΛ_inv N (hq_mem m)
  let A : ℤ → (E ≃L[ℝ] E) := fun m ↦ ContinuousLinearEquiv.equivOfInverse
    (fderiv ℝ (gfwd (idx m) (idx (m + 1))) (c m))
    (fderiv ℝ (gbwd (idx m) (idx (m + 1))) (extChartAt I (idx (m + 1)) (f^[N] (q m))))
    (fun v ↦ DFunLike.congr_fun
      (fderiv_chart_symm_comp_fderiv_chart hs ht hf hfs (hq_dom m) (hq_src m) (hfq_src m)) v)
    (fun w ↦ by
      have hcomp := fderiv_chart_symm_comp_fderiv_chart ht hs hfs hf
        (iterate_mem_partialHomeomorphDomain_symm (hq_dom m)) (hfq_src m)
        (by rw [symm_iterate_iterate_of_mem_partialHomeomorphDomain (hq_dom m)]; exact hq_src m)
      rw [symm_iterate_iterate_of_mem_partialHomeomorphDomain (hq_dom m)] at hcomp
      exact DFunLike.congr_fun hcomp w)
  let P_seq : ℤ → (E →L[ℝ] E) := fun m ↦ P_chart (idx m) (q m)
  let P_tilde : ℤ → (E →L[ℝ] E) := fun m ↦ P_chart (idx m) (f^[N] (q (m - 1)))
  have hK_le : ∀ m : ℤ, (ch (idx m)).K ≤ K_max :=
    fun m ↦ Finset.le_sup' (fun a ↦ (ch a).K) (hidx_s m)
  have hP_le_m : ∀ (a : M), a ∈ s → ∀ {z : M},
      z ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r) → ‖P_chart a z‖ ≤ M_P :=
    fun a ha {z} hz ↦ (hM_le a z hz).trans (Finset.le_sup' M_of ha)
  obtain ⟨ξstar, hξR, hξ_eq⟩ := exists_stepB_fixedPoint A P_seq P_tilde hMA1 hM_P1 hR0
    (fun m ↦ (hMA_le (idx m, idx (m + 1)) (c m) (hc_S m)).trans
      (Finset.le_sup' MA_of (Finset.mem_product.mpr ⟨hidx_s m, hidx_s (m + 1)⟩)))
    (fun m ↦ hP_le_m (idx m) (hidx_s m) ⟨hfq_mem (m - 1), hfq_cb_prev m⟩)
    (fun m v ↦ by
      change ‖fderiv ℝ (gfwd (idx m) (idx (m + 1))) (c m) (P_seq m v)‖ ≤ (1 / 8) * ‖v‖
      rw [fderiv_chart_comp_partialHomeomorphDomain hs ht hf (hq_dom m) (hq_src m) (hfq_src m)]
      set Jm := (trivializationAt E (TangentSpace I) (idx m)).continuousLinearEquivAt ℝ (q m)
        (hq_src m)
      have hJm_P : Jm.symm (P_seq m v) = P (q m) (Jm.symm v) := by
        have hqm' : q m ∈ (trivializationAt E (TangentSpace I) (idx m)).baseSet := hq_src m
        rw [show P_seq m = (Jm : TangentSpace I (q m) →L[ℝ] E).comp
          ((P (q m)).comp (Jm.symm : E →L[ℝ] TangentSpace I (q m))) from
            ContinuousLinearMap.inCoordinates_eq hqm' hqm']
        exact Jm.symm_apply_apply _
      have hPv_norm : ‖P (q m) (Jm.symm v)‖ ≤ K_max * (1 + M_P) * ‖v‖ := by
        rw [← hJm_P]
        have hPm : ‖P_seq m v‖ ≤ (1 + M_P) * ‖v‖ := ((P_seq m).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right
            ((hP_le_m (idx m) (hidx_s m) ⟨hq_mem m, hq_cb m⟩).trans (by linarith)) (norm_nonneg v))
        exact ((chart_triv_symm_norm_le (hq_cb m) (hq_src m) _).trans
          (mul_le_mul (hK_le m) hPm (norm_nonneg _) (by linarith))).trans_eq (by ring)
      rw [hJm_P]
      calc ‖(trivializationAt E (TangentSpace I) (idx (m + 1))).continuousLinearEquivAt ℝ
              (f^[N] (q m)) (hfq_src m) (mfderiv I I (f^[N]) (q m) (P (q m) (Jm.symm v)))‖
          ≤ K_max * ‖mfderiv I I (f^[N]) (q m) (P (q m) (Jm.symm v))‖ :=
            (chart_triv_norm_le (hfq_cb m) (hfq_src m) _).trans
              (mul_le_mul_of_nonneg_right (hK_le (m + 1)) (norm_nonneg _))
        _ ≤ K_max * (C * lam ^ N * (K_max * (1 + M_P) * ‖v‖)) := mul_le_mul_of_nonneg_left
            ((hfwd (q m) (hq_mem m) N _).trans
              (mul_le_mul_of_nonneg_left hPv_norm (by positivity))) (by linarith)
        _ = (B * lam ^ N) * ‖v‖ := by dsimp only [B]; ring
        _ ≤ (1 / 8) * ‖v‖ := mul_le_mul_of_nonneg_right hB_lam (norm_nonneg v))
    (fun m v ↦ by
      let z := f^[N] (q m)
      have hz_dom : z ∈ partialHomeomorphDomain f.symm N :=
        iterate_mem_partialHomeomorphDomain_symm (hq_dom m)
      have hsz_eq : f.symm^[N] z = q m :=
        symm_iterate_iterate_of_mem_partialHomeomorphDomain (hq_dom m)
      have hsz_cb : f.symm^[N] z ∈ Metric.closedBall (idx m) (2 * (ch (idx m)).r) := by
        rw [hsz_eq]; exact hq_cb m
      have hsz_src : f.symm^[N] z ∈ (chartAt H (idx m)).source := by rw [hsz_eq]; exact hq_src m
      change ‖fderiv ℝ (gbwd (idx m) (idx (m + 1))) (extChartAt I (idx (m + 1)) z)
        (v - P_tilde (m + 1) v)‖ ≤ (1 / 8) * ‖v‖
      rw [fderiv_chart_comp_partialHomeomorphDomain ht hs hfs hz_dom (hfq_src m) hsz_src]
      set Jb := (trivializationAt E (TangentSpace I) (idx (m + 1))).continuousLinearEquivAt ℝ
        z (hfq_src m)
      have hPtm : P_tilde (m + 1) = P_chart (idx (m + 1)) z := by
        dsimp only [P_tilde, z]; rw [add_sub_cancel_right]
      have hsub : Jb.symm (v - P_tilde (m + 1) v) = Jb.symm v - P z (Jb.symm v) := by
        have hzb' : z ∈ (trivializationAt E (TangentSpace I) (idx (m + 1))).baseSet := hfq_src m
        rw [map_sub, hPtm, show P_chart (idx (m + 1)) z = (Jb : TangentSpace I z →L[ℝ] E).comp
          ((P z).comp (Jb.symm : E →L[ℝ] TangentSpace I z)) from
            ContinuousLinearMap.inCoordinates_eq hzb' hzb']
        exact congrArg (Jb.symm v - ·) (Jb.symm_apply_apply _)
      have hwnorm : ‖Jb.symm v - P z (Jb.symm v)‖ ≤ K_max * (1 + M_P) * ‖v‖ := by
        rw [← hsub]
        have hPb : ‖P_tilde (m + 1)‖ ≤ M_P := by
          rw [hPtm]; exact hP_le_m (idx (m + 1)) (hidx_s (m + 1)) ⟨hfq_mem m, hfq_cb m⟩
        exact ((chart_triv_symm_norm_le (hfq_cb m) (hfq_src m) _).trans
          (mul_le_mul (hK_le (m + 1)) ((norm_sub_le _ _).trans
            (add_le_add le_rfl (((P_tilde (m + 1)).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right hPb (norm_nonneg v)))))
            (norm_nonneg _) (by linarith))).trans_eq (by ring)
      rw [hsub]
      calc ‖(trivializationAt E (TangentSpace I) (idx m)).continuousLinearEquivAt ℝ
              (f.symm^[N] z) hsz_src (mfderiv I I (f.symm^[N]) z (Jb.symm v - P z (Jb.symm v)))‖
          ≤ K_max * ‖mfderiv I I (f.symm^[N]) z (Jb.symm v - P z (Jb.symm v))‖ :=
            (chart_triv_norm_le hsz_cb hsz_src _).trans
              (mul_le_mul_of_nonneg_right (hK_le m) (norm_nonneg _))
        _ ≤ K_max * (C * lam ^ N * (K_max * (1 + M_P) * ‖v‖)) := mul_le_mul_of_nonneg_left
            ((hbwd z (hfq_mem m) N _).trans
              (mul_le_mul_of_nonneg_left hwnorm (by positivity))) (by linarith)
        _ = (B * lam ^ N) * ‖v‖ := by dsimp only [B]; ring
        _ ≤ (1 / 8) * ‖v‖ := mul_le_mul_of_nonneg_right hB_lam (norm_nonneg v))
    (fun m ↦ hδP_le (idx m) _ ⟨hfq_mem (m - 1), hfq_cb_prev m⟩ _ ⟨hq_mem m, hq_cb m⟩
      ((hq_step m).trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans
        (Finset.inf'_le δP_of (hidx_s m)))))
    c (fun m ↦ gfwd (idx (m - 1)) (idx m))
    (fun m ↦ by
      dsimp only [gfwd, c]
      rw [(extChartAt I (idx (m - 1))).left_inv
          ((extChartAt_source I (idx (m - 1))).symm ▸ hq_src (m - 1)), ← dist_eq_norm]
      have hlip := (ch (idx m)).hlip_φ (f^[N] (q (m - 1))) (hfq_cb_prev m) (q m) (hq_cb m)
      have hKpos : 0 < K_max := by linarith
      have hMP_pos : 0 < M_P + 1 := by linarith
      exact ((hlip.trans (mul_le_mul_of_nonneg_right (hK_le m) dist_nonneg)).trans
        (mul_le_mul_of_nonneg_left ((hq_step m).le.trans (min_le_right _ _)) hKpos.le)).trans_eq
        (by field_simp [hKpos.ne', hMP_pos.ne']))
    (fun m {v₁ v₂} hv₁ hv₂ ↦ by
      have hAm : ∀ v : E, A (m - 1) v = fderiv ℝ (gfwd (idx (m - 1)) (idx m)) (c (m - 1)) v :=
        fun v ↦ by
          change fderiv ℝ (gfwd (idx (m - 1)) (idx (m - 1 + 1))) (c (m - 1)) v = _
          rw [sub_add_cancel]
      rw [hAm v₁, hAm v₂]
      have hRσ : R ≤ σ_of (idx (m - 1), idx m) := ((min_le_left _ _).trans (min_le_left _ _)).trans
        (Finset.inf'_le σ_of (Finset.mem_product.mpr ⟨hidx_s (m - 1), hidx_s m⟩))
      have hc_prev : c (m - 1) ∈ S_set (idx (m - 1)) (idx m) := by
        have h := hc_S (m - 1); change c (m - 1) ∈ S_set (idx (m - 1)) (idx (m - 1 + 1)) at h
        rwa [sub_add_cancel] at h
      exact (hσ_prop (idx (m - 1), idx m) (c (m - 1)) hc_prev).2
        v₁ (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
        v₂ (by rw [Metric.mem_closedBall, dist_zero_right]; linarith))
  let w : ℤ → M := fun m ↦ (extChartAt I (idx m)).symm (c m + ξstar m)
  have hw_U : ∀ m : ℤ, c m + ξstar m ∈ U_set (idx m) (idx (m + 1)) := fun m ↦ by
    have hRσ : R ≤ σ_of (idx m, idx (m + 1)) := ((min_le_left _ _).trans (min_le_left _ _)).trans
      (Finset.inf'_le σ_of (Finset.mem_product.mpr ⟨hidx_s m, hidx_s (m + 1)⟩))
    exact (hσ_prop (idx m, idx (m + 1)) (c m) (hc_S m)).1 (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (ξstar.norm_coe_le_norm m).trans (hξR.trans hRσ))
  refine ⟨w, fun m ↦ ⟨(hw_U m).2.1, ?_, ?_⟩⟩
  · have hstep_m := hξ_eq (m + 1); rw [add_sub_cancel_right] at hstep_m
    dsimp only [w]; rw [hstep_m]
    exact (extChartAt I (idx (m + 1))).left_inv
      ((extChartAt_source I (idx (m + 1))).symm ▸ (hw_U m).2.2)
  · have hRρ : R ≤ (ch (idx m)).ρ :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (Finset.inf'_le _ (hidx_s m))
    have hc_ρ := Metric.mem_ball.mp ((ch (idx m)).hmap_φ (q m) (hq_cb m))
    have hξm : ‖ξstar m‖ ≤ R := (ξstar.norm_coe_le_norm m).trans hξR
    have hc_cb3 : c m ∈ Metric.closedBall (extChartAt I (idx m) (idx m)) (3 * (ch (idx m)).ρ) := by
      rw [Metric.mem_closedBall]; linarith [(ch (idx m)).hρ]
    have hcξ_cb3 :
        c m + ξstar m ∈ Metric.closedBall (extChartAt I (idx m) (idx m)) (3 * (ch (idx m)).ρ) := by
      rw [Metric.mem_closedBall]
      have hd : dist (c m + ξstar m) (c m) = ‖ξstar m‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      linarith [dist_triangle (c m + ξstar m) (c m) (extChartAt I (idx m) (idx m))]
    have hqm_inv : (extChartAt I (idx m)).symm (c m) = q m :=
      (extChartAt I (idx m)).left_inv ((extChartAt_source I (idx m)).symm ▸ hq_src m)
    have hlip := (ch (idx m)).hlip_symm (c m + ξstar m) hcξ_cb3 (c m) hc_cb3
    rw [hqm_inv, dist_eq_norm, add_sub_cancel_left] at hlip
    have hKpos : 0 < K_max := by linarith
    calc dist (w m) (q m)
        ≤ K_max * (ε_q / (2 * K_max)) :=
            ((hlip.trans (mul_le_mul_of_nonneg_right (hK_le m) (norm_nonneg _))).trans
              (mul_le_mul_of_nonneg_left hξm hKpos.le)).trans
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hKpos.le)
      _ = ε_q / 2 := by field_simp [hKpos.ne']
      _ < ε_q := half_lt_self hε_q

end HighIterateShadowing

end Dynamics
