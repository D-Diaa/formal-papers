/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.BouschMane
public import PaperLib.Dynamics.Hyperbolic.AnosovDiffeo
public import PaperLib.Dynamics.Hyperbolic.NonautonomousGreen
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Local Product Structure and Snowflake Rectifiability for Anosov Diffeomorphisms

This module proves the exponentially-decaying single-jump bi-infinite shadowing theorem (local
product structure) for Anosov diffeomorphisms on compact $C^1$ boundaryless Riemannian manifolds
using the weighted nonautonomous Green's operator engine
`PaperLib.Dynamics.Hyperbolic.NonautonomousGreen`, deduces Bousch's $L$-rectifiability
of $(f^{-m}, f^m)$ on the $\alpha$-snowflake metric $d^\alpha$, and derives the
Mañé--Conze--Guivarc'h--Bousch property (**MCGBP**) via `PaperLib.Dynamics.Ergodic.BouschMane`.

## Main declarations

* `Dynamics.exists_localProduct_of_isAnosovDiffeoWith`,
  `Dynamics.exists_localProduct_of_isAnosovDiffeo`: exponentially-decaying single-jump bi-infinite
  shadowing (local product structure) for Anosov diffeomorphisms.
* `Dynamics.exists_isRectifiableWith_snowflake_of_isAnosovDiffeoWith`,
  `Dynamics.exists_isRectifiableWith_snowflake_of_isAnosovDiffeo`: $L$-rectifiability of
  $(f^{-m}, f^m)$ on `Snowflake α M`.
* `Dynamics.exists_coboundary_holder_sub_minErgodicAvg_of_isAnosovDiffeo`,
  `Dynamics.exists_mcgbp_of_isAnosovDiffeo`: Hölder Mañé coboundary lemma and **MCGBP** for Anosov
  diffeomorphisms.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped BoundedContinuousFunction Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_uniform_fderiv_radius {U S : Set E} {g : E → E}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hg : ContDiffOn ℝ 1 g U) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, ∀ c ∈ S, Metric.closedBall c σ ⊆ U ∧
      ∀ v₁ ∈ Metric.closedBall (0 : E) σ, ∀ v₂ ∈ Metric.closedBall (0 : E) σ,
        ‖(g (c + v₁) - g c - fderiv ℝ g c v₁) - (g (c + v₂) - g c - fderiv ℝ g c v₂)‖ ≤
          ε * ‖v₁ - v₂‖ := by
  classical
  have hcont : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have hloc : ∀ u ∈ S, ∃ σ > 0, Metric.closedBall u (2 * σ) ⊆ U ∧
      ∀ w ∈ Metric.closedBall u (2 * σ), ‖fderiv ℝ g w - fderiv ℝ g u‖ ≤ ε / 2 := fun u hu ↦ by
    obtain ⟨σ₁, hσ₁, hU₁⟩ := Metric.isOpen_iff.mp hU u (hSU hu)
    obtain ⟨σ₂, hσ₂, hε₂⟩ := Metric.continuousAt_iff.mp
      ((hcont u (hSU hu)).continuousAt (hU.mem_nhds (hSU hu))) (ε / 2) (by positivity)
    let σ : ℝ := min σ₁ σ₂ / 3
    refine ⟨σ, by positivity, fun w hw ↦ hU₁ ?_, fun w hw ↦ ?_⟩
    · rw [Metric.mem_closedBall] at hw; rw [Metric.mem_ball]; dsimp only [σ] at hw
      linarith [div_le_div_of_nonneg_right (min_le_left σ₁ σ₂) (by norm_num : (0 : ℝ) ≤ 3)]
    · rw [← dist_eq_norm]; rw [Metric.mem_closedBall] at hw; dsimp only [σ] at hw
      exact (hε₂ (by
        linarith [div_le_div_of_nonneg_right (min_le_right σ₁ σ₂) (by norm_num : (0 : ℝ) ≤ 3)])).le
  choose σ_of hσ_pos hσ_U hσ_lip using hloc
  obtain ⟨t, ht_sub, ht_cov⟩ := hS.elim_nhds_subcover
    (fun u ↦ if hu : u ∈ S then Metric.ball u (σ_of u hu) else univ) fun u hu ↦ by
      simp only [hu, ↓reduceDIte]; exact Metric.ball_mem_nhds u (hσ_pos u hu)
  let σ : ℝ := if hne : t.Nonempty then
    t.inf' hne (fun u ↦ if hu : u ∈ S then σ_of u hu else 1) else 1
  have hσ0 : 0 < σ := by
    dsimp only [σ]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro u hu
      simp only [ht_sub u hu, ↓reduceDIte]; exact hσ_pos u (ht_sub u hu)
    · exact zero_lt_one
  refine ⟨σ, hσ0, fun c hc ↦ ?_⟩
  obtain ⟨u, hut, hcu⟩ := mem_iUnion₂.mp (ht_cov hc)
  have huS : u ∈ S := ht_sub u hut
  simp only [huS, ↓reduceDIte] at hcu
  have hσ_le : σ ≤ σ_of u huS := by
    have hne : t.Nonempty := ⟨u, hut⟩
    simp only [σ, hne, ↓reduceDIte]
    exact (Finset.inf'_le (f := fun x ↦ if hx : x ∈ S then σ_of x hx else 1) hut).trans_eq
      (by simp only [huS, ↓reduceDIte])
  have hcb_sub : Metric.closedBall c σ ⊆ Metric.closedBall u (2 * σ_of u huS) := fun w hw ↦ by
    rw [Metric.mem_closedBall] at hw ⊢; rw [Metric.mem_ball] at hcu; linarith [dist_triangle w c u]
  have hc_sub : Metric.closedBall c σ ⊆ U := hcb_sub.trans (hσ_U u huS)
  refine ⟨hc_sub, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  let hfun : E → E := fun w ↦ g w - fderiv ℝ g c w
  have hdiff : ∀ w ∈ Metric.closedBall c σ, DifferentiableAt ℝ hfun w := fun w hw ↦
    ((hg.differentiableOn one_ne_zero w (hc_sub hw)).differentiableAt
      (hU.mem_nhds (hc_sub hw))).sub (fderiv ℝ g c).differentiableAt
  have hfd_bound : ∀ w ∈ Metric.closedBall c σ, ‖fderiv ℝ hfun w‖ ≤ ε := fun w hw ↦ by
    have hgw := (hg.differentiableOn one_ne_zero w (hc_sub hw)).differentiableAt
      (hU.mem_nhds (hc_sub hw))
    have hsub : fderiv ℝ hfun w = fderiv ℝ g w - fderiv ℝ g c :=
      (hgw.hasFDerivAt.sub (fderiv ℝ g c).hasFDerivAt).fderiv
    rw [hsub]
    calc ‖fderiv ℝ g w - fderiv ℝ g c‖
        = ‖(fderiv ℝ g w - fderiv ℝ g u) - (fderiv ℝ g c - fderiv ℝ g u)‖ := by abel_nf
      _ ≤ ‖fderiv ℝ g w - fderiv ℝ g u‖ + ‖fderiv ℝ g c - fderiv ℝ g u‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hσ_lip u huS w (hcb_sub hw))
          (hσ_lip u huS c (hcb_sub (Metric.mem_closedBall_self hσ0.le)))
      _ = ε := add_halves ε
  have hmvt := (convex_closedBall c σ).norm_image_sub_le_of_norm_fderiv_le hdiff hfd_bound
    (x := c + v₂) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv₂)
    (y := c + v₁) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv₁)
  have heq : hfun (c + v₁) - hfun (c + v₂) =
      (g (c + v₁) - g c - fderiv ℝ g c v₁) - (g (c + v₂) - g c - fderiv ℝ g c v₂) := by
    simp only [hfun, map_add]; abel
  rwa [heq, show (c + v₁) - (c + v₂) = v₁ - v₂ by abel] at hmvt

end

section ChartHelpers

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private structure GoodChart (z : M) where
  r : ℝ
  ρ : ℝ
  K : ℝ
  hr : 0 < r
  hρ : 0 < ρ
  hK : 1 ≤ K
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

private lemma extChartAt_dist_le_of_ball [IsRiemannianManifold I M]
    {z : M} {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (hsrc : Metric.ball z (7 * r) ⊆ (chartAt H z).source)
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
      calc edist p (γ t) = Manifold.riemannianEDist I p (γ t) := IsRiemannianManifold.out p (γ t)
        _ ≤ Manifold.pathELength I γ 0 t :=
            Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl ht.1
        _ ≤ Manifold.pathELength I γ 0 1 := Manifold.pathELength_mono le_rfl ht.2
        _ < ENNReal.ofReal (dist p q + ε) := hlen
    have hdp : dist p (γ t) < dist p q + ε :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by rwa [edist_dist] at hed)
    rw [Metric.mem_ball, dist_comm]
    have hzp : dist z p ≤ 2 * r := by rwa [dist_comm]
    have hpq_le : dist p q ≤ 4 * r := by
      have : dist z q ≤ 2 * r := by rwa [dist_comm]
      linarith [dist_triangle p z q, Metric.mem_closedBall.mp hp]
    linarith [dist_triangle z p (γ t), min_le_right (δ / K) r]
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

private noncomputable def goodChartAt [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] (z : M) : GoodChart (I := I) z :=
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
      fun p hp q hq ↦ extChartAt_dist_le_of_ball hr (le_max_left _ _)
        (fun x hx ↦ (hR₁_prop x (h7r (Metric.ball_subset_closedBall hx))).1)
        (fun x hx ↦ (hR₁_prop x (h7r (Metric.ball_subset_closedBall hx))).2.1.le.trans hC₁K)
        hp hq,
      fun u hu ↦ hρ₂_tgt (h3ρ₂ hu),
      fun u hu v hv ↦ (hlip_symm.dist_le_mul u (h3ρ₁ hu) v (h3ρ₁ hv)).trans
        (mul_le_mul_of_nonneg_right hC₃K dist_nonneg),
      fun p hp ↦ by
        rw [Metric.mem_closedBall] at hp; rw [Metric.mem_ball]; dsimp only [r] at hp
        exact hR₂_map (by linarith [min_le_right (R₁ / 8) (R₂ / 3)])⟩⟩

end ChartHelpers

section LocalProductHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma contMDiff_iterate {f : M → M} (hf : ContMDiff I I 1 f) (n : ℕ) :
    ContMDiff I I 1 (f^[n]) := by
  induction n with
  | zero => exact contMDiff_id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hf

private lemma mfderiv_iterate_add {f : M → M} (hf : ContMDiff I I 1 f) (m n : ℕ) (x : M) :
    mfderiv I I (f^[m + n]) x =
      (mfderiv I I (f^[m]) (f^[n] x)).comp (mfderiv I I (f^[n]) x) := by
  rw [Function.iterate_add]
  exact mfderiv_comp x ((contMDiff_iterate hf m _).mdifferentiableAt one_ne_zero)
    ((contMDiff_iterate hf n _).mdifferentiableAt one_ne_zero)

private lemma mfderiv_symm_iterate_comp_mfderiv_iterate {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (n : ℕ) (x : M) :
    (mfderiv I I (f.symm^[n]) (f^[n] x)).comp (mfderiv I I (f^[n]) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [← mfderiv_comp x ((contMDiff_iterate hfs n _).mdifferentiableAt one_ne_zero)
    ((contMDiff_iterate hf n _).mdifferentiableAt one_ne_zero)]
  have hcomp : (f.symm^[n] : M → M) ∘ (f^[n]) = id :=
    funext (Function.LeftInverse.iterate f.symm_apply_apply n)
  rw [hcomp, mfderiv_id]

private lemma mfderiv_symm_comp_mfderiv {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x : M) :
    (mfderiv I I f.symm (f x)).comp (mfderiv I I f x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [← mfderiv_comp x ((hfs (f x)).mdifferentiableAt one_ne_zero)
    ((hf x).mdifferentiableAt one_ne_zero)]
  have hcomp : (f.symm : M → M) ∘ f = id := funext f.symm_apply_apply
  rw [hcomp, mfderiv_id]

private lemma mfderiv_comp_mfderiv_symm {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x : M) :
    (mfderiv I I f (f.symm x)).comp (mfderiv I I f.symm x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  mfderiv_symm_comp_mfderiv (f := f.symm) hfs hf x

section
variable [IsManifold I 1 M]

private lemma trivEquiv_congr {a y₁ y₂ : M} (hy : y₁ = y₂)
    (h1 : y₁ ∈ (chartAt H a).source) (h2 : y₂ ∈ (chartAt H a).source)
    (u₁ : TangentSpace I y₁) (u₂ : TangentSpace I y₂)
    (hu : ∀ h : y₁ = y₂, Eq.ndrec u₁ h = u₂) :
    (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ y₁ h1 u₁ =
      (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ y₂ h2 u₂ := by
  subst hy; exact congrArg _ (hu rfl)

private lemma trivEquiv_heq_congr {a y₁ y₂ : M} (hy : y₁ = y₂)
    (h1 : y₁ ∈ (chartAt H a).source) (h2 : y₂ ∈ (chartAt H a).source)
    (u₁ : TangentSpace I y₁) (u₂ : TangentSpace I y₂) (hu : HEq u₁ u₂) :
    (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ y₁ h1 u₁ =
      (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ y₂ h2 u₂ := by
  subst hy; rw [eq_of_heq hu]

private lemma cocycleFwd_iterate_eq {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    {A : ℤ → (E ≃L[ℝ] E)} {m : ℤ} {k : ℕ} {z : M} {a : ℕ → M}
    (hz_src : ∀ j ≤ k, f^[j] z ∈ (chartAt H (a j)).source)
    (hA : ∀ j (hj : j < k) (v : E),
      A (m + j) v =
        (trivializationAt E (TangentSpace I) (a (j + 1))).continuousLinearEquivAt ℝ
          (f (f^[j] z))
          (by change f (f^[j] z) ∈ (chartAt H (a (j + 1))).source
              rw [← Function.iterate_succ_apply' f j z]; exact hz_src (j + 1) hj)
          (mfderiv I I f (f^[j] z)
            (((trivializationAt E (TangentSpace I) (a j)).continuousLinearEquivAt ℝ
              (f^[j] z) (hz_src j hj.le)).symm v))) (v : E) :
    cocycleFwd A m k v =
      (trivializationAt E (TangentSpace I) (a k)).continuousLinearEquivAt ℝ
        (f^[k] z) (hz_src k le_rfl)
        (mfderiv I I (f^[k]) z
          (((trivializationAt E (TangentSpace I) (a 0)).continuousLinearEquivAt ℝ
            z (hz_src 0 (Nat.zero_le k))).symm v)) := by
  induction k with
  | zero =>
    rw [cocycleFwd_zero, ContinuousLinearEquiv.refl_apply]
    have h0 : mfderiv I I (f^[0]) z = ContinuousLinearMap.id ℝ (TangentSpace I z) := by
      simp only [Function.iterate_zero]; exact mfderiv_id
    have hz0 : f^[0] z = z := rfl
    refine ((trivEquiv_congr hz0 (hz_src 0 le_rfl) (hz_src 0 (Nat.zero_le 0)) _
      (((trivializationAt E (TangentSpace I) (a 0)).continuousLinearEquivAt ℝ z
        (hz_src 0 (Nat.zero_le 0))).symm v)
      fun _ ↦ by simp only [h0]; rfl).trans
      (ContinuousLinearEquiv.apply_symm_apply _ v)).symm
  | succ k ih =>
    rw [cocycleFwd_succ, ih (fun j hj ↦ hz_src j (by omega)) (fun j hj ↦ hA j (by omega)),
      hA k (Nat.lt_succ_self k), ContinuousLinearEquiv.symm_apply_apply]
    set v₀ : TangentSpace I z :=
      ((trivializationAt E (TangentSpace I) (a 0)).continuousLinearEquivAt ℝ
        z (hz_src 0 (Nat.zero_le _))).symm v
    have hcomp := DFunLike.congr_fun (mfderiv_iterate_add hf 1 k z) v₀
    change mfderiv I I (f^[1 + k]) z v₀ = mfderiv I I (f^[1]) (f^[k] z) (mfderiv I I (f^[k]) z v₀)
      at hcomp
    rw [Function.iterate_one, show (1 : ℕ) + k = k + 1 by omega] at hcomp; rw [hcomp]
    have hstep : f (f^[k] z) = f^[k + 1] z := (Function.iterate_succ_apply' f k z).symm
    exact trivEquiv_heq_congr hstep _ _ _ _ HEq.rfl

private lemma cocycleFwd_iterate_symm_eq {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm)
    {A : ℤ → (E ≃L[ℝ] E)} {m : ℤ} {k : ℕ} {w : M} {a : ℕ → M}
    (hw_src : ∀ j ≤ k, f^[j] (f.symm^[k] w) ∈ (chartAt H (a j)).source)
    (hA : ∀ j (hj : j < k) (v : E),
      A (m + j) v =
        (trivializationAt E (TangentSpace I) (a (j + 1))).continuousLinearEquivAt ℝ
          (f (f^[j] (f.symm^[k] w)))
          (by change f (f^[j] (f.symm^[k] w)) ∈ (chartAt H (a (j + 1))).source
              rw [← Function.iterate_succ_apply' f j (f.symm^[k] w)]
              exact hw_src (j + 1) hj)
          (mfderiv I I f (f^[j] (f.symm^[k] w))
            (((trivializationAt E (TangentSpace I) (a j)).continuousLinearEquivAt ℝ
              (f^[j] (f.symm^[k] w)) (hw_src j hj.le)).symm v)))
    (hw_end : w ∈ (chartAt H (a k)).source) (v : E) :
    (cocycleFwd A m k).symm v =
      (trivializationAt E (TangentSpace I) (a 0)).continuousLinearEquivAt ℝ
        (f.symm^[k] w) (hw_src 0 (Nat.zero_le k))
        (mfderiv I I (f.symm^[k]) w
          (((trivializationAt E (TangentSpace I) (a k)).continuousLinearEquivAt ℝ
            w hw_end).symm v)) := by
  apply (cocycleFwd A m k).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, cocycleFwd_iterate_eq hf hw_src hA,
    ContinuousLinearEquiv.symm_apply_apply]
  have hinv := DFunLike.congr_fun
    (mfderiv_symm_iterate_comp_mfderiv_iterate (f := f.symm) hfs hf k w)
    (((trivializationAt E (TangentSpace I) (a k)).continuousLinearEquivAt ℝ
      w hw_end).symm v)
  change mfderiv I I (f^[k]) (f.symm^[k] w) (mfderiv I I (f.symm^[k]) w _) = _ at hinv
  have hfk : f^[k] (f.symm^[k] w) = w := Function.RightInverse.iterate f.apply_symm_apply k w
  rw [hinv]
  exact ((trivEquiv_heq_congr hfk (hw_src k le_rfl) hw_end _ _ HEq.rfl).trans
    (ContinuousLinearEquiv.apply_symm_apply _ v)).symm

private lemma fderiv_chart_comp_eq [I.Boundaryless] {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    {a b z : M} (ha : z ∈ (chartAt H a).source) (hb : f z ∈ (chartAt H b).source) (v : E) :
    fderiv ℝ (fun u ↦ extChartAt I b (f ((extChartAt I a).symm u))) (extChartAt I a z) v =
      (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f z) hb
        (mfderiv I I f z
          (((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha).symm v)) := by
  have hfd := ((hf z).mdifferentiableAt one_ne_zero).hasMFDerivAt.hasFDerivWithinAt_of_mem_source
    ha hb
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hfd
  have h1 := DFunLike.congr_fun hfd.fderiv v
  have ha' : z ∈ (trivializationAt E (TangentSpace I) a).baseSet := ha
  have hb' : f z ∈ (trivializationAt E (TangentSpace I) b).baseSet := hb
  have hsymm_triv : mfderivWithin 𝓘(ℝ, E) I (extChartAt I a).symm univ (extChartAt I a z) v =
      ((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha').symm v := by
    have hs := DFunLike.congr_fun (TangentBundle.symmL_trivializationAt (I := I) ha) v
    rw [ModelWithCorners.range_eq_univ] at hs
    have h2 := congrFun (Trivialization.symm_continuousLinearEquivAt_eq
      (e := trivializationAt E (TangentSpace I) a) (R := ℝ) ha') v
    exact hs.symm.trans h2.symm
  have hφ_triv : ∀ w : TangentSpace I (f z), mfderiv I 𝓘(ℝ, E) (extChartAt I b) (f z) w =
      (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f z) hb' w :=
    fun w ↦ by
      have hp := DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt
        (I := I) hb) w
      have h2 := congrFun (Trivialization.coe_continuousLinearEquivAt_eq
        (e := trivializationAt E (TangentSpace I) b) (R := ℝ) hb') w
      exact hp.symm.trans h2.symm
  change fderiv ℝ (extChartAt I b ∘ f ∘ (extChartAt I a).symm) (extChartAt I a z) v = _
  rw [h1]
  change mfderiv I 𝓘(ℝ, E) (extChartAt I b) (f z)
    (mfderiv I I f z (mfderivWithin 𝓘(ℝ, E) I (extChartAt I a).symm univ (extChartAt I a z) v)) = _
  rw [hsymm_triv, hφ_triv]

private lemma triv_mfderiv_symm_congr {f : M → M} {a₁ a₂ b₁ b₂ : M}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {z₁ z₂ : M} (hz : z₁ = z₂)
    (hs1 : z₁ ∈ (chartAt H a₁).source) (hs2 : z₂ ∈ (chartAt H a₂).source)
    (hf1 : f z₁ ∈ (chartAt H b₁).source) (hf2 : f z₂ ∈ (chartAt H b₂).source) (v : E) :
    (trivializationAt E (TangentSpace I) b₁).continuousLinearEquivAt ℝ (f z₁) hf1
      (mfderiv I I f z₁ (((trivializationAt E (TangentSpace I) a₁).continuousLinearEquivAt ℝ
        z₁ hs1).symm v)) =
    (trivializationAt E (TangentSpace I) b₂).continuousLinearEquivAt ℝ (f z₂) hf2
      (mfderiv I I f z₂ (((trivializationAt E (TangentSpace I) a₂).continuousLinearEquivAt ℝ
        z₂ hs2).symm v)) := by
  subst ha; subst hb; subst hz; rfl

private noncomputable def orbitChartCocycle {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x y : M) (idx : ℤ → M)
    (hp_src : ∀ k, (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      (chartAt H (idx k)).source)
    (hfp_src : ∀ k, f (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      (chartAt H (idx (k + 1))).source) (k : ℤ) : E ≃L[ℝ] E :=
  let p : ℤ → M := fun k ↦ if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y
  let J : ∀ (a z : M), z ∈ (chartAt H a).source → (TangentSpace I z ≃L[ℝ] E) := fun a z hz ↦
    (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z hz
  let Df_equiv : ∀ z : M, TangentSpace I z ≃L[ℝ] TangentSpace I (f z) := fun z ↦
    ContinuousLinearEquiv.equivOfInverse (mfderiv I I f z) (mfderiv I I f.symm (f z))
      (fun v ↦ DFunLike.congr_fun (mfderiv_symm_comp_mfderiv hf hfs z) v)
      (fun w ↦ by
        have h2 := DFunLike.congr_fun (mfderiv_comp_mfderiv_symm hf hfs (f z)) w
        change mfderiv I I f (f.symm (f z)) (mfderiv I I f.symm (f z) w) = w at h2
        rwa [f.symm_apply_apply] at h2)
  ((J (idx k) (p k) (hp_src k)).symm.trans (Df_equiv (p k))).trans
    (J (idx (k + 1)) (f (p k)) (hfp_src k))

private lemma orbitChartCocycle_eq_fderiv [I.Boundaryless] {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x y : M) (idx : ℤ → M)
    (hp_src : ∀ k, (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      (chartAt H (idx k)).source)
    (hfp_src : ∀ k, f (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      (chartAt H (idx (k + 1))).source) (k : ℤ) :
    (orbitChartCocycle hf hfs x y idx hp_src hfp_src k : E →L[ℝ] E) =
      fderiv ℝ (fun u ↦ extChartAt I (idx (k + 1)) (f ((extChartAt I (idx k)).symm u)))
        (extChartAt I (idx k) (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y)) :=
  ContinuousLinearMap.ext fun v ↦
    (fderiv_chart_comp_eq hf (hp_src k) (hfp_src k) v).symm

private lemma orbitChartCocycle_apply {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x y : M) (idx : ℤ → M)
    (hp_src : ∀ k, (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      (chartAt H (idx k)).source)
    (hfp_src : ∀ k, f (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      (chartAt H (idx (k + 1))).source) (k : ℤ) (v : E) :
    orbitChartCocycle hf hfs x y idx hp_src hfp_src k v =
      (trivializationAt E (TangentSpace I) (idx (k + 1))).continuousLinearEquivAt ℝ
        (f (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y)) (hfp_src k)
        (mfderiv I I f (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y)
          (((trivializationAt E (TangentSpace I) (idx k)).continuousLinearEquivAt ℝ
            (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) (hp_src k)).symm v)) := rfl

section
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma chart_norm_fwd_bound {f : M ≃ₜ M} {C lam K_max M_P : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hlam0 : 0 ≤ lam) (hK : 0 ≤ K_max)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hfwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    {a b z : M} (ha : z ∈ (chartAt H a).source) (hb : f^[k] z ∈ (chartAt H b).source)
    (hJa_symm : ∀ v : E,
      ‖((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt
        ℝ z ha).symm v‖ ≤ K_max * ‖v‖)
    (hJb : ∀ w : TangentSpace I (f^[k] z),
      ‖(trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f^[k] z)
        hb w‖ ≤ K_max * ‖w‖)
    (hPa : ‖ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      a z a z (P z)‖ ≤ M_P) (v : E) :
    ‖(trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f^[k] z) hb
      (mfderiv I I (f^[k]) z
        (((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha).symm
          (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            a z a z (P z) v)))‖ ≤
      C * K_max ^ 2 * (1 + M_P) * lam ^ k * ‖v‖ := by
  set Ja := (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha
  set Pz := ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) a z a z (P z)
  have ha' : z ∈ (trivializationAt E (TangentSpace I) a).baseSet := ha
  have hPz : Ja.symm (Pz v) = P z (Ja.symm v) := by
    rw [show Pz = (Ja : TangentSpace I z →L[ℝ] E).comp
      ((P z).comp (Ja.symm : E →L[ℝ] TangentSpace I z)) from
        ContinuousLinearMap.inCoordinates_eq ha' ha']
    exact ContinuousLinearEquiv.symm_apply_apply Ja _
  have hPv : ‖P z (Ja.symm v)‖ ≤ K_max * M_P * ‖v‖ := by
    rw [← hPz]
    exact ((hJa_symm _).trans (mul_le_mul_of_nonneg_left
      ((Pz.le_opNorm v).trans (mul_le_mul_of_nonneg_right hPa (norm_nonneg v))) hK)).trans_eq
      (by ring)
  rw [hPz]
  have h0 : 0 ≤ C * K_max ^ 2 * lam ^ k * ‖v‖ := by positivity
  have h1 : ‖(trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ
      (f^[k] z) hb (mfderiv I I (f^[k]) z (P z (Ja.symm v)))‖ ≤
      K_max * (C * lam ^ k * (K_max * M_P * ‖v‖)) :=
    (hJb _).trans <| mul_le_mul_of_nonneg_left
      ((hfwd z k _).trans (mul_le_mul_of_nonneg_left hPv (by positivity))) hK
  nlinarith

private lemma chart_norm_bwd_bound {f : M ≃ₜ M} {C lam K_max M_P : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hlam0 : 0 ≤ lam) (hK : 0 ≤ K_max)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hbwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    {a b z : M} (hb : z ∈ (chartAt H b).source) (ha : f.symm^[k] z ∈ (chartAt H a).source)
    (hJb_symm : ∀ v : E,
      ‖((trivializationAt E (TangentSpace I) b).continuousLinearEquivAt
        ℝ z hb).symm v‖ ≤ K_max * ‖v‖)
    (hJa : ∀ w : TangentSpace I (f.symm^[k] z),
      ‖(trivializationAt E (TangentSpace I) a).continuousLinearEquivAt
        ℝ (f.symm^[k] z) ha w‖ ≤ K_max * ‖w‖)
    (hPb : ‖ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      b z b z (P z)‖ ≤ M_P) (v : E) :
    ‖(trivializationAt E (TangentSpace I) a).continuousLinearEquivAt
        ℝ (f.symm^[k] z) ha
      (mfderiv I I (f.symm^[k]) z
        (((trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ z hb).symm
          (v - ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            b z b z (P z) v)))‖ ≤
      C * K_max ^ 2 * (1 + M_P) * lam ^ k * ‖v‖ := by
  set Jb := (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ z hb
  set Pz := ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) b z b z (P z)
  have hb' : z ∈ (trivializationAt E (TangentSpace I) b).baseSet := hb
  have hsub : Jb.symm (v - Pz v) = Jb.symm v - P z (Jb.symm v) := by
    rw [map_sub, show Pz = (Jb : TangentSpace I z →L[ℝ] E).comp
      ((P z).comp (Jb.symm : E →L[ℝ] TangentSpace I z)) from
        ContinuousLinearMap.inCoordinates_eq hb' hb']
    exact congrArg (Jb.symm v - ·) (ContinuousLinearEquiv.symm_apply_apply Jb _)
  have hwnorm : ‖Jb.symm v - P z (Jb.symm v)‖ ≤ K_max * (1 + M_P) * ‖v‖ := by
    rw [← hsub]
    exact ((hJb_symm _).trans <| mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans <|
      add_le_add le_rfl ((Pz.le_opNorm v).trans (mul_le_mul_of_nonneg_right hPb (norm_nonneg v))))
      hK).trans_eq (by ring)
  rw [hsub]
  exact ((hJa _).trans <| mul_le_mul_of_nonneg_left
    ((hbwd z k _).trans (mul_le_mul_of_nonneg_left hwnorm (by positivity))) hK).trans_eq (by ring)

end

end

end LocalProductHelpers

section LocalProduct

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private structure AnosovAtlas (f : M ≃ₜ M)
    (P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (C lam μ : ℝ) where
  s : Finset M
  ch : ∀ z : M, GoodChart (I := I) z
  hs_ne : s.Nonempty
  hs_cov : (univ : Set M) ⊆ ⋃ a ∈ s, Metric.ball a (ch a).r
  r_min : ℝ
  ρ_min : ℝ
  K_max : ℝ
  M_P : ℝ
  δ_P : ℝ
  σ_min : ℝ
  hr_min : 0 < r_min
  hρ_min : 0 < ρ_min
  hK_max : 1 ≤ K_max
  hM_P1 : 1 ≤ M_P
  hδ_P0 : 0 < δ_P
  hσ_min : 0 < σ_min
  hr_le : ∀ a ∈ s, r_min ≤ (ch a).r
  hρ_le : ∀ a ∈ s, ρ_min ≤ (ch a).ρ
  hK_le : ∀ a ∈ s, (ch a).K ≤ K_max
  hP_le : ∀ a ∈ s, ∀ z ∈ Metric.closedBall a (2 * (ch a).r),
    ‖ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) a z a z (P z)‖ ≤ M_P
  hP_unif : ∀ a ∈ s, ∀ x ∈ Metric.closedBall a (2 * (ch a).r),
    ∀ y ∈ Metric.closedBall a (2 * (ch a).r), dist x y < δ_P →
      ‖ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) a x a x (P x) -
       ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) a y a y (P y)‖ ≤
        1 / 2
  hσ_prop : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ Metric.closedBall (extChartAt I a a) (2 * (ch a).ρ) ∩
      ((extChartAt I a).symm ⁻¹' (f ⁻¹' Metric.closedBall b (2 * (ch b).r))),
    Metric.closedBall c σ_min ⊆
      (extChartAt I a).target ∩ ((extChartAt I a).symm ⁻¹' (f ⁻¹' (chartAt H b).source)) ∧
    ∀ v₁ ∈ Metric.closedBall (0 : E) σ_min, ∀ v₂ ∈ Metric.closedBall (0 : E) σ_min,
      ‖(extChartAt I b (f ((extChartAt I a).symm (c + v₁))) -
          extChartAt I b (f ((extChartAt I a).symm c)) -
          fderiv ℝ (fun u ↦ extChartAt I b (f ((extChartAt I a).symm u))) c v₁) -
        (extChartAt I b (f ((extChartAt I a).symm (c + v₂))) -
          extChartAt I b (f ((extChartAt I a).symm c)) -
          fderiv ℝ (fun u ↦ extChartAt I b (f ((extChartAt I a).symm u))) c v₂)‖ ≤
        (μ / (2 * ((C * K_max ^ 2 * (1 + M_P)) *
          (4 * (C * K_max ^ 2 * (1 + M_P)) / (1 - lam) + 1 / (1 - lam / μ) +
            1 / (1 - lam))))) * ‖v₁ - v₂‖

private lemma atlas_J_symm_norm_le {f : M ≃ₜ M} {C lam μ : ℝ}
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (atl : AnosovAtlas (I := I) f P C lam μ) {a z : M} (ha : a ∈ atl.s)
    (hz : z ∈ Metric.closedBall a (2 * (atl.ch a).r)) (hzs : z ∈ (chartAt H a).source)
    (v : E) :
    ‖((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z hzs).symm v‖ ≤
      atl.K_max * ‖v‖ := by
  have hcoe := congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ)
    (trivializationAt E (TangentSpace I) a) (by exact hzs)) v
  have hK := ((atl.ch a).hsymmL z (by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hz, (atl.ch a).hr])).trans
    (atl.hK_le a ha)
  rw [hcoe]
  exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg v))

private lemma atlas_J_norm_le {f : M ≃ₜ M} {C lam μ : ℝ}
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (atl : AnosovAtlas (I := I) f P C lam μ) {a z : M} (ha : a ∈ atl.s)
    (hz : z ∈ Metric.closedBall a (2 * (atl.ch a).r)) (hzs : z ∈ (chartAt H a).source)
    (v : TangentSpace I z) :
    ‖(trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z hzs v‖ ≤
      atl.K_max * ‖v‖ := by
  have hcoe := congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
    (trivializationAt E (TangentSpace I) a) (by exact hzs)) v
  have hK := ((atl.ch a).htriv z (by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hz, (atl.ch a).hr])).trans
    (atl.hK_le a ha)
  rw [hcoe]
  exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg v))

private lemma exists_chart_orbit_cover {f : M ≃ₜ M} {C lam μ : ℝ}
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (atl : AnosovAtlas (I := I) f P C lam μ)
    (x y : M) (hxy : dist x y < min atl.r_min atl.δ_P) :
    let p : ℤ → M := fun k ↦ if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y
    ∃ (idx : ℤ → M), (∀ k, idx k ∈ atl.s) ∧
      (∀ k, p k ∈ Metric.closedBall (idx k) (2 * (atl.ch (idx k)).r)) ∧
      (∀ k, p k ∈ (chartAt H (idx k)).source) ∧
      y ∈ Metric.closedBall (idx 0) (2 * (atl.ch (idx 0)).r) ∧
      (∀ k, f (p k) = if k = -1 then y else p (k + 1)) ∧
      (∀ k, f (p k) ∈ Metric.closedBall (idx (k + 1)) (2 * (atl.ch (idx (k + 1))).r)) ∧
      (∀ k, f (p k) ∈ (chartAt H (idx (k + 1))).source) := by
  classical
  intro p
  have hcov_p : ∀ k : ℤ, ∃ a, a ∈ atl.s ∧ p k ∈ Metric.ball a (atl.ch a).r := fun k ↦ by
    obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.mp (atl.hs_cov (mem_univ (p k))); exact ⟨a, ha, hmem⟩
  choose idx hidx_mem hidx_ball using hcov_p
  have hp_cb : ∀ k : ℤ, p k ∈ Metric.closedBall (idx k) (2 * (atl.ch (idx k)).r) := fun k ↦ by
    have hk := Metric.mem_ball.mp (hidx_ball k); rw [Metric.mem_closedBall]
    linarith [(atl.ch (idx k)).hr]
  have hp_src : ∀ k : ℤ, p k ∈ (chartAt H (idx k)).source := fun k ↦
    (atl.ch (idx k)).hsrc (by
      rw [Metric.mem_closedBall]
      linarith [Metric.mem_closedBall.mp (hp_cb k), (atl.ch (idx k)).hr])
  have hy_cb0 : y ∈ Metric.closedBall (idx 0) (2 * (atl.ch (idx 0)).r) := by
    have hx0 : dist x (idx 0) < (atl.ch (idx 0)).r := by simpa [p] using hidx_ball 0
    have hxy_r : dist y x < (atl.ch (idx 0)).r := by
      rw [dist_comm]; exact hxy.trans_le ((min_le_left _ _).trans (atl.hr_le _ (hidx_mem 0)))
    rw [Metric.mem_closedBall]; linarith [dist_triangle y x (idx 0)]
  have hfp : ∀ k : ℤ, f (p k) = if k = -1 then y else p (k + 1) := fun k ↦ by
    by_cases hk : k = -1
    · subst hk; simp [p]
    · rw [ite_eq_right fun h ↦ hk h]
      by_cases hk0 : 0 ≤ k
      · have hk1 : 0 ≤ k + 1 := by omega
        simp only [p, hk0, hk1, ↓reduceIte, show (k + 1).natAbs = k.natAbs + 1 by omega,
          Function.iterate_succ_apply']
      · have hk1 : ¬0 ≤ k + 1 := by omega
        simp only [p, hk0, hk1, ↓reduceIte, show k.natAbs = (k + 1).natAbs + 1 by omega,
          Function.iterate_succ_apply', f.apply_symm_apply]
  have hfp_cb : ∀ k : ℤ,
      f (p k) ∈ Metric.closedBall (idx (k + 1)) (2 * (atl.ch (idx (k + 1))).r) := fun k ↦ by
    rw [hfp k]; split_ifs with hk
    · subst hk; simpa using hy_cb0
    · exact hp_cb (k + 1)
  have hfp_src : ∀ k : ℤ, f (p k) ∈ (chartAt H (idx (k + 1))).source := fun k ↦
    (atl.ch (idx (k + 1))).hsrc (by
      rw [Metric.mem_closedBall]
      linarith [Metric.mem_closedBall.mp (hfp_cb k), (atl.ch (idx (k + 1))).hr])
  exact ⟨idx, hidx_mem, hp_cb, hp_src, hy_cb0, hfp, hfp_cb, hfp_src⟩

private lemma chart_cocycle_pos_bounds
    {f : M ≃ₜ M} {C lam μ : ℝ} (hC : 1 ≤ C) (hlam0 : 0 < lam)
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hfwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    (hbwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    (atl : AnosovAtlas (I := I) f P C lam μ) (x y : M) (idx : ℤ → M)
    (hidx_mem : ∀ k, idx k ∈ atl.s)
    (hp_cb : ∀ k, (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      Metric.closedBall (idx k) (2 * (atl.ch (idx k)).r))
    (hp_src : ∀ k, (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      (chartAt H (idx k)).source)
    (hfp_src : ∀ k, f (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      (chartAt H (idx (k + 1))).source) :
    let A := orbitChartCocycle hf hfs x y idx hp_src hfp_src
    let p : ℤ → M := fun k ↦ if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y
    let P_pos : ℕ → (E →L[ℝ] E) := fun n ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        (idx (n : ℤ)) (p (n : ℤ)) (idx (n : ℤ)) (p (n : ℤ)) (P (p (n : ℤ)))
    (∀ m k : ℕ, ∀ v : E,
      ‖cocycleFwd A (m : ℤ) k (P_pos m v)‖ ≤
        (C * atl.K_max ^ 2 * (1 + atl.M_P)) * lam ^ k * ‖v‖) ∧
    (∀ m k : ℕ, ∀ v : E,
      ‖(cocycleFwd A (m : ℤ) k).symm (v - P_pos (m + k) v)‖ ≤
        (C * atl.K_max ^ 2 * (1 + atl.M_P)) * lam ^ k * ‖v‖) := by
  intro A p P_pos
  have hp_pos_iter : ∀ m j : ℕ, f^[j] (p (m : ℤ)) = p ((m + j : ℕ) : ℤ) := fun m j ↦ by
    simp only [p, Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, ← Function.iterate_add_apply,
      add_comm]
  have hA_pos : ∀ (m k j : ℕ) (_ : j < k) (v : E),
      A ((m : ℤ) + (j : ℤ)) v =
        (trivializationAt E (TangentSpace I) (idx ((m + (j + 1) : ℕ) : ℤ))).continuousLinearEquivAt
          ℝ (f (f^[j] (p (m : ℤ))))
          (by change f (f^[j] (p (m : ℤ))) ∈ (chartAt H (idx ((m + (j + 1) : ℕ) : ℤ))).source
              rw [← Function.iterate_succ_apply' f j, hp_pos_iter]; exact hp_src _)
          (mfderiv I I f (f^[j] (p (m : ℤ)))
            (((trivializationAt E (TangentSpace I)
              (idx ((m + j : ℕ) : ℤ))).continuousLinearEquivAt ℝ (f^[j] (p (m : ℤ)))
              (by rw [hp_pos_iter]; exact hp_src _)).symm v)) := fun m k j _ v ↦
    (orbitChartCocycle_apply hf hfs x y idx hp_src hfp_src _ v).trans
      (triv_mfderiv_symm_congr (congrArg idx (by omega)) (congrArg idx (by omega))
        (by rw [show (m : ℤ) + (j : ℤ) = ((m + j : ℕ) : ℤ) by omega, hp_pos_iter]) _ _ _ _ v)
  refine ⟨fun m k v ↦ ?_, fun m k v ↦ ?_⟩
  · rw [cocycleFwd_iterate_eq hf (a := fun j ↦ idx ((m + j : ℕ) : ℤ))
      (fun j _ ↦ by rw [hp_pos_iter]; exact hp_src _) (hA_pos m k)]
    exact chart_norm_fwd_bound (by linarith) hlam0.le (by linarith [atl.hK_max])
      hfwd (hp_src _) (by rw [hp_pos_iter]; exact hp_src _)
      (atlas_J_symm_norm_le atl (hidx_mem _) (hp_cb _) _)
      (atlas_J_norm_le atl (hidx_mem _) (by rw [hp_pos_iter]; exact hp_cb _) _)
      (atl.hP_le _ (hidx_mem _) _ (hp_cb _)) v
  · have hback : f.symm^[k] (p ((m + k : ℕ) : ℤ)) = p (m : ℤ) := by
      rw [← hp_pos_iter]; exact Function.LeftInverse.iterate f.symm_apply_apply k _
    have ha_src : ∀ j ≤ k, f^[j] (f.symm^[k] (p ((m + k : ℕ) : ℤ))) ∈
        (chartAt H (idx ((m + j : ℕ) : ℤ))).source := fun j _ ↦ by
      rw [hback, hp_pos_iter]; exact hp_src _
    have hA_bwd : ∀ j (hj : j < k) (u : E),
        A ((m : ℤ) + j) u =
          (trivializationAt E (TangentSpace I)
            (idx ((m + (j + 1) : ℕ) : ℤ))).continuousLinearEquivAt ℝ
            (f (f^[j] (f.symm^[k] (p ((m + k : ℕ) : ℤ)))))
            (by change f (f^[j] (f.symm^[k] (p ((m + k : ℕ) : ℤ)))) ∈
                  (chartAt H (idx ((m + (j + 1) : ℕ) : ℤ))).source
                rw [← Function.iterate_succ_apply' f j]; exact ha_src (j + 1) hj)
            (mfderiv I I f (f^[j] (f.symm^[k] (p ((m + k : ℕ) : ℤ))))
              (((trivializationAt E (TangentSpace I)
                (idx ((m + j : ℕ) : ℤ))).continuousLinearEquivAt ℝ
                (f^[j] (f.symm^[k] (p ((m + k : ℕ) : ℤ)))) (ha_src j hj.le)).symm u)) :=
      fun j hj u ↦ (hA_pos m k j hj u).trans
        (triv_mfderiv_symm_congr rfl rfl (by rw [hback]) _ _ _ _ u)
    rw [cocycleFwd_iterate_symm_eq hf hfs (w := p ((m + k : ℕ) : ℤ))
      (a := fun j ↦ idx ((m + j : ℕ) : ℤ)) ha_src hA_bwd (hp_src _)]
    exact chart_norm_bwd_bound (by linarith) hlam0.le (by linarith [atl.hK_max]) hbwd
      (hp_src ((m + k : ℕ) : ℤ)) (by rw [hback]; exact hp_src _)
      (atlas_J_symm_norm_le atl (hidx_mem _) (hp_cb _) _)
      (atlas_J_norm_le atl (hidx_mem _) (by rw [hback]; exact hp_cb _) _)
      (atl.hP_le _ (hidx_mem _) _ (hp_cb _)) v

private lemma chart_cocycle_neg_bounds
    {f : M ≃ₜ M} {C lam μ : ℝ} (hC : 1 ≤ C) (hlam0 : 0 < lam)
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hfwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    (hbwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    (atl : AnosovAtlas (I := I) f P C lam μ) (x y : M) (idx : ℤ → M)
    (hidx_mem : ∀ k, idx k ∈ atl.s)
    (hp_cb : ∀ k, (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      Metric.closedBall (idx k) (2 * (atl.ch (idx k)).r))
    (hp_src : ∀ k, (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      (chartAt H (idx k)).source)
    (hy_cb0 : y ∈ Metric.closedBall (idx 0) (2 * (atl.ch (idx 0)).r))
    (hfp_src : ∀ k, f (if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y) ∈
      (chartAt H (idx (k + 1))).source) :
    let A := orbitChartCocycle hf hfs x y idx hp_src hfp_src
    let Q_neg : ℕ → (E →L[ℝ] E) := fun m ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        (idx (-(m : ℤ))) (f.symm^[m] y) (idx (-(m : ℤ))) (f.symm^[m] y) (P (f.symm^[m] y))
    (∀ m k : ℕ, ∀ v : E,
      ‖cocycleFwd A (-(m + k : ℕ) : ℤ) k (Q_neg (m + k) v)‖ ≤
        (C * atl.K_max ^ 2 * (1 + atl.M_P)) * lam ^ k * ‖v‖) ∧
    (∀ m k : ℕ, ∀ v : E,
      ‖(cocycleFwd A (-(m + k : ℕ) : ℤ) k).symm (v - Q_neg m v)‖ ≤
        (C * atl.K_max ^ 2 * (1 + atl.M_P)) * lam ^ k * ‖v‖) := by
  intro A Q_neg
  let p : ℤ → M := fun k ↦ if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y
  let q_neg : ℕ → M := fun r ↦ f.symm^[r] y
  let j_neg : ℕ → M := fun r ↦ idx (-(r : ℤ))
  have hp_neg : ∀ r : ℕ, p (-((r + 1 : ℕ) : ℤ)) = q_neg (r + 1) := fun r ↦ by
    dsimp only [p, q_neg]; rw [ite_eq_right fun h ↦ by omega, Int.natAbs_neg, Int.natAbs_natCast]
  have hq_cb : ∀ r : ℕ, q_neg r ∈ Metric.closedBall (j_neg r) (2 * (atl.ch (j_neg r)).r) :=
    fun r ↦ by
      rcases r with _ | r
      · simpa [q_neg, j_neg] using hy_cb0
      · rw [← hp_neg r]; exact hp_cb _
  have hq_src : ∀ r : ℕ, q_neg r ∈ (chartAt H (j_neg r)).source := fun r ↦
    (atl.ch (j_neg r)).hsrc (by
      rw [Metric.mem_closedBall]
      linarith [Metric.mem_closedBall.mp (hq_cb r), (atl.ch (j_neg r)).hr])
  have hq_iter : ∀ m k j : ℕ, j ≤ k → f^[j] (q_neg (m + k)) = q_neg (m + k - j) :=
    fun m k j _ ↦ by
      dsimp only [q_neg]
      conv_lhs => rw [show m + k = j + (m + k - j) by omega, Function.iterate_add_apply]
      exact Function.RightInverse.iterate f.apply_symm_apply j _
  have hA_neg : ∀ (m k j : ℕ) (_ : j < k) (u : E),
      A ((-(m + k : ℕ) : ℤ) + (j : ℤ)) u =
        (trivializationAt E (TangentSpace I) (j_neg (m + k - (j + 1)))).continuousLinearEquivAt ℝ
          (f (f^[j] (q_neg (m + k))))
          (by change f (f^[j] (q_neg (m + k))) ∈ (chartAt H (j_neg (m + k - (j + 1)))).source
              rw [← Function.iterate_succ_apply' f j, hq_iter m k (j + 1) ‹j < k›]; exact hq_src _)
          (mfderiv I I f (f^[j] (q_neg (m + k)))
            (((trivializationAt E (TangentSpace I) (j_neg (m + k - j))).continuousLinearEquivAt ℝ
              (f^[j] (q_neg (m + k)))
              (by rw [hq_iter m k j ‹j < k›.le]; exact hq_src _)).symm u)) :=
    fun m k j hj u ↦ by
      have hpq : p (-((m + k - j : ℕ) : ℤ)) = q_neg (m + k - j) := by
        rw [show m + k - j = (m + k - j - 1) + 1 by omega]; exact hp_neg _
      dsimp only [p] at hpq
      exact (orbitChartCocycle_apply hf hfs x y idx hp_src hfp_src _ u).trans
        (triv_mfderiv_symm_congr (congrArg idx (by omega)) (congrArg idx (by omega))
          (by rw [show (-(m + k : ℕ) : ℤ) + (j : ℤ) = -((m + k - j : ℕ) : ℤ) by omega, hpq,
            hq_iter m k j hj.le]) _ _ _ _ u)
  refine ⟨fun m k v ↦ ?_, fun m k v ↦ ?_⟩
  · have hk0 : m + k - k = m := by omega
    rw [cocycleFwd_iterate_eq hf (a := fun j ↦ j_neg (m + k - j))
      (fun j hj ↦ by rw [hq_iter m k j hj]; exact hq_src _) (hA_neg m k)]
    simp only [Nat.sub_zero]
    have hq_k : f^[k] (q_neg (m + k)) = q_neg m := by rw [hq_iter m k k le_rfl, hk0]
    have hcb_m : f^[k] (q_neg (m + k)) ∈
        Metric.closedBall (j_neg (m + k - k)) (2 * (atl.ch (j_neg (m + k - k))).r) := by
      rw [hq_k, hk0]; exact hq_cb m
    have hsrc_m : f^[k] (q_neg (m + k)) ∈ (chartAt H (j_neg (m + k - k))).source := by
      rw [hq_k, hk0]; exact hq_src m
    exact chart_norm_fwd_bound (by linarith) hlam0.le (by linarith [atl.hK_max])
      hfwd (hq_src (m + k)) hsrc_m
      (atlas_J_symm_norm_le atl (hidx_mem _) (hq_cb (m + k)) (hq_src (m + k)))
      (atlas_J_norm_le atl (hidx_mem _) hcb_m hsrc_m)
      (atl.hP_le _ (hidx_mem _) _ (hq_cb (m + k))) v
  · have hk0 : m + k - k = m := by omega
    have hqb : f.symm^[k] (q_neg m) = q_neg (m + k) := by
      dsimp only [q_neg]; rw [← Function.iterate_add_apply, add_comm]
    have hq_src_seq : ∀ j ≤ k, f^[j] (f.symm^[k] (q_neg m)) ∈
        (chartAt H (j_neg (m + k - j))).source := fun j hj ↦ by
      rw [hqb, hq_iter m k j hj]; exact hq_src _
    have hA_qb : ∀ j (hj : j < k) (u : E),
        A ((-(m + k : ℕ) : ℤ) + j) u =
          (trivializationAt E (TangentSpace I)
            (j_neg (m + k - (j + 1)))).continuousLinearEquivAt ℝ
            (f (f^[j] (f.symm^[k] (q_neg m))))
            (by change f (f^[j] (f.symm^[k] (q_neg m))) ∈
                  (chartAt H (j_neg (m + k - (j + 1)))).source
                rw [← Function.iterate_succ_apply' f j]; exact hq_src_seq (j + 1) hj)
            (mfderiv I I f (f^[j] (f.symm^[k] (q_neg m)))
              (((trivializationAt E (TangentSpace I)
                (j_neg (m + k - j))).continuousLinearEquivAt ℝ
                (f^[j] (f.symm^[k] (q_neg m))) (hq_src_seq j hj.le)).symm u)) :=
      fun j hj u ↦ (hA_neg m k j hj u).trans
        (triv_mfderiv_symm_congr rfl rfl (by rw [hqb]) _ _ _ _ u)
    rw [cocycleFwd_iterate_symm_eq hf hfs (w := q_neg m) (a := fun j ↦ j_neg (m + k - j))
      hq_src_seq hA_qb (by rw [hk0]; exact hq_src m)]
    have hsrc_mk : f.symm^[k] (q_neg m) ∈ (chartAt H (j_neg (m + k))).source := by
      rw [hqb]; exact hq_src (m + k)
    have hcb_mk : f.symm^[k] (q_neg m) ∈
        Metric.closedBall (j_neg (m + k)) (2 * (atl.ch (j_neg (m + k))).r) := by
      rw [hqb]; exact hq_cb (m + k)
    have hbd := chart_norm_bwd_bound (by linarith) hlam0.le (by linarith [atl.hK_max]) hbwd
      (hq_src m) hsrc_mk (atlas_J_symm_norm_le atl (hidx_mem _) (hq_cb m) (hq_src m))
      (atlas_J_norm_le atl (hidx_mem _) hcb_mk hsrc_mk)
      (atl.hP_le _ (hidx_mem _) _ (hq_cb m)) v
    simpa only [Nat.sub_zero, hk0] using hbd

private lemma exists_localProduct_green [CompleteSpace E] [I.Boundaryless]
    {f : M ≃ₜ M} {C lam μ : ℝ} (hC : 1 ≤ C) (hlam0 : 0 < lam) (hlamμ : lam < μ) (hμ1 : μ < 1)
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hfwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    (hbwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    (atl : AnosovAtlas (I := I) f P C lam μ)
    (x y : M) (hxy : dist x y < min atl.r_min atl.δ_P) :
    let p : ℤ → M := fun k ↦ if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y
    ∃ (idx : ℤ → M), (∀ k, idx k ∈ atl.s) ∧
      (∀ k, p k ∈ Metric.closedBall (idx k) (2 * (atl.ch (idx k)).r)) ∧
      (∀ k, p k ∈ (chartAt H (idx k)).source) ∧
      y ∈ Metric.closedBall (idx 0) (2 * (atl.ch (idx 0)).r) ∧
      (∀ k, f (p k) = if k = -1 then y else p (k + 1)) ∧
      (∀ k, f (p k) ∈ Metric.closedBall (idx (k + 1)) (2 * (atl.ch (idx (k + 1))).r)) ∧
      (∀ k, f (p k) ∈ (chartAt H (idx (k + 1))).source) ∧
      ∃ (A : ℤ → (E ≃L[ℝ] E)) (G : (ℤ →ᵇ E) → (ℤ →ᵇ E)),
        (∀ k : ℤ, (A k : E →L[ℝ] E) =
          fderiv ℝ (fun u ↦ extChartAt I (idx (k + 1)) (f ((extChartAt I (idx k)).symm u)))
            (extChartAt I (idx k) (p k))) ∧
        (∀ ζ : ℤ →ᵇ E, ‖G ζ‖ ≤ (C * atl.K_max ^ 2 * (1 + atl.M_P)) *
          (4 * (C * atl.K_max ^ 2 * (1 + atl.M_P)) / (1 - lam) +
            1 / (1 - lam / μ) + 1 / (1 - lam)) * ‖ζ‖) ∧
        (∀ ζ₁ ζ₂ : ℤ →ᵇ E, ‖G ζ₁ - G ζ₂‖ ≤ (C * atl.K_max ^ 2 * (1 + atl.M_P)) *
          (4 * (C * atl.K_max ^ 2 * (1 + atl.M_P)) / (1 - lam) +
            1 / (1 - lam / μ) + 1 / (1 - lam)) * ‖ζ₁ - ζ₂‖) ∧
        (∀ (ζ : ℤ →ᵇ E) (n : ℤ),
          μ ^ n.natAbs • (G ζ n) - A (n - 1) (μ ^ (n - 1).natAbs • (G ζ (n - 1))) =
            μ ^ n.natAbs • ζ n) := by
  have hB1 : 1 ≤ C * atl.K_max ^ 2 * (1 + atl.M_P) := by
    have : 1 ≤ atl.K_max ^ 2 := one_le_pow₀ atl.hK_max
    have : 2 ≤ 1 + atl.M_P := by linarith [atl.hM_P1]
    nlinarith [mul_le_mul hC this (by norm_num) (by linarith)]
  obtain ⟨idx, hidx_mem, hp_cb, hp_src, hy_cb0, hfp, hfp_cb, hfp_src⟩ :=
    exists_chart_orbit_cover atl x y hxy
  let p : ℤ → M := fun k ↦ if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y
  let A := orbitChartCocycle hf hfs x y idx hp_src hfp_src
  let P_pos : ℕ → (E →L[ℝ] E) := fun n ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I)
    E (TangentSpace I) (idx (n : ℤ)) (p (n : ℤ)) (idx (n : ℤ)) (p (n : ℤ)) (P (p (n : ℤ)))
  let Q_neg : ℕ → (E →L[ℝ] E) := fun m ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I)
    E (TangentSpace I) (idx (-(m : ℤ))) (f.symm^[m] y) (idx (-(m : ℤ))) (f.symm^[m] y)
    (P (f.symm^[m] y))
  obtain ⟨hP_fwd, hP_bwd⟩ :=
    chart_cocycle_pos_bounds hC hlam0 hf hfs hfwd hbwd atl x y idx hidx_mem hp_cb hp_src hfp_src
  obtain ⟨hQ_fwd, hQ_bwd⟩ := chart_cocycle_neg_bounds hC hlam0 hf hfs hfwd hbwd atl x y idx
    hidx_mem hp_cb hp_src hy_cb0 hfp_src
  have hjump : ‖P_pos 0 - Q_neg 0‖ ≤ 1 / 2 := by
    have hx_cb0 : x ∈ Metric.closedBall (idx 0) (2 * (atl.ch (idx 0)).r) := by
      simpa [p] using hp_cb 0
    simpa [P_pos, Q_neg, p] using atl.hP_unif (idx 0) (hidx_mem 0) x hx_cb0 y hy_cb0
      (hxy.trans_le (min_le_right _ _))
  obtain ⟨G, hG_norm, hG_lip, hG_eq⟩ :=
    exists_weightedGreen hB1 hlam0 hlamμ hμ1 A P_pos Q_neg hP_fwd hP_bwd hQ_fwd hQ_bwd hjump
  exact ⟨idx, hidx_mem, hp_cb, hp_src, hy_cb0, hfp, hfp_cb, hfp_src, A, G,
    orbitChartCocycle_eq_fderiv hf hfs x y idx hp_src hfp_src, hG_norm, hG_lip, hG_eq⟩

private lemma localProduct_witness_of_shadowing_seq
    {f : M ≃ₜ M} {C lam μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (atl : AnosovAtlas (I := I) f P C lam μ) {C_G : ℝ} (x y : M)
    {p : ℤ → M} (hp : p = fun k ↦ if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y)
    (idx : ℤ → M) (hidx_mem : ∀ k, idx k ∈ atl.s)
    (hp_cb : ∀ k, p k ∈ Metric.closedBall (idx k) (2 * (atl.ch (idx k)).r))
    (hp_src : ∀ k, p k ∈ (chartAt H (idx k)).source)
    (hc_S_pred : ∀ n : ℤ,
      extChartAt I (idx (n - 1)) (p (n - 1)) ∈
        Metric.closedBall (extChartAt I (idx (n - 1)) (idx (n - 1)))
          (2 * (atl.ch (idx (n - 1))).ρ) ∩
          ((extChartAt I (idx (n - 1))).symm ⁻¹'
            (f ⁻¹' Metric.closedBall (idx n) (2 * (atl.ch (idx n)).r))))
    (hR_nn : 0 ≤ 2 * C_G * atl.K_max * dist x y)
    (hR_le_min : 2 * C_G * atl.K_max * dist x y ≤ min atl.σ_min atl.ρ_min)
    (ξstar : ℤ → E)
    (hξ_norm : ∀ k : ℤ, ‖ξstar k‖ ≤ μ ^ k.natAbs * (2 * C_G * atl.K_max * dist x y))
    (hξ_eq : ∀ n : ℤ,
      extChartAt I (idx n) (p n) + ξstar n =
        extChartAt I (idx n) (f ((extChartAt I (idx (n - 1))).symm
          (extChartAt I (idx (n - 1)) (p (n - 1)) + ξstar (n - 1))))) :
    ∃ w : M,
      (∀ n : ℕ, dist (f^[n] w) (f^[n] x) ≤
        max 1 (2 * C_G * atl.K_max ^ 2 + 1) * μ ^ n * dist x y) ∧
      (∀ n : ℕ, dist (f.symm^[n] w) (f.symm^[n] y) ≤
        max 1 (2 * C_G * atl.K_max ^ 2 + 1) * μ ^ n * dist x y) := by
  let C₀ : ℝ := max 1 (2 * C_G * atl.K_max ^ 2 + 1)
  let R : ℝ := 2 * C_G * atl.K_max * dist x y
  let c : ℤ → E := fun k ↦ extChartAt I (idx k) (p k)
  let wseq : ℤ → M := fun k ↦ (extChartAt I (idx k)).symm (c k + ξstar k)
  have hw_step : ∀ n : ℤ, wseq n = f (wseq (n - 1)) := fun n ↦ by
    have hmem_U := (atl.hσ_prop (idx (n - 1)) (hidx_mem _) (idx n) (hidx_mem _) (c (n - 1))
      (hc_S_pred n)).1 (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (hξ_norm (n - 1)).trans ((mul_le_of_le_one_left hR_nn
          (pow_le_one₀ hμ0.le hμ1.le)).trans (hR_le_min.trans (min_le_left _ _))))
    dsimp only [wseq, c]; rw [hξ_eq n]
    exact (extChartAt I (idx n)).left_inv (by rw [extChartAt_source]; exact hmem_U.2)
  have hw_pos : ∀ n : ℕ, wseq (n : ℤ) = f^[n] (wseq 0) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih, hw_step ((n + 1 : ℕ) : ℤ)]; congr 2; omega
  have hw_neg : ∀ n : ℕ, wseq (-(n : ℤ)) = f.symm^[n] (wseq 0) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hstep := hw_step (-(n : ℤ))
      rw [show (-(n : ℤ)) - 1 = -((n + 1 : ℕ) : ℤ) by omega] at hstep
      rw [Function.iterate_succ_apply', ← ih, hstep, f.symm_apply_apply]
  have hw_dist : ∀ k : ℤ, dist (wseq k) (p k) ≤ 2 * C_G * atl.K_max ^ 2 * μ ^ k.natAbs * dist x y :=
    fun k ↦ by
      have hc_ball := Metric.mem_ball.mp ((atl.ch (idx k)).hmap_φ (p k) (hp_cb k))
      have hξρ : ‖ξstar k‖ ≤ (atl.ch (idx k)).ρ := (hξ_norm k).trans
        ((mul_le_of_le_one_left hR_nn (pow_le_one₀ hμ0.le hμ1.le)).trans
          ((hR_le_min.trans (min_le_right _ _)).trans (atl.hρ_le _ (hidx_mem k))))
      have hcξ_cb : c k + ξstar k ∈ Metric.closedBall (extChartAt I (idx k) (idx k))
          (3 * (atl.ch (idx k)).ρ) := by
        rw [Metric.mem_closedBall]
        have h1 : dist (c k + ξstar k) (c k) = ‖ξstar k‖ := by
          rw [dist_eq_norm, add_sub_cancel_left]
        linarith [dist_triangle (c k + ξstar k) (c k) (extChartAt I (idx k) (idx k)),
          (atl.ch (idx k)).hρ]
      have hc_cb : c k ∈ Metric.closedBall (extChartAt I (idx k) (idx k))
          (3 * (atl.ch (idx k)).ρ) := by rw [Metric.mem_closedBall]; linarith [(atl.ch (idx k)).hρ]
      have hp_inv : (extChartAt I (idx k)).symm (c k) = p k :=
        (extChartAt I (idx k)).left_inv (by rw [extChartAt_source]; exact hp_src k)
      rw [← hp_inv]
      calc dist (wseq k) ((extChartAt I (idx k)).symm (c k))
          ≤ atl.K_max * ‖ξstar k‖ := by
            have := (atl.ch (idx k)).hlip_symm _ hcξ_cb _ hc_cb
            rw [dist_eq_norm, add_sub_cancel_left] at this
            exact this.trans (mul_le_mul_of_nonneg_right (atl.hK_le _ (hidx_mem k)) (norm_nonneg _))
        _ ≤ atl.K_max * (μ ^ k.natAbs * R) :=
            mul_le_mul_of_nonneg_left (hξ_norm k) (by linarith [atl.hK_max])
        _ = 2 * C_G * atl.K_max ^ 2 * μ ^ k.natAbs * dist x y := by dsimp only [R]; ring
  have hC₀_ge : 2 * C_G * atl.K_max ^ 2 ≤ C₀ := by
    dsimp only [C₀]; linarith [le_max_right (1 : ℝ) (2 * C_G * atl.K_max ^ 2 + 1)]
  refine ⟨wseq 0, fun n ↦ ?_, fun n ↦ ?_⟩
  · have h1 := hw_dist (n : ℤ)
    rw [hw_pos n, Int.natAbs_natCast, show p (n : ℤ) = f^[n] x by simp [hp]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀_ge (pow_nonneg hμ0.le n)) dist_nonneg)
  · rcases n with _ | n
    · simp only [Function.iterate_zero_apply, pow_zero, mul_one]
      have h0 := hw_dist 0
      simp only [Int.natAbs_zero, pow_zero, mul_one, hp, le_refl, ↓reduceIte,
        Function.iterate_zero_apply] at h0
      calc dist (wseq 0) y ≤ (2 * C_G * atl.K_max ^ 2 + 1) * dist x y := by
            linarith [dist_triangle (wseq 0) x y]
        _ ≤ C₀ * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · have h1 := hw_dist (-((n + 1 : ℕ) : ℤ))
      have hp_neg : p (-((n + 1 : ℕ) : ℤ)) = f.symm^[n + 1] y := by
        rw [hp]; dsimp only; rw [ite_eq_right fun h ↦ by omega, Int.natAbs_neg, Int.natAbs_natCast]
      rw [hw_neg (n + 1), Int.natAbs_neg, Int.natAbs_natCast, hp_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₀_ge (pow_nonneg hμ0.le (n + 1))) dist_nonneg)

private lemma exists_localProduct_at_pair [CompleteSpace E] [I.Boundaryless]
    {f : M ≃ₜ M} {C lam μ : ℝ} (hC : 1 ≤ C) (hlam0 : 0 < lam) (hlamμ : lam < μ) (hμ1 : μ < 1)
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hfwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    (hbwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    (atl : AnosovAtlas (I := I) f P C lam μ)
    (x y : M)
    (hxy : dist x y <
      min (min atl.r_min atl.δ_P)
        (min atl.σ_min atl.ρ_min /
          (2 * ((C * atl.K_max ^ 2 * (1 + atl.M_P)) *
            (4 * (C * atl.K_max ^ 2 * (1 + atl.M_P)) / (1 - lam) +
              1 / (1 - lam / μ) + 1 / (1 - lam))) * atl.K_max))) :
    ∃ w : M,
      (∀ n : ℕ, dist (f^[n] w) (f^[n] x) ≤
        max 1 (2 * ((C * atl.K_max ^ 2 * (1 + atl.M_P)) *
          (4 * (C * atl.K_max ^ 2 * (1 + atl.M_P)) / (1 - lam) +
            1 / (1 - lam / μ) + 1 / (1 - lam))) * atl.K_max ^ 2 + 1) *
          μ ^ n * dist x y) ∧
      (∀ n : ℕ, dist (f.symm^[n] w) (f.symm^[n] y) ≤
        max 1 (2 * ((C * atl.K_max ^ 2 * (1 + atl.M_P)) *
          (4 * (C * atl.K_max ^ 2 * (1 + atl.M_P)) / (1 - lam) +
            1 / (1 - lam / μ) + 1 / (1 - lam))) * atl.K_max ^ 2 + 1) *
          μ ^ n * dist x y) := by
  have hμ0 : 0 < μ := hlam0.trans hlamμ
  have hlam1 : lam < 1 := hlamμ.trans hμ1
  let B : ℝ := C * atl.K_max ^ 2 * (1 + atl.M_P)
  let C_G : ℝ := B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam))
  have hCG_pos : 0 < C_G := by
    have : 0 < 1 - lam := sub_pos.mpr hlam1
    have : 0 < 1 - lam / μ := sub_pos.mpr ((div_lt_one hμ0).mpr hlamμ)
    have : 0 < B := by have := atl.hK_max; have := atl.hM_P1; positivity
    positivity
  let ε_lip : ℝ := μ / (2 * C_G)
  have hε_lip : 0 < ε_lip := by positivity
  let p : ℤ → M := fun k ↦ if 0 ≤ k then f^[k.natAbs] x else f.symm^[k.natAbs] y
  obtain ⟨idx, hidx_mem, hp_cb, hp_src, hy_cb0, hfp, hfp_cb, hfp_src, A, G,
      hA_eq_fderiv, hG_norm, hG_lip, hG_eq⟩ :=
    exists_localProduct_green hC hlam0 hlamμ hμ1 hf hfs hfwd hbwd atl x y
      (hxy.trans_le (min_le_left _ _))
  let c : ℤ → E := fun k ↦ extChartAt I (idx k) (p k)
  let g_chart : M → M → E → E := fun a b u ↦ extChartAt I b (f ((extChartAt I a).symm u))
  let R : ℝ := 2 * C_G * atl.K_max * dist x y
  have hR_nn : 0 ≤ R := by have := atl.hK_max; positivity
  have hR_le_min : R ≤ min atl.σ_min atl.ρ_min := by
    have hKpos : 0 < atl.K_max := by linarith [atl.hK_max]
    calc R ≤ 2 * C_G * atl.K_max * (min atl.σ_min atl.ρ_min / (2 * C_G * atl.K_max)) :=
          mul_le_mul_of_nonneg_left (hxy.le.trans (min_le_right _ _)) (by positivity)
      _ = min atl.σ_min atl.ρ_min := mul_div_cancel₀ _ (by positivity)
  have hc_S_pred : ∀ n : ℤ,
      c (n - 1) ∈ Metric.closedBall (extChartAt I (idx (n - 1)) (idx (n - 1)))
          (2 * (atl.ch (idx (n - 1))).ρ) ∩
        ((extChartAt I (idx (n - 1))).symm ⁻¹'
          (f ⁻¹' Metric.closedBall (idx n) (2 * (atl.ch (idx n)).r))) := fun n ↦ by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall]
      linarith [Metric.mem_ball.mp ((atl.ch (idx (n - 1))).hmap_φ _ (hp_cb (n - 1))),
        (atl.ch (idx (n - 1))).hρ]
    · change f ((extChartAt I (idx (n - 1))).symm (c (n - 1))) ∈
        Metric.closedBall (idx n) (2 * (atl.ch (idx n)).r)
      dsimp only [c]
      rw [(extChartAt I (idx (n - 1))).left_inv (by rw [extChartAt_source]; exact hp_src _)]
      have h := hfp_cb (n - 1); rwa [sub_add_cancel] at h
  obtain ⟨ξstar, hξ_norm, hξ_eq⟩ := exists_weighted_shadowing_seq
    (e_bound := atl.K_max * dist x y) (A := A) (G := G) hμ0 hμ1 hCG_pos hR_nn hε_lip
    (by dsimp only [ε_lip]; field_simp [hμ0.ne', hCG_pos.ne']) (by dsimp only [R]; ring)
    hG_norm hG_lip hG_eq (g_step := fun n ↦ g_chart (idx (n - 1)) (idx n)) (c := c)
    (fun n hn ↦ by
      dsimp only [g_chart, c]
      rw [(extChartAt I (idx (n - 1))).left_inv (by rw [extChartAt_source]; exact hp_src _),
        hfp (n - 1), ite_eq_right fun h ↦ hn (by omega), sub_add_cancel, sub_self])
    (by
      dsimp only [g_chart, c]
      rw [show (0 : ℤ) - 1 = -1 by rfl,
        (extChartAt I (idx (-1))).left_inv (by rw [extChartAt_source]; exact hp_src (-1)),
        hfp (-1)]
      simp only [↓reduceIte]
      have hx_cb0 : x ∈ Metric.closedBall (idx 0) (2 * (atl.ch (idx 0)).r) := by
        simpa [p] using hp_cb 0
      have hlip := (atl.ch (idx 0)).hlip_φ y hy_cb0 x hx_cb0
      rw [dist_eq_norm, dist_comm y x] at hlip
      simpa [p] using
        hlip.trans (mul_le_mul_of_nonneg_right (atl.hK_le _ (hidx_mem 0)) dist_nonneg))
    (fun n {v₁ v₂} hv₁ hv₂ ↦ by
      have hfd := hA_eq_fderiv (n - 1); rw [sub_add_cancel] at hfd
      have hRσ : R ≤ atl.σ_min := hR_le_min.trans (min_le_left _ _)
      have hbound := (atl.hσ_prop (idx (n - 1)) (hidx_mem _) (idx n) (hidx_mem _) (c (n - 1))
        (hc_S_pred n)).2 v₁ (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
        v₂ (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      dsimp only [g_chart]
      rw [show A (n - 1) v₁ = _ from DFunLike.congr_fun hfd v₁,
        show A (n - 1) v₂ = _ from DFunLike.congr_fun hfd v₂]
      exact hbound)
  exact localProduct_witness_of_shadowing_seq hμ0 hμ1 atl x y rfl idx hidx_mem hp_cb hp_src
    hc_S_pred hR_nn hR_le_min ξstar hξ_norm hξ_eq

section
variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma exists_anosov_atlas [CompactSpace M] [Nonempty M]
    {f : M ≃ₜ M} {C lam μ : ℝ} (hC : 1 ≤ C) (hlam0 : 0 < lam) (hlamμ : lam < μ) (hμ1 : μ < 1)
    (hf : ContMDiff I I 1 f) {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPcont : Continuous fun x : M ↦
      TotalSpace.mk' (E →L[ℝ] E) x (P x : TangentSpace I x →L[ℝ] TangentSpace I x)) :
    Nonempty (AnosovAtlas (I := I) f P C lam μ) := by
  have hμ0 : 0 < μ := hlam0.trans hlamμ
  have hlam1 : lam < 1 := hlamμ.trans hμ1
  let ch : ∀ z : M, GoodChart (I := I) z := fun z ↦ goodChartAt (I := I) z
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun z : M ↦ Metric.ball z (ch z).r)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (ch x).hr⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty M›
    obtain ⟨z, hzs, -⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x₀)); exact ⟨z, hzs⟩
  let r_min : ℝ := s.inf' hs_ne fun z ↦ (ch z).r
  let ρ_min : ℝ := s.inf' hs_ne fun z ↦ (ch z).ρ
  let K_max : ℝ := s.sup' hs_ne fun z ↦ (ch z).K
  have hr_min : 0 < r_min := (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ (ch z).hr
  have hρ_min : 0 < ρ_min := (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ (ch z).hρ
  have hK_max : 1 ≤ K_max := by
    obtain ⟨z₀, hz₀⟩ := hs_ne; exact (ch z₀).hK.trans (Finset.le_sup' (fun z ↦ (ch z).K) hz₀)
  let P_chart : M → M → (E →L[ℝ] E) := fun a z ↦
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) a z a z (P z)
  have hP_cont : ∀ a : M, ContinuousOn (P_chart a) (Metric.closedBall a (2 * (ch a).r)) :=
    fun a ↦ by
      have hsub : Metric.closedBall a (2 * (ch a).r) ⊆ (chartAt H a).source := fun q hq ↦
        (ch a).hsrc (by rw [Metric.mem_closedBall] at hq ⊢; linarith [(ch a).hr])
      let trivH := trivializationAt (E →L[ℝ] E)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) a
      exact (continuous_snd.comp_continuousOn <| trivH.continuousOn.comp hPcont.continuousOn
        fun q hq ↦ trivH.mem_source.mpr ⟨hsub hq, hsub hq⟩).congr fun _ _ ↦ rfl
  have hP_bound : ∀ a ∈ s, ∃ M_a ≥ 1,
      ∀ z ∈ Metric.closedBall a (2 * (ch a).r), ‖P_chart a z‖ ≤ M_a := fun a _ ↦ by
    obtain ⟨M₀, hM₀⟩ :=
      Metric.isClosed_closedBall.isCompact.exists_bound_of_continuousOn (hP_cont a)
    exact ⟨max 1 M₀, le_max_left _ _, fun z hz ↦ (hM₀ z hz).trans (le_max_right _ _)⟩
  choose M_of hM_one hM_le using hP_bound
  let M_P : ℝ := s.attach.sup' (Finset.attach_nonempty_iff.mpr hs_ne) fun a ↦ M_of a.1 a.2
  have hM_P1 : 1 ≤ M_P := by
    obtain ⟨a₀, ha₀⟩ := hs_ne
    exact (hM_one a₀ ha₀).trans (Finset.le_sup' (f := fun a : s ↦ M_of a.1 a.2)
      (Finset.mem_attach s ⟨a₀, ha₀⟩))
  have hP_uc : ∀ a ∈ s, ∃ δ_a > 0, ∀ x ∈ Metric.closedBall a (2 * (ch a).r),
      ∀ y ∈ Metric.closedBall a (2 * (ch a).r), dist x y < δ_a →
        ‖P_chart a x - P_chart a y‖ ≤ 1 / 2 := fun a _ ↦ by
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.uniformContinuousOn_iff.mp
      (Metric.isClosed_closedBall.isCompact.uniformContinuousOn_of_continuous (hP_cont a))
      (1 / 2) (by norm_num)
    exact ⟨δ, hδ, fun x hx y hy hxy ↦ by rw [← dist_eq_norm]; exact (hδ_le x hx y hy hxy).le⟩
  choose δP_of hδP_pos hδP_le using hP_uc
  let δ_P : ℝ := s.attach.inf' (Finset.attach_nonempty_iff.mpr hs_ne) fun a ↦ δP_of a.1 a.2
  have hδ_P0 : 0 < δ_P := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hδP_pos a.1 a.2
  let B : ℝ := C * K_max ^ 2 * (1 + M_P)
  let C_G : ℝ := B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam))
  have hCG_pos : 0 < C_G := by
    have : 0 < 1 - lam := sub_pos.mpr hlam1
    have : 0 < 1 - lam / μ := sub_pos.mpr ((div_lt_one hμ0).mpr hlamμ)
    have : 0 < B := by positivity
    positivity
  let ε_lip : ℝ := μ / (2 * C_G)
  have hε_lip : 0 < ε_lip := by positivity
  have hσ_each : ∀ ab : M × M, ab ∈ s ×ˢ s →
      ∃ σ > 0, ∀ c ∈ Metric.closedBall (extChartAt I ab.1 ab.1) (2 * (ch ab.1).ρ) ∩
        ((extChartAt I ab.1).symm ⁻¹' (f ⁻¹' Metric.closedBall ab.2 (2 * (ch ab.2).r))),
        Metric.closedBall c σ ⊆
          (extChartAt I ab.1).target ∩
            ((extChartAt I ab.1).symm ⁻¹' (f ⁻¹' (chartAt H ab.2).source)) ∧
        ∀ v₁ ∈ Metric.closedBall (0 : E) σ, ∀ v₂ ∈ Metric.closedBall (0 : E) σ,
          ‖(extChartAt I ab.2 (f ((extChartAt I ab.1).symm (c + v₁))) -
              extChartAt I ab.2 (f ((extChartAt I ab.1).symm c)) -
              fderiv ℝ (fun u ↦ extChartAt I ab.2 (f ((extChartAt I ab.1).symm u))) c v₁) -
            (extChartAt I ab.2 (f ((extChartAt I ab.1).symm (c + v₂))) -
              extChartAt I ab.2 (f ((extChartAt I ab.1).symm c)) -
              fderiv ℝ (fun u ↦ extChartAt I ab.2 (f ((extChartAt I ab.1).symm u))) c v₂)‖ ≤
            ε_lip * ‖v₁ - v₂‖ := by
    rintro ⟨a, b⟩ _
    let U := (extChartAt I a).target ∩ ((extChartAt I a).symm ⁻¹' (f ⁻¹' (chartAt H b).source))
    let S := Metric.closedBall (extChartAt I a a) (2 * (ch a).ρ) ∩
      ((extChartAt I a).symm ⁻¹' (f ⁻¹' Metric.closedBall b (2 * (ch b).r)))
    have hUopen : IsOpen U :=
      (f.continuous.comp_continuousOn (continuousOn_extChartAt_symm a)).isOpen_inter_preimage
        (isOpen_extChartAt_target a) (chartAt H b).open_source
    have hSU : S ⊆ U := fun u hu ↦
      ⟨(ch a).htgt (by rw [Metric.mem_closedBall]; linarith [(ch a).hρ,
          Metric.mem_closedBall.mp hu.1]),
       (ch b).hsrc (by rw [Metric.mem_closedBall]; linarith [(ch b).hr,
          Metric.mem_closedBall.mp hu.2])⟩
    have hScomp : IsCompact S := by
      have hsub : Metric.closedBall (extChartAt I a a) (2 * (ch a).ρ) ⊆ (extChartAt I a).target :=
        fun u hu ↦ (ch a).htgt (by rw [Metric.mem_closedBall] at hu ⊢; linarith [(ch a).hρ])
      exact (isCompact_closedBall _ _).of_isClosed_subset
        (((f.continuous.comp_continuousOn (continuousOn_extChartAt_symm a)).mono
          hsub).preimage_isClosed_of_isClosed Metric.isClosed_closedBall Metric.isClosed_closedBall)
        Set.inter_subset_left
    have hg_cd : ContDiffOn ℝ 1 (fun u ↦ extChartAt I b (f ((extChartAt I a).symm u))) U := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact contMDiffOn_extChartAt.comp
        (hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm a).mono Set.inter_subset_left))
        fun _ hu ↦ hu.2
    exact exists_uniform_fderiv_radius hUopen hScomp hSU hg_cd hε_lip
  choose σ_of hσ_pos hσ_prop using hσ_each
  let σ_min : ℝ := (s ×ˢ s).attach.inf' (Finset.attach_nonempty_iff.mpr (hs_ne.product hs_ne))
    fun ab ↦ σ_of ab.1 ab.2
  have hσ_min : 0 < σ_min := (Finset.lt_inf'_iff _).mpr fun ab _ ↦ hσ_pos ab.1 ab.2
  refine ⟨⟨s, ch, hs_ne, hs_cov, r_min, ρ_min, K_max, M_P, δ_P, σ_min, hr_min, hρ_min, hK_max,
    hM_P1, hδ_P0, hσ_min, fun a ha ↦ Finset.inf'_le (fun z ↦ (ch z).r) ha,
    fun a ha ↦ Finset.inf'_le (fun z ↦ (ch z).ρ) ha,
    fun a ha ↦ Finset.le_sup' (fun z ↦ (ch z).K) ha,
    fun a ha z hz ↦ (hM_le a ha z hz).trans
      (Finset.le_sup' (f := fun x : s ↦ M_of x.1 x.2) (Finset.mem_attach s ⟨a, ha⟩)),
    fun a ha x hx y hy hxy ↦ hδP_le a ha x hx y hy <| hxy.trans_le
      (Finset.inf'_le (f := fun x : s ↦ δP_of x.1 x.2) (Finset.mem_attach s ⟨a, ha⟩)),
    fun a ha b hb c hc ↦ ?_⟩⟩
  have hmem : (a, b) ∈ s ×ˢ s := Finset.mem_product.mpr ⟨ha, hb⟩
  have hσ_le : σ_min ≤ σ_of (a, b) hmem :=
    Finset.inf'_le (f := fun ab : (s ×ˢ s) ↦ σ_of ab.1 ab.2) (Finset.mem_attach _ ⟨(a, b), hmem⟩)
  obtain ⟨hU, hlip⟩ := hσ_prop (a, b) hmem c hc
  exact ⟨(Metric.closedBall_subset_closedBall hσ_le).trans hU,
    fun v₁ hv₁ v₂ hv₂ ↦ hlip v₁ (Metric.closedBall_subset_closedBall hσ_le hv₁)
      v₂ (Metric.closedBall_subset_closedBall hσ_le hv₂)⟩

/-- **Exponentially-Decaying Single-Jump Bi-Infinite Shadowing (Local Product Structure)**:
for an Anosov diffeomorphism `f` with constants `(C, lam)` on a compact $C^1$ boundaryless
Riemannian manifold `M`, there exist `δ₀ > 0`, `C₀ ≥ 1`, and `μ ∈ (lam, 1)` such that for any
`x, y : M` with `dist x y < δ₀`, there exists a shadowing point `w : M` whose forward orbit shadows
`x` and whose backward orbit shadows `y` at rate `C₀ * μ ^ n * dist x y`. -/
theorem exists_localProduct_of_isAnosovDiffeoWith [CompactSpace M]
    {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) :
    ∃ δ₀ C₀ μ : ℝ, 0 < δ₀ ∧ 1 ≤ C₀ ∧ lam < μ ∧ μ < 1 ∧
      ∀ x y : M, dist x y < δ₀ →
        ∃ w : M,
          (∀ n : ℕ, dist (f^[n] w) (f^[n] x) ≤ C₀ * μ ^ n * dist x y) ∧
          (∀ n : ℕ, dist (f.symm^[n] w) (f.symm^[n] y) ≤ C₀ * μ ^ n * dist x y) := by
  let μ : ℝ := (lam + 1) / 2
  have hC := h.one_le_const; have hlam0 := h.rate_pos; have hlam1 := h.rate_lt_one
  have hlamμ : lam < μ := by dsimp only [μ]; linarith
  have hμ1 : μ < 1 := by dsimp only [μ]; linarith
  have hμ0 : 0 < μ := hlam0.trans hlamμ
  by_cases hM : IsEmpty M
  · exact ⟨1, 1, μ, zero_lt_one, le_rfl, hlamμ, hμ1, fun x ↦ hM.elim x⟩
  have : Nonempty M := not_isEmpty_iff.mp hM
  rcases h with ⟨_, _, _, hf, hfs, P, -, -, hPcont, hfwd, hbwd⟩
  obtain ⟨atl⟩ := exists_anosov_atlas hC hlam0 hlamμ hμ1 hf hPcont
  let B : ℝ := C * atl.K_max ^ 2 * (1 + atl.M_P)
  let C_G : ℝ := B * (4 * B / (1 - lam) + 1 / (1 - lam / μ) + 1 / (1 - lam))
  have hCG_pos : 0 < C_G := by
    have : 0 < 1 - lam := sub_pos.mpr hlam1
    have : 0 < 1 - lam / μ := sub_pos.mpr ((div_lt_one hμ0).mpr hlamμ)
    have : 0 < B := by have := atl.hK_max; have := atl.hM_P1; positivity
    positivity
  let δ₀ : ℝ := min (min atl.r_min atl.δ_P) (min atl.σ_min atl.ρ_min / (2 * C_G * atl.K_max))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min atl.hr_min atl.hδ_P0) (by
    have := atl.hσ_min; have := atl.hρ_min; have := atl.hK_max; positivity)
  exact ⟨δ₀, max 1 (2 * C_G * atl.K_max ^ 2 + 1), μ, hδ₀, le_max_left _ _, hlamμ, hμ1,
    fun x y hxy ↦ exists_localProduct_at_pair hC hlam0 hlamμ hμ1 hf hfs hfwd hbwd atl x y hxy⟩

/-- Existential form of exponentially-decaying single-jump bi-infinite shadowing (local product
structure) for any Anosov diffeomorphism `f` on a compact $C^1$ boundaryless Riemannian
manifold. -/
theorem exists_localProduct_of_isAnosovDiffeo [CompactSpace M]
    {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) :
    ∃ δ₀ C₀ μ : ℝ, 0 < δ₀ ∧ 1 ≤ C₀ ∧ 0 < μ ∧ μ < 1 ∧
      ∀ x y : M, dist x y < δ₀ →
        ∃ w : M,
          (∀ n : ℕ, dist (f^[n] w) (f^[n] x) ≤ C₀ * μ ^ n * dist x y) ∧
          (∀ n : ℕ, dist (f.symm^[n] w) (f.symm^[n] y) ≤ C₀ * μ ^ n * dist x y) := by
  rcases h with ⟨C, lam, hC⟩
  obtain ⟨δ₀, C₀, μ, hδ₀, hC₀, hlamμ, hμ1, hprod⟩ := exists_localProduct_of_isAnosovDiffeoWith hC
  exact ⟨δ₀, C₀, μ, hδ₀, hC₀, hC.rate_pos.trans hlamμ, hμ1, hprod⟩

end

end LocalProduct

section RectifiabilityAndMCGBP

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Bousch Rectifiability for Anosov Diffeomorphisms on the Snowflake Metric**: for any Anosov
diffeomorphism `f` on a compact $C^1$ boundaryless Riemannian manifold `M` and any Hölder exponent
`α ∈ (0, 1]`, there exist `m ≥ 1` and `L ∈ (0, ∞)` such that the amphidynamical pair
`(f⁻ᵐ, fᵐ)` is `L`-rectifiable on `Snowflake α M`. -/
theorem exists_isRectifiableWith_snowflake_of_isAnosovDiffeoWith
    {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam)
    (α : ℝ≥0) [hα0 : Fact (0 < α)] [Fact (α ≤ 1)] :
    ∃ (m : ℕ) (L : ℝ≥0∞), 1 ≤ m ∧ 0 < L ∧ L ≠ ⊤ ∧
      IsRectifiableWith L (snowflakeMap α (f.symm^[m])) (snowflakeMap α (f^[m])) := by
  obtain ⟨δ₀, C₀, μ, hδ₀, hC₀, hlamμ, hμ1, hprod⟩ := exists_localProduct_of_isAnosovDiffeoWith h
  have hμ0 : 0 < μ := h.rate_pos.trans hlamμ
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα0.out
  have htend : Tendsto (fun m : ℕ ↦ 4 * (C₀ * μ ^ m) ^ (α : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ C₀ * μ ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0.le hμ1).const_mul C₀
    have h2 := ((Real.continuous_rpow_const hα_pos.le).continuousAt.tendsto.comp h1).const_mul 4
    rwa [Real.zero_rpow hα_pos.ne', mul_zero] at h2
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  let m : ℕ := max 1 m₀
  have hm_bound : 4 * (C₀ * μ ^ m) ^ (α : ℝ) ≤ 1 := by
    have hspec := hm₀ m (le_max_right 1 m₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec; linarith
  refine ⟨m, ENNReal.ofReal (δ₀ ^ (α : ℝ)), le_max_left _ _,
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ₀ _), ENNReal.ofReal_ne_top, fun x y hxy ↦ ?_⟩
  set x₀ : M := x.ofSnowflake
  set y₀ : M := y.ofSnowflake
  have hdist_lt : dist (f.symm^[m] y₀) (f^[m] x₀) < δ₀ := by
    have h1 : (dist (f^[m] x₀) (f.symm^[m] y₀)) ^ (α : ℝ) < δ₀ ^ (α : ℝ) := by
      rw [snowflakeMap_apply, snowflakeMap_apply, edist_dist, dist_snowflake,
        ofSnowflake_toSnowflake, ofSnowflake_toSnowflake] at hxy
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hδ₀ _)).mp hxy
    rw [dist_comm]; exact lt_of_not_ge fun hge ↦ h1.not_ge (Real.rpow_le_rpow hδ₀.le hge hα_pos.le)
  obtain ⟨w, hfwd_w, hbwd_w⟩ := hprod (f.symm^[m] y₀) (f^[m] x₀) hdist_lt
  let x' : Snowflake α M := toSnowflake (f.symm^[m] w)
  let y' : Snowflake α M := toSnowflake (f^[m] w)
  refine ⟨x', y', by simp [x', y', Function.RightInverse.iterate f.apply_symm_apply m w,
    Function.LeftInverse.iterate f.symm_apply_apply m w], ?_⟩
  set D : ℝ := dist (f^[m] x₀) (f.symm^[m] y₀)
  have hD_eq : dist (f.symm^[m] y₀) (f^[m] x₀) = D := dist_comm _ _
  have hb_step : ∀ {a b : M} {k : ℕ}, m ≤ k → dist a b ≤ C₀ * μ ^ k * D →
      dist a b ^ (α : ℝ) ≤ (C₀ * μ ^ m) ^ (α : ℝ) * D ^ (α : ℝ) := fun {a b k} hmk hab ↦ by
    have hμ_le : μ ^ k ≤ μ ^ m := pow_le_pow_of_le_one hμ0.le hμ1.le hmk
    calc dist a b ^ (α : ℝ) ≤ (C₀ * μ ^ m * D) ^ (α : ℝ) :=
          (Real.rpow_le_rpow dist_nonneg hab hα_pos.le).trans
            (Real.rpow_le_rpow (by positivity) (by gcongr) hα_pos.le)
      _ = (C₀ * μ ^ m) ^ (α : ℝ) * D ^ (α : ℝ) := Real.mul_rpow (by positivity) dist_nonneg
  have h1 : dist x x' ≤ (C₀ * μ ^ m) ^ (α : ℝ) * D ^ (α : ℝ) := by
    rw [dist_snowflake, ofSnowflake_toSnowflake, dist_comm]
    have hb := hbwd_w m; rw [Function.LeftInverse.iterate f.symm_apply_apply m x₀, hD_eq] at hb
    exact hb_step le_rfl hb
  have h2 : dist y y' ≤ (C₀ * μ ^ m) ^ (α : ℝ) * D ^ (α : ℝ) := by
    rw [dist_snowflake, ofSnowflake_toSnowflake, dist_comm]
    have hf := hfwd_w m; rw [Function.RightInverse.iterate f.apply_symm_apply m y₀, hD_eq] at hf
    exact hb_step le_rfl hf
  have h3 : dist (snowflakeMap α (f.symm^[m]) x) (snowflakeMap α (f.symm^[m]) x') ≤
      (C₀ * μ ^ m) ^ (α : ℝ) * D ^ (α : ℝ) := by
    rw [snowflakeMap_apply, snowflakeMap_apply, dist_snowflake, ofSnowflake_toSnowflake,
      ofSnowflake_toSnowflake, ofSnowflake_toSnowflake, dist_comm]
    have hb := hbwd_w (m + m)
    rw [Function.iterate_add_apply, Function.iterate_add_apply,
      Function.LeftInverse.iterate f.symm_apply_apply m x₀, hD_eq] at hb
    exact hb_step (Nat.le_add_right m m) hb
  have h4 : dist (snowflakeMap α (f^[m]) y) (snowflakeMap α (f^[m]) y') ≤
      (C₀ * μ ^ m) ^ (α : ℝ) * D ^ (α : ℝ) := by
    rw [snowflakeMap_apply, snowflakeMap_apply, dist_snowflake, ofSnowflake_toSnowflake,
      ofSnowflake_toSnowflake, ofSnowflake_toSnowflake, dist_comm]
    have hf := hfwd_w (m + m)
    rw [Function.iterate_add_apply, Function.iterate_add_apply,
      Function.RightInverse.iterate f.apply_symm_apply m y₀, hD_eq] at hf
    exact hb_step (Nat.le_add_right m m) hf
  rw [show dist (snowflakeMap α (f^[m]) x) (snowflakeMap α (f.symm^[m]) y) = D ^ (α : ℝ) by
    simp [dist_snowflake, D, x₀, y₀]]
  exact (show dist x x' + dist y y' +
      dist (snowflakeMap α (f.symm^[m]) x) (snowflakeMap α (f.symm^[m]) x') +
      dist (snowflakeMap α (f^[m]) y) (snowflakeMap α (f^[m]) y') ≤
      (4 * (C₀ * μ ^ m) ^ (α : ℝ)) * D ^ (α : ℝ) by linarith).trans
    (mul_le_of_le_one_left (Real.rpow_nonneg dist_nonneg _) hm_bound)

/-- Existential form of `Dynamics.exists_isRectifiableWith_snowflake_of_isAnosovDiffeoWith`. -/
theorem exists_isRectifiableWith_snowflake_of_isAnosovDiffeo
    {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) (α : ℝ≥0) [Fact (0 < α)] [Fact (α ≤ 1)] :
    ∃ (m : ℕ) (L : ℝ≥0∞), 1 ≤ m ∧ 0 < L ∧ L ≠ ⊤ ∧
      IsRectifiableWith L (snowflakeMap α (f.symm^[m])) (snowflakeMap α (f^[m])) := by
  rcases h with ⟨C, lam, hC⟩; exact exists_isRectifiableWith_snowflake_of_isAnosovDiffeoWith hC α

/-- **Hölder Mañé Coboundary Lemma for Anosov Diffeomorphisms**: for any Anosov diffeomorphism `f`
on a nonempty compact $C^1$ boundaryless Riemannian manifold `M` and any Hölder exponent
`α ∈ (0, 1]`, there exist uniform constants `K, K' ≥ 1` such that every `u : HolderSpace α M ℝ`
admits a normalized `α`-Hölder coboundary `v` (`v x₀ = 0`) satisfying
`minErgodicAvg f u ≤ u x + v (f x) - v x` for all `x : M`. -/
theorem exists_coboundary_holder_sub_minErgodicAvg_of_isAnosovDiffeo
    [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) (α : ℝ≥0) [Fact (0 < α)] [Fact (α ≤ 1)] :
    ∃ K K' : ℝ≥0, 1 ≤ K ∧ 1 ≤ K' ∧
      ∀ (u : TauCeti.HolderSpace α M ℝ) (x₀ : M),
        ∃ v : TauCeti.HolderSpace α M ℝ,
          nnHolderNorm α (v : M → ℝ) ≤ K * nnHolderNorm α (u : M → ℝ) ∧
          ‖v‖ ≤ (K' : ℝ) * ‖u‖ ∧ v x₀ = 0 ∧
          ∀ x : M, minErgodicAvg f (u : M → ℝ) ≤ u x + v (f x) - v x := by
  obtain ⟨L_f, hf_lip⟩ := h.exists_lipschitzWith
  obtain ⟨L_inv, hinv_lip⟩ := h.exists_lipschitzWith_symm
  obtain ⟨m, L, hm, hL0, -, hrect⟩ := exists_isRectifiableWith_snowflake_of_isAnosovDiffeo h α
  exact exists_coboundary_holder_sub_minErgodicAvg f hf_lip hinv_lip hm hL0 hrect

/-- **MCGBP for Anosov Diffeomorphisms**: every Anosov diffeomorphism `f` on a nonempty compact
$C^1$ boundaryless Riemannian manifold `M` satisfies the Mañé--Conze--Guivarc'h--Bousch property
with iterate `K = 1` at every Hölder exponent `α ∈ (0, 1]`. -/
theorem exists_mcgbp_of_isAnosovDiffeo
    [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ u : TauCeti.HolderSpace α M ℝ,
      ∃ v : TauCeti.HolderSpace α M ℝ, ∀ x : M,
        0 ≤ ((K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, u (f^[i] x)) -
          v (f^[K] x) + v x - minErgodicAvg f (u : M → ℝ) := by
  have : Fact (0 < α) := ⟨hα0⟩; have : Fact (α ≤ 1) := ⟨hα1⟩
  obtain ⟨_, _, _, _, hcob⟩ := exists_coboundary_holder_sub_minErgodicAvg_of_isAnosovDiffeo h α
  obtain ⟨x₀⟩ := ‹Nonempty M›
  refine ⟨1, le_rfl, fun u ↦ ?_⟩
  obtain ⟨v, -, -, -, hv⟩ := hcob u x₀
  refine ⟨-v, fun x ↦ ?_⟩
  have hneg : ∀ y : M, (-v : TauCeti.HolderSpace α M ℝ) y = -v y := fun _ ↦ rfl
  simp only [Nat.cast_one, inv_one, one_mul, Finset.range_one, Finset.sum_singleton,
    Function.iterate_zero_apply, Function.iterate_one, hneg]
  linarith [hv x]

end RectifiabilityAndMCGBP

end Dynamics
