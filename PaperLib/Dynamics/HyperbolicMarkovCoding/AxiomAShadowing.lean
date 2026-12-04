/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomADiffeo
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters

import PaperLib.Dynamics.HyperbolicMarkovCoding.ChartShadowing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Hyperbolic Shadowing, Periodic Closing, and Canonical Coordinates for Axiom A Diffeomorphisms

This module proves the hyperbolic shadowing and periodic closing lemma on any compact uniformly
hyperbolic invariant set $\Lambda$ of a $C^1$ diffeomorphism $f$ on a boundaryless $C^1$ Riemannian
manifold via a 1-step adapted-norm Picard contraction in local charts, and deduces canonical
coordinates, two-sided shadowing, and the topological Anosov property on the nonwandering set
$\Omega(f)$ of every Smale Axiom A diffeomorphism.

## Main declarations

- `Dynamics.exists_shadowing_of_isUniformlyHyperbolicSetWith`,
  `Dynamics.exists_shadowing_of_isUniformlyHyperbolicSet`: hyperbolic shadowing and periodic closing
  on any compact uniformly hyperbolic invariant set $\Lambda$.
- `Dynamics.hasCanonicalCoordinates_restrict_nonwanderingSet_of_isAxiomADiffeo`: canonical
  coordinates on $\Omega(f)$ for any Axiom A diffeomorphism.
- `Dynamics.isTopologicalAnosov_restrict_nonwanderingSet_of_isAxiomADiffeo`,
  `Dynamics.hasTwoSidedShadowing_restrict_nonwanderingSet_of_isAxiomADiffeo`: topological Anosov
  structure and two-sided shadowing on $\Omega(f)$ for any Axiom A diffeomorphism.
-/

@[expose] public section

open Bundle Filter Manifold Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Local chart atlas, uniform Lipschitz remainder, and adapted chart seminorms -/

section ChartShadowing

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma exists_uniform_fderiv_lip_radius {U S : Set E} {g : E → E}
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
    refine ⟨min σ₁ σ₂ / 3, by positivity, fun w hw ↦ hU₁ ?_, fun w hw ↦ ?_⟩
    · rw [Metric.mem_closedBall] at hw; rw [Metric.mem_ball]
      linarith [div_le_div_of_nonneg_right (min_le_left σ₁ σ₂) (by norm_num : (0 : ℝ) ≤ 3)]
    · rw [← dist_eq_norm]; rw [Metric.mem_closedBall] at hw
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
  have huS : u ∈ S := ht_sub u hut; simp only [huS, ↓reduceDIte] at hcu
  have hσ_le : σ ≤ σ_of u huS := by
    have hne : t.Nonempty := ⟨u, hut⟩; simp only [σ, hne, ↓reduceDIte]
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
    have hfd_hfun : fderiv ℝ hfun w = fderiv ℝ g w - fderiv ℝ g c :=
      (hgw.hasFDerivAt.sub (fderiv ℝ g c).hasFDerivAt).fderiv
    rw [hfd_hfun]
    calc ‖fderiv ℝ g w - fderiv ℝ g c‖
        = ‖(fderiv ℝ g w - fderiv ℝ g u) - (fderiv ℝ g c - fderiv ℝ g u)‖ := by
            rw [sub_sub_sub_cancel_right]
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

private structure ShadChart (z : M) where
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

private lemma extChartAt_dist_le_of_ball_shad [IsRiemannianManifold I M]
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

private noncomputable def shadChartAt [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] (z : M) : ShadChart (I := I) z :=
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
    let K : ℝ := max 1 (max (max C₁ C₂) (C₃ : ℝ))
    have hC₁K : C₁ ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hC₂K : C₂ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hC₃K : (C₃ : ℝ) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨R₂, hR₂, hR₂_map⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_extChartAt (I := I) z) ρ (by positivity)
    let r : ℝ := min (R₁ / 8) (R₂ / 3)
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
    exact ⟨⟨r, ρ, K, lt_min (by positivity) (by positivity), by positivity, le_max_left _ _,
      fun p hp ↦ (hR₁_prop p (h7r hp)).1,
      fun p hp ↦ (hR₁_prop p (h7r hp)).2.1.le.trans hC₁K,
      fun p hp ↦ (hR₁_prop p (h7r hp)).2.2.le.trans hC₂K,
      fun p hp q hq ↦ extChartAt_dist_le_of_ball_shad (lt_min (by positivity) (by positivity))
        (le_max_left _ _)
        (fun x hx ↦ (hR₁_prop x (h7r (Metric.ball_subset_closedBall hx))).1)
        (fun x hx ↦ (hR₁_prop x (h7r (Metric.ball_subset_closedBall hx))).2.1.le.trans hC₁K)
        hp hq,
      fun u hu ↦ hρ₂_tgt (h3ρ₂ hu),
      fun u hu v hv ↦ (hlip_symm.dist_le_mul u (h3ρ₁ hu) v (h3ρ₁ hv)).trans
        (mul_le_mul_of_nonneg_right hC₃K dist_nonneg),
      fun p hp ↦ by
        rw [Metric.mem_closedBall] at hp; rw [Metric.mem_ball]; dsimp only [r] at hp
        exact hR₂_map (by linarith [min_le_right (R₁ / 8) (R₂ / 3)])⟩⟩

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_iterate_shad {f : M → M} (hf : ContMDiff I I 1 f) (n : ℕ) :
    ContMDiff I I 1 (f^[n]) := by
  induction n with
  | zero => exact contMDiff_id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hf

omit [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma mfderiv_symm_comp_mfderiv_shad {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x : M) :
    (mfderiv I I f.symm (f x)).comp (mfderiv I I f x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [← mfderiv_comp x ((hfs (f x)).mdifferentiableAt one_ne_zero)
    ((hf x).mdifferentiableAt one_ne_zero), show (f.symm : M → M) ∘ f = id from
      funext f.symm_apply_apply, mfderiv_id]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private lemma fderiv_chart_comp_eq_shad [I.Boundaryless] {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    {a b z : M} (ha : z ∈ (chartAt H a).source) (hb : f z ∈ (chartAt H b).source) (v : E) :
    fderiv ℝ (fun u ↦ extChartAt I b (f ((extChartAt I a).symm u))) (extChartAt I a z) v =
      (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f z) hb
        (mfderiv I I f z
          (((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha).symm v)) := by
  have hfd := ((hf z).mdifferentiableAt one_ne_zero).hasMFDerivAt.hasFDerivWithinAt_of_mem_source
    ha hb
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hfd
  have ha' : z ∈ (trivializationAt E (TangentSpace I) a).baseSet := ha
  have hb' : f z ∈ (trivializationAt E (TangentSpace I) b).baseSet := hb
  have hsymm_triv : mfderivWithin 𝓘(ℝ, E) I (extChartAt I a).symm univ (extChartAt I a z) v =
      ((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha').symm v := by
    have hs := DFunLike.congr_fun (TangentBundle.symmL_trivializationAt (I := I) ha) v
    rw [ModelWithCorners.range_eq_univ] at hs
    exact hs.symm.trans (congrFun (Trivialization.symm_continuousLinearEquivAt_eq
      (e := trivializationAt E (TangentSpace I) a) (R := ℝ) ha') v).symm
  have hφ_triv : ∀ w : TangentSpace I (f z), mfderiv I 𝓘(ℝ, E) (extChartAt I b) (f z) w =
      (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f z) hb' w := fun w ↦
    (DFunLike.congr_fun
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hb) w).symm.trans
      (congrFun (Trivialization.coe_continuousLinearEquivAt_eq
        (e := trivializationAt E (TangentSpace I) b) (R := ℝ) hb') w).symm
  change fderiv ℝ (extChartAt I b ∘ f ∘ (extChartAt I a).symm) (extChartAt I a z) v = _
  rw [DFunLike.congr_fun hfd.fderiv v]
  change mfderiv I 𝓘(ℝ, E) (extChartAt I b) (f z)
    (mfderiv I I f z (mfderivWithin 𝓘(ℝ, E) I (extChartAt I a).symm univ (extChartAt I a z) v)) = _
  rw [hsymm_triv, hφ_triv]

private lemma continuousOn_finset_sum_shad {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {S : Set X} {F : ι → X → ℝ} (hF : ∀ i ∈ s, ContinuousOn (F i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, F i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    exact ((hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr
      fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma continuousOn_norm_mfderiv_iter_proj
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {g : M → M} (hg : ContMDiff I I 1 g) {a : M} {K : Set M}
    (hK_src : K ⊆ (chartAt H a).source)
    {Q : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hQcont : ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (Q x)) K) :
    ContinuousOn
      (fun p : M × E ↦ ‖mfderiv I I g p.1
        (Q p.1 ((trivializationAt E (TangentSpace I) a).symmL ℝ p.1 p.2))‖)
      (K ×ˢ (univ : Set E)) := by
  have hQv : ContinuousOn
      (fun p : M × E ↦ TotalSpace.mk' E p.1
        (Q p.1 ((trivializationAt E (TangentSpace I) a).symmL ℝ p.1 p.2)))
      (K ×ˢ (univ : Set E)) := by
    intro ⟨x₀, v₀⟩ hx₀
    have hx₀K : x₀ ∈ K := hx₀.1
    let e := trivializationAt E (TangentSpace I) a
    let eH := trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) a
    have hQloc : ContinuousWithinAt
        (fun x : M ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
          a x a x (Q x)) K x₀ := by
      have h1 := (eH.continuousOn.comp hQcont fun x hx ↦
        eH.mem_source.mpr ⟨hK_src hx, hK_src hx⟩) x₀ hx₀K
      exact (continuous_snd.continuousAt.comp_continuousWithinAt h1).congr (fun _ _ ↦ rfl) rfl
    have hQloc_prod : ContinuousWithinAt
        (fun p : M × E ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
          a p.1 a p.1 (Q p.1)) (K ×ˢ (univ : Set E)) (x₀, v₀) :=
      ContinuousWithinAt.comp (g := fun x ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I)
        E (TangentSpace I) a x a x (Q x)) (f := Prod.fst) hQloc
        continuous_fst.continuousWithinAt (fun _ hp ↦ hp.1)
    have hsymm : ContinuousWithinAt
        (fun p : M × E ↦ e.toOpenPartialHomeomorph.symm
          (p.1, ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            a p.1 a p.1 (Q p.1) p.2)) (K ×ˢ (univ : Set E)) (x₀, v₀) :=
      (e.continuousAt_symm (e.mem_target.mpr (hK_src hx₀K))).comp_continuousWithinAt
        (continuousWithinAt_fst.prodMk (hQloc_prod.clm_apply continuousWithinAt_snd))
    have heval : ∀ (x : M) (hx : x ∈ K) (v : E),
        e.toOpenPartialHomeomorph.symm
          (x, ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            a x a x (Q x) v) = TotalSpace.mk' E x (Q x (e.symmL ℝ x v)) := fun x hx v ↦ by
      have hb : x ∈ e.baseSet := hK_src hx
      have hfwd : e (TotalSpace.mk' E x (Q x (e.symmL ℝ x v))) =
          (x, ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            a x a x (Q x) v) := by
        refine Prod.ext (e.coe_fst (e.mem_source.mpr hb)) ?_
        rw [ContinuousLinearMap.inCoordinates_eq hb hb]
        change (e (TotalSpace.mk' E x (Q x (e.symmL ℝ x v)))).2 =
          e.continuousLinearEquivAt ℝ x hb (Q x ((e.continuousLinearEquivAt ℝ x hb).symm v))
        rw [congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ) e hb),
          congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ) e hb),
          e.continuousLinearMapAt_apply_of_mem (R := ℝ) hb]
      rw [← hfwd]; exact e.left_inv (e.mem_source.mpr hb)
    exact hsymm.congr (fun p hp ↦ (heval p.1 hp.1 p.2).symm) (heval x₀ hx₀K v₀).symm
  exact (TauCeti.continuous_norm_bundle E (TangentSpace I)).comp_continuousOn
    ((hg.contMDiff_tangentMap (m := 0) (by norm_num)).continuous.comp_continuousOn hQv)

omit [RiemannianBundle fun x : M ↦ TangentSpace I x] in
private lemma exists_uniform_chart_seminorm_delta [FiniteDimensional ℝ E]
    {K : Set M} (hK : IsCompact K) {a : M}
    {nrm : ∀ x : M, TangentSpace I x → ℝ}
    (hnrm_cont : ContinuousOn
      (fun p : M × E ↦ nrm p.1 ((trivializationAt E (TangentSpace I) a).symmL ℝ p.1 p.2))
      (K ×ˢ (univ : Set E)))
    (hnrm_smul : ∀ (x : M) (t : ℝ) (v : TangentSpace I x), 0 ≤ t → nrm x (t • v) = t * nrm x v)
    (hnrm_zero : ∀ x : M, nrm x 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → ∀ v : E,
      |nrm x ((trivializationAt E (TangentSpace I) a).symmL ℝ x v) -
       nrm y ((trivializationAt E (TangentSpace I) a).symmL ℝ y v)| ≤ η * ‖v‖ := by
  let F : M × E → ℝ := fun p ↦ nrm p.1 ((trivializationAt E (TangentSpace I) a).symmL ℝ p.1 p.2)
  have huc : UniformContinuousOn F (K ×ˢ Metric.closedBall (0 : E) 1) :=
    (hK.prod (isCompact_closedBall (0 : E) 1)).uniformContinuousOn_of_continuous
      (hnrm_cont.mono (Set.prod_mono Subset.rfl (Set.subset_univ _)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ, hδ_pos, fun x hx y hy hxy v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp [hnrm_zero]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := ‖v‖⁻¹ • v
    have hu_mem : u ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hvpos.ne']
    have hu_bound : |F (x, u) - F (y, u)| < η := by
      simpa only [Real.dist_eq] using hδ (x, u) ⟨hx, hu_mem⟩ (y, u) ⟨hy, hu_mem⟩
        (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxy)
    have hv_eq : v = ‖v‖ • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
    have hFx : F (x, v) = ‖v‖ * F (x, u) := by
      dsimp only [F]; conv_lhs => rw [hv_eq, map_smul, hnrm_smul x ‖v‖ _ hvpos.le]
    have hFy : F (y, v) = ‖v‖ * F (y, u) := by
      dsimp only [F]; conv_lhs => rw [hv_eq, map_smul, hnrm_smul y ‖v‖ _ hvpos.le]
    change |F (x, v) - F (y, v)| ≤ η * ‖v‖
    rw [hFx, hFy, ← mul_sub, abs_mul, abs_of_nonneg hvpos.le, mul_comm η ‖v‖]
    exact mul_le_mul_of_nonneg_left hu_bound.le hvpos.le

private lemma exists_adapted_seminorms_shad
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M ≃ₜ M} {Λ : Set M} {C lam : ℝ}
    (hinvΛ : ⇑f '' Λ = Λ) (hC : 1 ≤ C) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPidem : ∀ x ∈ Λ, (P x).comp (P x) = P x)
    (hPinv : ∀ x ∈ Λ, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (hPcont : ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) Λ)
    (hfwd : ∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    (hbwd : ∀ x ∈ Λ, ∀ (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    {M_P : ℝ} (hM_P : 1 ≤ M_P) (hP_op : ∀ x ∈ Λ, ∀ v : TangentSpace I x, ‖P x v‖ ≤ M_P * ‖v‖) :
    ∃ (θ_ad A_ad : ℝ) (sNorm uNorm : ∀ x : M, TangentSpace I x → ℝ),
      0 < θ_ad ∧ θ_ad < 1 ∧ 0 < A_ad ∧
      (∀ x v, 0 ≤ sNorm x v) ∧
      (∀ x t v, 0 ≤ t → sNorm x (t • v) = t * sNorm x v) ∧
      (∀ x t v, 0 ≤ t → uNorm x (t • v) = t * uNorm x v) ∧
      (∀ x v, sNorm x (-v) = sNorm x v) ∧ (∀ x v, uNorm x (-v) = uNorm x v) ∧
      (∀ x v w, sNorm x (v + w) ≤ sNorm x v + sNorm x w) ∧
      (∀ x v w, uNorm x (v + w) ≤ uNorm x v + uNorm x w) ∧
      (∀ x v, ‖v‖ ≤ sNorm x v + uNorm x v) ∧
      (∀ x ∈ Λ, ∀ v, sNorm x (P x v) = sNorm x v) ∧
      (∀ x ∈ Λ, ∀ v, uNorm x (v - P x v) = uNorm x v) ∧
      (∀ x ∈ Λ, ∀ v, sNorm x (v - P x v) = 0) ∧
      (∀ x ∈ Λ, ∀ v, uNorm x (P x v) = 0) ∧
      (∀ x ∈ Λ, ∀ v, sNorm x v ≤ A_ad * ‖v‖) ∧
      (∀ x ∈ Λ, ∀ v, uNorm x v ≤ A_ad * ‖v‖) ∧
      (∀ x ∈ Λ, ∀ v, sNorm (f x) (mfderiv I I f x v) ≤ θ_ad * sNorm x v) ∧
      (∀ x ∈ Λ, ∀ v, uNorm (f.symm x) (mfderiv I I f.symm x v) ≤ θ_ad * uNorm x v) ∧
      (∀ (a : M) (K : Set M), K ⊆ Λ → K ⊆ (chartAt H a).source →
        ContinuousOn
          (fun p : M × E ↦ sNorm p.1 ((trivializationAt E (TangentSpace I) a).symmL ℝ p.1 p.2))
          (K ×ˢ (univ : Set E)) ∧
        ContinuousOn
          (fun p : M × E ↦ uNorm p.1 ((trivializationAt E (TangentSpace I) a).symmL ℝ p.1 p.2))
          (K ×ˢ (univ : Set E))) := by
  let μ : ℝ := (lam + 1) / 2
  have hlamμ : lam < μ := by dsimp [μ]; linarith
  have hμ0 : 0 < μ := hlam0.trans hlamμ
  have hμ1 : μ < 1 := by dsimp [μ]; linarith
  have hratio0 : 0 ≤ lam / μ := div_nonneg hlam0.le hμ0.le
  have hratio1 : lam / μ < 1 := (div_lt_one hμ0).mpr hlamμ
  have htend_ratio : Tendsto (fun m : ℕ ↦ C * (lam / μ) ^ m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1)
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp htend_ratio).2 ((1 - μ) / 2) (by linarith)).exists
  let N_ad : ℕ := max 1 N₀
  have hNad_pos : 1 ≤ N_ad := le_max_left 1 N₀
  have hNad_bound : C * (lam / μ) ^ N_ad < (1 - μ) / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hratio0 hratio1.le (le_max_right 1 N₀)) (by linarith)) hN₀
  let θ_ad : ℝ := (1 + μ) / 2
  let S_geo : ℝ := ∑ j ∈ Finset.range N_ad, (lam / μ) ^ j
  have hSgeo_pos : 0 < S_geo := by
    have h1 : (1 : ℝ) ≤ S_geo := by
      simpa using Finset.single_le_sum (f := fun j ↦ (lam / μ) ^ j)
        (fun j _ ↦ pow_nonneg hratio0 j) (Finset.mem_range.mpr hNad_pos)
    linarith
  let A_ad : ℝ := C * S_geo * (1 + M_P)
  let sNorm : ∀ x : M, TangentSpace I x → ℝ := fun x v ↦
    ∑ j ∈ Finset.range N_ad, μ⁻¹ ^ j * ‖mfderiv I I (f^[j]) x (P x v)‖
  let uNorm : ∀ x : M, TangentSpace I x → ℝ := fun x v ↦
    ∑ j ∈ Finset.range N_ad, μ⁻¹ ^ j * ‖mfderiv I I (f.symm^[j]) x (v - P x v)‖
  have hsNorm_ge : ∀ x v, ‖P x v‖ ≤ sNorm x v := fun x v ↦ by
    have hle := Finset.single_le_sum (f := fun j ↦ μ⁻¹ ^ j * ‖mfderiv I I (f^[j]) x (P x v)‖)
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr hNad_pos)
    have h0eq : μ⁻¹ ^ 0 * ‖mfderiv I I (f^[0]) x (P x v)‖ = ‖P x v‖ := by
      simp only [pow_zero, one_mul, Function.iterate_zero, mfderiv_id]; rfl
    exact h0eq ▸ hle
  have huNorm_ge : ∀ x v, ‖v - P x v‖ ≤ uNorm x v := fun x v ↦ by
    have hle := Finset.single_le_sum
      (f := fun j ↦ μ⁻¹ ^ j * ‖mfderiv I I (f.symm^[j]) x (v - P x v)‖)
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr hNad_pos)
    have h0eq : μ⁻¹ ^ 0 * ‖mfderiv I I (f.symm^[0]) x (v - P x v)‖ = ‖v - P x v‖ := by
      simp only [pow_zero, one_mul, Function.iterate_zero, mfderiv_id]; rfl
    exact h0eq ▸ hle
  have hQcont : ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x
      (ContinuousLinearMap.id ℝ (TangentSpace I x) - P x)) Λ := by
    intro x₀ hx₀
    rw [continuousWithinAt_hom_bundle]
    have hP₀ := (continuousWithinAt_hom_bundle _ _).mp (hPcont x₀ hx₀)
    refine ⟨continuousWithinAt_id,
      ((continuousWithinAt_const (b := ContinuousLinearMap.id ℝ E)).sub
        hP₀.2).congr_of_eventuallyEq ?_ ?_⟩
    · filter_upwards
        [nhdsWithin_le_nhds ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))]
        with x hx
      ext v; have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := hx
      simp only [ContinuousLinearMap.inCoordinates_eq hbase hbase, FunLike.coe_sub,
        Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
    · ext v
      have hbase : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := mem_chart_source H x₀
      simp only [ContinuousLinearMap.inCoordinates_eq hbase hbase, FunLike.coe_sub,
        Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  have hstep_alg : ∀ {a : ℕ → ℝ} {w : ℝ}, 0 ≤ w → a 0 = w →
      w ≤ ∑ j ∈ Finset.range N_ad, a j → a N_ad ≤ C * (lam / μ) ^ N_ad * w →
      μ * (∑ j ∈ Finset.range N_ad, a (j + 1)) ≤ θ_ad * (∑ j ∈ Finset.range N_ad, a j) := by
    intro a w hw ha0 hwle haN
    have htele : ∑ j ∈ Finset.range N_ad, a (j + 1) =
        (∑ j ∈ Finset.range N_ad, a j) - w + a N_ad := by
      have h1 := Finset.sum_range_succ a N_ad; have h2 := Finset.sum_range_succ' a N_ad; linarith
    have hlt : μ * (C * (lam / μ) ^ N_ad) ≤ (1 - μ) / 2 := by
      have hnn : 0 ≤ C * (lam / μ) ^ N_ad := by positivity
      nlinarith [hNad_bound]
    have hlast : μ * a N_ad ≤ ((1 - μ) / 2) * w :=
      ((mul_le_mul_of_nonneg_left haN hμ0.le).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hlt hw)
    rw [htele]; dsimp only [θ_ad]; nlinarith
  have hmf_succ : ∀ (g : M → M), ContMDiff I I 1 g → ∀ (j : ℕ) (x : M),
      mfderiv I I (g^[j + 1]) x = (mfderiv I I (g^[j]) (g x)).comp (mfderiv I I g x) :=
    fun g hg j x ↦ by
      rw [Function.iterate_succ]
      exact mfderiv_comp x ((contMDiff_iterate_shad hg j _).mdifferentiableAt one_ne_zero)
        ((hg x).mdifferentiableAt one_ne_zero)
  refine ⟨θ_ad, A_ad, sNorm, uNorm, by dsimp [θ_ad]; linarith, by dsimp [θ_ad]; linarith,
    by positivity,
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity,
    fun x t v ht ↦ by
      dsimp only [sNorm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [map_smul, map_smul, norm_smul, Real.norm_of_nonneg ht]; ring,
    fun x t v ht ↦ by
      dsimp only [uNorm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [map_smul, ← smul_sub, map_smul, norm_smul, Real.norm_of_nonneg ht]; ring,
    fun x v ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [map_neg, map_neg, norm_neg],
    fun x v ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_neg, show -v - -P x v = -(v - P x v) by abel, map_neg, norm_neg],
    fun x v w ↦ by
      dsimp only [sNorm]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun _ _ ↦ ?_
      rw [map_add, map_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity),
    fun x v w ↦ by
      dsimp only [uNorm]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun _ _ ↦ ?_
      rw [map_add, show v + w - (P x v + P x w) = (v - P x v) + (w - P x w) by abel,
        map_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity),
    fun x v ↦ by
      have htri := norm_add_le (P x v) (v - P x v); rw [add_sub_cancel] at htri
      linarith [hsNorm_ge x v, huNorm_ge x v],
    fun x hx v ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [show P x (P x v) = P x v from DFunLike.congr_fun (hPidem x hx) v],
    fun x hx v ↦ Finset.sum_congr rfl fun _ _ ↦ by
      have h0 : P x (v - P x v) = 0 := by
        rw [map_sub, show P x (P x v) = P x v from DFunLike.congr_fun (hPidem x hx) v, sub_self]
      rw [h0, sub_zero],
    fun x hx v ↦ Finset.sum_eq_zero fun _ _ ↦ by
      have h0 : P x (v - P x v) = 0 := by
        rw [map_sub, show P x (P x v) = P x v from DFunLike.congr_fun (hPidem x hx) v, sub_self]
      rw [h0, map_zero, norm_zero, mul_zero],
    fun x hx v ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [show P x (P x v) = P x v from DFunLike.congr_fun (hPidem x hx) v,
        sub_self, map_zero, norm_zero, mul_zero],
    fun x hx v ↦ ?_, fun x hx v ↦ ?_, fun x hx v ↦ ?_, fun x hx v ↦ ?_, fun a K hKΛ hKsrc ↦ ?_⟩
  · have h1 : sNorm x v ≤ C * S_geo * ‖P x v‖ := by
      calc sNorm x v ≤ ∑ j ∈ Finset.range N_ad, μ⁻¹ ^ j * (C * lam ^ j * ‖P x v‖) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hfwd x hx j v) (by positivity)
        _ = C * S_geo * ‖P x v‖ := by
            dsimp only [S_geo]; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [div_eq_mul_inv, mul_pow]; ring
    have h2 := mul_le_mul_of_nonneg_left (hP_op x hx v) (by positivity : 0 ≤ C * S_geo)
    have h3 : C * S_geo * M_P ≤ A_ad := by dsimp [A_ad]; nlinarith
    nlinarith [norm_nonneg v]
  · have h1 : uNorm x v ≤ C * S_geo * ‖v - P x v‖ := by
      calc uNorm x v ≤ ∑ j ∈ Finset.range N_ad, μ⁻¹ ^ j * (C * lam ^ j * ‖v - P x v‖) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbwd x hx j v) (by positivity)
        _ = C * S_geo * ‖v - P x v‖ := by
            dsimp only [S_geo]; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [div_eq_mul_inv, mul_pow]; ring
    have hsub : ‖v - P x v‖ ≤ (1 + M_P) * ‖v‖ := by
      have := (norm_sub_le v (P x v)).trans (add_le_add le_rfl (hP_op x hx v)); linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq
      (by dsimp [A_ad]; ring))
  · have hcomm : P (f x) (mfderiv I I f x v) = mfderiv I I f x (P x v) :=
      (DFunLike.congr_fun (hPinv x hx) v).symm
    have hshift : ∀ j : ℕ, mfderiv I I (f^[j]) (f x) (P (f x) (mfderiv I I f x v)) =
        mfderiv I I (f^[j + 1]) x (P x v) := fun j ↦ by
      rw [hcomm]; exact (DFunLike.congr_fun (hmf_succ f hf j x) (P x v)).symm
    have hsum_eq : sNorm (f x) (mfderiv I I f x v) =
        μ * (∑ j ∈ Finset.range N_ad, μ⁻¹ ^ (j + 1) * ‖mfderiv I I (f^[j + 1]) x (P x v)‖) := by
      dsimp only [sNorm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hshift j, pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hμ0.ne', one_mul]; rfl
    rw [hsum_eq]
    exact hstep_alg (a := fun j ↦ μ⁻¹ ^ j * ‖mfderiv I I (f^[j]) x (P x v)‖) (norm_nonneg _)
      (by simp only [pow_zero, one_mul, Function.iterate_zero, mfderiv_id]; rfl) (hsNorm_ge x v)
      ((mul_le_mul_of_nonneg_left (hfwd x hx N_ad v) (by positivity)).trans_eq
        (by rw [div_eq_mul_inv, mul_pow]; ring))
  · have hfsx_mem : f.symm x ∈ Λ := by
      have hx' : x ∈ ⇑f '' Λ := hinvΛ.symm ▸ hx
      obtain ⟨y, hy, hyx⟩ := hx'; rwa [← hyx, f.symm_apply_apply]
    have hP_symm : mfderiv I I f.symm x (P x v) = P (f.symm x) (mfderiv I I f.symm x v) := by
      have h1 := DFunLike.congr_fun (hPinv (f.symm x) hfsx_mem) (mfderiv I I f.symm x v)
      have h2 := DFunLike.congr_fun (mfderiv_symm_comp_mfderiv_shad (f := f.symm) hfs hf x) v
      have h2' : mfderiv I I f (f.symm x) (mfderiv I I f.symm x v) = v := h2
      have h1' : mfderiv I I f (f.symm x) (P (f.symm x) (mfderiv I I f.symm x v)) =
          P (f (f.symm x)) (mfderiv I I f (f.symm x) (mfderiv I I f.symm x v)) := h1
      rw [h2', f.apply_symm_apply x] at h1'
      have h4 := DFunLike.congr_fun (mfderiv_symm_comp_mfderiv_shad hf hfs (f.symm x))
        (P (f.symm x) (mfderiv I I f.symm x v))
      have h4' : mfderiv I I f.symm (f (f.symm x))
          (mfderiv I I f (f.symm x) (P (f.symm x) (mfderiv I I f.symm x v))) =
          P (f.symm x) (mfderiv I I f.symm x v) := h4
      rw [f.apply_symm_apply x] at h4'
      exact (congrArg (mfderiv I I f.symm x) h1'.symm).trans h4'
    have hcomm : mfderiv I I f.symm x v - P (f.symm x) (mfderiv I I f.symm x v) =
        mfderiv I I f.symm x (v - P x v) := by rw [map_sub, hP_symm]
    have hshift : ∀ j : ℕ, mfderiv I I (f.symm^[j]) (f.symm x)
        (mfderiv I I f.symm x v - P (f.symm x) (mfderiv I I f.symm x v)) =
        mfderiv I I (f.symm^[j + 1]) x (v - P x v) := fun j ↦ by
      rw [hcomm]; exact (DFunLike.congr_fun (hmf_succ f.symm hfs j x) (v - P x v)).symm
    have hsum_eq : uNorm (f.symm x) (mfderiv I I f.symm x v) =
        μ * (∑ j ∈ Finset.range N_ad,
          μ⁻¹ ^ (j + 1) * ‖mfderiv I I (f.symm^[j + 1]) x (v - P x v)‖) := by
      dsimp only [uNorm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hshift j, pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hμ0.ne', one_mul]; rfl
    rw [hsum_eq]
    exact hstep_alg (a := fun j ↦ μ⁻¹ ^ j * ‖mfderiv I I (f.symm^[j]) x (v - P x v)‖)
      (norm_nonneg _)
      (by simp only [pow_zero, one_mul, Function.iterate_zero, mfderiv_id]; rfl) (huNorm_ge x v)
      ((mul_le_mul_of_nonneg_left (hbwd x hx N_ad v) (by positivity)).trans_eq
        (by rw [div_eq_mul_inv, mul_pow]; ring))
  · refine ⟨continuousOn_finset_sum_shad fun j _ ↦ ?_, continuousOn_finset_sum_shad fun j _ ↦ ?_⟩
    · exact continuousOn_const.mul
        (continuousOn_norm_mfderiv_iter_proj (contMDiff_iterate_shad hf j) hKsrc (hPcont.mono hKΛ))
    · exact continuousOn_const.mul
        ((continuousOn_norm_mfderiv_iter_proj (contMDiff_iterate_shad hfs j) hKsrc
          (hQcont.mono hKΛ)).congr fun p _ ↦ by
            simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply])

private lemma exists_proj_bounds_and_uc {Λ : Set M} (hK : IsCompact Λ)
    {ch : ∀ z : M, ShadChart (I := I) z} {s : Finset M} (hs_ne : s.Nonempty)
    (hs_cov : Λ ⊆ ⋃ a ∈ s, Metric.ball a (ch a).r) {K_max : ℝ} (hK_max : 1 ≤ K_max)
    (hK_le : ∀ a ∈ s, (ch a).K ≤ K_max)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPcont : ContinuousOn (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) Λ)
    {η_P : ℝ} (hη_P : 0 < η_P) :
    ∃ (M_P δ_P : ℝ), 1 ≤ M_P ∧ 0 < δ_P ∧
      (∀ x ∈ Λ, ∀ v : TangentSpace I x, ‖P x v‖ ≤ M_P * ‖v‖) ∧
      (∀ a ∈ s, ∀ x ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r),
        ∀ y ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r), dist x y < δ_P →
          ‖ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            a x a x (P x) -
           ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            a y a y (P y)‖ ≤ η_P) := by
  classical
  let Pch : M → M → (E →L[ℝ] E) := fun a x ↦
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) a x a x (P x)
  have hPch_cont : ∀ a : M, ContinuousOn (Pch a) (Λ ∩ Metric.closedBall a (2 * (ch a).r)) := by
    intro a
    have hsub : Λ ∩ Metric.closedBall a (2 * (ch a).r) ⊆ (chartAt H a).source := fun q hq ↦
      (ch a).hsrc (by
        rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hq.2, (ch a).hr])
    let trivH := trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) a
    exact (continuous_snd.comp_continuousOn <| trivH.continuousOn.comp
      (hPcont.mono Set.inter_subset_left) fun q hq ↦
        trivH.mem_source.mpr ⟨hsub hq, hsub hq⟩).congr fun _ _ ↦ rfl
  have hloc : ∀ a ∈ s, ∃ (B δ : ℝ), 1 ≤ B ∧ 0 < δ ∧
      (∀ x ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r), ‖Pch a x‖ ≤ B) ∧
      (∀ x ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r),
        ∀ y ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r),
          dist x y < δ → ‖Pch a x - Pch a y‖ ≤ η_P) := by
    intro a _
    have hcomp : IsCompact (Λ ∩ Metric.closedBall a (2 * (ch a).r)) :=
      hK.inter_right Metric.isClosed_closedBall
    obtain ⟨B₀, hB₀⟩ := hcomp.exists_bound_of_continuousOn (hPch_cont a)
    obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (hcomp.uniformContinuousOn_of_continuous (hPch_cont a)) η_P hη_P
    exact ⟨max 1 B₀, δ₀, le_max_left _ _, hδ₀, fun x hx ↦ (hB₀ x hx).trans (le_max_right _ _),
      fun x hx y hy hxy ↦ by rw [← dist_eq_norm]; exact (huc x hx y hy hxy).le⟩
  choose B_of δ_of hB_one hδ_pos hB_le hδ_le using hloc
  let M₀ : ℝ := s.attach.sup' (Finset.attach_nonempty_iff.mpr hs_ne) fun a ↦ B_of a.1 a.2
  let δ_P : ℝ := s.attach.inf' (Finset.attach_nonempty_iff.mpr hs_ne) fun a ↦ δ_of a.1 a.2
  have hM₀ : 1 ≤ M₀ := by
    obtain ⟨a₀, ha₀⟩ := hs_ne
    exact (hB_one a₀ ha₀).trans
      (Finset.le_sup' (f := fun b : s ↦ B_of b.1 b.2) (Finset.mem_attach s ⟨a₀, ha₀⟩))
  have hδP0 : 0 < δ_P := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hδ_pos a.1 a.2
  refine ⟨K_max ^ 2 * M₀, δ_P, by nlinarith [one_le_pow₀ hK_max (n := 2)], hδP0,
    fun x hx v ↦ ?_, fun a ha x hx y hy hxy ↦ ?_⟩
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hs_cov hx)
    have hx_cb : x ∈ Metric.closedBall a (2 * (ch a).r) := by
      rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp hxa, (ch a).hr]
    have hx_7r : x ∈ Metric.closedBall a (7 * (ch a).r) := by
      rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp hxa, (ch a).hr]
    have hx_src : x ∈ (chartAt H a).source := (ch a).hsrc hx_7r
    set Ja := (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ x hx_src
    have hPx : P x v = Ja.symm (Pch a x (Ja v)) := by
      have ha' : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := hx_src
      rw [show Pch a x = (Ja : TangentSpace I x →L[ℝ] E).comp
        ((P x).comp (Ja.symm : E →L[ℝ] TangentSpace I x)) from
          ContinuousLinearMap.inCoordinates_eq ha' ha']
      simp [ContinuousLinearEquiv.symm_apply_apply]
    have hJa : ‖Ja v‖ ≤ K_max * ‖v‖ := by
      rw [congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
        (trivializationAt E (TangentSpace I) a) hx_src) v]
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right (((ch a).htriv x hx_7r).trans (hK_le a ha)) (norm_nonneg v))
    have hJa_symm : ∀ w : E, ‖Ja.symm w‖ ≤ K_max * ‖w‖ := fun w ↦ by
      rw [congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ)
        (trivializationAt E (TangentSpace I) a) hx_src) w]
      exact (ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul_of_nonneg_right (((ch a).hsymmL x hx_7r).trans (hK_le a ha)) (norm_nonneg w))
    have hPa : ‖Pch a x‖ ≤ M₀ := (hB_le a ha x ⟨hx, hx_cb⟩).trans
      (Finset.le_sup' (f := fun b : s ↦ B_of b.1 b.2) (Finset.mem_attach s ⟨a, ha⟩))
    rw [hPx]
    calc ‖Ja.symm (Pch a x (Ja v))‖ ≤ K_max * ‖Pch a x (Ja v)‖ := hJa_symm _
      _ ≤ K_max * (M₀ * ‖Ja v‖) := mul_le_mul_of_nonneg_left ((Pch a x |>.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hPa (norm_nonneg _))) (by linarith)
      _ ≤ K_max * (M₀ * (K_max * ‖v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJa (by linarith)) (by linarith)
      _ = K_max ^ 2 * M₀ * ‖v‖ := by ring
  · exact hδ_le a ha x hx y hy <| hxy.trans_le
      (Finset.inf'_le (f := fun b : s ↦ δ_of b.1 b.2) (Finset.mem_attach s ⟨a, ha⟩))

private lemma exists_chart_pair_fderiv_controls [I.Boundaryless] {Λ : Set M} (hK : IsCompact Λ)
    {ch : ∀ z : M, ShadChart (I := I) z} {s : Finset M} (hs_ne : s.Nonempty)
    {g : M ≃ₜ M} (hg : ContMDiff I I 1 g) {ε_lip : ℝ} (hε : 0 < ε_lip) :
    ∃ (σ M_dg : ℝ), 0 < σ ∧ 1 ≤ M_dg ∧ ∀ a ∈ s, ∀ b ∈ s,
      ∀ c ∈ (extChartAt I a '' (Λ ∩ Metric.closedBall a (2 * (ch a).r))) ∩
          ((extChartAt I a).symm ⁻¹' (g ⁻¹' Metric.closedBall b (2 * (ch b).r))),
        ‖fderiv ℝ (fun u ↦ extChartAt I b (g ((extChartAt I a).symm u))) c‖ ≤ M_dg ∧
        Metric.closedBall c σ ⊆
          (extChartAt I a).target ∩ ((extChartAt I a).symm ⁻¹' (g ⁻¹' (chartAt H b).source)) ∧
        ∀ v₁ ∈ Metric.closedBall (0 : E) σ, ∀ v₂ ∈ Metric.closedBall (0 : E) σ,
          ‖(extChartAt I b (g ((extChartAt I a).symm (c + v₁))) -
              extChartAt I b (g ((extChartAt I a).symm c)) -
              fderiv ℝ (fun u ↦ extChartAt I b (g ((extChartAt I a).symm u))) c v₁) -
            (extChartAt I b (g ((extChartAt I a).symm (c + v₂))) -
              extChartAt I b (g ((extChartAt I a).symm c)) -
              fderiv ℝ (fun u ↦ extChartAt I b (g ((extChartAt I a).symm u))) c v₂)‖ ≤
            ε_lip * ‖v₁ - v₂‖ := by
  classical
  have hpair : ∀ p : M × M, ∃ (σ B : ℝ), 0 < σ ∧ 1 ≤ B ∧
      ∀ c ∈ (extChartAt I p.1 '' (Λ ∩ Metric.closedBall p.1 (2 * (ch p.1).r))) ∩
          ((extChartAt I p.1).symm ⁻¹' (g ⁻¹' Metric.closedBall p.2 (2 * (ch p.2).r))),
        ‖fderiv ℝ (fun u ↦ extChartAt I p.2 (g ((extChartAt I p.1).symm u))) c‖ ≤ B ∧
        Metric.closedBall c σ ⊆
          (extChartAt I p.1).target ∩
            ((extChartAt I p.1).symm ⁻¹' (g ⁻¹' (chartAt H p.2).source)) ∧
        ∀ v₁ ∈ Metric.closedBall (0 : E) σ, ∀ v₂ ∈ Metric.closedBall (0 : E) σ,
          ‖(extChartAt I p.2 (g ((extChartAt I p.1).symm (c + v₁))) -
              extChartAt I p.2 (g ((extChartAt I p.1).symm c)) -
              fderiv ℝ (fun u ↦ extChartAt I p.2 (g ((extChartAt I p.1).symm u))) c v₁) -
            (extChartAt I p.2 (g ((extChartAt I p.1).symm (c + v₂))) -
              extChartAt I p.2 (g ((extChartAt I p.1).symm c)) -
              fderiv ℝ (fun u ↦ extChartAt I p.2 (g ((extChartAt I p.1).symm u))) c v₂)‖ ≤
            ε_lip * ‖v₁ - v₂‖ := by
    rintro ⟨a, b⟩
    let U : Set E :=
      (extChartAt I a).target ∩ ((extChartAt I a).symm ⁻¹' (g ⁻¹' (chartAt H b).source))
    let K_a : Set E := extChartAt I a '' (Λ ∩ Metric.closedBall a (2 * (ch a).r))
    let S : Set E := K_a ∩ ((extChartAt I a).symm ⁻¹' (g ⁻¹' Metric.closedBall b (2 * (ch b).r)))
    have hU_open : IsOpen U := by
      have h1 := (continuousOn_extChartAt_symm (I := I) a).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := I) a) ((chartAt H b).open_source.preimage g.continuous)
      simpa [U, Set.inter_assoc] using h1
    have hKa_comp : IsCompact K_a :=
      (hK.inter_right Metric.isClosed_closedBall).image_of_continuousOn
        ((continuousOn_extChartAt (I := I) a).mono fun z hz ↦ by
          rw [extChartAt_source]
          exact (ch a).hsrc (by
            rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hz.2, (ch a).hr]))
    have hKa_sub_tgt : K_a ⊆ (extChartAt I a).target := by
      rintro _ ⟨z, hz, rfl⟩
      exact (extChartAt I a).map_source <| by
        rw [extChartAt_source]
        exact (ch a).hsrc (by
          rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hz.2, (ch a).hr])
    have hS_sub_U : S ⊆ U := fun u hu ↦ ⟨hKa_sub_tgt hu.1, (ch b).hsrc <| by
      rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hu.2, (ch b).hr]⟩
    have hS_comp : IsCompact S := hKa_comp.of_isClosed_subset
      ((g.continuous.comp_continuousOn
        ((continuousOn_extChartAt_symm (I := I) a).mono hKa_sub_tgt)).preimage_isClosed_of_isClosed
        hKa_comp.isClosed Metric.isClosed_closedBall) Set.inter_subset_left
    have hcd : ContDiffOn ℝ 1 (fun u ↦ extChartAt I b (g ((extChartAt I a).symm u))) U :=
      contMDiffOn_iff_contDiffOn.mp <| (contMDiffOn_extChartAt (I := I) (x := b)).comp
        (hg.comp_contMDiffOn ((contMDiffOn_extChartAt_symm a).mono Set.inter_subset_left))
        fun _ hu ↦ hu.2
    obtain ⟨σ, hσ_pos, hσ_lip⟩ := exists_uniform_fderiv_lip_radius hU_open hS_comp hS_sub_U hcd hε
    obtain ⟨B₀, hB₀⟩ := hS_comp.exists_bound_of_continuousOn
      ((hcd.continuousOn_fderiv_of_isOpen hU_open le_rfl).mono hS_sub_U)
    exact ⟨σ, max 1 B₀, hσ_pos, le_max_left _ _, fun c hc ↦
      ⟨(hB₀ c hc).trans (le_max_right _ _), (hσ_lip c hc).1, (hσ_lip c hc).2⟩⟩
  choose σ_of B_of hσ_pos hB_one hprop using hpair
  let sp : Finset (M × M) := s ×ˢ s
  have hsp_ne : sp.Nonempty := hs_ne.product hs_ne
  let σ_min : ℝ := sp.inf' hsp_ne σ_of
  let M_dg : ℝ := sp.sup' hsp_ne B_of
  refine ⟨σ_min, M_dg, (Finset.lt_inf'_iff hsp_ne).mpr fun p _ ↦ hσ_pos p, ?_,
    fun a ha b hb c hc ↦ ?_⟩
  · obtain ⟨p₀, hp₀⟩ := hsp_ne; exact (hB_one p₀).trans (Finset.le_sup' B_of hp₀)
  · have hmem : (a, b) ∈ sp := Finset.mem_product.mpr ⟨ha, hb⟩
    have hle : σ_min ≤ σ_of (a, b) := Finset.inf'_le σ_of hmem
    have hspec := hprop (a, b) c hc
    exact ⟨hspec.1.trans (Finset.le_sup' B_of hmem),
      (Metric.closedBall_subset_closedBall hle).trans hspec.2.1,
      fun v₁ hv₁ v₂ hv₂ ↦ hspec.2.2 v₁ (Metric.closedBall_subset_closedBall hle hv₁)
        v₂ (Metric.closedBall_subset_closedBall hle hv₂)⟩

/-! ### 3. Hyperbolic shadowing and periodic closing on compact uniformly hyperbolic sets -/

/-- **Hyperbolic Shadowing and Periodic Closing Lemma**: on any compact uniformly hyperbolic
invariant set $\Lambda$ of a $C^1$ diffeomorphism $f$ on a boundaryless $C^1$ Riemannian manifold,
for every $\varepsilon > 0$ there exists $\delta > 0$ such that every bi-infinite
$\delta$-pseudo-orbit $z : \mathbb{Z} \to \Lambda$ is $\varepsilon$-shadowed by a true orbit
$(f^k(w))_{k \in \mathbb{Z}}$; moreover, if $z$ is $L$-periodic ($L > 0$), then $w$ is fixed by
$f^L$. -/
theorem exists_shadowing_of_isUniformlyHyperbolicSetWith [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {f : M ≃ₜ M} {Λ : Set M} {C lam : ℝ} (h : IsUniformlyHyperbolicSetWith I f Λ C lam) :
    ∀ ε > 0, ∃ δ > 0, ∀ z : ℤ → M, (∀ k, z k ∈ Λ) → (∀ k, dist (f (z k)) (z (k + 1)) < δ) →
      ∃ w : M, (∀ k : ℤ, dist ((f ^ k) w) (z k) ≤ ε) ∧
        (∀ L : ℕ, 0 < L → (∀ k : ℤ, z (k + L) = z k) → (f^[L]) w = w) := by
  classical
  intro ε hε
  rcases h with ⟨hK, hinvΛ, hC, hlam0, hlam1, hf, hfs, P, hPidem, hPinv, hPcont, hfwd, hbwd⟩
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨1, one_pos, fun z hz _ ↦ False.elim (hz 0)⟩
  let ch : ∀ z : M, ShadChart (I := I) z := shadChartAt (I := I)
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun a : M ↦ Metric.ball a (ch a).r)
    (fun _ ↦ Metric.isOpen_ball) (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self (ch z).hr⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (hs_cov hz₀); exact ⟨a, ha⟩
  let r_min : ℝ := s.inf' hs_ne fun a ↦ (ch a).r
  let ρ_min : ℝ := s.inf' hs_ne fun a ↦ (ch a).ρ
  let K_max : ℝ := s.sup' hs_ne fun a ↦ (ch a).K
  have hr_min : 0 < r_min := (Finset.lt_inf'_iff hs_ne).mpr fun a _ ↦ (ch a).hr
  have hρ_min : 0 < ρ_min := (Finset.lt_inf'_iff hs_ne).mpr fun a _ ↦ (ch a).hρ
  have hK_max : 1 ≤ K_max := by
    obtain ⟨a, ha⟩ := hs_ne; exact (ch a).hK.trans (Finset.le_sup' (fun b ↦ (ch b).K) ha)
  have hr_le : ∀ a ∈ s, r_min ≤ (ch a).r := fun a ha ↦ Finset.inf'_le (fun b ↦ (ch b).r) ha
  have hρ_le : ∀ a ∈ s, ρ_min ≤ (ch a).ρ := fun a ha ↦ Finset.inf'_le (fun b ↦ (ch b).ρ) ha
  have hK_le : ∀ a ∈ s, (ch a).K ≤ K_max := fun a ha ↦ Finset.le_sup' (fun b ↦ (ch b).K) ha
  obtain ⟨M_P, δ_P, hM_P1, hδ_P_pos, hP_op, hPch_uc⟩ :=
    exists_proj_bounds_and_uc hK hs_ne hs_cov hK_max hK_le hPcont (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨θ_ad, A_ad, sNorm, uNorm, hθ0, hθ1, hAad_pos, hsNorm_nn,
      hsNorm_smul, huNorm_smul, hsNorm_neg, huNorm_neg, hsNorm_tri, huNorm_tri,
      hnorm_le_sum, hsNorm_P, huNorm_Q, hsNorm_Q0, huNorm_P0, hsNorm_le_A, huNorm_le_A,
      hsNorm_step, huNorm_step, hsu_cont⟩ :=
    exists_adapted_seminorms_shad hinvΛ hC hlam0 hlam1 hf hfs hPidem hPinv hPcont hfwd hbwd
      hM_P1 hP_op
  obtain ⟨_, M_df, -, hM_df1, hM_df_ctrl⟩ := exists_chart_pair_fderiv_controls hK hs_ne hf one_pos
  obtain ⟨_, M_dfs, -, hM_dfs1, hM_dfs_ctrl⟩ :=
    exists_chart_pair_fderiv_controls hK hs_ne hfs one_pos
  let K0 : ℝ := 2 * K_max
  have hK0_pos : 0 < K0 := by positivity
  let C_hi : ℝ := A_ad * K_max
  have hChi_pos : 0 < C_hi := by positivity
  let η_nrm : ℝ := (1 - θ_ad) / (8 * K0 * (M_df + M_dfs + 1))
  have hη_nrm_pos : 0 < η_nrm := by have : 0 < 1 - θ_ad := sub_pos.mpr hθ1; positivity
  have hsu_uc_each : ∀ a ∈ s, ∃ δ > 0,
      ∀ x ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r),
        ∀ y ∈ Λ ∩ Metric.closedBall a (2 * (ch a).r), dist x y < δ → ∀ v : E,
          |sNorm x ((trivializationAt E (TangentSpace I) a).symmL ℝ x v) -
           sNorm y ((trivializationAt E (TangentSpace I) a).symmL ℝ y v)| ≤ η_nrm * ‖v‖ ∧
          |uNorm x ((trivializationAt E (TangentSpace I) a).symmL ℝ x v) -
           uNorm y ((trivializationAt E (TangentSpace I) a).symmL ℝ y v)| ≤ η_nrm * ‖v‖ := by
    intro a _
    have hcomp : IsCompact (Λ ∩ Metric.closedBall a (2 * (ch a).r)) :=
      hK.inter_right Metric.isClosed_closedBall
    have hsrc : Λ ∩ Metric.closedBall a (2 * (ch a).r) ⊆ (chartAt H a).source := fun q hq ↦
      (ch a).hsrc (by
        rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp hq.2, (ch a).hr])
    have hcont := hsu_cont a (Λ ∩ Metric.closedBall a (2 * (ch a).r)) Set.inter_subset_left hsrc
    obtain ⟨δs, hδs_pos, hδs⟩ := exists_uniform_chart_seminorm_delta hcomp hcont.1
      hsNorm_smul (fun x ↦ by simpa using hsNorm_smul x 0 0 le_rfl) hη_nrm_pos
    obtain ⟨δu, hδu_pos, hδu⟩ := exists_uniform_chart_seminorm_delta hcomp hcont.2
      huNorm_smul (fun x ↦ by simpa using huNorm_smul x 0 0 le_rfl) hη_nrm_pos
    exact ⟨min δs δu, lt_min hδs_pos hδu_pos, fun x hx y hy hxy v ↦
      ⟨hδs x hx y hy (hxy.trans_le (min_le_left _ _)) v,
       hδu x hx y hy (hxy.trans_le (min_le_right _ _)) v⟩⟩
  choose δsu_of hδsu_pos hδsu_le using hsu_uc_each
  let δ_su : ℝ := s.attach.inf' (Finset.attach_nonempty_iff.mpr hs_ne) fun a ↦ δsu_of a.1 a.2
  have hδsu0 : 0 < δ_su := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hδsu_pos a.1 a.2
  let ε_lip : ℝ := (1 - θ_ad) / (8 * C_hi * M_dfs * K0)
  have hε_lip_pos : 0 < ε_lip := by have : 0 < 1 - θ_ad := sub_pos.mpr hθ1; positivity
  obtain ⟨σ_f, _, hσ_f_pos, -, hσ_f⟩ := exists_chart_pair_fderiv_controls hK hs_ne hf hε_lip_pos
  let R_euc : ℝ := min (min σ_f ρ_min) (ε / K_max)
  have hReuc_pos : 0 < R_euc := lt_min (lt_min hσ_f_pos hρ_min) (div_pos hε (by linarith))
  let R_ad : ℝ := R_euc / K0
  have hRad_pos : 0 < R_ad := div_pos hReuc_pos hK0_pos
  let δ_jump : ℝ := ((1 - θ_ad) / 2) * R_ad / (C_hi * M_dfs * K_max)
  have hδ_jump_pos : 0 < δ_jump := by have : 0 < 1 - θ_ad := sub_pos.mpr hθ1; positivity
  let δ : ℝ := min (min (r_min / 2) (min δ_P δ_su)) δ_jump
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (lt_min hδ_P_pos hδsu0)) hδ_jump_pos
  refine ⟨δ, hδ_pos, fun z hz hpo ↦ ?_⟩
  have hpick_ex : ∀ x : M, ∃ a : M, x ∈ Λ → a ∈ s ∧ x ∈ Metric.ball a (ch a).r := fun x ↦ by
    by_cases hx : x ∈ Λ
    · obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.mp (hs_cov hx); exact ⟨a, fun _ ↦ ⟨ha, hmem⟩⟩
    · exact ⟨z₀, fun h ↦ absurd h hx⟩
  choose pick hpick using hpick_ex
  let idx : ℤ → M := fun k ↦ pick (z k)
  have hidx_mem : ∀ k, idx k ∈ s := fun k ↦ (hpick (z k) (hz k)).1
  have hidx_ball : ∀ k, z k ∈ Metric.ball (idx k) (ch (idx k)).r :=
    fun k ↦ (hpick (z k) (hz k)).2
  have hz_cb : ∀ k, z k ∈ Metric.closedBall (idx k) (2 * (ch (idx k)).r) := fun k ↦ by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp (hidx_ball k), (ch (idx k)).hr]
  have hz_7r : ∀ k, z k ∈ Metric.closedBall (idx k) (7 * (ch (idx k)).r) := fun k ↦ by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp (hidx_ball k), (ch (idx k)).hr]
  have hz_src : ∀ k, z k ∈ (chartAt H (idx k)).source := fun k ↦ (ch (idx k)).hsrc (hz_7r k)
  have hfz_mem : ∀ k, f (z k) ∈ Λ := fun k ↦ hinvΛ ▸ mem_image_of_mem ⇑f (hz k)
  have hfz_cb : ∀ k, f (z k) ∈ Metric.closedBall (idx (k + 1)) (2 * (ch (idx (k + 1))).r) :=
    fun k ↦ by
      rw [Metric.mem_closedBall]
      have h1 := Metric.mem_ball.mp (hidx_ball (k + 1))
      have h2 : dist (f (z k)) (z (k + 1)) < (ch (idx (k + 1))).r :=
        (hpo k).trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans
          ((half_lt_self hr_min).le.trans (hr_le _ (hidx_mem (k + 1)))))
      linarith [dist_triangle (f (z k)) (z (k + 1)) (idx (k + 1))]
  have hfz_7r : ∀ k, f (z k) ∈ Metric.closedBall (idx (k + 1)) (7 * (ch (idx (k + 1))).r) :=
    fun k ↦ by
      rw [Metric.mem_closedBall]
      linarith [Metric.mem_closedBall.mp (hfz_cb k), (ch (idx (k + 1))).hr]
  have hfz_src : ∀ k, f (z k) ∈ (chartAt H (idx (k + 1))).source :=
    fun k ↦ (ch (idx (k + 1))).hsrc (hfz_7r k)
  let c : ℤ → E := fun k ↦ extChartAt I (idx k) (z k)
  let g_step : ℤ → E → E := fun k u ↦ extChartAt I (idx (k + 1)) (f ((extChartAt I (idx k)).symm u))
  let J : ∀ k : ℤ, TangentSpace I (z k) ≃L[ℝ] E := fun k ↦
    (trivializationAt E (TangentSpace I) (idx k)).continuousLinearEquivAt ℝ (z k) (hz_src k)
  let Jf : ∀ k : ℤ, TangentSpace I (f (z k)) ≃L[ℝ] E := fun k ↦
    (trivializationAt E (TangentSpace I) (idx (k + 1))).continuousLinearEquivAt ℝ (f (z k))
      (hfz_src k)
  let Df_eq : ∀ k : ℤ, TangentSpace I (z k) ≃L[ℝ] TangentSpace I (f (z k)) := fun k ↦
    ContinuousLinearEquiv.equivOfInverse (mfderiv I I f (z k)) (mfderiv I I f.symm (f (z k)))
      (fun v ↦ DFunLike.congr_fun (mfderiv_symm_comp_mfderiv_shad hf hfs (z k)) v)
      (fun w ↦ by
        have h2 := DFunLike.congr_fun
          (mfderiv_symm_comp_mfderiv_shad (f := f.symm) hfs hf (f (z k))) w
        change mfderiv I I f (f.symm (f (z k))) (mfderiv I I f.symm (f (z k)) w) = w at h2
        rwa [f.symm_apply_apply] at h2)
  let A : ℤ → (E ≃L[ℝ] E) := fun k ↦ ((J k).symm.trans (Df_eq k)).trans (Jf k)
  let P_ch : ℤ → (E →L[ℝ] E) := fun k ↦
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      (idx k) (z k) (idx k) (z k) (P (z k))
  let P_f : ℤ → (E →L[ℝ] E) := fun k ↦
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      (idx (k + 1)) (f (z k)) (idx (k + 1)) (f (z k)) (P (f (z k)))
  let sCh : ℤ → E → ℝ := fun k v ↦ sNorm (z k) ((J k).symm v)
  let uCh : ℤ → E → ℝ := fun k v ↦ uNorm (z k) ((J k).symm v)
  have hPch_symm : ∀ k v, (J k).symm (P_ch k v) = P (z k) ((J k).symm v) := fun k v ↦ by
    have hb : z k ∈ (trivializationAt E (TangentSpace I) (idx k)).baseSet := hz_src k
    rw [show P_ch k = (J k : TangentSpace I (z k) →L[ℝ] E).comp
      ((P (z k)).comp ((J k).symm : E →L[ℝ] TangentSpace I (z k))) from
        ContinuousLinearMap.inCoordinates_eq hb hb]
    exact (J k).symm_apply_apply _
  have hPf_symm : ∀ k v, (Jf k).symm (P_f k v) = P (f (z k)) ((Jf k).symm v) := fun k v ↦ by
    have hb : f (z k) ∈ (trivializationAt E (TangentSpace I) (idx (k + 1))).baseSet := hfz_src k
    rw [show P_f k = (Jf k : TangentSpace I (f (z k)) →L[ℝ] E).comp
      ((P (f (z k))).comp ((Jf k).symm : E →L[ℝ] TangentSpace I (f (z k)))) from
        ContinuousLinearMap.inCoordinates_eq hb hb]
    exact (Jf k).symm_apply_apply _
  have hA_eq_fd : ∀ k v, A k v = fderiv ℝ (g_step k) (c k) v := fun k v ↦
    (fderiv_chart_comp_eq_shad hf (hz_src k) (hfz_src k) v).symm
  have hAsymm_eq_fd : ∀ k v, (A k).symm v =
      fderiv ℝ (fun u ↦ extChartAt I (idx k) (f.symm ((extChartAt I (idx (k + 1))).symm u)))
        (extChartAt I (idx (k + 1)) (f (z k))) v := fun k v ↦ by
    rw [fderiv_chart_comp_eq_shad hfs (hfz_src k) (by rw [f.symm_apply_apply]; exact hz_src k) v]
    have htriv : ∀ (y : M) (hy : y = z k) (hy_src : y ∈ (chartAt H (idx k)).source)
        (w : TangentSpace I y) (w' : TangentSpace I (z k)), HEq w w' →
        (trivializationAt E (TangentSpace I) (idx k)).continuousLinearEquivAt ℝ y hy_src w =
          J k w' := fun y hy _ _ _ hw ↦ by subst hy; rw [eq_of_heq hw]
    exact (htriv (f.symm (f (z k))) (f.symm_apply_apply (z k)) _ _ _ HEq.rfl).symm
  have hA_comm : ∀ k v, A k (P_ch k v) = P_f k (A k v) := fun k v ↦ by
    change Jf k (mfderiv I I f (z k) ((J k).symm (P_ch k v))) =
      P_f k (Jf k (mfderiv I I f (z k) ((J k).symm v)))
    rw [hPch_symm]; apply (Jf k).symm.injective
    rw [(Jf k).symm_apply_apply, hPf_symm, (Jf k).symm_apply_apply]
    exact DFunLike.congr_fun (hPinv (z k) (hz k)) _
  have hmemS : ∀ k,
      c k ∈ (extChartAt I (idx k) '' (Λ ∩ Metric.closedBall (idx k) (2 * (ch (idx k)).r))) ∩
        ((extChartAt I (idx k)).symm ⁻¹'
          (f ⁻¹' Metric.closedBall (idx (k + 1)) (2 * (ch (idx (k + 1))).r))) :=
    fun k ↦ ⟨mem_image_of_mem _ ⟨hz k, hz_cb k⟩, by
      change f ((extChartAt I (idx k)).symm (c k)) ∈
        Metric.closedBall (idx (k + 1)) (2 * (ch (idx (k + 1))).r)
      dsimp only [c]
      rw [(extChartAt I (idx k)).left_inv (by rw [extChartAt_source]; exact hz_src k)]
      exact hfz_cb k⟩
  have hA_op : ∀ k v, ‖A k v‖ ≤ M_df * ‖v‖ := fun k v ↦ by
    rw [hA_eq_fd k v]
    exact ((fderiv ℝ (g_step k) (c k)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (hM_df_ctrl (idx k) (hidx_mem k) (idx (k + 1)) (hidx_mem (k + 1)) (c k) (hmemS k)).1
      (norm_nonneg v))
  have hAsymm_op : ∀ k v, ‖(A k).symm v‖ ≤ M_dfs * ‖v‖ := fun k v ↦ by
    rw [hAsymm_eq_fd k v]
    have hmemSf : extChartAt I (idx (k + 1)) (f (z k)) ∈
        (extChartAt I (idx (k + 1)) ''
          (Λ ∩ Metric.closedBall (idx (k + 1)) (2 * (ch (idx (k + 1))).r))) ∩
        ((extChartAt I (idx (k + 1))).symm ⁻¹'
          (f.symm ⁻¹' Metric.closedBall (idx k) (2 * (ch (idx k)).r))) :=
      ⟨mem_image_of_mem _ ⟨hfz_mem k, hfz_cb k⟩, by
        change f.symm ((extChartAt I (idx (k + 1))).symm (extChartAt I (idx (k + 1)) (f (z k)))) ∈
          Metric.closedBall (idx k) (2 * (ch (idx k)).r)
        rw [(extChartAt I (idx (k + 1))).left_inv (by rw [extChartAt_source]; exact hfz_src k),
          f.symm_apply_apply]
        exact hz_cb k⟩
    exact ((fderiv ℝ _ _).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (hM_dfs_ctrl (idx (k + 1)) (hidx_mem (k + 1)) (idx k) (hidx_mem k) _ hmemSf).1
      (norm_nonneg v))
  have hJ_le : ∀ k w, ‖J k w‖ ≤ K_max * ‖w‖ := fun k w ↦ by
    rw [congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
      (trivializationAt E (TangentSpace I) (idx k)) (hz_src k)) w]
    exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (((ch (idx k)).htriv _ (hz_7r k)).trans (hK_le _ (hidx_mem k)))
        (norm_nonneg w))
  have hJsymm_le : ∀ k w, ‖(J k).symm w‖ ≤ K_max * ‖w‖ := fun k w ↦ by
    rw [congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ)
      (trivializationAt E (TangentSpace I) (idx k)) (hz_src k)) w]
    exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (((ch (idx k)).hsymmL _ (hz_7r k)).trans (hK_le _ (hidx_mem k)))
        (norm_nonneg w))
  have hnorm_le_K0 : ∀ k v, ‖v‖ ≤ K0 * max (sCh k v) (uCh k v) := fun k v ↦ by
    have hsum := hnorm_le_sum (z k) ((J k).symm v)
    have hle2 : ‖(J k).symm v‖ ≤ 2 * max (sCh k v) (uCh k v) := by
      dsimp only [sCh, uCh]
      linarith [le_max_left (sNorm (z k) ((J k).symm v)) (uNorm (z k) ((J k).symm v)),
        le_max_right (sNorm (z k) ((J k).symm v)) (uNorm (z k) ((J k).symm v))]
    calc ‖v‖ = ‖J k ((J k).symm v)‖ := by rw [(J k).apply_symm_apply]
      _ ≤ K_max * ‖(J k).symm v‖ := hJ_le k _
      _ ≤ K_max * (2 * max (sCh k v) (uCh k v)) := mul_le_mul_of_nonneg_left hle2 (by linarith)
      _ = K0 * max (sCh k v) (uCh k v) := by dsimp [K0]; ring
  have hsu_jump : ∀ k v,
      |sNorm (f (z k)) ((Jf k).symm v) - sCh (k + 1) v| ≤ η_nrm * ‖v‖ ∧
      |uNorm (f (z k)) ((Jf k).symm v) - uCh (k + 1) v| ≤ η_nrm * ‖v‖ := fun k v ↦ by
    have hδ_lt : dist (f (z k)) (z (k + 1)) < δsu_of (idx (k + 1)) (hidx_mem (k + 1)) :=
      (hpo k).trans_le <|
        (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
        (Finset.inf'_le (f := fun b : s ↦ δsu_of b.1 b.2)
          (Finset.mem_attach s ⟨idx (k + 1), hidx_mem (k + 1)⟩))
    have hspec := hδsu_le (idx (k + 1)) (hidx_mem (k + 1)) (f (z k)) ⟨hfz_mem k, hfz_cb k⟩
      (z (k + 1)) ⟨hz (k + 1), hz_cb (k + 1)⟩ hδ_lt v
    have h1 : (Jf k).symm v =
        (trivializationAt E (TangentSpace I) (idx (k + 1))).symmL ℝ (f (z k)) v :=
      congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ)
        (trivializationAt E (TangentSpace I) (idx (k + 1))) (hfz_src k)) v
    have h2 : (J (k + 1)).symm v =
        (trivializationAt E (TangentSpace I) (idx (k + 1))).symmL ℝ (z (k + 1)) v :=
      congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ)
        (trivializationAt E (TangentSpace I) (idx (k + 1))) (hz_src (k + 1))) v
    simpa only [sCh, uCh, h1, h2] using hspec
  obtain ⟨ξstar, hξ_mem, hξ_eq, hξ_per⟩ := exists_chart_shadowing_seq
    (P_ch := P_ch) (P_f := P_f) (A := A) (g_step := g_step) (c := c) (sCh := sCh) (uCh := uCh)
    (δ_err := K_max * δ) hθ0 hθ1 hK0_pos hChi_pos hM_dfs1 hε_lip_pos hRad_pos (by positivity)
    (fun k v ↦ (J k).symm.injective <| by
      rw [hPch_symm, hPch_symm]; exact DFunLike.congr_fun (hPidem (z k) (hz k)) _)
    (fun k v ↦ (A k).injective <| by
      rw [ContinuousLinearEquiv.apply_symm_apply, hA_comm, ContinuousLinearEquiv.apply_symm_apply])
    (fun k ↦ hPch_uc (idx (k + 1)) (hidx_mem (k + 1)) (f (z k)) ⟨hfz_mem k, hfz_cb k⟩
      (z (k + 1)) ⟨hz (k + 1), hz_cb (k + 1)⟩
      ((hpo k).trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))))
    hAsymm_op (fun k v ↦ hsNorm_nn _ _)
    (fun k v ↦ by dsimp only [sCh]; rw [map_neg, hsNorm_neg])
    (fun k v ↦ by dsimp only [uCh]; rw [map_neg, huNorm_neg])
    (fun k v w ↦ by dsimp only [sCh]; rw [map_add]; exact hsNorm_tri _ _ _)
    (fun k v w ↦ by dsimp only [uCh]; rw [map_add]; exact huNorm_tri _ _ _)
    (fun k v ↦ by dsimp only [sCh]; rw [hPch_symm]; exact hsNorm_P (z k) (hz k) _)
    (fun k v ↦ by dsimp only [uCh]; rw [map_sub, hPch_symm]; exact huNorm_Q (z k) (hz k) _)
    (fun k v ↦ by dsimp only [sCh]; rw [map_sub, hPch_symm]; exact hsNorm_Q0 (z k) (hz k) _)
    (fun k v ↦ by dsimp only [uCh]; rw [hPch_symm]; exact huNorm_P0 (z k) (hz k) _)
    hnorm_le_K0
    (fun k v ↦ (hsNorm_le_A (z k) (hz k) _).trans
      ((mul_le_mul_of_nonneg_left (hJsymm_le k v) hAad_pos.le).trans_eq (by dsimp [C_hi]; ring)))
    (fun k v ↦ (huNorm_le_A (z k) (hz k) _).trans
      ((mul_le_mul_of_nonneg_left (hJsymm_le k v) hAad_pos.le).trans_eq (by dsimp [C_hi]; ring)))
    (fun k v ↦ by
      have hstep1 : sNorm (f (z k)) ((Jf k).symm (A k v)) ≤ θ_ad * sCh k v := by
        rw [show (Jf k).symm (A k v) = mfderiv I I f (z k) ((J k).symm v) from
          (Jf k).symm_apply_apply _]
        exact hsNorm_step (z k) (hz k) _
      have hdiff := (abs_sub_le_iff.mp (hsu_jump k (A k v)).1).2
      have hden : 0 < 8 * K0 * (M_df + M_dfs + 1) := by positivity
      have h2 : η_nrm * (M_df * K0) ≤ (1 - θ_ad) / 8 := by
        dsimp only [η_nrm]; rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
        have : 0 < 1 - θ_ad := sub_pos.mpr hθ1
        have : 0 ≤ (1 - θ_ad) * (K0 * (M_dfs + 1)) := by positivity
        linarith
      have hnn : 0 ≤ max (sCh k v) (uCh k v) := (hsNorm_nn _ _).trans (le_max_left _ _)
      have herr : η_nrm * ‖A k v‖ ≤ ((1 - θ_ad) / 8) * max (sCh k v) (uCh k v) :=
        ((mul_le_mul_of_nonneg_left ((hA_op k v).trans
          (mul_le_mul_of_nonneg_left (hnorm_le_K0 k v) (by linarith))) hη_nrm_pos.le).trans_eq
          (by ring)).trans (mul_le_mul_of_nonneg_right h2 hnn)
      have hle : sCh k v ≤ max (sCh k v) (uCh k v) := le_max_left _ _
      nlinarith)
    (fun k v ↦ by
      have hstep1 : uCh k ((A k).symm v) ≤ θ_ad * uNorm (f (z k)) ((Jf k).symm v) := by
        have htr : ∀ (y : M) (hy : y = z k) (w : TangentSpace I y) (w' : TangentSpace I (z k)),
            HEq w w' → uNorm (z k) w' = uNorm y w := fun y hy _ _ hw ↦ by
          subst hy; rw [eq_of_heq hw]
        dsimp only [uCh]
        rw [show (J k).symm ((A k).symm v) = (Df_eq k).symm ((Jf k).symm v) from
          (J k).symm_apply_apply _,
          htr (f.symm (f (z k))) (f.symm_apply_apply (z k))
            (mfderiv I I f.symm (f (z k)) ((Jf k).symm v)) ((Df_eq k).symm ((Jf k).symm v)) HEq.rfl]
        exact huNorm_step (f (z k)) (hfz_mem k) ((Jf k).symm v)
      have hdiff := (abs_sub_le_iff.mp (hsu_jump k v).2).1
      have hden : 0 < 8 * K0 * (M_df + M_dfs + 1) := by positivity
      have h2 : η_nrm * K0 ≤ (1 - θ_ad) / 8 := by
        dsimp only [η_nrm]; rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
        have : 0 < 1 - θ_ad := sub_pos.mpr hθ1
        have : 0 ≤ (1 - θ_ad) * (K0 * (M_df + M_dfs)) := by positivity
        linarith
      have hnn : 0 ≤ max (sCh (k + 1) v) (uCh (k + 1) v) := (hsNorm_nn _ _).trans (le_max_left _ _)
      have herr : η_nrm * ‖v‖ ≤ ((1 - θ_ad) / 8) * max (sCh (k + 1) v) (uCh (k + 1) v) :=
        ((mul_le_mul_of_nonneg_left (hnorm_le_K0 (k + 1) v) hη_nrm_pos.le).trans_eq
          (by ring)).trans (mul_le_mul_of_nonneg_right h2 hnn)
      have hle : uCh (k + 1) v ≤ max (sCh (k + 1) v) (uCh (k + 1) v) := le_max_right _ _
      have h3 : θ_ad * (η_nrm * ‖v‖) ≤ η_nrm * ‖v‖ :=
        mul_le_of_le_one_left (by positivity) hθ1.le
      nlinarith)
    (fun k v₁ v₂ hv₁ hv₂ ↦ by
      have hR_le_σ : R_euc ≤ σ_f := (min_le_left _ _).trans (min_le_left _ _)
      have h1 : ‖v₁‖ ≤ σ_f := (hnorm_le_K0 k v₁).trans <|
        ((mul_le_mul_of_nonneg_left hv₁ hK0_pos.le).trans_eq
          (mul_div_cancel₀ R_euc hK0_pos.ne')).trans hR_le_σ
      have h2 : ‖v₂‖ ≤ σ_f := (hnorm_le_K0 k v₂).trans <|
        ((mul_le_mul_of_nonneg_left hv₂ hK0_pos.le).trans_eq
          (mul_div_cancel₀ R_euc hK0_pos.ne')).trans hR_le_σ
      have hbd := (hσ_f (idx k) (hidx_mem k) (idx (k + 1)) (hidx_mem (k + 1)) (c k) (hmemS k)).2.2
        v₁ (by simpa [Metric.mem_closedBall, dist_zero_right] using h1)
        v₂ (by simpa [Metric.mem_closedBall, dist_zero_right] using h2)
      simpa only [g_step, hA_eq_fd] using hbd)
    (fun k ↦ by
      have hgc : g_step k (c k) = extChartAt I (idx (k + 1)) (f (z k)) := by
        dsimp only [g_step, c]
        rw [(extChartAt I (idx k)).left_inv (by rw [extChartAt_source]; exact hz_src k)]
      rw [hgc, ← dist_eq_norm]
      exact ((ch (idx (k + 1))).hlip_φ _ (hfz_cb k) _ (hz_cb (k + 1))).trans
        (mul_le_mul (hK_le _ (hidx_mem (k + 1))) (hpo k).le dist_nonneg (by linarith)))
    (by
      dsimp only [ε_lip]; have hden : 0 < C_hi * M_dfs * K0 := by positivity
      field_simp [hden.ne']; exact le_rfl)
    (by
      have hden : 0 < C_hi * M_dfs * K_max := by positivity
      calc C_hi * M_dfs * (K_max * δ) = (C_hi * M_dfs * K_max) * δ := by ring
        _ ≤ (C_hi * M_dfs * K_max) * δ_jump := mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le
        _ = ((1 - θ_ad) / 2) * R_ad := mul_div_cancel₀ _ hden.ne')
  let wseq : ℤ → M := fun k ↦ (extChartAt I (idx k)).symm (c k + ξstar k)
  have hξ_euc : ∀ k, ‖ξstar k‖ ≤ R_euc := fun k ↦
    (hnorm_le_K0 k (ξstar k)).trans <|
      (mul_le_mul_of_nonneg_left (hξ_mem k) hK0_pos.le).trans_eq (mul_div_cancel₀ R_euc hK0_pos.ne')
  have hw_step : ∀ k : ℤ, f (wseq k) = wseq (k + 1) := fun k ↦ by
    have hmemU :=
      (hσ_f (idx k) (hidx_mem k) (idx (k + 1)) (hidx_mem (k + 1)) (c k) (hmemS k)).2.1 <| by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact (hξ_euc k).trans ((min_le_left _ _).trans (min_le_left _ _))
    dsimp only [wseq]; rw [← hξ_eq k]
    exact ((extChartAt I (idx (k + 1))).left_inv (by rw [extChartAt_source]; exact hmemU.2)).symm
  have hw_zpow : ∀ k : ℤ, (f ^ k) (wseq 0) = wseq k := by
    have hnat : ∀ n : ℕ, (f^[n]) (wseq 0) = wseq (n : ℤ) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hw_step]; congr 1
    have hneg : ∀ n : ℕ, (f.symm^[n]) (wseq 0) = wseq (-(n : ℤ)) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hstep := hw_step (-((n + 1 : ℕ) : ℤ))
        rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at hstep
        rw [Function.iterate_succ_apply', ih, ← hstep, f.symm_apply_apply]
    intro k; cases k with
    | ofNat n => rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate]; exact hnat n
    | negSucc n =>
      rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by rfl, ← homeomorph_symm_zpow_apply,
        homeomorph_zpow_natCast_eq_iterate]
      exact hneg (n + 1)
  refine ⟨wseq 0, fun k ↦ ?_, fun L _ hz_per ↦ ?_⟩
  · rw [hw_zpow k]
    have hc_ball := Metric.mem_ball.mp ((ch (idx k)).hmap_φ (z k) (hz_cb k))
    have hξρ : ‖ξstar k‖ ≤ (ch (idx k)).ρ :=
      (hξ_euc k).trans (((min_le_left _ _).trans (min_le_right _ _)).trans (hρ_le _ (hidx_mem k)))
    have hcξ_cb : c k + ξstar k ∈ Metric.closedBall (extChartAt I (idx k) (idx k))
        (3 * (ch (idx k)).ρ) := by
      rw [Metric.mem_closedBall]
      have h1 : dist (c k + ξstar k) (c k) = ‖ξstar k‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      linarith [dist_triangle (c k + ξstar k) (c k) (extChartAt I (idx k) (idx k)), (ch (idx k)).hρ]
    have hc_cb : c k ∈ Metric.closedBall (extChartAt I (idx k) (idx k))
        (3 * (ch (idx k)).ρ) := by rw [Metric.mem_closedBall]; linarith [(ch (idx k)).hρ]
    have hz_eq : (extChartAt I (idx k)).symm (c k) = z k :=
      (extChartAt I (idx k)).left_inv (by rw [extChartAt_source]; exact hz_src k)
    rw [← hz_eq]
    have hlip := (ch (idx k)).hlip_symm _ hcξ_cb _ hc_cb
    rw [dist_eq_norm, add_sub_cancel_left] at hlip
    calc dist (wseq k) ((extChartAt I (idx k)).symm (c k))
        ≤ K_max * ‖ξstar k‖ :=
          hlip.trans (mul_le_mul_of_nonneg_right (hK_le _ (hidx_mem k)) (norm_nonneg _))
      _ ≤ K_max * (ε / K_max) :=
          mul_le_mul_of_nonneg_left ((hξ_euc k).trans (min_le_right _ _)) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · have hidx_per : ∀ k : ℤ, idx (k + (L : ℤ)) = idx k := fun k ↦ congrArg pick (hz_per k)
    have hc_per : ∀ k : ℤ, c (k + (L : ℤ)) = c k := fun k ↦ by
      dsimp only [c]; rw [hidx_per k, hz_per k]
    have hg_per : ∀ k : ℤ, g_step (k + (L : ℤ)) = g_step k := fun k ↦ by
      funext u; dsimp only [g_step]
      rw [show k + (L : ℤ) + 1 = (k + 1) + (L : ℤ) by omega, hidx_per (k + 1), hidx_per k]
    have hPch_per : ∀ k : ℤ, P_ch (k + (L : ℤ)) = P_ch k := fun k ↦ by
      dsimp only [P_ch]; rw [hidx_per k, hz_per k]
    have hA_per : ∀ k : ℤ, A (k + (L : ℤ)) = A k := fun k ↦ by
      ext v; rw [hA_eq_fd (k + (L : ℤ)) v, hA_eq_fd k v, hg_per k, hc_per k]
    have hξstar_per : ξstar (L : ℤ) = ξstar 0 := by
      have := hξ_per L hPch_per hA_per hg_per hc_per 0; rwa [zero_add] at this
    rw [← homeomorph_zpow_natCast_eq_iterate, hw_zpow (L : ℤ)]
    dsimp only [wseq]
    rw [show idx (L : ℤ) = idx 0 by simpa using hidx_per 0,
      show c (L : ℤ) = c 0 by simpa using hc_per 0, hξstar_per]

/-- Existential version of `Dynamics.exists_shadowing_of_isUniformlyHyperbolicSetWith`. -/
theorem exists_shadowing_of_isUniformlyHyperbolicSet [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {f : M ≃ₜ M} {Λ : Set M} (h : IsUniformlyHyperbolicSet I f Λ) :
    ∀ ε > 0, ∃ δ > 0, ∀ z : ℤ → M, (∀ k, z k ∈ Λ) → (∀ k, dist (f (z k)) (z (k + 1)) < δ) →
      ∃ w : M, (∀ k : ℤ, dist ((f ^ k) w) (z k) ≤ ε) ∧
        (∀ L : ℕ, 0 < L → (∀ k : ℤ, z (k + L) = z k) → (f^[L]) w = w) := by
  rcases h with ⟨C, lam, hC⟩
  exact exists_shadowing_of_isUniformlyHyperbolicSetWith hC

end ChartShadowing

/-! ### 4. Canonical coordinates and topological Anosov structure on `Ω(f)` of Axiom A diffeos -/

section AxiomACanonicalCoordinates

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma periodicPt_mem_nonwanderingSet {X : Type*} [TopologicalSpace X] (f : X → X)
    {w : X} {L : ℕ} (hL : 0 < L) (hw : (f^[L]) w = w) : w ∈ nonwanderingSet f :=
  recurrentSet_subset_nonwanderingSet f
    (uniformlyRecurrentSet_subset_recurrentSet f
      (periodicPts_subset_uniformlyRecurrentSet f ⟨L, hL, hw⟩))

private lemma exists_periodic_splice_pseudoOrbit {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} {Λ : Set X} (hinv : ⇑f '' Λ = Λ)
    {p q : X} {P Q : ℕ} (hpΛ : p ∈ Λ) (hqΛ : q ∈ Λ)
    (hP : 0 < P) (hQ : 0 < Q) (hp : (f^[P]) p = p) (hq : (f^[Q]) q = q)
    {δ : ℝ} (hδ : 0 < δ) (hpq : dist p q < δ) (m : ℕ) (hm : 0 < m) :
    let L : ℕ := m * (P + Q)
    ∃ z : ℤ → X, 0 < L ∧ (∀ k, z k ∈ Λ) ∧ (∀ k, dist (f (z k)) (z (k + 1)) < δ) ∧
      (∀ k : ℤ, z (k + (L : ℤ)) = z k) ∧
      (∀ n : ℕ, n < m * P → z (n : ℤ) = (f ^ (n : ℤ)) p) ∧
      (∀ n : ℕ, 0 < n → n ≤ m * Q → z (-(n : ℤ)) = (f ^ (-(n : ℤ))) q) := by
  intro L
  have hL : 0 < L := Nat.mul_pos hm (Nat.add_pos_left hP Q)
  have hL_ge2 : 2 ≤ L :=
    calc 2 = 1 * 2 := by norm_num
      _ ≤ m * (P + Q) := Nat.mul_le_mul hm (by omega)
  have hLz : (0 : ℤ) < L := Nat.cast_pos.mpr hL
  have hnat_mem : ∀ (x : X), x ∈ Λ → ∀ n : ℕ, (f^[n]) x ∈ Λ := fun x hx n ↦ by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hinv ▸ mem_image_of_mem ⇑f ih
  have hp_mP : (f^[m * P]) p = p := (Function.IsPeriodicPt.const_mul (f := ⇑f) hp m).eq
  have hq_mQ : (f^[m * Q]) q = q := (Function.IsPeriodicPt.const_mul (f := ⇑f) hq m).eq
  let z : ℤ → X := fun k ↦
    let r : ℕ := (k % (L : ℤ)).toNat
    if r < m * P then (f^[r]) p else (f^[r - m * P]) q
  have hmod_nat : ∀ k : ℤ, ((k % (L : ℤ)).toNat : ℤ) = k % (L : ℤ) := fun k ↦
    Int.toNat_of_nonneg (Int.emod_nonneg k hLz.ne')
  have hmod_lt : ∀ k : ℤ, (k % (L : ℤ)).toNat < L := fun k ↦
    Int.ofNat_lt.mp ((hmod_nat k).symm ▸ Int.emod_lt_of_pos k hLz)
  have hz_mem : ∀ k, z k ∈ Λ := fun k ↦ by
    dsimp only [z]; split_ifs
    · exact hnat_mem p hpΛ _
    · exact hnat_mem q hqΛ _
  have hz_per : ∀ k : ℤ, z (k + (L : ℤ)) = z k := fun k ↦ by
    dsimp only [z]; rw [Int.add_emod_right]
  have hz_po : ∀ k : ℤ, dist (f (z k)) (z (k + 1)) < δ := fun k ↦ by
    set r : ℕ := (k % (L : ℤ)).toNat
    have hr_lt : r < L := hmod_lt k
    have hr_eq : (r : ℤ) = k % (L : ℤ) := hmod_nat k
    have hL_eq : L = m * P + m * Q := Nat.mul_add m P Q
    have h1_lt : (1 : ℤ) < (L : ℤ) := by omega
    by_cases hr1 : r + 1 < L
    · have hmod1 : ((k + 1) % (L : ℤ)).toNat = r + 1 := by
        have h1 : (k + 1) % (L : ℤ) = ((r + 1 : ℕ) : ℤ) := by
          rw [Int.add_emod, ← hr_eq, Int.emod_eq_of_lt zero_le_one h1_lt,
            Int.emod_eq_of_lt (by omega) (by omega : (r : ℤ) + 1 < (L : ℤ))]
          omega
        rw [h1, Int.toNat_natCast]
      dsimp only [z]; rw [hmod1]
      by_cases hrm : r < m * P
      · rw [ite_eq_left hrm]
        by_cases hrm1 : r + 1 < m * P
        · rw [ite_eq_left hrm1, ← Function.iterate_succ_apply' ⇑f r p, dist_self]; exact hδ
        · rw [ite_eq_right hrm1, ← Function.iterate_succ_apply' ⇑f r p,
            show r.succ = m * P by omega, hp_mP, show r + 1 - m * P = 0 by omega,
            Function.iterate_zero_apply]
          exact hpq
      · rw [ite_eq_right hrm, ite_eq_right (by omega : ¬ r + 1 < m * P),
          ← Function.iterate_succ_apply' ⇑f (r - m * P) q,
          show r + 1 - m * P = (r - m * P).succ by omega, dist_self]
        exact hδ
    · have hmod1 : ((k + 1) % (L : ℤ)).toNat = 0 := by
        have h1 : (k + 1) % (L : ℤ) = 0 := by
          rw [Int.add_emod, ← hr_eq, Int.emod_eq_of_lt zero_le_one h1_lt,
            show (r : ℤ) + 1 = (L : ℤ) by omega, Int.emod_self]
        rw [h1]; rfl
      have hrm : ¬ r < m * P := by have : 0 < m * Q := Nat.mul_pos hm hQ; omega
      dsimp only [z]; rw [hmod1, ite_eq_right hrm, ite_eq_left (Nat.mul_pos hm hP),
        ← Function.iterate_succ_apply' ⇑f (r - m * P) q,
        show (r - m * P).succ = m * Q by omega, hq_mQ, Function.iterate_zero_apply, dist_comm]
      exact hpq
  refine ⟨z, hL, hz_mem, hz_po, hz_per, fun n hn ↦ ?_, fun n hn0 hnle ↦ ?_⟩
  · have hL_eq : L = m * P + m * Q := Nat.mul_add m P Q
    have hmodn : ((n : ℤ) % (L : ℤ)).toNat = n := by
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg n) (Nat.cast_lt.mpr (by omega)), Int.toNat_natCast]
    dsimp only [z]; rw [hmodn, ite_eq_left hn, homeomorph_zpow_natCast_eq_iterate]
  · have hL_eq : L = m * P + m * Q := Nat.mul_add m P Q
    have hmod_neg : ((-(n : ℤ)) % (L : ℤ)).toNat = L - n := by
      have h1 : (-(n : ℤ)) % (L : ℤ) = ((L - n : ℕ) : ℤ) := by
        rw [show -(n : ℤ) = ((L - n : ℕ) : ℤ) + (-1 : ℤ) * (L : ℤ) by omega,
          Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega : ((L - n : ℕ) : ℤ) < (L : ℤ))]
      rw [h1, Int.toNat_natCast]
    dsimp only [z]; rw [hmod_neg, ite_eq_right (by omega : ¬ L - n < m * P),
      ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate,
      show L - n - m * P = m * Q - n by omega]
    have hcomp : (f^[m * Q - n]) q = (f.symm^[n]) ((f^[m * Q]) q) := by
      conv_rhs => rw [show m * Q = n + (m * Q - n) by omega, Function.iterate_add_apply,
        Function.LeftInverse.iterate f.symm_apply_apply n]
    rw [hcomp, hq_mQ]

/-- **Canonical Coordinates on $\Omega(f)$ for Axiom A Diffeomorphisms**: the restriction of any
Smale Axiom A diffeomorphism $f$ to its nonwandering set $\Omega(f)$ has canonical coordinates
(`Dynamics.HasCanonicalCoordinates`). -/
theorem hasCanonicalCoordinates_restrict_nonwanderingSet_of_isAxiomADiffeo
    {f : M ≃ₜ M} (h : IsAxiomADiffeo I f)
    (hinv : ⇑f '' nonwanderingSet ⇑f = nonwanderingSet ⇑f) :
    HasCanonicalCoordinates (restrictHomeomorph f hinv) := by
  have hhyp : IsUniformlyHyperbolicSet I f (nonwanderingSet ⇑f) := h.2.2.1
  have hdense : nonwanderingSet ⇑f ⊆ closure (Function.periodicPts ⇑f) := h.2.2.2
  have hK : IsCompact (nonwanderingSet ⇑f) := by rcases hhyp with ⟨C, lam, hC⟩; exact hC.1
  intro ε hε
  obtain ⟨δ, hδ_pos, hshad⟩ :=
    exists_shadowing_of_isUniformlyHyperbolicSet hhyp (ε / 2) (half_pos hε)
  refine ⟨min (δ / 3) (ε / 2), lt_min (by positivity) (half_pos hε), fun x y hxy ↦ ?_⟩
  have hxy_δ : dist x.1 y.1 < δ / 3 := by
    rw [← Subtype.dist_eq]; exact hxy.trans_le (min_le_left _ _)
  have hxy_ε : dist x.1 y.1 < ε / 2 := by
    rw [← Subtype.dist_eq]; exact hxy.trans_le (min_le_right _ _)
  have happrox : ∀ (u : M), u ∈ nonwanderingSet ⇑f →
      ∃ seq : ℕ → M, (∀ j, seq j ∈ Function.periodicPts ⇑f) ∧
        (∀ j, dist (seq j) u < min (δ / 3) (1 / ((j : ℝ) + 1))) ∧
        Tendsto seq atTop (𝓝 u) := fun u hu ↦ by
    have h1 : ∀ j : ℕ, ∃ p ∈ Function.periodicPts ⇑f,
        dist p u < min (δ / 3) (1 / ((j : ℝ) + 1)) := fun j ↦ by
      obtain ⟨p, hp_per, hp_dist⟩ := Metric.mem_closure_iff.mp (hdense hu)
        (min (δ / 3) (1 / ((j : ℝ) + 1))) (lt_min (by positivity) (by positivity))
      exact ⟨p, hp_per, by rwa [dist_comm]⟩
    choose seq hseq_per hseq_dist using h1
    refine ⟨seq, hseq_per, hseq_dist, Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    exact ⟨N, fun j hj ↦ (hseq_dist j).trans_le ((min_le_right _ _).trans <|
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)).trans
        hN.le)⟩
  obtain ⟨p, hp_per, hp_dist, hp_tend⟩ := happrox x.1 x.2
  obtain ⟨q, hq_per, hq_dist, hq_tend⟩ := happrox y.1 y.2
  have hex_wj : ∀ j : ℕ, ∃ wj ∈ nonwanderingSet ⇑f,
      (∀ n : ℕ, dist ((f ^ (n : ℤ)) wj) ((f ^ (n : ℤ)) (p j)) ≤ ε / 2) ∧
      (∀ n : ℕ, 0 < n → dist ((f ^ (-(n : ℤ))) wj) ((f ^ (-(n : ℤ))) (q j)) ≤ ε / 2) := by
    intro j
    obtain ⟨P, hP, hpP⟩ := hp_per j
    obtain ⟨Q, hQ, hqQ⟩ := hq_per j
    have hpΛ : p j ∈ nonwanderingSet ⇑f := periodicPt_mem_nonwanderingSet ⇑f hP hpP
    have hqΛ : q j ∈ nonwanderingSet ⇑f := periodicPt_mem_nonwanderingSet ⇑f hQ hqQ
    have hpq : dist (p j) (q j) < δ := by
      have h1 : dist (p j) x.1 < δ / 3 := (hp_dist j).trans_le (min_le_left _ _)
      have h2 : dist y.1 (q j) < δ / 3 := by
        rw [dist_comm]; exact (hq_dist j).trans_le (min_le_left _ _)
      linarith [dist_triangle4 (p j) x.1 y.1 (q j)]
    have hex_m : ∀ m : ℕ, ∃ wm ∈ nonwanderingSet ⇑f,
        (∀ n : ℕ, n < (m + 1) * P → dist ((f ^ (n : ℤ)) wm) ((f ^ (n : ℤ)) (p j)) ≤ ε / 2) ∧
        (∀ n : ℕ, 0 < n → n ≤ (m + 1) * Q →
          dist ((f ^ (-(n : ℤ))) wm) ((f ^ (-(n : ℤ))) (q j)) ≤ ε / 2) := fun m ↦ by
      obtain ⟨z, hL, hzΛ, hzpo, hzper, hzfwd, hzbwd⟩ :=
        exists_periodic_splice_pseudoOrbit hinv hpΛ hqΛ hP hQ hpP hqQ hδ_pos hpq (m + 1)
          (Nat.succ_pos m)
      obtain ⟨wm, hwm_sh, hwm_per⟩ := hshad z hzΛ hzpo
      refine ⟨wm, periodicPt_mem_nonwanderingSet ⇑f hL (hwm_per _ hL hzper), fun n hn ↦ ?_,
        fun n hn0 hnle ↦ ?_⟩
      · simpa only [hzfwd n hn] using hwm_sh (n : ℤ)
      · simpa only [hzbwd n hn0 hnle] using hwm_sh (-(n : ℤ))
    choose wseq hwseq_mem hwseq_fwd hwseq_bwd using hex_m
    obtain ⟨wj, hwj_mem, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hwseq_mem
    refine ⟨wj, hwj_mem, fun n ↦ ?_, fun n hn0 ↦ ?_⟩
    · refine le_of_tendsto
        (((f ^ (n : ℤ)).continuous.dist continuous_const).continuousAt.tendsto.comp hφ_tend) ?_
      filter_upwards [Filter.eventually_ge_atTop n] with i hi
      exact hwseq_fwd (φ i) n <| lt_of_lt_of_le
        (Nat.lt_succ_of_le (hi.trans (hφ_mono.id_le i))) (Nat.le_mul_of_pos_right _ hP)
    · refine le_of_tendsto
        (((f ^ (-(n : ℤ))).continuous.dist continuous_const).continuousAt.tendsto.comp hφ_tend) ?_
      filter_upwards [Filter.eventually_ge_atTop n] with i hi
      exact hwseq_bwd (φ i) n hn0 <|
        le_trans (hi.trans ((hφ_mono.id_le i).trans (Nat.le_succ _))) (Nat.le_mul_of_pos_right _ hQ)
  choose wj hwj_mem hwj_fwd hwj_bwd using hex_wj
  obtain ⟨w, hw_mem, ψ, hψ_mono, hψ_tend⟩ := hK.tendsto_subseq hwj_mem
  refine ⟨⟨w, hw_mem⟩, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [Subtype.dist_eq, restrictHomeomorph_zpow_coe_apply, restrictHomeomorph_zpow_coe_apply,
      dist_comm]
    have hle : dist ((f ^ (n : ℤ)) w) ((f ^ (n : ℤ)) x.1) ≤ ε / 2 :=
      le_of_tendsto (((f ^ (n : ℤ)).continuous.continuousAt.tendsto.comp hψ_tend).dist
        ((f ^ (n : ℤ)).continuous.continuousAt.tendsto.comp (hp_tend.comp hψ_mono.tendsto_atTop)))
        (Eventually.of_forall fun i ↦ hwj_fwd (ψ i) n)
    linarith
  · rw [Subtype.dist_eq, restrictHomeomorph_zpow_coe_apply, restrictHomeomorph_zpow_coe_apply,
      dist_comm]
    rcases n with _ | n
    · simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply]
      have hwx : dist w x.1 ≤ ε / 2 :=
        le_of_tendsto (hψ_tend.dist (hp_tend.comp hψ_mono.tendsto_atTop))
          (Eventually.of_forall fun i ↦ by simpa using hwj_fwd (ψ i) 0)
      linarith [dist_triangle w x.1 y.1]
    · have hle : dist ((f ^ (-((n + 1 : ℕ) : ℤ))) w) ((f ^ (-((n + 1 : ℕ) : ℤ))) y.1) ≤ ε / 2 :=
        le_of_tendsto
          (((f ^ (-((n + 1 : ℕ) : ℤ))).continuous.continuousAt.tendsto.comp hψ_tend).dist
            ((f ^ (-((n + 1 : ℕ) : ℤ))).continuous.continuousAt.tendsto.comp
              (hq_tend.comp hψ_mono.tendsto_atTop)))
          (Eventually.of_forall fun i ↦ hwj_bwd (ψ i) (n + 1) (Nat.succ_pos n))
      linarith

/-- **Topological Anosov Structure on $\Omega(f)$ for Axiom A Diffeomorphisms**: the restriction
of any Smale Axiom A diffeomorphism $f$ to its nonwandering set $\Omega(f)$ is a topological Anosov
homeomorphism (`Dynamics.IsTopologicalAnosov`). -/
theorem isTopologicalAnosov_restrict_nonwanderingSet_of_isAxiomADiffeo
    {f : M ≃ₜ M} (h : IsAxiomADiffeo I f)
    (hinv : ⇑f '' nonwanderingSet ⇑f = nonwanderingSet ⇑f) :
    IsTopologicalAnosov (restrictHomeomorph f hinv) := by
  have hK : IsCompact (nonwanderingSet ⇑f) := by rcases h.2.2.1 with ⟨C, lam, hC⟩; exact hC.1
  have : CompactSpace (nonwanderingSet ⇑f) := isCompact_iff_compactSpace.mp hK
  exact isTopologicalAnosov_iff_hasCanonicalCoordinates.mpr
    ⟨h.2.2.1.isTwoSidedExpansive_restrict hinv,
      hasCanonicalCoordinates_restrict_nonwanderingSet_of_isAxiomADiffeo h hinv⟩

/-- **Two-Sided Shadowing on $\Omega(f)$ for Axiom A Diffeomorphisms**: the restriction of any
Smale Axiom A diffeomorphism $f$ to its nonwandering set $\Omega(f)$ has the two-sided shadowing
property (`Dynamics.HasTwoSidedShadowing`). -/
theorem hasTwoSidedShadowing_restrict_nonwanderingSet_of_isAxiomADiffeo
    {f : M ≃ₜ M} (h : IsAxiomADiffeo I f)
    (hinv : ⇑f '' nonwanderingSet ⇑f = nonwanderingSet ⇑f) :
    HasTwoSidedShadowing (restrictHomeomorph f hinv) :=
  (isTopologicalAnosov_restrict_nonwanderingSet_of_isAxiomADiffeo h hinv).hasTwoSidedShadowing

end AxiomACanonicalCoordinates

end Dynamics
