/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hyperbolic.AnosovDiffeo
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Hyperbolic
public import PaperLib.Dynamics.Torus.Automorphism
public import PaperLib.Geometry.Riemannian.FlatTorus

import PaperLib.Dynamics.Hyperbolic.NonautonomousGreen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Projection
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Two-Sided Expansivity of Anosov Diffeomorphisms and Hyperbolic Toral Automorphisms

This module proves under standard Lean axioms that every Anosov diffeomorphism on a compact
finite-dimensional $C^1$ boundaryless Riemannian manifold is two-sided expansive, and that every
Euclidean hyperbolic integer matrix $A \in \mathrm{GL}_d(\mathbb{Z})$ induces an Anosov
diffeomorphism `(UnitAddTorus.matrixAutomorphism A).toHomeomorph` on `UnitAddTorus (Fin d)`.
Specializing to `UnitAddTorus.catMapGL` gives `[Nontrivial]` Anosov and expansivity witnesses on
`UnitAddTorus (Fin 2)`, contrasted with `Homeomorph.refl (UnitAddTorus (Fin 2))`.

## Main declarations

* `Dynamics.IsAnosovDiffeoWith.isTwoSidedExpansive`, `Dynamics.IsAnosovDiffeo.isTwoSidedExpansive`:
  two-sided expansivity of Anosov diffeomorphisms on compact Riemannian manifolds.
* `Dynamics.IsEuclideanHyperbolicMatrixWith.isAnosovDiffeoWith_matrixAutomorphism`,
  `Dynamics.IsEuclideanHyperbolicMatrix.isAnosovDiffeo_matrixAutomorphism`,
  `Dynamics.IsEuclideanHyperbolicMatrix.isTwoSidedExpansive_matrixAutomorphism`: Anosov and
  two-sided expansivity properties for hyperbolic toral automorphisms.
* `Dynamics.isAnosovDiffeoWith_catMapGL`, `Dynamics.isAnosovDiffeo_catMapGL`,
  `Dynamics.isTwoSidedExpansive_catMapGL`,
  `Dynamics.exists_nontrivial_isTwoSidedExpansive_anosov_manifold`,
  `Dynamics.not_isTwoSidedExpansive_refl_unitAddTorus`: cat map and `[Nontrivial]` witnesses.
-/

public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section ExpansivityChartHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_uniform_fderiv_radius_exp {U S : Set E} {g : E → E}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U) (hg : ContDiffOn ℝ 1 g U) {ε : ℝ}
    (hε : 0 < ε) : ∃ σ > 0, ∀ c ∈ S, Metric.closedBall c σ ⊆ U ∧
      ∀ v ∈ Metric.closedBall (0 : E) σ, ‖g (c + v) - g c - fderiv ℝ g c v‖ ≤ ε * ‖v‖ := by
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
    have hne : t.Nonempty := ⟨u, hut⟩; simp only [σ, hne, ↓reduceDIte]
    exact (Finset.inf'_le (f := fun x ↦ if hx : x ∈ S then σ_of x hx else 1) hut).trans_eq
      (by simp only [huS, ↓reduceDIte])
  have hcb_sub : Metric.closedBall c σ ⊆ Metric.closedBall u (2 * σ_of u huS) := fun w hw ↦ by
    rw [Metric.mem_closedBall] at hw ⊢; rw [Metric.mem_ball] at hcu; linarith [dist_triangle w c u]
  have hc_sub : Metric.closedBall c σ ⊆ U := hcb_sub.trans (hσ_U u huS)
  refine ⟨hc_sub, fun v hv ↦ ?_⟩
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
    (x := c) (Metric.mem_closedBall_self hσ0.le)
    (y := c + v) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
  rwa [show hfun (c + v) - hfun c = g (c + v) - g c - fderiv ℝ g c v by
    simp only [hfun, map_add]; abel, add_sub_cancel_left] at hmvt

private lemma cocycleFwd_telescope_fwd {A : ℤ → (E ≃L[ℝ] E)} {z R : ℤ → E}
    (hz : ∀ k : ℤ, z (k + 1) = A k (z k) + R k) (m : ℤ) (N : ℕ) :
    z (m + N) = cocycleFwd A m N (z m) +
      ∑ j ∈ Finset.range N, cocycleFwd A (m + (j + 1 : ℕ)) (N - (j + 1)) (R (m + j)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hz (m + N), ih, map_add, map_sum,
      Finset.sum_range_succ]
    have h1 : A (m + N) (cocycleFwd A m N (z m)) = cocycleFwd A m (N + 1) (z m) := by
      rw [cocycleFwd_succ]
    have h2 : ∑ j ∈ Finset.range N,
          A (m + N) (cocycleFwd A (m + (j + 1 : ℕ)) (N - (j + 1)) (R (m + j))) =
        ∑ j ∈ Finset.range N, cocycleFwd A (m + (j + 1 : ℕ)) (N + 1 - (j + 1)) (R (m + j)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
        rw [show N + 1 - (j + 1) = (N - (j + 1)) + 1 by omega, cocycleFwd_succ]; congr 2; omega
    have h3 : cocycleFwd A (m + (N + 1 : ℕ)) (N + 1 - (N + 1)) (R (m + N)) = R (m + N) := by simp
    rw [h1, h2, h3]; abel

private lemma cocycleFwd_telescope_bwd {A : ℤ → (E ≃L[ℝ] E)} {z R : ℤ → E}
    (hz : ∀ k : ℤ, z (k + 1) = A k (z k) + R k) (m : ℤ) (N : ℕ) :
    z m = (cocycleFwd A m N).symm (z (m + N)) -
      ∑ j ∈ Finset.range N, (cocycleFwd A m (j + 1)).symm (R (m + j)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : z (m + N) = (A (m + N)).symm (z (m + (N + 1 : ℕ)) - R (m + N)) := by
      apply (A (m + N)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, Nat.cast_add, Nat.cast_one, ← add_assoc,
        hz (m + N)]; abel
    have h1 : (cocycleFwd A m N).symm (z (m + N)) =
        (cocycleFwd A m (N + 1)).symm (z (m + (N + 1 : ℕ))) -
          (cocycleFwd A m (N + 1)).symm (R (m + N)) := by
      rw [hstep, map_sub, map_sub, cocycleFwd_symm_succ, cocycleFwd_symm_succ]
    rw [ih, h1, Finset.sum_range_succ]; abel

end ExpansivityChartHelpers

section ExpansivityRiemannianCharts

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private structure ExpChart (z : M) where
  (r ρ K : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (hK : 1 ≤ K)
  hsrc : Metric.closedBall z (7 * r) ⊆ (chartAt H z).source
  htriv : ∀ p ∈ Metric.closedBall z (7 * r),
    ‖(trivializationAt E (TangentSpace I) z).continuousLinearMapAt ℝ p‖ ≤ K
  hsymmL : ∀ p ∈ Metric.closedBall z (7 * r),
    ‖(trivializationAt E (TangentSpace I) z).symmL ℝ p‖ ≤ K
  hlip_φ : ∀ p ∈ Metric.closedBall z (2 * r), ∀ q ∈ Metric.closedBall z (2 * r),
    dist (extChartAt I z p) (extChartAt I z q) ≤ K * dist p q
  htgt : Metric.closedBall (extChartAt I z z) (3 * ρ) ⊆ (extChartAt I z).target
  hmap_φ : ∀ p ∈ Metric.closedBall z (2 * r), extChartAt I z p ∈ Metric.ball (extChartAt I z z) ρ

private lemma expChart_dist_le [IsRiemannianManifold I M] {z : M} {r K : ℝ} (hr : 0 < r)
    (hK : 1 ≤ K) (hsrc : Metric.ball z (7 * r) ⊆ (chartAt H z).source)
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
    have hzq : dist z q ≤ 2 * r := by rwa [dist_comm]
    have hpq_le : dist p q ≤ 4 * r := by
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

private noncomputable def expChartAt [I.Boundaryless]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] (z : M) : ExpChart (I := I) z :=
  Classical.choice <| by
    obtain ⟨C₁, -, hC₁⟩ := eventually_norm_trivializationAt_lt E (TangentSpace I) z
    obtain ⟨C₂, -, hC₂⟩ := eventually_norm_symmL_trivializationAt_lt E (TangentSpace I) z
    obtain ⟨R₁, hR₁, hR₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.Eventually.and (chart_source_mem_nhds H z) (hC₁.and hC₂))
    obtain ⟨ρ₂, hρ₂, hρ₂_tgt⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := I) z) _
      (mem_extChartAt_target (I := I) z)
    let ρ : ℝ := ρ₂ / 4
    have hρ : 0 < ρ := by positivity
    let K : ℝ := max 1 (max C₁ C₂)
    have hC₁K : C₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hC₂K : C₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨R₂, hR₂, hR₂_map⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_extChartAt (I := I) z) ρ hρ
    let r : ℝ := min (R₁ / 8) (R₂ / 3)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have h7r : Metric.closedBall z (7 * r) ⊆ Metric.ball z R₁ := fun p hp ↦ by
      rw [Metric.mem_closedBall] at hp; rw [Metric.mem_ball]; dsimp only [r] at hp
      linarith [min_le_left (R₁ / 8) (R₂ / 3)]
    have h3ρ :
        Metric.closedBall (extChartAt I z z) (3 * ρ) ⊆ Metric.ball (extChartAt I z z) ρ₂ :=
      fun u hu ↦ by
        rw [Metric.mem_closedBall] at hu; rw [Metric.mem_ball]; dsimp only [ρ] at hu; linarith
    exact ⟨⟨r, ρ, K, hr, hρ, le_max_left _ _, fun p hp ↦ (hR₁_prop p (h7r hp)).1,
      fun p hp ↦ (hR₁_prop p (h7r hp)).2.1.le.trans hC₁K,
      fun p hp ↦ (hR₁_prop p (h7r hp)).2.2.le.trans hC₂K,
      fun p hp q hq ↦ expChart_dist_le hr (le_max_left _ _)
        (fun x hx ↦ (hR₁_prop x (h7r (Metric.ball_subset_closedBall hx))).1)
        (fun x hx ↦ (hR₁_prop x (h7r (Metric.ball_subset_closedBall hx))).2.1.le.trans hC₁K) hp hq,
      fun u hu ↦ hρ₂_tgt (h3ρ hu), fun p hp ↦ by
        rw [Metric.mem_closedBall] at hp; rw [Metric.mem_ball]; dsimp only [r] at hp
        exact hR₂_map (by linarith [min_le_right (R₁ / 8) (R₂ / 3)])⟩⟩

end ExpansivityRiemannianCharts

section ExpansivityMFDerivIterates

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma contMDiff_iterate_exp {f : M → M} (hf : ContMDiff I I 1 f) (n : ℕ) :
    ContMDiff I I 1 (f^[n]) := by
  induction n with
  | zero => exact contMDiff_id
  | succ n ih => rw [Function.iterate_succ]; exact ih.comp hf

private lemma mfderiv_iterate_add_exp {f : M → M} (hf : ContMDiff I I 1 f) (m n : ℕ) (x : M) :
    mfderiv I I (f^[m + n]) x = (mfderiv I I (f^[m]) (f^[n] x)).comp (mfderiv I I (f^[n]) x) := by
  rw [Function.iterate_add]
  exact mfderiv_comp x ((contMDiff_iterate_exp hf m _).mdifferentiableAt one_ne_zero)
    ((contMDiff_iterate_exp hf n _).mdifferentiableAt one_ne_zero)

private lemma mfderiv_symm_comp_mfderiv_exp {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x : M) :
    (mfderiv I I f.symm (f x)).comp (mfderiv I I f x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [← mfderiv_comp x ((hfs (f x)).mdifferentiableAt one_ne_zero)
    ((hf x).mdifferentiableAt one_ne_zero), show (f.symm : M → M) ∘ f = id from
    funext f.symm_apply_apply, mfderiv_id]

private lemma mfderiv_comp_mfderiv_symm_exp {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x : M) :
    (mfderiv I I f (f.symm x)).comp (mfderiv I I f.symm x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  mfderiv_symm_comp_mfderiv_exp (f := f.symm) hfs hf x

private lemma mfderiv_symm_iterate_comp_exp {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (n : ℕ) (x : M) :
    (mfderiv I I (f.symm^[n]) (f^[n] x)).comp (mfderiv I I (f^[n]) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [← mfderiv_comp x ((contMDiff_iterate_exp hfs n _).mdifferentiableAt one_ne_zero)
    ((contMDiff_iterate_exp hf n _).mdifferentiableAt one_ne_zero),
    show (f.symm^[n] : M → M) ∘ (f^[n]) = id from
      funext (Function.LeftInverse.iterate f.symm_apply_apply n), mfderiv_id]

end ExpansivityMFDerivIterates

section ExpansivityOrbitCocycle

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private lemma fderiv_chart_comp_eq_exp [I.Boundaryless] {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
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
    exact hs.symm.trans (congrFun (Trivialization.symm_continuousLinearEquivAt_eq
      (e := trivializationAt E (TangentSpace I) a) (R := ℝ) ha') v).symm
  have hφ_triv : ∀ w : TangentSpace I (f z), mfderiv I 𝓘(ℝ, E) (extChartAt I b) (f z) w =
      (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f z) hb' w := fun w ↦
    (DFunLike.congr_fun (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hb)
      w).symm.trans (congrFun (Trivialization.coe_continuousLinearEquivAt_eq
        (e := trivializationAt E (TangentSpace I) b) (R := ℝ) hb') w).symm
  change fderiv ℝ (extChartAt I b ∘ f ∘ (extChartAt I a).symm) (extChartAt I a z) v = _
  rw [h1]
  change mfderiv I 𝓘(ℝ, E) (extChartAt I b) (f z)
    (mfderiv I I f z (mfderivWithin 𝓘(ℝ, E) I (extChartAt I a).symm univ (extChartAt I a z) v)) = _
  rw [hsymm_triv, hφ_triv]

private lemma trivEquiv_congr_exp {a₁ a₂ y₁ y₂ : M} (ha : a₁ = a₂) (hy : y₁ = y₂)
    (h1 : y₁ ∈ (chartAt H a₁).source) (h2 : y₂ ∈ (chartAt H a₂).source)
    (u₁ : TangentSpace I y₁) (u₂ : TangentSpace I y₂) (hu : ∀ h : y₁ = y₂, Eq.ndrec u₁ h = u₂) :
    (trivializationAt E (TangentSpace I) a₁).continuousLinearEquivAt ℝ y₁ h1 u₁ =
      (trivializationAt E (TangentSpace I) a₂).continuousLinearEquivAt ℝ y₂ h2 u₂ := by
  subst ha; subst hy; exact congrArg _ (hu rfl)

private lemma trivEquiv_heq_congr_exp {a₁ a₂ y₁ y₂ : M} (ha : a₁ = a₂) (hy : y₁ = y₂)
    (h1 : y₁ ∈ (chartAt H a₁).source) (h2 : y₂ ∈ (chartAt H a₂).source)
    (u₁ : TangentSpace I y₁) (u₂ : TangentSpace I y₂) (hu : HEq u₁ u₂) :
    (trivializationAt E (TangentSpace I) a₁).continuousLinearEquivAt ℝ y₁ h1 u₁ =
      (trivializationAt E (TangentSpace I) a₂).continuousLinearEquivAt ℝ y₂ h2 u₂ := by
  subst ha; subst hy; rw [eq_of_heq hu]

private lemma triv_mfderiv_step_congr_exp {f : M → M} {a₁ a₂ b₁ b₂ z₁ z₂ : M}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hz : z₁ = z₂)
    (hs1 : z₁ ∈ (chartAt H a₁).source) (hs2 : z₂ ∈ (chartAt H a₂).source)
    (hf1 : f z₁ ∈ (chartAt H b₁).source) (hf2 : f z₂ ∈ (chartAt H b₂).source) (v : E) :
    (trivializationAt E (TangentSpace I) b₁).continuousLinearEquivAt ℝ (f z₁) hf1
      (mfderiv I I f z₁ (((trivializationAt E (TangentSpace I) a₁).continuousLinearEquivAt ℝ
        z₁ hs1).symm v)) =
    (trivializationAt E (TangentSpace I) b₂).continuousLinearEquivAt ℝ (f z₂) hf2
      (mfderiv I I f z₂ (((trivializationAt E (TangentSpace I) a₂).continuousLinearEquivAt ℝ
        z₂ hs2).symm v)) := by
  subst ha; subst hb; subst hz; rfl

private lemma cocycleFwd_iterate_exp {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    {A : ℤ → (E ≃L[ℝ] E)} {m : ℤ} {k : ℕ} {z : M} {a : ℕ → M}
    (hz_src : ∀ j ≤ k, f^[j] z ∈ (chartAt H (a j)).source)
    (hA : ∀ j (hj : j < k) (v : E), A (m + j) v =
      (trivializationAt E (TangentSpace I) (a (j + 1))).continuousLinearEquivAt ℝ (f (f^[j] z))
        (by change f (f^[j] z) ∈ (chartAt H (a (j + 1))).source
            rw [← Function.iterate_succ_apply' f j z]; exact hz_src (j + 1) hj)
        (mfderiv I I f (f^[j] z) (((trivializationAt E (TangentSpace I)
          (a j)).continuousLinearEquivAt ℝ (f^[j] z) (hz_src j hj.le)).symm v))) (v : E) :
    cocycleFwd A m k v =
      (trivializationAt E (TangentSpace I) (a k)).continuousLinearEquivAt ℝ (f^[k] z)
        (hz_src k le_rfl) (mfderiv I I (f^[k]) z (((trivializationAt E (TangentSpace I)
          (a 0)).continuousLinearEquivAt ℝ z (hz_src 0 (Nat.zero_le k))).symm v)) := by
  induction k with
  | zero =>
    rw [cocycleFwd_zero, ContinuousLinearEquiv.refl_apply]
    have h0 : mfderiv I I (f^[0]) z = ContinuousLinearMap.id ℝ (TangentSpace I z) := by
      simp only [Function.iterate_zero]; exact mfderiv_id
    refine ((trivEquiv_congr_exp rfl rfl (hz_src 0 le_rfl) (hz_src 0 (Nat.zero_le 0)) _
      (((trivializationAt E (TangentSpace I) (a 0)).continuousLinearEquivAt ℝ z
        (hz_src 0 (Nat.zero_le 0))).symm v) fun _ ↦ by simp only [h0]; rfl).trans
      (ContinuousLinearEquiv.apply_symm_apply _ v)).symm
  | succ k ih =>
    rw [cocycleFwd_succ, ih (fun j hj ↦ hz_src j (by omega)) (fun j hj ↦ hA j (by omega)),
      hA k (Nat.lt_succ_self k), ContinuousLinearEquiv.symm_apply_apply]
    set v₀ : TangentSpace I z := ((trivializationAt E (TangentSpace I)
      (a 0)).continuousLinearEquivAt ℝ z (hz_src 0 (Nat.zero_le _))).symm v
    have hcomp := DFunLike.congr_fun (mfderiv_iterate_add_exp hf 1 k z) v₀
    change mfderiv I I (f^[1 + k]) z v₀ = mfderiv I I (f^[1]) (f^[k] z) (mfderiv I I (f^[k]) z v₀)
      at hcomp
    rw [Function.iterate_one, show (1 : ℕ) + k = k + 1 by omega] at hcomp; rw [hcomp]
    exact trivEquiv_heq_congr_exp rfl (Function.iterate_succ_apply' f k z).symm _ _ _ _ HEq.rfl

private lemma cocycleFwd_iterate_symm_exp {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) {A : ℤ → (E ≃L[ℝ] E)} {m : ℤ} {k : ℕ} {w : M} {a : ℕ → M}
    (hw_src : ∀ j ≤ k, f^[j] (f.symm^[k] w) ∈ (chartAt H (a j)).source)
    (hA : ∀ j (hj : j < k) (v : E), A (m + j) v =
      (trivializationAt E (TangentSpace I) (a (j + 1))).continuousLinearEquivAt ℝ
        (f (f^[j] (f.symm^[k] w))) (by
          change f (f^[j] (f.symm^[k] w)) ∈ (chartAt H (a (j + 1))).source
          rw [← Function.iterate_succ_apply' f j (f.symm^[k] w)]; exact hw_src (j + 1) hj)
        (mfderiv I I f (f^[j] (f.symm^[k] w)) (((trivializationAt E (TangentSpace I)
          (a j)).continuousLinearEquivAt ℝ (f^[j] (f.symm^[k] w)) (hw_src j hj.le)).symm v)))
    (hw_end : w ∈ (chartAt H (a k)).source) (v : E) :
    (cocycleFwd A m k).symm v =
      (trivializationAt E (TangentSpace I) (a 0)).continuousLinearEquivAt ℝ (f.symm^[k] w)
        (hw_src 0 (Nat.zero_le k)) (mfderiv I I (f.symm^[k]) w
          (((trivializationAt E (TangentSpace I) (a k)).continuousLinearEquivAt ℝ w
            hw_end).symm v)) := by
  apply (cocycleFwd A m k).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, cocycleFwd_iterate_exp hf hw_src hA,
    ContinuousLinearEquiv.symm_apply_apply]
  have hinv := DFunLike.congr_fun (mfderiv_symm_iterate_comp_exp (f := f.symm) hfs hf k w)
    (((trivializationAt E (TangentSpace I) (a k)).continuousLinearEquivAt ℝ w hw_end).symm v)
  change mfderiv I I (f^[k]) (f.symm^[k] w) (mfderiv I I (f.symm^[k]) w _) = _ at hinv
  rw [hinv]
  exact ((trivEquiv_heq_congr_exp rfl (Function.RightInverse.iterate f.apply_symm_apply k w)
    (hw_src k le_rfl) hw_end _ _ HEq.rfl).trans (ContinuousLinearEquiv.apply_symm_apply _ v)).symm

private noncomputable def exactOrbitCocycle {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (p idx : ℤ → M) (hp_step : ∀ k : ℤ, f (p k) = p (k + 1))
    (hp_src : ∀ k : ℤ, p k ∈ (chartAt H (idx k)).source) (k : ℤ) : E ≃L[ℝ] E :=
  let J : ∀ (a z : M), z ∈ (chartAt H a).source → (TangentSpace I z ≃L[ℝ] E) := fun a z hz ↦
    (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z hz
  let Df_equiv : ∀ z : M, TangentSpace I z ≃L[ℝ] TangentSpace I (f z) := fun z ↦
    ContinuousLinearEquiv.equivOfInverse (mfderiv I I f z) (mfderiv I I f.symm (f z))
      (fun v ↦ DFunLike.congr_fun (mfderiv_symm_comp_mfderiv_exp hf hfs z) v) (fun w ↦ by
        have h2 := DFunLike.congr_fun (mfderiv_comp_mfderiv_symm_exp hf hfs (f z)) w
        change mfderiv I I f (f.symm (f z)) (mfderiv I I f.symm (f z) w) = w at h2
        rwa [f.symm_apply_apply] at h2)
  ((J (idx k) (p k) (hp_src k)).symm.trans (Df_equiv (p k))).trans
    (J (idx (k + 1)) (f (p k)) (by rw [hp_step k]; exact hp_src (k + 1)))

private lemma exactOrbitCocycle_eq_fderiv [I.Boundaryless] {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (p idx : ℤ → M) (hp_step : ∀ k : ℤ, f (p k) = p (k + 1))
    (hp_src : ∀ k : ℤ, p k ∈ (chartAt H (idx k)).source) (k : ℤ) :
    (exactOrbitCocycle hf hfs p idx hp_step hp_src k : E →L[ℝ] E) =
      fderiv ℝ (fun u ↦ extChartAt I (idx (k + 1)) (f ((extChartAt I (idx k)).symm u)))
        (extChartAt I (idx k) (p k)) :=
  ContinuousLinearMap.ext fun v ↦
    (fderiv_chart_comp_eq_exp hf (hp_src k) (by rw [hp_step k]; exact hp_src (k + 1)) v).symm

private lemma exactOrbitCocycle_apply {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (p idx : ℤ → M) (hp_step : ∀ k : ℤ, f (p k) = p (k + 1))
    (hp_src : ∀ k : ℤ, p k ∈ (chartAt H (idx k)).source) (k : ℤ) (v : E) :
    exactOrbitCocycle hf hfs p idx hp_step hp_src k v =
      (trivializationAt E (TangentSpace I) (idx (k + 1))).continuousLinearEquivAt ℝ (f (p k))
        (by rw [hp_step k]; exact hp_src (k + 1)) (mfderiv I I f (p k)
          (((trivializationAt E (TangentSpace I) (idx k)).continuousLinearEquivAt ℝ (p k)
            (hp_src k)).symm v)) := rfl

private lemma inCoord_comm_step {f : M → M} {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPinv : ∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    {a b x y : M} (hy : f x = y) (hx : x ∈ (chartAt H a).source)
    (hy_src : y ∈ (chartAt H b).source) (v : E) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) b y b y (P y)
      ((trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f x)
        (by rw [hy]; exact hy_src) (mfderiv I I f x
          (((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ x hx).symm v))) =
    (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f x)
      (by rw [hy]; exact hy_src) (mfderiv I I f x
        (((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ x hx).symm
          (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            a x a x (P x) v))) := by
  subst hy
  have hx' : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := hx
  have hy' : f x ∈ (trivializationAt E (TangentSpace I) b).baseSet := hy_src
  set Ja := (trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ x hx'
  set Jb := (trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f x) hy'
  rw [ContinuousLinearMap.inCoordinates_eq hy' hy', ContinuousLinearMap.inCoordinates_eq hx' hx']
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [Jb.symm_apply_apply, Ja.symm_apply_apply]
  exact congrArg Jb (DFunLike.congr_fun (hPinv x) (Ja.symm v)).symm

private lemma cocycleFwd_exact_comm_proj {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hPinv : ∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (p idx : ℤ → M) (hp_step : ∀ k : ℤ, f (p k) = p (k + 1))
    (hp_src : ∀ k : ℤ, p k ∈ (chartAt H (idx k)).source) :
    let A := exactOrbitCocycle hf hfs p idx hp_step hp_src
    let Pc : ℤ → (E →L[ℝ] E) := fun k ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
      (TangentSpace I) (idx k) (p k) (idx k) (p k) (P (p k))
    (∀ (m : ℤ) (k : ℕ) (v : E), Pc (m + k) (cocycleFwd A m k v) = cocycleFwd A m k (Pc m v)) ∧
    (∀ (m : ℤ) (k : ℕ) (v : E), (cocycleFwd A m k).symm (v - Pc (m + k) v) =
      (cocycleFwd A m k).symm v - Pc m ((cocycleFwd A m k).symm v)) := by
  intro A Pc
  have hstep : ∀ (j : ℤ) (v : E), Pc (j + 1) (A j v) = A j (Pc j v) := fun j v ↦
    inCoord_comm_step hPinv (hp_step j) (hp_src j) (hp_src (j + 1)) v
  have hfwd : ∀ (m : ℤ) (k : ℕ) (v : E),
      Pc (m + k) (cocycleFwd A m k v) = cocycleFwd A m k (Pc m v) := fun m k v ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [cocycleFwd_succ, cocycleFwd_succ, Nat.cast_add, Nat.cast_one, ← add_assoc,
        hstep (m + k), ih]
  refine ⟨hfwd, fun m k v ↦ ?_⟩
  rw [map_sub, show (cocycleFwd A m k).symm (Pc (m + k) v) = Pc m ((cocycleFwd A m k).symm v) from
    (cocycleFwd A m k).injective (by
      rw [ContinuousLinearEquiv.apply_symm_apply, ← hfwd m k,
        ContinuousLinearEquiv.apply_symm_apply])]

section
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma triv_symm_norm_congr_chart {a₁ a₂ z₁ z₂ : M} (ha : a₁ = a₂) (hz : z₁ = z₂)
    (h1 : z₁ ∈ (chartAt H a₁).source) (h2 : z₂ ∈ (chartAt H a₂).source) (v : E) :
    ‖((trivializationAt E (TangentSpace I) a₁).continuousLinearEquivAt ℝ z₁ h1).symm v‖ =
      ‖((trivializationAt E (TangentSpace I) a₂).continuousLinearEquivAt ℝ z₂ h2).symm v‖ := by
  subst ha; subst hz; rfl

private lemma triv_coe_norm_le_congr_chart {a₁ a₂ z₁ z₂ : M} (ha : a₁ = a₂) (hz : z₁ = z₂)
    (h1 : z₁ ∈ (chartAt H a₁).source) (h2 : z₂ ∈ (chartAt H a₂).source) {C : ℝ}
    (hC : ∀ w : TangentSpace I z₂,
      ‖(trivializationAt E (TangentSpace I) a₂).continuousLinearEquivAt ℝ z₂ h2 w‖ ≤ C * ‖w‖)
    (w : TangentSpace I z₁) :
    ‖(trivializationAt E (TangentSpace I) a₁).continuousLinearEquivAt ℝ z₁ h1 w‖ ≤ C * ‖w‖ := by
  subst ha; subst hz; exact hC w

private lemma exp_norm_fwd_bound {f : M ≃ₜ M} {C lam K_max M_P : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hlam0 : 0 ≤ lam) (hK : 0 ≤ K_max)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hfwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    {a b z : M} (ha : z ∈ (chartAt H a).source) (hb : f^[k] z ∈ (chartAt H b).source)
    (hJa_symm : ∀ v : E,
      ‖((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ z ha).symm v‖ ≤
        K_max * ‖v‖)
    (hJb : ∀ w : TangentSpace I (f^[k] z),
      ‖(trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f^[k] z) hb w‖ ≤
        K_max * ‖w‖)
    (hPa : ‖ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      a z a z (P z)‖ ≤ M_P) (v : E) :
    ‖(trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f^[k] z) hb
      (mfderiv I I (f^[k]) z (((trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ
        z ha).symm (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
          a z a z (P z) v)))‖ ≤ C * K_max ^ 2 * (1 + M_P) * lam ^ k * ‖v‖ := by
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
  have h1 : ‖(trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ (f^[k] z) hb
      (mfderiv I I (f^[k]) z (P z (Ja.symm v)))‖ ≤ K_max * (C * lam ^ k * (K_max * M_P * ‖v‖)) :=
    (hJb _).trans <| mul_le_mul_of_nonneg_left
      ((hfwd z k _).trans (mul_le_mul_of_nonneg_left hPv (by positivity))) hK
  nlinarith

private lemma exp_norm_bwd_bound {f : M ≃ₜ M} {C lam K_max M_P : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hlam0 : 0 ≤ lam) (hK : 0 ≤ K_max)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hbwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    {a b z : M} (hb : z ∈ (chartAt H b).source) (ha : f.symm^[k] z ∈ (chartAt H a).source)
    (hJb_symm : ∀ v : E,
      ‖((trivializationAt E (TangentSpace I) b).continuousLinearEquivAt ℝ z hb).symm v‖ ≤
        K_max * ‖v‖)
    (hJa : ∀ w : TangentSpace I (f.symm^[k] z),
      ‖(trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ (f.symm^[k] z) ha w‖ ≤
        K_max * ‖w‖)
    (hPb : ‖ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      b z b z (P z)‖ ≤ M_P) (v : E) :
    ‖(trivializationAt E (TangentSpace I) a).continuousLinearEquivAt ℝ (f.symm^[k] z) ha
      (mfderiv I I (f.symm^[k]) z (((trivializationAt E (TangentSpace I) b).continuousLinearEquivAt
        ℝ z hb).symm (v - ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
          b z b z (P z) v)))‖ ≤ C * K_max ^ 2 * (1 + M_P) * lam ^ k * ‖v‖ := by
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

private lemma exactOrbitCocycle_fwd_bwd_bounds {f : M ≃ₜ M} {C lam K_max M_P : ℝ}
    (hC : 0 ≤ C) (hlam0 : 0 ≤ lam) (hK : 0 ≤ K_max)
    (hf : ContMDiff I I 1 f) (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hfwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖)
    (hbwd : ∀ (x : M) (n : ℕ) (v : TangentSpace I x),
      ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)
    (p idx : ℤ → M) (hp_step : ∀ k : ℤ, f (p k) = p (k + 1))
    (hp_src : ∀ k : ℤ, p k ∈ (chartAt H (idx k)).source)
    (hJ_symm : ∀ (k : ℤ) (v : E),
      ‖((trivializationAt E (TangentSpace I) (idx k)).continuousLinearEquivAt ℝ (p k)
        (hp_src k)).symm v‖ ≤ K_max * ‖v‖)
    (hJ_coe : ∀ (k : ℤ) (w : TangentSpace I (p k)),
      ‖(trivializationAt E (TangentSpace I) (idx k)).continuousLinearEquivAt ℝ (p k)
        (hp_src k) w‖ ≤ K_max * ‖w‖)
    (hPc_le : ∀ k : ℤ, ‖ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      (idx k) (p k) (idx k) (p k) (P (p k))‖ ≤ M_P) :
    let A := exactOrbitCocycle hf hfs p idx hp_step hp_src
    let Pc : ℤ → (E →L[ℝ] E) := fun k ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E
      (TangentSpace I) (idx k) (p k) (idx k) (p k) (P (p k))
    (∀ (a : ℤ) (d : ℕ) (v : E),
      ‖cocycleFwd A a d (Pc a v)‖ ≤ C * K_max ^ 2 * (1 + M_P) * lam ^ d * ‖v‖) ∧
    (∀ (a : ℤ) (d : ℕ) (v : E),
      ‖(cocycleFwd A a d).symm (v - Pc (a + d) v)‖ ≤
        C * K_max ^ 2 * (1 + M_P) * lam ^ d * ‖v‖) := by
  intro A Pc
  have hp_iter : ∀ (a : ℤ) (d : ℕ), f^[d] (p a) = p (a + d) := fun a d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih, hp_step, Nat.cast_add, Nat.cast_one, add_assoc]
  have hA_fwd : ∀ (a : ℤ) (d j : ℕ) (_ : j < d) (v : E), A (a + j) v =
      (trivializationAt E (TangentSpace I) (idx (a + ((j + 1 : ℕ) : ℤ)))).continuousLinearEquivAt
        ℝ (f (f^[j] (p a)))
        (by change f (f^[j] (p a)) ∈ (chartAt H (idx (a + ((j + 1 : ℕ) : ℤ)))).source
            rw [← Function.iterate_succ_apply' f j, hp_iter]; exact hp_src _)
        (mfderiv I I f (f^[j] (p a)) (((trivializationAt E (TangentSpace I)
          (idx (a + j))).continuousLinearEquivAt ℝ (f^[j] (p a))
            (by rw [hp_iter]; exact hp_src _)).symm v)) := fun a d j _ v ↦
    (exactOrbitCocycle_apply hf hfs p idx hp_step hp_src _ v).trans
      (triv_mfderiv_step_congr_exp rfl (congrArg idx (by omega)) (hp_iter a j).symm _ _ _ _ v)
  refine ⟨fun a d v ↦ ?_, fun a d v ↦ ?_⟩
  · have hidx0 : idx (a + ((0 : ℕ) : ℤ)) = idx a := congrArg idx (by simp)
    have ha_seq : ∀ j ≤ d, f^[j] (p a) ∈ (chartAt H (idx (a + j))).source :=
      fun j _ ↦ by rw [hp_iter]; exact hp_src _
    rw [cocycleFwd_iterate_exp hf ha_seq (hA_fwd a d)]
    have h0 : p a ∈ (chartAt H (idx (a + ((0 : ℕ) : ℤ)))).source := ha_seq 0 (Nat.zero_le d)
    have hJ0 : ∀ w : E, ‖((trivializationAt E (TangentSpace I)
        (idx (a + ((0 : ℕ) : ℤ)))).continuousLinearEquivAt ℝ (p a) h0).symm w‖ ≤ K_max * ‖w‖ :=
      fun w ↦ (triv_symm_norm_congr_chart hidx0 rfl h0 (hp_src a) w).le.trans (hJ_symm a w)
    have hJd : ∀ w : TangentSpace I (f^[d] (p a)), ‖(trivializationAt E (TangentSpace I)
        (idx (a + d))).continuousLinearEquivAt ℝ (f^[d] (p a)) (ha_seq d le_rfl) w‖ ≤ K_max * ‖w‖ :=
      triv_coe_norm_le_congr_chart rfl (hp_iter a d) (ha_seq d le_rfl) (hp_src (a + d))
        (hJ_coe (a + d))
    have hPc_eq0 : ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        (idx (a + ((0 : ℕ) : ℤ))) (p a) (idx (a + ((0 : ℕ) : ℤ))) (p a) (P (p a)) = Pc a := by
      dsimp only [Pc]; simp only [Nat.cast_zero, add_zero]
    have hP0 : ‖ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        (idx (a + ((0 : ℕ) : ℤ))) (p a) (idx (a + ((0 : ℕ) : ℤ))) (p a) (P (p a))‖ ≤ M_P :=
      hPc_eq0 ▸ hPc_le a
    rw [← congrArg (· v) hPc_eq0]
    exact exp_norm_fwd_bound (k := d) hC hlam0 hK hfwd h0 (ha_seq d le_rfl) hJ0 hJd hP0 v
  · have hback : f.symm^[d] (p (a + d)) = p a := by
      rw [← hp_iter a d]; exact Function.LeftInverse.iterate f.symm_apply_apply d (p a)
    have ha_src : ∀ j ≤ d, f^[j] (f.symm^[d] (p (a + d))) ∈ (chartAt H (idx (a + j))).source :=
      fun j _ ↦ by rw [hback, hp_iter]; exact hp_src _
    have hA_bwd : ∀ j (hj : j < d) (u : E), A (a + j) u =
        (trivializationAt E (TangentSpace I) (idx (a + ((j + 1 : ℕ) : ℤ)))).continuousLinearEquivAt
          ℝ (f (f^[j] (f.symm^[d] (p (a + d)))))
          (by change f (f^[j] (f.symm^[d] (p (a + d)))) ∈
                (chartAt H (idx (a + ((j + 1 : ℕ) : ℤ)))).source
              rw [← Function.iterate_succ_apply' f j]; exact ha_src (j + 1) hj)
          (mfderiv I I f (f^[j] (f.symm^[d] (p (a + d)))) (((trivializationAt E (TangentSpace I)
            (idx (a + j))).continuousLinearEquivAt ℝ (f^[j] (f.symm^[d] (p (a + d))))
              (ha_src j hj.le)).symm u)) := fun j hj u ↦
      (hA_fwd a d j hj u).trans (triv_mfderiv_step_congr_exp rfl rfl (by rw [hback]) _ _ _ _ u)
    rw [cocycleFwd_iterate_symm_exp hf hfs (w := p (a + d)) (a := fun j ↦ idx (a + j))
      ha_src hA_bwd (hp_src _)]
    have h0 : f.symm^[d] (p (a + d)) ∈ (chartAt H (idx (a + ((0 : ℕ) : ℤ)))).source :=
      ha_src 0 (Nat.zero_le d)
    have hJ0_coe : ∀ w : TangentSpace I (f.symm^[d] (p (a + d))),
        ‖(trivializationAt E (TangentSpace I) (idx (a + ((0 : ℕ) : ℤ)))).continuousLinearEquivAt
          ℝ (f.symm^[d] (p (a + d))) h0 w‖ ≤ K_max * ‖w‖ :=
      triv_coe_norm_le_congr_chart (congrArg idx (by simp)) hback h0 (hp_src a) (hJ_coe a)
    exact exp_norm_bwd_bound (k := d) hC hlam0 hK hbwd (hp_src (a + d)) h0
      (hJ_symm (a + d)) hJ0_coe (hPc_le (a + d)) v

end

end ExpansivityOrbitCocycle

section AnosovExpansivity

private lemma sum_range_rev_pow_le_exp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ (n - (k + 1)) ≤ (1 - r)⁻¹ := by
  have hrev : ∑ k ∈ Finset.range n, r ^ (n - (k + 1)) = ∑ j ∈ Finset.range n, r ^ j :=
    Finset.sum_bij (fun k _ ↦ n - (k + 1))
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
      (fun j hj ↦ ⟨n - (j + 1), Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ ↦ rfl)
  rw [hrev]
  exact ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range n)
    fun k _ ↦ pow_nonneg hr0 k).trans_eq (tsum_geometric_of_lt_one hr0 hr1)

private lemma sum_range_pow_succ_le_exp {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ (k + 1) ≤ (1 - r)⁻¹ :=
  (Finset.sum_le_sum fun k _ ↦ by
    rw [pow_succ']; exact mul_le_of_le_one_left (pow_nonneg hr0 k) hr1.le).trans <|
    ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range n)
      fun k _ ↦ pow_nonneg hr0 k).trans_eq (tsum_geometric_of_lt_one hr0 hr1)

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- Every Anosov diffeomorphism on a compact finite-dimensional $C^1$ boundaryless Riemannian
manifold is two-sided expansive. -/
theorem IsAnosovDiffeoWith.isTwoSidedExpansive
    {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) : IsTwoSidedExpansive f := by
  classical
  by_cases hM : IsEmpty M
  · exact ⟨1, zero_lt_one, fun x ↦ hM.elim x⟩
  have : Nonempty M := not_isEmpty_iff.mp hM
  rcases h with ⟨hC, hlam0, hlam1, hf, hfs, P, -, hPinv, hPcont, hfwd, hbwd⟩
  let ch : ∀ z : M, ExpChart (I := I) z := fun z ↦ expChartAt (I := I) z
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
      let trivH :=
        trivializationAt (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) a
      exact (continuous_snd.comp_continuousOn <| trivH.continuousOn.comp hPcont.continuousOn
        fun q hq ↦ trivH.mem_source.mpr ⟨hsub hq, hsub hq⟩).congr fun _ _ ↦ rfl
  have hP_bound : ∀ a ∈ s, ∃ M_a ≥ 1, ∀ z ∈ Metric.closedBall a (2 * (ch a).r),
      ‖P_chart a z‖ ≤ M_a := fun a _ ↦ by
    obtain ⟨M₀, hM₀⟩ :=
      Metric.isClosed_closedBall.isCompact.exists_bound_of_continuousOn (hP_cont a)
    exact ⟨max 1 M₀, le_max_left _ _, fun z hz ↦ (hM₀ z hz).trans (le_max_right _ _)⟩
  choose M_of hM_one hM_le using hP_bound
  let M_P : ℝ := s.attach.sup' (Finset.attach_nonempty_iff.mpr hs_ne) fun a ↦ M_of a.1 a.2
  have hM_P1 : 1 ≤ M_P := by
    obtain ⟨a₀, ha₀⟩ := hs_ne
    exact (hM_one a₀ ha₀).trans
      (Finset.le_sup' (f := fun a : s ↦ M_of a.1 a.2) (Finset.mem_attach s ⟨a₀, ha₀⟩))
  let B : ℝ := C * K_max ^ 2 * (1 + M_P)
  have hB_pos : 0 < B := by positivity
  have htend : Tendsto (fun N : ℕ ↦ B * lam ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul B
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).exists
  let ε_lip : ℝ := (1 - lam) / (8 * B)
  have hε_lip : 0 < ε_lip := div_pos (sub_pos.mpr hlam1) (by positivity)
  have hσ_each : ∀ ab : M × M, ab ∈ s ×ˢ s →
      ∃ σ > 0, ∀ c ∈ Metric.closedBall (extChartAt I ab.1 ab.1) (2 * (ch ab.1).ρ) ∩
        ((extChartAt I ab.1).symm ⁻¹' (f ⁻¹' Metric.closedBall ab.2 (2 * (ch ab.2).r))),
        Metric.closedBall c σ ⊆ (extChartAt I ab.1).target ∩
          ((extChartAt I ab.1).symm ⁻¹' (f ⁻¹' (chartAt H ab.2).source)) ∧
        ∀ v ∈ Metric.closedBall (0 : E) σ,
          ‖extChartAt I ab.2 (f ((extChartAt I ab.1).symm (c + v))) -
            extChartAt I ab.2 (f ((extChartAt I ab.1).symm c)) -
            fderiv ℝ (fun u ↦ extChartAt I ab.2 (f ((extChartAt I ab.1).symm u))) c v‖ ≤
            ε_lip * ‖v‖ := by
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
    exact exists_uniform_fderiv_radius_exp hUopen hScomp hSU hg_cd hε_lip
  choose σ_of hσ_pos hσ_prop using hσ_each
  let σ_min : ℝ := (s ×ˢ s).attach.inf' (Finset.attach_nonempty_iff.mpr (hs_ne.product hs_ne))
    fun ab ↦ σ_of ab.1 ab.2
  have hσ_min : 0 < σ_min := (Finset.lt_inf'_iff _).mpr fun ab _ ↦ hσ_pos ab.1 ab.2
  let c_exp : ℝ := min (r_min / 2) (min (σ_min / K_max) (ρ_min / K_max))
  have hc_pos : 0 < c_exp := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c_exp, hc_pos, fun x y hxy ↦ ?_⟩
  let p : ℤ → M := fun k ↦ (f ^ k) x
  let q : ℤ → M := fun k ↦ (f ^ k) y
  have hcov_p : ∀ k : ℤ, ∃ a, a ∈ s ∧ p k ∈ Metric.ball a (ch a).r := fun k ↦ by
    obtain ⟨a, ha, hmem⟩ := mem_iUnion₂.mp (hs_cov (mem_univ (p k))); exact ⟨a, ha, hmem⟩
  choose idx hidx_mem hidx_ball using hcov_p
  have hp_cb : ∀ k : ℤ, p k ∈ Metric.closedBall (idx k) (2 * (ch (idx k)).r) := fun k ↦ by
    rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp (hidx_ball k), (ch (idx k)).hr]
  have hq_cb : ∀ k : ℤ, q k ∈ Metric.closedBall (idx k) (2 * (ch (idx k)).r) := fun k ↦ by
    have h2 : dist (q k) (p k) ≤ (ch (idx k)).r := by
      rw [dist_comm]
      exact (hxy k).trans ((min_le_left _ _).trans
        (by linarith [Finset.inf'_le (fun z ↦ (ch z).r) (hidx_mem k)]))
    rw [Metric.mem_closedBall]
    linarith [Metric.mem_ball.mp (hidx_ball k), dist_triangle (q k) (p k) (idx k)]
  have hp_src : ∀ k : ℤ, p k ∈ (chartAt H (idx k)).source := fun k ↦
    (ch (idx k)).hsrc (by rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp (hp_cb k),
      (ch (idx k)).hr])
  have hq_src : ∀ k : ℤ, q k ∈ (chartAt H (idx k)).source := fun k ↦
    (ch (idx k)).hsrc (by rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp (hq_cb k),
      (ch (idx k)).hr])
  have hp_step : ∀ k : ℤ, f (p k) = p (k + 1) := fun k ↦ by
    dsimp only [p]; rw [add_comm k 1, homeomorph_zpow_add_apply, zpow_one]
  have hq_step : ∀ k : ℤ, f (q k) = q (k + 1) := fun k ↦ by
    dsimp only [q]; rw [add_comm k 1, homeomorph_zpow_add_apply, zpow_one]
  let c : ℤ → E := fun k ↦ extChartAt I (idx k) (p k)
  let z : ℤ → E := fun k ↦ extChartAt I (idx k) (q k) - c k
  have hz_bound : ∀ k : ℤ, ‖z k‖ ≤ K_max * c_exp := fun k ↦ by
    have hlip := (ch (idx k)).hlip_φ (q k) (hq_cb k) (p k) (hp_cb k)
    rw [dist_eq_norm] at hlip
    exact hlip.trans (mul_le_mul (Finset.le_sup' (fun w ↦ (ch w).K) (hidx_mem k))
      (by rw [dist_comm]; exact hxy k) dist_nonneg (by positivity))
  have hz_σ : ∀ k : ℤ, ‖z k‖ ≤ σ_min := fun k ↦ (hz_bound k).trans <| by
    have hc1 : c_exp ≤ σ_min / K_max := (min_le_right _ _).trans (min_le_left _ _)
    have : K_max * c_exp ≤ K_max * (σ_min / K_max) :=
      mul_le_mul_of_nonneg_left hc1 (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  let A := exactOrbitCocycle hf hfs p idx hp_step hp_src
  let Pc : ℤ → (E →L[ℝ] E) := fun k ↦
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      (idx k) (p k) (idx k) (p k) (P (p k))
  let R : ℤ → E := fun k ↦ z (k + 1) - A k (z k)
  have hz_rec : ∀ k : ℤ, z (k + 1) = A k (z k) + R k := fun k ↦ by dsimp only [R]; abel
  have hR_bound : ∀ k : ℤ, ‖R k‖ ≤ ε_lip * ‖z k‖ := fun k ↦ by
    have hc_mem : c k ∈ Metric.closedBall (extChartAt I (idx k) (idx k)) (2 * (ch (idx k)).ρ) ∩
        ((extChartAt I (idx k)).symm ⁻¹' (f ⁻¹' Metric.closedBall (idx (k + 1))
          (2 * (ch (idx (k + 1))).r))) := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall]
        linarith [Metric.mem_ball.mp ((ch (idx k)).hmap_φ (p k) (hp_cb k)), (ch (idx k)).hρ]
      · change f ((extChartAt I (idx k)).symm (c k)) ∈
          Metric.closedBall (idx (k + 1)) (2 * (ch (idx (k + 1))).r)
        dsimp only [c]
        rw [(extChartAt I (idx k)).left_inv (by rw [extChartAt_source]; exact hp_src k), hp_step k]
        exact hp_cb (k + 1)
    have hmem_ss : (idx k, idx (k + 1)) ∈ s ×ˢ s :=
      Finset.mem_product.mpr ⟨hidx_mem k, hidx_mem (k + 1)⟩
    have hσ_le : σ_min ≤ σ_of (idx k, idx (k + 1)) hmem_ss :=
      Finset.inf'_le (f := fun ab : (s ×ˢ s) ↦ σ_of ab.1 ab.2) (Finset.mem_attach _ ⟨_, hmem_ss⟩)
    have hv_ball : z k ∈ Metric.closedBall (0 : E) (σ_of (idx k, idx (k + 1)) hmem_ss) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hz_σ k).trans hσ_le
    have hspec := (hσ_prop (idx k, idx (k + 1)) hmem_ss (c k) hc_mem).2 (z k) hv_ball
    have hcz : (extChartAt I (idx k)).symm (c k + z k) = q k := by
      dsimp only [c, z]; rw [add_sub_cancel]
      exact (extChartAt I (idx k)).left_inv (by rw [extChartAt_source]; exact hq_src k)
    have hc0 : (extChartAt I (idx k)).symm (c k) = p k :=
      (extChartAt I (idx k)).left_inv (by rw [extChartAt_source]; exact hp_src k)
    have hfd := DFunLike.congr_fun (exactOrbitCocycle_eq_fderiv hf hfs p idx hp_step hp_src k) (z k)
    rw [hcz, hc0, hq_step k, hp_step k] at hspec
    change ‖extChartAt I (idx (k + 1)) (q (k + 1)) - extChartAt I (idx (k + 1)) (p (k + 1)) -
      fderiv ℝ (fun u ↦ extChartAt I (idx (k + 1)) (f ((extChartAt I (idx k)).symm u)))
        (extChartAt I (idx k) (p k)) (z k)‖ ≤ ε_lip * ‖z k‖ at hspec
    rwa [← hfd] at hspec
  let D : ℝ := sSup (Set.range fun k : ℤ ↦ ‖z k‖)
  have hD_bdd : BddAbove (Set.range fun k : ℤ ↦ ‖z k‖) :=
    ⟨K_max * c_exp, by rintro _ ⟨k, rfl⟩; exact hz_bound k⟩
  have hz_le_D : ∀ k : ℤ, ‖z k‖ ≤ D := fun k ↦ le_csSup hD_bdd ⟨k, rfl⟩
  have hD_nn : 0 ≤ D := (norm_nonneg (z 0)).trans (hz_le_D 0)
  have hR_le_D : ∀ k : ℤ, ‖R k‖ ≤ ε_lip * D := fun k ↦
    (hR_bound k).trans (mul_le_mul_of_nonneg_left (hz_le_D k) hε_lip.le)
  have hJ_symm : ∀ (k : ℤ) (v : E),
      ‖((trivializationAt E (TangentSpace I) (idx k)).continuousLinearEquivAt
        ℝ (p k) (hp_src k)).symm v‖ ≤ K_max * ‖v‖ := fun k v ↦ by
    have hcoe := congrFun (Trivialization.symm_continuousLinearEquivAt_eq (R := ℝ)
      (trivializationAt E (TangentSpace I) (idx k)) (by exact hp_src k)) v
    have hK := ((ch (idx k)).hsymmL (p k) (by
      rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp (hp_cb k),
        (ch (idx k)).hr])).trans (Finset.le_sup' (fun w ↦ (ch w).K) (hidx_mem k))
    rw [hcoe]
    exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg v))
  have hJ_coe : ∀ (k : ℤ) (w : TangentSpace I (p k)),
      ‖(trivializationAt E (TangentSpace I) (idx k)).continuousLinearEquivAt
        ℝ (p k) (hp_src k) w‖ ≤ K_max * ‖w‖ := fun k w ↦ by
    have hcoe := congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
      (trivializationAt E (TangentSpace I) (idx k)) (by exact hp_src k)) w
    have hK := ((ch (idx k)).htriv (p k) (by
      rw [Metric.mem_closedBall]; linarith [Metric.mem_closedBall.mp (hp_cb k),
        (ch (idx k)).hr])).trans (Finset.le_sup' (fun w ↦ (ch w).K) (hidx_mem k))
    rw [hcoe]
    exact (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg w))
  have hPc_le : ∀ k : ℤ, ‖Pc k‖ ≤ M_P := fun k ↦
    (hM_le (idx k) (hidx_mem k) (p k) (hp_cb k)).trans
      (Finset.le_sup' (f := fun a : s ↦ M_of a.1 a.2) (Finset.mem_attach s ⟨idx k, hidx_mem k⟩))
  obtain ⟨hfwd_bound, hbwd_bound⟩ := exactOrbitCocycle_fwd_bwd_bounds (by linarith) hlam0.le
    (by positivity) hf hfs hfwd hbwd p idx hp_step hp_src hJ_symm hJ_coe hPc_le
  obtain ⟨hcomm_fwd, hcomm_bwd⟩ := cocycleFwd_exact_comm_proj hf hfs hPinv p idx hp_step hp_src
  have hBε_le : B * (1 - lam)⁻¹ * ε_lip ≤ 1 / 8 := by
    dsimp only [ε_lip]; rw [show B * (1 - lam)⁻¹ * ((1 - lam) / (8 * B)) = 1 / 8 by
      field_simp [hB_pos.ne', (sub_pos.mpr hlam1).ne']]
  have hPz_le : ∀ k : ℤ, ‖Pc k (z k)‖ ≤ (1 / 4) * D := fun k ↦ by
    have htel := cocycleFwd_telescope_fwd hz_rec (k - N) N
    rw [sub_add_cancel] at htel
    have hPc_eq : Pc k (z k) = cocycleFwd A (k - N) N (Pc (k - N) (z (k - N))) +
        ∑ j ∈ Finset.range N, cocycleFwd A (k - N + (j + 1 : ℕ)) (N - (j + 1))
          (Pc (k - N + (j + 1 : ℕ)) (R (k - N + j))) := by
      conv_lhs => rw [htel, map_add, map_sum]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj ↦ ?_)
      · have h0 := hcomm_fwd (k - N) N (z (k - N)); rwa [sub_add_cancel] at h0
      · have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
        have hk_eq : k = (k - N + (j + 1 : ℕ)) + ((N - (j + 1) : ℕ) : ℤ) := by omega
        have hc := hcomm_fwd (k - N + (j + 1 : ℕ)) (N - (j + 1)) (R (k - N + j))
        rwa [← hk_eq] at hc
    rw [hPc_eq]
    have h1 : ‖cocycleFwd A (k - N) N (Pc (k - N) (z (k - N)))‖ ≤ (1 / 8) * D :=
      (hfwd_bound (k - N) N (z (k - N))).trans <|
        mul_le_mul hN.le (hz_le_D _) (norm_nonneg _) (by norm_num)
    have h2 : ‖∑ j ∈ Finset.range N, cocycleFwd A (k - N + (j + 1 : ℕ)) (N - (j + 1))
          (Pc (k - N + (j + 1 : ℕ)) (R (k - N + j)))‖ ≤ (1 / 8) * D := by
      calc ‖∑ j ∈ Finset.range N, cocycleFwd A (k - N + (j + 1 : ℕ)) (N - (j + 1))
              (Pc (k - N + (j + 1 : ℕ)) (R (k - N + j)))‖
          ≤ ∑ j ∈ Finset.range N, ‖cocycleFwd A (k - N + (j + 1 : ℕ)) (N - (j + 1))
              (Pc (k - N + (j + 1 : ℕ)) (R (k - N + j)))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range N, B * lam ^ (N - (j + 1)) * (ε_lip * D) :=
            Finset.sum_le_sum fun j _ ↦ (hfwd_bound _ _ _).trans <|
              mul_le_mul_of_nonneg_left (hR_le_D _) (by positivity)
        _ = B * (∑ j ∈ Finset.range N, lam ^ (N - (j + 1))) * (ε_lip * D) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ B * (1 - lam)⁻¹ * (ε_lip * D) := by
            gcongr; exact sum_range_rev_pow_le_exp hlam0.le hlam1 N
        _ = (B * (1 - lam)⁻¹ * ε_lip) * D := by ring
        _ ≤ (1 / 8) * D := mul_le_mul_of_nonneg_right hBε_le hD_nn
    exact (norm_add_le _ _).trans (by linarith)
  have hQz_le : ∀ k : ℤ, ‖z k - Pc k (z k)‖ ≤ (1 / 4) * D := fun k ↦ by
    have htel := cocycleFwd_telescope_bwd hz_rec k N
    have hQz_eq : z k - Pc k (z k) = (cocycleFwd A k N).symm (z (k + N) - Pc (k + N) (z (k + N))) -
        ∑ j ∈ Finset.range N, (cocycleFwd A k (j + 1)).symm
          (R (k + j) - Pc (k + (j + 1 : ℕ)) (R (k + j))) := by
      conv_lhs => arg 2; rw [htel, map_sub, map_sum]
      rw [htel]
      have hs := (hcomm_bwd k N (z (k + N))).symm
      have hsum : ∑ j ∈ Finset.range N, ((cocycleFwd A k (j + 1)).symm (R (k + j)) -
            Pc k ((cocycleFwd A k (j + 1)).symm (R (k + j)))) =
          ∑ j ∈ Finset.range N, (cocycleFwd A k (j + 1)).symm
            (R (k + j) - Pc (k + (j + 1 : ℕ)) (R (k + j))) :=
        Finset.sum_congr rfl fun j _ ↦ (hcomm_bwd k (j + 1) (R (k + j))).symm
      rw [← hsum, Finset.sum_sub_distrib, ← hs]; abel
    rw [hQz_eq]
    have h1 : ‖(cocycleFwd A k N).symm (z (k + N) - Pc (k + N) (z (k + N)))‖ ≤ (1 / 8) * D :=
      (hbwd_bound k N (z (k + N))).trans <|
        mul_le_mul hN.le (hz_le_D _) (norm_nonneg _) (by norm_num)
    have h2 : ‖∑ j ∈ Finset.range N, (cocycleFwd A k (j + 1)).symm
          (R (k + j) - Pc (k + (j + 1 : ℕ)) (R (k + j)))‖ ≤ (1 / 8) * D := by
      calc ‖∑ j ∈ Finset.range N, (cocycleFwd A k (j + 1)).symm
              (R (k + j) - Pc (k + (j + 1 : ℕ)) (R (k + j)))‖
          ≤ ∑ j ∈ Finset.range N, ‖(cocycleFwd A k (j + 1)).symm
              (R (k + j) - Pc (k + (j + 1 : ℕ)) (R (k + j)))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range N, B * lam ^ (j + 1) * (ε_lip * D) :=
            Finset.sum_le_sum fun j _ ↦ (hbwd_bound k (j + 1) (R (k + j))).trans <|
              mul_le_mul_of_nonneg_left (hR_le_D _) (by positivity)
        _ = B * (∑ j ∈ Finset.range N, lam ^ (j + 1)) * (ε_lip * D) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ B * (1 - lam)⁻¹ * (ε_lip * D) := by
            gcongr; exact sum_range_pow_succ_le_exp hlam0.le hlam1 N
        _ = (B * (1 - lam)⁻¹ * ε_lip) * D := by ring
        _ ≤ (1 / 8) * D := mul_le_mul_of_nonneg_right hBε_le hD_nn
    exact (norm_sub_le _ _).trans (by linarith)
  have hz_half : ∀ k : ℤ, ‖z k‖ ≤ (1 / 2) * D := fun k ↦ by
    calc ‖z k‖ = ‖Pc k (z k) + (z k - Pc k (z k))‖ := by abel_nf
      _ ≤ ‖Pc k (z k)‖ + ‖z k - Pc k (z k)‖ := norm_add_le _ _
      _ ≤ (1 / 4) * D + (1 / 4) * D := add_le_add (hPz_le k) (hQz_le k)
      _ = (1 / 2) * D := by ring
  have hD_le : D ≤ (1 / 2) * D :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hz_half k)
  have hz0_eq : z 0 = 0 := norm_eq_zero.mp (le_antisymm (by linarith [hz_le_D 0]) (norm_nonneg _))
  have hchart_eq : extChartAt I (idx 0) y = extChartAt I (idx 0) x :=
    sub_eq_zero.mp (by simpa only [z, c, show p 0 = x by simp [p], show q 0 = y by simp [q]]
      using hz0_eq)
  have hx_src0 : x ∈ (extChartAt I (idx 0)).source := by
    rw [extChartAt_source]; simpa [p] using hp_src 0
  have hy_src0 : y ∈ (extChartAt I (idx 0)).source := by
    rw [extChartAt_source]; simpa [q] using hq_src 0
  exact ((extChartAt I (idx 0)).injOn hy_src0 hx_src0 hchart_eq).symm

/-- Existential form of `Dynamics.IsAnosovDiffeoWith.isTwoSidedExpansive`. -/
theorem IsAnosovDiffeo.isTwoSidedExpansive {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) :
    IsTwoSidedExpansive f := by
  rcases h with ⟨C, lam, hC⟩; exact hC.isTwoSidedExpansive

end AnosovExpansivity

section HyperbolicTorusAnosov

open Matrix UnitAddTorus
open scoped FlatTorus

private lemma mfderiv_chartAt_unitAddCircle {x₀ x : AddCircle (1 : ℝ)}
    (hx : x ∈ (chartAt ℝ x₀).source) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ x₀) x = ContinuousLinearMap.id ℝ ℝ :=
  AddCircle.mfderiv_of_coe_apply
    (fun _ hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ x₀) hy) hx

private lemma trivializationAt_unitAddTorus_apply {d : ℕ} (x₀ x : UnitAddTorus (Fin d))
    (hx : x ∈ (chartAt (ModelPi fun _ : Fin d ↦ ℝ) x₀).source)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) x) :
    (trivializationAt (Fin d → ℝ) (fun z : UnitAddTorus (Fin d) ↦
      TangentSpace (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) z) x₀).continuousLinearMapAt ℝ x v =
      (v : Fin d → ℝ) := by
  let I_d := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I_d) (x₀ := x₀) (x := x) hx]
  have hmf_eq : mfderiv I_d 𝓘(ℝ, Fin d → ℝ) (extChartAt I_d x₀) x =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    ext v'; funext i
    have hmd : MDifferentiableAt I_d 𝓘(ℝ, Fin d → ℝ) (extChartAt I_d x₀) x :=
      ((contMDiffOn_extChartAt (I := I_d) (x := x₀)).mdifferentiableOn one_ne_zero x
        hx).mdifferentiableAt ((chartAt (ModelPi fun _ : Fin d ↦ ℝ) x₀).open_source.mem_nhds hx)
    have hproj := (ContinuousLinearMap.proj (R := ℝ) i).hasMFDerivAt.comp x hmd.hasMFDerivAt
    have hcomp_i : ((mfderiv I_d 𝓘(ℝ, Fin d → ℝ) (extChartAt I_d x₀) x) v') i =
        mfderiv I_d 𝓘(ℝ) (fun z : UnitAddTorus (Fin d) ↦ extChartAt 𝓘(ℝ) (x₀ i) (z i)) x v' :=
      (congrArg (· v') hproj.mfderiv).symm
    rw [hcomp_i]
    have hxi : x i ∈ (chartAt ℝ (x₀ i)).source := hx i (Set.mem_univ i)
    have hmd_i : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀ i)) (x i) :=
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ)) (x := x₀ i)).mdifferentiableOn one_ne_zero (x i)
        hxi).mdifferentiableAt ((chartAt ℝ (x₀ i)).open_source.mem_nhds hxi)
    have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀ i)) (x i) (ContinuousLinearMap.id ℝ ℝ) := by
      rw [← mfderiv_chartAt_unitAddCircle hxi]; exact hmd_i.hasMFDerivAt
    have h2 : HasMFDerivAt I_d 𝓘(ℝ) (fun z : UnitAddTorus (Fin d) ↦ z i) x
        (ContinuousLinearMap.proj (R := ℝ) i) :=
      TauCeti.hasMFDerivAt_apply (M := fun _ : Fin d ↦ AddCircle (1 : ℝ))
        (I := fun _ : Fin d ↦ 𝓘(ℝ)) i x
    have hhas : HasMFDerivAt I_d 𝓘(ℝ) (fun z : UnitAddTorus (Fin d) ↦ extChartAt 𝓘(ℝ) (x₀ i) (z i))
        x (ContinuousLinearMap.proj (R := ℝ) i) :=
      (h1.comp x h2).congr_mfderiv (ContinuousLinearMap.id_comp _)
    rw [hhas.mfderiv]; rfl
  rw [hmf_eq]; rfl

private abbrev torusTsVec {d : ℕ} (y : UnitAddTorus (Fin d)) (w : Fin d → ℝ) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) y := w

private def torusConstBundle {d : ℕ} (P₀ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (x : UnitAddTorus (Fin d)) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) x →L[ℝ]
      TangentSpace (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) x := P₀

private lemma continuous_const_torusBundle {d : ℕ} (P₀ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    Continuous (fun x : UnitAddTorus (Fin d) ↦
      TotalSpace.mk' ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) x (torusConstBundle P₀ x)) := by
  let I_d := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  rw [continuous_iff_continuousAt]; intro x₀; rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, (continuousAt_const (y := P₀)).congr ?_⟩
  filter_upwards [(chartAt (ModelPi fun _ : Fin d ↦ ℝ) x₀).open_source.mem_nhds
    (mem_chart_source (ModelPi fun _ : Fin d ↦ ℝ) x₀)] with x hx
  have hbase : x ∈ (trivializationAt (Fin d → ℝ) (TangentSpace I_d) x₀).baseSet := hx
  ext v i; rw [ContinuousLinearMap.inCoordinates_eq hbase hbase]
  let J := (trivializationAt (Fin d → ℝ) (TangentSpace I_d) x₀).continuousLinearEquivAt ℝ x hbase
  have hJ_apply : ∀ w : TangentSpace I_d x, J w = (w : Fin d → ℝ) := fun w ↦
    (congrFun (Trivialization.coe_continuousLinearEquivAt_eq
      (trivializationAt (Fin d → ℝ) (TangentSpace I_d) x₀) hbase) w).trans
      (trivializationAt_unitAddTorus_apply x₀ x hx w)
  have hJ_symm : ∀ w : Fin d → ℝ, J.symm w = torusTsVec x w := fun w ↦
    J.injective (by rw [J.apply_symm_apply, hJ_apply])
  change P₀ v i = (J (torusConstBundle P₀ x (J.symm v))) i
  rw [hJ_symm, show torusConstBundle P₀ x (torusTsVec x v) = torusTsVec x (P₀ v) from rfl, hJ_apply]

private lemma norm_flatTorus_eq_euclidean {d : ℕ} (x : UnitAddTorus (Fin d))
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) x) :
    ‖v‖ = ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖ := by
  have hsq : ‖v‖ ^ 2 = ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, UnitAddTorus.inner_flatTorus_eq_euclidean,
      real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma matrixAutomorphism_eq_smul {d : ℕ} (A : GL (Fin d) ℤ) :
    ((UnitAddTorus.matrixAutomorphism A).toHomeomorph :
      UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) = fun x ↦ A • x := by
  ext x i; change UnitAddTorus.matrixAutomorphism A x i = (A • x) i
  rw [UnitAddTorus.matrixAutomorphism_apply, UnitAddTorus.matrixEndomorphism_apply,
    AddCircle.generalLinearGroup_smul_apply]

private lemma matrixAutomorphism_symm_eq_smul {d : ℕ} (A : GL (Fin d) ℤ) :
    (((UnitAddTorus.matrixAutomorphism A).toHomeomorph).symm :
      UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) = fun x ↦ A⁻¹ • x := by
  ext x i; change (UnitAddTorus.matrixAutomorphism A).symm x i = (A⁻¹ • x) i
  rw [UnitAddTorus.matrixAutomorphism_symm_apply, UnitAddTorus.matrixEndomorphism_apply,
    AddCircle.generalLinearGroup_smul_apply]

private lemma matrixAutomorphism_iterate_eq_smul {d : ℕ} (A : GL (Fin d) ℤ) (n : ℕ) :
    (((UnitAddTorus.matrixAutomorphism A).toHomeomorph)^[n] :
      UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) = fun x ↦ (A ^ n) • x := by
  rw [matrixAutomorphism_eq_smul A]; induction n with
  | zero => funext x; simp
  | succ n ih => funext x; rw [Function.iterate_succ_apply', ih, ← mul_smul, pow_succ']

private lemma matrixAutomorphism_symm_iterate_eq_smul {d : ℕ} (A : GL (Fin d) ℤ) (n : ℕ) :
    ((((UnitAddTorus.matrixAutomorphism A).toHomeomorph).symm)^[n] :
      UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) = fun x ↦ (A⁻¹ ^ n) • x := by
  rw [matrixAutomorphism_symm_eq_smul A]; induction n with
  | zero => funext x; simp
  | succ n ih => funext x; rw [Function.iterate_succ_apply', ih, ← mul_smul, pow_succ']

/-- Every Euclidean hyperbolic integer matrix $A \in \mathrm{GL}_d(\mathbb{Z})$ with explicit
splitting data $(F^s, F^u, C, \lambda)$ induces an Anosov diffeomorphism
`(UnitAddTorus.matrixAutomorphism A).toHomeomorph` with constants $(C, \lambda)$ on the flat
Riemannian torus `UnitAddTorus (Fin d)`. -/
theorem IsEuclideanHyperbolicMatrixWith.isAnosovDiffeoWith_matrixAutomorphism {d : ℕ}
    {A : GL (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A.val Fs Fu C lam) :
    IsAnosovDiffeoWith (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (UnitAddTorus.matrixAutomorphism A).toHomeomorph C lam := by
  obtain ⟨hdet, hC, hlam0, hlam1, hcompl, -, -, hmapFs, hmapFu, hconFs, hconFu⟩ :=
    isEuclideanHyperbolicMatrixWith_iff.mp h
  let I_d := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  let f := (UnitAddTorus.matrixAutomorphism A).toHomeomorph
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let pr : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Fs.projection Fu hcompl).toContinuousLinearMap
  let P₀ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)).comp
      (pr.comp (e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)))
  let P := torusConstBundle P₀
  let instCMD := AddCircle.instContMDiffConstSMulGeneralLinearGroup (ι := Fin d) (p := 1) (n := 1)
  have hf_cmd : ContMDiff I_d I_d 1 f := by
    rw [show (f : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) = fun x ↦ A • x from
      matrixAutomorphism_eq_smul A]; exact instCMD.contMDiff_const_smul A
  have hfs_cmd : ContMDiff I_d I_d 1 f.symm := by
    rw [show (f.symm : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) = fun x ↦ A⁻¹ • x from
      matrixAutomorphism_symm_eq_smul A]; exact instCMD.contMDiff_const_smul A⁻¹
  have hinv_eq : (A⁻¹ : GL (Fin d) ℤ).val = Dynamics.unimodularInvMatrix A.val :=
    calc (A⁻¹ : GL (Fin d) ℤ).val
        = (A⁻¹ : GL (Fin d) ℤ).val * (A.val * Dynamics.unimodularInvMatrix A.val) := by
            rw [mul_unimodularInvMatrix_of_abs_det_eq_one hdet, mul_one]
      _ = ((A⁻¹ : GL (Fin d) ℤ).val * A.val) * Dynamics.unimodularInvMatrix A.val :=
            (Matrix.mul_assoc _ _ _).symm
      _ = Dynamics.unimodularInvMatrix A.val := by rw [A.inv_mul, one_mul]
  have hmulVec_eq : ∀ (B : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → ℝ),
      e.symm (B.map ((↑) : ℤ → ℝ) *ᵥ w) = euclideanMatrixCLM B (e.symm w) := fun B w ↦ by
    rw [euclideanMatrixCLM_apply]; rfl
  have hpr_comm : ∀ u : EuclideanSpace ℝ (Fin d),
      euclideanMatrixCLM A.val (pr u) = pr (euclideanMatrixCLM A.val u) := fun u ↦ by
    have hu_fs : euclideanMatrixCLM A.val (pr u) ∈ Fs := by
      rw [← hmapFs]; exact Submodule.mem_map_of_mem (Submodule.projection_apply_mem hcompl u)
    have hu_fu : euclideanMatrixCLM A.val (u - pr u) ∈ Fu := by
      have hmem : u - pr u ∈ Fu := Submodule.sub_projection_mem hcompl u
      obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp (hmapFu.symm ▸ hmem)
      rw [← hw_eq]; change euclideanMatrixCLM A.val
        (euclideanMatrixCLM (Dynamics.unimodularInvMatrix A.val) w) ∈ Fu
      rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
        mul_unimodularInvMatrix_of_abs_det_eq_one hdet, euclideanMatrixCLM_one]; exact hw
    conv_rhs => rw [(add_sub_cancel (pr u) u).symm, map_add, map_add]
    have hleft : pr (euclideanMatrixCLM A.val (pr u)) = euclideanMatrixCLM A.val (pr u) :=
      Submodule.projection_apply_of_mem_left hcompl hu_fs
    have hright : pr (euclideanMatrixCLM A.val (u - pr u)) = 0 :=
      Submodule.projection_apply_of_mem_right hcompl hu_fu
    rw [hleft, hright, add_zero]
  refine ⟨hC, hlam0, hlam1, hf_cmd, hfs_cmd, P, fun x ↦ ?_, fun x ↦ ?_,
    continuous_const_torusBundle P₀, fun x n v ↦ ?_, fun x n v ↦ ?_⟩
  · ext v; let v₀ : Fin d → ℝ := v; change P₀ (P₀ v₀) = P₀ v₀
    have hidem : pr (pr (e.symm v₀)) = pr (e.symm v₀) :=
      DFunLike.congr_fun (Submodule.isIdempotentElem_projection hcompl) (e.symm v₀)
    dsimp only [P₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [e.symm_apply_apply, hidem]
  · ext v; let v₀ : Fin d → ℝ := v
    have hmf1 : mfderiv I_d I_d f x (P x v) =
        torusTsVec (f x) (A.val.map ((↑) : ℤ → ℝ) *ᵥ P₀ v₀) := by
      change mfderiv I_d I_d (f : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) x (P₀ v₀) = _
      rw [matrixAutomorphism_eq_smul A]
      exact AddCircle.mfderiv_generalLinearGroup_smul_apply 1 A x (P₀ v₀)
    have hmf2 : mfderiv I_d I_d f x v = torusTsVec (f x) (A.val.map ((↑) : ℤ → ℝ) *ᵥ v₀) := by
      change mfderiv I_d I_d (f : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) x v₀ = _
      rw [matrixAutomorphism_eq_smul A]
      exact AddCircle.mfderiv_generalLinearGroup_smul_apply 1 A x v₀
    change (mfderiv I_d I_d f x (P x v) : Fin d → ℝ) =
      (P (f x) (mfderiv I_d I_d f x v) : Fin d → ℝ)
    rw [hmf1, hmf2]
    change (A.val.map ((↑) : ℤ → ℝ) *ᵥ P₀ v₀) = P₀ (A.val.map ((↑) : ℤ → ℝ) *ᵥ v₀)
    exact e.symm.injective <| by
      dsimp only [P₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [hmulVec_eq, e.symm_apply_apply, e.symm_apply_apply, hmulVec_eq]
      exact hpr_comm (e.symm v₀)
  · let v₀ : Fin d → ℝ := v
    have hmf : mfderiv I_d I_d (f^[n]) x (P x v) = torusTsVec (f^[n] x)
        (((A ^ n : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map ((↑) : ℤ → ℝ) *ᵥ P₀ v₀) := by
      change mfderiv I_d I_d (f^[n] : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) x (P₀ v₀) = _
      rw [matrixAutomorphism_iterate_eq_smul A n]
      exact AddCircle.mfderiv_generalLinearGroup_smul_apply 1 (A ^ n) x (P₀ v₀)
    rw [hmf, norm_flatTorus_eq_euclidean, norm_flatTorus_eq_euclidean]
    change ‖e.symm (((A ^ n : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map ((↑) : ℤ → ℝ) *ᵥ
      P₀ v₀)‖ ≤ C * lam ^ n * ‖e.symm (P₀ v₀)‖
    rw [hmulVec_eq, Units.val_pow_eq_pow_val, show e.symm (P₀ v₀) = pr (e.symm v₀) by
      simp only [P₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        e.symm_apply_apply]]
    exact hconFs n (pr (e.symm v₀)) (Submodule.projection_apply_mem hcompl (e.symm v₀))
  · let v₀ : Fin d → ℝ := v
    have hmf : mfderiv I_d I_d (f.symm^[n]) x (v - P x v) = torusTsVec (f.symm^[n] x)
        (((A⁻¹ ^ n : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map ((↑) : ℤ → ℝ) *ᵥ
          (v₀ - P₀ v₀)) := by
      change mfderiv I_d I_d (f.symm^[n] : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) x
        (v₀ - P₀ v₀) = _
      rw [matrixAutomorphism_symm_iterate_eq_smul A n]
      exact AddCircle.mfderiv_generalLinearGroup_smul_apply 1 (A⁻¹ ^ n) x (v₀ - P₀ v₀)
    rw [hmf, norm_flatTorus_eq_euclidean, norm_flatTorus_eq_euclidean]
    change ‖e.symm (((A⁻¹ ^ n : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ).map ((↑) : ℤ → ℝ) *ᵥ
      (v₀ - P₀ v₀))‖ ≤ C * lam ^ n * ‖e.symm (v₀ - P₀ v₀)‖
    rw [hmulVec_eq, Units.val_pow_eq_pow_val, hinv_eq,
      show e.symm (v₀ - P₀ v₀) = e.symm v₀ - pr (e.symm v₀) by
        rw [map_sub]; simp only [P₀, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]]
    exact hconFu n (e.symm v₀ - pr (e.symm v₀)) (Submodule.sub_projection_mem hcompl (e.symm v₀))

/-- Every Euclidean hyperbolic integer matrix $A \in \mathrm{GL}_d(\mathbb{Z})$ induces an Anosov
diffeomorphism `(UnitAddTorus.matrixAutomorphism A).toHomeomorph` on the flat Riemannian torus
`UnitAddTorus (Fin d)`. -/
theorem IsEuclideanHyperbolicMatrix.isAnosovDiffeo_matrixAutomorphism {d : ℕ}
    {A : GL (Fin d) ℤ} (h : IsEuclideanHyperbolicMatrix A.val) :
    IsAnosovDiffeo (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (UnitAddTorus.matrixAutomorphism A).toHomeomorph := by
  obtain ⟨Fs, Fu, C, lam, hA⟩ := isEuclideanHyperbolicMatrix_iff.mp h
  exact ⟨C, lam, hA.isAnosovDiffeoWith_matrixAutomorphism⟩

/-- Explicit-constant Anosov diffeomorphism witness for Arnold's cat map
`(UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph` on `UnitAddTorus (Fin 2)`
with constants `(1, (3 - √5) / 2)`. -/
theorem isAnosovDiffeoWith_catMapGL :
    IsAnosovDiffeoWith (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph
      1 ((3 - Real.sqrt 5) / 2) := by
  have hcat : IsEuclideanHyperbolicMatrixWith (UnitAddTorus.catMapGL : Matrix (Fin 2) (Fin 2) ℤ)
      catStableSubmodule catUnstableSubmodule 1 ((3 - Real.sqrt 5) / 2) := by
    rw [UnitAddTorus.catMapGL_val]; exact isEuclideanHyperbolicMatrixWith_catMap
  exact hcat.isAnosovDiffeoWith_matrixAutomorphism

/-- Arnold's cat map `(UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph` is an
Anosov diffeomorphism on the flat 2-torus `UnitAddTorus (Fin 2)`. -/
theorem isAnosovDiffeo_catMapGL :
    IsAnosovDiffeo (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph :=
  isAnosovDiffeoWith_catMapGL.isAnosovDiffeo

/-- Every Euclidean hyperbolic integer matrix $A \in \mathrm{GL}_d(\mathbb{Z})$ induces a two-sided
expansive toral automorphism `(UnitAddTorus.matrixAutomorphism A).toHomeomorph` on
`UnitAddTorus (Fin d)`, deduced from `Dynamics.IsAnosovDiffeo.isTwoSidedExpansive`. -/
theorem IsEuclideanHyperbolicMatrix.isTwoSidedExpansive_matrixAutomorphism {d : ℕ}
    {A : GL (Fin d) ℤ} (h : IsEuclideanHyperbolicMatrix A.val) :
    IsTwoSidedExpansive (UnitAddTorus.matrixAutomorphism A).toHomeomorph := by
  let I_d := ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)
  let instMet : MetricSpace (UnitAddTorus (Fin d)) :=
    TauCeti.MetricSpace.ofRiemannianMetric I_d (UnitAddTorus (Fin d))
  have hexp_riem : @IsTwoSidedExpansive (UnitAddTorus (Fin d)) instMet.toPseudoMetricSpace
      (UnitAddTorus.matrixAutomorphism A).toHomeomorph :=
    @IsAnosovDiffeo.isTwoSidedExpansive (Fin d → ℝ) _ _ _ _ _ I_d _ (UnitAddTorus (Fin d))
      instMet _ _ _ _ _ _ _ h.isAnosovDiffeo_matrixAutomorphism
  exact (@isTwoSidedExpansive_iff_of_homeomorph_compactSpace
    (UnitAddTorus (Fin d)) (UnitAddTorus (Fin d)) inferInstance _ instMet.toPseudoMetricSpace _
    (Homeomorph.refl (UnitAddTorus (Fin d))) (UnitAddTorus.matrixAutomorphism A).toHomeomorph
    (UnitAddTorus.matrixAutomorphism A).toHomeomorph (fun _ ↦ rfl)).mpr hexp_riem

/-- Arnold's cat map `(UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph` is
two-sided expansive on `UnitAddTorus (Fin 2)`. -/
theorem isTwoSidedExpansive_catMapGL :
    IsTwoSidedExpansive (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph := by
  have hcat : IsEuclideanHyperbolicMatrix (UnitAddTorus.catMapGL : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [UnitAddTorus.catMapGL_val]; exact isEuclideanHyperbolicMatrix_catMap
  exact hcat.isTwoSidedExpansive_matrixAutomorphism

private lemma nontrivial_unitAddTorus_two : Nontrivial (UnitAddTorus (Fin 2)) := by
  refine ⟨⟨0, fun _ ↦ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h ↦ ?_⟩⟩
  have h0 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := (congrFun h 0).symm
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
  rw [zsmul_eq_mul, mul_one] at hk
  have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * (k : ℝ) = 1 by linarith)
  omega

/-- `[Nontrivial]` Riemannian manifold positive witness: there exists a nontrivial compact smooth
boundaryless Riemannian manifold carrying a non-identity Anosov diffeomorphism that is two-sided
expansive, realized on `UnitAddTorus (Fin 2)` by Arnold's cat map `UnitAddTorus.catMapGL`. -/
theorem exists_nontrivial_isTwoSidedExpansive_anosov_manifold :
    ∃ (E : Type) (instNormE : NormedAddCommGroup E) (instSpaceE : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (H : Type) (instTopH : TopologicalSpace H)
      (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless) (M : Type) (instMetricM : MetricSpace M)
      (instChartM : ChartedSpace H M) (instManM : IsManifold I 1 M)
      (instR : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M) (f : M ≃ₜ M),
      CompactSpace M ∧ Nonempty M ∧ Nontrivial M ∧ Nontrivial E ∧ f ≠ Homeomorph.refl M ∧
        @IsAnosovDiffeo E instNormE instSpaceE H instTopH I M
          instMetricM.toUniformSpace.toTopologicalSpace instChartM instManM instR f ∧
        @IsTwoSidedExpansive M instMetricM.toPseudoMetricSpace f := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let instMet : MetricSpace (UnitAddTorus (Fin 2)) :=
    TauCeti.MetricSpace.ofRiemannianMetric I₂ (UnitAddTorus (Fin 2))
  let f := (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, inferInstance,
    ModelPi fun _ : Fin 2 ↦ ℝ, inferInstance, I₂, inferInstance, UnitAddTorus (Fin 2),
    instMet, inferInstance, inferInstance, UnitAddTorus.flatRiemannianBundle 2,
    UnitAddTorus.flatIsContinuousRiemannianBundle 2, inferInstance, f,
    inferInstance, inferInstance, nontrivial_unitAddTorus_two, inferInstance, ?_,
    isAnosovDiffeo_catMapGL,
    @IsAnosovDiffeo.isTwoSidedExpansive (Fin 2 → ℝ) _ _ _ _ _ I₂ _ (UnitAddTorus (Fin 2))
      instMet _ _ _ _ _ _ _ isAnosovDiffeo_catMapGL⟩
  intro hEq; have hcat : IsAnosovDiffeo I₂ f := isAnosovDiffeo_catMapGL
  rw [hEq] at hcat; exact not_isAnosovDiffeo_refl I₂ hcat

/-- `[Nontrivial]` negative witness: the identity homeomorphism on `UnitAddTorus (Fin 2)` is not
two-sided expansive. -/
theorem not_isTwoSidedExpansive_refl_unitAddTorus :
    ¬ IsTwoSidedExpansive (Homeomorph.refl (UnitAddTorus (Fin 2))) := by
  rintro ⟨c, hc, hexp⟩
  have hnt : Nontrivial (UnitAddTorus (Fin 2)) := nontrivial_unitAddTorus_two
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (UnitAddTorus (Fin 2))
  have hsub : Metric.ball x c ⊆ {x} := fun z hz ↦
    (hexp fun n ↦ by
      rw [homeomorph_zpow_fixed_of_fixed rfl n, homeomorph_zpow_fixed_of_fixed rfl n, dist_comm]
      exact (Metric.mem_ball.mp hz).le).symm
  have hball_eq : Metric.ball x c = {x} :=
    Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hc))
  have hclopen : IsClopen ({x} : Set (UnitAddTorus (Fin 2))) :=
    ⟨isClosed_singleton, hball_eq ▸ Metric.isOpen_ball⟩
  have huniv : ({x} : Set (UnitAddTorus (Fin 2))) = Set.univ :=
    hclopen.eq_univ ⟨x, Set.mem_singleton x⟩
  exact hxy (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y)).symm

end HyperbolicTorusAnosov

end Dynamics
