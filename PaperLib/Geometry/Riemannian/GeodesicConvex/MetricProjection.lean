/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.GeodesicConvex.Whitehead

import Mathlib.Topology.EMetricSpace.Paracompact
import PaperLib.Geometry.Riemannian.HessianComparison
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Local Metric Projection onto Closed Locally Geodesically Convex Sets

This module proves Walter's local metric projection theorem (Walter, *Arch. Math.* 25 (1974),
Theorem 1) under standard Lean axioms for closed locally geodesically convex subsets `C ⊆ M` of a
smooth finite-dimensional boundaryless Riemannian manifold, without requiring completeness or
sectional curvature bounds:

1. **Compactness of small closed normal balls** and **strict midpoint distance drop** inside
   Cheeger–Gromoll radial-monotonicity neighborhoods.
2. **Global continuous Walter radius** `r_C : M → (0, ∞)` constructed via a continuous partition
   of unity subordinate to local convexity-and-monotonicity neighborhoods.
3. **Open tubular neighborhood and metric projection**:
   * `GeodesicConvex.metricProjDomain`: canonical open neighborhood `U ⊇ C` on which closest
     points in `C` are unique and joined by minimal geodesics staying inside `U`.
   * `GeodesicConvex.metricProj`: canonical closest-point projection `Pr_C : M → M`, continuous on
     `GeodesicConvex.metricProjDomain` and fixing `C`.
   * `GeodesicConvex.exists_unique_isMinimalGeodesicFromTo_of_mem_metricProjDomain`: full
     bundled Walter Theorem 1.

## Main definitions

* `GeodesicConvex.metricProjDomain`: canonical open neighborhood of `C` on which the closest
  point in `C` is unique.
* `GeodesicConvex.metricProj`: closest-point metric projection onto `C` on `metricProjDomain`.

## Main results

* `GeodesicConvex.exists_open_nhds_metricProj`
* `GeodesicConvex.isOpen_metricProjDomain`, `GeodesicConvex.subset_metricProjDomain`
* `GeodesicConvex.metricProj_of_mem`, `GeodesicConvex.continuousOn_metricProj`,
  `GeodesicConvex.metricProj_spec`, `GeodesicConvex.metricProj_mem`,
  `GeodesicConvex.dist_metricProj_eq_infDist`, `GeodesicConvex.eq_metricProj_of_dist_le`,
  `GeodesicConvex.exists_unique_isMinimalGeodesicFromTo_of_mem_metricProjDomain`

## References

* R. Walter, *Arch. Math.* 25 (1974), Theorem 1 (local metric projection onto closed locally
  geodesically convex sets).
* J. Cheeger and D. Gromoll, *Ann. of Math.* (2) 96 (1972) (radial distance monotonicity on normal
  neighborhoods).
-/

public section

open Bundle Filter Function Manifold Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti
  Topology

noncomputable section

namespace GeodesicConvex

/-! ### 1. Walter's local metric projection onto closed locally geodesically convex sets -/

section MetricProjection

private theorem tendsto_of_dist_lt_one_div_add_one {α : Type*} [PseudoMetricSpace α]
    {qn : ℕ → α} {q : α} (hdist : ∀ n : ℕ, dist (qn n) q < 1 / ((n : ℝ) + 1)) :
    Tendsto qn atTop (𝓝 q) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn ↦ (hdist n).trans ?_⟩
  rw [one_div_lt (by positivity) hδ]
  exact lt_of_lt_of_le hN (by exact_mod_cast Nat.le_add_right_of_le hn)

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem eqOn_isMinimalGeodesicFromTo_of_mem_geodesicLogDomainPair
    {a b : M} (hab : (a, b) ∈ geodesicLogDomainPair I M)
    {γ₁ γ₂ : ℝ → M} (h1 : IsMinimalGeodesicFromTo I γ₁ a b)
    (h2 : IsMinimalGeodesicFromTo I γ₂ a b) :
    EqOn γ₁ γ₂ (Icc 0 1) := by
  let z := bundleLog I M (a, b)
  have hz_mem : z ∈ geodesicExpDomainBundle I M := bundleLog_mem hab
  have hz_proj : z.proj = a := bundleLog_proj hab
  have hz_exp : riemannianExp I M z.proj z.2 = b := riemannianExp_bundleLog hab
  have he1 := eqOn_riemannianExp_smul_of_mem_geodesicExpDomainBundle hz_mem h1.1
    (h1.2.1.trans hz_proj.symm) (h1.2.2.1.trans hz_exp.symm)
    (by rw [hz_exp, hz_proj, h1.2.2.2])
  have he2 := eqOn_riemannianExp_smul_of_mem_geodesicExpDomainBundle hz_mem h2.1
    (h2.2.1.trans hz_proj.symm) (h2.2.2.1.trans hz_exp.symm)
    (by rw [hz_exp, hz_proj, h2.2.2.2])
  exact he1.trans he2.symm

/-- Helper: on a smooth finite-dimensional boundaryless Riemannian manifold, any closed metric ball
`Metric.closedBall q s` with `0 ≤ s < geodesicNormalRadius I M q` is compact (requiring neither
completeness nor curvature bounds). -/
private theorem isCompact_closedBall_of_lt_geodesicNormalRadius (q : M) {s : ℝ}
    (hs_nonneg : 0 ≤ s) (hs_lt : s < geodesicNormalRadius I M q) :
    IsCompact (Metric.closedBall q s) := by
  have hN_q := isNormalDomain_ball_geodesicNormalRadius (I := I) q
  have hcl_sub : Metric.closedBall (0 : TangentSpace I q) s ⊆
      Metric.ball 0 (geodesicNormalRadius I M q) :=
    Metric.closedBall_subset_ball hs_lt
  have hK := isCompact_riemannianExp_image_closedBall q (hcl_sub.trans hN_q.subset_expDomain)
  have heq : riemannianExp I M q '' Metric.closedBall 0 s = Metric.closedBall q s := by
    rw [hN_q.image_riemannianExp_closedBall hcl_sub hs_nonneg]
    ext y
    simp [Metric.mem_closedEBall, edist_dist, ENNReal.ofReal_le_ofReal_iff hs_nonneg,
      Metric.mem_closedBall, dist_comm]
  exact heq ▸ hK

omit [IsRiemannianManifold I M] in
/-- Strict midpoint distance drop inside a Cheeger–Gromoll radial-monotonicity ball: if `r > 0`
satisfies the radial-monotonicity property at `q`, `x, y ∈ Metric.ball q r` with `x ≠ y`, and `γ`
is a minimal geodesic on `[0, 1]` from `x` to `y` lying in `Metric.ball q r`, then
`dist (γ (1 / 2)) q < max (dist x q) (dist y q)`. -/
private theorem dist_midpoint_lt_max_of_strictMono_prop {q x y : M} {r : ℝ}
    (hmono : ∀ b : ℝ, 0 < b → ∀ η γ₀ : ℝ → M,
      IsGeodesicCurveOn I η (Icc 0 b) →
      MapsTo η (Icc 0 b) (Metric.ball q r) →
      curveVelocityWithin I η (Icc 0 b) 0 ≠ 0 →
      (hγ₀ : IsMinimalGeodesicFromTo I γ₀ q (η 0)) →
      0 ≤ ⟪curveVelocityWithin I η (Icc 0 b) 0,
        hγ₀.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1⟫_ℝ →
      StrictMonoOn (fun t ↦ dist (η t) q) (Icc 0 b))
    (hr_conv : ENNReal.ofReal r < convexityRadius I M q) (hr_pos : 0 < r)
    (hxy : x ≠ y) {γ : ℝ → M} (hγ : IsMinimalGeodesicFromTo I γ x y)
    (hγ_ball : MapsTo γ (Icc 0 1) (Metric.ball q r)) :
    dist (γ (1 / 2)) q < max (dist x q) (dist y q) := by
  let m := γ (1 / 2)
  have hm_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm_ball : m ∈ Metric.ball q r := hγ_ball hm_mem
  have hball_strong := isStronglyGeodesicConvex_ball_of_lt_convexityRadius hr_pos hr_conv
  obtain ⟨γ₀, hγ₀_min, _⟩ := hball_strong.1 (Metric.mem_ball_self hr_pos) hm_ball
  obtain ⟨c, hc0, d, hd1, δ, hδ, hδ_eq⟩ :=
    (hγ.1.mono isOpen_Ioo.uniqueDiffOn
      Ioo_subset_Icc_self).exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc zero_lt_one
      hγ.1.continuousOn
  have hsub_cd : Icc (0 : ℝ) 1 ⊆ Ioo c d := fun t ht ↦ ⟨hc0.trans_le ht.1, ht.2.trans_lt hd1⟩
  have hm_cd : (1 / 2 : ℝ) ∈ Ioo c d := hsub_cd hm_mem
  have hvel_m_ne : curveVelocity I δ (1 / 2) ≠ 0 := by
    intro hv0
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I δ (1 / 2) :=
      (hδ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hm_cd)).mdifferentiableAt two_ne_zero
    have hw_within : curveVelocityWithin I δ (Icc 0 1) (1 / 2) = curveVelocity I δ (1 / 2) :=
      curveVelocityWithin_eq_of_hasMFDerivWithinAt
        (hasMFDerivAt_curveVelocity hmd).hasMFDerivWithinAt
        (uniqueDiffOn_Icc zero_lt_one (1 / 2) hm_mem)
    have hlen_zero : pathELength I δ 0 1 = 0 := by
      rw [(hδ.mono (uniqueDiffOn_Icc zero_lt_one) hsub_cd).pathELength_eq isPreconnected_Icc
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hm_mem, hw_within, hv0]
      simp
    have hlen_eq : pathELength I γ 0 1 = pathELength I δ 0 1 :=
      pathELength_congr hδ_eq.symm
    have hed_zero : edist x y = 0 := by rw [← hγ.2.2.2, hlen_eq, hlen_zero]
    exact hxy (edist_eq_zero.mp hed_zero)
  let w_m : TangentSpace I (δ (1 / 2)) := curveVelocity I δ (1 / 2)
  have hδm : δ (1 / 2) = m := hδ_eq hm_mem
  let v_rad : TangentSpace I (δ (1 / 2)) :=
    (hγ₀_min.2.2.1.trans hδm.symm) ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1
  have hmk_cast : ∀ {a b : M} (hab : a = b) (u : TangentSpace I a),
      TotalSpace.mk' E b (hab ▸ u : TangentSpace I b) = TotalSpace.mk' E a u := by
    intro a b hab u; subst hab; rfl
  have hcast_zero : ∀ {a b : M} (hab : a = b) (u : TangentSpace I a),
      (hab ▸ u : TangentSpace I b) = 0 → u = 0 := by
    intro a b hab u hu; subst hab; exact hu
  have hcast_inner : ∀ {a b c : M} (hab : b = a) (hca : c = a) (hcb : c = b)
      (u : TangentSpace I b) (v : TangentSpace I c),
      ⟪(hab ▸ u : TangentSpace I a), (hca ▸ v : TangentSpace I a)⟫_ℝ =
        ⟪u, (hcb ▸ v : TangentSpace I b)⟫_ℝ := by
    intro a b c hab hca hcb u v; subst hab; subst hcb; rfl
  have hdrop_of_half : ∀ (η : ℝ → M) (u : TangentSpace I (δ (1 / 2))) (_ : u ≠ 0)
      (_ : IsGeodesicCurveOn I η (Icc 0 (1 / 2)))
      (_ : MapsTo η (Icc 0 (1 / 2)) (Metric.ball q r))
      (hη0_eq : η 0 = δ (1 / 2)),
      curveVelocityWithin I η (Icc 0 (1 / 2)) 0 = hη0_eq.symm ▸ u →
      0 ≤ ⟪u, v_rad⟫_ℝ →
      dist m q < dist (η (1 / 2)) q := by
    intro η u hu_ne hη_geo hη_ball hη0_eq hη_vel0 hangle_u
    have hvel_ne : curveVelocityWithin I η (Icc 0 (1 / 2)) 0 ≠ 0 := by
      rw [hη_vel0]
      exact fun h0 ↦ hu_ne (hcast_zero hη0_eq.symm u h0)
    have hγ₀_η : IsMinimalGeodesicFromTo I γ₀ q (η 0) :=
      ⟨hγ₀_min.1, hγ₀_min.2.1, hγ₀_min.2.2.1.trans (hδm.symm.trans hη0_eq.symm),
        by rw [hη0_eq, hδm]; exact hγ₀_min.2.2.2⟩
    have hangle : 0 ≤ ⟪curveVelocityWithin I η (Icc 0 (1 / 2)) 0,
        hγ₀_η.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1⟫_ℝ := by
      rw [hη_vel0, hcast_inner hη0_eq.symm hγ₀_η.2.2.1 (hγ₀_min.2.2.1.trans hδm.symm) u _]
      exact hangle_u
    have hstrict : dist (η 0) q < dist (η (1 / 2)) q :=
      hmono (1 / 2) (by norm_num) η γ₀ hη_geo hη_ball hvel_ne hγ₀_η hangle
        ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    rwa [hη0_eq, hδm] at hstrict
  rcases le_total 0 ⟪w_m, v_rad⟫_ℝ with hpos_fwd | hneg_fwd
  · let η : ℝ → M := δ ∘ fun u ↦ u + 1 / 2
    have hη_eq_γ : ∀ t ∈ Icc (0 : ℝ) (1 / 2), η t = γ (t + 1 / 2) := fun t ht ↦
      hδ_eq ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩
    have hη_from := (hδ.isGeodesicCurveOnFrom_comp_add_const hm_cd).mono
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2))
      (fun t ht ↦ ⟨by change c - 1 / 2 < t; linarith [ht.1, hc0],
        by change t < d - 1 / 2; linarith [ht.2, hd1]⟩)
      ⟨le_rfl, by norm_num⟩
    have hη_ball : MapsTo η (Icc 0 (1 / 2)) (Metric.ball q r) := fun t ht ↦ by
      rw [hη_eq_γ t ht]; exact hγ_ball ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hη0_eq : η 0 = δ (1 / 2) := by dsimp [η]; ring_nf
    have hη_vel0 : curveVelocityWithin I η (Icc 0 (1 / 2)) 0 = hη0_eq.symm ▸ w_m := by
      refine (TotalSpace.mk_inj (F := E)).mp ?_
      rw [hmk_cast hη0_eq.symm w_m]
      exact hη_from.initial_eq
    have hstrict := hdrop_of_half η w_m hvel_m_ne hη_from.isGeodesicCurveOn hη_ball
      hη0_eq hη_vel0 hpos_fwd
    have hη_half : η (1 / 2) = y := by
      rw [hη_eq_γ (1 / 2) ⟨by norm_num, le_rfl⟩]
      norm_num [hγ.2.2.1]
    rw [hη_half] at hstrict
    exact hstrict.trans_le (le_max_right _ _)
  · let η : ℝ → M := (δ ∘ fun u ↦ u + 1 / 2) ∘ fun t : ℝ ↦ (-1 : ℝ) * t
    have hη_eq_γ : ∀ t ∈ Icc (0 : ℝ) (1 / 2), η t = γ (1 / 2 - t) := fun t ht ↦ by
      dsimp only [η, Function.comp_apply]
      rw [show (-1 : ℝ) * t + 1 / 2 = 1 / 2 - t by ring]
      exact hδ_eq ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hη_from := (hδ.isGeodesicCurveOnFrom_comp_add_const hm_cd).comp_mul_left (-1 : ℝ)
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2))
      (fun t ht ↦ ⟨by change c - 1 / 2 < (-1 : ℝ) * t; linarith [ht.2, hc0],
        by change (-1 : ℝ) * t < d - 1 / 2; linarith [ht.1, hd1]⟩)
      ⟨le_rfl, by norm_num⟩
    have hη_ball : MapsTo η (Icc 0 (1 / 2)) (Metric.ball q r) := fun t ht ↦ by
      rw [hη_eq_γ t ht]; exact hγ_ball ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hη0_eq : η 0 = δ (1 / 2) := by dsimp [η]; ring_nf
    have hη_vel0 : curveVelocityWithin I η (Icc 0 (1 / 2)) 0 = hη0_eq.symm ▸ (-w_m) := by
      refine (TotalSpace.mk_inj (F := E)).mp ?_
      rw [hmk_cast hη0_eq.symm (-w_m)]
      have h := hη_from.initial_eq
      rwa [neg_one_smul ℝ w_m] at h
    have hangle_neg : 0 ≤ ⟪-w_m, v_rad⟫_ℝ := by rw [inner_neg_left]; linarith
    have hstrict := hdrop_of_half η (-w_m) (neg_ne_zero.mpr hvel_m_ne)
      hη_from.isGeodesicCurveOn hη_ball hη0_eq hη_vel0 hangle_neg
    have hη_half : η (1 / 2) = x := by
      rw [hη_eq_γ (1 / 2) ⟨by norm_num, le_rfl⟩]
      norm_num [hγ.2.1]
    rw [hη_half] at hstrict
    exact hstrict.trans_le (le_max_left _ _)

/-- Local uniform radius neighborhood around `p : M` adapted to a closed locally geodesically convex
set `C ⊆ M`, including Cheeger–Gromoll radial monotonicity. -/
private theorem exists_open_nhds_walterRadius {C : Set M} (hC_closed : IsClosed C)
    (hC_loc : IsLocallyGeodesicConvex I C) (p : M) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ V, ENNReal.ofReal (2 * r) < convexityRadius I M x ∧
        2 * r < geodesicNormalRadius I M x ∧
        IsStronglyGeodesicConvex I (C ∩ Metric.ball x (2 * r)) ∧
        ∀ s : ℝ, 0 < s → s ≤ 2 * r → ∀ b : ℝ, 0 < b → ∀ γ γ₀ : ℝ → M,
          IsGeodesicCurveOn I γ (Icc 0 b) →
          MapsTo γ (Icc 0 b) (Metric.ball x s) →
          curveVelocityWithin I γ (Icc 0 b) 0 ≠ 0 →
          (hγ₀ : IsMinimalGeodesicFromTo I γ₀ x (γ 0)) →
          0 ≤ ⟪curveVelocityWithin I γ (Icc 0 b) 0,
            hγ₀.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1⟫_ℝ →
          StrictMonoOn (fun t ↦ dist (γ t) x) (Icc 0 b) := by
  let ρ_p := geodesicNormalRadius I M p
  have hρ_p_pos : 0 < ρ_p := geodesicNormalRadius_pos p
  have hball_compact : IsCompact (Metric.closedBall p (ρ_p / 2)) :=
    isCompact_closedBall_of_lt_geodesicNormalRadius p (half_pos hρ_p_pos).le (half_lt_self hρ_p_pos)
  obtain ⟨ε_K, hε_K_pos, hε_K_lt, hε_K_mono⟩ :=
    exists_pos_forall_strictMonoOn_dist_of_isCompact (I := I) hball_compact
  have hρ_ev : {x : M | ρ_p / 2 < geodesicNormalRadius I M x} ∈ 𝓝 p :=
    (isOpen_lt continuous_const (continuous_geodesicNormalRadius (I := I) (M := M))).mem_nhds
      (half_lt_self hρ_p_pos)
  obtain ⟨δ_ρ, hδ_ρ_pos, hδ_ρ_sub⟩ := Metric.mem_nhds_iff.mp hρ_ev
  obtain ⟨ε_C, hε_C_pos, hC_strong⟩ :
      ∃ ε_C : ℝ, 0 < ε_C ∧ IsStronglyGeodesicConvex I (C ∩ Metric.ball p ε_C) := by
    by_cases hpC : p ∈ C
    · obtain ⟨ε_C, hε_C_pos, _, hC_strong⟩ := hC_loc p (subset_closure hpC)
      exact ⟨ε_C, hε_C_pos, hC_strong⟩
    · obtain ⟨δ_c, hδ_c_pos, hδ_c_disj⟩ :=
        Metric.mem_nhds_iff.mp (hC_closed.isOpen_compl.mem_nhds hpC)
      have hempty : C ∩ Metric.ball p δ_c = ∅ := by
        ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hzC hzp ↦ hδ_c_disj hzp hzC
      exact ⟨δ_c, hδ_c_pos,
        hempty.symm ▸ ⟨fun _ hx ↦ False.elim hx, fun _ hx ↦ False.elim hx⟩⟩
  let r := min (ε_C / 4) (min (ρ_p / 6) (min (δ_ρ / 2) (ε_K / 3)))
  have hr_pos : 0 < r := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (half_pos hδ_ρ_pos) (by positivity)))
  refine ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, r, hr_pos,
    fun x hx ↦ ?_⟩
  have hr_ρ6 : r ≤ ρ_p / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_δ2 : r ≤ δ_ρ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_εK : r ≤ ε_K / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_εC : r ≤ ε_C / 4 := min_le_left _ _
  have hx_K : x ∈ Metric.closedBall p (ρ_p / 2) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hx)
  have h2r_lt_conv : ENNReal.ofReal (2 * r) < convexityRadius I M x :=
    ((ENNReal.ofReal_lt_ofReal_iff hε_K_pos).mpr (by linarith)).trans (hε_K_lt x hx_K)
  have hx_δ : x ∈ Metric.ball p δ_ρ := Metric.ball_subset_ball (by linarith) hx
  have h2r_lt_ρ : 2 * r < geodesicNormalRadius I M x := by
    have hlt_ρ : ρ_p / 2 < geodesicNormalRadius I M x := hδ_ρ_sub hx_δ
    linarith
  have hball_x_strong : IsStronglyGeodesicConvex I (Metric.ball x (2 * r)) :=
    isStronglyGeodesicConvex_ball_of_lt_convexityRadius (by positivity) h2r_lt_conv
  have hsub_εC : Metric.ball x (2 * r) ⊆ Metric.ball p ε_C := fun z hz ↦
    Metric.mem_ball.mpr (by
      linarith [Metric.mem_ball.mp hz, Metric.mem_ball.mp hx, dist_triangle z x p])
  have heq_inter : C ∩ Metric.ball x (2 * r) =
      (C ∩ Metric.ball p ε_C) ∩ Metric.ball x (2 * r) := by
    ext z; simp only [mem_inter_iff]
    exact ⟨fun ⟨hzC, hzx⟩ ↦ ⟨⟨hzC, hsub_εC hzx⟩, hzx⟩, fun ⟨⟨hzC, _⟩, hzx⟩ ↦ ⟨hzC, hzx⟩⟩
  refine ⟨h2r_lt_conv, h2r_lt_ρ, heq_inter ▸ hC_strong.inter hball_x_strong,
    fun s hs_pos hs_le b hb γ γ₀ hγ hγ_b hv hγ₀ ha ↦
      hε_K_mono x hx_K s hs_pos (by linarith) b hb γ γ₀ hγ hγ_b hv hγ₀ ha⟩

/-- Existence of a global continuous strictly positive Walter radius `r_C : M → ℝ` for any closed
locally geodesically convex set `C ⊆ M`. -/
private theorem exists_continuous_pos_walterRadius {C : Set M} (hC_closed : IsClosed C)
    (hC_loc : IsLocallyGeodesicConvex I C) :
    ∃ r_C : M → ℝ, Continuous r_C ∧ (∀ x, 0 < r_C x) ∧
      ∀ x, ENNReal.ofReal (2 * r_C x) < convexityRadius I M x ∧
        2 * r_C x < geodesicNormalRadius I M x ∧
        IsStronglyGeodesicConvex I (C ∩ Metric.ball x (2 * r_C x)) ∧
        ∀ s : ℝ, 0 < s → s ≤ 2 * r_C x → ∀ b : ℝ, 0 < b → ∀ γ γ₀ : ℝ → M,
          IsGeodesicCurveOn I γ (Icc 0 b) →
          MapsTo γ (Icc 0 b) (Metric.ball x s) →
          curveVelocityWithin I γ (Icc 0 b) 0 ≠ 0 →
          (hγ₀ : IsMinimalGeodesicFromTo I γ₀ x (γ 0)) →
          0 ≤ ⟪curveVelocityWithin I γ (Icc 0 b) 0,
            hγ₀.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1⟫_ℝ →
          StrictMonoOn (fun t ↦ dist (γ t) x) (Icc 0 b) := by
  choose! V hVo hpV R hR hVR using exists_open_nhds_walterRadius (I := I) hC_closed hC_loc
  have hcov : Set.univ ⊆ ⋃ p, V p := fun p _ ↦ mem_iUnion.mpr ⟨p, hpV p⟩
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVo hcov
  let r_C : M → ℝ := fun x ↦ ∑ᶠ p : M, φ p x * R p
  have hr_cont : Continuous r_C := by
    refine continuous_finsum (fun p ↦ (φ p).continuous.mul continuous_const) fun x ↦ ?_
    obtain ⟨W, hWx, hfin⟩ := φ.locallyFinite x
    refine ⟨W, hWx, hfin.subset fun p ⟨y, hy, hyW⟩ ↦ ⟨y, ?_, hyW⟩⟩
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy ⊢
    exact hy.1
  have hr_pos : ∀ x, 0 < r_C x := fun x ↦ by
    obtain ⟨p₀, hp₀⟩ := φ.exists_pos (mem_univ x)
    have hsupp : (Function.support fun p ↦ φ p x * R p).Finite :=
      (φ.locallyFinite.point_finite x).subset fun p hp ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp ⊢; exact hp.1
    exact (mul_pos hp₀ (hR p₀)).trans_le (single_le_finsum p₀ hsupp fun p ↦
      mul_nonneg (φ.nonneg p x) (hR p).le)
  refine ⟨r_C, hr_cont, hr_pos, fun x ↦ ?_⟩
  let S := φ.finsupport x
  have hS : S.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := φ.exists_pos (mem_univ x)
    exact ⟨p₀, (φ.mem_finsupport x).mpr hp₀.ne'⟩
  obtain ⟨pmax, hpmaxS, hpmax⟩ := S.exists_max_image R hS
  have hr_le : r_C x ≤ R pmax := by
    have hsum_eq : ∑ p ∈ S, φ p x = 1 := φ.sum_finsupport (mem_univ x)
    have hr_sum : r_C x = ∑ p ∈ S, φ p x * R p := by
      refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
      rw [Finset.mem_coe, φ.mem_finsupport]
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
      exact hp.1
    calc r_C x = ∑ p ∈ S, φ p x * R p := hr_sum
      _ ≤ ∑ p ∈ S, φ p x * R pmax := Finset.sum_le_sum fun p hp ↦
          mul_le_mul_of_nonneg_left (hpmax p hp) (φ.nonneg p x)
      _ = (∑ p ∈ S, φ p x) * R pmax := (Finset.sum_mul S _ _).symm
      _ = R pmax := by rw [hsum_eq, one_mul]
  have hxV : x ∈ V pmax := (hφ pmax) (subset_closure ((φ.mem_finsupport x).mp hpmaxS))
  have hmax_prop := hVR pmax x hxV
  have h2r_conv : ENNReal.ofReal (2 * r_C x) < convexityRadius I M x :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hmax_prop.1
  have h2r_ρ : 2 * r_C x < geodesicNormalRadius I M x := by linarith [hmax_prop.2.1]
  have hball_strong : IsStronglyGeodesicConvex I (Metric.ball x (2 * r_C x)) :=
    isStronglyGeodesicConvex_ball_of_lt_convexityRadius (by linarith [hr_pos x]) h2r_conv
  have heq_inter : C ∩ Metric.ball x (2 * r_C x) =
      (C ∩ Metric.ball x (2 * R pmax)) ∩ Metric.ball x (2 * r_C x) := by
    ext z; simp only [mem_inter_iff]
    exact ⟨fun ⟨hzC, hzx⟩ ↦ ⟨⟨hzC, Metric.ball_subset_ball (by linarith) hzx⟩, hzx⟩,
      fun ⟨⟨hzC, _⟩, hzx⟩ ↦ ⟨hzC, hzx⟩⟩
  refine ⟨h2r_conv, h2r_ρ, heq_inter ▸ hmax_prop.2.2.1.inter hball_strong,
    fun s hs_pos hs_le b hb γ γ₀ hγ hγ_b hv hγ₀ ha ↦
      hmax_prop.2.2.2 s hs_pos (by linarith) b hb γ γ₀ hγ hγ_b hv hγ₀ ha⟩

/-- Core existence, uniqueness, and continuity of the closest point on the intermediate open tubular
domain `{q | infDist q C < r_C q}` (when `C.Nonempty`). -/
private theorem exists_unique_closest_on_tube {C : Set M} (hC_closed : IsClosed C)
    (hC_ne : C.Nonempty) {r_C : M → ℝ} (hr_cont : Continuous r_C) (hr_pos : ∀ x, 0 < r_C x)
    (hr_prop : ∀ x, ENNReal.ofReal (2 * r_C x) < convexityRadius I M x ∧
      2 * r_C x < geodesicNormalRadius I M x ∧
      IsStronglyGeodesicConvex I (C ∩ Metric.ball x (2 * r_C x)) ∧
      ∀ s : ℝ, 0 < s → s ≤ 2 * r_C x → ∀ b : ℝ, 0 < b → ∀ γ γ₀ : ℝ → M,
        IsGeodesicCurveOn I γ (Icc 0 b) →
        MapsTo γ (Icc 0 b) (Metric.ball x s) →
        curveVelocityWithin I γ (Icc 0 b) 0 ≠ 0 →
        (hγ₀ : IsMinimalGeodesicFromTo I γ₀ x (γ 0)) →
        0 ≤ ⟪curveVelocityWithin I γ (Icc 0 b) 0,
          hγ₀.2.2.1 ▸ curveVelocityWithin I γ₀ (Icc 0 1) 1⟫_ℝ →
        StrictMonoOn (fun t ↦ dist (γ t) x) (Icc 0 b)) :
    let U₀ : Set M := {q | Metric.infDist q C < r_C q}
    IsOpen U₀ ∧ C ⊆ U₀ ∧
      (∀ q ∈ U₀, ∃! q_star : M, q_star ∈ C ∧ dist q q_star = Metric.infDist q C) ∧
      ∀ f : M → M, (∀ q ∈ U₀, f q ∈ C ∧ dist q (f q) = Metric.infDist q C) →
        ContinuousOn f U₀ := by
  intro U₀
  have hU₀_open : IsOpen U₀ := isOpen_lt (continuous_infDist_pt C) hr_cont
  have hC_sub : C ⊆ U₀ := fun x hx ↦ by
    change Metric.infDist x C < r_C x
    rw [Metric.infDist_zero_of_mem hx]
    exact hr_pos x
  have hex_uniq : ∀ q ∈ U₀, ∃! q_star : M, q_star ∈ C ∧ dist q q_star = Metric.infDist q C := by
    intro q hq
    have hinf_lt : Metric.infDist q C < r_C q := hq
    let s := (Metric.infDist q C + r_C q) / 2
    have hs_nonneg : 0 ≤ s := by
      dsimp [s]; linarith [Metric.infDist_nonneg (x := q) (s := C), hr_pos q]
    have hinf_lt_s : Metric.infDist q C < s := by dsimp [s]; linarith
    have hs_lt_r : s < r_C q := by dsimp [s]; linarith
    have hcl_compact : IsCompact (Metric.closedBall q s) :=
      isCompact_closedBall_of_lt_geodesicNormalRadius q hs_nonneg
        (hs_lt_r.trans (by linarith [(hr_prop q).2.1, hr_pos q]))
    have hK_compact : IsCompact (C ∩ Metric.closedBall q s) := hcl_compact.inter_left hC_closed
    obtain ⟨z₀, hz₀C, hz₀_lt⟩ := (Metric.infDist_lt_iff hC_ne).mp hinf_lt_s
    have hK_ne : (C ∩ Metric.closedBall q s).Nonempty :=
      ⟨z₀, hz₀C, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hz₀_lt.le)⟩
    obtain ⟨q_star, ⟨hq_starC, _⟩, hq_min⟩ :=
      hK_compact.exists_isMinOn hK_ne
        (continuous_dist.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hdist_eq : dist q q_star = Metric.infDist q C := by
      refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hq_starC)
      refine (Metric.le_infDist hC_ne).mpr fun p hpC ↦ ?_
      by_cases hp_cl : p ∈ Metric.closedBall q s
      · exact hq_min ⟨hpC, hp_cl⟩
      · rw [Metric.mem_closedBall, not_le, dist_comm] at hp_cl
        have hqs_le : dist q q_star ≤ s := by
          have h1 : dist q q_star ≤ dist q z₀ :=
            hq_min ⟨hz₀C, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hz₀_lt.le)⟩
          linarith
        exact hqs_le.trans hp_cl.le
    refine ⟨q_star, ⟨hq_starC, hdist_eq⟩, fun p ⟨hpC, hp_dist⟩ ↦ ?_⟩
    by_contra hp_ne
    have hq_in_ball : q_star ∈ C ∩ Metric.ball q (2 * r_C q) :=
      ⟨hq_starC, Metric.mem_ball.mpr (by rw [dist_comm, hdist_eq]; linarith [hr_pos q])⟩
    have hp_in_ball : p ∈ C ∩ Metric.ball q (2 * r_C q) :=
      ⟨hpC, Metric.mem_ball.mpr (by rw [dist_comm, hp_dist]; linarith [hr_pos q])⟩
    obtain ⟨γ, hγ_min, hγ_sub⟩ := (hr_prop q).2.2.1.1 hp_in_ball hq_in_ball
    have hγ_ball : MapsTo γ (Icc 0 1) (Metric.ball q (2 * r_C q)) := fun t ht ↦ (hγ_sub ht).2
    have hmid_lt := dist_midpoint_lt_max_of_strictMono_prop
      (fun b hb η γ₀ hη hηb hv hγ₀ ha ↦
        (hr_prop q).2.2.2 (2 * r_C q) (by linarith [hr_pos q]) le_rfl b hb η γ₀ hη hηb hv hγ₀ ha)
      (hr_prop q).1 (by linarith [hr_pos q]) hp_ne hγ_min hγ_ball
    have hmid_C : γ (1 / 2) ∈ C := (hγ_sub ⟨by norm_num, by norm_num⟩).1
    have hinf_le_mid : Metric.infDist q C ≤ dist (γ (1 / 2)) q := by
      rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hmid_C
    rw [dist_comm p q, dist_comm q_star q, hp_dist, hdist_eq, max_self] at hmid_lt
    linarith
  refine ⟨hU₀_open, hC_sub, hex_uniq, fun f hf q hq ↦ ?_⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex_seq : ∀ n : ℕ, ∃ y ∈ U₀, dist y q < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (f y) (f q) := by
    intro n
    exact hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose qn hqn_U₀ hqn_dist hqn_far using hex_seq
  have hqn_lim : Tendsto qn atTop (𝓝 q) := tendsto_of_dist_lt_one_div_add_one hqn_dist
  have hinf_lt : Metric.infDist q C < r_C q := hq
  let s := (Metric.infDist q C + r_C q) / 2
  have hs_nonneg : 0 ≤ s := by
    dsimp [s]; linarith [Metric.infDist_nonneg (x := q) (s := C), hr_pos q]
  have hs_lt_r : s < r_C q := by dsimp [s]; linarith
  have hinf_lt_s : Metric.infDist q C < s := by dsimp [s]; linarith
  have hK_compact : IsCompact (C ∩ Metric.closedBall q s) :=
    (isCompact_closedBall_of_lt_geodesicNormalRadius q hs_nonneg
      (hs_lt_r.trans (by linarith [(hr_prop q).2.1, hr_pos q]))).inter_left hC_closed
  have hdist_lim : Tendsto (fun n ↦ dist q (qn n) + Metric.infDist (qn n) C) atTop
      (𝓝 (Metric.infDist q C)) := by
    have h1 : Tendsto (fun n ↦ dist q (qn n)) atTop (𝓝 (dist q q)) :=
      (tendsto_const_nhds (x := q)).dist hqn_lim
    have h2 : Tendsto (fun n ↦ Metric.infDist (qn n) C) atTop (𝓝 (Metric.infDist q C)) :=
      ((continuous_infDist_pt C).tendsto q).comp hqn_lim
    simpa only [dist_self, zero_add] using h1.add h2
  have hev_in : ∀ᶠ n in atTop, f (qn n) ∈ C ∩ Metric.closedBall q s := by
    filter_upwards [hdist_lim.eventually (gt_mem_nhds hinf_lt_s)] with n hn
    have hfqn := hf (qn n) (hqn_U₀ n)
    refine ⟨hfqn.1, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_comm]
    calc dist q (f (qn n)) ≤ dist q (qn n) + dist (qn n) (f (qn n)) := dist_triangle _ _ _
      _ = dist q (qn n) + Metric.infDist (qn n) C := by rw [hfqn.2]
      _ ≤ s := hn.le
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_in
  obtain ⟨y_lim, ⟨hy_lim_C, _⟩, φ_sub, hφ_mono, hφ_lim⟩ :=
    hK_compact.tendsto_subseq fun n : ℕ ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hidx_lim : Tendsto (fun k ↦ φ_sub k + N₀) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨k₀, hk₀⟩ := Filter.tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop b
    exact ⟨k₀, fun k hk ↦ (hk₀ k hk).trans (Nat.le_add_right _ _)⟩
  have hsub_qn : Tendsto (fun k ↦ qn (φ_sub k + N₀)) atTop (𝓝 q) :=
    hqn_lim.comp hidx_lim
  have hdist_ylim : dist q y_lim = Metric.infDist q C := by
    have hlhs : Tendsto (fun k ↦ dist (qn (φ_sub k + N₀)) (f (qn (φ_sub k + N₀)))) atTop
        (𝓝 (dist q y_lim)) := hsub_qn.dist hφ_lim
    have hrhs : Tendsto (fun k ↦ Metric.infDist (qn (φ_sub k + N₀)) C) atTop
        (𝓝 (Metric.infDist q C)) :=
      ((continuous_infDist_pt C).tendsto q).comp hsub_qn
    have heq_seq : ∀ k, dist (qn (φ_sub k + N₀)) (f (qn (φ_sub k + N₀))) =
        Metric.infDist (qn (φ_sub k + N₀)) C := fun k ↦
      (hf _ (hqn_U₀ _)).2
    exact tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (heq_seq k).symm)
  have hy_eq : y_lim = f q :=
    (hex_uniq q hq).unique ⟨hy_lim_C, hdist_ylim⟩ (hf q hq)
  rw [hy_eq] at hφ_lim
  have h0_lt_ε : dist (f q) (f q) < ε := by simpa [dist_self] using hε
  have hfar_ev := (hφ_lim.dist tendsto_const_nhds).eventually (gt_mem_nhds h0_lt_ε)
  obtain ⟨k₀, hk₀⟩ := hfar_ev.exists
  dsimp only [Function.comp_apply] at hk₀
  linarith [hqn_far (φ_sub k₀ + N₀)]

private theorem isOpen_subset_forall_Icc_mem {U₁ : Set M} {segPt : M → ℝ → M}
    (hU₁_open : IsOpen U₁)
    (hseg_cont : ContinuousOn (fun qt : M × ℝ ↦ segPt qt.1 qt.2) (U₁ ×ˢ Icc (0 : ℝ) 1)) :
    IsOpen {q ∈ U₁ | ∀ t ∈ Icc (0 : ℝ) 1, segPt q t ∈ U₁} := by
  let U : Set M := {q ∈ U₁ | ∀ t ∈ Icc (0 : ℝ) 1, segPt q t ∈ U₁}
  rw [Metric.isOpen_iff]
  intro q₀ ⟨hq₀U₁, hq₀_seg⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨δ₁, hδ₁_pos, hδ₁_U₁⟩ := Metric.isOpen_iff.mp hU₁_open q₀ hq₀U₁
  have hex_bad : ∀ n : ℕ, ∃ y ∈ U₁, dist y q₀ < 1 / ((n : ℝ) + 1) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, segPt y t ∉ U₁ := by
    intro n
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ₁)
    let k := n + N₁
    have hk_lt_δ₁ : 1 / ((k : ℝ) + 1) < δ₁ := by
      rw [one_div_lt (by positivity) hδ₁_pos]
      exact lt_of_lt_of_le hN₁ (by exact_mod_cast (Nat.le_add_left N₁ n).trans (Nat.le_succ _))
    have hnot_sub : ¬ Metric.ball q₀ (1 / ((k : ℝ) + 1)) ⊆ U :=
      hnot (1 / ((k : ℝ) + 1)) (by positivity)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨y, hy_dist, hy_notU⟩ := hnot_sub
    have hyU₁ : y ∈ U₁ := hδ₁_U₁ (Metric.mem_ball.mpr (hy_dist.trans hk_lt_δ₁))
    have hy_not_seg : ∃ t ∈ Icc (0 : ℝ) 1, segPt y t ∉ U₁ := by
      by_contra hall
      push Not at hall
      exact hy_notU ⟨hyU₁, hall⟩
    have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hkn : n + 1 ≤ k + 1 := Nat.add_le_add_right (Nat.le_add_right n N₁) 1
      exact_mod_cast hkn
    exact ⟨y, hyU₁, hy_dist.trans_le hk_le, hy_not_seg⟩
  choose yn hynU₁ hyn_dist tn htn_Icc htn_notU₁ using hex_bad
  have hyn_lim : Tendsto yn atTop (𝓝 q₀) := tendsto_of_dist_lt_one_div_add_one hyn_dist
  obtain ⟨t_lim, ht_lim_Icc, φ_sub, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq htn_Icc
  have hpair_lim : Tendsto (fun k ↦ (yn (φ_sub k), tn (φ_sub k))) atTop (𝓝 (q₀, t_lim)) :=
    (hyn_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim
  have hpair_nhdsW : Tendsto (fun k ↦ (yn (φ_sub k), tn (φ_sub k))) atTop
      (𝓝[U₁ ×ˢ Icc (0 : ℝ) 1] (q₀, t_lim)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_lim
      (Filter.Eventually.of_forall fun k ↦ ⟨hynU₁ (φ_sub k), htn_Icc (φ_sub k)⟩)
  have hseg_lim : Tendsto (fun k ↦ segPt (yn (φ_sub k)) (tn (φ_sub k))) atTop
      (𝓝 (segPt q₀ t_lim)) :=
    (hseg_cont (q₀, t_lim) ⟨hq₀U₁, ht_lim_Icc⟩).tendsto.comp hpair_nhdsW
  have hev_U₁ := hseg_lim.eventually (hU₁_open.mem_nhds (hq₀_seg t_lim ht_lim_Icc))
  obtain ⟨k₀, hk₀⟩ := hev_U₁.exists
  exact htn_notU₁ (φ_sub k₀) hk₀

/-- **Walter's Metric Projection Existence Theorem (Theorem 1)**: for any closed locally
geodesically convex set `C ⊆ M` on a smooth finite-dimensional boundaryless Riemannian manifold,
there exist an open neighborhood `U` of `C` and a continuous map `pr : M → M` on `U` such that:
1. `pr x = x` for every `x ∈ C`;
2. whenever `C.Nonempty`, for every `q ∈ U`:
   * `pr q ∈ C` and `dist q (pr q) = Metric.infDist q C`;
   * any `p ∈ C` with `dist q p ≤ Metric.infDist q C` satisfies `p = pr q`;
   * `(pr q, q) ∈ geodesicLogDomainPair I M` and `(q, pr q) ∈ geodesicLogDomainPair I M`;
   * there exists a minimal geodesic on `[0, 1]` from `pr q` to `q` lying in `U`, and any two
     minimal geodesics in `M` on `[0, 1]` from `pr q` to `q` (or from `q` to `pr q`) coincide on
     `[0, 1]`. -/
theorem exists_open_nhds_metricProj {C : Set M} (hC_closed : IsClosed C)
    (hC_loc : IsLocallyGeodesicConvex I C) :
    ∃ U : Set M, IsOpen U ∧ C ⊆ U ∧ ∃ pr : M → M,
      (∀ x ∈ C, pr x = x) ∧
      (C.Nonempty → ContinuousOn pr U) ∧
      (C.Nonempty → ∀ q ∈ U,
        pr q ∈ C ∧
        dist q (pr q) = Metric.infDist q C ∧
        (∀ p ∈ C, dist q p ≤ Metric.infDist q C → p = pr q) ∧
        (pr q, q) ∈ geodesicLogDomainPair I M ∧
        (q, pr q) ∈ geodesicLogDomainPair I M ∧
        (∃ γ : ℝ → M, IsMinimalGeodesicFromTo I γ (pr q) q ∧ MapsTo γ (Icc 0 1) U) ∧
        (∀ γ₁ γ₂ : ℝ → M, IsMinimalGeodesicFromTo I γ₁ (pr q) q →
          IsMinimalGeodesicFromTo I γ₂ (pr q) q → EqOn γ₁ γ₂ (Icc 0 1)) ∧
        (∃ γ : ℝ → M, IsMinimalGeodesicFromTo I γ q (pr q) ∧ MapsTo γ (Icc 0 1) U) ∧
        (∀ γ₁ γ₂ : ℝ → M, IsMinimalGeodesicFromTo I γ₁ q (pr q) →
          IsMinimalGeodesicFromTo I γ₂ q (pr q) → EqOn γ₁ γ₂ (Icc 0 1))) := by
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · exact ⟨univ, isOpen_univ, empty_subset _, id, by simp, by simp, by simp⟩
  -- Step 1: Construct the intermediate tubular domain `U₀` and closest-point selector `pr`.
  obtain ⟨r_C, hr_cont, hr_pos, hr_prop⟩ :=
    exists_continuous_pos_walterRadius (I := I) hC_closed hC_loc
  have htube := exists_unique_closest_on_tube (I := I) hC_closed hC_ne hr_cont hr_pos hr_prop
  let U₀ : Set M := {q | Metric.infDist q C < r_C q}
  have hU₀_open : IsOpen U₀ := htube.1
  have hC_sub_U₀ : C ⊆ U₀ := htube.2.1
  have hex_uniq := htube.2.2.1
  classical
  let pr : M → M := fun q ↦ if hq : q ∈ U₀ then (hex_uniq q hq).choose else q
  have hpr_spec : ∀ q ∈ U₀, pr q ∈ C ∧ dist q (pr q) = Metric.infDist q C := fun q hq ↦ by
    dsimp only [pr]; rw [dite_eq_left_of_eq_true (eq_true hq)]; exact (hex_uniq q hq).choose_spec.1
  have hpr_uniq : ∀ q ∈ U₀, ∀ p ∈ C, dist q p ≤ Metric.infDist q C → p = pr q :=
    fun q hq p hpC hp_le ↦ by
      have hp_eq : dist q p = Metric.infDist q C :=
        le_antisymm hp_le (Metric.infDist_le_dist_of_mem hpC)
      dsimp only [pr]; rw [dite_eq_left_of_eq_true (eq_true hq)]
      exact (hex_uniq q hq).choose_spec.2 p ⟨hpC, hp_eq⟩
  have hpr_id : ∀ x ∈ C, pr x = x := fun x hx ↦
    (hpr_uniq x (hC_sub_U₀ hx) x hx (by simp [Metric.infDist_zero_of_mem hx])).symm
  have hpr_cont : ContinuousOn pr U₀ := htube.2.2.2 pr hpr_spec
  -- Step 2: Shrink `U₀` to `U₁` so both `(pr q, q)` and `(q, pr q)` lie in `geodesicLogDomainPair`.
  let U₁ : Set M := {q ∈ U₀ | dist (pr q) q < r_C (pr q)}
  have hU₁_open : IsOpen U₁ := by
    have hcont_lhs : ContinuousOn (fun q ↦ dist (pr q) q) U₀ :=
      continuous_dist.comp_continuousOn (hpr_cont.prodMk continuousOn_id)
    have hcont_rhs : ContinuousOn (fun q ↦ r_C (pr q)) U₀ :=
      hr_cont.comp_continuousOn hpr_cont
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqU₀, hlt⟩
    have hsub_ev : ∀ᶠ y in 𝓝[U₀] q, dist (pr y) y < r_C (pr y) :=
      ((hcont_lhs q hqU₀).eventually_lt (hcont_rhs q hqU₀) hlt)
    rw [eventually_nhdsWithin_iff] at hsub_ev
    filter_upwards [hU₀_open.mem_nhds hqU₀, hsub_ev] with y hyU₀ hy
    exact ⟨hyU₀, hy hyU₀⟩
  have hC_sub_U₁ : C ⊆ U₁ := fun x hx ↦ by
    refine ⟨hC_sub_U₀ hx, ?_⟩
    rw [hpr_id x hx, dist_self]
    exact hr_pos x
  have hpair_V₁ : ∀ q ∈ U₁, (pr q, q) ∈ geodesicLogDomainPair I M ∧
      (q, pr q) ∈ geodesicLogDomainPair I M := by
    intro q ⟨hqU₀, hdist_pr⟩
    have hspec := hpr_spec q hqU₀
    have hd1 : dist (pr q) q < geodesicNormalRadius I M (pr q) :=
      hdist_pr.trans (by linarith [(hr_prop (pr q)).2.1, hr_pos (pr q)])
    have hd2 : dist q (pr q) < geodesicNormalRadius I M q := by
      rw [hspec.2]
      have hq_inf : Metric.infDist q C < r_C q := hqU₀
      exact hq_inf.trans (by linarith [(hr_prop q).2.1, hr_pos q])
    have hp1 : (pr q, q) ∈ geodesicLogDomainPair I M := by
      have hN := isNormalDomain_ball_geodesicNormalRadius (I := I) (pr q)
      obtain ⟨v, hv, hexp_v⟩ := mem_image_riemannianExp_ball_of_mem_ball hN
        (Metric.mem_ball.mpr (by rwa [dist_comm]))
      exact mem_geodesicLogDomainPair_iff.mpr ⟨v, mem_ball_zero_iff.mp hv, hexp_v⟩
    have hp2 : (q, pr q) ∈ geodesicLogDomainPair I M := by
      have hN := isNormalDomain_ball_geodesicNormalRadius (I := I) q
      obtain ⟨v, hv, hexp_v⟩ := mem_image_riemannianExp_ball_of_mem_ball hN
        (Metric.mem_ball.mpr (by rwa [dist_comm]))
      exact mem_geodesicLogDomainPair_iff.mpr ⟨v, mem_ball_zero_iff.mp hv, hexp_v⟩
    exact ⟨hp1, hp2⟩
  -- Step 3: Define the open neighborhood `U ⊆ U₁` invariant along radial segments `[pr q, q]`.
  let segPt : M → ℝ → M := fun q t ↦
    riemannianExp I M (bundleLog I M (pr q, q)).proj (t • (bundleLog I M (pr q, q)).2)
  let U : Set M := {q ∈ U₁ | ∀ t ∈ Icc (0 : ℝ) 1, segPt q t ∈ U₁}
  have hseg_cont : ContinuousOn (fun qt : M × ℝ ↦ segPt qt.1 qt.2) (U₁ ×ˢ Icc (0 : ℝ) 1) := by
    have hpr_U₁ : ContinuousOn pr U₁ := hpr_cont.mono fun y (hy : y ∈ U₁) ↦ hy.1
    have hfst_map : MapsTo (Prod.fst : M × ℝ → M) (U₁ ×ˢ Icc (0 : ℝ) 1) U₁ :=
      fun _ hz ↦ hz.1
    have hpair_on : ContinuousOn (fun qt : M × ℝ ↦ (pr qt.1, qt.1)) (U₁ ×ˢ Icc (0 : ℝ) 1) :=
      (hpr_U₁.comp continuousOn_fst hfst_map).prodMk continuousOn_fst
    have hpair_map : MapsTo (fun qt : M × ℝ ↦ (pr qt.1, qt.1)) (U₁ ×ˢ Icc (0 : ℝ) 1)
        (geodesicLogDomainPair I M : Set (M × M)) :=
      fun qt hqt ↦ (hpair_V₁ qt.1 hqt.1).1
    have hlog_on : ContinuousOn (fun qt : M × ℝ ↦ bundleLog I M (pr qt.1, qt.1))
        (U₁ ×ˢ Icc (0 : ℝ) 1) :=
      (contMDiffOn_bundleLog (I := I) (M := M)).continuousOn.comp hpair_on hpair_map
    have hsmul_map : Continuous
        (fun zt : TangentBundle I M × ℝ ↦ TotalSpace.mk' E zt.1.proj (zt.2 • zt.1.2)) :=
      ((contMDiff_snd (I := I.tangent) (J := 𝓘(ℝ, ℝ)) (n := 0)).smul_totalSpace
        (contMDiff_fst (I := I.tangent) (J := 𝓘(ℝ, ℝ)) (n := 0))).continuous
    have hw_on : ContinuousOn
        (fun qt : M × ℝ ↦
          TotalSpace.mk' E (bundleLog I M (pr qt.1, qt.1)).proj
            (qt.2 • (bundleLog I M (pr qt.1, qt.1)).2))
        (U₁ ×ˢ Icc (0 : ℝ) 1) :=
      hsmul_map.comp_continuousOn (hlog_on.prodMk continuousOn_snd)
    have hexp_on : ContinuousOn
        (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2)
        {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj} :=
      contMDiffOn_riemannianExp_tangentBundle.continuousOn
    exact hexp_on.comp hw_on fun qt hqt ↦
      mem_expDomain_of_mem_geodesicExpDomainBundle
        (smul_mem_geodesicExpDomainBundle (bundleLog_mem (hpair_V₁ qt.1 hqt.1).1)
          hqt.2.1 hqt.2.2)
  have hU_open : IsOpen U := isOpen_subset_forall_Icc_mem hU₁_open hseg_cont
  have hC_sub_U : C ⊆ U := fun x hx ↦ by
    have hxU₁ := hC_sub_U₁ hx
    refine ⟨hxU₁, fun t _ ↦ ?_⟩
    have hz0 : (⟨x, (0 : TangentSpace I x)⟩ : TangentBundle I M) ∈ geodesicExpDomainBundle I M := by
      simpa using geodesicNormalRadius_pos (I := I) x
    have hbx : bundleLog I M (x, x) = ⟨x, 0⟩ := by
      have heq_pair : (x, x) = bundleProdExp I M ⟨x, 0⟩ := by
        rw [bundleProdExp_def]
        simp
      rw [heq_pair]
      exact bundleLog_bundleProdExp (I := I) (M := M) hz0
    dsimp only [segPt]
    rw [hpr_id x hx, hbx]
    simpa using hxU₁
  have hseg_in_U : ∀ q ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, segPt q t ∈ U := by
    intro q ⟨hqU₁, hq_seg⟩ t ht
    have ht_U₁ : segPt q t ∈ U₁ := hq_seg t ht
    have hp1 := (hpair_V₁ q hqU₁).1
    let z := bundleLog I M (pr q, q)
    have hz_mem : z ∈ geodesicExpDomainBundle I M := bundleLog_mem hp1
    have hz_proj : z.proj = pr q := bundleLog_proj hp1
    have hz_exp : riemannianExp I M z.proj z.2 = q := riemannianExp_bundleLog hp1
    have hN_z := isNormalDomain_ball_geodesicNormalRadius (I := I) z.proj
    have htz_mem : TotalSpace.mk' E z.proj (t • z.2) ∈ geodesicExpDomainBundle I M :=
      smul_mem_geodesicExpDomainBundle hz_mem ht.1 ht.2
    have hdist_left : dist (pr q) (segPt q t) = t * dist (pr q) q := by
      have hd1 := dist_riemannianExp_eq_norm_of_mem_geodesicExpDomainBundle htz_mem
      have hd2 := norm_bundleLog_eq_dist hp1
      change dist z.proj (segPt q t) = ‖t • z.2‖ at hd1
      change ‖z.2‖ = dist (pr q) q at hd2
      rw [← hz_proj, hd1, norm_smul, Real.norm_of_nonneg ht.1, hd2, hz_proj]
    have hdist_right : dist (segPt q t) q ≤ (1 - t) * dist (pr q) q := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
      · simp [segPt, z, hz_exp]
      let η : ℝ → M := fun s ↦ riemannianExp I M z.proj (((1 - t) * s + t) • z.2)
      have hφ_c2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (fun s : ℝ ↦ (1 - t) * s + t) (Icc 0 1) :=
        contMDiff_iff_contDiff.mpr (by fun_prop) |>.contMDiffOn
      have hη_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 1) := by
        have hcurve : η = (maximalGeodesic I M z.proj z.2) ∘ fun s ↦ (1 - t) * s + t := by
          ext s; simp [η, riemannianExp_smul]
        rw [hcurve]
        refine (((isGeodesicCurveOnFrom_maximalGeodesic z.proj z.2).isGeodesicCurveOn.contMDiffOn
          ).comp hφ_c2 fun s hs ↦ ?_).of_le (by norm_num)
        exact hN_z.mem_geodesicInterval (mem_ball_zero_iff.mpr hz_mem)
          (by nlinarith [hs.1, ht.1, ht.2]) (by nlinarith [hs.2, ht.1, ht.2])
      have hφ_mono : MonotoneOn (fun s : ℝ ↦ (1 - t) * s + t) (Icc 0 1) := fun s₁ _ s₂ _ hs ↦ by
        dsimp; nlinarith [ht.2]
      have hcomp : pathELength I ((maximalGeodesic I M z.proj z.2) ∘ fun s ↦ (1 - t) * s + t) 0 1 =
          pathELength I (maximalGeodesic I M z.proj z.2) t 1 := by
        have h := Manifold.pathELength_comp_of_monotoneOn (I := I)
          (γ := maximalGeodesic I M z.proj z.2) (f := fun s : ℝ ↦ (1 - t) * s + t)
          zero_le_one hφ_mono (by fun_prop) (by
            have hgeo :=
              (isGeodesicCurveOnFrom_maximalGeodesic z.proj z.2).isGeodesicCurveOn.contMDiffOn
            refine (hgeo.mono fun r hr ↦ ?_).mdifferentiableOn two_ne_zero
            have hr' : r ∈ Icc t 1 := by
              simpa [mul_zero, zero_add, mul_one, sub_add_cancel] using hr
            exact hN_z.mem_geodesicInterval (mem_ball_zero_iff.mpr hz_mem)
              (ht.1.trans hr'.1) hr'.2)
        simpa [mul_zero, zero_add, mul_one, sub_add_cancel] using h
      have hη_eq : EqOn η ((maximalGeodesic I M z.proj z.2) ∘ fun s ↦ (1 - t) * s + t)
          (Icc 0 1) := fun s _ ↦ by simp [η, riemannianExp_smul]
      have hlen_max : pathELength I (maximalGeodesic I M z.proj z.2) t 1 =
          ENNReal.ofReal (1 - t) * ‖z.2‖ₑ := by
        rw [pathELength_maximalGeodesic
          (hN_z.mem_geodesicInterval (mem_ball_zero_iff.mpr hz_mem) ht.1 ht.2)
          (hN_z.mem_geodesicInterval (mem_ball_zero_iff.mpr hz_mem) zero_le_one le_rfl),
          mul_comm]
      have hed_le : edist (segPt q t) q ≤ pathELength I η 0 1 := by
        have h0 : η 0 = segPt q t := by dsimp [η, segPt, z]; simp
        have h1 : η 1 = q := by
          dsimp [η]; rw [mul_one, sub_add_cancel, one_smul, hz_exp]
        rw [← h0, ← h1]
        exact TauCeti.IsRiemannianManifold.edist_le_pathELength hη_c1 zero_le_one
      rw [pathELength_congr hη_eq, hcomp, hlen_max, ← ofReal_norm,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr ht.2)] at hed_le
      rw [dist_edist]
      have hfin : (edist (segPt q t) q).toReal ≤ (1 - t) * ‖z.2‖ :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg _)) hed_le
      rwa [norm_bundleLog_eq_dist hp1] at hfin
    have hpr_seg : pr (segPt q t) = pr q := by
      symm
      refine hpr_uniq (segPt q t) ht_U₁.1 (pr q) (hpr_spec q hqU₁.1).1 ?_
      refine (Metric.le_infDist hC_ne).mpr fun p hpC ↦ ?_
      have hp_ge : dist q (pr q) ≤ dist q p := by
        rw [(hpr_spec q hqU₁.1).2]; exact Metric.infDist_le_dist_of_mem hpC
      have htri : dist q p ≤ dist q (segPt q t) + dist (segPt q t) p := dist_triangle _ _ _
      rw [dist_comm (segPt q t) (pr q), hdist_left]
      have h1 : dist q (pr q) = dist (pr q) q := dist_comm _ _
      have h2 : dist q (segPt q t) = dist (segPt q t) q := dist_comm _ _
      linarith
    refine ⟨ht_U₁, fun s hs ↦ ?_⟩
    have hlog_seg : bundleLog I M (pr (segPt q t), segPt q t) =
        TotalSpace.mk' E z.proj (t • z.2) := by
      rw [hpr_seg]
      have heq_pair : (pr q, segPt q t) = bundleProdExp I M (TotalSpace.mk' E z.proj (t • z.2)) :=
        Prod.ext hz_proj.symm rfl
      rw [heq_pair]
      exact bundleLog_bundleProdExp htz_mem
    dsimp only [segPt]
    rw [hlog_seg]
    have hsmul_st : s • (t • z.2) = (s * t) • z.2 := smul_smul s t z.2
    change riemannianExp I M z.proj (s • (t • z.2)) ∈ U₁
    rw [hsmul_st]
    exact hq_seg (s * t) ⟨mul_nonneg hs.1 ht.1, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
  -- Step 4: Verify forward and reversed minimal geodesics between `pr q` and `q` inside `U`.
  refine ⟨U, hU_open, hC_sub_U, pr, hpr_id,
    fun _ ↦ hpr_cont.mono fun y (hy : y ∈ U) ↦ hy.1.1,
    fun _ q hqU ↦ ?_⟩
  have hqU₁ := hqU.1
  have hqU₀ := hqU₁.1
  have hspec := hpr_spec q hqU₀
  have hpairs := hpair_V₁ q hqU₁
  let z1 := bundleLog I M (pr q, q)
  have hz1_mem : z1 ∈ geodesicExpDomainBundle I M := bundleLog_mem hpairs.1
  have hz1_proj : z1.proj = pr q := bundleLog_proj hpairs.1
  have hz1_exp : riemannianExp I M z1.proj z1.2 = q := riemannianExp_bundleLog hpairs.1
  have hN1 := isNormalDomain_ball_geodesicNormalRadius (I := I) z1.proj
  let γ_fwd : ℝ → M := fun t ↦ segPt q t
  have hγ_fwd_geo : IsGeodesicCurveOn I γ_fwd (Icc 0 1) := by
    have hcurve : γ_fwd = maximalGeodesic I M z1.proj z1.2 :=
      funext (riemannianExp_smul z1.proj z1.2)
    rw [hcurve]
    exact (isGeodesicCurveOnFrom_maximalGeodesic z1.proj z1.2).isGeodesicCurveOn.mono
      (uniqueDiffOn_Icc zero_lt_one) fun t ht ↦
        hN1.mem_geodesicInterval (mem_ball_zero_iff.mpr hz1_mem) ht.1 ht.2
  have hγ_fwd_min : IsMinimalGeodesicFromTo I γ_fwd (pr q) q := by
    refine ⟨hγ_fwd_geo, ?_, ?_, ?_⟩
    · dsimp [γ_fwd, segPt]; rw [zero_smul, riemannianExp_zero]; exact hz1_proj
    · dsimp [γ_fwd, segPt]; rw [one_smul]; exact hz1_exp
    · dsimp [γ_fwd, segPt]
      rw [hN1.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl
        (mem_ball_zero_iff.mpr hz1_mem), hz1_exp, hz1_proj]
  have hγ_fwd_U : MapsTo γ_fwd (Icc 0 1) U := fun t ht ↦ hseg_in_U q hqU t ht
  have hγ_fwd_uniq : ∀ γ₁ γ₂ : ℝ → M, IsMinimalGeodesicFromTo I γ₁ (pr q) q →
      IsMinimalGeodesicFromTo I γ₂ (pr q) q → EqOn γ₁ γ₂ (Icc 0 1) :=
    fun _ _ h1 h2 ↦ eqOn_isMinimalGeodesicFromTo_of_mem_geodesicLogDomainPair hpairs.1 h1 h2
  have hγ_bwd_uniq : ∀ γ₁ γ₂ : ℝ → M, IsMinimalGeodesicFromTo I γ₁ q (pr q) →
      IsMinimalGeodesicFromTo I γ₂ q (pr q) → EqOn γ₁ γ₂ (Icc 0 1) :=
    fun _ _ h1 h2 ↦ eqOn_isMinimalGeodesicFromTo_of_mem_geodesicLogDomainPair hpairs.2 h1 h2
  let γ_bwd : ℝ → M := fun t ↦ γ_fwd (1 - t)
  have h1_int : (1 : ℝ) ∈ geodesicInterval I M z1.proj z1.2 :=
    hN1.mem_geodesicInterval (mem_ball_zero_iff.mpr hz1_mem) zero_le_one le_rfl
  have h0_int : (0 : ℝ) ∈ geodesicInterval I M z1.proj z1.2 := zero_mem_geodesicInterval
  obtain ⟨δ_int, hδ_int_pos, hδ_int_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_geodesicInterval 0 h0_int
  obtain ⟨δ1_int, hδ1_int_pos, hδ1_int_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_geodesicInterval 1 h1_int
  let ε_int := min δ_int δ1_int / 2
  have hε_int_pos : 0 < ε_int := half_pos (lt_min hδ_int_pos hδ1_int_pos)
  have hIoo_sub : Ioo (-ε_int) (1 + ε_int) ⊆ geodesicInterval I M z1.proj z1.2 := by
    intro r hr
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos_r
    · refine hδ_int_sub (Metric.mem_ball.mpr ?_)
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_neg hr_neg]
      have : ε_int < δ_int := (half_lt_self (lt_min hδ_int_pos hδ1_int_pos)).trans_le
        (min_le_left _ _)
      linarith [hr.1]
    · exact h0_int
    · rcases le_or_gt r 1 with hr_le1 | hr_gt1
      · exact hN1.mem_geodesicInterval (mem_ball_zero_iff.mpr hz1_mem) hr_pos_r.le hr_le1
      · refine hδ1_int_sub (Metric.mem_ball.mpr ?_)
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt1)]
        have : ε_int < δ1_int := (half_lt_self (lt_min hδ_int_pos hδ1_int_pos)).trans_le
          (min_le_right _ _)
        linarith [hr.2]
  have h1_Ioo : (1 : ℝ) ∈ Ioo (-ε_int) (1 + ε_int) := ⟨by linarith, by linarith⟩
  have hmax_Ioo : IsGeodesicCurveOn I (maximalGeodesic I M z1.proj z1.2)
      (Ioo (-ε_int) (1 + ε_int)) :=
    (isGeodesicCurveOnFrom_maximalGeodesic z1.proj z1.2).isGeodesicCurveOn.mono
      isOpen_Ioo.uniqueDiffOn hIoo_sub
  have hfrom_bwd := (hmax_Ioo.isGeodesicCurveOnFrom_comp_add_const h1_Ioo).comp_mul_left (-1 : ℝ)
    (uniqueDiffOn_Icc zero_lt_one)
    (fun t ht ↦ ⟨by change -ε_int - 1 < (-1 : ℝ) * t; linarith [ht.2],
      by change (-1 : ℝ) * t < 1 + ε_int - 1; linarith [ht.1]⟩)
    ⟨le_rfl, zero_le_one⟩
  have hcurve_bwd : γ_bwd = ((maximalGeodesic I M z1.proj z1.2) ∘ fun u ↦ u + 1) ∘
      fun t : ℝ ↦ (-1 : ℝ) * t := by
    ext t; simp [γ_bwd, γ_fwd, segPt, z1, riemannianExp_smul, sub_eq_neg_add]
  have hγ_bwd_geo : IsGeodesicCurveOn I γ_bwd (Icc 0 1) := by
    rw [hcurve_bwd]; exact hfrom_bwd.isGeodesicCurveOn
  have hγ_bwd_len : pathELength I γ_bwd 0 1 = edist q (pr q) := by
    have hspd_0 : ‖curveVelocityWithin I γ_bwd (Icc 0 1) 0‖ = ‖z1.2‖ := by
      have h0_eq : ‖curveVelocityWithin I (((maximalGeodesic I M z1.proj z1.2) ∘ fun u ↦ u + 1) ∘
          fun t : ℝ ↦ (-1 : ℝ) * t) (Icc 0 1) 0‖ =
          ‖(-1 : ℝ) • curveVelocity I (maximalGeodesic I M z1.proj z1.2) 1‖ := by
        simpa only [curveVelocityLiftWithin_snd, norm_smul, Real.norm_eq_abs, abs_neg, abs_one]
          using congrArg (fun w : TangentBundle I M ↦ ‖w.2‖) hfrom_bwd.initial_eq
      rw [hcurve_bwd, h0_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
      have h1_within := norm_curveVelocityWithin_maximalGeodesic h1_int
      rwa [curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds h1_int)] at h1_within
    rw [hγ_bwd_geo.pathELength_eq isPreconnected_Icc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      ⟨le_rfl, zero_le_one⟩, ← ofReal_norm, hspd_0, sub_zero, ENNReal.ofReal_one, mul_one,
      norm_bundleLog_eq_dist hpairs.1, dist_comm, ← edist_dist]
  have hγ_bwd_min : IsMinimalGeodesicFromTo I γ_bwd q (pr q) :=
    ⟨hγ_bwd_geo, by simpa [γ_bwd] using hγ_fwd_min.2.2.1,
      by simpa [γ_bwd] using hγ_fwd_min.2.1, hγ_bwd_len⟩
  have hγ_bwd_U : MapsTo γ_bwd (Icc 0 1) U := fun t ht ↦
    hγ_fwd_U ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  exact ⟨hspec.1, hspec.2, hpr_uniq q hqU₀, hpairs.1, hpairs.2,
    ⟨γ_fwd, hγ_fwd_min, hγ_fwd_U⟩, hγ_fwd_uniq, ⟨γ_bwd, hγ_bwd_min, hγ_bwd_U⟩, hγ_bwd_uniq⟩

variable (I) in
/-- Canonical open neighborhood `U ⊇ C` on which the closest-point metric projection onto a closed
locally geodesically convex set `C ⊆ M` is uniquely defined (totalized to `univ` otherwise). -/
@[expose] def metricProjDomain (C : Set M) : Set M := by
  classical
  exact if h : IsClosed C ∧ IsLocallyGeodesicConvex I C then
    (exists_open_nhds_metricProj (I := I) h.1 h.2).choose
  else univ

variable (I) in
/-- Canonical **metric projection** `Pr_C : M → M` onto a closed locally geodesically convex set
`C ⊆ M` on `metricProjDomain I C` (totalized to `id` off `metricProjDomain I C` or when `C` is not
closed locally geodesically convex). -/
@[expose] def metricProj (C : Set M) : M → M := by
  classical
  exact if h : IsClosed C ∧ IsLocallyGeodesicConvex I C then
    (exists_open_nhds_metricProj (I := I) h.1 h.2).choose_spec.2.2.choose
  else id

/-- `metricProjDomain I C` is always open in `M`. -/
theorem isOpen_metricProjDomain (C : Set M) : IsOpen (metricProjDomain I C) := by
  classical
  dsimp [metricProjDomain]
  split_ifs with h
  · exact (exists_open_nhds_metricProj (I := I) h.1 h.2).choose_spec.1
  · exact isOpen_univ

/-- Every closed locally geodesically convex set `C` is contained in `metricProjDomain I C`. -/
theorem subset_metricProjDomain {C : Set M} : C ⊆ metricProjDomain I C := by
  classical
  dsimp [metricProjDomain]
  split_ifs with h
  · exact (exists_open_nhds_metricProj (I := I) h.1 h.2).choose_spec.2.1
  · exact subset_univ C

/-- `metricProj I C` fixes every point of `C`. -/
@[simp]
theorem metricProj_of_mem {C : Set M} {x : M} (hx : x ∈ C) :
    metricProj I C x = x := by
  classical
  dsimp [metricProj]
  split_ifs with h
  · exact (exists_open_nhds_metricProj (I := I) h.1 h.2).choose_spec.2.2.choose_spec.1 x hx
  · rfl

/-- Continuity of `metricProj I C` on `metricProjDomain I C` when `C` is closed, nonempty, and
locally geodesically convex. -/
theorem continuousOn_metricProj {C : Set M} (hC_closed : IsClosed C)
    (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty) :
    ContinuousOn (metricProj I C) (metricProjDomain I C) := by
  classical
  have h : IsClosed C ∧ IsLocallyGeodesicConvex I C := ⟨hC_closed, hC_loc⟩
  dsimp [metricProj, metricProjDomain]
  rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_open_nhds_metricProj (I := I) h.1 h.2).choose_spec.2.2.choose_spec.2.1 hC_ne

/-- Full specification of `metricProj I C q` for `q ∈ metricProjDomain I C` when `C` is closed,
nonempty, and locally geodesically convex. -/
theorem metricProj_spec {C : Set M} (hC_closed : IsClosed C)
    (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {q : M} (hq : q ∈ metricProjDomain I C) :
    metricProj I C q ∈ C ∧
      dist q (metricProj I C q) = Metric.infDist q C ∧
      (∀ p ∈ C, dist q p ≤ Metric.infDist q C → p = metricProj I C q) ∧
      (metricProj I C q, q) ∈ geodesicLogDomainPair I M ∧
      (q, metricProj I C q) ∈ geodesicLogDomainPair I M ∧
      (∃ γ : ℝ → M, IsMinimalGeodesicFromTo I γ (metricProj I C q) q ∧
        MapsTo γ (Icc 0 1) (metricProjDomain I C)) ∧
      (∀ γ₁ γ₂ : ℝ → M, IsMinimalGeodesicFromTo I γ₁ (metricProj I C q) q →
        IsMinimalGeodesicFromTo I γ₂ (metricProj I C q) q → EqOn γ₁ γ₂ (Icc 0 1)) ∧
      (∃ γ : ℝ → M, IsMinimalGeodesicFromTo I γ q (metricProj I C q) ∧
        MapsTo γ (Icc 0 1) (metricProjDomain I C)) ∧
      (∀ γ₁ γ₂ : ℝ → M, IsMinimalGeodesicFromTo I γ₁ q (metricProj I C q) →
        IsMinimalGeodesicFromTo I γ₂ q (metricProj I C q) → EqOn γ₁ γ₂ (Icc 0 1)) := by
  classical
  have h : IsClosed C ∧ IsLocallyGeodesicConvex I C := ⟨hC_closed, hC_loc⟩
  have hq' : q ∈ (exists_open_nhds_metricProj (I := I) h.1 h.2).choose := by
    dsimp [metricProjDomain] at hq; rwa [dite_eq_left_of_eq_true (eq_true h)] at hq
  have hsp := (exists_open_nhds_metricProj (I := I) h.1 h.2).choose_spec.2.2.choose_spec.2.2
    hC_ne q hq'
  dsimp [metricProj, metricProjDomain]
  rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
  exact hsp

/-- `metricProj I C q ∈ C` for `q ∈ metricProjDomain I C`. -/
theorem metricProj_mem {C : Set M} (hC_closed : IsClosed C)
    (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {q : M} (hq : q ∈ metricProjDomain I C) :
    metricProj I C q ∈ C :=
  (metricProj_spec hC_closed hC_loc hC_ne hq).1

/-- `dist q (metricProj I C q) = Metric.infDist q C` for `q ∈ metricProjDomain I C`. -/
theorem dist_metricProj_eq_infDist {C : Set M} (hC_closed : IsClosed C)
    (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {q : M} (hq : q ∈ metricProjDomain I C) :
    dist q (metricProj I C q) = Metric.infDist q C :=
  (metricProj_spec hC_closed hC_loc hC_ne hq).2.1

/-- Uniqueness of the closest point `metricProj I C q` in `C` for `q ∈ metricProjDomain I C`. -/
theorem eq_metricProj_of_dist_le {C : Set M} (hC_closed : IsClosed C)
    (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {q p : M} (hq : q ∈ metricProjDomain I C) (hp : p ∈ C)
    (hle : dist q p ≤ Metric.infDist q C) :
    p = metricProj I C q :=
  (metricProj_spec hC_closed hC_loc hC_ne hq).2.2.1 p hp hle

/-- **Walter Theorem 1 (bundled existence & uniqueness)**: for every `q ∈ metricProjDomain I C`,
`metricProj I C q` is the unique point `q* ∈ C` realizing `Metric.infDist q C`, and there is a
unique minimal geodesic on `[0, 1]` from `q` to `q*` (and from `q*` to `q`), lying in
`metricProjDomain I C`. -/
theorem exists_unique_isMinimalGeodesicFromTo_of_mem_metricProjDomain {C : Set M}
    (hC_closed : IsClosed C) (hC_loc : IsLocallyGeodesicConvex I C) (hC_ne : C.Nonempty)
    {q : M} (hq : q ∈ metricProjDomain I C) :
    (∃! q_star : M, q_star ∈ C ∧ dist q q_star = Metric.infDist q C) ∧
      (∃ γ : ℝ → M, IsMinimalGeodesicFromTo I γ q (metricProj I C q) ∧
        MapsTo γ (Icc 0 1) (metricProjDomain I C)) ∧
      (∀ γ₁ γ₂ : ℝ → M, IsMinimalGeodesicFromTo I γ₁ q (metricProj I C q) →
        IsMinimalGeodesicFromTo I γ₂ q (metricProj I C q) → EqOn γ₁ γ₂ (Icc 0 1)) := by
  have hsp := metricProj_spec hC_closed hC_loc hC_ne hq
  exact ⟨⟨metricProj I C q, ⟨hsp.1, hsp.2.1⟩, fun p hp ↦ hsp.2.2.1 p hp.1 hp.2.le⟩,
    hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2⟩

end MetricProjection

/-! ### 2. Concrete witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- On `EuclideanSpace ℝ (Fin 2)`, the disconnected two-point set `C = {0, (4, 0)}` is closed and
locally geodesically convex (though not weakly geodesically convex), so `metricProjDomain` is an
open neighborhood of `C` on which `metricProj` fixes both `0` and `(4, 0)`. -/
theorem metricProj_twoPoint_euclidean2_witness :
    let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (4 : ℝ)
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {0, q}
    IsClosed C ∧
      IsLocallyGeodesicConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) C ∧
      ¬ IsWeaklyGeodesicConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) C ∧
      IsOpen (metricProjDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) C) ∧
      C ⊆ metricProjDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) C ∧
      metricProj 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) C 0 = 0 ∧
      metricProj 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) C q = q := by
  intro q C
  have hnorm_q : dist (0 : EuclideanSpace ℝ (Fin 2)) q = 4 := by
    rw [dist_zero_left]; dsimp [q]; rw [PiLp.norm_single]; norm_num
  have hC_closed : IsClosed C :=
    ((Set.finite_singleton q).insert (0 : EuclideanSpace ℝ (Fin 2))).isClosed
  have hC_loc : IsLocallyGeodesicConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) C := by
    intro p hp_cl
    have hp_mem : p ∈ C := by rwa [hC_closed.closure_eq] at hp_cl
    refine ⟨1, one_pos, by simp [convexityRadius_model_space], ?_⟩
    rw [isStronglyGeodesicConvex_iff_convex_model_space]
    rcases hp_mem with rfl | hpq
    · have hinter : C ∩ Metric.ball 0 1 = {0} := by
        ext z; simp only [C, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun ⟨hz, hzb⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, by simp [h]⟩⟩
        rcases hz with rfl | rfl
        · rfl
        · exfalso; rw [Metric.mem_ball, dist_comm, hnorm_q] at hzb; norm_num at hzb
      rw [hinter]; exact convex_singleton 0
    · have hpq' : p = q := hpq
      subst hpq'
      have hinter : C ∩ Metric.ball q 1 = {q} := by
        ext z; simp only [C, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun ⟨hz, hzb⟩ ↦ ?_, fun h ↦ ⟨Or.inr h, by simp [h]⟩⟩
        rcases hz with rfl | rfl
        · exfalso; rw [Metric.mem_ball, hnorm_q] at hzb; norm_num at hzb
        · rfl
      rw [hinter]; exact convex_singleton q
  have hnot_weak : ¬ IsWeaklyGeodesicConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) C := by
    rw [isWeaklyGeodesicConvex_iff_convex_model_space]
    intro hconv
    have hmid := hconv (Or.inl rfl) (Or.inr rfl)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_zero, zero_add] at hmid
    rcases hmid with h0 | hq'
    · have h1 : ‖(1 / 2 : ℝ) • q‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_zero_left, hnorm_q] at h1
      norm_num at h1
    · have hq'' : (1 / 2 : ℝ) • q = q := hq'
      have h1 : ‖(1 / 2 : ℝ) • q‖ = ‖q‖ := congrArg norm hq''
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_zero_left, hnorm_q] at h1
      norm_num at h1
  exact ⟨hC_closed, hC_loc, hnot_weak, isOpen_metricProjDomain C, subset_metricProjDomain,
    metricProj_of_mem (Or.inl rfl), metricProj_of_mem (Or.inr rfl)⟩

end Witnesses

end GeodesicConvex

end
