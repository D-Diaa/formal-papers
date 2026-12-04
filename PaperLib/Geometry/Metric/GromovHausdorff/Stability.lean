module

public import PaperLib.Geometry.Metric.GromovHausdorff.Correspondence
public import TauCeti.Topology.MetricSpace.CBBZero

import PaperLib.Geometry.Metric.ComparisonAngle.CBBZero
import TauCeti.Topology.EMetricSpace.Ascoli
import TauCeti.Topology.MetricSpace.Length.Lipschitz

/-!
# Curvature-Bound Stability under Pointed Gromov–Hausdorff Limits and Witnesses

This module proves the stability of geodesic, $\mathrm{CAT}(0)$, and $\mathrm{CBB}(0)$
structures under proper pointed Gromov–Hausdorff limits, together with explicit nontrivial
positive and negative separation witnesses:

- Stability of geodesic spaces from length spaces
  (`GromovHausdorff.TendstoPointedGH.isGeodesicSpace_of_isLengthSpace`).
- Stability of $\mathrm{CAT}(0)$ spaces (`GromovHausdorff.TendstoPointedGH.isCATZeroSpace`) via
  the Bruhat–Tits midpoint inequality.
- Stability of $\mathrm{CBB}(0)$ spaces (`GromovHausdorff.TendstoPointedGH.isCBBZeroSpace`) via
  the four-point comparison-angle characterization.
- Explicit nontrivial positive and negative witnesses on $[0, 1]$, $[0, 2]$, $\mathbb{R}$, and
  discrete two-point spaces.

## Main declarations

- `GromovHausdorff.TendstoPointedGH.isGeodesicSpace_of_isLengthSpace`,
  `GromovHausdorff.TendstoPointedGH.isCATZeroSpace`,
  `GromovHausdorff.TendstoPointedGH.isCBBZeroSpace`: stability of geodesic, $\mathrm{CAT}(0)$, and
  $\mathrm{CBB}(0)$ structures under proper pointed Gromov–Hausdorff limits.
- `GromovHausdorff.correspondenceDistortion_diagonal_Icc`,
  `GromovHausdorff.correspondenceDistortion_univ_Icc`,
  `GromovHausdorff.correspondenceDistortion_univ_Icc_one_two`,
  `GromovHausdorff.not_isMetricCorrespondence_empty_Icc`,
  `GromovHausdorff.not_tendstoPointedGH_punit_real`,
  `GromovHausdorff.not_tendstoPointedGH_bool_real`: nontrivial positive and negative witnesses.
-/

public section

open Filter Metric Set
open scoped Topology unitInterval

namespace GromovHausdorff

/-! ### Curvature-Bound Stability under Proper Pointed Gromov–Hausdorff Limits -/

section Stability

private lemma edist_nhds_liminf_le {Z : Type*} [PseudoEMetricSpace Z]
    ⦃v w : ℕ → Z⦄ ⦃y z : Z⦄ (hv : Tendsto v atTop (𝓝 y)) (hw : Tendsto w atTop (𝓝 z)) :
    edist y z ≤ liminf (fun n ↦ edist (v n) (w n)) atTop := by
  rw [(hv.edist hw).liminf_eq]

/-- Stability of geodesic spaces: if a sequence of pointed length spaces $(X_n, p_n)$ converges in
the pointed Gromov–Hausdorff sense to a proper pointed metric space $(Y, q)$, then $Y$ is a
geodesic space. -/
theorem TendstoPointedGH.isGeodesicSpace_of_isLengthSpace.{u}
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, TauCeti.IsLengthSpace (X n)]
    {p : ∀ n, X n} {Y : Type*} [MetricSpace Y] [ProperSpace Y] {q : Y}
    (h : TendstoPointedGH X p q) : TauCeti.IsGeodesicSpace Y where
  exists_isGeodesicSegment x y := by
    set B := max (dist q x) (dist q y)
    set R := B + dist x y + 7
    have hB : 0 ≤ B := le_trans dist_nonneg (le_max_left _ _)
    have hR : 0 < R := by linarith [dist_nonneg (x := x) (y := y)]
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
    have hδ_le : ∀ k, δ k ≤ 1 := fun k ↦ div_le_one_of_le₀ (by linarith) (by positivity)
    have hδ_zero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose nk hfk using fun k ↦ (tendstoPointedGH_iff.1 h R hR (δ k) (hδ_pos k)).exists
    choose fk hfk_spec using hfk
    have hfk_u := fun k ↦ isPointedGHApprox_iff.1 (hfk_spec k)
    have hRB : B + 1 ≤ R := by linarith [dist_nonneg (x := x) (y := y)]
    choose xk hxk_mem hxk_dist hxk_rad using fun k ↦
      (hfk_spec k).exists_lift_of_dist_le (hδ_le k) (le_max_left (dist q x) (dist q y)) hRB
    choose yk hyk_mem hyk_dist _ using fun k ↦
      (hfk_spec k).exists_lift_of_dist_le (hδ_le k) (le_max_right (dist q x) (dist q y)) hRB
    have hdxy_k : ∀ k, dist (xk k) (yk k) < dist x y + 3 * δ k := fun k ↦ by
      have hd := (hfk_u k).2.1 (xk k) (hxk_mem k) (yk k) (hyk_mem k)
      have htri := dist_triangle4 (fk k (xk k)) x y (fk k (yk k))
      rw [dist_comm y (fk k (yk k))] at htri
      linarith [(abs_lt.1 hd).1, hxk_dist k, hyk_dist k]
    choose γk hγk0 hγk1 hγk_lip using fun k ↦
      TauCeti.IsLengthSpace.exists_lipschitz_path (x := xk k) (y := yk k)
        (lt_add_of_pos_right _ (hδ_pos k))
    have hγk_in_R : ∀ k (t : I), γk k t ∈ closedBall (p (nk k)) R := fun k t ↦ by
      have hlip := (hγk_lip k).dist_le_mul t 0
      rw [hγk0 k, Real.coe_toNNReal _ (by positivity)] at hlip
      have ht_le : dist t (0 : I) ≤ 1 := by
        change |(t : ℝ) - 0| ≤ 1; rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
      have hd0 := hlip.trans (mul_le_of_le_one_right (by positivity) ht_le)
      refine mem_closedBall.2 ?_
      dsimp only [R]
      linarith [dist_triangle (γk k t) (xk k) (p (nk k)), hxk_rad k, hdxy_k k, hδ_le k]
    let vk : ℕ → I → Y := fun k t ↦ fk k (γk k t)
    have hvk_in : ∀ k t, vk k t ∈ closedBall q (R + 1) := fun k t ↦ by
      have hd := (hfk_u k).2.1 (γk k t) (hγk_in_R k t) (p (nk k)) (mem_closedBall_self hR.le)
      rw [(hfk_u k).1] at hd
      refine mem_closedBall.2 ?_
      linarith [(abs_lt.1 hd).2, mem_closedBall.1 (hγk_in_R k t), hδ_le k]
    have hlimsup : ∀ s t : I,
        limsup (fun k ↦ edist (vk k s) (vk k t)) atTop ≤
          ENNReal.ofReal (dist s t * dist x y) := fun s t ↦ by
      have hreal : Tendsto (fun k ↦ dist s t * (dist x y + 4 * δ k) + δ k)
          atTop (𝓝 (dist s t * dist x y)) := by
        simpa using
          (tendsto_const_nhds.mul (tendsto_const_nhds.add (hδ_zero.const_mul 4))).add hδ_zero
      have hbound := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun _ ↦ rfl
      rw [← hbound.limsup_eq]
      refine limsup_le_limsup (Eventually.of_forall fun k ↦ ?_)
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have hd := (hfk_u k).2.1 (γk k s) (hγk_in_R k s) (γk k t) (hγk_in_R k t)
      have hlip := (hγk_lip k).dist_le_mul s t
      rw [Real.coe_toNNReal _ (by positivity)] at hlip
      have hmul : (dist (xk k) (yk k) + δ k) * dist s t ≤ dist s t * (dist x y + 4 * δ k) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [hdxy_k k]) dist_nonneg
      linarith [(abs_lt.1 hd).2]
    obtain ⟨ψ, hψ, u, hu_lim, hu_le⟩ :=
      TauCeti.tendsto_subseq_of_limsup_edist_le (T := I) (X := Y) (l := 𝓝)
        edist_nhds_liminf_le (K := fun _ ↦ closedBall q (R + 1)) hvk_in
        (fun _ w hw ↦ by
          obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_closedBall q (R + 1)).tendsto_subseq hw
          exact ⟨z, φ, hφ, hz⟩)
        (ω := fun s t ↦ ENNReal.ofReal (dist s t * dist x y)) hlimsup
        (fun t ↦ by
          have hcont : Continuous (fun s : I ↦ ENNReal.ofReal (dist t s * dist x y)) :=
            ENNReal.continuous_ofReal.comp
              ((continuous_const.dist continuous_id).mul continuous_const)
          simpa only [dist_self, zero_mul, ENNReal.ofReal_zero] using hcont.tendsto t)
    have hu_end : ∀ (t : I) (w : Y) (wk : ∀ k, X (nk k)),
        (∀ k, γk k t = wk k) → (∀ k, dist (fk k (wk k)) w < δ k) → u t = w :=
      fun t w wk hγt hwd ↦ tendsto_nhds_unique (hu_lim t) <| Metric.tendsto_nhds.2 fun ε hε ↦ by
        filter_upwards [(hδ_zero.comp hψ.tendsto_atTop).eventually (gt_mem_nhds hε)] with n hn
        simpa only [vk, hγt] using (hwd (ψ n)).trans hn
    refine ⟨fun t ↦ u (projIcc 0 1 zero_le_one t),
      TauCeti.isGeodesicSegment_of_dist_le
        (by simpa using hu_end 0 x xk hγk0 hxk_dist)
        (by simpa using hu_end 1 y yk hγk1 hyk_dist) fun s hs t ht hst ↦ ?_⟩
    have hle := hu_le ⟨s, hs⟩ ⟨t, ht⟩
    rw [edist_dist] at hle
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg dist_nonneg dist_nonneg)).1 hle
    have hdist_st : dist (⟨s, hs⟩ : I) ⟨t, ht⟩ = t - s := by
      change |s - t| = t - s; rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
    simpa only [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht, hdist_st] using hreal

/-- Stability of $\mathrm{CAT}(0)$ spaces under proper pointed Gromov–Hausdorff limits: if every
$(X_n, d_n)$ is $\mathrm{CAT}(0)$ and $(X_n, p_n)$ converges in the pointed Gromov–Hausdorff sense
to a proper pointed metric space $(Y, q)$, then $Y$ is $\mathrm{CAT}(0)$. -/
theorem TendstoPointedGH.isCATZeroSpace.{u}
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, TauCeti.IsCATZeroSpace (X n)]
    {p : ∀ n, X n} {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {q : Y} (h : TendstoPointedGH X p q) : TauCeti.IsCATZeroSpace Y where
  toIsGeodesicSpace := h.isGeodesicSpace_of_isLengthSpace
  dist_sq_le_of_dist_eq_half {x y m} hxm hmy z := by
    let B : ℝ := max (max (dist q x) (dist q y)) (max (dist q z) (dist q m))
    let R : ℝ := B + dist x y + 5
    have hB : 0 ≤ B := le_trans dist_nonneg ((le_max_left _ _).trans (le_max_left _ _))
    have hR_pos : 0 < R := by dsimp only [R]; linarith [dist_nonneg (x := x) (y := y)]
    have hRB : B + 1 ≤ R := by dsimp only [R]; linarith [dist_nonneg (x := x) (y := y)]
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
    have hδ_le : ∀ k, δ k ≤ 1 := fun k ↦ div_le_one_of_le₀ (by linarith) (by positivity)
    have hδ_zero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose nk hfk using fun k ↦ (tendstoPointedGH_iff.1 h R hR_pos (δ k) (hδ_pos k)).exists
    choose fk hfk_spec using hfk
    have hfk_u := fun k ↦ isPointedGHApprox_iff.1 (hfk_spec k)
    choose xk hxk_mem hxk_d hxk_rad using fun k ↦
      (hfk_spec k).exists_lift_of_dist_le (hδ_le k) ((le_max_left _ _).trans (le_max_left _ _)) hRB
    choose yk hyk_mem hyk_d _ using fun k ↦ (hfk_spec k).exists_lift_of_dist_le (hδ_le k)
      ((le_max_right _ _).trans (le_max_left _ _)) hRB
    choose zk hzk_mem hzk_d _ using fun k ↦ (hfk_spec k).exists_lift_of_dist_le (hδ_le k)
      ((le_max_left _ _).trans (le_max_right _ _)) hRB
    choose mk_lift hmk_lift_mem hmk_lift_d _ using fun k ↦ (hfk_spec k).exists_lift_of_dist_le
      (hδ_le k) ((le_max_right _ _).trans (le_max_right _ _)) hRB
    choose γk hγk using fun k ↦ TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (xk k) (yk k)
    let midk : ∀ k, X (nk k) := fun k ↦ γk k (1 / 2 : ℝ)
    have hhalf_I : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmidk_x : ∀ k, dist (xk k) (midk k) = dist (xk k) (yk k) / 2 := fun k ↦ by
      linarith [(hγk k).dist_source_apply hhalf_I]
    have hmidk_y : ∀ k, dist (midk k) (yk k) = dist (xk k) (yk k) / 2 := fun k ↦ by
      linarith [(hγk k).dist_apply_target hhalf_I]
    have hdxy_lim : Tendsto (fun k ↦ dist (xk k) (yk k)) atTop (𝓝 (dist x y)) :=
      tendsto_dist_of_isPointedGHApprox hfk_spec hδ_zero
        (Eventually.of_forall fun k ↦ ⟨hxk_mem k, hxk_d k⟩)
        (Eventually.of_forall fun k ↦ ⟨hyk_mem k, hyk_d k⟩)
    have hmidk_in_R : ∀ k, midk k ∈ closedBall (p (nk k)) R := fun k ↦ by
      have hd := (hfk_u k).2.1 (xk k) (hxk_mem k) (yk k) (hyk_mem k)
      have htri_xy := dist_triangle4 (fk k (xk k)) x y (fk k (yk k))
      rw [dist_comm y (fk k (yk k))] at htri_xy
      have htri := dist_triangle (midk k) (xk k) (p (nk k))
      rw [dist_comm (midk k) (xk k), hmidk_x k] at htri
      refine mem_closedBall.2 ?_
      dsimp only [R]
      linarith [(abs_lt.1 hd).1, hxk_d k, hyk_d k, hxk_rad k, hδ_le k,
        dist_nonneg (x := xk k) (y := yk k)]
    have hfmid_in : ∀ k, fk k (midk k) ∈ closedBall q (R + 1) := fun k ↦ by
      have hd := (hfk_u k).2.1 (midk k) (hmidk_in_R k) (p (nk k)) (mem_closedBall_self hR_pos.le)
      rw [(hfk_u k).1] at hd
      refine mem_closedBall.2 ?_
      linarith [(abs_lt.1 hd).2, mem_closedBall.1 (hmidk_in_R k), hδ_le k]
    obtain ⟨m', -, φ, hφ, hm'_lim⟩ := (isCompact_closedBall q (R + 1)).tendsto_subseq hfmid_in
    have hcn_limit : ∀ (w : Y) (wk : ∀ k, X (nk k)),
        (∀ k, wk k ∈ closedBall (p (nk k)) R) → (∀ k, dist (fk k (wk k)) w < δ k) →
        dist w m' ^ 2 ≤ (dist w x ^ 2 + dist w y ^ 2) / 2 - dist x y ^ 2 / 4 := by
      intro w wk hwk_mem hwk_d
      have hfwk_lim : Tendsto (fun k ↦ fk k (wk k)) atTop (𝓝 w) := Metric.tendsto_nhds.2 fun ε hε ↦
        by filter_upwards [hδ_zero.eventually (gt_mem_nhds hε)] with k hk; exact (hwk_d k).trans hk
      have hdw_x := tendsto_dist_of_isPointedGHApprox hfk_spec hδ_zero
        (Eventually.of_forall fun k ↦ ⟨hwk_mem k, hwk_d k⟩)
        (Eventually.of_forall fun k ↦ ⟨hxk_mem k, hxk_d k⟩)
      have hdw_y := tendsto_dist_of_isPointedGHApprox hfk_spec hδ_zero
        (Eventually.of_forall fun k ↦ ⟨hwk_mem k, hwk_d k⟩)
        (Eventually.of_forall fun k ↦ ⟨hyk_mem k, hyk_d k⟩)
      have hdw_mid : Tendsto (fun j ↦ dist (wk (φ j)) (midk (φ j))) atTop (𝓝 (dist w m')) := by
        have hf_lim : Tendsto (fun j ↦ dist (fk (φ j) (wk (φ j))) (fk (φ j) (midk (φ j))))
            atTop (𝓝 (dist w m')) :=
          (hfwk_lim.comp hφ.tendsto_atTop).dist hm'_lim
        rw [Metric.tendsto_nhds] at hf_lim ⊢
        intro ε hε
        filter_upwards [hf_lim (ε / 2) (half_pos hε),
          (hδ_zero.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hε))] with j hj hδj
        change δ (φ j) < ε / 2 at hδj
        have hd := abs_lt.1 ((hfk_u (φ j)).2.1 (wk (φ j)) (hwk_mem (φ j))
          (midk (φ j)) (hmidk_in_R (φ j)))
        rw [Real.dist_eq, abs_lt] at hj ⊢
        exact ⟨by linarith, by linarith⟩
      exact le_of_tendsto_of_tendsto (hdw_mid.pow 2)
        (((((hdw_x.comp hφ.tendsto_atTop).pow 2).add
          ((hdw_y.comp hφ.tendsto_atTop).pow 2)).div_const 2).sub
          (((hdxy_lim.comp hφ.tendsto_atTop).pow 2).div_const 4))
        (Eventually.of_forall fun j ↦ TauCeti.IsCATZeroSpace.dist_sq_le_of_dist_eq_half
          (hmidk_x (φ j)) (hmidk_y (φ j)) (wk (φ j)))
    have hm_eq : m' = m := by
      have h_m := hcn_limit m mk_lift hmk_lift_mem hmk_lift_d
      rw [dist_comm m x, hxm, hmy] at h_m
      exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
        (le_antisymm (by linarith) (sq_nonneg _)))).symm
    exact hm_eq ▸ hcn_limit z zk hzk_mem hzk_d

private lemma eq_comparisonAngle_euclidean {Z : Type*} [PseudoMetricSpace Z] (m u v : Z) :
    Metric.comparisonAngle m u v =
      Metric.comparisonAngle (0 : EuclideanSpace ℝ (Fin 2))
        !₂[dist m u, 0]
        !₂[dist m v * Metric.comparisonCos m u v,
          dist m v * Real.sqrt (1 - Metric.comparisonCos m u v ^ 2)] := by
  set c := Metric.comparisonCos m u v
  set s := Real.sqrt (1 - c ^ 2)
  set p1 : EuclideanSpace ℝ (Fin 2) := !₂[dist m u, 0]
  set p2 : EuclideanSpace ℝ (Fin 2) := !₂[dist m v * c, dist m v * s]
  have hs_sq : s ^ 2 = 1 - c ^ 2 :=
    Real.sq_sqrt (by nlinarith [Metric.neg_one_le_comparisonCos m u v,
      Metric.comparisonCos_le_one m u v])
  have hd01 : dist (0 : EuclideanSpace ℝ (Fin 2)) p1 = dist m u := by
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    simp [p1, Fin.sum_univ_two, Real.sqrt_sq dist_nonneg]
  have hd02 : dist (0 : EuclideanSpace ℝ (Fin 2)) p2 = dist m v := by
    rw [dist_zero_left, EuclideanSpace.norm_eq]
    have hsum : (dist m v * c) ^ 2 + (dist m v * s) ^ 2 = dist m v ^ 2 := by
      calc (dist m v * c) ^ 2 + (dist m v * s) ^ 2 = dist m v ^ 2 * (c ^ 2 + s ^ 2) := by ring
        _ = dist m v ^ 2 := by rw [hs_sq]; ring
    simp [p2, Fin.sum_univ_two, hsum, Real.sqrt_sq dist_nonneg]
  have hd12 : dist p1 p2 ^ 2 = dist u v ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [p1, p2, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have hlaw := Metric.cos_comparisonAngle m u v ▸ Metric.dist_sq_eq_of_comparisonAngle m u v
    calc (dist m u - dist m v * c) ^ 2 + (0 - dist m v * s) ^ 2
        = dist m u ^ 2 + dist m v ^ 2 * (c ^ 2 + s ^ 2) - 2 * dist m u * dist m v * c := by ring
      _ = dist m u ^ 2 + dist m v ^ 2 - 2 * dist m u * dist m v * c := by rw [hs_sq]; ring
      _ = dist u v ^ 2 := hlaw.symm
  rw [Metric.comparisonAngle_def, Metric.comparisonAngle_def, Metric.comparisonCos_def,
    Metric.comparisonCos_def, hd01, hd02, hd12]

private lemma tendsto_comparisonAngle_of_tendsto_dist.{u}
    {X : ℕ → Type u} [∀ k, PseudoMetricSpace (X k)] {Y : Type*} [MetricSpace Y]
    {mk_pt uk vk : ∀ k, X k} {m u v : Y} (hu : u ≠ m) (hv : v ≠ m)
    (hmu : Tendsto (fun k ↦ dist (mk_pt k) (uk k)) atTop (𝓝 (dist m u)))
    (hmv : Tendsto (fun k ↦ dist (mk_pt k) (vk k)) atTop (𝓝 (dist m v)))
    (huv : Tendsto (fun k ↦ dist (uk k) (vk k)) atTop (𝓝 (dist u v))) :
    Tendsto (fun k ↦ Metric.comparisonAngle (mk_pt k) (uk k) (vk k))
      atTop (𝓝 (Metric.comparisonAngle m u v)) := by
  have hmu_pos : 0 < dist m u := dist_pos.2 hu.symm
  have hmv_pos : 0 < dist m v := dist_pos.2 hv.symm
  have hcos : Tendsto (fun k ↦ Metric.comparisonCos (mk_pt k) (uk k) (vk k))
      atTop (𝓝 (Metric.comparisonCos m u v)) := by
    simp only [Metric.comparisonCos_def]
    exact (((hmu.pow 2).add (hmv.pow 2)).sub (huv.pow 2)).div
      ((tendsto_const_nhds.mul hmu).mul hmv) (by positivity)
  let pair2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun a b ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]
  have hpair2_cont : Continuous fun p : ℝ × ℝ ↦ pair2 p.1 p.2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
  let q1_lim : EuclideanSpace ℝ (Fin 2) := !₂[dist m u, 0]
  let q2_lim : EuclideanSpace ℝ (Fin 2) :=
    !₂[dist m v * Metric.comparisonCos m u v,
      dist m v * Real.sqrt (1 - Metric.comparisonCos m u v ^ 2)]
  have hq1_ne : q1_lim ≠ 0 := fun h ↦ hmu_pos.ne' <| by
    have hd : dist (0 : EuclideanSpace ℝ (Fin 2)) q1_lim = dist m u := by
      rw [dist_zero_left, EuclideanSpace.norm_eq]
      simp [q1_lim, Fin.sum_univ_two, Real.sqrt_sq dist_nonneg]
    simpa [h] using hd.symm
  have hq2_ne : q2_lim ≠ 0 := fun h ↦ hmv_pos.ne' <| by
    have hs := Real.sq_sqrt (by nlinarith [Metric.neg_one_le_comparisonCos m u v,
      Metric.comparisonCos_le_one m u v] : 0 ≤ 1 - Metric.comparisonCos m u v ^ 2)
    have hsum : (dist m v * Metric.comparisonCos m u v) ^ 2 +
        (dist m v * Real.sqrt (1 - Metric.comparisonCos m u v ^ 2)) ^ 2 = dist m v ^ 2 := by
      calc _ = dist m v ^ 2 * (Metric.comparisonCos m u v ^ 2 +
          Real.sqrt (1 - Metric.comparisonCos m u v ^ 2) ^ 2) := by ring
        _ = dist m v ^ 2 := by rw [hs]; ring
    have hd : dist (0 : EuclideanSpace ℝ (Fin 2)) q2_lim = dist m v := by
      rw [dist_zero_left, EuclideanSpace.norm_eq]
      simp [q2_lim, Fin.sum_univ_two, hsum, Real.sqrt_sq dist_nonneg]
    simpa [h] using hd.symm
  have hq1_lim : Tendsto (fun k ↦ (!₂[dist (mk_pt k) (uk k), 0] : EuclideanSpace ℝ (Fin 2)))
      atTop (𝓝 q1_lim) :=
    (hpair2_cont.tendsto _).comp (hmu.prodMk_nhds tendsto_const_nhds)
  have hq2_lim : Tendsto
      (fun k ↦ (!₂[dist (mk_pt k) (vk k) * Metric.comparisonCos (mk_pt k) (uk k) (vk k),
        dist (mk_pt k) (vk k) *
          Real.sqrt (1 - Metric.comparisonCos (mk_pt k) (uk k) (vk k) ^ 2)] :
        EuclideanSpace ℝ (Fin 2))) atTop (𝓝 q2_lim) :=
    (hpair2_cont.tendsto _).comp ((hmv.mul hcos).prodMk_nhds
      (hmv.mul ((Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (hcos.pow 2))).congr fun _ ↦ rfl)))
  have hcont := (Metric.continuousAt_comparisonAngle hq1_ne hq2_ne).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (hq1_lim.prodMk_nhds hq2_lim))
  rw [eq_comparisonAngle_euclidean m u v]
  exact hcont.congr fun k ↦ (eq_comparisonAngle_euclidean (mk_pt k) (uk k) (vk k)).symm

/-- Stability of $\mathrm{CBB}(0)$ spaces under proper pointed Gromov–Hausdorff limits: if every
$(X_n, d_n)$ is $\mathrm{CBB}(0)$ and $(X_n, p_n)$ converges in the pointed Gromov–Hausdorff sense
to a proper pointed metric space $(Y, q)$, then $Y$ is $\mathrm{CBB}(0)$. -/
theorem TendstoPointedGH.isCBBZeroSpace.{u}
    {X : ℕ → Type u} [∀ n, MetricSpace (X n)] [∀ n, TauCeti.IsCBBZeroSpace (X n)]
    {p : ∀ n, X n} {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {q : Y} (h : TendstoPointedGH X p q) : TauCeti.IsCBBZeroSpace Y := by
  have : TauCeti.IsGeodesicSpace Y := h.isGeodesicSpace_of_isLengthSpace
  rw [TauCeti.isCBBZeroSpace_iff_comparisonAngle_sum_le]
  intro m x y z hx hy hz
  let B : ℝ := max (max (dist q m) (dist q x)) (max (dist q y) (dist q z))
  let R : ℝ := B + 3
  have hB_nn : 0 ≤ B := le_trans dist_nonneg ((le_max_left _ _).trans (le_max_left _ _))
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hRB : B + 1 ≤ R := by dsimp only [R]; linarith
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hδ_le : ∀ k, δ k ≤ 1 := fun k ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  have hδ_zero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose nk hfk using fun k ↦ (tendstoPointedGH_iff.1 h R hR_pos (δ k) (hδ_pos k)).exists
  choose fk hfk_spec using hfk
  choose mk_pt hmk_mem hmk_d _ using fun k ↦
    (hfk_spec k).exists_lift_of_dist_le (hδ_le k) ((le_max_left _ _).trans (le_max_left _ _)) hRB
  choose xk hxk_mem hxk_d _ using fun k ↦
    (hfk_spec k).exists_lift_of_dist_le (hδ_le k) ((le_max_right _ _).trans (le_max_left _ _)) hRB
  choose yk hyk_mem hyk_d _ using fun k ↦
    (hfk_spec k).exists_lift_of_dist_le (hδ_le k) ((le_max_left _ _).trans (le_max_right _ _)) hRB
  choose zk hzk_mem hzk_d _ using fun k ↦
    (hfk_spec k).exists_lift_of_dist_le (hδ_le k) ((le_max_right _ _).trans (le_max_right _ _)) hRB
  have hm_ev : ∀ᶠ k in atTop, mk_pt k ∈ closedBall (p (nk k)) R ∧ dist (fk k (mk_pt k)) m < δ k :=
    Eventually.of_forall fun k ↦ ⟨hmk_mem k, hmk_d k⟩
  have hx_ev : ∀ᶠ k in atTop, xk k ∈ closedBall (p (nk k)) R ∧ dist (fk k (xk k)) x < δ k :=
    Eventually.of_forall fun k ↦ ⟨hxk_mem k, hxk_d k⟩
  have hy_ev : ∀ᶠ k in atTop, yk k ∈ closedBall (p (nk k)) R ∧ dist (fk k (yk k)) y < δ k :=
    Eventually.of_forall fun k ↦ ⟨hyk_mem k, hyk_d k⟩
  have hz_ev : ∀ᶠ k in atTop, zk k ∈ closedBall (p (nk k)) R ∧ dist (fk k (zk k)) z < δ k :=
    Eventually.of_forall fun k ↦ ⟨hzk_mem k, hzk_d k⟩
  have hd_mx := tendsto_dist_of_isPointedGHApprox hfk_spec hδ_zero hm_ev hx_ev
  have hd_my := tendsto_dist_of_isPointedGHApprox hfk_spec hδ_zero hm_ev hy_ev
  have hd_mz := tendsto_dist_of_isPointedGHApprox hfk_spec hδ_zero hm_ev hz_ev
  have hlim1 := tendsto_comparisonAngle_of_tendsto_dist hx hy hd_mx hd_my
    (tendsto_dist_of_isPointedGHApprox hfk_spec hδ_zero hx_ev hy_ev)
  have hlim2 := tendsto_comparisonAngle_of_tendsto_dist hy hz hd_my hd_mz
    (tendsto_dist_of_isPointedGHApprox hfk_spec hδ_zero hy_ev hz_ev)
  have hlim3 := tendsto_comparisonAngle_of_tendsto_dist hz hx hd_mz hd_mx
    (tendsto_dist_of_isPointedGHApprox hfk_spec hδ_zero hz_ev hx_ev)
  have hev_ne : ∀ {u : Y} (hu : u ≠ m) {uk : ∀ k, X (nk k)},
      Tendsto (fun k ↦ dist (mk_pt k) (uk k)) atTop (𝓝 (dist m u)) →
      ∀ᶠ k in atTop, uk k ≠ mk_pt k := by
    intro u hu uk hd
    filter_upwards [hd.eventually (lt_mem_nhds (dist_pos.2 hu.symm))] with k hk heq
    rw [heq, dist_self] at hk
    exact lt_irrefl 0 hk
  refine le_of_tendsto ((hlim1.add hlim2).add hlim3) ?_
  filter_upwards [hev_ne hx hd_mx, hev_ne hy hd_my, hev_ne hz hd_mz] with k hxk_ne hyk_ne hzk_ne
  exact (TauCeti.isCBBZeroSpace_iff_comparisonAngle_sum_le.1 inferInstance)
    (mk_pt k) (xk k) (yk k) (zk k) hxk_ne hyk_ne hzk_ne

end Stability

/-! ### Nontriviality and Separation Witnesses -/

section Witnesses

/-- On $[0, 1]$, the diagonal metric correspondence has zero distortion. -/
theorem correspondenceDistortion_diagonal_Icc :
    IsMetricCorrespondence {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 | p.1 = p.2} ∧
      correspondenceDistortion {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 | p.1 = p.2} = 0 := by
  refine ⟨isMetricCorrespondence_graph_of_surjective Function.surjective_id, ?_⟩
  have hed : correspondenceEDistortion {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 | p.1 = p.2} = 0 := by
    rw [correspondenceEDistortion_def]
    refine le_antisymm (iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_) bot_le
    have hp' : p.1 = p.2 := hp
    have hq' : q.1 = q.2 := hq
    simp [hp', hq']
  rw [correspondenceDistortion_def, hed, ENNReal.toReal_zero]

private lemma correspondenceDistortion_univ_Icc_of_le {b : ℝ} (hb : 1 ≤ b) :
    correspondenceDistortion (univ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) b)) = b := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hed : correspondenceEDistortion (univ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) b)) =
      ENNReal.ofReal b := by
    refine le_antisymm ?_ ?_
    · rw [correspondenceEDistortion_def]
      refine iSup₂_le fun p _ ↦ iSup₂_le fun q _ ↦ ?_
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      have hx : dist p.1 q.1 ≤ 1 := by
        change |(p.1 : ℝ) - q.1| ≤ 1
        exact abs_le.2 ⟨by linarith [p.1.2.1, q.1.2.2], by linarith [p.1.2.2, q.1.2.1]⟩
      have hy : dist p.2 q.2 ≤ b := by
        change |(p.2 : ℝ) - q.2| ≤ b
        exact abs_le.2 ⟨by linarith [p.2.2.1, q.2.2.2], by linarith [p.2.2.2, q.2.2.1]⟩
      exact abs_le.2 ⟨by linarith [dist_nonneg (x := p.1) (y := q.1)],
        by linarith [dist_nonneg (x := p.2) (y := q.2)]⟩
    · let p₀ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) b := (⟨0, le_rfl, zero_le_one⟩, ⟨0, le_rfl, hb0⟩)
      let q₀ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) b := (⟨0, le_rfl, zero_le_one⟩, ⟨b, hb0, le_rfl⟩)
      have hsub : edist (dist p₀.1 q₀.1) (dist p₀.2 q₀.2) ≤
          correspondenceEDistortion (univ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) b)) := by
        rw [correspondenceEDistortion_def]
        exact le_iSup₂_of_le p₀ (mem_univ _)
          (le_iSup₂ (f := fun q (_ : q ∈ (univ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) b))) ↦
            edist (dist p₀.1 q.1) (dist p₀.2 q.2)) q₀ (mem_univ _))
      have hd1 : dist p₀.1 q₀.1 = 0 := dist_self _
      have hd2 : dist p₀.2 q₀.2 = b := by
        change |(0 : ℝ) - b| = b; rw [zero_sub, abs_neg, abs_of_nonneg hb0]
      rwa [edist_dist, Real.dist_eq, hd1, hd2, zero_sub, abs_neg, abs_of_nonneg hb0] at hsub
  rw [correspondenceDistortion_def, hed, ENNReal.toReal_ofReal hb0]

/-- On $[0, 1] \times [0, 1]$, the full correspondence `Set.univ` has real distortion $1$. -/
theorem correspondenceDistortion_univ_Icc :
    correspondenceDistortion (univ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) = 1 := by
  exact correspondenceDistortion_univ_Icc_of_le le_rfl

/-- Between $[0, 1]$ and $[0, 2]$, the full correspondence `Set.univ` has real distortion $2$. -/
theorem correspondenceDistortion_univ_Icc_one_two :
    correspondenceDistortion (univ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 2)) = 2 := by
  exact correspondenceDistortion_univ_Icc_of_le one_le_two

/-- Negative witness on $[0, 1]$: the empty relation is not a metric correspondence. -/
theorem not_isMetricCorrespondence_empty_Icc :
    ¬ IsMetricCorrespondence (∅ : Set (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)) := by
  intro h
  obtain ⟨_, hy⟩ := (isMetricCorrespondence_iff.1 h).1 ⟨0, by norm_num⟩
  exact hy

/-- Negative witness: the constant one-point sequence `(PUnit, PUnit.unit)` does not converge in the
pointed Gromov–Hausdorff sense to $(\mathbb{R}, 0)$. -/
theorem not_tendstoPointedGH_punit_real :
    ¬ TendstoPointedGH (fun _ ↦ PUnit) (fun _ ↦ PUnit.unit) (0 : ℝ) := by
  intro h
  obtain ⟨_, f, hf⟩ := (tendstoPointedGH_iff.1 h 2 two_pos (1 / 2) (by norm_num)).exists
  obtain ⟨hf₀, -, hsurj⟩ := isPointedGHApprox_iff.1 hf
  obtain ⟨x, -, hx⟩ := hsurj 1 (by rw [mem_closedBall, Real.dist_eq]; norm_num)
  rw [Subsingleton.elim x PUnit.unit, hf₀, Real.dist_eq] at hx
  norm_num at hx

/-- Nontrivial negative witness: the constant two-point space $\{0, 1\} \subset \mathbb{R}$ does
not converge in the pointed Gromov–Hausdorff sense to $(\mathbb{R}, 0)$. -/
theorem not_tendstoPointedGH_bool_real :
    ¬ TendstoPointedGH (fun _ ↦ ({0, 1} : Set ℝ)) (fun _ ↦ ⟨0, Or.inl rfl⟩) (0 : ℝ) := by
  intro h
  obtain ⟨_, f, hf⟩ := (tendstoPointedGH_iff.1 h 2 two_pos (1 / 4) (by norm_num)).exists
  obtain ⟨hf₀, -, hsurj⟩ := isPointedGHApprox_iff.1 hf
  obtain ⟨x₁, -, hx₁⟩ := hsurj (1 / 2) (by rw [mem_closedBall, Real.dist_eq]; norm_num)
  obtain ⟨x₂, -, hx₂⟩ := hsurj (-1 / 2) (by rw [mem_closedBall, Real.dist_eq]; norm_num)
  rcases x₁.2 with h₁0 | h₁1
  · have hx₁_eq : x₁ = ⟨0, Or.inl rfl⟩ := Subtype.ext h₁0
    rw [hx₁_eq, hf₀, Real.dist_eq] at hx₁; norm_num at hx₁
  · rcases x₂.2 with h₂0 | h₂1
    · have hx₂_eq : x₂ = ⟨0, Or.inl rfl⟩ := Subtype.ext h₂0
      rw [hx₂_eq, hf₀, Real.dist_eq] at hx₂; norm_num at hx₂
    · have hx_eq : x₁ = x₂ := Subtype.ext (h₁1.trans (mem_singleton_iff.1 h₂1).symm)
      rw [hx_eq] at hx₁
      rw [Real.dist_eq] at hx₁ hx₂
      linarith [abs_lt.1 hx₁, abs_lt.1 hx₂]

end Witnesses

end GromovHausdorff

end
