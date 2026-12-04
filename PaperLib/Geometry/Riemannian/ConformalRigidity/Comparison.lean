/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ConformalRigidity.GreenBarrier
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import PaperLib.Geometry.Riemannian.AsymptoticVolume
import PaperLib.Geometry.Riemannian.DomainPoisson
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.Connected.Basic

/-!
# Ricci-Nonnegative Comparison Tools and Minerbe–Abresch–Gromoll Annular Path Length

This module re-exports the Ricci-nonnegative radial/perpendicular distance barriers and exterior
Green lower barrier from `PaperLib.Geometry.Riemannian.ConformalRigidity.GreenBarrier`, and
develops the Minerbe–Abresch–Gromoll annular geodesic-ball chain and oscillation theorem together
with concrete Euclidean and one-dimensional sharpness witnesses:

1. **Minerbe–Abresch–Gromoll annular geodesic-ball chain and oscillation bound**: under `Ric ≥ 0`
   and superlinear ball-volume ratio `Vol(B(o, t)) / Vol(B(o, s)) ≥ C_vol (t / s)^b` with `b > 1`,
   dyadic annuli around `o` lie in a single connected component of a slightly larger open annulus
   and are joined by uniformly bounded chains of geodesic segments, yielding the scale-invariant
   annular oscillation estimate `|f(y) - f(x)| ≤ L R M_grad`.
2. **Concrete Euclidean and one-dimensional sharpness witnesses**: instantiation on Euclidean annuli
   in `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`), and failure on `ℝ` where linear volume growth (`b = 1`)
   disconnects `{δ R ≤ |x| ≤ R}`.

## Main declarations

- Re-exported from `PaperLib.Geometry.Riemannian.ConformalRigidity.GreenBarrier`:
  `TauCeti.Manifold.exists_orthonormalBasis_dist_upper_curves_of_ricciNonneg`,
  `TauCeti.Manifold.cutoff_ball_max_mgradient_and_laplaceBeltrami_le`,
  `TauCeti.Manifold.exists_rpow_two_sub_finrank_le_of_laplaceBeltrami_neg`,
  `TauCeti.Manifold.exists_rpow_two_sub_finrank_le_talenti_euclideanSpace`.
- `TauCeti.Manifold.exists_annular_geodesic_chain_of_volume_growth`:
  uniformly bounded geodesic-segment chain across annuli under `Ric ≥ 0` and superlinear volume
  growth `b > 1`.
- `TauCeti.Manifold.abs_sub_le_of_norm_mgradient_le_on_annulus`:
  scale-invariant annular oscillation bound `|f y - f x| ≤ L * R * M_grad`.
- `TauCeti.Manifold.exists_annular_oscillation_bound_euclideanSpace`,
  `TauCeti.Manifold.not_annular_oscillation_bound_real`:
  concrete Euclidean positive witness (`2 ≤ n`) and `1`-dimensional sharpness witness (`b = 1`).
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module Set
  Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti
  Topology

namespace TauCeti.Manifold

/-! ### 1. Minerbe–Abresch–Gromoll Annular Geodesic-Ball Chain and Oscillation Bound -/

section AnnularPathLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private lemma modelBallVolume_zero_ratio {n : ℕ} (hn : 1 ≤ n) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    modelBallVolume n 0 R / modelBallVolume n 0 r = (R / r) ^ n := by
  have hω : unitSphereVolume n / (n : ℝ) ≠ 0 :=
    div_ne_zero (unitSphereVolume_pos hn).ne' (by exact_mod_cast (show n ≠ 0 by omega))
  rw [modelBallVolume_zero_eq hn (hr.le.trans hrR), modelBallVolume_zero_eq hn hr.le,
    mul_div_mul_left _ _ hω, div_pow]

end AnnularPathLength

section DistOnNoncompact

private lemma exists_dist_eq_of_noncompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] [NoncompactSpace M]
    (o : M) {r : ℝ} (hr : 0 ≤ r) :
    ∃ q : M, dist o q = r := by
  have _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  rcases hr.eq_or_lt with rfl | hr_pos
  · exact ⟨o, dist_self o⟩
  · have hnot_univ : Metric.closedBall o r ≠ univ := fun huniv ↦
      NoncompactSpace.noncompact_univ (huniv ▸ isCompact_closedBall o r)
    obtain ⟨y, hy⟩ := nonempty_compl.mpr hnot_univ
    have hy_gt : r < dist o y := by
      simpa only [mem_compl_iff, mem_closedBall, dist_comm, not_le] using hy
    have hexp_o : expDomain I M o = univ := expDomain_eq_univ_of_completeSpace (I := I) o
    obtain ⟨v, hv_exp, hv_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist (I := I) hexp_o y
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by linarith [hv_norm])
    let t₀ : ℝ := r / ‖v‖
    have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr (norm_nonneg v), (div_le_one (norm_pos_iff.mpr hv_ne)).mpr (by linarith)⟩
    refine ⟨riemannianExp I M o (t₀ • v), ?_⟩
    rw [dist_riemannianExp_smul_eq_norm (hv_exp.symm ▸ hv_norm.symm) ht₀, norm_smul,
      Real.norm_of_nonneg ht₀.1]
    dsimp only [t₀]
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne)]

end DistOnNoncompact

section AnnularPathLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma ball_volume_doubling_zero (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (TauCeti.riemannianVolume I M).real (Metric.ball x R) ≤
      (R / r) ^ (Module.finrank ℝ E) * (TauCeti.riemannianVolume I M).real (Metric.ball x r) := by
  have h := riemannianVolume_ball_doubling hdim (K := 0)
    (fun z w ↦ by simp only [mul_zero, zero_mul]; exact hRic z w) x hr hrR
  rwa [modelBallVolume_zero_ratio (by omega) hr hrR] at h

private lemma annular_radial_shortcut_measure_ineq {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    {o q z : M} {R δ : ℝ} (hR : 0 < R) (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 8)
    (hq : dist o q = 3 * R)
    (hz_le : dist o z ≤ R) (hz_ge : R / 2 ≤ dist o z)
    (hnot_conn : z ∉ connectedComponentIn
      (Metric.ball o (6 * R) \ Metric.closedBall o (2 * δ * R)) q) :
    (TauCeti.riemannianVolume I M).real (Metric.ball z (R / 4)) ≤
      (5 * (16 : ℝ) ^ (n - 1) / δ) *
        (TauCeti.riemannianVolume I M).real (Metric.ball o (4 * δ * R)) := by
  classical
  let _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  let U : Set M := Metric.ball o (6 * R) \ Metric.closedBall o (2 * δ * R)
  have hq_mem_U : q ∈ U := ⟨by rw [mem_ball, dist_comm, hq]; linarith,
    by rw [mem_closedBall, dist_comm, hq]; nlinarith⟩
  let Bz : Set M := Metric.ball z (R / 4)
  let B_bad : Set M := Metric.ball o (4 * δ * R)
  have hBz_sub : Bz ⊆ U := fun x hx ↦ by
    have hxz : dist x z < R / 4 := mem_ball.mp hx
    have hox_le : dist o x ≤ dist o z + dist x z := by
      simpa only [dist_comm x z] using dist_triangle o z x
    have hoz_le : dist o z ≤ dist o x + dist x z := dist_triangle o x z
    have h2δR : 2 * δ * R < R / 4 := by nlinarith
    have h1 : dist o x < 6 * R := by linarith
    have h2 : 2 * δ * R < dist o x := by linarith
    exact ⟨by rw [mem_ball, dist_comm]; exact h1,
      by rw [mem_closedBall, dist_comm]; exact not_le.mpr h2⟩
  have hBz_conn : IsPreconnected Bz := by
    have hsub : Bz ⊆ connectedComponentIn Bz z := fun x hx ↦ by
      obtain ⟨γ, hγ_geo, hγ0, hγ1, hγ_len, hγ_sub⟩ :=
        exists_isGeodesicCurveOn_Icc_pathELength_eq_edist
          (expDomain_eq_univ_of_completeSpace (I := I) z) x
      have hγ_sub_Bz : γ '' Icc (0 : ℝ) 1 ⊆ Bz := by
        rintro _ ⟨t, ht, rfl⟩
        have hdist_γ : dist z (γ t) ≤ dist z x := by
          have hed : edist (γ 0) (γ t) ≤ edist (γ 0) (γ 1) := by
            rw [← hγ_sub 0 (left_mem_Icc.mpr zero_le_one) t ht ht.1,
              ← hγ_sub 0 (left_mem_Icc.mpr zero_le_one) 1
                (right_mem_Icc.mpr zero_le_one) zero_le_one]
            exact pathELength_mono le_rfl ht.2
          rw [hγ0, hγ1, edist_dist, edist_dist] at hed
          exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed
        have hzx : dist z x < R / 4 := by simpa only [mem_ball, dist_comm] using mem_ball.mp hx
        rw [mem_ball, dist_comm]
        linarith
      have hconn_im := (convex_Icc (0 : ℝ) 1).isPreconnected.image γ hγ_geo.continuousOn
      have hz_Bz : z ∈ Bz := mem_ball_self (by positivity)
      have hsub_cc := hconn_im.subset_connectedComponentIn (x := z)
        ⟨0, left_mem_Icc.mpr zero_le_one, hγ0⟩ hγ_sub_Bz
      rw [← connectedComponentIn_eq (mem_connectedComponentIn hz_Bz)]
      exact hsub_cc ⟨1, right_mem_Icc.mpr zero_le_one, hγ1⟩
    have heq : Bz = connectedComponentIn Bz z :=
      Subset.antisymm hsub (connectedComponentIn_subset Bz z)
    rw [heq]
    exact isPreconnected_connectedComponentIn
  have hdisj : Disjoint (connectedComponentIn U q) Bz := by
    rw [Set.disjoint_left]
    intro w hw_comp hw_Bz
    have hz_in_comp : z ∈ connectedComponentIn U q := by
      have hsub := hBz_conn.subset_connectedComponentIn (x := w) hw_Bz hBz_sub
      rw [← connectedComponentIn_eq hw_comp] at hsub
      exact hsub (mem_ball_self (by positivity))
    exact hnot_conn hz_in_comp
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e := tangentEquivEuclidean (I := I) q
  let φ₁ : M → ℝ≥0∞ := Bz.indicator 1
  let φ₂ : M → ℝ≥0∞ := B_bad.indicator 1
  have hφ₁_meas : Measurable φ₁ := measurable_const.indicator isOpen_ball.measurableSet
  have hφ₂_meas : Measurable φ₂ := measurable_const.indicator isOpen_ball.measurableSet
  have hpol₁ := lintegral_riemannianVolume_eq_polar (I := I) (by omega) q hφ₁_meas
  have hpol₂ := lintegral_riemannianVolume_eq_polar (I := I) (by omega) q hφ₂_meas
  rw [lintegral_indicator_one isOpen_ball.measurableSet] at hpol₁ hpol₂
  have hslice_le : ∀ v : sphere (0 : F) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        (if ENNReal.ofReal r < cutTime I M q (e v.1)
         then ENNReal.ofReal (radialAreaDensity I M q (e v.1) r) *
           φ₁ (riemannianExp I M q (r • e v.1))
         else 0) ∂volume) ≤
      ENNReal.ofReal (5 * (16 : ℝ) ^ (n - 1) / δ) *
        (∫⁻ r in Ioi (0 : ℝ),
          (if ENNReal.ofReal r < cutTime I M q (e v.1)
           then ENNReal.ofReal (radialAreaDensity I M q (e v.1) r) *
             φ₂ (riemannianExp I M q (r • e v.1))
           else 0) ∂volume) := fun v ↦ by
    let u : TangentSpace I q := e v.1
    have hu_norm : ‖u‖ = 1 := by rw [e.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    let S₁ : Set ℝ := {r : ℝ | 0 < r ∧ ENNReal.ofReal r < cutTime I M q u ∧
      riemannianExp I M q (r • u) ∈ Bz}
    have hexp_cont : Continuous (riemannianExp I M q) := by
      rw [← continuousOn_univ, ← expDomain_eq_univ_of_completeSpace (I := I) q]
      exact (contMDiffOn_riemannianExp q).continuousOn
    have hcont_A : Continuous (fun r : ℝ ↦ radialAreaDensity I M q u r) := by
      have heq : (fun r : ℝ ↦ radialAreaDensity I M q u r) = fun r ↦
          r ^ (Module.finrank ℝ E - 1) * LinearMap.normDet
            (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) (e (r • v.1))).toLinearMap :=
        funext fun r ↦ by rw [radialAreaDensity_def, map_smul]
      rw [heq]
      exact (continuous_pow _).mul ((continuous_normDet_mfderiv_riemannianExp (I := I) q).comp
        (continuous_id.smul continuous_const))
    have hmeas_cut : MeasurableSet {r : ℝ | ENNReal.ofReal r < cutTime I M q u} :=
      (isOpen_lt ENNReal.continuous_ofReal continuous_const).measurableSet
    have hmeas_expr (φ : M → ℝ≥0∞) (hφ : Measurable φ) : Measurable (fun r : ℝ ↦
        if ENNReal.ofReal r < cutTime I M q u
        then ENNReal.ofReal (radialAreaDensity I M q u r) * φ (riemannianExp I M q (r • u))
        else 0) := by
      have hcont_exp : Continuous (fun r : ℝ ↦ riemannianExp I M q (r • u)) :=
        hexp_cont.comp (continuous_id.smul continuous_const)
      exact Measurable.ite hmeas_cut
        ((ENNReal.continuous_ofReal.measurable.comp hcont_A.measurable).mul
          (hφ.comp hcont_exp.measurable))
        measurable_const
    by_cases hS₁_ne : S₁.Nonempty
    · obtain ⟨r₁, hr₁_pos, hr₁_cut, hr₁_mem⟩ := hS₁_ne
      let x₁ := riemannianExp I M q (r₁ • u)
      have hdist_x₁ : dist q x₁ = r₁ :=
        dist_riemannianExp_eq_of_le_cutTime hu_norm hr₁_pos.le hr₁_cut.le
      have hdist_x₁_norm : dist q (riemannianExp I M q (r₁ • u)) = ‖r₁ • u‖ := by
        rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr₁_pos.le]
        exact hdist_x₁
      have hrx₁_tri : 3 * R - R - R / 4 < r₁ ∧ r₁ < 3 * R + R + R / 4 := by
        have h1 : dist o q ≤ dist o z + dist z x₁ + dist x₁ q := by
          linarith [dist_triangle o z x₁, dist_triangle o x₁ q, dist_triangle o q x₁,
            dist_comm x₁ q]
        have h2 : dist q x₁ ≤ dist q o + dist o z + dist z x₁ := by
          linarith [dist_triangle q o x₁, dist_triangle o z x₁]
        have hzx₁ : dist z x₁ < R / 4 := by
          simpa only [mem_ball, dist_comm] using mem_ball.mp hr₁_mem
        rw [dist_comm x₁ q] at h1
        rw [dist_comm q o] at h2
        rw [hdist_x₁, hq] at h1 h2
        exact ⟨by linarith, by linarith⟩
      have hexp_ge : ∃ t₀ ∈ Icc (0 : ℝ) r₁,
          riemannianExp I M q (t₀ • u) ∈ Metric.closedBall o (2 * δ * R) := by
        let α_path : ℝ → M := fun t ↦ riemannianExp I M q (t • u)
        have hα_cont : ContinuousOn α_path (Icc 0 r₁) :=
          (hexp_cont.comp (continuous_id.smul continuous_const)).continuousOn
        have hα_conn : IsPreconnected (α_path '' Icc 0 r₁) :=
          (convex_Icc (0 : ℝ) r₁).isPreconnected.image α_path hα_cont
        by_contra hmiss
        push Not at hmiss
        have hsub_U : α_path '' Icc 0 r₁ ⊆ U := by
          rintro _ ⟨t, ht, rfl⟩
          have hdist_t : dist q (α_path t) = t :=
            (dist_riemannianExp_smul_eq_norm_of_le hdist_x₁_norm ht.1 ht.2).trans
              (by rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg ht.1])
          have hot_lt : dist o (α_path t) < 6 * R := by
            have hot1 : dist o (α_path t) ≤ 3 * R + t := by
              have h1 : dist o (α_path t) ≤ dist o q + dist q (α_path t) := dist_triangle o q _
              rw [hq, hdist_t] at h1; exact h1
            have hot2 : dist o (α_path t) ≤ 5 / 4 * R + (r₁ - t) := by
              have h1 : dist o (α_path t) ≤ dist o x₁ + dist x₁ (α_path t) :=
                dist_triangle o x₁ _
              have hox₁ : dist o x₁ ≤ dist o z + dist z x₁ := dist_triangle o z x₁
              have hx₁t : dist (α_path t) (α_path r₁) = |t - r₁| * ‖u‖ :=
                dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hdist_x₁_norm
                  ht (right_mem_Icc.mpr hr₁_pos.le)
              rw [dist_comm x₁ (α_path t)] at h1
              dsimp only [α_path] at h1 hx₁t
              rw [hx₁t, hu_norm, mul_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at h1
              have hzx₁ : dist z x₁ < R / 4 := by
                simpa only [mem_ball, dist_comm] using mem_ball.mp hr₁_mem
              linarith
            linarith [hrx₁_tri.2]
          exact ⟨by rw [mem_ball, dist_comm]; exact hot_lt, hmiss t ht⟩
        have hcomp_mem : x₁ ∈ connectedComponentIn U q := by
          have hsub := hα_conn.subset_connectedComponentIn (x := q)
            ⟨0, left_mem_Icc.mpr hr₁_pos.le, by simp [α_path]⟩ hsub_U
          rw [← connectedComponentIn_eq (mem_connectedComponentIn hq_mem_U)]
          exact hsub ⟨r₁, right_mem_Icc.mpr hr₁_pos.le, rfl⟩
        exact (Set.disjoint_left.mp hdisj) hcomp_mem hr₁_mem
      obtain ⟨t₀, ht₀_mem, ht₀_cb⟩ := hexp_ge
      have hS₁_sub' : S₁ ⊆ Ioo (3 / 2 * R) (17 / 4 * R) := fun r ⟨hr_pos, hr_cut, hr_mem⟩ ↦ by
        have hdist_r : dist q (riemannianExp I M q (r • u)) = r :=
          dist_riemannianExp_eq_of_le_cutTime hu_norm hr_pos.le hr_cut.le
        have h1 : dist o q ≤ dist o z + dist z (riemannianExp I M q (r • u)) +
            dist (riemannianExp I M q (r • u)) q := by
          have htri1 := dist_triangle o z (riemannianExp I M q (r • u))
          have htri2 := dist_triangle o (riemannianExp I M q (r • u)) q
          linarith
        have h2 : dist q (riemannianExp I M q (r • u)) ≤ dist q o + dist o z +
            dist z (riemannianExp I M q (r • u)) := by
          linarith [dist_triangle q o (riemannianExp I M q (r • u)),
            dist_triangle o z (riemannianExp I M q (r • u))]
        have hzr : dist z (riemannianExp I M q (r • u)) < R / 4 := by
          simpa only [mem_ball, dist_comm] using mem_ball.mp hr_mem
        rw [dist_comm (riemannianExp I M q (r • u)) q] at h1
        rw [dist_comm q o] at h2
        rw [hdist_r, hq] at h1 h2
        exact ⟨by linarith, by linarith⟩
      let K_hit : Set ℝ := {t ∈ Icc (0 : ℝ) r₁ |
        riemannianExp I M q (t • u) ∈ Metric.closedBall o (2 * δ * R)}
      have hK_hit_comp : IsCompact K_hit :=
        isCompact_Icc.inter_right (isClosed_closedBall.preimage
          (hexp_cont.comp (continuous_id.smul continuous_const)))
      obtain ⟨t_hit, ht_hit_mem, ht_hit_min⟩ :=
        hK_hit_comp.exists_isMinOn ⟨t₀, ht₀_mem, ht₀_cb⟩ continuousOn_id
      have ht_hit_memI : t_hit ∈ Icc (0 : ℝ) r₁ := ht_hit_mem.1
      have ht_hit_cb : dist o (riemannianExp I M q (t_hit • u)) ≤ 2 * δ * R := by
        simpa only [mem_closedBall, dist_comm] using ht_hit_mem.2
      have ht_hit_ge : 3 * R - 2 * δ * R ≤ t_hit := by
        have htri : dist o q ≤ dist o (riemannianExp I M q (t_hit • u)) +
            dist (riemannianExp I M q (t_hit • u)) q := dist_triangle _ _ _
        have hdt : dist q (riemannianExp I M q (t_hit • u)) = t_hit :=
          (dist_riemannianExp_smul_eq_norm_of_le hdist_x₁_norm ht_hit_memI.1 ht_hit_memI.2).trans
            (by rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg ht_hit_memI.1])
        rw [dist_comm (riemannianExp I M q (t_hit • u)) q, hdt, hq] at htri
        linarith
      have hS₁_ge_thit : ∀ r ∈ S₁, t_hit ≤ r := fun r ⟨hr_pos, hr_cut, hr_mem⟩ ↦ by
        by_contra! hlt
        have hr_lt : r < t_hit := hlt
        have hr_le_r₁ : r ≤ r₁ := hr_lt.le.trans ht_hit_memI.2
        let α_path : ℝ → M := fun t ↦ riemannianExp I M q (t • u)
        have hα_cont : ContinuousOn α_path (Icc 0 r) :=
          (hexp_cont.comp (continuous_id.smul continuous_const)).continuousOn
        have hα_conn : IsPreconnected (α_path '' Icc 0 r) :=
          (convex_Icc (0 : ℝ) r).isPreconnected.image α_path hα_cont
        have hdist_r : dist q (α_path r) = r :=
          dist_riemannianExp_eq_of_le_cutTime hu_norm hr_pos.le hr_cut.le
        have hdist_r_norm : dist q (riemannianExp I M q (r • u)) = ‖r • u‖ := by
          rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hr_pos.le]
          exact hdist_r
        have hsub_U : α_path '' Icc 0 r ⊆ U := by
          rintro _ ⟨t, ht, rfl⟩
          have hdist_qt : dist q (α_path t) = t :=
            (dist_riemannianExp_smul_eq_norm_of_le hdist_r_norm ht.1 ht.2).trans
              (by rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg ht.1])
          have hdist_rt : dist (α_path t) (α_path r) = r - t := by
            have h1 := dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc
              hdist_r_norm ht (right_mem_Icc.mpr hr_pos.le)
            rw [hu_norm, mul_one, abs_of_nonpos (sub_nonpos.mpr ht.2)] at h1
            linarith
          have hot1 : dist o (α_path t) ≤ 3 * R + t := by
            have h1 := dist_triangle o q (α_path t)
            rw [hq, hdist_qt] at h1; exact h1
          have hot2 : dist o (α_path t) ≤ 5 / 4 * R + (r - t) := by
            have h1 := dist_triangle o (α_path r) (α_path t)
            have h2 := dist_triangle o z (α_path r)
            have hzr : dist z (α_path r) < R / 4 := by
              simpa only [mem_ball, dist_comm] using mem_ball.mp hr_mem
            rw [dist_comm (α_path r) (α_path t), hdist_rt] at h1
            linarith
          have hot_lt : dist o (α_path t) < 6 * R := by
            have hr_lt_17 : r < 17 / 4 * R := (hS₁_sub' ⟨hr_pos, hr_cut, hr_mem⟩).2
            linarith
          have hmiss : α_path t ∉ Metric.closedBall o (2 * δ * R) := fun hcb ↦ by
            have ht_in : t ∈ K_hit := ⟨⟨ht.1, ht.2.trans hr_le_r₁⟩, hcb⟩
            have hle : t_hit ≤ t := ht_hit_min ht_in
            linarith [ht.2]
          exact ⟨by rw [mem_ball, dist_comm]; exact hot_lt, hmiss⟩
        have hcomp_mem : α_path r ∈ connectedComponentIn U q := by
          have hsub := hα_conn.subset_connectedComponentIn (x := q)
            ⟨0, left_mem_Icc.mpr hr_pos.le, by simp [α_path]⟩ hsub_U
          rw [← connectedComponentIn_eq (mem_connectedComponentIn hq_mem_U)]
          exact hsub ⟨r, right_mem_Icc.mpr hr_pos.le, rfl⟩
        exact (Set.disjoint_left.mp hdisj) hcomp_mem hr_mem
      have hbad_mem' : ∀ r ∈ Icc (t_hit - δ * R) t_hit,
          0 < r ∧ ENNReal.ofReal r < cutTime I M q u ∧
            riemannianExp I M q (r • u) ∈ B_bad := fun r hr_int ↦ by
        have hr_pos : 0 < r := by nlinarith [hr_int.1]
        have hr_lt_r₁ : r ≤ r₁ := hr_int.2.trans ht_hit_memI.2
        have hr_cut : ENNReal.ofReal r < cutTime I M q u := by
          rcases hr_lt_r₁.eq_or_lt with rfl | hlt
          · exact hr₁_cut
          · exact ((ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr hlt).trans hr₁_cut
        have hdist_r_thit : dist (riemannianExp I M q (r • u))
            (riemannianExp I M q (t_hit • u)) = t_hit - r := by
          have h1 := dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc
            hdist_x₁_norm ⟨hr_pos.le, hr_lt_r₁⟩ ht_hit_memI
          rw [hu_norm, mul_one, abs_of_nonpos (sub_nonpos.mpr hr_int.2)] at h1
          linarith
        have htri : dist o (riemannianExp I M q (r • u)) ≤
            dist o (riemannianExp I M q (t_hit • u)) +
              dist (riemannianExp I M q (t_hit • u)) (riemannianExp I M q (r • u)) :=
          dist_triangle _ _ _
        rw [dist_comm (riemannianExp I M q (t_hit • u)), hdist_r_thit] at htri
        have h_in_B : riemannianExp I M q (r • u) ∈ B_bad := by
          rw [mem_ball, dist_comm]
          have h1 : t_hit - r ≤ δ * R := by linarith [hr_int.1]
          have h2 : dist o (riemannianExp I M q (t_hit • u)) ≤ 2 * δ * R := ht_hit_cb
          have h3 : 0 < δ * R := mul_pos hδ_pos hR
          have h4 : dist o (riemannianExp I M q (r • u)) ≤ 3 * δ * R := by linarith
          linarith
        exact ⟨hr_pos, hr_cut, h_in_B⟩
      have hbad_ge_half' : (3 / 2 : ℝ) * R < t_hit - δ * R := by nlinarith
      let r_lo : ℝ := t_hit - δ * R
      have hr_lo_pos : 0 < r_lo := by dsimp only [r_lo]; linarith
      have hr_lo_le_thit : r_lo ≤ t_hit := by dsimp only [r_lo]; nlinarith
      have ht_hit_pos : 0 < t_hit := lt_of_lt_of_le hr_lo_pos hr_lo_le_thit
      have ht_hit_cut : ENNReal.ofReal t_hit < cutTime I M q u :=
        (hbad_mem' t_hit (right_mem_Icc.mpr hr_lo_le_thit)).2.1
      let A_hit : ℝ := radialAreaDensity I M q u t_hit
      have hA_hit_nn : 0 ≤ A_hit := radialAreaDensity_nonneg q u ht_hit_pos.le
      have hanti := antitoneOn_radialAreaDensity_div_modelSine_pow (I := I) (by omega) (K := 0)
        (fun x w ↦ by simp only [mul_zero, zero_mul]; exact hRic x w) q hu_norm
      have hm_eq : Module.finrank ℝ E - 1 = n - 1 := by rw [hdim]
      have hmono_A : ∀ r ∈ S₁, radialAreaDensity I M q u r ≤ 4 ^ (n - 1) * A_hit := fun r hr ↦ by
        have hrI := hS₁_sub' hr
        have hrt_hit : t_hit ≤ r := hS₁_ge_thit r hr
        have hr_pos : 0 < r := hr.1
        have hr_cut : ENNReal.ofReal r < cutTime I M q u := hr.2.1
        have hanti_r := hanti ⟨ht_hit_pos, ht_hit_cut⟩ ⟨hr_pos, hr_cut⟩ hrt_hit
        dsimp only at hanti_r
        rw [modelSine_zero_left, modelSine_zero_left, hm_eq] at hanti_r
        have hratio_le : r / t_hit ≤ 4 := by
          have hrl : 3 / 2 * R ≤ t_hit := hr_lo_le_thit.trans' hbad_ge_half'.le
          have hr_lt : r ≤ 5 * R := by linarith [hrI.2]
          rw [div_le_iff₀ ht_hit_pos]
          linarith
        have hpow_le : (r / t_hit) ^ (n - 1) ≤ (4 : ℝ) ^ (n - 1) :=
          pow_le_pow_left₀ (div_nonneg hr_pos.le ht_hit_pos.le) hratio_le (n - 1)
        have hr_pow_pos : 0 < r ^ (n - 1) := pow_pos hr_pos _
        have hhit_pow_pos : 0 < t_hit ^ (n - 1) := pow_pos ht_hit_pos _
        have hA_le : radialAreaDensity I M q u r ≤ A_hit * (r / t_hit) ^ (n - 1) := by
          rw [div_le_div_iff₀ hr_pow_pos hhit_pow_pos] at hanti_r
          rw [div_pow, mul_div_assoc', le_div_iff₀ hhit_pow_pos]
          linarith
        exact hA_le.trans (by
          rw [mul_comm (4 ^ (n - 1) : ℝ) A_hit]
          exact mul_le_mul_of_nonneg_left hpow_le hA_hit_nn)
      have hbad_A_ge : ∀ r ∈ Icc r_lo t_hit, A_hit / 4 ^ (n - 1) ≤ radialAreaDensity I M q u r :=
          fun r hr_int ↦ by
        have hr_pos : 0 < r := lt_of_lt_of_le hr_lo_pos hr_int.1
        have hr_cut : ENNReal.ofReal r < cutTime I M q u := (hbad_mem' r hr_int).2.1
        have hanti_r := hanti ⟨hr_pos, hr_cut⟩ ⟨ht_hit_pos, ht_hit_cut⟩ hr_int.2
        dsimp only at hanti_r
        rw [modelSine_zero_left, modelSine_zero_left, hm_eq] at hanti_r
        have hr_pow_pos : 0 < r ^ (n - 1) := pow_pos hr_pos _
        have hhit_pow_pos : 0 < t_hit ^ (n - 1) := pow_pos ht_hit_pos _
        rw [div_le_div_iff₀ hhit_pow_pos hr_pow_pos] at hanti_r
        have ht_le_4r : t_hit ≤ 4 * r := by
          have hrl : 3 / 2 * R ≤ r := hbad_ge_half'.le.trans hr_int.1
          have ht_le_5R : t_hit ≤ 17 / 4 * R := by
            have : r₁ < 17 / 4 * R := (hS₁_sub' ⟨hr₁_pos, hr₁_cut, hr₁_mem⟩).2
            linarith [ht_hit_memI.2]
          linarith
        have hratio_le : t_hit / r ≤ 4 := (div_le_iff₀ hr_pos).mpr ht_le_4r
        have hpow_le : t_hit ^ (n - 1) ≤ 4 ^ (n - 1) * r ^ (n - 1) := by
          have h1 := pow_le_pow_left₀ (div_nonneg ht_hit_pos.le hr_pos.le) hratio_le (n - 1)
          rw [div_pow, div_le_iff₀ hr_pow_pos] at h1
          exact h1
        have hmul_le : A_hit * r ^ (n - 1) ≤
            (radialAreaDensity I M q u r * 4 ^ (n - 1)) * r ^ (n - 1) := by
          have hAr_nn : 0 ≤ radialAreaDensity I M q u r := radialAreaDensity_nonneg q u hr_pos.le
          calc A_hit * r ^ (n - 1)
              ≤ radialAreaDensity I M q u r * t_hit ^ (n - 1) := hanti_r
            _ ≤ radialAreaDensity I M q u r * (4 ^ (n - 1) * r ^ (n - 1)) :=
                mul_le_mul_of_nonneg_left hpow_le hAr_nn
            _ = (radialAreaDensity I M q u r * 4 ^ (n - 1)) * r ^ (n - 1) := by ring
        have hdiv : A_hit ≤ radialAreaDensity I M q u r * 4 ^ (n - 1) :=
          le_of_mul_le_mul_right hmul_le hr_pow_pos
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ (n - 1))).mpr hdiv
      have h_lhs_le : (∫⁻ r in Ioi (0 : ℝ),
          (if ENNReal.ofReal r < cutTime I M q u
           then ENNReal.ofReal (radialAreaDensity I M q u r) * φ₁ (riemannianExp I M q (r • u))
           else 0) ∂volume) ≤
          ENNReal.ofReal (4 ^ (n - 1) * A_hit) * ENNReal.ofReal (5 * R) := by
        have hsub_5 : Ioo (3 / 2 * R) (17 / 4 * R) ⊆ Ioo 0 (5 * R) := fun r hr ↦
          ⟨by linarith [hr.1], by linarith [hr.2]⟩
        calc (∫⁻ r in Ioi (0 : ℝ),
            (if ENNReal.ofReal r < cutTime I M q u
             then ENNReal.ofReal (radialAreaDensity I M q u r) * φ₁ (riemannianExp I M q (r • u))
             else 0) ∂volume)
            ≤ ∫⁻ r in Ioo (0 : ℝ) (5 * R),
                ENNReal.ofReal (4 ^ (n - 1) * A_hit) ∂volume := by
              rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
              refine lintegral_mono fun r ↦ ?_
              by_cases hr0 : 0 < r
              · by_cases hr5 : r < 5 * R
                · simp only [indicator_of_mem (mem_Ioi.mpr hr0),
                    indicator_of_mem (show r ∈ Ioo 0 (5 * R) from ⟨hr0, hr5⟩)]
                  split_ifs with hcut
                  · by_cases hmem : riemannianExp I M q (r • u) ∈ Bz
                    · have h1 : φ₁ (riemannianExp I M q (r • u)) = 1 := by
                        simp [φ₁, indicator_of_mem hmem]
                      rw [h1, mul_one]
                      exact ENNReal.ofReal_le_ofReal (hmono_A r ⟨hr0, hcut, hmem⟩)
                    · simp [φ₁, indicator_of_notMem hmem]
                  · exact bot_le
                · rw [indicator_of_mem (mem_Ioi.mpr hr0),
                    indicator_of_notMem (fun h : r ∈ Ioo 0 (5 * R) ↦ hr5 h.2)]
                  split_ifs with hcut
                  · by_cases hmem : riemannianExp I M q (r • u) ∈ Bz
                    · have hrI := hsub_5 (hS₁_sub' ⟨hr0, hcut, hmem⟩)
                      exact absurd hrI.2 hr5
                    · simp [φ₁, indicator_of_notMem hmem]
                  · rfl
              · rw [indicator_of_notMem (fun h : r ∈ Ioi (0 : ℝ) ↦ hr0 h)]
                exact bot_le
          _ = ENNReal.ofReal (4 ^ (n - 1) * A_hit) * ENNReal.ofReal (5 * R) := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
      have h_rhs_ge : ENNReal.ofReal (A_hit / 4 ^ (n - 1)) * ENNReal.ofReal (δ * R) ≤
          ∫⁻ r in Ioi (0 : ℝ),
            (if ENNReal.ofReal r < cutTime I M q u
             then ENNReal.ofReal (radialAreaDensity I M q u r) * φ₂ (riemannianExp I M q (r • u))
             else 0) ∂volume := by
        have hIcc_sub : Icc r_lo t_hit ⊆ Ioi (0 : ℝ) := fun r hr ↦
          lt_of_lt_of_le hr_lo_pos hr.1
        calc ENNReal.ofReal (A_hit / 4 ^ (n - 1)) * ENNReal.ofReal (δ * R)
            = ∫⁻ _ in Icc r_lo t_hit, ENNReal.ofReal (A_hit / 4 ^ (n - 1)) ∂volume := by
                rw [setLIntegral_const, Real.volume_Icc,
                  show t_hit - r_lo = δ * R by dsimp [r_lo]; ring]
          _ ≤ ∫⁻ r in Icc r_lo t_hit,
                (if ENNReal.ofReal r < cutTime I M q u
                 then ENNReal.ofReal (radialAreaDensity I M q u r) *
                   φ₂ (riemannianExp I M q (r • u))
                 else 0) ∂volume := by
                refine setLIntegral_mono' measurableSet_Icc fun r hr ↦ ?_
                obtain ⟨_, hr_cut, hr_mem⟩ := hbad_mem' r hr
                have hite : (if ENNReal.ofReal r < cutTime I M q u
                    then ENNReal.ofReal (radialAreaDensity I M q u r) *
                      φ₂ (riemannianExp I M q (r • u))
                    else 0) =
                    ENNReal.ofReal (radialAreaDensity I M q u r) *
                      φ₂ (riemannianExp I M q (r • u)) := by
                  simp [hr_cut]
                rw [hite]
                have hφ2 : φ₂ (riemannianExp I M q (r • u)) = 1 := by
                  simp [φ₂, indicator_of_mem hr_mem]
                rw [hφ2, mul_one]
                exact ENNReal.ofReal_le_ofReal (hbad_A_ge r hr)
          _ ≤ ∫⁻ r in Ioi (0 : ℝ),
                (if ENNReal.ofReal r < cutTime I M q u
                 then ENNReal.ofReal (radialAreaDensity I M q u r) *
                   φ₂ (riemannianExp I M q (r • u))
                 else 0) ∂volume := lintegral_mono_set hIcc_sub
      have hconst_mul : ENNReal.ofReal (4 ^ (n - 1) * A_hit) * ENNReal.ofReal (5 * R) ≤
          ENNReal.ofReal (5 * (16 : ℝ) ^ (n - 1) / δ) *
            (ENNReal.ofReal (A_hit / 4 ^ (n - 1)) * ENNReal.ofReal (δ * R)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have h16 : (16 : ℝ) ^ (n - 1) = (4 : ℝ) ^ (n - 1) * (4 : ℝ) ^ (n - 1) := by
          rw [← mul_pow]; norm_num
        rw [h16]
        field_simp [hδ_pos.ne']
      exact h_lhs_le.trans (hconst_mul.trans (mul_le_mul_of_nonneg_left h_rhs_ge bot_le))
    · have hzero : (∫⁻ r in Ioi (0 : ℝ),
          (if ENNReal.ofReal r < cutTime I M q (e v.1)
           then ENNReal.ofReal (radialAreaDensity I M q (e v.1) r) *
             φ₁ (riemannianExp I M q (r • e v.1))
           else 0) ∂volume) = 0 := by
        rw [setLIntegral_eq_zero_iff' measurableSet_Ioi (hmeas_expr φ₁ hφ₁_meas).aemeasurable]
        refine Eventually.of_forall fun r hr ↦ ?_
        split_ifs with hcut
        · by_cases hmem : riemannianExp I M q (r • e v.1) ∈ Bz
          · exact absurd ⟨r, hr, hcut, hmem⟩ hS₁_ne
          · have h0 : φ₁ (riemannianExp I M q (r • e v.1)) = 0 := by
              simp [φ₁, indicator_of_notMem hmem]
            rw [h0, mul_zero]
        · rfl
      rw [hzero]
      exact bot_le
  have henn : TauCeti.riemannianVolume I M Bz ≤
      ENNReal.ofReal (5 * (16 : ℝ) ^ (n - 1) / δ) * TauCeti.riemannianVolume I M B_bad := by
    rw [hpol₁, hpol₂, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hslice_le
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  simpa only [Measure.real] using hreal

private lemma annular_dyadic_connected_of_volume_growth [NoncompactSpace M] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (o : M) {C_vol b : ℝ} (hC : 0 < C_vol) (hb : 1 < b)
    (hvol : ∀ s t : ℝ, 0 < s → s ≤ t →
      C_vol * (t / s) ^ b ≤
        (TauCeti.riemannianVolume I M).real (Metric.ball o t) /
          (TauCeti.riemannianVolume I M).real (Metric.ball o s)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧
      ∀ {R : ℝ}, 0 < R →
        ∃ q : M, dist o q = 3 * R ∧
          ∀ z : M, R / 2 ≤ dist o z → dist o z ≤ R →
            z ∈ connectedComponentIn
              (Metric.ball o (6 * R) \ Metric.closedBall o (2 * δ * R)) q := by
  let K_rhs : ℝ := 5 * (16 : ℝ) ^ (n - 1) * (8 : ℝ) ^ n / C_vol
  have hK_pos : 0 < K_rhs := by positivity
  have hlim : Tendsto (fun t : ℝ ↦ (4 : ℝ) ^ b * t ^ (b - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ (b - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hb).le).tendsto 0).mono_left
        nhdsWithin_le_nhds |>.trans_eq (by simp [Real.zero_rpow (sub_pos.mpr hb).ne'])
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4 : ℝ) ^ b)).mul h1
  obtain ⟨δ, hδ_lt_K, hδ_pos, hδ_lt_eighth⟩ :=
    ((hlim.eventually (gt_mem_nhds (inv_pos.mpr hK_pos))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))).exists
  refine ⟨δ, hδ_pos, hδ_lt_eighth, fun {R} hR ↦ ?_⟩
  obtain ⟨q, hq⟩ := exists_dist_eq_of_noncompact I o (by positivity : 0 ≤ 3 * R)
  refine ⟨q, hq, fun z hz_ge hz_le ↦ ?_⟩
  by_contra hnot_conn
  let _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  have h1 := annular_radial_shortcut_measure_ineq hdim hn hRic hR hδ_pos hδ_lt_eighth
    hq hz_le hz_ge hnot_conn
  have hball_sub : Metric.ball o R ⊆ Metric.ball z (2 * R) := fun w hw ↦ by
    rw [mem_ball] at hw ⊢
    have := dist_triangle w o z
    linarith
  have hdoub : (TauCeti.riemannianVolume I M).real (Metric.ball o R) ≤
      (8 : ℝ) ^ n * (TauCeti.riemannianVolume I M).real (Metric.ball z (R / 4)) := by
    have hmon : (TauCeti.riemannianVolume I M).real (Metric.ball o R) ≤
        (TauCeti.riemannianVolume I M).real (Metric.ball z (2 * R)) :=
      measureReal_mono hball_sub measure_ball_lt_top.ne
    have hdb := ball_volume_doubling_zero (by omega) hRic z (r := R / 4) (R := 2 * R)
      (by positivity) (by linarith)
    rw [hdim, show (2 * R) / (R / 4) = 8 by field_simp [hR.ne']; norm_num] at hdb
    exact hmon.trans hdb
  have hgrowth := hvol (4 * δ * R) R (by positivity) (by nlinarith)
  have hV_bad_pos : 0 < (TauCeti.riemannianVolume I M).real (Metric.ball o (4 * δ * R)) :=
    ENNReal.toReal_pos (measure_ball_pos (TauCeti.riemannianVolume I M) o (by positivity)).ne'
      measure_ball_lt_top.ne
  have hV_R_ge : C_vol * (1 / (4 * δ)) ^ b *
      (TauCeti.riemannianVolume I M).real (Metric.ball o (4 * δ * R)) ≤
      (TauCeti.riemannianVolume I M).real (Metric.ball o R) := by
    have hrw : R / (4 * δ * R) = 1 / (4 * δ) := by field_simp [hR.ne', hδ_pos.ne']
    rw [hrw, le_div_iff₀ hV_bad_pos] at hgrowth
    exact hgrowth
  have hupper : (TauCeti.riemannianVolume I M).real (Metric.ball o R) ≤
      ((8 : ℝ) ^ n * (5 * (16 : ℝ) ^ (n - 1) / δ)) *
        (TauCeti.riemannianVolume I M).real (Metric.ball o (4 * δ * R)) := by
    have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (8 : ℝ) ^ n)
    linarith
  have hcoef_le : C_vol * (1 / (4 * δ)) ^ b ≤ (8 : ℝ) ^ n * (5 * (16 : ℝ) ^ (n - 1) / δ) := by
    have hmul : C_vol * (1 / (4 * δ)) ^ b *
        (TauCeti.riemannianVolume I M).real (Metric.ball o (4 * δ * R)) ≤
        ((8 : ℝ) ^ n * (5 * (16 : ℝ) ^ (n - 1) / δ)) *
          (TauCeti.riemannianVolume I M).real (Metric.ball o (4 * δ * R)) :=
      hV_R_ge.trans hupper
    exact le_of_mul_le_mul_right hmul hV_bad_pos
  have hcontr : K_rhs⁻¹ < (4 : ℝ) ^ b * δ ^ (b - 1) := by
    have hmul_pos : 0 < δ * (4 * δ) ^ b / C_vol := by positivity
    have hmul_le := mul_le_mul_of_nonneg_right hcoef_le hmul_pos.le
    have hlhs : C_vol * (1 / (4 * δ)) ^ b * (δ * (4 * δ) ^ b / C_vol) = δ := by
      have h14 : (1 / (4 * δ)) ^ b = ((4 * δ) ^ b)⁻¹ := by
        rw [one_div, Real.inv_rpow (by positivity)]
      rw [h14]
      field_simp [hC.ne', (Real.rpow_pos_of_pos (by positivity : 0 < 4 * δ) b).ne']
    have hrhs : (8 : ℝ) ^ n * (5 * (16 : ℝ) ^ (n - 1) / δ) * (δ * (4 * δ) ^ b / C_vol) =
        K_rhs * ((4 : ℝ) ^ b * δ ^ b) := by
      rw [Real.mul_rpow (by norm_num) hδ_pos.le]
      dsimp only [K_rhs]
      field_simp [hδ_pos.ne', hC.ne']
    rw [hlhs, hrhs] at hmul_le
    have hδb : δ ^ b = δ * δ ^ (b - 1) := by
      calc δ ^ b = δ ^ (1 + (b - 1)) := by ring_nf
        _ = δ ^ (1 : ℝ) * δ ^ (b - 1) := Real.rpow_add hδ_pos 1 (b - 1)
        _ = δ * δ ^ (b - 1) := by rw [Real.rpow_one]
    rw [hδb] at hmul_le
    have hle' : 1 ≤ K_rhs * ((4 : ℝ) ^ b * δ ^ (b - 1)) := by
      have : δ * 1 ≤ δ * (K_rhs * ((4 : ℝ) ^ b * δ ^ (b - 1))) := by linarith
      exact le_of_mul_le_mul_left this hδ_pos
    have hlt' : (K_rhs * ((4 : ℝ) ^ b * δ ^ (b - 1))) < 1 := by
      have := mul_lt_mul_of_pos_left hδ_lt_K hK_pos
      rwa [mul_inv_cancel₀ hK_pos.ne'] at this
    linarith
  linarith

private lemma exists_maximal_separated_finset {o : M} {R r : ℝ} (hr : 0 < r)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (S : Set M) (hS_sub : S ⊆ Metric.ball o R) (hS_ne : S.Nonempty) :
    ∃ F : Finset M, (↑F : Set M) ⊆ S ∧
      ((↑F : Set M).Pairwise fun x y ↦ r ≤ dist x y) ∧
      (∀ x ∈ S, ∃ c ∈ F, dist x c < r) ∧
      F.card ≤ Nat.floor ((4 * R / r + 1) ^ (Module.finrank ℝ E)) := by
  classical
  let _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  have hR_pos : 0 < R := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    exact lt_of_le_of_lt dist_nonneg (mem_ball.mp (hS_sub hx₀))
  let N_bound : ℝ := (4 * R / r + 1) ^ (Module.finrank ℝ E)
  have hcard_le : ∀ F : Finset M, (↑F : Set M) ⊆ S →
      ((↑F : Set M).Pairwise fun x y ↦ r ≤ dist x y) → F.card ≤ Nat.floor N_bound := by
    intro F hF_sub hF_sep
    rcases F.eq_empty_or_nonempty with rfl | hF_ne
    · simp
    let μ := TauCeti.riemannianVolume I M
    have hdisj : (F : Set M).PairwiseDisjoint (fun x ↦ Metric.ball x (r / 2)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro w hwx hwy
      have h1 : dist w x < r / 2 := mem_ball.mp hwx
      have h2 : dist w y < r / 2 := mem_ball.mp hwy
      have h3 : r ≤ dist x y := hF_sep hx hy hxy
      rw [dist_comm w x] at h1
      linarith [dist_triangle x w y]
    have hsub_tot : (⋃ x ∈ F, Metric.ball x (r / 2)) ⊆ Metric.ball o (R + r / 2) := by
      rintro w hw
      rcases mem_iUnion₂.mp hw with ⟨x, hxF, hwx⟩
      have hxo : dist x o < R := mem_ball.mp (hS_sub (hF_sub hxF))
      have hwx' : dist w x < r / 2 := mem_ball.mp hwx
      rw [mem_ball]
      linarith [dist_triangle w x o]
    have hEach : ∀ x ∈ F, μ.real (Metric.ball o (R + r / 2)) ≤
        N_bound * μ.real (Metric.ball x (r / 2)) := fun x hxF ↦ by
      have hxo : dist x o < R := mem_ball.mp (hS_sub (hF_sub hxF))
      have hinc : Metric.ball o (R + r / 2) ⊆ Metric.ball x (2 * R + r / 2) := fun w hw ↦ by
        have hwo : dist w o < R + r / 2 := mem_ball.mp hw
        rw [mem_ball]
        rw [dist_comm x o] at hxo
        linarith [dist_triangle w o x]
      have hm1 : μ.real (Metric.ball o (R + r / 2)) ≤ μ.real (Metric.ball x (2 * R + r / 2)) :=
        measureReal_mono hinc measure_ball_lt_top.ne
      have hm2 := ball_volume_doubling_zero hdim hRic x (r := r / 2) (R := 2 * R + r / 2)
        (by positivity) (by linarith)
      have hrat : (2 * R + r / 2) / (r / 2) = 4 * R / r + 1 := by
        field_simp [hr.ne']
        ring
      rw [hrat] at hm2
      exact hm1.trans hm2
    have hV_pos : 0 < μ.real (Metric.ball o (R + r / 2)) :=
      ENNReal.toReal_pos (measure_ball_pos μ o (by positivity)).ne' measure_ball_ne_top
    have hsum_ge : (F.card : ℝ) * μ.real (Metric.ball o (R + r / 2)) ≤
        N_bound * μ.real (Metric.ball o (R + r / 2)) := by
      have h1 : ∑ x ∈ F, μ.real (Metric.ball o (R + r / 2)) ≤
          N_bound * ∑ x ∈ F, μ.real (Metric.ball x (r / 2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hEach
      have hsum_eq : ∑ x ∈ F, μ.real (Metric.ball x (r / 2)) =
          μ.real (⋃ x ∈ F, Metric.ball x (r / 2)) := by
        have hm : μ (⋃ x ∈ F, Metric.ball x (r / 2)) = ∑ x ∈ F, μ (Metric.ball x (r / 2)) :=
          measure_biUnion_finset hdisj fun _ _ ↦ isOpen_ball.measurableSet
        have hfin : ∀ x ∈ F, μ (Metric.ball x (r / 2)) ≠ ⊤ := fun _ _ ↦ measure_ball_ne_top
        rw [Measure.real, hm, ENNReal.toReal_sum hfin]
        rfl
      have htot_le : μ.real (⋃ x ∈ F, Metric.ball x (r / 2)) ≤
          μ.real (Metric.ball o (R + r / 2)) :=
        measureReal_mono hsub_tot measure_ball_lt_top.ne
      rw [Finset.sum_const, nsmul_eq_mul, hsum_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left htot_le (by positivity))
    have hcard_real : (F.card : ℝ) ≤ N_bound := le_of_mul_le_mul_right hsum_ge hV_pos
    exact Nat.le_floor hcard_real
  let ℱ : Set (Finset M) :=
    {F : Finset M | (↑F : Set M) ⊆ S ∧ (↑F : Set M).Pairwise fun x y ↦ r ≤ dist x y}
  let S_cards : Set ℕ := Finset.card '' ℱ
  have hS_cards_bdd : BddAbove S_cards := ⟨Nat.floor N_bound, by
    rintro k ⟨F, hF, rfl⟩; exact hcard_le F hF.1 hF.2⟩
  have hS_cards_ne : S_cards.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    exact ⟨1, {x₀}, ⟨by simpa using hx₀, by simp⟩, by simp⟩
  let k_max : ℕ := sSup S_cards
  have hk_mem : k_max ∈ S_cards := Nat.sSup_mem hS_cards_ne hS_cards_bdd
  have hk_max : ∀ k ∈ S_cards, k ≤ k_max := fun k hk ↦ le_csSup hS_cards_bdd hk
  obtain ⟨F, hF_mem, hk_eq⟩ := hk_mem
  refine ⟨F, hF_mem.1, hF_mem.2, fun x hxS ↦ ?_, hcard_le F hF_mem.1 hF_mem.2⟩
  by_contra hfar
  push Not at hfar
  have hx_not : x ∉ F := fun hxF ↦ by
    have := hfar x hxF
    rw [dist_self] at this
    linarith
  let F' : Finset M := insert x F
  have hF'_mem : F' ∈ ℱ := by
    refine ⟨?_, ?_⟩
    · simp only [F', Finset.coe_insert, insert_subset_iff]
      exact ⟨hxS, hF_mem.1⟩
    · intro a ha b hb hab
      simp only [F', Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | haF <;> rcases hb with rfl | hbF
      · exact absurd rfl hab
      · exact hfar b hbF
      · rw [dist_comm]; exact hfar a haF
      · exact hF_mem.2 haF hbF hab
  have hcard_lt : F.card < F'.card := by
    rw [Finset.card_insert_of_notMem hx_not]
    omega
  have hle_max := hk_max F'.card ⟨F', hF'_mem, rfl⟩
  omega

private lemma exists_nodup_chain_sublist {α : Type*} {r : α → α → Prop}
    {l : List α} (hne : l ≠ []) (hchain : l.IsChain r) :
    ∃ l' : List α, l'.Nodup ∧ l' ≠ [] ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast? ∧
      (∀ x ∈ l', x ∈ l) ∧ l'.IsChain r := by
  classical
  have haux : ∀ n : ℕ, ∀ l : List α, l.length ≤ n → l ≠ [] → l.IsChain r →
      ∃ l' : List α, l'.Nodup ∧ l' ≠ [] ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast? ∧
        (∀ x ∈ l', x ∈ l) ∧ l'.IsChain r := by
    intro n
    induction n with
    | zero =>
      intro l hlen hne _
      cases l with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro l hlen hne hchain
      by_cases hnod : l.Nodup
      · exact ⟨l, hnod, hne, rfl, rfl, fun _ h ↦ h, hchain⟩
      · cases l with
        | nil => exact absurd rfl hne
        | cons a xs =>
          by_cases ha : a ∈ xs
          · obtain ⟨l₁, l₂, hxs⟩ := List.append_of_mem ha
            have hsub_ne : a :: l₂ ≠ [] := List.cons_ne_nil a l₂
            have hsub_len : (a :: l₂).length ≤ m := by
              rw [hxs, List.length_cons, List.length_append, List.length_cons] at hlen
              rw [List.length_cons]
              omega
            have hsub_chain : (a :: l₂).IsChain r := by
              rw [hxs] at hchain
              exact (show ((a :: l₁) ++ (a :: l₂)).IsChain r by simpa using hchain).right_of_append
            obtain ⟨l', hl'_nod, hl'_ne, hl'_head, hl'_last, hl'_mem, hl'_chain⟩ :=
              ih (a :: l₂) hsub_len hsub_ne hsub_chain
            have hlast_eq : (a :: l₂).getLast? = (a :: xs).getLast? := by
              rw [hxs]
              rw [show a :: (l₁ ++ a :: l₂) = (a :: l₁) ++ (a :: l₂) from rfl,
                List.getLast?_append_of_ne_nil _ hsub_ne]
            refine ⟨l', hl'_nod, hl'_ne, hl'_head, hl'_last.trans hlast_eq, fun x hx ↦ ?_,
              hl'_chain⟩
            have hx' := hl'_mem x hx
            rw [List.mem_cons] at hx' ⊢
            rcases hx' with rfl | hx'
            · exact Or.inl rfl
            · exact Or.inr (hxs ▸ List.mem_append_right _ (List.mem_cons_of_mem a hx'))
          · have hxs_ne : xs ≠ [] := by
              intro h0; subst h0; simp at hnod
            have hxs_len : xs.length ≤ m := by rw [List.length_cons] at hlen; omega
            have hxs_chain : xs.IsChain r := (List.isChain_cons.mp hchain).2
            obtain ⟨l', hl'_nod, hl'_ne, hl'_head, hl'_last, hl'_mem, hl'_chain⟩ :=
              ih xs hxs_len hxs_ne hxs_chain
            have ha_not_l' : a ∉ l' := fun hal' ↦ ha (hl'_mem a hal')
            obtain ⟨b, t, hlt⟩ := List.exists_cons_of_ne_nil hxs_ne
            have hhead_b : l'.head? = some b := by rw [hl'_head, hlt, List.head?_cons]
            have hb'_eq : l'.head? = some (l'.head hl'_ne) := List.head?_eq_some_head hl'_ne
            have hhead_eq_val : l'.head hl'_ne = b := by
              rw [hhead_b] at hb'_eq
              exact Option.some.inj hb'_eq.symm
            have hrab : r a (l'.head hl'_ne) := by
              have hch' : (a :: (b :: t)).IsChain r := by simpa only [← hlt] using hchain
              exact hhead_eq_val.symm ▸ (List.isChain_cons_cons.mp hch').1
            refine ⟨a :: l', List.nodup_cons.mpr ⟨ha_not_l', hl'_nod⟩, List.cons_ne_nil a l',
              rfl, ?_, fun x hx ↦ ?_, List.isChain_cons.mpr ⟨fun y hy ↦ ?_, hl'_chain⟩⟩
            · rw [List.getLast?_cons_of_ne_nil hl'_ne, hl'_last,
                List.getLast?_cons_of_ne_nil hxs_ne]
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem a (hl'_mem x hx)
            · have hy' : y = l'.head hl'_ne := by
                rw [List.head?_eq_some_head hl'_ne] at hy
                exact Option.some.inj hy.symm
              exact hy' ▸ hrab
  exact haux l.length l le_rfl hne hchain

private lemma exists_list_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ l : List α, l ≠ [] ∧ l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain r := by
  induction h with
  | refl => exact ⟨[a], List.cons_ne_nil a [], rfl, rfl, List.isChain_singleton a⟩
  | @tail c d _ hcd ih =>
    obtain ⟨l, hl_ne, hl_head, hl_last, hl_chain⟩ := ih
    refine ⟨l ++ [d], List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil d []),
      (List.head?_append_of_ne_nil _ hl_ne).trans hl_head,
      by simp, ?_⟩
    rw [List.isChain_append]
    refine ⟨hl_chain, List.isChain_singleton d, fun x hx y hy ↦ ?_⟩
    rw [List.head?_singleton] at hy
    have hyd : y = d := Option.some.inj hy.symm
    rw [hl_last] at hx
    have hxc : x = c := Option.some.inj hx.symm
    rw [hxc, hyd]
    exact hcd

/-- **Minerbe–Abresch–Gromoll annular geodesic-ball chain theorem**:
on a complete noncompact boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`
satisfying the superlinear volume-growth ratio condition
`C_vol * (t / s) ^ b ≤ Vol(B(o, t)) / Vol(B(o, s))` (`b > 1`), there exist constants
`k > 1`, `c_in ∈ (0, k⁻¹]`, and `N_chain : ℕ`, `r_step > 0` such that for every `R > 0`, any two
points `x, y ∈ closedBall o R \ ball o (k⁻¹ * R)` are joined by a finite chain
`p 0 = x, p 1, ..., p m = y` (`m ≤ N_chain`) with each segment staying inside
`ball o (7 * R) \ ball o (c_in * R)` and `dist (p i) (p (i + 1)) ≤ r_step * R`. -/
theorem exists_annular_geodesic_chain_of_volume_growth [NoncompactSpace M] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (o : M) {C_vol b : ℝ} (hC : 0 < C_vol) (hb : 1 < b)
    (hvol : ∀ s t : ℝ, 0 < s → s ≤ t →
      C_vol * (t / s) ^ b ≤
        (TauCeti.riemannianVolume I M).real (Metric.ball o t) /
          (TauCeti.riemannianVolume I M).real (Metric.ball o s)) :
    ∃ (k c_in r_step : ℝ) (N_chain : ℕ), 1 < k ∧ 0 < c_in ∧ c_in ≤ k⁻¹ ∧ 0 < r_step ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ x ∈ Metric.closedBall o R \ Metric.ball o (k⁻¹ * R),
          ∀ y ∈ Metric.closedBall o R \ Metric.ball o (k⁻¹ * R),
            ∃ (m : ℕ) (p : ℕ → M), m ≤ N_chain ∧ p 0 = x ∧ p m = y ∧
              (∀ i < m, ∃ γ : ℝ → M,
                IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) ∧ γ 0 = p i ∧ γ 1 = p (i + 1) ∧
                pathELength I γ 0 1 = edist (p i) (p (i + 1)) ∧
                dist (p i) (p (i + 1)) ≤ r_step * R ∧
                ∀ t ∈ Icc (0 : ℝ) 1,
                  c_in * R ≤ dist o (γ t) ∧ dist o (γ t) ≤ 7 * R) := by
  classical
  obtain ⟨δ, hδ_pos, hδ_lt, hconn⟩ :=
    annular_dyadic_connected_of_volume_growth hdim hn hRic o hC hb hvol
  let N₀ : ℕ := Nat.floor ((48 / δ + 1) ^ (Module.finrank ℝ E))
  refine ⟨2, δ, 2 * δ, N₀ + 2, by norm_num, hδ_pos, by linarith, by positivity,
    fun {R} hR x hx y hy ↦ ?_⟩
  let _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  have hx_ge : R / 2 ≤ dist o x := by
    have hnb : x ∉ Metric.ball o ((2 : ℝ)⁻¹ * R) := hx.2
    rw [mem_ball, dist_comm, not_lt] at hnb
    linarith [show (2 : ℝ)⁻¹ * R = R / 2 by ring]
  have hx_le : dist o x ≤ R := by simpa only [mem_closedBall, dist_comm] using hx.1
  have hy_ge : R / 2 ≤ dist o y := by
    have hnb : y ∉ Metric.ball o ((2 : ℝ)⁻¹ * R) := hy.2
    rw [mem_ball, dist_comm, not_lt] at hnb
    linarith [show (2 : ℝ)⁻¹ * R = R / 2 by ring]
  have hy_le : dist o y ≤ R := by simpa only [mem_closedBall, dist_comm] using hy.1
  obtain ⟨q, hq, hconn_q⟩ := hconn hR
  let U : Set M := Metric.ball o (6 * R) \ Metric.closedBall o (2 * δ * R)
  let C : Set M := connectedComponentIn U q
  have hxC : x ∈ C := hconn_q x hx_ge hx_le
  have hyC : y ∈ C := hconn_q y hy_ge hy_le
  have hC_sub : C ⊆ Metric.ball o (6 * R) := fun w hw ↦ (connectedComponentIn_subset U q hw).1
  have hC_ne : C.Nonempty := ⟨x, hxC⟩
  have hr_pos : 0 < δ * R / 2 := by positivity
  obtain ⟨F, hF_sub, -, hF_cov, hF_card⟩ :=
    exists_maximal_separated_finset hr_pos (by omega) hRic C hC_sub hC_ne
  have hrat_eq : 4 * (6 * R) / (δ * R / 2) + 1 = 48 / δ + 1 := by
    field_simp [hR.ne', hδ_pos.ne']
    ring
  rw [hrat_eq] at hF_card
  have hC_open : IsOpen C := by
    have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
    exact isOpen_connectedComponentIn_of_isOpen (I := I) hU_open q
  have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
  let V : M → Set M := fun c ↦ C ∩ Metric.ball c (δ * R / 2)
  have hV_open : ∀ c ∈ (F : Set M), IsOpen (V c) := fun _ _ ↦ hC_open.inter isOpen_ball
  have hV_ne : ∀ c ∈ (F : Set M), (V c).Nonempty := fun c hc ↦
    ⟨c, hF_sub hc, mem_ball_self hr_pos⟩
  have hV_cov : C = ⋃ c ∈ (F : Set M), V c := by
    ext w
    simp only [V, mem_iUnion, mem_inter_iff, mem_ball, exists_prop]
    refine ⟨fun hwC ↦ ?_, fun ⟨_, _, hwC, _⟩ ↦ hwC⟩
    obtain ⟨c, hcF, hwc⟩ := hF_cov w hwC
    exact ⟨c, hcF, hwC, hwc⟩
  obtain ⟨cx, hcxF, hxcx⟩ := hF_cov x hxC
  obtain ⟨cy, hcyF, hycy⟩ := hF_cov y hyC
  have hrel := TauCeti.reflTransGen_inter_nonempty_of_isOpen_cover
    (hV_cov ▸ hC_conn) hV_open hcxF (hV_ne cx hcxF) hcyF (hV_ne cy hcyF)
  obtain ⟨l, hl_ne, hl_head, hl_last, hl_chain⟩ := exists_list_of_reflTransGen hrel
  have hl_mem : ∀ c ∈ l, c ∈ (F : Set M) := by
    intro c hc
    cases l with
    | nil => exact absurd rfl hl_ne
    | cons a t =>
      cases t with
      | nil =>
        have hacx : a = cx := Option.some.inj hl_head
        have hca : c = a := List.mem_singleton.mp hc
        rw [hca, hacx]; exact hcxF
      | cons b t' =>
        have hrec : ∀ l₀ : List M, l₀.IsChain (fun a b ↦ a ∈ (F : Set M) ∧ b ∈ (F : Set M) ∧
            (V a ∩ V b).Nonempty) → 2 ≤ l₀.length → ∀ z ∈ l₀, z ∈ (F : Set M) := by
          intro l₀ hl₀ hlen z hz
          induction l₀ with
          | nil => simp at hlen
          | cons u vs ih =>
            cases vs with
            | nil => simp at hlen
            | cons v ws =>
              have hch := List.isChain_cons_cons.mp hl₀
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hch.1.1
              · cases ws with
                | nil => rw [List.mem_singleton.mp hz]; exact hch.1.2.1
                | cons w xs => exact ih hch.2 (by simp) hz
        exact hrec (a :: b :: t') hl_chain (by simp) c hc
  obtain ⟨l', hl'_nodup, hl'_ne, hl'_head, hl'_last, hl'_sub, hl'_chain⟩ :=
    exists_nodup_chain_sublist hl_ne hl_chain
  have hl'_mem : ∀ c ∈ l', c ∈ (F : Set M) := fun c hc ↦ hl_mem c (hl'_sub c hc)
  have hl'_card : l'.length ≤ N₀ := by
    have hsub : l'.toFinset ⊆ F := fun c hc ↦ hl'_mem c (List.mem_toFinset.mp hc)
    have h1 := List.toFinset_card_of_nodup hl'_nodup
    exact (h1 ▸ Finset.card_le_card hsub).trans hF_card
  let k_len : ℕ := l'.length
  have hk_pos : 1 ≤ k_len := List.length_pos_of_ne_nil hl'_ne
  let m : ℕ := k_len + 1
  let p : ℕ → M := fun i ↦
    if i = 0 then x
    else if h : i - 1 < k_len then l'[i - 1]'h
    else y
  have hm_le : m ≤ N₀ + 2 := by omega
  have hp0 : p 0 = x := by simp [p]
  have hpm : p m = y := by
    dsimp only [p, m]
    simp
  have hseg : ∀ i < m, dist (p i) (p (i + 1)) < δ * R ∧ p i ∈ C ∧ p (i + 1) ∈ C := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have h0k : 0 < k_len := hk_pos
      have hp1 : p 1 = l'[0]'h0k := by simp [p, h0k]
      have hl0_eq : l'[0]'h0k = cx := by
        have hhd : l'.head? = some cx := hl'_head.trans hl_head
        rw [List.head?_eq_some_head hl'_ne] at hhd
        rw [← List.head_eq_getElem_zero hl'_ne]
        exact Option.some.inj hhd
      rw [hp0, hp1, hl0_eq]
      exact ⟨by linarith, hxC, hF_sub hcxF⟩
    · by_cases hik : i = k_len
      · subst hik
        have hkm1 : k_len - 1 < k_len := Nat.sub_lt hk_pos one_pos
        have hp_k : p k_len = l'[k_len - 1]'hkm1 := by
          simp [p, show k_len ≠ 0 by omega, hkm1]
        have hp_kp1 : p (k_len + 1) = y := hpm
        have hlast_eq : l'[k_len - 1]'hkm1 = cy := by
          have hlst : l'.getLast? = some cy := hl'_last.trans hl_last
          rw [List.getLast?_eq_some_getLast hl'_ne] at hlst
          rw [← List.getLast_eq_getElem hl'_ne]
          exact Option.some.inj hlst
        rw [hp_k, hp_kp1, hlast_eq]
        exact ⟨by rw [dist_comm]; linarith, hF_sub hcyF, hyC⟩
      · have hi1 : i - 1 < k_len := by omega
        have hi2 : i < k_len := by omega
        have hp_i : p i = l'[i - 1]'hi1 := by simp [p, hi0, hi1]
        have hp_ip1 : p (i + 1) = l'[i]'hi2 := by
          simp [p, hi2]
        have hchain_i := (List.isChain_iff_getElem.mp hl'_chain) (i - 1) (by omega)
        have hidx : (i - 1) + 1 = i := by omega
        have hchain_i' : l'[i - 1]'hi1 ∈ (F : Set M) ∧ l'[i]'hi2 ∈ (F : Set M) ∧
            (V (l'[i - 1]'hi1) ∩ V (l'[i]'hi2)).Nonempty := by
          simpa only [hidx] using hchain_i
        obtain ⟨_, _, w, hw1, hw2⟩ := hchain_i'
        have hw_dist : dist (p i) (p (i + 1)) < δ * R := by
          rw [hp_i, hp_ip1]
          have hd1 : dist (l'[i - 1]'hi1) w < δ * R / 2 := by
            rw [dist_comm]; exact mem_ball.mp hw1.2
          have hd2 : dist w (l'[i]'hi2) < δ * R / 2 := mem_ball.mp hw2.2
          linarith [dist_triangle (l'[i - 1]'hi1) w (l'[i]'hi2)]
        refine ⟨hw_dist, ?_, ?_⟩
        · rw [hp_i]; exact hF_sub (hl'_mem _ (List.getElem_mem hi1))
        · rw [hp_ip1]; exact hF_sub (hl'_mem _ (List.getElem_mem hi2))
  refine ⟨m, p, hm_le, hp0, hpm, fun i hi ↦ ?_⟩
  obtain ⟨hdist_lt, hpi_C, hpip1_C⟩ := hseg i hi
  obtain ⟨γ, hγ_geo, hγ0, hγ1, hγ_len, hγ_sub⟩ :=
    exists_isGeodesicCurveOn_Icc_pathELength_eq_edist
      (expDomain_eq_univ_of_completeSpace (I := I) (p i)) (p (i + 1))
  refine ⟨γ, hγ_geo, hγ0, hγ1, hγ_len, hdist_lt.le.trans (by linarith), fun t ht ↦ ?_⟩
  have hdist_γ : dist (p i) (γ t) ≤ dist (p i) (p (i + 1)) := by
    have hed : edist (γ 0) (γ t) ≤ edist (γ 0) (γ 1) := by
      rw [← hγ_sub 0 (left_mem_Icc.mpr zero_le_one) t ht ht.1,
        ← hγ_sub 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one) zero_le_one]
      exact pathELength_mono le_rfl ht.2
    rw [hγ0, hγ1, edist_dist, edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed
  have hpi_U := connectedComponentIn_subset U q hpi_C
  have hpi_lt : dist o (p i) < 6 * R := by simpa only [mem_ball, dist_comm] using hpi_U.1
  have hpi_ge : 2 * δ * R < dist o (p i) := by
    have hnb : p i ∉ Metric.closedBall o (2 * δ * R) := hpi_U.2
    rw [mem_closedBall, dist_comm, not_le] at hnb
    exact hnb
  have htri1 : dist o (γ t) ≤ dist o (p i) + dist (p i) (γ t) := dist_triangle _ _ _
  have htri2 : dist o (p i) ≤ dist o (γ t) + dist (γ t) (p i) := dist_triangle _ _ _
  rw [dist_comm (γ t) (p i)] at htri2
  exact ⟨by linarith, by nlinarith⟩

/-- **Minerbe–Abresch–Gromoll annular oscillation bound**:
on a complete noncompact boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`
satisfying `C_vol * (t / s) ^ b ≤ Vol(B(o, t)) / Vol(B(o, s))` (`b > 1`), there exist constants
`k > 1`, `c_in ∈ (0, k⁻¹]`, and `L > 0` such that for every `R > 0`, every `C¹` function
`f : M → ℝ` with `‖mgradient I f z‖ ≤ M_grad` (`0 ≤ M_grad`) on the annulus
`{z | c_in * R ≤ dist o z ∧ dist o z ≤ 7 * R}`, and every `x, y` in
`closedBall o R \ ball o (k⁻¹ * R)`, `|f y - f x| ≤ L * R * M_grad`. -/
theorem abs_sub_le_of_norm_mgradient_le_on_annulus [NoncompactSpace M] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (hRic : ∀ (x : M) (w : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (o : M) {C_vol b : ℝ} (hC : 0 < C_vol) (hb : 1 < b)
    (hvol : ∀ s t : ℝ, 0 < s → s ≤ t →
      C_vol * (t / s) ^ b ≤
        (TauCeti.riemannianVolume I M).real (Metric.ball o t) /
          (TauCeti.riemannianVolume I M).real (Metric.ball o s)) :
    ∃ (k c_in L : ℝ), 1 < k ∧ 0 < c_in ∧ c_in ≤ k⁻¹ ∧ 0 < L ∧
      ∀ {R : ℝ}, 0 < R → ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 f →
        ∀ {M_grad : ℝ}, 0 ≤ M_grad →
          (∀ z : M, c_in * R ≤ dist o z → dist o z ≤ 7 * R → ‖mgradient I f z‖ ≤ M_grad) →
          ∀ x ∈ Metric.closedBall o R \ Metric.ball o (k⁻¹ * R),
            ∀ y ∈ Metric.closedBall o R \ Metric.ball o (k⁻¹ * R),
              |f y - f x| ≤ L * R * M_grad := by
  obtain ⟨k, c_in, r_step, N_chain, hk, hc_pos, hc_le, hr_pos, hchain⟩ :=
    exists_annular_geodesic_chain_of_volume_growth hdim hn hRic o hC hb hvol
  let L : ℝ := ((N_chain : ℝ) + 1) * r_step
  refine ⟨k, c_in, L, hk, hc_pos, hc_le, by positivity, ?_⟩
  intro R hR f hf M_grad hM hgrad x hx y hy
  obtain ⟨m, p, hm_le, hp0, hpm, hseg⟩ := hchain hR x hx y hy
  have hstep : ∀ i < m, |f (p (i + 1)) - f (p i)| ≤ r_step * R * M_grad := fun i hi ↦ by
    obtain ⟨γ, hγ_geo, hγ0, hγ1, hγ_len, hdist_le, hγ_ann⟩ := hseg i hi
    have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) := hγ_geo.contMDiffOn.of_le (by simp)
    have hcont : ContinuousOn (f ∘ γ) (Icc (0 : ℝ) 1) :=
      (hf.continuous.continuousOn).comp hγ_geo.continuousOn (mapsTo_univ _ _)
    have hderiv_at : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (f ∘ γ) (mvfderiv I f (γ t) (curveVelocityWithin I γ (Icc 0 1) t)) t := by
      intro t ht
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hγ_at : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
        ((hγ_c1.contMDiffAt hnhds).mdifferentiableAt one_ne_zero)
      have hf_at := (hf (γ t)).mdifferentiableAt one_ne_zero
      have hcomp := hasDerivAt_comp_curve hf_at (hasMFDerivAt_curveVelocity hγ_at)
      rwa [curveVelocityWithin_of_mem_nhds hnhds]
    have hderiv_cont : ContinuousOn
        (fun t ↦ mvfderiv I f (γ t) (curveVelocityWithin I γ (Icc 0 1) t)) (Icc 0 1) := by
      have hvel_cont : ContinuousOn
          (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocityWithin I γ (Icc 0 1) t)) (Icc 0 1) :=
        (ContMDiffOn.continuousOn_curveVelocityLiftWithin hγ_c1
          (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn).congr
          fun t _ ↦ (curveVelocityLiftWithin_apply γ _ t).symm
      let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
      have hgr_cont : Continuous (fun z : M ↦ TotalSpace.mk' E z (mgradient I f z)) :=
        (contMDiff_mgradient (n := 0) hf).continuous
      have hinner_cont := continuousOn_inner_sectionAlong
        (hgr_cont.comp_continuousOn hγ_geo.continuousOn) hvel_cont
      exact hinner_cont.congr fun t _ ↦ (inner_mgradient _).symm
    have hderiv_int : IntervalIntegrable
        (fun t ↦ mvfderiv I f (γ t) (curveVelocityWithin I γ (Icc 0 1) t)) volume 0 1 :=
      hderiv_cont.intervalIntegrable_of_Icc zero_le_one
    have hftc : (f ∘ γ) 1 - (f ∘ γ) 0 =
        ∫ t in (0 : ℝ)..1, mvfderiv I f (γ t) (curveVelocityWithin I γ (Icc 0 1) t) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv_at
        hderiv_int).symm
    have hspeed_cont : ContinuousOn (fun t ↦ ‖curveVelocityWithin I γ (Icc 0 1) t‖) (Icc 0 1) :=
      hγ_c1.continuousOn_norm_curveVelocityWithin (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
    have hspeed_int : IntervalIntegrable (fun t ↦ ‖curveVelocityWithin I γ (Icc 0 1) t‖)
        volume 0 1 := hspeed_cont.intervalIntegrable_of_Icc zero_le_one
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖mvfderiv I f (γ t) (curveVelocityWithin I γ (Icc 0 1) t)‖ ≤
          M_grad * ‖curveVelocityWithin I γ (Icc 0 1) t‖ := fun t ht ↦ by
      have hann := hγ_ann t ht
      calc ‖mvfderiv I f (γ t) (curveVelocityWithin I γ (Icc 0 1) t)‖
          ≤ ‖mvfderiv I f (γ t)‖ * ‖curveVelocityWithin I γ (Icc 0 1) t‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖mgradient I f (γ t)‖ * ‖curveVelocityWithin I γ (Icc 0 1) t‖ := by
            rw [norm_mgradient_eq_norm_mvfderiv]
        _ ≤ M_grad * ‖curveVelocityWithin I γ (Icc 0 1) t‖ :=
            mul_le_mul_of_nonneg_right (hgrad (γ t) hann.1 hann.2) (norm_nonneg _)
    have hlen_real : ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I γ (Icc 0 1) t‖ =
        dist (p i) (p (i + 1)) := by
      have h1 := hγ_c1.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl
      rw [hγ_len, edist_dist] at h1
      have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖curveVelocityWithin I γ (Icc 0 1) t‖ :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
      exact ((ENNReal.ofReal_eq_ofReal_iff dist_nonneg hint_nn).mp h1).symm
    have hnorm_int : |f (p (i + 1)) - f (p i)| ≤
        ∫ t in (0 : ℝ)..1, M_grad * ‖curveVelocityWithin I γ (Icc 0 1) t‖ := by
      rw [← hγ1, ← hγ0]
      change ‖(f ∘ γ) 1 - (f ∘ γ) 0‖ ≤ _
      rw [hftc]
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      exact intervalIntegral.integral_mono_on zero_le_one hderiv_int.norm
        (hspeed_int.const_mul M_grad) fun t ht ↦ hbd t ht
    rw [intervalIntegral.integral_const_mul, hlen_real] at hnorm_int
    exact hnorm_int.trans (by rw [mul_comm M_grad]; exact mul_le_mul_of_nonneg_right hdist_le hM)
  have hsum_tri : |f (p m) - f (p 0)| ≤ ∑ i ∈ Finset.range m, |f (p (i + 1)) - f (p i)| := by
    have haux : ∀ k : ℕ, |f (p k) - f (p 0)| ≤ ∑ i ∈ Finset.range k, |f (p (i + 1)) - f (p i)| := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have htri : |f (p (j + 1)) - f (p 0)| ≤
            |f (p (j + 1)) - f (p j)| + |f (p j) - f (p 0)| := abs_sub_le _ _ _
        linarith
    exact haux m
  rw [hp0, hpm] at hsum_tri
  calc |f y - f x|
      ≤ ∑ i ∈ Finset.range m, |f (p (i + 1)) - f (p i)| := hsum_tri
    _ ≤ ∑ _ ∈ Finset.range m, (r_step * R * M_grad) :=
        Finset.sum_le_sum fun i hi ↦ hstep i (Finset.mem_range.mp hi)
    _ = (m : ℝ) * (r_step * R * M_grad) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((N_chain : ℝ) + 1) * (r_step * R * M_grad) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (hm_le.trans (Nat.le_succ N_chain))
    _ = L * R * M_grad := by dsimp only [L]; ring

end AnnularPathLength

/-! ### 2. Concrete Euclidean and One-Dimensional Sharpness Witnesses -/

section ComparisonWitnesses

private lemma riemannianVolume_euclideanSpace_eq_volume' (n : ℕ) :
    TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) =
      volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine Measure.ext fun s hs ↦ ?_
  have hcov := b.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓘(ℝ, E)) (M := E) rfl (f := id)
    hs injective_id.injOn (fun _ _ ↦ mdifferentiableAt_id) (fun _ ↦ 1)
  have hjac (x : E) : TauCeti.riemannianJacobian (I := 𝓘(ℝ, E)) b (@id E) x = 1 := by
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    have hgram : Matrix.gram ℝ (fun i : Fin n ↦
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (@id E) x (b i)) = 1 := by
      ext i j
      rw [Matrix.gram_apply, Matrix.one_apply, mfderiv_id]
      exact (orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j
    rw [hgram, Matrix.det_one, Real.sqrt_one]
  simp only [image_id, setLIntegral_one, mul_one] at hcov
  rw [hcov, setLIntegral_congr_fun hs (fun x _ ↦ by rw [hjac x, ENNReal.ofReal_one]),
    setLIntegral_one, OrthonormalBasis.addHaar_eq_volume]

/-- **Concrete Euclidean positive witness for the Minerbe–Abresch–Gromoll annular oscillation
bound**: `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) satisfies the `b = n > 1` volume-growth hypothesis
with `C_vol = 1`, hence satisfies the conclusion of
`abs_sub_le_of_norm_mgradient_le_on_annulus` at `o = 0`. -/
theorem exists_annular_oscillation_bound_euclideanSpace {n : ℕ} (hn : 2 ≤ n) :
    let E := EuclideanSpace ℝ (Fin n)
    let _ : IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ω)
    ∃ (k c_in L : ℝ), 1 < k ∧ 0 < c_in ∧ c_in ≤ k⁻¹ ∧ 0 < L ∧
      ∀ {R : ℝ}, 0 < R → ∀ {f : E → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f →
        ∀ {M_grad : ℝ}, 0 ≤ M_grad →
          (∀ z : E, c_in * R ≤ dist 0 z → dist 0 z ≤ 7 * R →
            ‖mgradient 𝓘(ℝ, E) f z‖ ≤ M_grad) →
          ∀ x ∈ Metric.closedBall (0 : E) R \ Metric.ball (0 : E) (k⁻¹ * R),
            ∀ y ∈ Metric.closedBall (0 : E) R \ Metric.ball (0 : E) (k⁻¹ * R),
              |f y - f x| ≤ L * R * M_grad := by
  let E := EuclideanSpace ℝ (Fin n)
  let _ : IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ω)
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; omega)
  have _ : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
  have hRic : ∀ (x : E) (w : TangentSpace 𝓘(ℝ, E) x),
      0 ≤ (leviCivitaConnection 𝓘(ℝ, E) E).ricciTensor x w w := fun x w ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space]
    simp
  have hvol : ∀ s t : ℝ, 0 < s → s ≤ t →
      (1 : ℝ) * (t / s) ^ (n : ℝ) ≤
        (TauCeti.riemannianVolume 𝓘(ℝ, E) E).real (Metric.ball (0 : E) t) /
          (TauCeti.riemannianVolume 𝓘(ℝ, E) E).real (Metric.ball (0 : E) s) := by
    intro s t hs hst
    have ht : 0 < t := hs.trans_le hst
    rw [riemannianVolume_euclideanSpace_eq_volume' n, Measure.real, Measure.real,
      Measure.addHaar_ball_center volume (0 : E) t,
      Measure.addHaar_ball_center volume (0 : E) s,
      ← modelBallVolume_zero_curvature (by omega) ht.le,
      ← modelBallVolume_zero_curvature (by omega) hs.le,
      modelBallVolume_zero_eq (by omega) ht.le,
      modelBallVolume_zero_eq (by omega) hs.le]
    have hω : unitSphereVolume n / (n : ℝ) ≠ 0 :=
      div_ne_zero (unitSphereVolume_pos (by omega)).ne'
        (by exact_mod_cast (show n ≠ 0 by omega))
    rw [mul_div_mul_left _ _ hω, one_mul, Real.rpow_natCast, div_pow]
  exact abs_sub_le_of_norm_mgradient_le_on_annulus (I := 𝓘(ℝ, E))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) hn hRic 0 zero_lt_one
    (by exact_mod_cast (by omega : 1 < n)) hvol

/-- **Sharpness witness (`n = 1`, `b = 1`)**: on `ℝ`, the annular oscillation bound fails for every
`k > 1`, `0 < c_in ≤ k⁻¹`, and `L > 0` because removing `{|z| < c_in * R}` disconnects `ℝ` into
`(-∞, 0)` and `(0, ∞)`. -/
theorem not_annular_oscillation_bound_real :
    ¬ ∃ (k c_in L : ℝ), 1 < k ∧ 0 < c_in ∧ c_in ≤ k⁻¹ ∧ 0 < L ∧
      ∀ {R : ℝ}, 0 < R → ∀ {f : ℝ → ℝ}, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f →
        ∀ {M_grad : ℝ}, 0 ≤ M_grad →
          (∀ z : ℝ, c_in * R ≤ dist 0 z → dist 0 z ≤ 7 * R →
            ‖mgradient 𝓘(ℝ) f z‖ ≤ M_grad) →
          ∀ x ∈ Metric.closedBall (0 : ℝ) R \ Metric.ball (0 : ℝ) (k⁻¹ * R),
            ∀ y ∈ Metric.closedBall (0 : ℝ) R \ Metric.ball (0 : ℝ) (k⁻¹ * R),
              |f y - f x| ≤ L * R * M_grad := by
  rintro ⟨k, c_in, L, hk, hc_pos, hc_le, hL_pos, hbound⟩
  let f : ℝ → ℝ := fun x ↦ (L + 1) * Real.smoothTransition (x / (c_in / 2) + 1 / 2)
  have hf_sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 f := by
    have hc : ContDiff ℝ 1 f :=
      contDiff_const.mul ((Real.smoothTransition.contDiff (n := (1 : ℕ))).comp
        ((contDiff_id.div_const (c_in / 2)).add contDiff_const))
    exact hc.contMDiff
  have hf_zero : ∀ z : ℝ, z ≤ -(c_in / 2) → f z = 0 := fun z hz ↦ by
    dsimp only [f]
    have harg : z / (c_in / 2) + 1 / 2 ≤ 0 := by
      have h1 : z / (c_in / 2) ≤ -1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos harg, mul_zero]
  have hf_one : ∀ z : ℝ, c_in / 2 ≤ z → f z = L + 1 := fun z hz ↦ by
    dsimp only [f]
    have harg : 1 ≤ z / (c_in / 2) + 1 / 2 := by
      have h1 : 1 ≤ z / (c_in / 2) := (one_le_div (by positivity)).mpr (by linarith)
      linarith
    rw [Real.smoothTransition.one_of_one_le harg, mul_one]
  have hgrad0 : ∀ z : ℝ, c_in * 1 ≤ dist 0 z → dist 0 z ≤ 7 * 1 →
      ‖mgradient 𝓘(ℝ) f z‖ ≤ 0 := fun z hz_ge _ ↦ by
    have hz_abs : c_in ≤ |z| := by
      simpa only [mul_one, Real.dist_eq, zero_sub, abs_neg] using hz_ge
    have hev : (f =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ)) ∨ (f =ᶠ[𝓝 z] fun _ ↦ (L + 1 : ℝ)) := by
      rcases le_or_gt 0 z with hz0 | hz0
      · right
        have hz_gt : c_in / 2 < z := by rw [abs_of_nonneg hz0] at hz_abs; linarith
        exact (lt_mem_nhds hz_gt).mono fun w hw ↦ hf_one w (le_of_lt (mem_Ioi.mp hw))
      · left
        have hz_lt : z < -(c_in / 2) := by rw [abs_of_neg hz0] at hz_abs; linarith
        exact (gt_mem_nhds hz_lt).mono fun w hw ↦ hf_zero w (le_of_lt (mem_Iio.mp hw))
    have hgr0 : mgradient 𝓘(ℝ) f z = 0 := by
      rw [mgradient_def]
      rcases hev with hev0 | hev1
      · have hmv : mvfderiv 𝓘(ℝ) f z = 0 := by
          rw [hev0.mvfderiv_eq]
          simp
        rw [hmv, map_zero]
      · have hmv : mvfderiv 𝓘(ℝ) f z = 0 := by
          rw [hev1.mvfderiv_eq]
          simp
        rw [hmv, map_zero]
    rw [hgr0, norm_zero]
  have hk_inv_lt : k⁻¹ * 1 < 1 := by
    rw [mul_one]
    exact inv_lt_one_of_one_lt₀ hk
  have hx_mem : (-1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 \ Metric.ball (0 : ℝ) (k⁻¹ * 1) := by
    refine ⟨by simp, fun hmem ↦ ?_⟩
    rw [mem_ball, Real.dist_eq] at hmem
    norm_num at hmem
    linarith
  have hy_mem : (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 \ Metric.ball (0 : ℝ) (k⁻¹ * 1) := by
    refine ⟨by simp, fun hmem ↦ ?_⟩
    rw [mem_ball, Real.dist_eq] at hmem
    norm_num at hmem
    linarith
  have h_osc := hbound zero_lt_one hf_sm le_rfl hgrad0 (-1) hx_mem 1 hy_mem
  have hc_le1 : c_in < 1 := hc_le.trans_lt (inv_lt_one_of_one_lt₀ hk)
  have hf_m1 : f (-1) = 0 := hf_zero (-1) (by linarith)
  have hf_p1 : f 1 = L + 1 := hf_one 1 (by linarith)
  rw [hf_p1, hf_m1, sub_zero, mul_zero, abs_of_pos (by linarith)] at h_osc
  linarith

end ComparisonWitnesses

end TauCeti.Manifold
