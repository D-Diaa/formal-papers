module

public import PaperLib.Analysis.BoundaryGreen.BallBetaIntegral
public import PaperLib.Analysis.BoundaryGreen.DirichletGreenSymmetry

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Green Representation Formula and Unit-Ball Torsion

This module establishes the Green representation formula $u(x) = \mathcal{G}_\Omega(-\Delta u)(x)$
and the exact unit-ball torsion identity $\mathcal{G}_{B_1(0)} 1 = w_0$ on bounded $C^2$ domains
$\Omega \subset \mathbb{R}^N$ ($N \ge 1$).

## Main declarations

* `TauCeti.PDE.dirichletGreenOp_neg_laplacian_eq`: Green representation formula
  $u(x) = \mathcal{G}_\Omega(-\Delta u)(x)$ for $u \in C^2(\Omega) \cap C(\overline{\Omega})$
  vanishing on $\partial\Omega$ with either $-\Delta u \ge 0$ on $\Omega$ or
  $\rho\,\Delta u \in L^1(\Omega)$.
* `TauCeti.PDE.dirichletGreenOp_unitBall_one`: unit-ball Green potential evaluation
  $\mathcal{G}_{B_1(0)} 1 = w_0$.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open PaperLib.PDE
open scoped ContDiff ENNReal Gradient Interval NNReal RealInnerProductSpace

/-! ### 1. Green Representation Formula and Unit-Ball Torsion -/

section Representation

private lemma nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma continuousOn_gradient_of_contDiffOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (∇ u) Ω := by
  have h1 : ContinuousOn (fderiv ℝ u) Ω := by
    intro z hz
    obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_tsupp⟩ :=
      (isCompact_singleton (x := z)).exists_contDiff_cutoff hΩ (singleton_subset_iff.mpr hz)
    have h_ext : ContDiff ℝ 2 (fun y ↦ u y * ψ y) :=
      (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hu
        (hψ_cd.of_le (by simp)).contDiffOn hΩ hψ_tsupp
    have hev : fderiv ℝ (fun y ↦ u y * ψ y) =ᶠ[𝓝 z] fderiv ℝ u := by
      have hψ1 : ∀ᶠ y in 𝓝 z, ψ =ᶠ[𝓝 y] 1 :=
        eventually_eventually_nhds.mpr (mem_interior_iff_mem_nhds.mp (hψ_one (mem_singleton z)))
      filter_upwards [hψ1] with y hy
      have hu_eq : (fun w ↦ u w * ψ w) =ᶠ[𝓝 y] u := by
        filter_upwards [hy] with w hw; simp [hw]
      exact hu_eq.fderiv_eq
    exact ((h_ext.continuous_fderiv two_ne_zero).continuousAt.congr_of_eventuallyEq
      hev.symm).continuousWithinAt
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn h1

private lemma continuousOn_laplacian_of_contDiffOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (Δ u) Ω := by
  intro z hz
  obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_tsupp⟩ :=
    (isCompact_singleton (x := z)).exists_contDiff_cutoff hΩ (singleton_subset_iff.mpr hz)
  have h_ext : ContDiff ℝ 2 (fun y ↦ u y * ψ y) :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hu
      (hψ_cd.of_le (by simp)).contDiffOn hΩ hψ_tsupp
  have hev : (fun y ↦ u y * ψ y) =ᶠ[𝓝 z] u := by
    have hψ1 : ψ =ᶠ[𝓝 z] 1 := mem_interior_iff_mem_nhds.mp (hψ_one (mem_singleton z))
    filter_upwards [hψ1] with y hy; simp [hy]
  exact ((h_ext.continuous_laplacian).continuousAt.congr_of_eventuallyEq
    (laplacian_congr_nhds hev).symm).continuousWithinAt

private lemma tendsto_sup_abs_boundaryStrip_zero {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu_fr : ∀ z ∈ frontier Ω, u z = 0) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ y ∈ Metric.boundaryStrip Ω r, |u y| ≤ η := by
  by_contra h_no
  push Not at h_no
  have hex : ∀ n : ℕ, ∃ y ∈ Metric.boundaryStrip Ω (1 / ((n : ℝ) + 1)), η < |u y| :=
    fun n ↦ h_no (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hy_strip hy_gt using hex
  obtain ⟨y₀, hy₀_cl, φ, hφ_mono, hφ_lim⟩ :=
    hΩ.isCompact_closure.tendsto_subseq fun n ↦ subset_closure (hy_strip n).1
  have hdist_lim : Tendsto (fun k ↦ Metric.boundaryDist Ω (y (φ k))) atTop
      (𝓝 (Metric.boundaryDist Ω y₀)) :=
    (Metric.continuous_boundaryDist Ω).continuousAt.tendsto.comp hφ_lim
  have hdist_zero : Metric.boundaryDist Ω y₀ = 0 := by
    have hlim0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine le_antisymm ?_ (Metric.boundaryDist_nonneg Ω y₀)
    refine le_of_tendsto_of_tendsto hdist_lim hlim0 (Eventually.of_forall fun k ↦ ?_)
    calc Metric.boundaryDist Ω (y (φ k))
        ≤ 1 / ((φ k : ℝ) + 1) := (Metric.mem_boundaryStrip_iff.mp (hy_strip (φ k))).2.le
      _ ≤ 1 / ((k : ℝ) + 1) := by gcongr; exact_mod_cast hφ_mono.id_le k
  have hy₀_notΩ : y₀ ∉ Ω := fun hy₀Ω ↦ by
    have := Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hy₀Ω
    linarith
  have hy₀_fr : y₀ ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hy₀_cl, hy₀_notΩ⟩
  have hu_lim : Tendsto (fun k ↦ |u (y (φ k))|) atTop (𝓝 |u y₀|) :=
    ((hu_cont y₀ hy₀_cl).norm.tendsto).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun k ↦ subset_closure (hy_strip (φ k)).1))
  have hle_η : η ≤ |u y₀| :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hu_lim
      (Eventually.of_forall fun k ↦ (hy_gt (φ k)).le)
  rw [hu_fr y₀ hy₀_fr, abs_zero] at hle_η
  linarith

private lemma integrable_of_nonneg_tendsto_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {g_n : ℕ → α → ℝ}
    (hg_meas : AEStronglyMeasurable g μ) (hg_nn : ∀ᵐ y ∂μ, 0 ≤ g y)
    (hgn_int : ∀ n, Integrable (g_n n) μ) (hgn_nn : ∀ n, ∀ᵐ y ∂μ, 0 ≤ g_n n y)
    (hgn_lim : ∀ᵐ y ∂μ, Tendsto (fun n ↦ g_n n y) atTop (𝓝 (g y)))
    {M : ℝ} (_hM : 0 ≤ M) (hgn_bd : ∀ n, ∫ y, g_n n y ∂μ ≤ M) :
    Integrable g μ := by
  refine ⟨hg_meas, ?_⟩
  have h_ae : ∀ᵐ y ∂μ, ‖g y‖ₑ = liminf (fun n ↦ ENNReal.ofReal (g_n n y)) atTop := by
    filter_upwards [hg_nn, hgn_lim] with y hy_nn hy_lim
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy_nn]
    exact ((ENNReal.continuous_ofReal.tendsto (g y)).comp hy_lim).liminf_eq.symm
  dsimp [HasFiniteIntegral]
  rw [lintegral_congr_ae h_ae]
  refine (MeasureTheory.lintegral_liminf_le' fun n ↦
    (hgn_int n).aemeasurable.ennreal_ofReal).trans_lt ?_
  have h_le_M : liminf (fun n ↦ ∫⁻ y, ENNReal.ofReal (g_n n y) ∂μ) atTop ≤ ENNReal.ofReal M := by
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hgn_int n) (hgn_nn n)]
    exact ENNReal.ofReal_le_ofReal (hgn_bd n)
  exact h_le_M.trans_lt ENNReal.ofReal_lt_top

private lemma mollifiedGreen_le_on_sphere {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {M_h : ℝ} (hh_bdd : ∀ z ∈ closure Ω, |boundaryGreenCorrector N Ω x z| ≤ M_h)
    {ε : ℝ} (hε : 0 < ε) (hε_lt_quarter : ε < 1 / 4) (hε_lt_dx : ε < Metric.boundaryDist Ω x)
    (hcb_sub : Metric.closedBall x ε ⊆ Ω)
    {y : EuclideanSpace ℝ (Fin N)} (hxy_pos : 0 < ‖x - y‖) (hxy_le : ‖x - y‖ ≤ ε)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ Metric.sphere x ε) :
    mollifiedGreen N Ω ε x z ≤ |fundamentalSolution N (x - y)| + 1 + M_h := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  have hz_norm : ‖x - z‖ = ε := by
    rw [← dist_eq_norm, dist_comm]; exact mem_sphere.mp hz
  have hz_ne : x ≠ z := sub_ne_zero.mp fun h ↦ by rw [h, norm_zero] at hz_norm; linarith
  have hzΩ : z ∈ Ω := hcb_sub (sphere_subset_closedBall hz)
  have hGm_eq_z : mollifiedGreen N Ω ε x z = boundaryGreenKernel N Ω x z := by
    let δ_z : ℝ := min 1 ((Metric.boundaryDist Ω x - ε) / (2 * ε))
    have hδ_z : 0 < δ_z := lt_min zero_lt_one (div_pos (sub_pos.mpr hε_lt_dx) (by positivity))
    let seq : ℕ → EuclideanSpace ℝ (Fin N) :=
      fun n ↦ x + (1 + δ_z / ((n : ℝ) + 2)) • (z - x)
    have hseq_norm : ∀ n, ‖x - seq n‖ = (1 + δ_z / ((n : ℝ) + 2)) * ε := fun n ↦ by
      dsimp only [seq]
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_sub_rev, hz_norm]
    have hseq_gt : ∀ n, ε < ‖x - seq n‖ := fun n ↦ by
      rw [hseq_norm n]
      have hpos : 0 < (δ_z / ((n : ℝ) + 2)) * ε :=
        mul_pos (div_pos hδ_z (by positivity)) hε
      linarith
    have hseq_mem : ∀ n, seq n ∈ Ω := fun n ↦ by
      by_contra hnot
      have h1 : Metric.boundaryDist Ω x ≤ ‖x - seq n‖ := by
        rw [← dist_eq_norm]; exact Metric.boundaryDist_le_dist_of_notMem hnot
      have h2 : δ_z / ((n : ℝ) + 2) ≤ (Metric.boundaryDist Ω x - ε) / (2 * ε) :=
        (div_le_self hδ_z.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
          (min_le_right _ _)
      have h3 : (1 + δ_z / ((n : ℝ) + 2)) * ε ≤ ε + (Metric.boundaryDist Ω x - ε) / 2 := by
        calc (1 + δ_z / ((n : ℝ) + 2)) * ε
            = ε + (δ_z / ((n : ℝ) + 2)) * ε := by ring
          _ ≤ ε + ((Metric.boundaryDist Ω x - ε) / (2 * ε)) * ε := by gcongr
          _ = ε + (Metric.boundaryDist Ω x - ε) / 2 := by field_simp [hε.ne']
      rw [hseq_norm n] at h1
      linarith
    have hseq_lim : Tendsto seq atTop (𝓝 z) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + δ_z / ((n : ℝ) + 2)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have h2 : Tendsto seq atTop (𝓝 (x + ((1 : ℝ) + 0) • (z - x))) :=
        tendsto_const_nhds.add (h1.smul tendsto_const_nhds)
      simpa [seq] using h2
    have h_lhs : Tendsto (fun n ↦ mollifiedGreen N Ω ε x (seq n)) atTop
        (𝓝 (mollifiedGreen N Ω ε x z)) :=
      ((continuousOn_mollifiedGreen hΩ hε hx z (subset_closure hzΩ)).tendsto).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          (Eventually.of_forall fun n ↦ subset_closure (hseq_mem n)))
    have h_rhs : Tendsto (fun n ↦ boundaryGreenKernel N Ω x (seq n)) atTop
        (𝓝 (boundaryGreenKernel N Ω x z)) := by
      have hcont_at : ContinuousAt (boundaryGreenKernel N Ω x) z :=
        ((harmonicOnNhd_boundaryGreenKernel hΩ hx).contDiffOn.continuousOn.continuousAt
          ((hΩ.isOpen.sdiff isClosed_singleton).mem_nhds ⟨hzΩ, Ne.symm hz_ne⟩))
      exact hcont_at.tendsto.comp hseq_lim
    refine tendsto_nhds_unique h_lhs (h_rhs.congr' (Eventually.of_forall fun n ↦ ?_))
    exact (mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist (hN := hN) hε hx
      (hseq_mem n) (hseq_gt n)).symm
  have hfund_z_le : |fundamentalSolution N (x - z)| ≤ |fundamentalSolution N (x - y)| + 1 := by
    rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | rfl | hN3
    · rw [fundamentalSolution_one, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_norm, hz_norm]
      linarith [abs_nonneg (fundamentalSolution 1 (x - y))]
    · rw [fundamentalSolution_two, fundamentalSolution_two, abs_mul, abs_neg,
        abs_mul, abs_neg, hz_norm]
      have hpi : 0 ≤ |1 / (2 * Real.pi)| := abs_nonneg _
      refine (mul_le_mul_of_nonneg_left ?_ hpi).trans (le_add_of_nonneg_right zero_le_one)
      rw [abs_of_neg (Real.log_neg hε (by linarith)),
        abs_of_neg (Real.log_neg hxy_pos (by linarith))]
      exact neg_le_neg (Real.log_le_log hxy_pos hxy_le)
    · rw [fundamentalSolution_of_three_le hN3, fundamentalSolution_of_three_le hN3,
        TauCeti.newtonianKernel_def, TauCeti.newtonianKernel_def, abs_mul, abs_mul, hz_norm,
        abs_of_nonneg (Real.rpow_nonneg hε.le _),
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hN3ℝ : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      have hpow_le : ε ^ (2 - (N : ℝ)) ≤ ‖x - y‖ ^ (2 - (N : ℝ)) :=
        (Real.rpow_le_rpow_iff_of_neg hε hxy_pos (by linarith)).mpr hxy_le
      refine (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)).trans
        (le_add_of_nonneg_right zero_le_one)
  rw [hGm_eq_z, boundaryGreenKernel_eq_sub hx hzΩ hz_ne]
  calc fundamentalSolution N (x - z) - boundaryGreenCorrector N Ω x z
      ≤ |fundamentalSolution N (x - z)| + |boundaryGreenCorrector N Ω x z| := by
        linarith [le_abs_self (fundamentalSolution N (x - z)),
          neg_abs_le (boundaryGreenCorrector N Ω x z)]
    _ ≤ (|fundamentalSolution N (x - y)| + 1) + M_h :=
        add_le_add hfund_z_le (hh_bdd z (subset_closure hzΩ))

private lemma mollifiedGreen_le_fundSol_add {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    ∃ C_g > 0, ∀ {ε : ℝ}, 0 < ε → ε < min (1 / 4) (Metric.boundaryDist Ω x) →
      ∀ {y : EuclideanSpace ℝ (Fin N)}, 0 < ‖x - y‖ → ‖x - y‖ ≤ ε →
        0 ≤ mollifiedGreen N Ω ε x y ∧
          mollifiedGreen N Ω ε x y ≤ C_g * (|fundamentalSolution N (x - y)| + 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨M_h₀, hM_h₀⟩ :=
    hΩ.isCompact_closure.exists_bound_of_continuousOn (continuousOn_boundaryGreenCorrector hΩ hx)
  let M_h : ℝ := max M_h₀ 0 + 1
  have hM_h_pos : 0 < M_h := by dsimp [M_h]; linarith [le_max_right M_h₀ 0]
  have hh_bdd : ∀ z ∈ closure Ω, |boundaryGreenCorrector N Ω x z| ≤ M_h := fun z hz ↦ by
    have h := hM_h₀ z hz
    rw [Real.norm_eq_abs] at h
    dsimp [M_h]
    linarith [le_max_left M_h₀ 0]
  let I_bump : ℝ := ∫ t, unitRadialBump N t
  have hI_pos : 0 < I_bump := integral_unitRadialBump_pos hN
  let c_pow : ℝ := if hN3 : 3 ≤ N then
    ((N : ℝ) * ((N : ℝ) - 2) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ else 1
  have hc_pow_pos : 0 < c_pow := by
    dsimp [c_pow]
    split_ifs with hN3
    · have hN3ℝ : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      have hpos : 0 < (N : ℝ) * ((N : ℝ) - 2) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
        mul_pos (mul_pos (by positivity) (by linarith)) (TauCeti.volume_real_unitBall_pos N)
      exact inv_pos.mpr hpos
    · exact zero_lt_one
  let C_par : ℝ := (I_bump⁻¹ / (2 * (N : ℝ))) * max 1 c_pow⁻¹
  let C_g : ℝ := 1 + M_h + C_par + 1
  have hC_g_pos : 0 < C_g := by dsimp [C_g, C_par]; positivity
  refine ⟨C_g, hC_g_pos, fun {ε} hε hε_lt {y} hxy_pos hxy_le ↦ ?_⟩
  have hε_lt_quarter : ε < 1 / 4 := hε_lt.trans_le (min_le_left _ _)
  have hε_lt_dx : ε < Metric.boundaryDist Ω x := hε_lt.trans_le (min_le_right _ _)
  have hcb_sub : Metric.closedBall x ε ⊆ Ω := fun z hz ↦ by
    by_contra hzΩ
    have hz' := mem_closedBall.mp hz
    rw [dist_comm] at hz'
    have hle : Metric.boundaryDist Ω x ≤ ε :=
      (Metric.boundaryDist_le_dist_of_notMem hzΩ).trans hz'
    linarith
  have hy_cb : y ∈ Metric.closedBall x ε := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact hxy_le
  refine ⟨mollifiedGreen_nonneg hΩ hε hx hε_lt_dx (subset_closure (hcb_sub hy_cb)), ?_⟩
  let M_bd : ℝ := |fundamentalSolution N (x - y)| + 1 + M_h
  have h_sph_bd : ∀ z ∈ Metric.sphere x ε, mollifiedGreen N Ω ε x z ≤ M_bd := fun z hz ↦
    mollifiedGreen_le_on_sphere hN hΩ hx hh_bdd hε hε_lt_quarter hε_lt_dx hcb_sub
      hxy_pos hxy_le hz
  let A_ε : ℝ := I_bump⁻¹ * ε ^ (-(N : ℝ))
  have hA_pos : 0 < A_ε := by dsimp [A_ε]; positivity
  let Φ : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦
    M_bd + A_ε * (ε ^ 2 * ballTorsion N (ε⁻¹ • (w - x)))
  have hΦ_cd : ContDiff ℝ 2 Φ := by
    have h1 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin N) ↦ ε⁻¹ • (w - x)) :=
      (contDiff_const (c := ε⁻¹)).smul (contDiff_id.sub contDiff_const)
    exact contDiff_const.add
      (contDiff_const.mul (contDiff_const.mul (((contDiff_ballTorsion N).of_le (by simp)).comp h1)))
  have hΦ_lap : ∀ w, Δ Φ w = -A_ε := by
    intro w
    have h1_cd : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin N) ↦ ε⁻¹ • (w - x)) :=
      (contDiff_const (c := ε⁻¹)).smul (contDiff_id.sub contDiff_const)
    have h_inner : Δ (fun z : EuclideanSpace ℝ (Fin N) ↦ ballTorsion N (ε⁻¹ • (z - x))) w =
        (ε⁻¹) ^ 2 * (-1) := by
      have h_eq : (fun z : EuclideanSpace ℝ (Fin N) ↦ ballTorsion N (ε⁻¹ • (z - x))) =
          (fun z ↦ (fun u : EuclideanSpace ℝ (Fin N) ↦ ballTorsion N (ε⁻¹ • u)) (z + (-x))) :=
        funext fun z ↦ by simp [sub_eq_add_neg]
      rw [h_eq, congrFun
        (TauCeti.laplacian_comp_add_right
          (fun u : EuclideanSpace ℝ (Fin N) ↦ ballTorsion N (ε⁻¹ • u)) (-x)) w,
        congrFun (TauCeti.laplacian_comp_smul_right ε⁻¹ (ballTorsion N)) (w + -x),
        smul_eq_mul, laplacian_ballTorsion hN]
    have h_bt_at : ContDiffAt ℝ 2
        (fun z : EuclideanSpace ℝ (Fin N) ↦ ballTorsion N (ε⁻¹ • (z - x))) w :=
      (((contDiff_ballTorsion N).of_le (by simp)).comp h1_cd).contDiffAt
    have h_sub : ContDiffAt ℝ 2
        (fun z ↦ A_ε * (ε ^ 2 * ballTorsion N (ε⁻¹ • (z - x)))) w :=
      contDiffAt_const.mul (contDiffAt_const.mul h_bt_at)
    have h_const_lap : Δ (fun _ : EuclideanSpace ℝ (Fin N) ↦ M_bd) w = 0 := by simp
    change Δ ((fun _ : EuclideanSpace ℝ (Fin N) ↦ M_bd) +
      fun z ↦ A_ε * (ε ^ 2 * ballTorsion N (ε⁻¹ • (z - x)))) w = -A_ε
    rw [(contDiffAt_const (c := M_bd)).laplacian_add h_sub, h_const_lap, zero_add]
    have h_smul1 : ContDiffAt ℝ 2 (fun z ↦ ε ^ 2 • ballTorsion N (ε⁻¹ • (z - x))) w :=
      h_bt_at.const_smul _
    have h1 := laplacian_smul A_ε h_smul1
    have h2 := laplacian_smul (ε ^ 2) h_bt_at
    have h_fn_eq : (fun z ↦ A_ε * (ε ^ 2 * ballTorsion N (ε⁻¹ • (z - x)))) =
        (A_ε • fun z ↦ ε ^ 2 • ballTorsion N (ε⁻¹ • (z - x))) := funext fun _ ↦ rfl
    rw [h_fn_eq, h1]
    calc A_ε • Δ (fun z ↦ ε ^ 2 • ballTorsion N (ε⁻¹ • (z - x))) w
        = A_ε • Δ (ε ^ 2 • fun z ↦ ballTorsion N (ε⁻¹ • (z - x))) w := rfl
      _ = A_ε • (ε ^ 2 • Δ (fun z ↦ ballTorsion N (ε⁻¹ • (z - x))) w) := by rw [h2]
      _ = A_ε * (ε ^ 2 * ((ε⁻¹) ^ 2 * -1)) := by simp only [smul_eq_mul, h_inner]
      _ = -A_ε * (ε * ε⁻¹) ^ 2 := by ring
      _ = -A_ε := by rw [mul_inv_cancel₀ hε.ne', one_pow, mul_one]
  have hGm_le_Φ : mollifiedGreen N Ω ε x y ≤ Φ y := by
    refine TauCeti.le_of_laplacian_le_of_le_frontier (isCompact_closedBall x ε)
      ((continuousOn_mollifiedGreen hΩ hε hx).mono (hcb_sub.trans subset_closure))
      hΦ_cd.continuous.continuousOn
      (fun w hw ↦ by
        rw [interior_closedBall x hε.ne'] at hw
        exact (contDiffOn_mollifiedGreen hΩ hε hx).contDiffAt
          (hΩ.isOpen.mem_nhds (hcb_sub (ball_subset_closedBall hw))))
      (fun _ _ ↦ hΦ_cd.contDiffAt)
      (fun w hw ↦ by
        rw [interior_closedBall x hε.ne'] at hw
        have hwΩ : w ∈ Ω := hcb_sub (ball_subset_closedBall hw)
        rw [laplacian_mollifiedGreen hΩ hε hx hwΩ, hΦ_lap w]
        have hrad_le : collarMollifier N ε (x - w) ≤ A_ε := collarMollifier_le hN hε (x - w)
        linarith)
      (fun z hz ↦ by
        rw [frontier_closedBall x hε.ne'] at hz
        have hz_norm : ‖z - x‖ = ε := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
        have htor0 : ballTorsion N (ε⁻¹ • (z - x)) = 0 := by
          rw [ballTorsion_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
            hz_norm, inv_mul_cancel₀ hε.ne', one_pow, sub_self, zero_div]
        dsimp only [Φ]
        rw [htor0, mul_zero, mul_zero, add_zero]
        exact h_sph_bd z hz)
      hy_cb
  have hΦ_y : Φ y ≤ C_g * (|fundamentalSolution N (x - y)| + 1) := by
    have htor_le : ballTorsion N (ε⁻¹ • (y - x)) ≤ 1 / (2 * (N : ℝ)) := by
      rw [ballTorsion_def]
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖ε⁻¹ • (y - x)‖]) (by positivity)
    have h_eps_cancel : ε ^ (-(N : ℝ)) * ε ^ 2 = ε ^ (2 - (N : ℝ)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast ε 2,
        ← Real.rpow_add hε]
      ring_nf
    have h_par_le : A_ε * (ε ^ 2 * ballTorsion N (ε⁻¹ • (y - x))) ≤
        C_par * (|fundamentalSolution N (x - y)| + 1) := by
      calc A_ε * (ε ^ 2 * ballTorsion N (ε⁻¹ • (y - x)))
          ≤ A_ε * (ε ^ 2 * (1 / (2 * (N : ℝ)))) := by gcongr
        _ = (I_bump⁻¹ / (2 * (N : ℝ))) * (ε ^ (-(N : ℝ)) * ε ^ 2) := by
            dsimp [A_ε]; ring
        _ = (I_bump⁻¹ / (2 * (N : ℝ))) * ε ^ (2 - (N : ℝ)) := by rw [h_eps_cancel]
        _ ≤ C_par * (|fundamentalSolution N (x - y)| + 1) := by
            dsimp [C_par]
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_
              (div_nonneg (inv_nonneg.mpr hI_pos.le) (mul_nonneg zero_le_two (Nat.cast_nonneg N)))
            rcases (by omega : N = 1 ∨ N = 2 ∨ 3 ≤ N) with rfl | rfl | hN3
            · rw [show (2 : ℝ) - ((1 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
              have h1 : ε ≤ max 1 c_pow⁻¹ := hε_lt_quarter.le.trans (by norm_num [le_max_left])
              nlinarith [abs_nonneg (fundamentalSolution 1 (x - y))]
            · rw [show (2 : ℝ) - ((2 : ℕ) : ℝ) = 0 by norm_num, Real.rpow_zero]
              have h1 : (1 : ℝ) ≤ max 1 c_pow⁻¹ := le_max_left _ _
              nlinarith [abs_nonneg (fundamentalSolution 2 (x - y))]
            · have hN3ℝ : (3 : ℝ) ≤ N := by exact_mod_cast hN3
              have hpow_le : ε ^ (2 - (N : ℝ)) ≤ ‖x - y‖ ^ (2 - (N : ℝ)) :=
                (Real.rpow_le_rpow_iff_of_neg hε hxy_pos (by linarith)).mpr hxy_le
              have hc_eq : c_pow = ((N : ℝ) * ((N : ℝ) - 2) *
                  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ := by
                simp [c_pow, hN3]
              have hfund_eq : |fundamentalSolution N (x - y)| =
                  c_pow * ‖x - y‖ ^ (2 - (N : ℝ)) := by
                rw [fundamentalSolution_of_three_le hN3, TauCeti.newtonianKernel_def, ← hc_eq,
                  abs_mul, abs_of_pos hc_pow_pos,
                  abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              have h_rel : ε ^ (2 - (N : ℝ)) ≤ c_pow⁻¹ * |fundamentalSolution N (x - y)| := by
                rw [hfund_eq, inv_mul_cancel_left₀ hc_pow_pos.ne']
                exact hpow_le
              have h_max : c_pow⁻¹ ≤ max 1 c_pow⁻¹ := le_max_right _ _
              nlinarith [abs_nonneg (fundamentalSolution N (x - y)), inv_nonneg.mpr hc_pow_pos.le]
    dsimp only [Φ, M_bd, C_g]
    nlinarith [abs_nonneg (fundamentalSolution N (x - y)), hM_h_pos, hC_g_pos]
  exact hGm_le_Φ.trans hΦ_y

private lemma mollifiedGreen_cut_ibp {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    {ε : ℝ} (hε_pos : 0 < ε)
    {δ₀ C_g C_Δ : ℝ} (hC_g : 0 < C_g) (hC_Δ : 0 < C_Δ)
    (hcut : ∀ {δ : ℝ}, 0 < δ → δ < δ₀ → ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ y, χ y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Ω \ Metric.boundaryStrip Ω δ, χ y = 1) ∧
      (∀ y ∉ Ω, χ y = 0) ∧
      (∀ y ∈ Ω, ‖fderiv ℝ χ y‖ ≤ C_g / δ) ∧
      (∀ y ∈ Metric.boundaryStrip Ω δ,
        ‖fderiv ℝ χ y‖ ≤ C_g / δ ∧ |Δ χ y| ≤ C_Δ / δ ^ 2))
    {δ : ℝ} (hδ_pos : 0 < δ) (h2δ_lt_δ₀ : 2 * δ < δ₀)
    (h2δ_lt_dx : 2 * δ < Metric.boundaryDist Ω x - ε) :
    ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 χ ∧
      (∀ y, χ y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Ω \ Metric.boundaryStrip Ω (4 * δ), χ y = 1) ∧
      (∀ y ∈ Metric.boundaryStrip Ω (4 * δ),
        ‖∇ χ y‖ ≤ C_g / δ ∧ |Δ χ y| ≤ C_Δ / δ ^ 2) ∧
      IntegrableOn (fun y ↦ χ y * (mollifiedGreen N Ω ε x y * (-Δ u y))) Ω volume ∧
      (∫ y in Ω, χ y * (mollifiedGreen N Ω ε x y * (-Δ u y))) +
        (∫ y in Metric.boundaryStrip Ω (4 * δ),
          u y * (2 * ⟪∇ (mollifiedGreen N Ω ε x) y, ∇ χ y⟫_ℝ +
            mollifiedGreen N Ω ε x y * Δ χ y)) =
        ∫ y, u y * collarMollifier N ε (x - y) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  let G_m := mollifiedGreen N Ω ε x
  have hGm_cd := contDiffOn_mollifiedGreen hΩ hε_pos hx
  obtain ⟨χ, hχ_cd, hχ_cpt, hχ_tsupp, hχ_rng, hχ_one, _, hχ_grad, hχ_strip⟩ :=
    hcut (by linarith) h2δ_lt_δ₀
  obtain ⟨ψ, hψ_cd, _, hψ_one, hψ_cpt, hψ_tsupp⟩ :=
    hχ_cpt.exists_contDiff_cutoff hΩ.isOpen hχ_tsupp
  let u_ext : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y * ψ y
  let v_ext : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ G_m y * ψ y
  let w_1 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ G_m y * χ y
  let w_2 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y * χ y
  let uv_ext : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u_ext y * v_ext y
  have hu_ext_cd : ContDiff ℝ 2 u_ext :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hu_cd
      (hψ_cd.of_le (by simp)).contDiffOn hΩ.isOpen hψ_tsupp
  have hv_ext_cd : ContDiff ℝ 2 v_ext :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hGm_cd
      (hψ_cd.of_le (by simp)).contDiffOn hΩ.isOpen hψ_tsupp
  have hw1_cd : ContDiff ℝ 2 w_1 :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hGm_cd
      hχ_cd.contDiffOn hΩ.isOpen hχ_tsupp
  have hw2_cd : ContDiff ℝ 2 w_2 :=
    (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hu_cd
      hχ_cd.contDiffOn hΩ.isOpen hχ_tsupp
  have huv_cd : ContDiff ℝ 2 uv_ext := hu_ext_cd.mul hv_ext_cd
  have huv_cpt : HasCompactSupport uv_ext := by
    change IsCompact (tsupport uv_ext)
    refine hψ_cpt.isCompact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy ↦ ?_) isClosed_closure)
    by_contra hnot
    have hψ0 : ψ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).self_of_nhds
    exact hy (by simp [uv_ext, u_ext, v_ext, hψ0])
  have hg1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
    (μ := volume) (hu_ext_cd.of_le (by simp)) (hw1_cd.of_le (by simp)) hχ_cpt.mul_left
  have hg2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
    (μ := volume) (hv_ext_cd.of_le (by simp)) (hw2_cd.of_le (by simp)) hχ_cpt.mul_left
  have hg3 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
    (μ := volume) (hχ_cd.of_le (by simp)) (huv_cd.of_le (by simp)) huv_cpt
  have hψ_on_ts : ∀ y ∈ tsupport χ, ψ =ᶠ[𝓝 y] 1 := fun y hy ↦
    mem_interior_iff_mem_nhds.mp (hψ_one hy)
  have hχ_one_4 : ∀ y ∈ Ω \ Metric.boundaryStrip Ω (4 * δ), χ =ᶠ[𝓝 y] 1 := by
    intro y hy
    have hyd : 4 * δ ≤ Metric.boundaryDist Ω y := by
      by_contra hlt
      push Not at hlt
      exact hy.2 (Metric.mem_boundaryStrip_iff.mpr ⟨hy.1, hlt⟩)
    filter_upwards [Metric.ball_mem_nhds y hδ_pos] with w hw
    have hlip := Metric.abs_boundaryDist_sub_le Ω w y
    have hwd_pos : 0 < Metric.boundaryDist Ω w := by
      rw [mem_ball] at hw
      linarith [(abs_le.mp hlip).1]
    have hwΩ : w ∈ Ω := by
      by_contra hwΩ
      have := Metric.boundaryDist_eq_zero_of_notMem hwΩ
      linarith
    have hw_not_s : w ∉ Metric.boundaryStrip Ω (2 * δ) := fun hws ↦ by
      rw [mem_ball] at hw
      have hwd_lt := (Metric.mem_boundaryStrip_iff.mp hws).2
      linarith [(abs_le.mp hlip).1]
    exact hχ_one w ⟨hwΩ, hw_not_s⟩
  have hχ_bounds : ∀ y ∈ Metric.boundaryStrip Ω (4 * δ),
      ‖∇ χ y‖ ≤ C_g / δ ∧ |Δ χ y| ≤ C_Δ / δ ^ 2 := by
    intro y hy
    have hgrad_eq : ‖∇ χ y‖ = ‖fderiv ℝ χ y‖ := by simp [gradient]
    have hg_le : ‖∇ χ y‖ ≤ C_g / δ := by
      rw [hgrad_eq]
      exact (hχ_grad y hy.1).trans (div_le_div_of_nonneg_left hC_g.le hδ_pos (by linarith))
    refine ⟨hg_le, ?_⟩
    rcases lt_trichotomy (Metric.boundaryDist Ω y) (2 * δ) with hlt | heq | hgt
    · have hys2 : y ∈ Metric.boundaryStrip Ω (2 * δ) :=
        Metric.mem_boundaryStrip_iff.mpr ⟨hy.1, hlt⟩
      exact (hχ_strip y hys2).2.trans
        (div_le_div_of_nonneg_left hC_Δ.le (sq_pos_of_pos hδ_pos) (by nlinarith))
    · let K_c : Set (EuclideanSpace ℝ (Fin N)) := Metric.closedBall y (2 * δ + 1) ∩ Ωᶜ
      have hKc_cpt : IsCompact K_c :=
        (isCompact_closedBall y (2 * δ + 1)).inter_right hΩ.isOpen.isClosed_compl
      have hne_c : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ.ne_univ
      have hKc_ne : K_c.Nonempty := by
        have hlt_inf : Metric.infDist y Ωᶜ < 2 * δ + 1 := by
          change Metric.boundaryDist Ω y < 2 * δ + 1; linarith
        obtain ⟨w, hw_c, hw_lt⟩ := (Metric.infDist_lt_iff hne_c).mp hlt_inf
        exact ⟨w, mem_closedBall.mpr (by rw [dist_comm]; exact hw_lt.le), hw_c⟩
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hKc_cpt.exists_isMinOn hKc_ne
        (continuous_const.dist continuous_id).continuousOn
      have hz₀_c : z₀ ∈ Ωᶜ := hz₀_mem.2
      have hz₀_all : ∀ w ∈ Ωᶜ, dist y z₀ ≤ dist y w := fun w hw ↦ by
        by_cases hw_cb : w ∈ Metric.closedBall y (2 * δ + 1)
        · exact hz₀_min ⟨hw_cb, hw⟩
        · rw [mem_closedBall, dist_comm, not_le] at hw_cb
          have hz₀_le : dist y z₀ ≤ 2 * δ + 1 := by
            rw [dist_comm]; exact mem_closedBall.mp hz₀_mem.1
          exact hz₀_le.trans hw_cb.le
      have hdist_eq : dist y z₀ = 2 * δ := by
        rw [← heq, Metric.boundaryDist_def]
        exact le_antisymm ((Metric.le_infDist hne_c).mpr hz₀_all)
          (Metric.infDist_le_dist_of_mem hz₀_c)
      let seq : ℕ → EuclideanSpace ℝ (Fin N) :=
        fun n ↦ y + (1 / ((n : ℝ) + 2)) • (z₀ - y)
      have hseq_lim : Tendsto seq atTop (𝓝 y) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 : Tendsto seq atTop (𝓝 (y + (0 : ℝ) • (z₀ - y))) :=
          tendsto_const_nhds.add (h1.smul tendsto_const_nhds)
        simpa [seq] using h2
      have hev_strip : ∀ᶠ n in atTop, seq n ∈ Metric.boundaryStrip Ω (2 * δ) := by
        filter_upwards [hseq_lim.eventually (hΩ.isOpen.mem_nhds hy.1)] with n hnΩ
        refine Metric.mem_boundaryStrip_iff.mpr ⟨hnΩ, ?_⟩
        have hle : Metric.boundaryDist Ω (seq n) ≤ dist (seq n) z₀ :=
          Metric.boundaryDist_le_dist_of_notMem hz₀_c
        have hdist_n : dist (seq n) z₀ = (1 - 1 / ((n : ℝ) + 2)) * (2 * δ) := by
          dsimp [seq]
          rw [dist_eq_norm, ← hdist_eq, dist_eq_norm]
          have hvec : y + (1 / ((n : ℝ) + 2)) • (z₀ - y) - z₀ =
              (1 - 1 / ((n : ℝ) + 2)) • (y - z₀) := by module
          have hpos : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
            have : 1 / ((n : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith
          rw [hvec, norm_smul, Real.norm_of_nonneg hpos]
        have hpos_t : 0 < 1 / ((n : ℝ) + 2) := by positivity
        nlinarith
      have hlim_Δ : Tendsto (fun n ↦ |Δ χ (seq n)|) atTop (𝓝 |Δ χ y|) :=
        (hχ_cd.continuous_laplacian.norm.continuousAt.tendsto).comp hseq_lim
      have hle_2δ : |Δ χ y| ≤ C_Δ / (2 * δ) ^ 2 := by
        refine le_of_tendsto_of_tendsto hlim_Δ tendsto_const_nhds ?_
        filter_upwards [hev_strip] with n hn
        exact (hχ_strip (seq n) hn).2
      exact hle_2δ.trans (div_le_div_of_nonneg_left hC_Δ.le (sq_pos_of_pos hδ_pos) (by nlinarith))
    · have h1 : χ =ᶠ[𝓝 y] 1 := by
        filter_upwards [Metric.ball_mem_nhds y (sub_pos.mpr hgt)] with w hw
        have hlip := Metric.abs_boundaryDist_sub_le Ω w y
        rw [mem_ball] at hw
        have hwd_gt : 2 * δ < Metric.boundaryDist Ω w := by linarith [(abs_le.mp hlip).1]
        have hwΩ : w ∈ Ω := by
          by_contra hwΩ
          have := Metric.boundaryDist_eq_zero_of_notMem hwΩ
          linarith
        exact hχ_one w ⟨hwΩ, fun hs ↦ not_lt_of_ge hwd_gt.le (Metric.mem_boundaryStrip_iff.mp hs).2⟩
      have hΔ0 : Δ χ y = 0 := by
        rw [(laplacian_congr_nhds h1).self_of_nhds]
        exact congrFun (laplacian_const (c := (1 : ℝ))) y
      rw [hΔ0, abs_zero]
      exact div_nonneg hC_Δ.le (sq_nonneg _)
  have hgrad_1 : ∀ y, ⟪∇ u_ext y, ∇ w_1 y⟫_ℝ =
      Ω.indicator (fun z ↦ χ z * ⟪∇ u z, ∇ G_m z⟫_ℝ + G_m z * ⟪∇ u z, ∇ χ z⟫_ℝ) y := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · have hyΩ : y ∈ Ω := hχ_tsupp hy
      have hu_nhds : u_ext =ᶠ[𝓝 y] u := by
        filter_upwards [hψ_on_ts y hy] with z hz; simp [u_ext, hz]
      have hGm_at : ContDiffAt ℝ 2 G_m y := hGm_cd.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)
      have hgrad_w1 : ∇ w_1 y = χ y • ∇ G_m y + G_m y • ∇ χ y := by
        have hfd : HasFDerivAt w_1 (χ y • fderiv ℝ G_m y + G_m y • fderiv ℝ χ y) y := by
          change HasFDerivAt (G_m * χ) _ y
          simpa [add_comm] using
            (hGm_at.differentiableAt two_ne_zero).hasFDerivAt.mul
              (hχ_cd.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt
        ext z; simp [gradient, hfd.fderiv]
      have hgrad_u : ∇ u_ext y = ∇ u y := by simp [gradient, hu_nhds.fderiv_eq]
      rw [indicator_of_mem hyΩ, hgrad_u, hgrad_w1, inner_add_right, inner_smul_right,
        inner_smul_right]
    · have hχ_nhds : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
      have hw_nhds : w_1 =ᶠ[𝓝 y] 0 := by
        filter_upwards [hχ_nhds] with z hz; simp [w_1, hz]
      have hgw0 : ∇ w_1 y = 0 := by simp [gradient, hw_nhds.fderiv_eq]
      have hgχ0 : ∇ χ y = 0 := by simp [gradient, hχ_nhds.fderiv_eq]
      rw [hgw0, inner_zero_right]
      by_cases hyΩ : y ∈ Ω
      · rw [indicator_of_mem hyΩ, hχ_nhds.self_of_nhds, hgχ0]; simp
      · rw [indicator_of_notMem hyΩ]
  have hgrad_2 : ∀ y, ⟪∇ v_ext y, ∇ w_2 y⟫_ℝ =
      Ω.indicator (fun z ↦ χ z * ⟪∇ G_m z, ∇ u z⟫_ℝ + u z * ⟪∇ G_m z, ∇ χ z⟫_ℝ) y := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · have hyΩ : y ∈ Ω := hχ_tsupp hy
      have hv_nhds : v_ext =ᶠ[𝓝 y] G_m := by
        filter_upwards [hψ_on_ts y hy] with z hz; simp [v_ext, hz]
      have hu_at : ContDiffAt ℝ 2 u y := hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)
      have hgrad_w2 : ∇ w_2 y = χ y • ∇ u y + u y • ∇ χ y := by
        have hfd : HasFDerivAt w_2 (χ y • fderiv ℝ u y + u y • fderiv ℝ χ y) y := by
          change HasFDerivAt (u * χ) _ y
          simpa [add_comm] using
            (hu_at.differentiableAt two_ne_zero).hasFDerivAt.mul
              (hχ_cd.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt
        ext z; simp [gradient, hfd.fderiv]
      have hgrad_v : ∇ v_ext y = ∇ G_m y := by simp [gradient, hv_nhds.fderiv_eq]
      rw [indicator_of_mem hyΩ, hgrad_v, hgrad_w2, inner_add_right, inner_smul_right,
        inner_smul_right]
    · have hχ_nhds : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
      have hw_nhds : w_2 =ᶠ[𝓝 y] 0 := by
        filter_upwards [hχ_nhds] with z hz; simp [w_2, hz]
      have hgw0 : ∇ w_2 y = 0 := by simp [gradient, hw_nhds.fderiv_eq]
      have hgχ0 : ∇ χ y = 0 := by simp [gradient, hχ_nhds.fderiv_eq]
      rw [hgw0, inner_zero_right]
      by_cases hyΩ : y ∈ Ω
      · rw [indicator_of_mem hyΩ, hχ_nhds.self_of_nhds, hgχ0]; simp
      · rw [indicator_of_notMem hyΩ]
  have hgrad_3 : ∀ y, ⟪∇ uv_ext y, ∇ χ y⟫_ℝ =
      Ω.indicator (fun z ↦ G_m z * ⟪∇ u z, ∇ χ z⟫_ℝ + u z * ⟪∇ G_m z, ∇ χ z⟫_ℝ) y := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · have hyΩ : y ∈ Ω := hχ_tsupp hy
      have huv_nhds : uv_ext =ᶠ[𝓝 y] u * G_m := by
        filter_upwards [hψ_on_ts y hy] with z hz; simp [uv_ext, u_ext, v_ext, hz]
      have hu_at : ContDiffAt ℝ 2 u y := hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)
      have hGm_at : ContDiffAt ℝ 2 G_m y := hGm_cd.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)
      have hgrad_uv : ∇ uv_ext y = G_m y • ∇ u y + u y • ∇ G_m y := by
        have hfd : HasFDerivAt (u * G_m) (G_m y • fderiv ℝ u y + u y • fderiv ℝ G_m y) y := by
          simpa [add_comm] using
            (hu_at.differentiableAt two_ne_zero).hasFDerivAt.mul
              (hGm_at.differentiableAt two_ne_zero).hasFDerivAt
        ext z; simp [gradient, huv_nhds.fderiv_eq, hfd.fderiv]
      rw [indicator_of_mem hyΩ, hgrad_uv, inner_add_left, inner_smul_left,
        inner_smul_left, starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial]
    · have hχ_nhds : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
      have hgχ0 : ∇ χ y = 0 := by simp [gradient, hχ_nhds.fderiv_eq]
      rw [hgχ0, inner_zero_right]
      by_cases hyΩ : y ∈ Ω
      · rw [indicator_of_mem hyΩ, hgχ0]; simp
      · rw [indicator_of_notMem hyΩ]
  have hlap_1 : ∀ y, -w_1 y * Δ u_ext y =
      Ω.indicator (fun z ↦ χ z * (G_m z * (-Δ u z))) y := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · have hyΩ : y ∈ Ω := hχ_tsupp hy
      have hu_nhds : u_ext =ᶠ[𝓝 y] u := by
        filter_upwards [hψ_on_ts y hy] with z hz; simp [u_ext, hz]
      rw [indicator_of_mem hyΩ, (laplacian_congr_nhds hu_nhds).self_of_nhds]
      dsimp [w_1]; ring
    · have hχ0 : χ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
      by_cases hyΩ : y ∈ Ω
      · rw [indicator_of_mem hyΩ]; dsimp [w_1]; simp [hχ0]
      · rw [indicator_of_notMem hyΩ]; dsimp [w_1]; simp [hχ0]
  have hlap_2 : ∀ y, -w_2 y * Δ v_ext y = u y * collarMollifier N ε (x - y) := by
    intro y
    by_cases hxy_lt : ‖x - y‖ < ε
    · have hyΩ : y ∈ Ω := by
        by_contra hyΩ
        have : Metric.boundaryDist Ω x ≤ ε :=
          (Metric.boundaryDist_le_dist_of_notMem hyΩ).trans (by rw [dist_eq_norm]; exact hxy_lt.le)
        linarith
      have hyd : 2 * δ < Metric.boundaryDist Ω y := by
        have hlip := Metric.abs_boundaryDist_sub_le Ω x y
        rw [← dist_eq_norm] at hxy_lt
        linarith [(abs_le.mp hlip).2]
      have hχ1 : χ y = 1 :=
        hχ_one y ⟨hyΩ, fun hs ↦ not_lt_of_ge hyd.le (Metric.mem_boundaryStrip_iff.mp hs).2⟩
      have hy_ts : y ∈ tsupport χ := subset_tsupport χ (by simp [hχ1])
      have hv_nhds : v_ext =ᶠ[𝓝 y] G_m := by
        filter_upwards [hψ_on_ts y hy_ts] with z hz; simp [v_ext, hz]
      rw [(laplacian_congr_nhds hv_nhds).self_of_nhds,
        laplacian_mollifiedGreen hΩ hε_pos hx hyΩ]
      dsimp [w_2]; rw [hχ1]; ring
    · push Not at hxy_lt
      have hrad0 : collarMollifier N ε (x - y) = 0 :=
        collarMollifier_eq_zero_of_le_norm hε_pos hxy_lt
      rw [hrad0, mul_zero]
      by_cases hy_ts : y ∈ tsupport χ
      · have hyΩ : y ∈ Ω := hχ_tsupp hy_ts
        have hv_nhds : v_ext =ᶠ[𝓝 y] G_m := by
          filter_upwards [hψ_on_ts y hy_ts] with z hz; simp [v_ext, hz]
        rw [(laplacian_congr_nhds hv_nhds).self_of_nhds,
          laplacian_mollifiedGreen hΩ hε_pos hx hyΩ, hrad0]
        simp
      · have hχ0 : χ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy_ts).self_of_nhds
        dsimp [w_2]; simp [hχ0]
  have hlap_3 : ∀ y, -uv_ext y * Δ χ y =
      (Metric.boundaryStrip Ω (4 * δ)).indicator
        (fun z ↦ -u z * G_m z * Δ χ z) y := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · have hyΩ : y ∈ Ω := hχ_tsupp hy
      have huv_nhds : uv_ext =ᶠ[𝓝 y] u * G_m := by
        filter_upwards [hψ_on_ts y hy] with z hz; simp [uv_ext, u_ext, v_ext, hz]
      by_cases hys : y ∈ Metric.boundaryStrip Ω (4 * δ)
      · rw [indicator_of_mem hys, huv_nhds.self_of_nhds]
        dsimp [Pi.mul_apply]; ring
      · have hΔχ0 : Δ χ y = 0 := by
          rw [(laplacian_congr_nhds (hχ_one_4 y ⟨hyΩ, hys⟩)).self_of_nhds]
          exact congrFun (laplacian_const (c := (1 : ℝ))) y
        rw [indicator_of_notMem hys, hΔχ0, mul_zero]
    · have hχ_nhds : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
      have hΔχ0 : Δ χ y = 0 := by
        rw [(laplacian_congr_nhds hχ_nhds).self_of_nhds]
        exact congrFun (laplacian_const (c := (0 : ℝ))) y
      rw [hΔχ0, mul_zero]
      by_cases hys : y ∈ Metric.boundaryStrip Ω (4 * δ)
      · rw [indicator_of_mem hys, hΔχ0, mul_zero]
      · rw [indicator_of_notMem hys]
  have h_int_of_tsupp_χ : ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ},
      Continuous f → (∀ y ∉ tsupport χ, f y = 0) → Integrable f volume := by
    intro f hf_cont hf_zero
    have hcpt : HasCompactSupport f := by
      change IsCompact (tsupport f)
      refine hχ_cpt.isCompact.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy ↦ ?_)
        isClosed_closure)
      by_contra hnot
      exact hy (hf_zero y hnot)
    exact hf_cont.integrable_of_hasCompactSupport hcpt
  have hint_g1 : Integrable (fun y ↦ ⟪∇ u_ext y, ∇ w_1 y⟫_ℝ) volume := by
    have hg_u : Continuous (∇ u_ext) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
        (hu_ext_cd.continuous_fderiv two_ne_zero)
    have hg_w : Continuous (∇ w_1) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
        (hw1_cd.continuous_fderiv two_ne_zero)
    refine h_int_of_tsupp_χ (hg_u.inner hg_w) fun y hy ↦ ?_
    have hχ_nhds : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    have hw_nhds : w_1 =ᶠ[𝓝 y] 0 := by filter_upwards [hχ_nhds] with z hz; simp [w_1, hz]
    have hgw0 : ∇ w_1 y = 0 := by simp [gradient, hw_nhds.fderiv_eq]
    rw [hgw0, inner_zero_right]
  have hint_g2 : Integrable (fun y ↦ ⟪∇ v_ext y, ∇ w_2 y⟫_ℝ) volume := by
    have hg_v : Continuous (∇ v_ext) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
        (hv_ext_cd.continuous_fderiv two_ne_zero)
    have hg_w : Continuous (∇ w_2) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
        (hw2_cd.continuous_fderiv two_ne_zero)
    refine h_int_of_tsupp_χ (hg_v.inner hg_w) fun y hy ↦ ?_
    have hχ_nhds : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    have hw_nhds : w_2 =ᶠ[𝓝 y] 0 := by filter_upwards [hχ_nhds] with z hz; simp [w_2, hz]
    have hgw0 : ∇ w_2 y = 0 := by simp [gradient, hw_nhds.fderiv_eq]
    rw [hgw0, inner_zero_right]
  have hint_g3 : Integrable (fun y ↦ ⟪∇ uv_ext y, ∇ χ y⟫_ℝ) volume := by
    have hg_uv : Continuous (∇ uv_ext) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
        (huv_cd.continuous_fderiv two_ne_zero)
    have hg_χ : Continuous (∇ χ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
        (hχ_cd.continuous_fderiv two_ne_zero)
    refine h_int_of_tsupp_χ (hg_uv.inner hg_χ) fun y hy ↦ ?_
    have hχ_nhds : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
    have hgχ0 : ∇ χ y = 0 := by simp [gradient, hχ_nhds.fderiv_eq]
    rw [hgχ0, inner_zero_right]
  have hint_chi_term : IntegrableOn (fun y ↦ χ y * (G_m y * (-Δ u y))) Ω volume := by
    rw [← integrable_indicator_iff hΩ.isOpen.measurableSet]
    have h_int : Integrable (fun y ↦ -w_1 y * Δ u_ext y) volume := by
      refine h_int_of_tsupp_χ (hw1_cd.continuous.neg.mul hu_ext_cd.continuous_laplacian)
        fun y hy ↦ ?_
      have hχ0 : χ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
      dsimp [w_1]; simp [hχ0]
    exact h_int.congr (Eventually.of_forall hlap_1)
  have h_eq1 : ∫ y in Ω, χ y * (G_m y * (-Δ u y)) =
      ∫ y, ⟪∇ u_ext y, ∇ w_1 y⟫_ℝ := by
    rw [← integral_indicator hΩ.isOpen.measurableSet]
    calc ∫ y, Ω.indicator (fun z ↦ χ z * (G_m z * (-Δ u z))) y
        = -∫ y, w_1 y * Δ u_ext y := by
          rw [← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [← hlap_1 y]; ring
      _ = ∫ y, ⟪∇ u_ext y, ∇ w_1 y⟫_ℝ := hg1.symm
  have h_eq2 : ∫ y, u y * collarMollifier N ε (x - y) =
      ∫ y, ⟪∇ v_ext y, ∇ w_2 y⟫_ℝ := by
    calc ∫ y, u y * collarMollifier N ε (x - y)
        = -∫ y, w_2 y * Δ v_ext y := by
          rw [← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [← hlap_2 y]; ring
      _ = ∫ y, ⟪∇ v_ext y, ∇ w_2 y⟫_ℝ := hg2.symm
  have hint_a : Integrable
      (Ω.indicator fun z ↦ 2 * (u z * ⟪∇ G_m z, ∇ χ z⟫_ℝ)) volume := by
    have h_supp : tsupport (Ω.indicator fun z ↦ 2 * (u z * ⟪∇ G_m z, ∇ χ z⟫_ℝ)) ⊆
        tsupport χ := by
      refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
      by_contra hz_ts
      have hχ0 := notMem_tsupport_iff_eventuallyEq.mp hz_ts
      have hgχ0 : ∇ χ z = 0 := by simp [gradient, hχ0.fderiv_eq]
      by_cases hzΩ : z ∈ Ω
      · exact hz (by rw [indicator_of_mem hzΩ, hgχ0, inner_zero_right, mul_zero, mul_zero])
      · exact hz (by rw [indicator_of_notMem hzΩ])
    have hcont_on : ContinuousOn
        (Ω.indicator fun z ↦ 2 * (u z * ⟪∇ G_m z, ∇ χ z⟫_ℝ)) (tsupport χ) := by
      have hgGm : ContinuousOn (∇ G_m) Ω :=
        continuousOn_gradient_of_contDiffOn hΩ.isOpen hGm_cd
      have hgχ : Continuous (∇ χ) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
          (hχ_cd.continuous_fderiv two_ne_zero)
      have hcont_Ω : ContinuousOn
          (fun z ↦ 2 * (u z * ⟪∇ G_m z, ∇ χ z⟫_ℝ)) Ω :=
        continuousOn_const.mul ((hu_cd.continuousOn).mul (hgGm.inner hgχ.continuousOn))
      exact (hcont_Ω.mono hχ_tsupp).congr fun z hz ↦ indicator_of_mem (hχ_tsupp hz) _
    exact (hcont_on.integrableOn_compact hχ_cpt.isCompact).integrable_of_forall_notMem_eq_zero
      fun z hz ↦ by
        by_contra hne
        exact hz (h_supp (subset_tsupport _ hne))
  have h_eq3 : (∫ y in Metric.boundaryStrip Ω (4 * δ),
        u y * (2 * ⟪∇ G_m y, ∇ χ y⟫_ℝ + G_m y * Δ χ y)) =
      (∫ y, Ω.indicator (fun z ↦ 2 * (u z * ⟪∇ G_m z, ∇ χ z⟫_ℝ)) y) -
        ∫ y, ⟪∇ uv_ext y, ∇ χ y⟫_ℝ := by
    have hint_b : Integrable (fun y ↦ -(-uv_ext y * Δ χ y)) volume := by
      refine h_int_of_tsupp_χ
        (huv_cd.continuous.neg.mul hχ_cd.continuous_laplacian).neg fun y hy ↦ ?_
      have hχ_nhds : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
      have hΔχ0 : Δ χ y = 0 := by
        rw [(laplacian_congr_nhds hχ_nhds).self_of_nhds]
        exact congrFun (laplacian_const (c := (0 : ℝ))) y
      rw [hΔχ0, mul_zero, neg_zero]
    have h_add_pt : ∀ y,
        (Metric.boundaryStrip Ω (4 * δ)).indicator
          (fun z ↦ u z * (2 * ⟪∇ G_m z, ∇ χ z⟫_ℝ + G_m z * Δ χ z)) y =
        Ω.indicator (fun z ↦ 2 * (u z * ⟪∇ G_m z, ∇ χ z⟫_ℝ)) y +
          (-(-uv_ext y * Δ χ y)) := by
      intro y
      rw [hlap_3 y]
      by_cases hys : y ∈ Metric.boundaryStrip Ω (4 * δ)
      · rw [indicator_of_mem hys, indicator_of_mem hys.1, indicator_of_mem hys]; ring
      · rw [indicator_of_notMem hys, indicator_of_notMem hys, neg_zero, add_zero]
        by_cases hyΩ : y ∈ Ω
        · have h1 := hχ_one_4 y ⟨hyΩ, hys⟩
          have hgχ0 : ∇ χ y = 0 := by simp [gradient, h1.fderiv_eq]
          rw [indicator_of_mem hyΩ, hgχ0, inner_zero_right, mul_zero, mul_zero]
        · rw [indicator_of_notMem hyΩ]
    rw [← integral_indicator (hΩ.isOpen.boundaryStrip (4 * δ)).measurableSet]
    simp_rw [h_add_pt]
    rw [integral_add hint_a hint_b, sub_eq_add_neg]
    congr 1
    calc ∫ y, -(-uv_ext y * Δ χ y)
        = ∫ y, uv_ext y * Δ χ y :=
          integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; ring)
      _ = -(-∫ y, uv_ext y * Δ χ y) := (neg_neg _).symm
      _ = -(∫ y, ⟪∇ χ y, ∇ uv_ext y⟫_ℝ) := by rw [hg3]
      _ = -∫ y, ⟪∇ uv_ext y, ∇ χ y⟫_ℝ := by
          congr 1
          exact integral_congr_ae (Eventually.of_forall fun y ↦ real_inner_comm _ _)
  have hint_g1a : Integrable
      (fun y ↦ ⟪∇ u_ext y, ∇ w_1 y⟫_ℝ + Ω.indicator (fun z ↦ 2 * (u z * ⟪∇ G_m z, ∇ χ z⟫_ℝ)) y)
      volume := hint_g1.add hint_a
  refine ⟨χ, hχ_cd, hχ_rng, fun y hy ↦ (hχ_one_4 y hy).self_of_nhds,
    hχ_bounds, hint_chi_term, ?_⟩
  rw [h_eq1, h_eq2, h_eq3, ← add_sub_assoc, ← integral_add hint_g1 hint_a,
    ← integral_sub hint_g1a hint_g3]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [hgrad_1 y, hgrad_2 y, hgrad_3 y]
  by_cases hyΩ : y ∈ Ω
  · rw [indicator_of_mem hyΩ, indicator_of_mem hyΩ, indicator_of_mem hyΩ,
      indicator_of_mem hyΩ, real_inner_comm (∇ u y) (∇ G_m y)]; ring
  · rw [indicator_of_notMem hyΩ, indicator_of_notMem hyΩ, indicator_of_notMem hyΩ,
      indicator_of_notMem hyΩ]; ring

private lemma integral_mollifiedGreen_mul_neg_laplacian_eq {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_fr : ∀ z ∈ frontier Ω, u z = 0)
    (hu_int : (∀ y ∈ Ω, 0 ≤ -Δ u y) ∨
      IntegrableOn (fun y ↦ Metric.boundaryDist Ω y * Δ u y) Ω volume)
    {δ_bx C_x C_gx : ℝ} (hδ_bx : 0 < δ_bx) (hC_x : 0 < C_x) (hC_gx : 0 ≤ C_gx)
    (hδ_bx_lt : δ_bx < Metric.boundaryDist Ω x / 2)
    (hbd_x : ∀ y ∈ Metric.boundaryStrip Ω δ_bx,
      boundaryGreenKernel N Ω x y ≤ C_x * Metric.boundaryDist Ω y ∧
        ‖fderiv ℝ (boundaryGreenKernel N Ω x) y‖ ≤ C_gx)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt_bx : ε < δ_bx) :
    IntegrableOn (fun y ↦ mollifiedGreen N Ω ε x y * (-Δ u y)) Ω volume ∧
      ∫ y in Ω, mollifiedGreen N Ω ε x y * (-Δ u y) =
        ∫ y, u y * collarMollifier N ε (x - y) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  obtain ⟨δ₀, C_g, C_Δ, hδ₀, hC_g, hC_Δ, hcut⟩ := IsC2Domain.exists_collar_cutoff hΩ
  obtain ⟨δ_s, C_s, hδ_s, hC_s, hvol⟩ := IsC2Domain.exists_measureReal_boundaryStrip_le hΩ
  have hΔ_cont : ContinuousOn (Δ u) Ω := continuousOn_laplacian_of_contDiffOn hΩ.isOpen hu_cd
  let G_m := mollifiedGreen N Ω ε x
  have hε_lt_dx : ε < Metric.boundaryDist Ω x := by linarith
  have hGm_cd := contDiffOn_mollifiedGreen hΩ hε_pos hx
  have hG_eq_strip : ∀ y ∈ Metric.boundaryStrip Ω δ_bx,
      G_m =ᶠ[𝓝 y] boundaryGreenKernel N Ω x := by
    intro y hy
    have hyd_pos : 0 < Metric.boundaryDist Ω y :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hy.1
    have hxy : δ_bx < ‖x - y‖ := by
      have hlip := Metric.abs_boundaryDist_sub_le Ω x y
      have hyd : Metric.boundaryDist Ω y < δ_bx := (Metric.mem_boundaryStrip_iff.mp hy).2
      rw [← dist_eq_norm]
      calc δ_bx = 2 * δ_bx - δ_bx := by ring
        _ < Metric.boundaryDist Ω x - Metric.boundaryDist Ω y := sub_lt_sub (by linarith) hyd
        _ ≤ dist x y := (abs_le.mp hlip).2
    let r_y : ℝ := min ((δ_bx - ε) / 2) (Metric.boundaryDist Ω y / 2)
    have hr_y : 0 < r_y := lt_min (half_pos (sub_pos.mpr hε_lt_bx)) (half_pos hyd_pos)
    filter_upwards [Metric.ball_mem_nhds y hr_y] with w hw
    have hxw : ε < ‖x - w‖ := by
      have htri : ‖x - y‖ ≤ ‖x - w‖ + ‖w - y‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - w) (w - y)
      have : ‖w - y‖ < (δ_bx - ε) / 2 := by
        rw [← dist_eq_norm]; exact (mem_ball.mp hw).trans_le (min_le_left _ _)
      linarith
    have hwΩ : w ∈ Ω := by
      by_contra hwΩ
      have hle : Metric.boundaryDist Ω y ≤ dist y w :=
        Metric.boundaryDist_le_dist_of_notMem hwΩ
      have hlt : dist y w < Metric.boundaryDist Ω y / 2 := by
        rw [dist_comm]; exact (mem_ball.mp hw).trans_le (min_le_right _ _)
      linarith
    exact mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist (hN := hN) hε_pos hx hwΩ hxw
  have hG_lin : ∀ y ∈ Metric.boundaryStrip Ω δ_bx,
      0 ≤ G_m y ∧ G_m y ≤ C_x * Metric.boundaryDist Ω y := fun y hy ↦ by
    rw [(hG_eq_strip y hy).self_of_nhds]
    exact ⟨boundaryGreenKernel_nonneg hΩ x y, (hbd_x y hy).1⟩
  have hG_grad : ∀ y ∈ Metric.boundaryStrip Ω δ_bx, ‖fderiv ℝ G_m y‖ ≤ C_gx := fun y hy ↦ by
    rw [(hG_eq_strip y hy).fderiv_eq]; exact (hbd_x y hy).2
  let δ_top : ℝ := min (δ₀ / 2) (min (δ_bx / 4) (min (δ_s / 4) ((Metric.boundaryDist Ω x - ε) / 2)))
  have hδ_top : 0 < δ_top :=
    lt_min (half_pos hδ₀) (lt_min (by positivity) (lt_min (by positivity) (by linarith)))
  let δ : ℕ → ℝ := fun k ↦ δ_top / ((k : ℝ) + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_lt : ∀ k, δ k < δ_top := fun k ↦ by
    dsimp [δ]; exact div_lt_self hδ_top (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hcut_id : ∀ k : ℕ, ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 χ ∧
      (∀ y, χ y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Ω \ Metric.boundaryStrip Ω (4 * δ k), χ y = 1) ∧
      (∀ y ∈ Metric.boundaryStrip Ω (4 * δ k),
        ‖∇ χ y‖ ≤ C_g / δ k ∧ |Δ χ y| ≤ C_Δ / (δ k) ^ 2) ∧
      IntegrableOn (fun y ↦ χ y * (G_m y * (-Δ u y))) Ω volume ∧
      (∫ y in Ω, χ y * (G_m y * (-Δ u y))) +
        (∫ y in Metric.boundaryStrip Ω (4 * δ k),
          u y * (2 * ⟪∇ G_m y, ∇ χ y⟫_ℝ + G_m y * Δ χ y)) =
        ∫ y, u y * collarMollifier N ε (x - y) := fun k ↦ by
    have h2δ0 : 2 * δ k < δ₀ := by
      have : δ k < δ₀ / 2 := (hδ_lt k).trans_le (min_le_left _ _)
      linarith
    have h2δx : 2 * δ k < Metric.boundaryDist Ω x - ε := by
      have : δ k < (Metric.boundaryDist Ω x - ε) / 2 :=
        (hδ_lt k).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    exact mollifiedGreen_cut_ibp hΩ hx hu_cd hε_pos hC_g hC_Δ hcut
      (hδ_pos k) h2δ0 h2δx
  choose χ hχ_cd hχ_rng hχ_one hχ_bds hχ_int hχ_eq using hcut_id
  let C_strip : ℝ := 4 * C_s * (2 * C_gx * C_g + 4 * C_x * C_Δ)
  have hC_strip_nn : 0 ≤ C_strip := by dsimp [C_strip]; positivity
  have hstrip_tendsto : Tendsto (fun k ↦ ∫ y in Metric.boundaryStrip Ω (4 * δ k),
      u y * (2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ + G_m y * Δ (χ k) y)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let η₀ : ℝ := η / (C_strip + 1)
    have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
    obtain ⟨r_u, hr_u, hu_strip⟩ := tendsto_sup_abs_boundaryStrip_zero hΩ hu_cont hu_fr hη₀
    filter_upwards [(tendsto_order.mp hδ_tendsto).2 (r_u / 4) (by positivity)] with k hk
    rw [Real.dist_eq, sub_zero]
    have h4δ_lt_ru : 4 * δ k < r_u := by linarith
    have h4δ_lt_bx : 4 * δ k < δ_bx := by
      have : δ k < δ_bx / 4 := (hδ_lt k).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have h4δ_lt_s : 4 * δ k < δ_s := by
      have : δ k < δ_s / 4 := (hδ_lt k).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    have h_pt_bd : ∀ y ∈ Metric.boundaryStrip Ω (4 * δ k),
        ‖u y * (2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ + G_m y * Δ (χ k) y)‖ ≤
          η₀ * ((2 * C_gx * C_g + 4 * C_x * C_Δ) / δ k) := by
      intro y hy
      have hy_ru : y ∈ Metric.boundaryStrip Ω r_u :=
        Metric.boundaryStrip_mono_right Ω h4δ_lt_ru.le hy
      have hy_bx : y ∈ Metric.boundaryStrip Ω δ_bx :=
        Metric.boundaryStrip_mono_right Ω h4δ_lt_bx.le hy
      obtain ⟨hG_nn, hG_le⟩ := hG_lin y hy_bx
      obtain ⟨hgχ_le, hΔχ_le⟩ := hχ_bds k y hy
      have hGm_grad_norm : ‖∇ G_m y‖ ≤ C_gx := by simpa [gradient] using hG_grad y hy_bx
      have hyd_lt : Metric.boundaryDist Ω y < 4 * δ k := (Metric.mem_boundaryStrip_iff.mp hy).2
      have hG_4δ : G_m y ≤ 4 * C_x * δ k := by
        calc G_m y ≤ C_x * Metric.boundaryDist Ω y := hG_le
          _ ≤ C_x * (4 * δ k) := mul_le_mul_of_nonneg_left hyd_lt.le hC_x.le
          _ = 4 * C_x * δ k := by ring
      have h_in : |2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ + G_m y * Δ (χ k) y| ≤
          (2 * C_gx * C_g + 4 * C_x * C_Δ) / δ k := by
        calc |2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ + G_m y * Δ (χ k) y|
            ≤ |2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ| + |G_m y * Δ (χ k) y| := abs_add_le _ _
          _ = 2 * |⟪∇ G_m y, ∇ (χ k) y⟫_ℝ| + G_m y * |Δ (χ k) y| := by
              rw [abs_mul, abs_of_pos two_pos, abs_mul, abs_of_nonneg hG_nn]
          _ ≤ 2 * (‖∇ G_m y‖ * ‖∇ (χ k) y‖) + G_m y * |Δ (χ k) y| := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ 2 * (C_gx * (C_g / δ k)) + (4 * C_x * δ k) * (C_Δ / (δ k) ^ 2) := by
              gcongr
          _ = (2 * C_gx * C_g + 4 * C_x * C_Δ) / δ k := by
              field_simp [(hδ_pos k).ne']
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hu_strip y hy_ru) h_in (abs_nonneg _) hη₀.le
    have hvol_le : volume.real (Metric.boundaryStrip Ω (4 * δ k)) ≤ C_s * (4 * δ k) :=
      hvol (by linarith [hδ_pos k]) h4δ_lt_s.le
    have hmeas_lt_top : volume (Metric.boundaryStrip Ω (4 * δ k)) ≠ ⊤ :=
      ((measure_mono (Set.Subset.trans (Metric.boundaryStrip_subset Ω (4 * δ k))
        subset_closure)).trans_lt hΩ.isCompact_closure.measure_lt_top).ne
    have h_pt_int : IntegrableOn
        (fun y ↦ u y * (2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ + G_m y * Δ (χ k) y))
        (Metric.boundaryStrip Ω (4 * δ k)) volume := by
      have h_meas : AEStronglyMeasurable
          (fun y ↦ u y * (2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ + G_m y * Δ (χ k) y))
          (volume.restrict (Metric.boundaryStrip Ω (4 * δ k))) := by
        have hgGm : ContinuousOn (∇ G_m) Ω :=
          continuousOn_gradient_of_contDiffOn hΩ.isOpen hGm_cd
        have hgχ : Continuous (∇ (χ k)) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
            ((hχ_cd k).continuous_fderiv two_ne_zero)
        have hcont : ContinuousOn
            (fun y ↦ u y * (2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ + G_m y * Δ (χ k) y))
            (Metric.boundaryStrip Ω (4 * δ k)) :=
          (hu_cont.mono ((Metric.boundaryStrip_subset Ω (4 * δ k)).trans subset_closure)).mul
            ((continuousOn_const.mul ((hgGm.mono (Metric.boundaryStrip_subset Ω (4 * δ k))).inner
              hgχ.continuousOn)).add
              ((hGm_cd.continuousOn.mono (Metric.boundaryStrip_subset Ω (4 * δ k))).mul
                (hχ_cd k).continuous_laplacian.continuousOn))
        exact hcont.aestronglyMeasurable (hΩ.isOpen.boundaryStrip (4 * δ k)).measurableSet
      exact (integrableOn_const hmeas_lt_top).mono' h_meas
        (ae_restrict_of_forall_mem (hΩ.isOpen.boundaryStrip (4 * δ k)).measurableSet h_pt_bd)
    calc ‖∫ y in Metric.boundaryStrip Ω (4 * δ k),
            u y * (2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ + G_m y * Δ (χ k) y)‖
        ≤ ∫ y in Metric.boundaryStrip Ω (4 * δ k),
            ‖u y * (2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ + G_m y * Δ (χ k) y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Metric.boundaryStrip Ω (4 * δ k),
            (η₀ * ((2 * C_gx * C_g + 4 * C_x * C_Δ) / δ k)) :=
          setIntegral_mono_on h_pt_int.norm (integrableOn_const hmeas_lt_top)
            (hΩ.isOpen.boundaryStrip (4 * δ k)).measurableSet h_pt_bd
      _ = (η₀ * ((2 * C_gx * C_g + 4 * C_x * C_Δ) / δ k)) *
            volume.real (Metric.boundaryStrip Ω (4 * δ k)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (η₀ * ((2 * C_gx * C_g + 4 * C_x * C_Δ) / δ k)) * (C_s * (4 * δ k)) :=
          mul_le_mul_of_nonneg_left hvol_le (by positivity)
      _ = η₀ * C_strip := by
          dsimp [C_strip]; field_simp [(hδ_pos k).ne']
      _ < η := by
          dsimp [η₀]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [hη, hC_strip_nn]
  have hGm_int : IntegrableOn (fun y ↦ G_m y * (-Δ u y)) Ω volume := by
    rcases hu_int with hu_pos | hu_rho
    · obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hstrip_tendsto 1 zero_lt_one)
      have h_meas : AEStronglyMeasurable (fun y ↦ G_m y * (-Δ u y)) (volume.restrict Ω) :=
        ((hGm_cd.continuousOn.mul hΔ_cont.neg).aestronglyMeasurable
          hΩ.isOpen.measurableSet)
      have h_nn : ∀ᵐ y ∂(volume.restrict Ω), 0 ≤ G_m y * (-Δ u y) :=
        ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦
          mul_nonneg (mollifiedGreen_nonneg hΩ hε_pos hx hε_lt_dx (subset_closure hy))
            (hu_pos y hy)
      refine integrable_of_nonneg_tendsto_bound h_meas h_nn
        (fun j ↦ hχ_int (j + K₀))
        (fun j ↦ ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦
          mul_nonneg (hχ_rng (j + K₀) y).1
            (mul_nonneg (mollifiedGreen_nonneg hΩ hε_pos hx hε_lt_dx (subset_closure hy))
              (hu_pos y hy)))
        (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦ ?_)
        (le_max_right ((∫ y, u y * collarMollifier N ε (x - y)) + 1) 0)
        (fun j ↦ ?_)
      · have hyd : 0 < Metric.boundaryDist Ω y :=
          Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hy
        have hev : ∀ᶠ j in atTop, 4 * δ (j + K₀) ≤ Metric.boundaryDist Ω y := by
          have hlim : Tendsto (fun j : ℕ ↦ 4 * δ (j + K₀)) atTop (𝓝 0) := by
            simpa using (hδ_tendsto.comp (tendsto_add_atTop_nat K₀)).const_mul 4
          filter_upwards [(tendsto_order.mp hlim).2 (Metric.boundaryDist Ω y) hyd] with j hj
          exact hj.le
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with j hj
        have hnot_s : y ∉ Metric.boundaryStrip Ω (4 * δ (j + K₀)) := fun hs ↦
          not_lt_of_ge hj (Metric.mem_boundaryStrip_iff.mp hs).2
        rw [hχ_one (j + K₀) y ⟨hy, hnot_s⟩, one_mul]
      · have hst := hK₀ (j + K₀) (Nat.le_add_left K₀ j)
        rw [Real.dist_eq, sub_zero, abs_lt] at hst
        linarith [hχ_eq (j + K₀), le_max_left ((∫ y, u y * collarMollifier N ε (x - y)) + 1) 0]
    · have h_strip_int : IntegrableOn (fun y ↦ G_m y * (-Δ u y))
          (Metric.boundaryStrip Ω δ_bx) volume := by
        have h_meas_s : AEStronglyMeasurable (fun y ↦ G_m y * (-Δ u y))
            (volume.restrict (Metric.boundaryStrip Ω δ_bx)) :=
          ((hGm_cd.continuousOn.mono (Metric.boundaryStrip_subset Ω δ_bx)).mul
            (hΔ_cont.mono (Metric.boundaryStrip_subset Ω δ_bx)).neg).aestronglyMeasurable
            (hΩ.isOpen.boundaryStrip δ_bx).measurableSet
        refine ((hu_rho.mono_set (Metric.boundaryStrip_subset Ω δ_bx)).norm.const_mul C_x).mono'
          h_meas_s
          (ae_restrict_of_forall_mem (hΩ.isOpen.boundaryStrip δ_bx).measurableSet fun y hy ↦ ?_)
        obtain ⟨hG_nn, hG_le⟩ := hG_lin y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG_nn, abs_neg]
        calc G_m y * |Δ u y| ≤ (C_x * Metric.boundaryDist Ω y) * |Δ u y| :=
              mul_le_mul_of_nonneg_right hG_le (abs_nonneg _)
          _ = C_x * |Metric.boundaryDist Ω y * Δ u y| := by
              rw [abs_mul, abs_of_nonneg (Metric.boundaryDist_nonneg Ω y)]; ring
      let K_in : Set (EuclideanSpace ℝ (Fin N)) :=
        {y ∈ closure Ω | δ_bx ≤ Metric.boundaryDist Ω y}
      have hKin_closed : IsClosed K_in :=
        isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_boundaryDist Ω))
      have hKin_cpt : IsCompact K_in :=
        hΩ.isCompact_closure.of_isClosed_subset hKin_closed fun _ hz ↦ hz.1
      have hKin_sub : K_in ⊆ Ω := fun y hy ↦ by
        by_contra hyΩ
        have := Metric.boundaryDist_eq_zero_of_notMem hyΩ
        have := hy.2
        linarith
      have h_in_int : IntegrableOn (fun y ↦ G_m y * (-Δ u y)) K_in volume :=
        ((hGm_cd.continuousOn.mul hΔ_cont.neg).mono hKin_sub).integrableOn_compact hKin_cpt
      have h_cov : Ω ⊆ Metric.boundaryStrip Ω δ_bx ∪ K_in := fun y hy ↦ by
        by_cases hys : y ∈ Metric.boundaryStrip Ω δ_bx
        · exact Or.inl hys
        · right
          refine ⟨subset_closure hy, ?_⟩
          by_contra hlt
          push Not at hlt
          exact hys (Metric.mem_boundaryStrip_iff.mpr ⟨hy, hlt⟩)
      exact (h_strip_int.union h_in_int).mono_set h_cov
  have h_chi_lim : Tendsto (fun k ↦ ∫ y in Ω, χ k y * (G_m y * (-Δ u y))) atTop
      (𝓝 (∫ y in Ω, G_m y * (-Δ u y))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun y ↦ |G_m y * (-Δ u y)|)
      (fun k ↦ ((hχ_cd k).continuous.continuousOn.mul
        (hGm_cd.continuousOn.mul hΔ_cont.neg)).aestronglyMeasurable hΩ.isOpen.measurableSet)
      hGm_int.norm
      (fun k ↦ ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y _ ↦ ?_)
      (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_rng k y).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_rng k y).2
    · have hyd : 0 < Metric.boundaryDist Ω y :=
        Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hy
      have hev : ∀ᶠ k in atTop, 4 * δ k ≤ Metric.boundaryDist Ω y := by
        have hlim : Tendsto (fun k : ℕ ↦ 4 * δ k) atTop (𝓝 0) := by
          simpa using hδ_tendsto.const_mul 4
        filter_upwards [(tendsto_order.mp hlim).2 (Metric.boundaryDist Ω y) hyd] with k hk
        exact hk.le
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      have hnot_s : y ∉ Metric.boundaryStrip Ω (4 * δ k) := fun hs ↦
        not_lt_of_ge hk (Metric.mem_boundaryStrip_iff.mp hs).2
      rw [hχ_one k y ⟨hy, hnot_s⟩, one_mul]
  have h_sum_lim : Tendsto (fun k ↦
      (∫ y in Ω, χ k y * (G_m y * (-Δ u y))) +
        ∫ y in Metric.boundaryStrip Ω (4 * δ k),
          u y * (2 * ⟪∇ G_m y, ∇ (χ k) y⟫_ℝ + G_m y * Δ (χ k) y)) atTop
      (𝓝 (∫ y in Ω, G_m y * (-Δ u y))) := by
    simpa only [add_zero] using h_chi_lim.add hstrip_tendsto
  refine ⟨hGm_int, tendsto_nhds_unique h_sum_lim
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hχ_eq k).symm))⟩

/-- **Green representation formula**: on any bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), if
`u ∈ C²(Ω) ∩ C(closure Ω)` vanishes on `frontier Ω` and either `-Δ u ≥ 0` on `Ω` or
`y ↦ Metric.boundaryDist Ω y * Δ u y` is integrable on `Ω`, then for every `x ∈ Ω`,
`y ↦ boundaryGreenKernel N Ω x y * (-Δ u y)` is integrable on `Ω` and
`u x = dirichletGreenOp N Ω (fun y ↦ -Δ u y) x` for all `x ∈ closure Ω`. -/
theorem dirichletGreenOp_neg_laplacian_eq {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_fr : ∀ z ∈ frontier Ω, u z = 0)
    (hu_int : (∀ y ∈ Ω, 0 ≤ -Δ u y) ∨
      IntegrableOn (fun y ↦ Metric.boundaryDist Ω y * Δ u y) Ω volume) :
    (∀ x ∈ Ω, IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * (-Δ u y)) Ω volume) ∧
      ∀ x ∈ closure Ω, u x = dirichletGreenOp N Ω (fun y ↦ -Δ u y) x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  have hΔ_cont : ContinuousOn (Δ u) Ω := continuousOn_laplacian_of_contDiffOn hΩ.isOpen hu_cd
  obtain ⟨M_u₀, hM_u₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hu_cont
  let M_u : ℝ := max M_u₀ 0 + 1
  have hM_u_pos : 0 < M_u := by dsimp [M_u]; linarith [le_max_right M_u₀ 0]
  have hu_bdd : ∀ z ∈ closure Ω, |u z| ≤ M_u := fun z hz ↦ by
    have h := hM_u₀ z hz
    rw [Real.norm_eq_abs] at h
    dsimp [M_u]
    linarith [le_max_left M_u₀ 0]
  have hpoint : ∀ x ∈ Ω,
      IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * (-Δ u y)) Ω volume ∧
        u x = dirichletGreenOp N Ω (fun y ↦ -Δ u y) x := by
    intro x hx
    obtain ⟨δ_bx, C_x, C_gx, hδ_bx, hC_x, hC_gx, hδ_bx_lt, hbd_x⟩ :=
      IsC2Domain.exists_linear_boundary_and_grad_bound_boundaryGreenKernel hΩ hx
    let ε_top : ℝ := min (1 / 4) δ_bx
    have hε_top : 0 < ε_top := lt_min (by norm_num) hδ_bx
    let ε : ℕ → ℝ := fun m ↦ ε_top / ((m : ℝ) + 2)
    have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp [ε]; positivity
    have hε_lt : ∀ m, ε m < ε_top := fun m ↦ by
      dsimp [ε]; exact div_lt_self hε_top (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h_moll_id : ∀ m : ℕ,
        IntegrableOn (fun y ↦ mollifiedGreen N Ω (ε m) x y * (-Δ u y)) Ω volume ∧
          ∫ y in Ω, mollifiedGreen N Ω (ε m) x y * (-Δ u y) =
            ∫ y, u y * collarMollifier N (ε m) (x - y) := fun m ↦
      integral_mollifiedGreen_mul_neg_laplacian_eq hΩ hx hu_cont hu_cd hu_fr hu_int
        hδ_bx hC_x hC_gx.le hδ_bx_lt hbd_x (hε_pos m) ((hε_lt m).trans_le (min_le_right _ _))
    choose hm_int hm_eq using h_moll_id
    have hδ_bx_lt_dx : δ_bx < Metric.boundaryDist Ω x :=
      hδ_bx_lt.trans (half_lt_self
        (Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hx))
    have h_ae_ne_x : ∀ᵐ y ∂volume, y ≠ x := by
      rw [ae_iff]; simp
    have hG_meas_all : AEStronglyMeasurable (fun y ↦ boundaryGreenKernel N Ω x y * (-Δ u y))
        volume := by
      have hcont_sdiff : ContinuousOn (fun y ↦ boundaryGreenKernel N Ω x y * (-Δ u y)) (Ω \ {x}) :=
        ((harmonicOnNhd_boundaryGreenKernel hΩ hx).contDiffOn.continuousOn.mul
          (hΔ_cont.mono sdiff_subset).neg)
      have h_on_sdiff : AEStronglyMeasurable
          (fun y ↦ boundaryGreenKernel N Ω x y * (-Δ u y)) (volume.restrict (Ω \ {x})) :=
        hcont_sdiff.aestronglyMeasurable (hΩ.isOpen.sdiff isClosed_singleton).measurableSet
      have hind_meas : AEStronglyMeasurable
          ((Ω \ {x}).indicator (fun y ↦ boundaryGreenKernel N Ω x y * (-Δ u y))) volume :=
        (aestronglyMeasurable_indicator_iff
          (hΩ.isOpen.sdiff isClosed_singleton).measurableSet).mpr h_on_sdiff
      refine hind_meas.congr ?_
      filter_upwards [h_ae_ne_x] with y hyx
      by_cases hyΩ : y ∈ Ω
      · rw [indicator_of_mem (show y ∈ Ω \ {x} from ⟨hyΩ, hyx⟩)]
      · rw [indicator_of_notMem (show y ∉ Ω \ {x} from fun h ↦ hyΩ h.1),
          boundaryGreenKernel_eq_zero_of_notMem_right _ hyΩ, zero_mul]
    have hG_int : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * (-Δ u y)) Ω volume := by
      rcases hu_int with hu_pos | hu_rho
      · have h_nn : ∀ᵐ y ∂(volume.restrict Ω), 0 ≤ boundaryGreenKernel N Ω x y * (-Δ u y) :=
          ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦
            mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) (hu_pos y hy)
        refine integrable_of_nonneg_tendsto_bound hG_meas_all.restrict h_nn hm_int
          (fun m ↦ ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦
            mul_nonneg (mollifiedGreen_nonneg hΩ (hε_pos m) hx
              ((hε_lt m).trans_le ((min_le_right _ _).trans hδ_bx_lt_dx.le)) (subset_closure hy))
              (hu_pos y hy))
          (?_) hM_u_pos.le (fun m ↦ ?_)
        · rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
          filter_upwards [h_ae_ne_x] with y hyx hyΩ
          have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [(tendsto_order.mp hε_tendsto).2 ‖x - y‖ hxy_pos] with m hm
          rw [mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist (hN := hN) (hε_pos m) hx hyΩ hm]
        · rw [hm_eq m]
          have hrad_cont : Continuous (fun y ↦ collarMollifier N (ε m) (x - y)) :=
            (contDiff_collarMollifier N (ε m)).continuous.comp (continuous_const.sub continuous_id)
          have hrad_cpt : HasCompactSupport (fun y ↦ collarMollifier N (ε m) (x - y)) :=
            (hasCompactSupport_collarMollifier (hε_pos m)).comp_homeomorph (Homeomorph.subLeft x)
          have hint_rad_one : ∫ y, collarMollifier N (ε m) (x - y) = 1 := by
            rw [integral_sub_left_eq_self (collarMollifier N (ε m)) volume x,
              integral_collarMollifier hN (hε_pos m)]
          have hcb_sub : Metric.closedBall x (ε m) ⊆ Ω := fun y hy ↦ by
            by_contra hyΩ
            have hy' := mem_closedBall.mp hy
            rw [dist_comm] at hy'
            have hle : Metric.boundaryDist Ω x ≤ ε m :=
              (Metric.boundaryDist_le_dist_of_notMem hyΩ).trans hy'
            have hlt : ε m < Metric.boundaryDist Ω x :=
              (hε_lt m).trans_le ((min_le_right _ _).trans hδ_bx_lt_dx.le)
            linarith
          have hint_prod : Integrable (fun y ↦ u y * collarMollifier N (ε m) (x - y)) volume := by
            have h_on : IntegrableOn (fun y ↦ u y * collarMollifier N (ε m) (x - y))
                (Metric.closedBall x (ε m)) volume :=
              ((hu_cont.mono (hcb_sub.trans subset_closure)).mul
                hrad_cont.continuousOn).integrableOn_compact (isCompact_closedBall x (ε m))
            rw [← integrable_indicator_iff measurableSet_closedBall] at h_on
            refine h_on.congr (Eventually.of_forall fun y ↦ ?_)
            by_cases hy : y ∈ Metric.closedBall x (ε m)
            · rw [indicator_of_mem hy]
            · rw [indicator_of_notMem hy]
              have hgt : ε m < ‖x - y‖ := by
                rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy; exact hy
              dsimp only
              rw [collarMollifier_eq_zero_of_le_norm (hε_pos m) hgt.le, mul_zero]
          calc ∫ y, u y * collarMollifier N (ε m) (x - y)
              ≤ ∫ y, M_u * collarMollifier N (ε m) (x - y) :=
                integral_mono hint_prod
                  (hrad_cont.integrable_of_hasCompactSupport hrad_cpt |>.const_mul M_u)
                  fun y ↦ by
                    by_cases hy : y ∈ Metric.closedBall x (ε m)
                    · exact mul_le_mul_of_nonneg_right
                        ((le_abs_self (u y)).trans (hu_bdd y (subset_closure (hcb_sub hy))))
                        (collarMollifier_nonneg (hε_pos m) _)
                    · have hgt : ε m < ‖x - y‖ := by
                        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy; exact hy
                      rw [collarMollifier_eq_zero_of_le_norm (hε_pos m) hgt.le, mul_zero, mul_zero]
            _ = M_u := by rw [integral_const_mul, hint_rad_one, mul_one]
      · have h_strip_int : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * (-Δ u y))
            (Metric.boundaryStrip Ω δ_bx) volume := by
          refine ((hu_rho.mono_set (Metric.boundaryStrip_subset Ω δ_bx)).norm.const_mul C_x).mono'
            hG_meas_all.restrict
            (ae_restrict_of_forall_mem (hΩ.isOpen.boundaryStrip δ_bx).measurableSet fun y hy ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (boundaryGreenKernel_nonneg hΩ x y), abs_neg]
          calc boundaryGreenKernel N Ω x y * |Δ u y|
              ≤ (C_x * Metric.boundaryDist Ω y) * |Δ u y| :=
                mul_le_mul_of_nonneg_right (hbd_x y hy).1 (abs_nonneg _)
            _ = C_x * |Metric.boundaryDist Ω y * Δ u y| := by
                rw [abs_mul, abs_of_nonneg (Metric.boundaryDist_nonneg Ω y)]; ring
        let K_in : Set (EuclideanSpace ℝ (Fin N)) :=
          {y ∈ closure Ω | δ_bx ≤ Metric.boundaryDist Ω y}
        have hKin_closed : IsClosed K_in :=
          isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_boundaryDist Ω))
        have hKin_cpt : IsCompact K_in :=
          hΩ.isCompact_closure.of_isClosed_subset hKin_closed fun _ hz ↦ hz.1
        have hKin_sub : K_in ⊆ Ω := fun y hy ↦ by
          by_contra hyΩ
          have := Metric.boundaryDist_eq_zero_of_notMem hyΩ
          have := hy.2
          linarith
        obtain ⟨M_Δ₀, hM_Δ₀⟩ := hKin_cpt.exists_bound_of_continuousOn (hΔ_cont.mono hKin_sub)
        let M_Δ : ℝ := max M_Δ₀ 0 + 1
        have hM_Δ_pos : 0 < M_Δ := by dsimp [M_Δ]; linarith [le_max_right M_Δ₀ 0]
        have hΔ_Kin : ∀ y ∈ K_in, |-Δ u y| ≤ M_Δ := fun y hy ↦ by
          have h := hM_Δ₀ y hy
          rw [Real.norm_eq_abs] at h
          rw [abs_neg]
          dsimp [M_Δ]
          linarith [le_max_left M_Δ₀ 0]
        have hfund_Kin : IntegrableOn (fun y ↦ fundamentalSolution N (x - y)) K_in volume := by
          have hcomp : IntegrableOn (fundamentalSolution N) ((fun y ↦ x - y) '' K_in) volume :=
            (locallyIntegrable_fundamentalSolution hN).integrableOn_isCompact
              (hKin_cpt.image (continuous_const.sub continuous_id))
          have hpre := ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
            (Homeomorph.subLeft x).measurableEmbedding).mpr hcomp
          exact hpre.mono_set (Set.subset_preimage_image _ _)
        have hcorr_Kin : IntegrableOn (boundaryGreenCorrector N Ω x) K_in volume :=
          ((continuousOn_boundaryGreenCorrector hΩ hx).mono
            (hKin_sub.trans subset_closure)).integrableOn_compact hKin_cpt
        have hG_Kin : IntegrableOn (boundaryGreenKernel N Ω x) K_in volume := by
          refine (hfund_Kin.sub hcorr_Kin).congr_fun_ae ?_
          filter_upwards [ae_restrict_of_forall_mem hKin_closed.measurableSet fun y hyK ↦ hyK,
            ae_restrict_of_ae h_ae_ne_x] with y hyK hyx
          exact (boundaryGreenKernel_eq_sub hx (hKin_sub hyK) (Ne.symm hyx)).symm
        have h_in_int : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * (-Δ u y))
            K_in volume := by
          refine (hG_Kin.norm.const_mul M_Δ).mono' hG_meas_all.restrict
            (ae_restrict_of_forall_mem hKin_closed.measurableSet fun y hy ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hΔ_Kin y hy) (abs_nonneg _)
        have h_cov : Ω ⊆ Metric.boundaryStrip Ω δ_bx ∪ K_in := fun y hy ↦ by
          by_cases hys : y ∈ Metric.boundaryStrip Ω δ_bx
          · exact Or.inl hys
          · right
            refine ⟨subset_closure hy, ?_⟩
            by_contra hlt
            push Not at hlt
            exact hys (Metric.mem_boundaryStrip_iff.mpr ⟨hy, hlt⟩)
        exact (h_strip_int.union h_in_int).mono_set h_cov
    have hcb_top_sub : Metric.closedBall x ε_top ⊆ Ω := fun y hy ↦ by
      by_contra hyΩ
      have hy' := mem_closedBall.mp hy
      rw [dist_comm] at hy'
      have hle : Metric.boundaryDist Ω x ≤ ε_top :=
        (Metric.boundaryDist_le_dist_of_notMem hyΩ).trans hy'
      have hlt : ε_top < Metric.boundaryDist Ω x :=
        (min_le_right _ _).trans_lt hδ_bx_lt_dx
      linarith
    obtain ⟨C_mg, hC_mg, hG_moll_bd⟩ := mollifiedGreen_le_fundSol_add hN hΩ hx
    obtain ⟨M_Δt₀, hM_Δt₀⟩ :=
      (isCompact_closedBall x ε_top).exists_bound_of_continuousOn (hΔ_cont.mono hcb_top_sub)
    let M_Δt : ℝ := max M_Δt₀ 0 + 1
    have hM_Δt_pos : 0 < M_Δt := by dsimp [M_Δt]; linarith [le_max_right M_Δt₀ 0]
    have hΔt_bdd : ∀ y ∈ Metric.closedBall x ε_top, |Δ u y| ≤ M_Δt := fun y hy ↦ by
      have h := hM_Δt₀ y hy
      rw [Real.norm_eq_abs] at h
      dsimp [M_Δt]
      linarith [le_max_left M_Δt₀ 0]
    let dom : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
      boundaryGreenKernel N Ω x y * |Δ u y| +
        (Metric.closedBall x ε_top).indicator
          (fun z ↦ C_mg * (|fundamentalSolution N (x - z)| + 1) * M_Δt) y
    have hdom_int : IntegrableOn dom Ω volume := by
      have h1 : IntegrableOn (fun y ↦ boundaryGreenKernel N Ω x y * |Δ u y|) Ω volume := by
        refine hG_int.norm.congr (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y _ ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (boundaryGreenKernel_nonneg hΩ x y), abs_neg]
      have hfund_cb : IntegrableOn (fun z ↦ |fundamentalSolution N (x - z)|)
          (Metric.closedBall x ε_top) volume := by
        have hcomp : IntegrableOn (fun w ↦ |fundamentalSolution N w|)
            ((fun z ↦ x - z) '' Metric.closedBall x ε_top) volume :=
          ((locallyIntegrable_fundamentalSolution hN).integrableOn_isCompact
            ((isCompact_closedBall x ε_top).image (continuous_const.sub continuous_id))).norm
        have hpre := ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
          (Homeomorph.subLeft x).measurableEmbedding).mpr hcomp
        exact hpre.mono_set (Set.subset_preimage_image _ _)
      have h2_on : IntegrableOn
          (fun z ↦ C_mg * (|fundamentalSolution N (x - z)| + 1) * M_Δt)
          (Metric.closedBall x ε_top) volume :=
        ((hfund_cb.add
          (integrableOn_const (isCompact_closedBall x ε_top).measure_lt_top.ne)).const_mul
          C_mg).mul_const M_Δt
      have h2 : IntegrableOn
          ((Metric.closedBall x ε_top).indicator
            (fun z ↦ C_mg * (|fundamentalSolution N (x - z)| + 1) * M_Δt)) Ω volume :=
        ((integrable_indicator_iff measurableSet_closedBall).mpr h2_on).integrableOn
      exact h1.add h2
    have h_lhs_lim : Tendsto (fun m ↦ ∫ y in Ω, mollifiedGreen N Ω (ε m) x y * (-Δ u y)) atTop
        (𝓝 (dirichletGreenOp N Ω (fun y ↦ -Δ u y) x)) := by
      rw [dirichletGreenOp_apply]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence dom
        (fun m ↦ (hm_int m).aestronglyMeasurable) hdom_int
        (fun m ↦ ?_) ?_
      · rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
        filter_upwards [h_ae_ne_x] with y hyx hyΩ
        rw [Real.norm_eq_abs, abs_mul, abs_neg]
        dsimp only [dom]
        by_cases hxy_lt : ε m < ‖x - y‖
        · rw [mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist (hN := hN) (hε_pos m) hx hyΩ hxy_lt,
            abs_of_nonneg (boundaryGreenKernel_nonneg hΩ x y)]
          refine le_add_of_nonneg_right ?_
          exact indicator_nonneg (fun z _ ↦ by positivity) y
        · push Not at hxy_lt
          have hy_cb : y ∈ Metric.closedBall x ε_top := by
            rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
            exact hxy_lt.trans (hε_lt m).le
          have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
          have hεm_lt_both : ε m < min (1 / 4) (Metric.boundaryDist Ω x) :=
            lt_min ((hε_lt m).trans_le (min_le_left _ _))
              ((hε_lt m).trans_le ((min_le_right _ _).trans hδ_bx_lt_dx.le))
          obtain ⟨hGm_nn, hGm_le⟩ := hG_moll_bd (hε_pos m) hεm_lt_both hxy_pos hxy_lt
          have hm_abs : |mollifiedGreen N Ω (ε m) x y| ≤
              C_mg * (|fundamentalSolution N (x - y)| + 1) := by
            rwa [abs_of_nonneg hGm_nn]
          rw [indicator_of_mem hy_cb]
          have hnonneg1 : 0 ≤ boundaryGreenKernel N Ω x y * |Δ u y| :=
            mul_nonneg (boundaryGreenKernel_nonneg hΩ x y) (abs_nonneg _)
          have hmul_le : |mollifiedGreen N Ω (ε m) x y| * |Δ u y| ≤
              C_mg * (|fundamentalSolution N (x - y)| + 1) * M_Δt :=
            mul_le_mul hm_abs (hΔt_bdd y hy_cb) (abs_nonneg _) (by positivity)
          linarith
      · rw [ae_restrict_iff' hΩ.isOpen.measurableSet]
        filter_upwards [h_ae_ne_x] with y hyx hyΩ
        have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_order.mp hε_tendsto).2 ‖x - y‖ hxy_pos] with m hm
        rw [mollifiedGreen_eq_boundaryGreenKernel_of_lt_dist (hN := hN) (hε_pos m) hx hyΩ hm]
    have h_rhs_lim : Tendsto (fun m ↦ ∫ y, u y * collarMollifier N (ε m) (x - y)) atTop (𝓝 (u x)) :=
      tendsto_integral_mul_collarMollifier hN
        ((hu_cont x (subset_closure hx)).continuousAt
          (mem_nhds_iff.mpr ⟨Ω, subset_closure, hΩ.isOpen, hx⟩))
        hε_top
        ((hu_cont.mono (hcb_top_sub.trans subset_closure)).integrableOn_compact
          (isCompact_closedBall x ε_top))
        hε_pos hε_lt hε_tendsto
    refine ⟨hG_int, tendsto_nhds_unique h_rhs_lim ?_⟩
    exact h_lhs_lim.congr' (Eventually.of_forall fun m ↦ hm_eq m)
  refine ⟨fun x hx ↦ (hpoint x hx).1, fun x hx_cl ↦ ?_⟩
  by_cases hxΩ : x ∈ Ω
  · exact (hpoint x hxΩ).2
  · have hx_fr : x ∈ frontier Ω := hΩ.isOpen.frontier_eq ▸ ⟨hx_cl, hxΩ⟩
    rw [hu_fr x hx_fr, dirichletGreenOp_eq_zero_of_notMem (fun y ↦ -Δ u y) hxΩ]

/-- **Unit-ball torsion potential**: on the unit ball `Metric.ball 0 1 ⊆ ℝ^N` (`1 ≤ N`),
`dirichletGreenOp N (Metric.ball 0 1) (fun _ ↦ 1) x = ballTorsion N x` for all
`x ∈ closure (Metric.ball 0 1)`. -/
theorem dirichletGreenOp_unitBall_one {N : ℕ} (hN : 1 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) :
    dirichletGreenOp N (Metric.ball 0 1) (fun _ ↦ 1) x = ballTorsion N x := by
  have hB : IsC2Domain hN (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := isC2Domain_unitBall hN
  have hrep := (dirichletGreenOp_neg_laplacian_eq hB
    (contDiff_ballTorsion N).continuous.continuousOn
    ((contDiff_ballTorsion N).of_le (by simp)).contDiffOn
    (fun z hz ↦ ballTorsion_eq_zero_of_mem_frontier N hz)
    (Or.inl fun y _ ↦ by rw [neg_laplacian_ballTorsion hN]; exact zero_le_one)).2 x hx
  have hfun : (fun y : EuclideanSpace ℝ (Fin N) ↦ -Δ (ballTorsion N) y) = fun _ ↦ 1 :=
    funext fun y ↦ neg_laplacian_ballTorsion hN y
  rw [hfun] at hrep
  exact hrep.symm

end Representation

end TauCeti.PDE
