/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelGehring
public import PaperLib.Analysis.HarmonicAnalysis.NontangentialMaximal
import PaperLib.Analysis.HarmonicAnalysis.HardyLittlewoodMaximal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Dahlberg's $L^2$ Nontangential Maximal Function Bound on Smooth Star Domains

This module establishes Dahlberg's $L^2$ nontangential maximal function estimate on smooth
star-shaped domains in $\mathbb{R}^3$ (`SmoothStarDomain`) with uniform constants depending only on
`(rMin, rMax, M, α)`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.MeasureTheory.exists_dahlberg_ntMax_l2_bound`: Dahlberg's $L^2$ bound for
  `PaperLib.Analysis.HarmonicAnalysis.ntMax D.openSet α u` for any harmonic function `u` on
  `D.openSet` continuous on `closure D.openSet`. The proof combines the Gehring
  $B_{2 + \varepsilon_0}$ reverse Hölder bound (`CostabelGehring`), Hölder's inequality with
  conjugate exponent $q = (2 + \varepsilon_0)/(1 + \varepsilon_0) < 2$, boundary Hölder decay of
  harmonic measure (`CostabelCarleson`), and the strong-type $(2/q, 2/q)$ inequality
  `PaperLib.Analysis.HarmonicAnalysis.hlMaximal_strong_lp_of_isDoubling` for
  `PaperLib.Analysis.HarmonicAnalysis.centeredHLMaximal` on
  `(frontier D.openSet, D.boundaryMeasure)`.

## References

* B. E. J. Dahlberg, *Estimates of harmonic measure* (1977), Arch. Ration. Mech. Anal. 65(3),
  275–288, doi:10.1007/bf00280445.
* B. E. J. Dahlberg, *On the Poisson integral for Lipschitz and $C^1$-domains* (1979),
  Studia Math. 66(1), 13–24, doi:10.4064/sm-66-1-13-24.
* J. B. Garnett and D. E. Marshall, *Harmonic Measure* (2005), New Mathematical Monographs 2,
  Cambridge University Press, doi:10.1017/cbo9780511546617.

## Tags

Dahlberg theorem, nontangential maximal function, harmonic measure, reverse Hölder
-/

open MeasureTheory Metric Set Filter InnerProductSpace PaperLib.Analysis.HarmonicAnalysis
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

public section

noncomputable section

/-! ### Part 1: Centered Hardy–Littlewood maximal helpers -/

private lemma setLIntegral_ball_le_measure_mul_centeredHLMaximal {X F : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] (μ : Measure X) (f : X → F)
    (x : X) {r : ℝ} (hr : 0 < r) (hμ : μ (ball x r) ≠ ∞) :
    ∫⁻ y in ball x r, ‖f y‖ₑ ∂μ ≤ μ (ball x r) * centeredHLMaximal μ f x := by
  by_cases h0 : μ (ball x r) = 0
  · rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    exact zero_le
  · have havg := setLAverage_le_centeredHLMaximal μ f x hr
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl hμ)] at havg
    exact havg.trans_eq (mul_comm _ _)

private lemma lintegral_rpow_centeredHLMaximal_ennreal_le_of_isDoubling {X : Type*}
    [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {C : ℝ≥0} {μ : Measure X} (hμ : IsDoublingMeasureWith C μ)
    {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, centeredHLMaximal μ g x ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * (C : ℝ≥0∞) ^ 3 * ∫⁻ x, g x ^ p ∂μ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_e : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans hp_e).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hg_enorm : AEMeasurable (fun y ↦ ‖g y‖ₑ) μ := by simpa only [eNorm_eq_self] using hg
  have h_lp := hlMaximal_strong_lp_of_isDoubling hμ hg_enorm hp_e
  have hMg_sm : AEStronglyMeasurable (centeredHLMaximal μ g) μ :=
    (measurable_centeredHLMaximal_of_isDoubling hμ hg_enorm).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hMg_sm,
    hlStrongLpConst_of_ne_top _ hp_e hp_ne_top, ENNReal.toReal_ofReal hp_pos.le] at h_lp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le] at h_lp
  have hpow := ENNReal.rpow_le_rpow h_lp hp_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
  simpa only [eNorm_eq_self] using hpow

/-! ### Part 2: Uniform finite covering of boundary subsets -/

private lemma exists_frontier_subset_ball_cover {rMin rMax M K : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) (hK : 0 < K) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q : Euclid3}, Q ∈ frontier D.openSet →
      ∀ {R s : ℝ}, 0 < R → 0 < s → R ≤ K * s →
      ∀ {S : Set Euclid3}, S ⊆ frontier D.openSet ∩ ball Q R →
      ∀ {f : Euclid3 → ℝ≥0∞} {B : ℝ≥0∞},
        (∀ P ∈ S, ∫⁻ y in ball P s, f y ∂D.surfaceMeasure ≤ B) →
        ∫⁻ y in S, f y ∂D.surfaceMeasure ≤ (N : ℝ≥0∞) * B := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  set L_hi : ℝ := 8 * M + 8 * rMax
  have hLhi_pos : 0 < L_hi := by positivity
  set c_loc : ℝ := rMin / (32 * K * L_hi)
  have hcloc_pos : 0 < c_loc := by positivity
  set N₁ : ℕ := (2 * (Nat.ceil (4 / c_loc) + 1) + 1) ^ 2
  set c_glob : ℝ := rMin / (1920 * K * L_hi)
  have hcglob_pos : 0 < c_glob := by positivity
  set N₂ : ℕ := (2 * (Nat.ceil (4 / c_glob) + 1) + 1) ^ 2
  set N : ℕ := max N₁ (6 * N₂)
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨N, hN_pos, fun D hDmin hDmax hDM {Q} hQ {R s} hR hs hRK {S} hS {f B} hfB ↦ ?_⟩
  have hcover_sum : ∀ {M₀ : ℕ} (c : Fin M₀ → Euclid3),
      S ⊆ ⋃ i, ball (c i) (s / 2) →
      ∫⁻ y in S, f y ∂D.surfaceMeasure ≤ (M₀ : ℝ≥0∞) * B := fun {M₀} c hcov ↦ by
    have hS_cov : S ⊆ ⋃ i, (S ∩ ball (c i) (s / 2)) := fun y hy ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hy)
      exact mem_iUnion.mpr ⟨i, hy, hi⟩
    calc ∫⁻ y in S, f y ∂D.surfaceMeasure
        ≤ ∫⁻ y in ⋃ i, (S ∩ ball (c i) (s / 2)), f y ∂D.surfaceMeasure := lintegral_mono_set hS_cov
      _ ≤ ∑' i : Fin M₀, ∫⁻ y in S ∩ ball (c i) (s / 2), f y ∂D.surfaceMeasure :=
          lintegral_iUnion_le _ _
      _ = ∑ i : Fin M₀, ∫⁻ y in S ∩ ball (c i) (s / 2), f y ∂D.surfaceMeasure := tsum_fintype _
      _ ≤ ∑ _i : Fin M₀, B := Finset.sum_le_sum fun i _ ↦ by
          by_cases hne : (S ∩ ball (c i) (s / 2)).Nonempty
          · obtain ⟨P, hPS, hPb⟩ := hne
            have hsubP : S ∩ ball (c i) (s / 2) ⊆ ball P s := fun y ⟨_, hyb⟩ ↦ by
              rw [mem_ball] at hyb hPb ⊢
              calc dist y P ≤ dist y (c i) + dist (c i) P := dist_triangle y (c i) P
                _ = dist y (c i) + dist P (c i) := by rw [dist_comm (c i) P]
                _ < s / 2 + s / 2 := add_lt_add hyb hPb
                _ = s := add_halves s
            exact (lintegral_mono_set hsubP).trans (hfB P hPS)
          · rw [not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, lintegral_zero_measure]
            exact zero_le
      _ = (M₀ : ℝ≥0∞) * B := by simp
  by_cases hsmall : R ≤ rMin / 960
  · obtain ⟨θ₀, hθ₀⟩ := D.range_bdryMap ▸ hQ
    obtain ⟨idx, x₀, hx₀_mem, hx₀_eq⟩ := exists_hemiChart_mem_closedBall θ₀
    have hQ_eq : D.hemiBdryMap idx x₀ = Q := by
      rw [← hθ₀, SmoothStarDomain.hemiBdryMap_def, SmoothStarDomain.bdryMap_apply, hx₀_eq]
    set ρ : ℝ := 8 * R / rMin
    have hρ_pos : 0 < ρ := by positivity
    have h2ρ_le : 2 * ρ ≤ 1 / 60 := by
      dsimp only [ρ]; rw [show 2 * (8 * R / rMin) = 16 * R / rMin by ring, div_le_iff₀ hrMin]
      linarith
    have hsub17 : ball x₀ (2 * ρ) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) := fun u hu ↦ by
      rw [mem_ball_zero_iff]
      have h1 : ‖u - x₀‖ < 2 * ρ := by simpa [mem_ball, dist_eq_norm] using hu
      have h2 : ‖x₀‖ ≤ 5 / 6 := by simpa [mem_closedBall_zero_iff] using hx₀_mem
      have htri : ‖u‖ ≤ ‖u - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (u - x₀) x₀
      linarith
    have hsub9 : ball x₀ (2 * ρ) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
      hsub17.trans (ball_subset_ball (by norm_num))
    have hfr_sub : frontier D.openSet ∩ ball Q R ⊆ D.hemiBdryMap idx '' ball x₀ (2 * ρ) := by
      have h1 := D.frontier_inter_ball_subset_hemiBdryMap idx (r' := R) hρ_pos hsub17
        (mem_ball_self hρ_pos)
        (by rw [hDmin]; dsimp only [ρ]; field_simp [hrMin.ne']; exact le_rfl)
      rwa [hQ_eq] at h1
    obtain ⟨centers, hcen_mem, hcen_cov⟩ := exists_euclid2_ball_grid_cover hcloc_pos x₀
      (by positivity : 0 < 2 * ρ)
    have hS_cov : S ⊆ ⋃ i : Fin N₁, ball (D.hemiBdryMap idx (centers i)) (s / 2) := fun y hy ↦ by
      obtain ⟨u, hu, rfl⟩ := hfr_sub (hS hy)
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcen_cov hu)
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rw [mem_ball, dist_eq_norm]
      have hdist := D.hemiBdryMap_dist_upper idx (hsub9 hu) (hsub9 (hcen_mem i))
      rw [hDM, hDmax] at hdist
      have h1 : ‖u - centers i‖ < c_loc * (2 * ρ) := by simpa [mem_ball, dist_eq_norm] using hi
      have h2 : L_hi * (c_loc * (2 * ρ)) ≤ s / 2 := by
        have heq : L_hi * (c_loc * (2 * ρ)) = R / (2 * K) := by
          dsimp only [L_hi, c_loc, ρ]; field_simp [hrMin.ne', hK.ne', hLhi_pos.ne']; ring
        rw [heq, div_le_iff₀ (by positivity)]
        linarith
      have h3 : (8 * M + 8 * rMax) * ‖u - centers i‖ < L_hi * (c_loc * (2 * ρ)) := by
        dsimp only [L_hi]; exact mul_lt_mul_of_pos_left h1 hLhi_pos
      linarith
    exact (hcover_sum (fun i ↦ D.hemiBdryMap idx (centers i)) hS_cov).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) zero_le)
  · push Not at hsmall
    obtain ⟨centers, hcen_mem, hcen_cov⟩ := exists_euclid2_ball_grid_cover hcglob_pos
      (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) < 17 / 20)
    let e : Fin (6 * N₂) ≃ (Fin 3 × Bool) × Fin N₂ :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    have hS_cov : S ⊆ ⋃ j : Fin (6 * N₂),
        ball (D.hemiBdryMap (e j).1 (centers (e j).2)) (s / 2) := fun y hy ↦ by
      obtain ⟨θ, hθ⟩ := D.range_bdryMap ▸ (hS hy).1
      obtain ⟨idx, u, hu_mem, hu_eq⟩ := exists_hemiChart_mem_closedBall θ
      have hu17 : u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) := by
        rw [mem_ball_zero_iff]
        have : ‖u‖ ≤ 5 / 6 := by simpa [mem_closedBall_zero_iff] using hu_mem
        linarith
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcen_cov hu17)
      refine mem_iUnion.mpr ⟨e.symm (idx, i), ?_⟩
      simp only [Equiv.apply_symm_apply, mem_ball, dist_eq_norm]
      have hy_eq : y = D.hemiBdryMap idx u := by
        rw [← hθ, SmoothStarDomain.hemiBdryMap_def, SmoothStarDomain.bdryMap_apply, hu_eq]
      rw [hy_eq]
      have hsub9 : ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) ⊆
          ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) := ball_subset_ball (by norm_num)
      have hdist := D.hemiBdryMap_dist_upper idx (hsub9 hu17) (hsub9 (hcen_mem i))
      rw [hDM, hDmax] at hdist
      have h1 : ‖u - centers i‖ < c_glob * (17 / 20) := by simpa [mem_ball, dist_eq_norm] using hi
      have h2 : L_hi * (c_glob * (17 / 20)) ≤ s / 2 := by
        have hs_ge : rMin / (960 * K) ≤ s := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have h3 : L_hi * c_glob = rMin / (1920 * K) := by
          dsimp only [c_glob]; field_simp [hLhi_pos.ne']
        have h4 : L_hi * (c_glob * (17 / 20)) = (17 / 20) * (rMin / (1920 * K)) := by
          rw [← mul_assoc, h3]; ring
        rw [h4]
        have h5 : rMin / (1920 * K) = (rMin / (960 * K)) / 2 := by ring
        linarith [div_nonneg hrMin.le (by positivity : (0 : ℝ) ≤ 1920 * K)]
      have h3 : (8 * M + 8 * rMax) * ‖u - centers i‖ < L_hi * (c_glob * (17 / 20)) := by
        dsimp only [L_hi]; exact mul_lt_mul_of_pos_left h1 hLhi_pos
      linarith
    exact (hcover_sum (fun j ↦ D.hemiBdryMap (e j).1 (centers (e j).2)) hS_cov).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) zero_le)

/-! ### Part 3: Dahlberg's $L^2$ nontangential maximal function bound -/

/-- **Dahlberg's $L^2$ nontangential maximal function estimate**: for every smooth star-shaped
domain `D` with parameters `(rMin, rMax, M)`, every aperture `α > 1`, and every harmonic function
`u` on `D.openSet` continuous on `closure D.openSet`, the $L^2(\partial D, d\sigma_D)$ norm of
`ntMax D.openSet α u` is bounded by a uniform constant `C(rMin, rMax, M, α)` times the $L^2$ norm
of `u` on `∂D`. -/
theorem exists_dahlberg_ntMax_l2_bound {rMin rMax M α : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) (hα : 1 < α) :
    ∃ C_dahl > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {u : Euclid3 → ℝ}, HarmonicOnNhd u D.openSet →
        ContinuousOn u (closure D.openSet) →
        ∫⁻ Q, ntMax D.openSet α u Q ^ (2 : ℝ) ∂D.surfaceMeasure ≤
          ENNReal.ofReal C_dahl *
            ∫⁻ Q, ENNReal.ofReal |u Q| ^ (2 : ℝ) ∂D.surfaceMeasure := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  have hα_pos : 0 < α := zero_lt_one.trans hα
  obtain ⟨ε₀, hε₀, C_sep, hCsep, r_max, hrmax, C_rh, hCrh, hrh⟩ :=
    exists_poissonKernel_reverseHolder_gehring hrMin hrMinMax hM
  obtain ⟨C_hm, hChm, α_hm, hαhm, hhm_decay⟩ :=
    exists_harmonicMeasure_compl_ball_le (M := M) hrMin hrMinMax
  set p : ℝ := 2 + ε₀
  set q : ℝ := (2 + ε₀) / (1 + ε₀)
  have hp_gt2 : 2 < p := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hq_gt1 : 1 < q := by
    dsimp only [q]; rw [one_lt_div (by positivity)]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  have hq_lt2 : q < 2 := by
    dsimp only [q]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    dsimp only [p, q]; field_simp [(by positivity : (0 : ℝ) < 2 + ε₀).ne',
      (by positivity : (0 : ℝ) < 1 + ε₀).ne']; ring
  have h2q_gt1 : 1 < 2 / q := by rw [one_lt_div hq_pos]; exact hq_lt2
  set C_sep' : ℝ := max C_sep 1
  have hCsep'_ge1 : 1 ≤ C_sep' := le_max_right _ _
  have hCsep'_pos : 0 < C_sep' := zero_lt_one.trans_le hCsep'_ge1
  set r_max' : ℝ := min r_max (2 * rMax)
  have hrmax'_pos : 0 < r_max' := lt_min hrmax (by positivity)
  set K_near : ℝ := max (4 * α * C_sep') (4 * α * rMax / r_max')
  have hKnear_pos : 0 < K_near := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set K_shell : ℝ := max (8 * C_sep') (4 * rMax / r_max')
  have hKshell_pos : 0 < K_shell := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨N_near, hNnear_pos, hcov_near⟩ :=
    exists_frontier_subset_ball_cover hrMin hrMinMax hM hKnear_pos
  obtain ⟨N_shell, hNshell_pos, hcov_shell⟩ :=
    exists_frontier_subset_ball_cover hrMin hrMinMax hM hKshell_pos
  set C_up : ℝ := surfaceUpperConst rMin rMax M
  have hCup_pos : 0 < C_up := surfaceUpperConst_pos hrMin hrMax
  set c_lo : ℝ := surfaceLowerConst rMin rMax M
  have hclo_pos : 0 < c_lo := surfaceLowerConst_pos hrMin hrMax hM
  set t_geo : ℝ := (2 : ℝ) ^ (-α_hm)
  have ht_pos : 0 < t_geo := Real.rpow_pos_of_pos two_pos _
  have ht_lt1 : t_geo < 1 := by
    dsimp only [t_geo]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hαhm.1)
  set A_near : ℝ := (N_near : ℝ) * C_rh ^ (1 / p) * (C_up * (2 * K_near) ^ 2 / c_lo) ^ (1 / q)
  set A_shell : ℝ := (N_shell : ℝ) * C_rh ^ (1 / p) * (C_up * (3 * K_shell) ^ 2 / c_lo) ^ (1 / q) *
    C_hm * (1 - t_geo)⁻¹
  set C_pt : ℝ := A_near + A_shell
  have hCpt_pos : 0 < C_pt := by
    have h1 : 0 < A_near := mul_pos (mul_pos (Nat.cast_pos.mpr hNnear_pos)
      (Real.rpow_pos_of_pos hCrh _)) (Real.rpow_pos_of_pos (by positivity) _)
    have h2 : 0 < A_shell := mul_pos (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hNshell_pos)
      (Real.rpow_pos_of_pos hCrh _)) (Real.rpow_pos_of_pos (by positivity) _)) hChm)
      (inv_pos.mpr (sub_pos.mpr ht_lt1))
    linarith
  set C_doub : ℝ := surfaceDoublingConst rMin rMax M
  have hCdoub_pos : 0 < C_doub := surfaceDoublingConst_pos hrMin hrMax hM
  set C_max : ℝ := ((2 / q) * (2 : ℝ) ^ (2 / q) / (2 / q - 1)) * C_doub ^ 3
  have hCmax_pos : 0 < C_max := by
    have h1 : 0 < 2 / q - 1 := sub_pos.mpr h2q_gt1
    have h2 : 0 < (2 : ℝ) ^ (2 / q) := Real.rpow_pos_of_pos two_pos _
    positivity
  set C_dahl : ℝ := C_pt ^ 2 * C_max
  have hCdahl_pos : 0 < C_dahl := mul_pos (sq_pos_of_pos hCpt_pos) hCmax_pos
  refine ⟨C_dahl, hCdahl_pos, fun D hDmin hDmax hDM {u} hu huc ↦ ?_⟩
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  have : IsFiniteMeasure D.boundaryMeasure := D.isFiniteMeasure_boundaryMeasure
  let g_q : frontier D.openSet → ℝ≥0∞ := fun P ↦ ENNReal.ofReal |u P| ^ q
  have hgq_cont : Continuous g_q :=
    (ENNReal.continuous_rpow_const (y := q)).comp
      (ENNReal.continuous_ofReal.comp
        (continuous_abs.comp ((huc.mono frontier_subset_closure).comp_continuous
          continuous_subtype_val fun P ↦ P.2)))
  let Mq : frontier D.openSet → ℝ≥0∞ := fun Q ↦
    centeredHLMaximal D.boundaryMeasure g_q Q ^ (1 / q)
  -- Helper: Hölder + Gehring on any single separated ball `ball P s`
  have hball_holder : ∀ {Q P : Euclid3} (hQ : Q ∈ frontier D.openSet) (hP : P ∈ frontier D.openSet)
      {x : Euclid3} (hx : x ∈ D.openSet) {s R_big K_rat : ℝ}
      (hs : 0 < s) (hs_max : s ≤ r_max') (hR_pos : 0 < R_big)
      (hKrat : R_big ≤ K_rat * s) (hKrat_pos : 0 < K_rat)
      (hsub_big : ball P s ⊆ ball Q R_big)
      (hx_out : x ∉ closedBall P (C_sep * s)),
      ∫⁻ y in ball P s, ENNReal.ofReal (D.poissonKernel x y) * ENNReal.ofReal |u y|
          ∂D.surfaceMeasure ≤
        ENNReal.ofReal (C_rh ^ (1 / p) * (C_up * K_rat ^ 2 / c_lo) ^ (1 / q)) *
          D.harmonicMeasure x (ball P (C_sep * s / 2)) * Mq ⟨Q, hQ⟩ := by
    intro Q P hQ hP x hx s R_big K_rat hs hs_max hR_pos hKrat hKrat_pos hsub_big hx_out
    have hfk_ae : AEMeasurable (fun y ↦ ENNReal.ofReal (D.poissonKernel x y))
        (D.surfaceMeasure.restrict (ball P s)) := by
      have hmeas : Measurable ((frontier D.openSet).indicator fun y ↦
          ENNReal.ofReal (D.poissonKernel x y)) :=
        measurable_indicator_of_continuousOn isClosed_frontier.measurableSet
          (ENNReal.continuous_ofReal.comp_continuousOn (D.poissonKernel_continuousOn hx))
      refine hmeas.aemeasurable.congr ?_
      filter_upwards [ae_restrict_of_ae (ae_iff.mpr D.surfaceMeasure_compl_frontier)] with y hy
      simp [indicator_of_mem hy]
    have hfu_ae : AEMeasurable (fun y ↦ ENNReal.ofReal |u y|)
        (D.surfaceMeasure.restrict (ball P s)) := by
      have hmeas : Measurable ((frontier D.openSet).indicator fun y ↦ ENNReal.ofReal |u y|) :=
        measurable_indicator_of_continuousOn isClosed_frontier.measurableSet
          (ENNReal.continuous_ofReal.comp_continuousOn
            (continuous_abs.comp_continuousOn (huc.mono frontier_subset_closure)))
      refine hmeas.aemeasurable.congr ?_
      filter_upwards [ae_restrict_of_ae (ae_iff.mpr D.surfaceMeasure_compl_frontier)] with y hy
      simp [indicator_of_mem hy]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (D.surfaceMeasure.restrict (ball P s))
      hpq hfk_ae hfu_ae
    have hrh_app := hrh D hDmin hDmax hDM hP hs (hs_max.trans (min_le_left _ _)) hx hx_out
    have hσP_pos : 0 < D.surfaceMeasure (ball P s) := by
      have hs_2rMax : s ≤ 2 * D.rMax := hDmax.symm ▸ (hs_max.trans (min_le_right _ _))
      have h1 := D.surfaceMeasure_real_ball_ge hP hs hs_2rMax
      rw [hDmin, hDmax, hDM] at h1
      have h2 : 0 < D.surfaceMeasure.real (ball P s) := lt_of_lt_of_le (by positivity) h1
      rw [measureReal_def] at h2
      exact ENNReal.toReal_pos_iff.mp h2 |>.1
    have hσP_ne0 : D.surfaceMeasure (ball P s) ≠ 0 := hσP_pos.ne'
    have hσP_ne_top : D.surfaceMeasure (ball P s) ≠ ∞ := measure_ne_top _ _
    have hp_bound : (∫⁻ y in ball P s, ENNReal.ofReal (D.poissonKernel x y) ^ p
        ∂D.surfaceMeasure) ^ (1 / p) ≤
        ENNReal.ofReal (C_rh ^ (1 / p)) * D.surfaceMeasure (ball P s) ^ (-(1 / q)) *
          D.harmonicMeasure x (ball P (C_sep * s / 2)) := by
      have hpow := ENNReal.rpow_le_rpow hrh_app (by positivity : (0 : ℝ) ≤ 1 / p)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 + ε₀) * (1 / p) = 1 / q by
          dsimp only [p, q]; field_simp [hp_pos.ne', (by positivity : (0 : ℝ) < 1 + ε₀).ne'],
        show (2 + ε₀) * (1 / p) = 1 by dsimp only [p]; field_simp [hp_pos.ne'],
        ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos hCrh] at hpow
      have hmul := mul_le_mul_of_nonneg_left hpow
        (zero_le : (0 : ℝ≥0∞) ≤ D.surfaceMeasure (ball P s) ^ (-(1 / q)))
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ hσP_ne0 hσP_ne_top, neg_add_cancel,
        ENNReal.rpow_zero, one_mul] at hmul
      exact hmul.trans_eq (by ring)
    have hσ_ratio : D.surfaceMeasure (ball Q R_big) ≤
        ENNReal.ofReal (C_up * K_rat ^ 2 / c_lo) * D.surfaceMeasure (ball P s) := by
      have hup : D.surfaceMeasure.real (ball Q R_big) ≤ C_up * R_big ^ 2 := by
        calc D.surfaceMeasure.real (ball Q R_big)
            ≤ D.surfaceMeasure.real (closedBall Q R_big) :=
              measureReal_mono ball_subset_closedBall (measure_ne_top _ _)
          _ ≤ surfaceUpperConst D.rMin D.rMax D.M * R_big ^ 2 :=
              D.surfaceMeasure_real_closedBall_le hQ hR_pos
          _ = C_up * R_big ^ 2 := by rw [hDmin, hDmax, hDM]
      have hlo : c_lo * s ^ 2 ≤ D.surfaceMeasure.real (ball P s) := by
        have h1 := D.surfaceMeasure_real_ball_ge hP hs
          (hDmax.symm ▸ (hs_max.trans (min_le_right _ _)))
        rwa [hDmin, hDmax, hDM] at h1
      have hreal : D.surfaceMeasure.real (ball Q R_big) ≤
          (C_up * K_rat ^ 2 / c_lo) * D.surfaceMeasure.real (ball P s) := by
        have hR2 : R_big ^ 2 ≤ (K_rat * s) ^ 2 := pow_le_pow_left₀ hR_pos.le hKrat 2
        calc D.surfaceMeasure.real (ball Q R_big) ≤ C_up * R_big ^ 2 := hup
          _ ≤ C_up * (K_rat * s) ^ 2 := mul_le_mul_of_nonneg_left hR2 hCup_pos.le
          _ = (C_up * K_rat ^ 2 / c_lo) * (c_lo * s ^ 2) := by field_simp [hclo_pos.ne']
          _ ≤ (C_up * K_rat ^ 2 / c_lo) * D.surfaceMeasure.real (ball P s) :=
              mul_le_mul_of_nonneg_left hlo (by positivity)
      rw [← ENNReal.ofReal_toReal (measure_ne_top D.surfaceMeasure (ball Q R_big)),
        ← ENNReal.ofReal_toReal (measure_ne_top D.surfaceMeasure (ball P s)),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hq_bound : (∫⁻ y in ball P s, ENNReal.ofReal |u y| ^ q ∂D.surfaceMeasure) ^ (1 / q) ≤
        ENNReal.ofReal ((C_up * K_rat ^ 2 / c_lo) ^ (1 / q)) *
          D.surfaceMeasure (ball P s) ^ (1 / q) * Mq ⟨Q, hQ⟩ := by
      have hfuq_meas : Measurable ((frontier D.openSet).indicator fun y ↦
          ENNReal.ofReal |u y| ^ q) :=
        measurable_indicator_of_continuousOn isClosed_frontier.measurableSet
          ((ENNReal.continuous_rpow_const (y := q)).comp_continuousOn
            (ENNReal.continuous_ofReal.comp_continuousOn
              (continuous_abs.comp_continuousOn (huc.mono frontier_subset_closure))))
      have h1 : ∫⁻ y in ball P s, ENNReal.ofReal |u y| ^ q ∂D.surfaceMeasure ≤
          ∫⁻ y in ball Q R_big, ENNReal.ofReal |u y| ^ q ∂D.surfaceMeasure :=
        lintegral_mono_set hsub_big
      have h2 : ∫⁻ y in ball Q R_big, ENNReal.ofReal |u y| ^ q ∂D.surfaceMeasure =
          ∫⁻ y in ball (⟨Q, hQ⟩ : frontier D.openSet) R_big, g_q y ∂D.boundaryMeasure := by
        have hae1 : ∫⁻ y in ball Q R_big, ENNReal.ofReal |u y| ^ q ∂D.surfaceMeasure =
            ∫⁻ y in ball Q R_big, ((frontier D.openSet).indicator
              (fun z ↦ ENNReal.ofReal |u z| ^ q)) y ∂D.surfaceMeasure := by
          refine setLIntegral_congr_fun_ae measurableSet_ball ?_
          filter_upwards [ae_iff.mpr D.surfaceMeasure_compl_frontier] with y hy _
          simp [indicator_of_mem hy]
        rw [hae1, ← D.setLIntegral_boundaryMeasure_ball ⟨Q, hQ⟩ R_big hfuq_meas]
        refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
        rw [indicator_of_mem y.2]
      have h3 : ∫⁻ y in ball (⟨Q, hQ⟩ : frontier D.openSet) R_big, g_q y ∂D.boundaryMeasure ≤
          D.boundaryMeasure (ball (⟨Q, hQ⟩ : frontier D.openSet) R_big) *
            centeredHLMaximal D.boundaryMeasure g_q ⟨Q, hQ⟩ := by
        simpa only [eNorm_eq_self] using
          setLIntegral_ball_le_measure_mul_centeredHLMaximal (μ := D.boundaryMeasure)
            (f := g_q) (x := ⟨Q, hQ⟩) hR_pos (measure_ne_top _ _)
      rw [D.boundaryMeasure_ball ⟨Q, hQ⟩ R_big] at h3
      have hcomb : ∫⁻ y in ball P s, ENNReal.ofReal |u y| ^ q ∂D.surfaceMeasure ≤
          ENNReal.ofReal (C_up * K_rat ^ 2 / c_lo) * D.surfaceMeasure (ball P s) *
            centeredHLMaximal D.boundaryMeasure g_q ⟨Q, hQ⟩ :=
        h1.trans ((h2.le.trans h3).trans (mul_le_mul_of_nonneg_right hσ_ratio zero_le))
      have hpow := ENNReal.rpow_le_rpow hcomb (by positivity : (0 : ℝ) ≤ 1 / q)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity)] at hpow
      exact hpow
    calc ∫⁻ y in ball P s, ENNReal.ofReal (D.poissonKernel x y) * ENNReal.ofReal |u y|
            ∂D.surfaceMeasure
        ≤ (∫⁻ y in ball P s, ENNReal.ofReal (D.poissonKernel x y) ^ p ∂D.surfaceMeasure) ^ (1 / p) *
            (∫⁻ y in ball P s, ENNReal.ofReal |u y| ^ q ∂D.surfaceMeasure) ^ (1 / q) := hhold
      _ ≤ (ENNReal.ofReal (C_rh ^ (1 / p)) * D.surfaceMeasure (ball P s) ^ (-(1 / q)) *
            D.harmonicMeasure x (ball P (C_sep * s / 2))) *
            (ENNReal.ofReal ((C_up * K_rat ^ 2 / c_lo) ^ (1 / q)) *
              D.surfaceMeasure (ball P s) ^ (1 / q) * Mq ⟨Q, hQ⟩) :=
          mul_le_mul' hp_bound hq_bound
      _ = ENNReal.ofReal (C_rh ^ (1 / p)) * ENNReal.ofReal ((C_up * K_rat ^ 2 / c_lo) ^ (1 / q)) *
            (D.surfaceMeasure (ball P s) ^ (-(1 / q)) * D.surfaceMeasure (ball P s) ^ (1 / q)) *
            D.harmonicMeasure x (ball P (C_sep * s / 2)) * Mq ⟨Q, hQ⟩ := by ring
      _ = ENNReal.ofReal (C_rh ^ (1 / p) * (C_up * K_rat ^ 2 / c_lo) ^ (1 / q)) *
            D.harmonicMeasure x (ball P (C_sep * s / 2)) * Mq ⟨Q, hQ⟩ := by
          rw [← ENNReal.rpow_add _ _ hσP_ne0 hσP_ne_top, neg_add_cancel, ENNReal.rpow_zero,
            mul_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg hCrh.le _)]
  -- Pointwise nontangential bound: `ntMax D.openSet α u Q ≤ ENNReal.ofReal C_pt * Mq Q`
  have hpt : ∀ (Q : frontier D.openSet),
      ntMax D.openSet α u Q ≤ ENNReal.ofReal C_pt * Mq Q := by
    intro Q
    refine ntMax_le fun x hx ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    obtain ⟨hxD, hdist_xQ⟩ := (mem_ntCone_iff_norm D.openSet α Q.1 x).mp hx
    have hfr_compl : ∀ {P : Euclid3}, P ∈ frontier D.openSet → P ∈ D.openSetᶜ :=
      fun {P} hP hmem ↦ hP.2 (D.isOpen_openSet.interior_eq.symm ▸ hmem)
    have hδ_pos : 0 < Metric.infDist x D.openSetᶜ :=
      (D.isOpen_openSet.isClosed_compl.notMem_iff_infDist_pos
        ⟨Q.1, hfr_compl Q.2⟩).mp (not_not.mpr hxD)
    set δ : ℝ := Metric.infDist x D.openSetᶜ
    have hδ_le_xQ : δ ≤ ‖x - Q.1‖ := by
      have := Metric.infDist_le_dist_of_mem (x := x) (hfr_compl Q.2)
      rwa [dist_eq_norm] at this
    have hδ_lt_2rMax : δ < 2 * rMax := by
      have hx_lt : ‖x‖ < rMax := by
        have h1 : ‖x‖ / D.rMax ≤ D.gauge x := D.div_rMax_le_gauge x
        have h2 : D.gauge x < 1 := D.mem_openSet_iff.mp hxD
        rw [hDmax] at h1; exact (div_lt_one hrMax).mp (h1.trans_lt h2)
      have hQ_le : ‖(Q : Euclid3)‖ ≤ rMax := hDmax ▸ D.norm_le_rMax_of_mem_frontier Q.2
      have htri : ‖x - Q.1‖ ≤ ‖x‖ + ‖(Q : Euclid3)‖ := norm_sub_le _ _
      linarith
    have hux_le : ENNReal.ofReal |u x| ≤
        ∫⁻ y in frontier D.openSet,
          ENNReal.ofReal (D.poissonKernel x y) * ENNReal.ofReal |u y| ∂D.surfaceMeasure := by
      rw [D.harmonic_eq_integral_poissonKernel hxD hu huc]
      have hint : Integrable (fun y ↦ D.poissonKernel x y * |u y|) D.surfaceMeasure :=
        D.integrable_surfaceMeasure_of_continuousOn
          ((D.poissonKernel_continuousOn hxD).mul
            (continuous_abs.comp_continuousOn (huc.mono frontier_subset_closure)))
      have habs : |∫ y, D.poissonKernel x y * u y ∂D.surfaceMeasure| ≤
          ∫ y, D.poissonKernel x y * |u y| ∂D.surfaceMeasure := by
        calc |∫ y, D.poissonKernel x y * u y ∂D.surfaceMeasure|
            ≤ ∫ y, |D.poissonKernel x y * u y| ∂D.surfaceMeasure :=
              abs_integral_le_integral_abs
          _ = ∫ y, D.poissonKernel x y * |u y| ∂D.surfaceMeasure := by
              refine integral_congr_ae ?_
              filter_upwards [ae_iff.mpr D.surfaceMeasure_compl_frontier] with y hy
              rw [abs_mul, abs_of_nonneg (D.poissonKernel_nonneg hxD hy)]
      have hnn : 0 ≤ᵐ[D.surfaceMeasure] fun y ↦ D.poissonKernel x y * |u y| := by
        filter_upwards [ae_iff.mpr D.surfaceMeasure_compl_frontier] with y hy
        exact mul_nonneg (D.poissonKernel_nonneg hxD hy) (abs_nonneg _)
      calc ENNReal.ofReal |∫ y, D.poissonKernel x y * u y ∂D.surfaceMeasure|
          ≤ ENNReal.ofReal (∫ y, D.poissonKernel x y * |u y| ∂D.surfaceMeasure) :=
            ENNReal.ofReal_le_ofReal habs
        _ = ∫⁻ y, ENNReal.ofReal (D.poissonKernel x y * |u y|) ∂D.surfaceMeasure :=
            ofReal_integral_eq_lintegral_ofReal hint hnn
        _ = ∫⁻ y in frontier D.openSet,
              ENNReal.ofReal (D.poissonKernel x y) * ENNReal.ofReal |u y| ∂D.surfaceMeasure := by
            have hres : D.surfaceMeasure.restrict (frontier D.openSet) = D.surfaceMeasure :=
              Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr D.surfaceMeasure_compl_frontier)
            rw [hres]
            refine lintegral_congr_ae ?_
            filter_upwards [ae_iff.mpr D.surfaceMeasure_compl_frontier] with y hy
            exact ENNReal.ofReal_mul (D.poissonKernel_nonneg hxD hy)
    set R₀ : ℝ := 2 * α * δ
    have hR₀_pos : 0 < R₀ := by positivity
    let f_int : Euclid3 → ℝ≥0∞ :=
      fun y ↦ ENNReal.ofReal (D.poissonKernel x y) * ENNReal.ofReal |u y|
    let A0 : Set Euclid3 := frontier D.openSet ∩ ball Q.1 R₀
    let Ak : ℕ → Set Euclid3 := fun k ↦
      frontier D.openSet ∩ (ball Q.1 (2 * ((2 : ℝ) ^ k * R₀)) \ ball Q.1 ((2 : ℝ) ^ k * R₀))
    have hdecomp : frontier D.openSet ⊆ A0 ∪ ⋃ k : ℕ, Ak k := fun P hP ↦ by
      by_cases hlt : ‖P - Q.1‖ < R₀
      · exact Or.inl ⟨hP, by simpa [mem_ball, dist_eq_norm] using hlt⟩
      · push Not at hlt
        refine Or.inr (mem_iUnion.mpr ?_)
        have hpos : 1 ≤ ‖P - Q.1‖ / R₀ := (one_le_div hR₀_pos).mpr hlt
        obtain ⟨k, hpow_le, hk_lt⟩ := exists_nat_pow_near hpos one_lt_two
        have hpow_lt : ‖P - Q.1‖ / R₀ < 2 * (2 : ℝ) ^ k := by
          simpa [pow_succ'] using hk_lt
        refine ⟨k, hP, ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          have := (div_lt_iff₀ hR₀_pos).mp hpow_lt
          linarith
        · rw [mem_ball, dist_eq_norm, not_lt]
          exact (le_div_iff₀ hR₀_pos).mp hpow_le
    -- Near ball bound
    have hnear_bound : ∫⁻ y in A0, f_int y ∂D.surfaceMeasure ≤ ENNReal.ofReal A_near * Mq Q := by
      set r_near : ℝ := min (δ / (2 * C_sep')) r_max'
      have hrnear_pos : 0 < r_near := lt_min (by positivity) hrmax'_pos
      have hR0_le : R₀ ≤ K_near * r_near := by
        rcases min_cases (δ / (2 * C_sep')) r_max' with ⟨heq, _⟩ | ⟨heq, _⟩
        · dsimp only [r_near]; rw [heq]
          have h1 : 4 * α * C_sep' ≤ K_near := le_max_left _ _
          have h2 : R₀ = (4 * α * C_sep') * (δ / (2 * C_sep')) := by
            dsimp only [R₀]; field_simp [hCsep'_pos.ne']; ring
          rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        · dsimp only [r_near]; rw [heq]
          have h1 : 4 * α * rMax / r_max' ≤ K_near := le_max_right _ _
          have h2 : R₀ ≤ 4 * α * rMax := by
            dsimp only [R₀]
            calc 2 * α * δ ≤ 2 * α * (2 * rMax) :=
                  mul_le_mul_of_nonneg_left hδ_lt_2rMax.le (by positivity)
              _ = 4 * α * rMax := by ring
          have h3 : (4 * α * rMax / r_max') * r_max' = 4 * α * rMax :=
            div_mul_cancel₀ _ hrmax'_pos.ne'
          calc R₀ ≤ 4 * α * rMax := h2
            _ = (4 * α * rMax / r_max') * r_max' := h3.symm
            _ ≤ K_near * r_max' := mul_le_mul_of_nonneg_right h1 hrmax'_pos.le
      have hcov_app := hcov_near D hDmin hDmax hDM Q.2 hR₀_pos hrnear_pos hR0_le
        (S := A0) subset_rfl (f := f_int)
        (B := ENNReal.ofReal (C_rh ^ (1 / p) * (C_up * (2 * K_near) ^ 2 / c_lo) ^ (1 / q)) *
          Mq Q) fun P hP ↦ by
        have hP_fr : P ∈ frontier D.openSet := hP.1
        have hsub2 : ball P r_near ⊆ ball Q.1 (2 * R₀) := fun y hy ↦ by
          rw [mem_ball, dist_eq_norm] at hy ⊢
          have h1 : ‖P - Q.1‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hP.2
          have h2 : r_near ≤ δ / 2 := (min_le_left _ _).trans
            (div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by linarith))
          have htri : ‖y - Q.1‖ ≤ ‖y - P‖ + ‖P - Q.1‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (y - P) (P - Q.1)
          have hδ_lt_R0 : δ / 2 < R₀ := by
            dsimp only [R₀]
            have : δ < α * δ := (lt_mul_iff_one_lt_left hδ_pos).mpr hα
            linarith
          linarith
        have hx_out : x ∉ closedBall P (C_sep * r_near) := by
          rw [mem_closedBall, dist_eq_norm, not_le]
          have h1 : δ ≤ ‖x - P‖ := by
            have := Metric.infDist_le_dist_of_mem (x := x) (hfr_compl hP_fr)
            rwa [dist_eq_norm] at this
          have h2 : C_sep * r_near ≤ δ / 2 := by
            calc C_sep * r_near ≤ C_sep' * (δ / (2 * C_sep')) :=
                  mul_le_mul (le_max_left _ _) (min_le_left _ _) hrnear_pos.le hCsep'_pos.le
              _ = δ / 2 := by field_simp [hCsep'_pos.ne']
          linarith
        have hb := hball_holder Q.2 hP_fr hxD hrnear_pos (min_le_right _ _)
          (by positivity : 0 < 2 * R₀) (by linarith : 2 * R₀ ≤ (2 * K_near) * r_near)
          (by positivity) hsub2 hx_out
        have : IsProbabilityMeasure (D.harmonicMeasure x) :=
          D.isProbabilityMeasure_harmonicMeasure hxD
        have hhm_le1 : D.harmonicMeasure x (ball P (C_sep * r_near / 2)) ≤ 1 :=
          (measure_mono (subset_univ _)).trans_eq measure_univ
        calc ∫⁻ y in ball P r_near, f_int y ∂D.surfaceMeasure
            ≤ ENNReal.ofReal (C_rh ^ (1 / p) * (C_up * (2 * K_near) ^ 2 / c_lo) ^ (1 / q)) *
                D.harmonicMeasure x (ball P (C_sep * r_near / 2)) * Mq Q := hb
          _ ≤ ENNReal.ofReal (C_rh ^ (1 / p) * (C_up * (2 * K_near) ^ 2 / c_lo) ^ (1 / q)) *
                1 * Mq Q := by gcongr
          _ = ENNReal.ofReal (C_rh ^ (1 / p) * (C_up * (2 * K_near) ^ 2 / c_lo) ^ (1 / q)) *
                Mq Q := by rw [mul_one]
      refine hcov_app.trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_natCast N_near, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 2; dsimp only [A_near]; ring
    -- Dyadic shell `k` bound
    have hshell_bound : ∀ k : ℕ, ∫⁻ y in Ak k, f_int y ∂D.surfaceMeasure ≤
        ENNReal.ofReal ((N_shell : ℝ) * C_rh ^ (1 / p) *
          (C_up * (3 * K_shell) ^ 2 / c_lo) ^ (1 / q) * C_hm) *
          (ENNReal.ofReal t_geo) ^ k * Mq Q := fun k ↦ by
      set rk : ℝ := (2 : ℝ) ^ k * R₀
      have hrk_pos : 0 < rk := by positivity
      by_cases hbig : 2 * rMax < rk
      · have hempty : Ak k = ∅ := by
          ext P; simp only [Ak, mem_inter_iff, Set.mem_sdiff, mem_ball, dist_eq_norm,
            mem_empty_iff_false, iff_false, not_and, not_not]
          intro hP _
          have h1 : ‖P‖ ≤ rMax := hDmax ▸ D.norm_le_rMax_of_mem_frontier hP
          have h2 : ‖(Q : Euclid3)‖ ≤ rMax := hDmax ▸ D.norm_le_rMax_of_mem_frontier Q.2
          have htri : ‖P - Q.1‖ ≤ ‖P‖ + ‖(Q : Euclid3)‖ := norm_sub_le _ _
          linarith
        rw [hempty, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
      · push Not at hbig
        set sk : ℝ := min (rk / (4 * C_sep')) r_max'
        have hsk_pos : 0 < sk := lt_min (by positivity) hrmax'_pos
        have h2rk_le : 2 * rk ≤ K_shell * sk := by
          rcases min_cases (rk / (4 * C_sep')) r_max' with ⟨heq, _⟩ | ⟨heq, _⟩
          · dsimp only [sk]; rw [heq]
            have h1 : 8 * C_sep' ≤ K_shell := le_max_left _ _
            have h2 : 2 * rk = (8 * C_sep') * (rk / (4 * C_sep')) := by
              field_simp [hCsep'_pos.ne']; ring
            rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
          · dsimp only [sk]; rw [heq]
            have h1 : 4 * rMax / r_max' ≤ K_shell := le_max_right _ _
            have h2 : (4 * rMax / r_max') * r_max' = 4 * rMax :=
              div_mul_cancel₀ _ hrmax'_pos.ne'
            calc 2 * rk ≤ 4 * rMax := by linarith
              _ = (4 * rMax / r_max') * r_max' := h2.symm
              _ ≤ K_shell * r_max' := mul_le_mul_of_nonneg_right h1 hrmax'_pos.le
        have hhm_shell : D.harmonicMeasure x (ball Q.1 (rk / 2))ᶜ ≤
            ENNReal.ofReal C_hm * (ENNReal.ofReal t_geo) ^ k := by
          have : IsProbabilityMeasure (D.harmonicMeasure x) :=
            D.isProbabilityMeasure_harmonicMeasure hxD
          have hx_in : x ∈ D.openSet ∩ ball Q.1 (rk / 2) := by
            refine ⟨hxD, ?_⟩
            rw [mem_ball, dist_eq_norm]
            have h1 : R₀ / 2 ≤ rk / 2 := by
              have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              have hle : R₀ ≤ rk := by
                simpa [rk] using mul_le_mul_of_nonneg_right h2k hR₀_pos.le
              linarith
            have h2 : α * δ = R₀ / 2 := by dsimp only [R₀]; ring
            linarith
          have hdec := hhm_decay D hDmin hDmax hDM Q.2 (by positivity : 0 < rk / 2)
            (by linarith : rk / 2 ≤ 4 * rMax) x hx_in
          have hrat : ‖x - Q.1‖ / (rk / 2) ≤ ((2 : ℝ) ^ k)⁻¹ := by
            rw [div_le_iff₀ (by positivity)]
            have h1 : ((2 : ℝ) ^ k)⁻¹ * (rk / 2) = R₀ / 2 := by
              dsimp only [rk]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ k).ne']
            rw [h1]; dsimp only [R₀]; linarith
          have hpow : (‖x - Q.1‖ / (rk / 2)) ^ α_hm ≤ t_geo ^ k := by
            calc (‖x - Q.1‖ / (rk / 2)) ^ α_hm
                ≤ (((2 : ℝ) ^ k)⁻¹) ^ α_hm :=
                  Real.rpow_le_rpow (by positivity) hrat hαhm.1.le
              _ = ((2 : ℝ) ^ (-α_hm)) ^ k := by
                  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
                    ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le,
                    ← Real.rpow_natCast ((2 : ℝ) ^ (-α_hm)) k, ← Real.rpow_mul two_pos.le]
                  congr 1; ring
              _ = t_geo ^ k := rfl
          rw [← ENNReal.ofReal_toReal (measure_ne_top (D.harmonicMeasure x) _),
            ← ENNReal.ofReal_pow ht_pos.le k, ← ENNReal.ofReal_mul hChm.le]
          exact ENNReal.ofReal_le_ofReal (hdec.trans (mul_le_mul_of_nonneg_left hpow hChm.le))
        have hcov_app := hcov_shell D hDmin hDmax hDM Q.2 (by positivity : 0 < 2 * rk) hsk_pos
          h2rk_le (S := Ak k) (fun P hP ↦ ⟨hP.1, hP.2.1⟩) (f := f_int)
          (B := ENNReal.ofReal (C_rh ^ (1 / p) * (C_up * (3 * K_shell) ^ 2 / c_lo) ^ (1 / q)) *
            (ENNReal.ofReal C_hm * (ENNReal.ofReal t_geo) ^ k) * Mq Q) fun P hP ↦ by
          have hP_fr : P ∈ frontier D.openSet := hP.1
          have hP_lt : ‖P - Q.1‖ < 2 * rk := by simpa [mem_ball, dist_eq_norm] using hP.2.1
          have hP_ge : rk ≤ ‖P - Q.1‖ := by
            simpa [mem_ball, dist_eq_norm, not_lt] using hP.2.2
          have hsk_le_rk4 : sk ≤ rk / 4 := (min_le_left _ _).trans
            (div_le_div_of_nonneg_left hrk_pos.le (by positivity) (by linarith))
          have hsub3 : ball P sk ⊆ ball Q.1 (3 * rk) := fun y hy ↦ by
            rw [mem_ball, dist_eq_norm] at hy ⊢
            have htri : ‖y - Q.1‖ ≤ ‖y - P‖ + ‖P - Q.1‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (y - P) (P - Q.1)
            linarith
          have hx_out : x ∉ closedBall P (C_sep * sk) := by
            rw [mem_closedBall, dist_eq_norm, not_le]
            have h1 : C_sep * sk ≤ rk / 4 := by
              calc C_sep * sk ≤ C_sep' * (rk / (4 * C_sep')) :=
                    mul_le_mul (le_max_left _ _) (min_le_left _ _) hsk_pos.le hCsep'_pos.le
                _ = rk / 4 := by field_simp [hCsep'_pos.ne']
            have h2 : ‖x - Q.1‖ < rk / 2 := by
              have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              have h1 : ‖x - Q.1‖ < R₀ / 2 := by dsimp only [R₀]; linarith
              have hle : R₀ ≤ rk := by
                simpa [rk] using mul_le_mul_of_nonneg_right h2k hR₀_pos.le
              linarith
            have htri : ‖P - Q.1‖ ≤ ‖P - x‖ + ‖x - Q.1‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (P - x) (x - Q.1)
            rw [norm_sub_rev P x] at htri
            linarith
          have hball_compl : ball P (C_sep * sk / 2) ⊆ (ball Q.1 (rk / 2))ᶜ := fun y hy ↦ by
            rw [mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
            have h1 : ‖y - P‖ < C_sep * sk / 2 := by simpa [mem_ball, dist_eq_norm] using hy
            have h2 : C_sep * sk / 2 ≤ rk / 8 := by
              have : C_sep * sk ≤ rk / 4 := by
                calc C_sep * sk ≤ C_sep' * (rk / (4 * C_sep')) :=
                      mul_le_mul (le_max_left _ _) (min_le_left _ _) hsk_pos.le hCsep'_pos.le
                  _ = rk / 4 := by field_simp [hCsep'_pos.ne']
              linarith
            have htri : ‖P - Q.1‖ ≤ ‖P - y‖ + ‖y - Q.1‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (P - y) (y - Q.1)
            rw [norm_sub_rev P y] at htri
            linarith
          have hb := hball_holder Q.2 hP_fr hxD hsk_pos (min_le_right _ _)
            (by positivity : 0 < 3 * rk) (by linarith : 3 * rk ≤ (3 * K_shell) * sk)
            (by positivity) hsub3 hx_out
          exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((measure_mono hball_compl).trans hhm_shell) zero_le) zero_le)
        refine hcov_app.trans_eq ?_
        rw [← ENNReal.ofReal_natCast N_shell]
        have hrearr : ENNReal.ofReal (N_shell : ℝ) *
            (ENNReal.ofReal (C_rh ^ (1 / p) * (C_up * (3 * K_shell) ^ 2 / c_lo) ^ (1 / q)) *
              (ENNReal.ofReal C_hm * ENNReal.ofReal t_geo ^ k) * Mq Q) =
            (ENNReal.ofReal (N_shell : ℝ) *
              ENNReal.ofReal (C_rh ^ (1 / p) * (C_up * (3 * K_shell) ^ 2 / c_lo) ^ (1 / q)) *
              ENNReal.ofReal C_hm) * ENNReal.ofReal t_geo ^ k * Mq Q := by ring
        rw [hrearr]
        congr 2
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    -- Sum near ball + geometric series over dyadic shells
    have hsum_shells : ∫⁻ y in ⋃ k : ℕ, Ak k, f_int y ∂D.surfaceMeasure ≤
        ENNReal.ofReal A_shell * Mq Q := by
      calc ∫⁻ y in ⋃ k : ℕ, Ak k, f_int y ∂D.surfaceMeasure
          ≤ ∑' k : ℕ, ∫⁻ y in Ak k, f_int y ∂D.surfaceMeasure := lintegral_iUnion_le _ _
        _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((N_shell : ℝ) * C_rh ^ (1 / p) *
              (C_up * (3 * K_shell) ^ 2 / c_lo) ^ (1 / q) * C_hm) *
              (ENNReal.ofReal t_geo) ^ k * Mq Q) := tsum_le_tsum hshell_bound
        _ = ENNReal.ofReal ((N_shell : ℝ) * C_rh ^ (1 / p) *
              (C_up * (3 * K_shell) ^ 2 / c_lo) ^ (1 / q) * C_hm) *
              (∑' k : ℕ, (ENNReal.ofReal t_geo) ^ k) * Mq Q := by
            simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        _ = ENNReal.ofReal A_shell * Mq Q := by
            have hfac_nn : 0 ≤ (N_shell : ℝ) * C_rh ^ (1 / p) *
                (C_up * (3 * K_shell) ^ 2 / c_lo) ^ (1 / q) * C_hm := by
              have := Real.rpow_nonneg hCrh.le (1 / p)
              have := Real.rpow_nonneg (by positivity : 0 ≤ C_up * (3 * K_shell) ^ 2 / c_lo) (1 / q)
              positivity
            rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ht_pos.le,
              ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr ht_lt1), ← ENNReal.ofReal_mul hfac_nn]
    calc ENNReal.ofReal |u x|
        ≤ ∫⁻ y in frontier D.openSet, f_int y ∂D.surfaceMeasure := hux_le
      _ ≤ ∫⁻ y in A0 ∪ ⋃ k : ℕ, Ak k, f_int y ∂D.surfaceMeasure := lintegral_mono_set hdecomp
      _ ≤ ∫⁻ y in A0, f_int y ∂D.surfaceMeasure +
            ∫⁻ y in ⋃ k : ℕ, Ak k, f_int y ∂D.surfaceMeasure := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal A_near * Mq Q + ENNReal.ofReal A_shell * Mq Q :=
          add_le_add hnear_bound hsum_shells
      _ = ENNReal.ofReal C_pt * Mq Q := by
          have hAnear_nn : 0 ≤ A_near := by
            have := Real.rpow_nonneg hCrh.le (1 / p)
            have := Real.rpow_nonneg (by positivity : 0 ≤ C_up * (2 * K_near) ^ 2 / c_lo) (1 / q)
            dsimp only [A_near]; positivity
          have hAshell_nn : 0 ≤ A_shell := by
            have := Real.rpow_nonneg hCrh.le (1 / p)
            have := Real.rpow_nonneg (by positivity : 0 ≤ C_up * (3 * K_shell) ^ 2 / c_lo) (1 / q)
            have : 0 < 1 - t_geo := sub_pos.mpr ht_lt1
            dsimp only [A_shell]; positivity
          rw [← add_mul, ← ENNReal.ofReal_add hAnear_nn hAshell_nn]
  -- Integrate `ntMax D.openSet α u ^ 2` via strong-type `(2/q, 2/q)` maximal inequality
  have hnt_meas : Measurable (fun Q ↦ ntMax D.openSet α u Q ^ (2 : ℝ)) :=
    (measurable_ntMax D.openSet α u).pow_const 2
  have hu_meas : Measurable
      ((frontier D.openSet).indicator fun Q ↦ ENNReal.ofReal |u Q| ^ (2 : ℝ)) :=
    measurable_indicator_of_continuousOn isClosed_frontier.measurableSet
      ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp_continuousOn
        (ENNReal.continuous_ofReal.comp_continuousOn
          (continuous_abs.comp_continuousOn (huc.mono frontier_subset_closure))))
  have hmax_app := lintegral_rpow_centeredHLMaximal_ennreal_le_of_isDoubling
    D.isDoublingMeasureWith_boundaryMeasure hgq_cont.measurable.aemeasurable h2q_gt1
  rw [hDmin, hDmax, hDM] at hmax_app
  have hmax_const : ENNReal.ofReal ((2 : ℝ) ^ (2 / q) * (2 / q) / (2 / q - 1)) *
      ((Real.toNNReal C_doub : ℝ≥0) : ℝ≥0∞) ^ 3 = ENNReal.ofReal C_max := by
    change ENNReal.ofReal ((2 : ℝ) ^ (2 / q) * (2 / q) / (2 / q - 1)) *
      ENNReal.ofReal C_doub ^ 3 = _
    rw [← ENNReal.ofReal_pow hCdoub_pos.le 3,
      ← ENNReal.ofReal_mul (by
        have h1 : 0 < 2 / q - 1 := sub_pos.mpr h2q_gt1
        have h2 : 0 < (2 : ℝ) ^ (2 / q) := Real.rpow_pos_of_pos two_pos _
        positivity)]
    congr 1; dsimp only [C_max]; ring
  rw [hmax_const] at hmax_app
  calc ∫⁻ Q, ntMax D.openSet α u Q ^ (2 : ℝ) ∂D.surfaceMeasure
      = ∫⁻ Q, ntMax D.openSet α u (Q : Euclid3) ^ (2 : ℝ) ∂D.boundaryMeasure :=
        (D.lintegral_boundaryMeasure hnt_meas).symm
    _ ≤ ∫⁻ Q, (ENNReal.ofReal C_pt * Mq Q) ^ (2 : ℝ) ∂D.boundaryMeasure :=
        lintegral_mono fun Q ↦ ENNReal.rpow_le_rpow (hpt Q) (by norm_num)
    _ = ENNReal.ofReal (C_pt ^ 2) *
          ∫⁻ Q, centeredHLMaximal D.boundaryMeasure g_q Q ^ (2 / q) ∂D.boundaryMeasure := by
        have h1 : ∀ Q, (ENNReal.ofReal C_pt * Mq Q) ^ (2 : ℝ) =
            ENNReal.ofReal (C_pt ^ 2) *
              centeredHLMaximal D.boundaryMeasure g_q Q ^ (2 / q) := fun Q ↦ by
          dsimp only [Mq]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.rpow_mul, show 1 / q * (2 : ℝ) = 2 / q by ring,
            ENNReal.ofReal_rpow_of_pos hCpt_pos, Real.rpow_two]
        simp_rw [h1]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C_pt ^ 2) *
          (ENNReal.ofReal C_max * ∫⁻ Q, g_q Q ^ (2 / q) ∂D.boundaryMeasure) :=
        mul_le_mul_of_nonneg_left hmax_app zero_le
    _ = ENNReal.ofReal C_dahl * ∫⁻ Q, ENNReal.ofReal |u Q| ^ (2 : ℝ) ∂D.surfaceMeasure := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        have hgq_pow : ∀ Q : frontier D.openSet, g_q Q ^ (2 / q) =
            ((frontier D.openSet).indicator fun P ↦ ENNReal.ofReal |u P| ^ (2 : ℝ)) Q := fun Q ↦ by
          dsimp only [g_q]
          rw [← ENNReal.rpow_mul, mul_div_cancel₀ 2 hq_pos.ne', indicator_of_mem Q.2]
        simp_rw [hgq_pow]
        rw [D.lintegral_boundaryMeasure hu_meas]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_iff.mpr D.surfaceMeasure_compl_frontier] with Q hQ
        simp [indicator_of_mem hQ]

end

end

end PaperLib.MeasureTheory
