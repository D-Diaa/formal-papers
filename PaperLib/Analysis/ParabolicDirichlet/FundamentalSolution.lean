module

public import PaperLib.Analysis.ParabolicDirichlet.Defs
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Analysis.ParabolicDirichlet.DoublePenalizedLimit
import PaperLib.Analysis.ParabolicDirichlet.ForwardPathChain
import PaperLib.Analysis.ParabolicDirichlet.WholeSpaceKernel
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Existence and Positivity of Parabolic Dirichlet Fundamental Solutions

Classical existence and forward-path strict positivity theorem
(`TauCeti.PDE.parabolic_dirichlet_fundamental_solution_pos`) and its convex-slice consequence for
non-autonomous uniformly parabolic equations `∂_t + (1 / 2) Δ_x + ⟨b(t, x), ∇_x⟩` with bounded
Hölder–Lipschitz drift on bounded open space-time domains `Q ⊆ ℝ × EuclideanSpace ℝ ι`, together
with whole-space heat-kernel base cases and hypothesis-sharpness counterexamples (all proved from
standard Lean axioms):

1. **Parabolic Dirichlet fundamental solution existence and forward-path strict positivity**:
   `TauCeti.PDE.parabolic_dirichlet_fundamental_solution_pos` proves the existence of a Dirichlet
   fundamental solution `p` on any bounded open space-time domain `Q` (`[Nonempty ι]`) with
   `IsParabolicDriftOn Q α M L b` satisfying `0 < p t x u y` whenever `t < u` and
   `HasForwardPathIn Q t x u y`.
2. **Convex-slice specialization**:
   `TauCeti.PDE.parabolic_dirichlet_fundamental_solution_pos_of_convex_slices`.
3. **Base-case heat kernel and hypothesis-sharpness counterexamples**:
   - Whole-space backward heat kernel `TauCeti.PDE.backwardHeatKernel` solving
     `SolvesBackwardDriftHeatAt 0` for `t < u` (`backwardHeatKernel_pos`,
     `integral_backwardHeatKernel`, `solvesBackwardDriftHeatAt_zero_backwardHeatKernel`).
   - `TauCeti.PDE.lateBridgeDomain`: bounded open connected space-time domain that fails forward
     reachability at early times (`isBoundedOpenSpaceTime_lateBridgeDomain`,
     `isConnected_lateBridgeDomain`, `not_hasForwardPathIn_lateBridgeDomain`).
   - `TauCeti.PDE.invSqNormDrift`: inverse-distance singular drift failing `IsParabolicDriftOn`
     on a punctured space-time cylinder (`not_exists_isParabolicDriftOn_invSqNormDrift`).

## Main declarations

* `TauCeti.PDE.parabolic_dirichlet_fundamental_solution_pos`.
* `TauCeti.PDE.parabolic_dirichlet_fundamental_solution_pos_of_convex_slices`.
* `TauCeti.PDE.backwardHeatKernel`, `TauCeti.PDE.backwardHeatKernel_pos`,
  `TauCeti.PDE.integral_backwardHeatKernel`,
  `TauCeti.PDE.solvesBackwardDriftHeatAt_zero_backwardHeatKernel`.
* `TauCeti.PDE.lateBridgeDomain`, `TauCeti.PDE.isBoundedOpenSpaceTime_lateBridgeDomain`,
  `TauCeti.PDE.isConnected_lateBridgeDomain`, `TauCeti.PDE.not_hasForwardPathIn_lateBridgeDomain`.
* `TauCeti.PDE.invSqNormDrift`, `TauCeti.PDE.not_exists_isParabolicDriftOn_invSqNormDrift`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff

namespace TauCeti.PDE

/-! ### 1. Parabolic Dirichlet Fundamental Solution Existence and Positivity -/

section Pillar

private lemma tendsto_parabolicDirichletKernel_dirac
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    (u : ℝ) (x₀ : EuclideanSpace ℝ ι) (hu_x₀ : (u, x₀) ∈ Q)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ_cont : Continuous φ) (hφ_bd : ∃ C : ℝ, ∀ y, |φ y| ≤ C) :
    Tendsto (fun tx : ℝ × EuclideanSpace ℝ ι ↦
      ∫ y, parabolicDirichletKernel Q b tx.1 tx.2 u y * φ y)
      (𝓝[{tx ∈ Q | tx.1 < u}] (u, x₀)) (𝓝 (φ x₀)) := by
  obtain ⟨C_φ, hC_φ⟩ := hφ_bd
  set M_φ : ℝ := max (|C_φ|) 1
  have hM_φ_pos : 0 < M_φ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_le : ∀ y, |φ y| ≤ M_φ :=
    fun y ↦ (hC_φ y).trans ((le_abs_self C_φ).trans (le_max_left _ _))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ_φ, hδ_φ, hφ_near⟩ := Metric.continuous_iff.mp hφ_cont x₀ (ε / 4) (by positivity)
  obtain ⟨r_Q, hr_Q, hball_Q⟩ := Metric.isOpen_iff.mp hQ.isOpen (u, x₀) hu_x₀
  set R : ℝ := min (δ_φ / 2) (r_Q / 4)
  have hR : 0 < R := lt_min (half_pos hδ_φ) (by positivity)
  set δ_t : ℝ := min 1 (r_Q / 2)
  have hδ_t : 0 < δ_t := lt_min zero_lt_one (half_pos hr_Q)
  have hcyl_Q : Icc (u - δ_t) (u + δ_t) ×ˢ Metric.closedBall x₀ (2 * R) ⊆ Q := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    refine hball_Q (Metric.mem_ball.mpr ?_)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · change |s - u| < r_Q
      rw [abs_lt]
      have hle : δ_t ≤ r_Q / 2 := min_le_right _ _
      exact ⟨by linarith [hs.1, hr_Q], by linarith [hs.2, hr_Q]⟩
    · have hle : R ≤ r_Q / 4 := min_le_right _ _
      change dist z x₀ < r_Q
      linarith [Metric.mem_closedBall.mp hz, hr_Q]
  obtain ⟨k₀, _, B_loc, _, hB_loc, hglob0, hlin_bd⟩ :=
    exists_local_zero_sub_parabolicDirichletKernel_linear_bound hQ hb u x₀ hR hδ_t hcyl_Q
  set ψ : EuclideanSpace ℝ ι → ℝ := fun y ↦ max 0 (min 1 (2 - ‖y - x₀‖ / (R / 2)))
  have hψ_cont : Continuous ψ :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub (((continuous_id.sub continuous_const).norm).div_const (R / 2))))
  have hψ_01 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1 :=
    fun y ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hψ_x₀ : ψ x₀ = 1 := by
    dsimp only [ψ]
    simp [sub_self, norm_zero, zero_div]
  have hψ_supp : ∀ y, y ∉ Metric.ball x₀ R → ψ y = 0 := by
    intro y hy_out
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy_out
    have hdiv_ge : 2 ≤ ‖y - x₀‖ / (R / 2) := by
      rw [le_div_iff₀ (half_pos hR)]
      linarith
    dsimp only [ψ]
    exact max_eq_left ((min_le_right 1 _).trans (by linarith))
  have htend_ψ := tendsto_integral_wholeSpacePenalizedKernel_mul hglob0 u x₀ hψ_cont
    ⟨1, fun y ↦ by
      rw [abs_of_nonneg (hψ_01 y).1]
      exact (hψ_01 y).2⟩
  set η_mass : ℝ := ε / (16 * M_φ)
  have hη_mass : 0 < η_mass := div_pos hε (by positivity)
  obtain ⟨δ_ψ, hδ_ψ, hball_ψ⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp htend_ψ) (η_mass / 2) (half_pos hη_mass)
  set V_ball : ℝ := volume.real (Metric.ball x₀ R) + 1
  have hV_pos : 0 < V_ball := by
    have hnn : 0 ≤ volume.real (Metric.ball x₀ R) := ENNReal.toReal_nonneg
    linarith
  set δ_fin : ℝ := min (min (δ_t / 2) R) (min δ_ψ (η_mass / (2 * B_loc * V_ball)))
  refine ⟨δ_fin, lt_min (lt_min (half_pos hδ_t) hR)
    (lt_min hδ_ψ (div_pos hη_mass (by positivity))), fun tx htx_mem htx_dist ↦ ?_⟩
  rcases tx with ⟨t, x⟩
  obtain ⟨htxQ, htu⟩ := htx_mem
  rw [Prod.dist_eq, max_lt_iff] at htx_dist
  have ht_dist : |t - u| < δ_fin := htx_dist.1
  have hx_dist : dist x x₀ < δ_fin := htx_dist.2
  have hut_lt_dt : u - t < δ_t / 2 := by
    have h1 : δ_fin ≤ δ_t / 2 := (min_le_left _ _).trans (min_le_left _ _)
    rw [abs_of_neg (sub_neg.mpr htu), neg_sub] at ht_dist
    exact ht_dist.trans_le h1
  have ht_in : t ∈ Ioo (u - δ_t) (u + δ_t) := ⟨by linarith, by linarith⟩
  have hu_in : u ∈ Ioo (u - δ_t) (u + δ_t) := ⟨by linarith, by linarith⟩
  have hut_le1 : u - t ≤ 1 := by
    have h1 : δ_t ≤ 1 := min_le_left _ _
    linarith
  have hx_cl : x ∈ Metric.closedBall x₀ (2 * R) := by
    have h1 : δ_fin ≤ R := (min_le_left _ _).trans (min_le_right _ _)
    exact Metric.mem_closedBall.mpr (by linarith)
  have hψ_close : 1 - η_mass / 2 <
      ∫ y, wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 t x u y * ψ y := by
    have hd_ψ : dist (t, x) (u, x₀) < δ_ψ := by
      rw [Prod.dist_eq, max_lt_iff]
      have h1 : δ_fin ≤ δ_ψ := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨ht_dist.trans_le h1, hx_dist.trans_le h1⟩
    have hd := hball_ψ htu hd_ψ
    rw [hψ_x₀, Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hp_nonneg : ∀ y, 0 ≤ parabolicDirichletKernel Q b t x u y :=
    fun y ↦ parabolicDirichletKernel_nonneg hb t x u y
  obtain ⟨hp_int, hp_le1⟩ :=
    integrable_and_integral_parabolicDirichletKernel_le_one hQ hb htu htxQ
  have hw0_int : Integrable (fun y ↦
      wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 t x u y * ψ y) := by
    refine ((integrable_wholeSpacePenalizedKernel hglob0 htu x).mul_const 1).mono' ?_
      (Eventually.of_forall fun y ↦ ?_)
    · have hm_y : Measurable (fun y : EuclideanSpace ℝ ι ↦ ((t, x), (u, y))) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      exact (((measurable_wholeSpacePenalizedKernel hglob0).comp hm_y).mul
        hψ_cont.measurable).aestronglyMeasurable
    · have hn0 := wholeSpacePenalizedKernel_nonneg hglob0 t x u y
      rw [Real.norm_of_nonneg (mul_nonneg hn0 (hψ_01 y).1)]
      exact mul_le_mul_of_nonneg_left (hψ_01 y).2 hn0
  have hpψ_int : Integrable (fun y ↦ parabolicDirichletKernel Q b t x u y * ψ y) := by
    refine (hp_int.mul_const 1).mono'
      (hp_int.aestronglyMeasurable.mul hψ_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp_nonneg y) (hψ_01 y).1)]
    exact mul_le_mul_of_nonneg_left (hψ_01 y).2 (hp_nonneg y)
  have hdiff_le : ∫ y, (wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 t x u y * ψ y -
      parabolicDirichletKernel Q b t x u y * ψ y) ≤
      B_loc * (u - t) * volume.real (Metric.ball x₀ R) := by
    have hind_int : Integrable
        ((Metric.ball x₀ R).indicator fun _ : EuclideanSpace ℝ ι ↦ B_loc * (u - t)) :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
        measurableSet_ball
    calc
      ∫ y, (wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 t x u y * ψ y -
          parabolicDirichletKernel Q b t x u y * ψ y)
        ≤ ∫ y, (Metric.ball x₀ R).indicator (fun _ ↦ B_loc * (u - t)) y := by
          refine integral_mono (hw0_int.sub hpψ_int) hind_int fun y ↦ ?_
          by_cases hyB : y ∈ Metric.ball x₀ R
          · rw [Set.indicator_of_mem hyB, ← sub_mul]
            have hsub_le := hlin_bd ht_in hu_in htu hut_le1 hx_cl hyB
            exact (mul_le_mul_of_nonneg_right hsub_le (hψ_01 y).1).trans
              (mul_le_of_le_one_right (mul_nonneg hB_loc.le (sub_pos.mpr htu).le) (hψ_01 y).2)
          · rw [Set.indicator_of_notMem hyB, hψ_supp y hyB, mul_zero, mul_zero, sub_self]
      _ = B_loc * (u - t) * volume.real (Metric.ball x₀ R) := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_comm]
  have herr_lin : B_loc * (u - t) * volume.real (Metric.ball x₀ R) < η_mass / 2 := by
    have hut_lt : u - t < η_mass / (2 * B_loc * V_ball) := by
      have h1 : δ_fin ≤ η_mass / (2 * B_loc * V_ball) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [abs_of_neg (sub_neg.mpr htu), neg_sub] at ht_dist
      exact ht_dist.trans_le h1
    have hvol_lt : volume.real (Metric.ball x₀ R) < V_ball := by
      dsimp only [V_ball]
      linarith
    calc
      B_loc * (u - t) * volume.real (Metric.ball x₀ R)
        ≤ B_loc * (u - t) * V_ball :=
          mul_le_mul_of_nonneg_left hvol_lt.le (mul_nonneg hB_loc.le (sub_pos.mpr htu).le)
      _ = (B_loc * V_ball) * (u - t) := by ring
      _ < (B_loc * V_ball) * (η_mass / (2 * B_loc * V_ball)) :=
          mul_lt_mul_of_pos_left hut_lt (mul_pos hB_loc hV_pos)
      _ = η_mass / 2 := by field_simp [hB_loc.ne', hV_pos.ne']
  have hpψ_gt : 1 - η_mass < ∫ y, parabolicDirichletKernel Q b t x u y * ψ y := by
    rw [integral_sub hw0_int hpψ_int] at hdiff_le
    linarith
  have hball_mass_gt :
      1 - η_mass < ∫ y in Metric.ball x₀ R, parabolicDirichletKernel Q b t x u y := by
    have hp_ind_int : Integrable
        ((Metric.ball x₀ R).indicator fun y ↦ parabolicDirichletKernel Q b t x u y) :=
      hp_int.indicator measurableSet_ball
    have hle_ind : ∫ y, parabolicDirichletKernel Q b t x u y * ψ y ≤
        ∫ y, (Metric.ball x₀ R).indicator (fun z ↦ parabolicDirichletKernel Q b t x u z) y := by
      refine integral_mono hpψ_int hp_ind_int fun y ↦ ?_
      by_cases hyB : y ∈ Metric.ball x₀ R
      · rw [Set.indicator_of_mem hyB]
        exact mul_le_of_le_one_right (hp_nonneg y) (hψ_01 y).2
      · rw [Set.indicator_of_notMem hyB, hψ_supp y hyB, mul_zero]
    rw [integral_indicator measurableSet_ball] at hle_ind
    exact hpψ_gt.trans_le hle_ind
  have htot_gt : 1 - η_mass < ∫ y, parabolicDirichletKernel Q b t x u y := by
    have hp_ind_int : Integrable
        ((Metric.ball x₀ R).indicator fun y ↦ parabolicDirichletKernel Q b t x u y) :=
      hp_int.indicator measurableSet_ball
    have hle_tot : ∫ y in Metric.ball x₀ R, parabolicDirichletKernel Q b t x u y ≤
        ∫ y, parabolicDirichletKernel Q b t x u y := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_mono hp_ind_int hp_int fun y ↦ ?_
      by_cases hyB : y ∈ Metric.ball x₀ R
      · rw [Set.indicator_of_mem hyB]
      · rw [Set.indicator_of_notMem hyB]
        exact hp_nonneg y
    exact hball_mass_gt.trans_le hle_tot
  have hcompl_lt :
      ∫ y in (Metric.ball x₀ R)ᶜ, parabolicDirichletKernel Q b t x u y < η_mass := by
    have hsplit := integral_add_compl (s := Metric.ball x₀ R) measurableSet_ball hp_int
    linarith
  have hpφ_int : Integrable (fun y ↦ parabolicDirichletKernel Q b t x u y * φ y) := by
    refine (hp_int.mul_const M_φ).mono'
      (hp_int.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg y)]
    exact mul_le_mul_of_nonneg_left (hφ_le y) (hp_nonneg y)
  have hdiff_φ_int :
      Integrable (fun y ↦ parabolicDirichletKernel Q b t x u y * |φ y - φ x₀|) := by
    refine (hp_int.mul_const (2 * M_φ)).mono'
      (hp_int.aestronglyMeasurable.mul (hφ_cont.sub continuous_const).abs.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hp_nonneg y) (abs_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg y)
    calc
      |φ y - φ x₀| ≤ |φ y| + |φ x₀| := abs_sub _ _
      _ ≤ M_φ + M_φ := add_le_add (hφ_le y) (hφ_le x₀)
      _ = 2 * M_φ := by ring
  have hnear_int_le : ∫ y in Metric.ball x₀ R,
      parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| ≤ ε / 4 := by
    have h1 : ∫ y in Metric.ball x₀ R, parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| ≤
        ∫ y in Metric.ball x₀ R, parabolicDirichletKernel Q b t x u y * (ε / 4) := by
      refine setIntegral_mono_on hdiff_φ_int.integrableOn
        (hp_int.mul_const (ε / 4)).integrableOn measurableSet_ball fun y hyB ↦ ?_
      have hy_dφ : dist y x₀ < δ_φ :=
        (Metric.mem_ball.mp hyB).trans_le ((min_le_left _ _).trans (half_le_self hδ_φ.le))
      have hφ_lt : |φ y - φ x₀| < ε / 4 := by
        simpa only [Real.dist_eq] using hφ_near y hy_dφ
      exact mul_le_mul_of_nonneg_left hφ_lt.le (hp_nonneg y)
    rw [integral_mul_const] at h1
    have hball_le1 : ∫ y in Metric.ball x₀ R, parabolicDirichletKernel Q b t x u y ≤ 1 := by
      have hsplit := integral_add_compl (s := Metric.ball x₀ R) measurableSet_ball hp_int
      have hcompl_nn : 0 ≤ ∫ y in (Metric.ball x₀ R)ᶜ, parabolicDirichletKernel Q b t x u y :=
        integral_nonneg fun y ↦ hp_nonneg y
      linarith
    exact h1.trans (mul_le_of_le_one_left (by positivity) hball_le1)
  have hfar_int_le : ∫ y in (Metric.ball x₀ R)ᶜ,
      parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| ≤ 2 * M_φ * η_mass := by
    have h1 : ∫ y in (Metric.ball x₀ R)ᶜ, parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| ≤
        ∫ y in (Metric.ball x₀ R)ᶜ, parabolicDirichletKernel Q b t x u y * (2 * M_φ) := by
      refine setIntegral_mono_on hdiff_φ_int.integrableOn
        (hp_int.mul_const (2 * M_φ)).integrableOn measurableSet_ball.compl fun y _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg y)
      calc
        |φ y - φ x₀| ≤ |φ y| + |φ x₀| := abs_sub _ _
        _ ≤ M_φ + M_φ := add_le_add (hφ_le y) (hφ_le x₀)
        _ = 2 * M_φ := by ring
    rw [integral_mul_const] at h1
    nlinarith [hM_φ_pos, hcompl_lt]
  have htot_diff_le : ∫ y, parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| ≤
      ε / 4 + 2 * M_φ * η_mass := by
    rw [← integral_add_compl measurableSet_ball hdiff_φ_int]
    exact add_le_add hnear_int_le hfar_int_le
  have hmass_err : |(∫ y, parabolicDirichletKernel Q b t x u y) - 1| < η_mass := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  rw [Real.dist_eq]
  have hdecomp : (∫ y, parabolicDirichletKernel Q b t x u y * φ y) - φ x₀ =
      (∫ y, parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)) +
        ((∫ y, parabolicDirichletKernel Q b t x u y) - 1) * φ x₀ := by
    have hp_c_int : Integrable (fun y ↦ parabolicDirichletKernel Q b t x u y * φ x₀) :=
      hp_int.mul_const (φ x₀)
    have hsub_eq : (fun y ↦ parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)) =
        fun y ↦ parabolicDirichletKernel Q b t x u y * φ y -
          parabolicDirichletKernel Q b t x u y * φ x₀ := by
      ext y
      ring
    rw [hsub_eq, integral_sub hpφ_int hp_c_int, integral_mul_const]
    ring
  rw [hdecomp]
  calc
    |(∫ y, parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)) +
        ((∫ y, parabolicDirichletKernel Q b t x u y) - 1) * φ x₀|
      ≤ |∫ y, parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)| +
          |((∫ y, parabolicDirichletKernel Q b t x u y) - 1) * φ x₀| := abs_add_le _ _
    _ ≤ (∫ y, parabolicDirichletKernel Q b t x u y * |φ y - φ x₀|) + M_φ * η_mass := by
        refine add_le_add ?_ ?_
        · calc
            |∫ y, parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)|
              ≤ ∫ y, |parabolicDirichletKernel Q b t x u y * (φ y - φ x₀)| :=
                abs_integral_le_integral_abs
            _ = ∫ y, parabolicDirichletKernel Q b t x u y * |φ y - φ x₀| := by
                refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
                dsimp only
                rw [abs_mul, abs_of_nonneg (hp_nonneg y)]
        · rw [abs_mul, mul_comm]
          exact mul_le_mul (hφ_le x₀) hmass_err.le (abs_nonneg _) hM_φ_pos.le
    _ ≤ (ε / 4 + 2 * M_φ * η_mass) + M_φ * η_mass := add_le_add htot_diff_le le_rfl
    _ = ε / 4 + 3 * (ε / 16) := by
        dsimp only [η_mass]
        field_simp [hM_φ_pos.ne']
        ring
    _ < ε := by linarith

private lemma isParabolicDirichletFundamentalSolution_parabolicDirichletKernel
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) :
    IsParabolicDirichletFundamentalSolution Q b (parabolicDirichletKernel Q b) :=
  ⟨parabolicDirichletKernel_nonneg hb,
    fun _ _ _ _ h ↦ parabolicDirichletKernel_eq_zero_of_not_mem Q b h,
    measurable_parabolicDirichletKernel hQ hb,
    fun _ _ _ htu hx ↦ integrable_and_integral_parabolicDirichletKernel_le_one hQ hb htu hx,
    fun _ _ _ _ _ hts hsu hx hy ↦
      parabolicDirichletKernel_chapman_kolmogorov hQ hb hts hsu hx hy,
    fun _ _ _ _ htu hx hy ↦ solvesBackwardDriftHeatAt_parabolicDirichletKernel hQ hb htu hx hy,
    tendsto_parabolicDirichletKernel_dirac hQ hb,
    fun _ _ _ _ _ _ _ hδ hr htu _ hxz hQ_ext ↦
      tendsto_parabolicDirichletKernel_boundary_zero hQ hb hδ hr htu hxz hQ_ext⟩

/-- **Existence and forward-path strict positivity of the parabolic Dirichlet fundamental
solution** (Friedman 1964, Ch. 1 & Ch. 3; Aronson 1967, *Bull. Amer. Math. Soc.* 73, 890–896;
Ladyzhenskaya–Solonnikov–Ural'tseva 1968, Ch. III–IV). For every nonempty finite index type `ι`,
bounded open space-time domain `Q ⊆ ℝ × EuclideanSpace ℝ ι`, and bounded spatially Lipschitz,
temporally `α`-Hölder drift field `b` on `Q`, the operator `∂_t + (1 / 2) Δ_x + ⟨b(t, x), ∇_x⟩`
admits a Dirichlet fundamental solution `p t x u y` on `Q` that is strictly positive whenever
`t < u` and `(t, x)` connects to `(u, y)` by a continuous forward-in-time path inside `Q`. -/
theorem parabolic_dirichlet_fundamental_solution_pos
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) :
    ∃ p : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ,
      IsParabolicDirichletFundamentalSolution Q b p ∧
      ∀ ⦃t u : ℝ⦄ ⦃x y : EuclideanSpace ℝ ι⦄,
        t < u → HasForwardPathIn Q t x u y → 0 < p t x u y := by
  have hp : IsParabolicDirichletFundamentalSolution Q b (parabolicDirichletKernel Q b) :=
    isParabolicDirichletFundamentalSolution_parabolicDirichletKernel hQ hb
  refine ⟨parabolicDirichletKernel Q b, hp, ?_⟩
  obtain ⟨τ₀, c₀, hτ₀, hc₀, hlow0⟩ :=
    exists_wholeSpacePenalizedKernel_zero_short_time_lower ι M hb.2.2.1
  refine pos_of_hasForwardPathIn_of_cylinder_lower_bound hQ.isOpen hp ?_ ?_
  · intro s u y hsu _
    obtain ⟨K_su, _, hK_bd⟩ := exists_parabolicDirichletKernel_slab_upper hb hsu y
    exact ⟨K_su, hK_bd⟩
  · intro t_c x_c r hr hcyl_Q
    have hcyl_2r : Icc (t_c - r) (t_c + r) ×ˢ Metric.closedBall x_c (2 * r) ⊆ Q :=
      fun p hp ↦ hcyl_Q ⟨hp.1, Metric.closedBall_subset_closedBall (by linarith) hp.2⟩
    obtain ⟨k₀, _, B_loc, _, hB_loc, hglob0, hlin_bd⟩ :=
      exists_local_zero_sub_parabolicDirichletKernel_linear_bound hQ hb t_c x_c hr hr hcyl_2r
    set τ_pos : ℝ := min (min τ₀ 1) (c₀ / (2 * B_loc))
    refine ⟨τ_pos, lt_min (lt_min hτ₀ zero_lt_one) (div_pos hc₀ (by positivity)),
      fun s₀ s₁ hs₀ hs₁ hs₀₁ hlen z w hz hw hdist_zw ↦ ?_⟩
    have hlen_le_τ₀ : s₁ - s₀ ≤ τ₀ := hlen.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hlen_le1 : s₁ - s₀ ≤ 1 := hlen.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hlen_pos : 0 < s₁ - s₀ := sub_pos.mpr hs₀₁
    have hp0_ge : c₀ * (s₁ - s₀) ^ (-(Fintype.card ι : ℝ) / 2) ≤
        wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 s₀ z s₁ w :=
      hlow0 hglob0 hs₀₁ hlen_le_τ₀ z w hdist_zw
    have hs₀_Ioo : s₀ ∈ Ioo (t_c - r) (t_c + r) := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    have hs₁_Ioo : s₁ ∈ Ioo (t_c - r) (t_c + r) := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
    have hz_cl : z ∈ Metric.closedBall x_c (2 * r) :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith))
    have hdiff_le := hlin_bd hs₀_Ioo hs₁_Ioo hs₀₁ hlen_le1 hz_cl hw
    have hrpow_ge1 : 1 ≤ (s₁ - s₀) ^ (-(Fintype.card ι : ℝ) / 2) := by
      have hexp_np : -(Fintype.card ι : ℝ) / 2 ≤ 0 := by
        have hnn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
        linarith
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlen_pos hlen_le1 hexp_np
    have hB_le : B_loc * (s₁ - s₀) ≤ c₀ / 2 := by
      have h1 : s₁ - s₀ ≤ c₀ / (2 * B_loc) := hlen.trans (min_le_right _ _)
      calc
        B_loc * (s₁ - s₀) ≤ B_loc * (c₀ / (2 * B_loc)) :=
          mul_le_mul_of_nonneg_left h1 hB_loc.le
        _ = c₀ / 2 := by field_simp [hB_loc.ne']
    have hc₀_le_p0 : c₀ ≤ wholeSpacePenalizedKernel (localizedDrift Q b k₀) 0 s₀ z s₁ w := by
      have h1 : c₀ * 1 ≤ c₀ * (s₁ - s₀) ^ (-(Fintype.card ι : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hrpow_ge1 hc₀.le
      linarith
    linarith

/-- **Convex-slice specialization** of `parabolic_dirichlet_fundamental_solution_pos`: when the time
slices `spaceTimeSlice Q t` and `spaceTimeSlice Q u` (`t < u`) are convex and connected by a
continuous spine `σ : ℝ → EuclideanSpace ℝ ι` inside `Q`, the Dirichlet fundamental solution
satisfies `0 < p t x u y` simultaneously for all `(t, x), (u, y) ∈ Q`. -/
theorem parabolic_dirichlet_fundamental_solution_pos_of_convex_slices
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {t u : ℝ} (htu : t < u)
    (hconv_t : Convex ℝ (spaceTimeSlice Q t)) (hconv_u : Convex ℝ (spaceTimeSlice Q u))
    {σ : ℝ → EuclideanSpace ℝ ι} (hσ_cont : ContinuousOn σ (Icc t u))
    (hσ_in : ∀ s ∈ Icc t u, (s, σ s) ∈ Q) :
    ∃ p : ℝ → EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → ℝ,
      IsParabolicDirichletFundamentalSolution Q b p ∧
      ∀ ⦃x y : EuclideanSpace ℝ ι⦄, (t, x) ∈ Q → (u, y) ∈ Q → 0 < p t x u y := by
  obtain ⟨p, hp, hpos⟩ := parabolic_dirichlet_fundamental_solution_pos hQ hb
  refine ⟨p, hp, fun x y hx hy ↦ hpos htu ?_⟩
  exact exists_forward_path_of_convex_slices hQ.isOpen htu hx hy hconv_t hconv_u hσ_cont hσ_in

end Pillar

/-! ### 2. Base-Case Heat Kernel and Hypothesis-Sharpness Witnesses (Standard Axioms) -/

section BaseCaseAndSharpness

/-- Whole-space zero-drift backward heat kernel
`K_{(u - t) / 2}(y - x)` for `t < u` (and `0` for `u ≤ t`), solving
`∂_t v + (1 / 2) Δ_x v = 0`. -/
def backwardHeatKernel {ι : Type*} [Fintype ι]
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  if t < u then TauCeti.heatKernel ((u - t) / 2) (y - x) else 0

/-- Definitional unfolding of `backwardHeatKernel`. -/
theorem backwardHeatKernel_def {ι : Type*} [Fintype ι]
    (t : ℝ) (x : EuclideanSpace ℝ ι) (u : ℝ) (y : EuclideanSpace ℝ ι) :
    backwardHeatKernel t x u y =
      if t < u then TauCeti.heatKernel ((u - t) / 2) (y - x) else 0 := rfl

/-- `backwardHeatKernel` vanishes whenever `u ≤ t`. -/
@[simp]
theorem backwardHeatKernel_of_le {ι : Type*} [Fintype ι] {t u : ℝ} (hut : u ≤ t)
    (x y : EuclideanSpace ℝ ι) : backwardHeatKernel t x u y = 0 := by
  simp [backwardHeatKernel_def, not_lt.mpr hut]

/-- Strict positivity of `backwardHeatKernel` whenever `t < u`. -/
theorem backwardHeatKernel_pos {ι : Type*} [Fintype ι]
    {t u : ℝ} (htu : t < u) (x y : EuclideanSpace ℝ ι) :
    0 < backwardHeatKernel t x u y := by
  simp only [backwardHeatKernel_def, htu, ite_true]
  exact TauCeti.heatKernel_pos (half_pos (sub_pos.mpr htu)) (y - x)

/-- Total spatial mass `∫ y, backwardHeatKernel t x u y = 1` whenever `t < u`. -/
theorem integral_backwardHeatKernel {ι : Type*} [Fintype ι]
    {t u : ℝ} (htu : t < u) (x : EuclideanSpace ℝ ι) :
    ∫ y : EuclideanSpace ℝ ι, backwardHeatKernel t x u y = 1 := by
  simp_rw [backwardHeatKernel_def, htu, ite_true, show ∀ y : EuclideanSpace ℝ ι, y - x = y + (-x)
    from fun y ↦ sub_eq_add_neg y x]
  rw [integral_add_right_eq_self (TauCeti.heatKernel ((u - t) / 2)) (-x)]
  exact TauCeti.integral_heatKernel (half_pos (sub_pos.mpr htu))

/-- **Base-case PDE verification**: for `t < u`, `backwardHeatKernel` is a classical solution to
`∂_t v + (1 / 2) Δ_x v = 0` (`SolvesBackwardDriftHeatAt 0`). -/
theorem solvesBackwardDriftHeatAt_zero_backwardHeatKernel {ι : Type*} [Fintype ι]
    {t u : ℝ} (htu : t < u) (x y : EuclideanSpace ℝ ι) :
    SolvesBackwardDriftHeatAt 0 (fun s z ↦ backwardHeatKernel s z u y) t x := by
  set τ : ℝ := (u - t) / 2
  have hτ : 0 < τ := half_pos (sub_pos.mpr htu)
  have hdt_k : HasDerivAt (fun r : ℝ ↦ TauCeti.heatKernel r (y - x))
      (Δ (TauCeti.heatKernel τ : EuclideanSpace ℝ ι → ℝ) (y - x)) τ :=
    TauCeti.hasDerivAt_heatKernel hτ (y - x)
  have hdt_lin : HasDerivAt (fun s : ℝ ↦ (u - s) / 2) (-1 / 2 : ℝ) t := by
    simpa [neg_div] using ((hasDerivAt_id t).const_sub u).div_const (2 : ℝ)
  have hdt_comp : HasDerivAt (fun s : ℝ ↦ TauCeti.heatKernel ((u - s) / 2) (y - x))
      (-(1 / 2 : ℝ) * Δ (TauCeti.heatKernel τ : EuclideanSpace ℝ ι → ℝ) (y - x)) t := by
    have hcomp := hdt_k.comp t hdt_lin
    simp only [Function.comp_def] at hcomp
    convert hcomp using 1
    simp only [τ]
    ring
  have hev_t : (fun s : ℝ ↦ backwardHeatKernel s x u y) =ᶠ[𝓝 t]
      fun s : ℝ ↦ TauCeti.heatKernel ((u - s) / 2) (y - x) := by
    filter_upwards [Iio_mem_nhds htu] with s (hs : s < u)
    simp [backwardHeatKernel_def, hs]
  have hdt : HasDerivAt (fun s : ℝ ↦ backwardHeatKernel s x u y)
      (-(1 / 2 : ℝ) * Δ (TauCeti.heatKernel τ : EuclideanSpace ℝ ι → ℝ) (y - x)) t :=
    hdt_comp.congr_of_eventuallyEq hev_t
  have hslice_eq : (fun z : EuclideanSpace ℝ ι ↦ backwardHeatKernel t z u y) =
      fun z : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (z + (-y)) := by
    ext z
    simp only [backwardHeatKernel_def, htu, ite_true]
    rw [← TauCeti.heatKernel_neg τ (y - z), neg_sub, sub_eq_add_neg]
  have hcd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ ι ↦ backwardHeatKernel t z u y) x := by
    rw [hslice_eq]
    exact (TauCeti.contDiff_heatKernel τ).contDiffAt.comp x
      (contDiff_id.add contDiff_const).contDiffAt
  have hlap : Δ (fun z : EuclideanSpace ℝ ι ↦ backwardHeatKernel t z u y) x =
      Δ (TauCeti.heatKernel τ : EuclideanSpace ℝ ι → ℝ) (y - x) := by
    rw [hslice_eq, TauCeti.laplacian_comp_add_right]
    dsimp only
    rw [TauCeti.laplacian_heatKernel, TauCeti.laplacian_heatKernel]
    have hnorm : ‖x + -y‖ = ‖y - x‖ := by
      rw [← norm_neg (x + -y)]
      congr 1
      abel
    have hkern : TauCeti.heatKernel τ (x + -y) = TauCeti.heatKernel τ (y - x) := by
      rw [← TauCeti.heatKernel_neg τ (x + -y)]
      congr 1
      abel
    rw [hnorm, hkern]
  refine ⟨-(1 / 2 : ℝ) * Δ (TauCeti.heatKernel τ : EuclideanSpace ℝ ι → ℝ) (y - x), hdt, hcd, ?_⟩
  rw [hlap]
  simp only [Pi.zero_apply, map_zero]
  ring

/-- Connected-domain sharpness witness `lateBridgeDomain ⊆ ℝ × EuclideanSpace ℝ (Fin 1)`:
on `(0, 1/2]` it consists of the two disjoint spatial lanes `(-2, -1) ∪ (1, 2)`, while on
`(1/2, 1)` it bridges `(-2, 2)`. -/
def lateBridgeDomain : Set (ℝ × EuclideanSpace ℝ (Fin 1)) :=
  {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧
    ((q.1 ∈ Ioo ((1 : ℝ) / 2) 1 ∧ q.2 0 ∈ Ioo (-2 : ℝ) 2) ∨
      q.2 0 ∈ Ioo (-2 : ℝ) (-1) ∨
      q.2 0 ∈ Ioo (1 : ℝ) 2)}

/-- Membership characterization for `lateBridgeDomain`. -/
@[simp]
theorem mem_lateBridgeDomain (q : ℝ × EuclideanSpace ℝ (Fin 1)) :
    q ∈ lateBridgeDomain ↔
      q.1 ∈ Ioo (0 : ℝ) 1 ∧
        ((q.1 ∈ Ioo ((1 : ℝ) / 2) 1 ∧ q.2 0 ∈ Ioo (-2 : ℝ) 2) ∨
          q.2 0 ∈ Ioo (-2 : ℝ) (-1) ∨
          q.2 0 ∈ Ioo (1 : ℝ) 2) := Iff.rfl

/-- `lateBridgeDomain` is bounded and open in `ℝ × EuclideanSpace ℝ (Fin 1)`. -/
theorem isBoundedOpenSpaceTime_lateBridgeDomain :
    IsBoundedOpenSpaceTime lateBridgeDomain := by
  have heval : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_snd
  have hopen : IsOpen lateBridgeDomain :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (((isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage heval)).union
        ((isOpen_Ioo.preimage heval).union (isOpen_Ioo.preimage heval)))
  refine ⟨hopen, ?_⟩
  have hsub : lateBridgeDomain ⊆ Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 3 := by
    rintro ⟨t, x⟩ ⟨ht, hlane⟩
    refine ⟨ht, Metric.mem_ball.mpr ?_⟩
    have hx_abs : |x 0| < 2 := by
      rcases hlane with ⟨_, hx⟩ | hx | hx
      · exact abs_lt.mpr ⟨hx.1, hx.2⟩
      · exact abs_lt.mpr ⟨hx.1, by linarith [hx.2]⟩
      · exact abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hnorm : dist x 0 = |x 0| := by
      rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
        sq_abs, Real.sqrt_sq_eq_abs]
    linarith
  exact (Bornology.IsBounded.prod (isBounded_Ioo 0 1) isBounded_ball).subset hsub

/-- `lateBridgeDomain` is topologically connected. -/
theorem isConnected_lateBridgeDomain : IsConnected lateBridgeDomain := by
  let anchor : ℝ × EuclideanSpace ℝ (Fin 1) := (3 / 4, 0)
  have hanchor : anchor ∈ lateBridgeDomain := by
    refine ⟨by norm_num, Or.inl ⟨by norm_num, ?_⟩⟩
    simp [anchor]
  refine IsPathConnected.isConnected ⟨anchor, hanchor, ?_⟩
  intro q hq
  rcases hq with ⟨ht, hlane⟩
  have hseg_to_top : (∀ r ∈ Icc (0 : ℝ) 1,
        (q.1 + r * (3 / 4 - q.1), q.2) ∈ lateBridgeDomain) →
      JoinedIn lateBridgeDomain q (3 / 4, q.2) := fun hline ↦ by
    refine ⟨⟨⟨fun s ↦ (q.1 + (s : ℝ) * (3 / 4 - q.1), q.2), ?_⟩, ?_, ?_⟩, fun s ↦ ?_⟩
    · exact ((continuous_const.add (continuous_subtype_val.mul continuous_const)).prodMk
        continuous_const)
    · simp
    · simp
    · exact hline s.1 s.2
  have hbridge_to_anchor : ∀ (z : EuclideanSpace ℝ (Fin 1)), z 0 ∈ Ioo (-2 : ℝ) 2 →
      JoinedIn lateBridgeDomain (3 / 4, z) anchor := fun z hz ↦ by
    refine ⟨⟨⟨fun s ↦ (3 / 4, (1 - (s : ℝ)) • z), ?_⟩, ?_, ?_⟩, fun s ↦ ?_⟩
    · exact continuous_const.prodMk ((continuous_const.sub continuous_subtype_val).smul
        continuous_const)
    · simp
    · simp [anchor]
    · refine ⟨by norm_num, Or.inl ⟨by norm_num, ?_⟩⟩
      have h0 : (0 : ℝ) ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
      have h1 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
      change (1 - (s : ℝ)) * z 0 ∈ Ioo (-2 : ℝ) 2
      refine ⟨?_, ?_⟩
      · nlinarith [h0, h1, hz.1, hz.2]
      · nlinarith [h0, h1, hz.1, hz.2]
  have hline_of_lane : q.2 0 ∈ Ioo (-2 : ℝ) (-1) ∨ q.2 0 ∈ Ioo (1 : ℝ) 2 →
      JoinedIn lateBridgeDomain q (3 / 4, q.2) := fun hside ↦ by
    refine hseg_to_top fun r hr ↦ ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only
      rw [show q.1 + r * (3 / 4 - q.1) = (1 - r) * q.1 + r * (3 / 4) by ring]
      nlinarith [sub_nonneg.mpr hr.2, hr.1, ht.1, ht.2]
    · dsimp only
      rw [show q.1 + r * (3 / 4 - q.1) = (1 - r) * q.1 + r * (3 / 4) by ring]
      nlinarith [sub_nonneg.mpr hr.2, hr.1, ht.1, ht.2]
    · rcases hside with hs1 | hs2
      · exact Or.inr (Or.inl hs1)
      · exact Or.inr (Or.inr hs2)
  refine (?_ : JoinedIn lateBridgeDomain q anchor).symm
  rcases hlane with ⟨ht_hi, hx_hi⟩ | hleft | hright
  · have hq_to_top : JoinedIn lateBridgeDomain q (3 / 4, q.2) := by
      refine hseg_to_top fun r hr ↦ ⟨⟨?_, ?_⟩, Or.inl ⟨⟨?_, ?_⟩, hx_hi⟩⟩
      · have hcv := convex_Ioo (0 : ℝ) 1 ht (by norm_num : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
          (sub_nonneg.mpr hr.2) hr.1 (by ring)
        dsimp only
        rw [smul_eq_mul, smul_eq_mul] at hcv
        rw [show q.1 + r * (3 / 4 - q.1) = (1 - r) * q.1 + r * (3 / 4) by ring]
        exact hcv.1
      · have hcv := convex_Ioo (0 : ℝ) 1 ht (by norm_num : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
          (sub_nonneg.mpr hr.2) hr.1 (by ring)
        dsimp only
        rw [smul_eq_mul, smul_eq_mul] at hcv
        rw [show q.1 + r * (3 / 4 - q.1) = (1 - r) * q.1 + r * (3 / 4) by ring]
        exact hcv.2
      · have hcv := convex_Ioo ((1 : ℝ) / 2) 1 ht_hi
          (by norm_num : (3 / 4 : ℝ) ∈ Ioo ((1 : ℝ) / 2) 1)
          (sub_nonneg.mpr hr.2) hr.1 (by ring)
        dsimp only
        rw [smul_eq_mul, smul_eq_mul] at hcv
        rw [show q.1 + r * (3 / 4 - q.1) = (1 - r) * q.1 + r * (3 / 4) by ring]
        exact hcv.1
      · have hcv := convex_Ioo ((1 : ℝ) / 2) 1 ht_hi
          (by norm_num : (3 / 4 : ℝ) ∈ Ioo ((1 : ℝ) / 2) 1)
          (sub_nonneg.mpr hr.2) hr.1 (by ring)
        dsimp only
        rw [smul_eq_mul, smul_eq_mul] at hcv
        rw [show q.1 + r * (3 / 4 - q.1) = (1 - r) * q.1 + r * (3 / 4) by ring]
        exact hcv.2
    exact hq_to_top.trans (hbridge_to_anchor q.2 hx_hi)
  · exact (hline_of_lane (Or.inl hleft)).trans
      (hbridge_to_anchor q.2 ⟨hleft.1, by linarith [hleft.2]⟩)
  · exact (hline_of_lane (Or.inr hright)).trans
      (hbridge_to_anchor q.2 ⟨by linarith [hright.1], hright.2⟩)

/-- **Forward-path sharpness counterexample**: although `lateBridgeDomain` is bounded, open, and
connected, no forward-in-time path inside `lateBridgeDomain` connects `x = -3/2` at `t = 1/10` to
`y = 3/2` at `u = 1/5` (`HasForwardPathIn` cannot be weakened to `IsConnected Q`). -/
theorem not_hasForwardPathIn_lateBridgeDomain :
    ¬ HasForwardPathIn lateBridgeDomain (1 / 10)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-3 / 2 : ℝ))) (1 / 5)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 2 : ℝ))) := by
  rintro ⟨-, γ, hcont, hγ0, hγ1, hQ⟩
  let f : ℝ → ℝ := fun s ↦ γ s 0
  have hf_cont : ContinuousOn f (Icc (1 / 10 : ℝ) (1 / 5)) :=
    (EuclideanSpace.proj 0).continuous.comp_continuousOn hcont
  have hf0 : f (1 / 10) ≤ (0 : ℝ) := by
    dsimp [f]
    rw [hγ0]
    norm_num
  have hf1 : (0 : ℝ) ≤ f (1 / 5) := by
    dsimp [f]
    rw [hγ1]
    norm_num
  have hzero : (0 : ℝ) ∈ Icc (f (1 / 10)) (f (1 / 5)) := ⟨hf0, hf1⟩
  obtain ⟨s₀, hs₀, hfs₀⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 10 : ℝ) ≤ 1 / 5) hf_cont hzero
  have hmem := hQ s₀ hs₀
  rcases hmem with ⟨_, hlane⟩
  rcases hlane with ⟨hs_hi, _⟩ | hleft | hright
  · linarith [hs₀.2, hs_hi.1]
  · change f s₀ ∈ Ioo (-2 : ℝ) (-1) at hleft
    rw [hfs₀] at hleft
    linarith [hleft.2]
  · change f s₀ ∈ Ioo (1 : ℝ) 2 at hright
    rw [hfs₀] at hright
    linarith [hright.1]

/-- Inverse-norm singular drift `b(t, x) = ‖x‖⁻² x` (scaling like `1 / ‖x‖` in norm), modeling an
unregularized logarithmic interaction singularity. -/
def invSqNormDrift {ι : Type*} [Fintype ι]
    (_t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (‖x‖ ^ 2)⁻¹ • x

/-- At `x = 0`, `invSqNormDrift t 0 = 0`. -/
@[simp]
theorem invSqNormDrift_zero {ι : Type*} [Fintype ι] (t : ℝ) :
    invSqNormDrift t (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [invSqNormDrift]

/-- **Drift-regularity sharpness counterexample**: `invSqNormDrift` fails `IsParabolicDriftOn` on
the punctured space-time cylinder `Ioo (-1) 1 ×ˢ (Metric.ball 0 1 \ {0})` because it is unbounded
near the singularity `x = 0`. -/
theorem not_exists_isParabolicDriftOn_invSqNormDrift :
    ¬ ∃ α M L : ℝ,
      IsParabolicDriftOn
        (Ioo (-1 : ℝ) 1 ×ˢ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0}))
        α M L invSqNormDrift := by
  rintro ⟨α, M, L, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 1)
  have hN1 : (1 : ℝ) < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hNM : M < (N : ℝ) := (le_max_left _ _).trans_lt hN
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (N : ℝ)⁻¹)
  have hx_norm : ‖x‖ = (N : ℝ)⁻¹ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [x]
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx_norm
    exact (inv_pos.mpr (by linarith : (0 : ℝ) < N)).ne hx_norm
  have hx_in : ((0 : ℝ), x) ∈
      Ioo (-1 : ℝ) 1 ×ˢ (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ {0}) := by
    refine ⟨by norm_num, ?_, hx_ne⟩
    rw [Metric.mem_ball, dist_zero_right, hx_norm]
    exact inv_lt_one_of_one_lt₀ hN1
  have hbd := h.2.2.2.2.1 hx_in
  have hdrift_norm : ‖invSqNormDrift (0 : ℝ) x‖ = (N : ℝ) := by
    rw [invSqNormDrift, norm_smul, Real.norm_of_nonneg (by positivity), hx_norm, inv_pow, inv_inv,
      sq, mul_assoc, mul_inv_cancel₀ (by linarith : (N : ℝ) ≠ 0), mul_one]
  linarith

end BaseCaseAndSharpness

end TauCeti.PDE
